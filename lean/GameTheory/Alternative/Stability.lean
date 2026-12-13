import GameTheory.General.Reduction

/-! Compactness in the finite-data alternative. Approximate tests and
communication for arbitrarily small errors give a live witness. Each
graph used in the conclusion is taken at a finite approximation. The
limiting products themselves may lose edges. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG

theorem infinite_subseq {B : Type} [Finite B] (b : ℕ → B) :
    ∃ (c : B) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, b (φ n) = c := by
  obtain ⟨c,hc⟩ := Finite.exists_infinite_fiber b
  have hh : (b ⁻¹' {c}).Infinite := Set.infinite_coe_iff.mp hc
  refine ⟨c,Nat.exists_strictMono_subsequence (P := fun n => b n = c) (fun N => ?_)⟩
  obtain ⟨n,hn,hN⟩ := hh.exists_gt N
  exact ⟨n,hN,hn⟩

variable {Z : Type} {l : Filter Z} {B₀ : Type} [Fintype B₀]

theorem Law.tendsto_coord {p : Z → Law B₀} {q : Law B₀} (h : Tendsto p l (𝓝 q)) (b : B₀) :
    Tendsto (fun z => (p z).val b) l (𝓝 (q.val b)) :=
  ((continuous_apply b).comp continuous_subtype_val).continuousAt.tendsto.comp h

theorem Law.tendsto {p : Z → Law B₀} {q : Law B₀} (h : Tendsto p l (𝓝 q))
    {f : Z → B₀ → ℝ} {g : B₀ → ℝ} (hf : ∀ b, Tendsto (fun z => f z b) l (𝓝 (g b))) :
    Tendsto (fun z => (p z).avg (f z)) l (𝓝 (q.avg g)) :=
  tendsto_finset_sum _ fun b _ => (Law.tendsto_coord h _).mul (hf b)

theorem Law.tendsto_fixed {p : Z → Law B₀} {q : Law B₀} (h : Tendsto p l (𝓝 q)) (f : B₀ → ℝ) :
    Tendsto (fun z => (p z).avg f) l (𝓝 (q.avg f)) :=
  Law.tendsto h fun _ => tendsto_const_nhds

variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]

theorem joint_limit {x : Z → Profile A} {y : Profile A} (h : Tendsto x l (𝓝 y)) :
    Tendsto (fun z => joint (x z)) l (𝓝 (joint y)) :=
  continuous_joint.continuousAt.tendsto.comp h

omit [Fintype I] in
theorem update_limit {x : Z → Profile A} {y : Profile A} (h : Tendsto x l (𝓝 y))
    (i : I) (b : Law (A i)) :
    Tendsto (fun z => update (x z) i b) l (𝓝 (update y i b)) :=
  (continuous_update i).continuousAt.tendsto.comp (h.prodMk_nhds tendsto_const_nhds)

namespace Game
variable (G : Game S A) {B T : Set S} {m : S → I → ℝ}

def income (x : S → Profile A) (p : Law S) (i : I) :=
  p.avg (fun s => (joint (x s)).avg fun a => G.r s a i)

def ApproxLive (B : Set S) (m : S → I → ℝ) (e : ℝ) : Prop :=
  ∃ (x : S → Profile A) (p : Law S), (∀ s, 0 < p.val s → s ∈ B) ∧
    G.Invariant x p ∧ (∀ s ∈ B, G.Legal B m (G.income x p) e s (x s)) ∧
    G.Communicates B m (G.income x p) e

theorem income_limit {x : Z → S → Profile A} {y : S → Profile A}
    {p : Z → Law S} {q : Law S} (h : Tendsto x l (𝓝 y)) (h' : Tendsto p l (𝓝 q)) :
    Tendsto (fun z => G.income (x z) (p z)) l (𝓝 (G.income y q)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact Law.tendsto h' fun s =>
    Law.tendsto_fixed (joint_limit (tendsto_pi_nhds.mp h s)) _

variable {G}

theorem Legal.weaken {v w : I → ℝ} {e d : ℝ} {s : S} {x : Profile A}
    (h : G.Legal B m v e s x) (hl : ∀ i, v i + e ≤ w i + d) :
    G.Legal B m w d s x := ⟨h.1,fun i b => (h.2 i b).trans (hl i)⟩

theorem Communicates.weaken {v w : I → ℝ} {e d : ℝ}
    (h : G.Communicates B m v e) (hl : ∀ i, v i + e ≤ w i + d) :
    G.Communicates B m w d := by
  intro s hs t ht
  apply Relation.ReflTransGen.mono _ (h s hs t ht)
  rintro a b ⟨ha,x,hx,hb⟩
  exact ⟨ha,x,hx.weaken hl,hb⟩

theorem approximate_limit {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, G.ApproxLive B m (e n)) : ∃ v, G.Live B m v := by
  choose x p hs hi hl hc using h
  obtain ⟨⟨y,q⟩,_,φ,hφ,hlim⟩ := isCompact_univ.isSeqCompact
    (fun n => mem_univ (x n,p n))
  have hx : Tendsto (fun n => x (φ n)) atTop (𝓝 y) := continuous_fst.continuousAt.tendsto.comp hlim
  have hp : Tendsto (fun n => p (φ n)) atTop (𝓝 q) := continuous_snd.continuousAt.tendsto.comp hlim
  have hq (s) (h₀ : 0 < q.val s) : s ∈ B := by
    obtain ⟨n,hn⟩ := ((Law.tendsto_coord hp s).eventually (lt_mem_nhds h₀)).exists
    exact hs _ _ hn
  obtain ⟨u,hu⟩ := q.exists_pos
  have hv := G.income_limit hx hp
  have ht (i : I) : Tendsto (fun n => G.income (x (φ n)) (p (φ n)) i + e (φ n)) atTop
      (𝓝 (G.income y q i)) := by
    simpa only [add_zero] using ((tendsto_pi_nhds.mp hv i).add (he.comp hφ.tendsto_atTop))
  refine ⟨G.income y q,⟨u,hq _ hu⟩,?_,y,q,hq,?_,?_,fun i => rfl⟩
  · intro d hd
    have h' : ∀ᶠ n in atTop, ∀ i,
        G.income (x (φ n)) (p (φ n)) i + e (φ n) ≤ G.income y q i + d :=
      eventually_all.mpr fun i => (ht i).eventually (ge_mem_nhds (lt_add_of_pos_right _ hd))
    obtain ⟨n,hn⟩ := h'.exists
    exact (hc (φ n)).weaken hn
  · intro f
    have h' (s) : Tendsto (fun n => (G.trans s (x (φ n) s)).avg f) atTop
        (𝓝 ((G.trans s (y s)).avg f)) := by
      simp only [trans_avg]
      exact Law.tendsto_fixed (joint_limit (tendsto_pi_nhds.mp hx s)) _
    have h₁ := Law.tendsto hp (f := fun n s => (G.trans s (x (φ n) s)).avg f)
      (g := fun s => (G.trans s (y s)).avg f) h'
    exact tendsto_nhds_unique h₁ ((Law.tendsto_fixed hp f).congr'
      (Eventually.of_forall fun n => (hi _ f).symm))
  · intro s h₀
    have h' := tendsto_pi_nhds.mp hx s
    constructor
    · intro a ha t hq
      obtain ⟨n,hn⟩ := ((Law.tendsto_coord (joint_limit h') a).eventually (lt_mem_nhds ha)).exists
      exact (hl (φ n) s h₀).1 a hn t hq
    · intro i b
      rw [add_zero]
      have hb := Law.tendsto_fixed (joint_limit (update_limit h' i (Law.dirac b)))
        (fun a => (G.q s a).avg fun t => m t i)
      exact le_of_tendsto_of_tendsto hb (ht i)
        (Eventually.of_forall fun n => (hl (φ n) s h₀).2 i b)

theorem no_live_gap (h : ¬ G.StaysSome T m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B ⊆ Tᶜ, ¬ G.ApproxLive B m δ := by
  by_contra! hh
  choose B hB hx using fun n => hh _ (halfSequence n).1
  obtain ⟨D,φ,hφ,hd⟩ := infinite_subseq B
  have hu (n) : G.ApproxLive D m (1/((φ n:ℝ)+1)) := hd n ▸ hx (φ n)
  obtain ⟨v,hv⟩ := approximate_limit (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) hu
  exact h ⟨D,hd 0 ▸ hB (φ 0),v,hv⟩

end Game
end SG
