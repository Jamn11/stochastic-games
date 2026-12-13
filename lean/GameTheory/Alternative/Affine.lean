import GameTheory.Alternative.Stability
import GameTheory.Alternative.PlanLaw

/-! Affine normalization of the alternative itself. Terminal reductions
may touch the edge of the unit cube. Induction can still normalize every
new game into the interior before applying the structural argument. -/
noncomputable section
open Function Set Filter Topology
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I]
  [DecidableEq I] [Fintype S]

structure Rescale (G H : Game S A) (a b : ℝ) : Prop where
  pos : 0 < a
  same : H.q = G.q
  eqn : ∀ s x i, H.r s x i = b + a*G.r s x i
  orig : G.Normal
  dest : H.Normal

namespace Rescale
variable {G H : Game S A} {a b : ℝ} (h : G.Rescale H a b) {T : Set S}
include h

theorem step (i : I) (l : ℝ) (u : S → ℝ) (s : S) (x : Profile A) (d : A i) :
    H.step i l (fun t => b + a*u t) s x d = b + a*G.step i l u s x d := by
  simp only [Game.step,h.same,h.eqn,Law.add,Law.const,Law.mul]
  ring

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem absorb (ht : G.AbsorbingOn T) : H.AbsorbingOn T := by
  intro s hs
  obtain ⟨v,hv⟩ := ht s hs
  exact ⟨fun i => b + a*v i,fun x => ⟨by rw [h.same,(hv x).1],
    fun i => by rw [h.eqn,(hv x).2 i]⟩⟩

theorem mean (P : Plan S A) (s : S) (f : S → ℝ) : P.mean H s f = P.mean G s f := by
  induction P generalizing s with
  | stop => rfl
  | play x u ih => simp only [Plan.mean_play,h.same,ih]

variable [∀ i, Nonempty (A i)]

theorem value (i : I) {l : ℝ} (hl : l ∈ Ioc (0:ℝ) 1) (s : S) :
    H.value i l s = b + a*G.value i l s := by
  let v := fun t => b + a*G.value i l t
  have hu := (value_spec h.orig i (Ioc_subset_Icc_self hl)).2
  have hw := (value_spec h.dest i (Ioc_subset_Icc_self hl)).2
  have hv : H.Bellman i l v := by
    intro t
    obtain ⟨⟨x,hx⟩,hy⟩ := hu t
    constructor
    · refine ⟨x,fun d => ?_⟩
      unfold v
      rw [h.step]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hx d) h.pos.le)
    · intro x
      obtain ⟨d,hd⟩ := hy x
      refine ⟨d,?_⟩
      unfold v
      rw [h.step]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd h.pos.le)
  have cmp {u w} (h₁ : H.Bellman i l u) (h₂ : H.Bellman i l w) : u s ≤ w s := by
    obtain ⟨x,hx⟩ := h₂.rivals
    exact h₁.le_best hl hx s
  exact le_antisymm (cmp hw hv) (cmp hv hw)

theorem level (s : S) (i : I) : H.level s i = b + a*G.level s i := by
  apply tendsto_nhds_unique (value_limit h.dest i s)
  apply ((value_limit h.orig i s).const_mul a |>.const_add b).congr'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with l hl
  exact (h.value i hl s).symm

theorem credit (P : Plan S A) (s : S) (i : I) :
    P.credit H s H.level i = b + a*P.credit G s G.level i := by
  simp only [Plan.credit,h.level,h.mean,Plan.mean_add,Plan.mean_const,Plan.mean_mul]

theorem exits (ht : H.Exits T H.level) : G.Exits T G.level := by
  intro s e he
  let d := min e (a*e)
  obtain ⟨P,hP,hd⟩ := ht s d (lt_min he (mul_pos h.pos he))
  refine ⟨P,by rw [← h.mean]; exact hP.trans (min_le_left _ _),fun i π => ?_⟩
  specialize hd i π
  rw [Plan.response_mean] at hd ⊢
  change (P.replace i s π).credit H s H.level i ≤ _ at hd
  rw [h.credit,h.credit] at hd
  change (P.replace i s π).credit G s G.level i ≤ _
  apply le_of_mul_le_mul_left _ h.pos
  linarith [show d ≤ a*e from min_le_right _ _]

theorem legal {B : Set S} {s : S} {x : Profile A} {e : ℝ} {v : I → ℝ}
    (hl : H.Legal B H.level (fun i => b + a*v i) (a*e) s x) :
    G.Legal B G.level v e s x := by
  refine ⟨fun u hu t ht => hl.1 _ hu _ (by rw [h.same]; exact ht),fun i d => ?_⟩
  have h' := hl.2 i d
  simp only [h.same,h.level,Law.add,Law.const,Law.mul] at h'
  apply le_of_mul_le_mul_left _ h.pos
  linarith

theorem live (ht : H.StaysSome T H.level) : G.StaysSome T G.level := by
  obtain ⟨B,hB,w,hn,hc,x,p,hp,hi,hl,hr⟩ := ht
  let v := G.income x p
  have heq : w = fun i => b+a*v i := by
    funext i
    rw [← hr i]
    simp only [h.eqn,Law.add,Law.const,Law.mul]
    rfl
  subst w
  refine ⟨B,hB,v,hn,?_,x,p,hp,?_,?_,fun i => rfl⟩
  · intro e he s hs t ht
    apply Relation.ReflTransGen.mono _ (hc _ (mul_pos h.pos he) s hs t ht)
    rintro u z ⟨hu,y,hy,hz⟩
    exact ⟨hu,y,h.legal hy,by simpa only [trans,h.same] using hz⟩
  · intro f
    simpa only [trans,h.same] using hi f
  · intro s hs
    apply h.legal
    rw [mul_zero]
    exact hl s hs

theorem alternative (ht : H.Alternative T H.level) : G.Alternative T G.level :=
  ht.imp h.live h.exits

end Rescale
end SG.Game
