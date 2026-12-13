import GameTheory.Alternative.Induction

/-! Next-state credits, comparisons, and support of product moves. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]

theorem Law.positive_avg {p : Law S} {f : S → ℝ} (hn : ∀ t, 0 ≤ f t) :
    0 < p.avg f ↔ ∃ t, 0 < p.val t ∧ 0 < f t := by
  refine ⟨fun h => ?_,fun ⟨t,ht,hh⟩ => p.pos_term hn ht hh⟩
  by_contra! hh
  exact h.not_le (p.upper_pos hh)

omit [Fintype I] in
def force (x : Profile A) (i : I) (a : A i) := update x i (Law.dirac a)
omit [Fintype I] in
theorem force_limit {l : Filter Z} {x : Z → Profile A} {y : Profile A}
    (h : Tendsto x l (𝓝 y)) (i : I) (b : A i) :
    Tendsto (fun z => force (x z) i b) l (𝓝 (force y i b)) :=
  update_limit h _ _

namespace Game
variable (G : Game S A) {T D : Set S} {s t : S} {x : Profile A} {z : S → I → ℝ}
  {v : I → ℝ} {l : Filter Z}

theorem trans_expand (s : S) (x : Profile A) (i : I) (f : S → ℝ) :
    (G.trans s x).avg f = (x i).avg (fun b => (G.trans s (force x i b)).avg f) := by
  simp only [trans_avg,force]
  exact joint_expand _ i _

theorem trans_update (s : S) (x : Profile A) (i : I) (p : Law (A i)) (f : S → ℝ) :
    (G.trans s (update x i p)).avg f = p.avg (fun b => (G.trans s (force x i b)).avg f) := by
  simp only [trans_avg,force]
  exact joint_update _ i p _

theorem trans_pos :
    0 < (G.trans s x).val t ↔ ∃ a, 0 < (joint x).val a ∧ 0 < (G.q s a).val t :=
  Law.positive_avg fun a => (G.q s a).nn t

theorem trans_force {i : I} {b : A i} (hb : 0 < (x i).val b)
    (ht : 0 < (G.trans s (force x i b)).val t) : 0 < (G.trans s x).val t := by
  obtain ⟨a,ha,hh⟩ := G.trans_pos.mp ht
  have hd := joint_dirac _ _ _ ha
  exact G.trans_pos.mpr ⟨a,joint_pos_of_supported ha (hd.symm ▸ hb),hh⟩

theorem stays_iff : G.Stays D s x ↔ ∀ t, 0 < (G.trans s x).val t → t ∈ D := by
  constructor
  · intro h t ht
    obtain ⟨a,ha,hh⟩ := G.trans_pos.mp ht
    exact h a ha t hh
  exact fun h a ha t ht => h t (G.trans_pos.mpr ⟨a,ha,ht⟩)

theorem trans_limit (s : S) {w : Z → Profile A} (h : Tendsto w l (𝓝 x)) :
    Tendsto (fun k => G.trans s (w k)) l (𝓝 (G.trans s x)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro t
  exact Law.tendsto_fixed (joint_limit h) (fun a => (G.q s a).val t)

def earn (s : S) (x : Profile A) (z : S → I → ℝ) (i : I) :=
  (G.trans s x).avg (fun t => z t i)

def compare (s : S) (x : Profile A) (z : S → I → ℝ) : Score A :=
  fun i b => G.earn s (force x i b) z i

def Nash (s : S) (x : Profile A) (z : S → I → ℝ) :=
  ∀ i b, G.compare s x z i b ≤ G.earn s x z i

def scores (s : S) (x : Profile A) (z : S → I → ℝ) : Score A :=
  fun i b => G.compare s x z i b - G.earn s x z i

theorem compare_avg (s : S) (x : Profile A) (z : S → I → ℝ) (i : I) :
    (x i).avg (G.compare s x z i) = G.earn s x z i :=
  (G.trans_expand s x i _).symm

theorem scores_avg (s : S) (x : Profile A) (z : S → I → ℝ) (i : I) :
    (x i).avg (G.scores s x z i) = 0 := by
  unfold scores
  rw [Law.sub,Law.const,compare_avg,sub_self]

theorem earn_limit (s : S) {w : Z → Profile A} (h : Tendsto w l (𝓝 x))
    {u : Z → S → I → ℝ} (hu : Tendsto u l (𝓝 z)) :
    Tendsto (fun k => G.earn s (w k) (u k)) l (𝓝 (G.earn s x z)) :=
  tendsto_pi_nhds.mpr fun i => Law.tendsto (G.trans_limit s h)
    fun t => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hu t) i

theorem compare_limit (s : S) {w : Z → Profile A} (h : Tendsto w l (𝓝 x))
    {u : Z → S → I → ℝ} (hu : Tendsto u l (𝓝 z)) (i : I) (b : A i) :
    Tendsto (fun k => G.compare s (w k) (u k) i b) l (𝓝 (G.compare s x z i b)) :=
  tendsto_pi_nhds.mp (G.earn_limit s (force_limit h i b) hu) i

variable {G}

theorem test_iff {e : ℝ} : G.Test z s x v e ↔ ∀ i b, G.compare s x z i b ≤ v i + e := by
  simp only [Test,compare,earn,trans_avg,force]

theorem Nash.support (h : G.Nash s x z) (i : I) {b : A i} (hb : 0 < (x i).val b) :
    G.compare s x z i b = G.earn s x z i := by
  rw [← G.compare_avg s x z i]
  exact (x i).on_support (fun a => (h i a).trans_eq (G.compare_avg _ _ _ _).symm) hb

theorem Nash.fixed (h : G.Nash s x z) : adjust x (G.compare s x z) = x :=
  (adjust_fixed _ _).mpr fun i b => (h i b).trans_eq (G.compare_avg _ _ _ _).symm

theorem nash_of_fixed (h : adjust x (G.compare s x z) = x) : G.Nash s x z :=
  fun i b => ((adjust_fixed _ _).mp h i b).trans_eq (G.compare_avg _ _ _ _)

theorem Stays.support (h : G.Stays D s x) {t : S} (ht : 0 < (G.trans s x).val t) : t ∈ D :=
  G.stays_iff.mp h t ht

theorem Stays.force {i : I} {b : A i} (h : G.Stays D s x) (hb : 0 < (x i).val b) :
    G.Stays D s (SG.force x i b) :=
  G.stays_iff.mpr fun _ ht => h.support (G.trans_force hb ht)

theorem Stays.earn (h : G.Stays D s x) (hz : ∀ t ∈ D, z t = v) : G.earn s x z = v := by
  ext i
  unfold Game.earn
  rw [← (G.trans s x).const (v i)]
  exact Law.cong _ fun t ht => congrFun (hz t (h.support ht)) i

theorem Stays.mono (h : G.Stays D s x) (hd : D ⊆ T) : G.Stays T s x :=
  fun a ha t ht => hd (h a ha t ht)

end Game
end SG
