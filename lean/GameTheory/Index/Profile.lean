import GameTheory.Index.Stability
import GameTheory.Local.Stage

/-! Counting finite partitions of an isolated part, and application
to the product of action simplices. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {V X B : Type} [Fintype V] [MetricSpace X] [CompactSpace X]
    {f : X → X}

theorem Embedding.index_sum (e : SG.Embedding X V) (hf : Continuous f)
    (A : B → X → Prop) (s : Finset B) (ha : ∀ i ∈ s, Part (fixed f) (A i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, ∀ x, f x = x → A i x → A j x → i = j) :
    Part (fixed f) (fun x => ∃ i ∈ s, A i x) ∧
    e.index f (fun x => ∃ i ∈ s, A i x) = ∑ i ∈ s, e.index f (A i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.not_mem_empty, false_and, exists_false, sum_empty]
    exact ⟨Part.empty _,e.index_zero hf fun _ _ => id⟩
  | @insert i s hi ih =>
    have hs : s ⊆ insert i s := Finset.subset_insert _ _
    obtain ⟨hp,hh⟩ := ih (fun j hj => ha j (hs hj))
      (fun j hj k hk => hd _ (hs hj) _ (hs hk))
    have he : (fun x => ∃ j ∈ insert i s, A j x) =
        (fun x => A i x ∨ ∃ j ∈ s, A j x) := by
      ext x; simp
    have h₁ := ha i (Finset.mem_insert_self i s)
    rw [he,sum_insert hi]
    refine ⟨h₁.union hp,?_⟩
    rw [← hh]
    apply e.index_add hf h₁ hp
    rintro x hx ha' ⟨j,hj,hj'⟩
    exact hi ((hd i (Finset.mem_insert_self i s) j (hs hj) x hx ha' hj') ▸ hj)

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]

def clamp (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 r),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_continuous : Continuous clamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

@[simp] theorem clamp_in (r : unitInterval) : clamp r.val = r := by
  apply Subtype.ext
  exact (congrArg (max (0:ℝ)) (min_eq_right r.property.2)).trans (max_eq_right r.property.1)

def profileChart (x₀ : Profile A) : SG.Embedding (Profile A) (Σ i, A i) where
  put x j := (x j.1).val j.2
  get u i := (x₀ i).retract (fun b => clamp (u ⟨i,b⟩))
  forward := continuous_pi fun j => (continuous_apply j.2).comp
    (continuous_subtype_val.comp (continuous_apply j.1))
  back := continuous_pi fun i => (Law.continuous_retract (x₀ i)).comp
    (continuous_pi fun b => clamp_continuous.comp (continuous_apply (Sigma.mk (β := A) i b)))
  inverse := by
    intro x
    funext i
    change (x₀ i).retract (fun b => clamp ((x i).embed b).val) = _
    simp only [clamp_in,Law.retract_embed]
  bounds := fun x i => ⟨(x i.1).nn _,(x i.1).le_one _⟩

variable [∀ i, Nonempty (A i)]
def playerChart (A : I → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] :=
  profileChart (point (Classical.arbitrary (Joint A)))

theorem profile_fixed {f : Profile A → Profile A} (hf : Continuous f) : ∃ x, f x = x := by
  obtain ⟨x,hx,_⟩ := (playerChart A).index_exists (A := fun _ => True) hf
    (by rw [(playerChart A).index_full hf (point (Classical.arbitrary (Joint A)))]; exact one_ne_zero)
  exact ⟨x,hx⟩

namespace Game
variable {S Z : Type} [DecidableEq I] [Fintype S] (G : Game S A)

def stageMap (s : S) (z : S → I → ℝ) (x : Profile A) :=
  adjust x (G.compare s x z)

omit [∀ i, Nonempty (A i)] in
theorem stage_fixed {s : S} {z : S → I → ℝ} {x : Profile A} :
    G.stageMap s z x = x ↔ G.Nash s x z := ⟨nash_of_fixed,Nash.fixed⟩

omit [∀ i, Nonempty (A i)] in
theorem stage_continuous [TopologicalSpace Z] (s : S) {z : Z → S → I → ℝ}
    {x : Z → Profile A} (hz : Continuous z) (hx : Continuous x) :
    Continuous fun y => G.stageMap s (z y) (x y) := by
  apply continuous_adjust hx
  intro i b
  exact continuous_iff_continuousAt.mpr fun _ =>
    G.compare_limit s hx.continuousAt.tendsto hz.continuousAt.tendsto i b

omit [∀ i, Nonempty (A i)] in
theorem stage_map (s : S) (z : S → I → ℝ) : Continuous (G.stageMap s z) :=
  G.stage_continuous s continuous_const continuous_id

theorem nash_exists (s : S) (z : S → I → ℝ) : ∃ x, G.Nash s x z := by
  obtain ⟨x,hx⟩ := profile_fixed (G.stage_map s z)
  exact ⟨x,G.stage_fixed.mp hx⟩

end Game
end SG
