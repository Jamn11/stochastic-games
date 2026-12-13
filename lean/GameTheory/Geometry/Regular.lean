import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Baire.CompleteMetrizable

/-! Regular parameters and countably many inverse charts. Equal values
of two continuous local branches at a residual parameter imply that the
two values coincide locally. This gives a category argument for the
distinct-value requirement of the generic linear term. -/
noncomputable section
open Filter Topology Set MeasureTheory Function Metric
open scoped Classical
namespace SG.Tilt
variable {I : Type} [Fintype I]
local notation "E" => I → ℝ

def Regular (P : (E) → E) (x : E) := (fderiv ℝ P x).det ≠ 0

theorem regular_residual {P : (E) → E} (h : ContDiff ℝ 1 P) :
    ∀ᶠ b in residual (E), ∀ x, P x = b → Regular P x := by
  let D (n : ℕ) := closedBall (0 : E) n ∩ {x | (fderiv ℝ P x).det = 0}
  have hd (n : ℕ) : (P '' D n)ᶜ ∈ residual (E) := by
    have hc : IsCompact (D n) := (isCompact_closedBall _ _).inter_right
      (isClosed_eq (ContinuousLinearMap.continuous_det.comp (h.continuous_fderiv le_rfl))
        continuous_const)
    have hn : volume (P '' D n) = 0 :=
      addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ P)
        volume (fun x _ => ((h.differentiable le_rfl) x).hasFDerivAt.hasFDerivWithinAt)
        (fun _ hx => hx.2)
    apply residual_of_dense_open (hc.image h.continuous).isClosed.isOpen_compl
    rw [← interior_eq_empty_iff_dense_compl]
    by_contra hh
    exact isOpen_interior.measure_ne_zero volume (nonempty_iff_ne_empty.mpr hh)
      (measure_mono_null interior_subset hn)
  have hall : ∀ᶠ b in residual (E), ∀ n, b ∉ P '' D n :=
    eventually_countable_forall.mpr hd
  filter_upwards [hall] with b hb
  intro x hx hs
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  exact hb n ⟨x,⟨mem_closedBall.mpr (by simpa only [dist_zero_right] using hn.le),hs⟩,hx⟩

theorem regular_equiv {P : (E) → E} {x : E} (h : ContDiff ℝ 1 P) (hx : Regular P x) :
    ∃ L : (E) ≃L[ℝ] (E), HasStrictFDerivAt P (L : (E) →L[ℝ] (E)) x :=
  ⟨(LinearMap.equivOfDetNeZero (fderiv ℝ P x).toLinearMap hx).toContinuousLinearEquiv,
    h.hasStrictFDerivAt le_rfl⟩

theorem Regular.injective {P : (E) → E} {x : E} (hx : Regular P x) :
    Injective (fderiv ℝ P x) :=
  (LinearMap.equivOfDetNeZero (fderiv ℝ P x).toLinearMap hx).injective

theorem Regular.isolated {P : (E) → E} {x : E} (hx : Regular P x) (h : ContDiff ℝ 1 P) :
    ∀ᶠ y in 𝓝 x, P y = P x → y = x := by
  obtain ⟨L,hl⟩ := regular_equiv h hx
  filter_upwards [hl.eventually_left_inverse] with y hy
  intro he
  rw [he,hl.localInverse_apply_image] at hy
  exact hy.symm

theorem charts {P : (E) → E} (h : ContDiff ℝ 1 P) :
    ∃ D : Set ((E) → E), D.Countable ∧ ∀ x, Regular P x → ∃ g ∈ D,
      g (P x) = x ∧ DifferentiableAt ℝ g (P x) ∧ ∀ᶠ b in 𝓝 (P x), ContinuousAt g b := by
  let S := {x | Regular P x}
  choose L hL using fun x : S => regular_equiv h x.property
  let e (x : S) := (hL x).toPartialHomeomorph P
  have hc : S ⊆ ⋃ x : S, (e x).source :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(hL _).mem_toPartialHomeomorph_source⟩
  obtain ⟨s,hs,ht⟩ := (HereditarilyLindelof_LindelofSets S).elim_countable_subcover
    (fun x => (e x).source) (fun x => (e x).open_source) hc
  let g : S → (E) → E := fun x => (e x).symm
  refine ⟨g '' s,hs.image g,?_⟩
  intro x hx
  obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp (ht hx)
  have h' := (e i).map_source hix
  obtain ⟨M,hM⟩ := regular_equiv h hx
  refine ⟨g i,mem_image_of_mem _ hi,(e i).left_inv hix,?_,?_⟩
  · exact (hM.to_local_left_inverse ((e i).eventually_left_inverse hix)).differentiableAt
  · exact ((e i).open_target.eventually_mem h').mono (fun _ hb => (e i).continuousAt_symm hb)

omit [Fintype I] in
theorem tie (f g : (E) → ℝ) :
    ∀ᶠ b in residual (E), f b = g b → (∀ᶠ x in 𝓝 b, ContinuousAt f x) →
      (∀ᶠ x in 𝓝 b, ContinuousAt g x) → f =ᶠ[𝓝 b] g := by
  let D := closure {x | f x = g x}
  have ho : (frontier D)ᶜ ∈ residual (E) := residual_of_dense_open isClosed_frontier.isOpen_compl
    (interior_eq_empty_iff_dense_compl.mp (interior_frontier isClosed_closure))
  filter_upwards [ho] with b hb
  intro he hf hg
  have hm : b ∈ interior D := by
    by_contra hn
    apply hb
    rw [(show IsClosed D from isClosed_closure).frontier_eq]
    exact ⟨subset_closure he,hn⟩
  filter_upwards [hf,hg,mem_interior_iff_mem_nhds.mp hm] with x hfx hgx hdx
  exact tendsto_nhds_unique_of_frequently_eq hfx hgx (mem_closure_iff_frequently.mp hdx)

theorem branch_collision {P Q : (E) → E} (hp : ContDiff ℝ 1 P) (hq : ContDiff ℝ 1 Q)
    (u v : (E) → (E) → ℝ)
    (hu : Continuous (fun z : (E) × (E) => u z.1 z.2))
    (hv : Continuous (fun z : (E) × (E) => v z.1 z.2)) :
    ∀ᶠ b in residual (E), ∀ x y, P x = b → Q y = b → u b x = v b y →
      ∃ f g : (E) → E, f b = x ∧ g b = y ∧ DifferentiableAt ℝ f b ∧
        DifferentiableAt ℝ g b ∧ (fun c => u c (f c)) =ᶠ[𝓝 b] (fun c => v c (g c)) := by
  obtain ⟨D,hD,hd⟩ := charts hp
  obtain ⟨D',hD',hd'⟩ := charts hq
  haveI := hD.to_subtype
  haveI := hD'.to_subtype
  have ht : ∀ᶠ b in residual (E), ∀ f : D, ∀ g : D',
      u b (f.val b) = v b (g.val b) →
      (∀ᶠ x in 𝓝 b, ContinuousAt (fun c => u c (f.val c)) x) →
      (∀ᶠ x in 𝓝 b, ContinuousAt (fun c => v c (g.val c)) x) →
      (fun c => u c (f.val c)) =ᶠ[𝓝 b] (fun c => v c (g.val c)) :=
    eventually_countable_forall.mpr fun f => eventually_countable_forall.mpr fun g =>
      tie (fun c => u c (f.val c)) (fun c => v c (g.val c))
  filter_upwards [ht,regular_residual hp,regular_residual hq] with b hb h₁ h₂
  intro x y hx hy he
  obtain ⟨f,hf,hfx,hdf,hcf⟩ := hd x (h₁ _ hx)
  obtain ⟨g,hg,hgy,hdg,hcg⟩ := hd' y (h₂ _ hy)
  rw [hx] at hfx hdf hcf
  rw [hy] at hgy hdg hcg
  refine ⟨f,g,hfx,hgy,hdf,hdg,hb ⟨f,hf⟩ ⟨g,hg⟩ ?_ ?_ ?_⟩
  · simpa only [hfx,hgy] using he
  · exact hcf.mono fun c hc => hu.continuousAt.comp (continuousAt_id.prodMk_nhds hc)
  · exact hcg.mono fun c hc => hv.continuousAt.comp (continuousAt_id.prodMk_nhds hc)

end SG.Tilt
