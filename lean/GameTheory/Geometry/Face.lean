import Mathlib.Analysis.Calculus.Deriv.Prod
import GameTheory.Geometry.Regular
import GameTheory.Geometry.Directions

/-! Affine faces are treated in the original ambient space by carrying
through dummy coordinates. Adding one extra partial-derivative condition
makes the test map independent of one dummy variable. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Tilt
variable {I : Type} [Fintype I] [DecidableEq I]
variable {f g : ((I → ℝ)) → ℝ} {x y c b : (I → ℝ)} {J K : Set I}

def test (f : ((I → ℝ)) → ℝ) (J : Set I) (c : (I → ℝ)) (K : Set I) (u : (I → ℝ)) (i : I) :=
  if i ∈ K then -grad f (mask J c u) i else u i

theorem test_reg (hf : ContDiff ℝ 2 f) (J : Set I) (c : (I → ℝ)) (K : Set I) :
    ContDiff ℝ 1 (test f J c K) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i ∈ K
  · simp only [test,if_pos hi]
    exact ((grad_reg hf i).comp ((mask_reg J c).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2))).neg
  simp only [test,if_neg hi]
  exact contDiff_apply ℝ ℝ i

omit [Fintype I] [DecidableEq I] in
theorem mask_lift (hx : Fixed J c x) (b : (I → ℝ)) : mask J c (mask J b x) = x := by
  ext i
  by_cases hi : i ∈ J
  · simp only [mask,if_pos hi]
  simp only [mask,if_neg hi,hx i hi]

theorem test_eq (hf : ContDiff ℝ 2 f) (hx : Fixed J c x)
    (hs : Stationary (adjust f b) K x) (hk : J ⊆ K) :
    test f J c K (mask J b x) = b := by
  ext i
  by_cases hi : i ∈ K
  · have hh := hs i hi
    rw [grad_adjust (hf.differentiable (by norm_num) x)] at hh
    rw [test,if_pos hi,mask_lift hx]
    linarith
  simp only [test,if_neg hi,mask,if_neg (mt (@hk i) hi)]

theorem test_trivial (hf : ContDiff ℝ 2 f) {u v : (I → ℝ)} (hr : Regular (test f J c K) u)
    (h : HasDerivAt (fun t : ℝ => test f J c K (u + t • v)) 0 0) : v = 0 := by
  have hd := ((test_reg hf J c K).differentiable le_rfl (u + (0:ℝ) • v)).hasFDerivAt
    |>.comp_hasDerivAt 0 (line_hasDeriv u v 0)
  have he := hd.unique h
  apply hr.injective
  simpa only [zero_smul,add_zero,map_zero] using he

theorem extra (hf : ContDiff ℝ 2 f) {u : (I → ℝ)} (hr : Regular (test f J c K) u) : K ⊆ J := by
  intro i hi
  by_contra hn
  have he (t : ℝ) : test f J c K (u + t • axis i) = test f J c K u := by
    have hh : mask J c (u + t • axis i) = mask J c u := by
      ext j
      by_cases hj : j = i
      · subst j; simp [mask,hn]
      simp [mask,axis_apply,hj]
    ext j
    by_cases hj : j = i
    · subst j; simp [test,hh,hi]
    simp [test,hh,axis_apply,hj]
  have heq := test_trivial (v := axis i) hf hr (by
    simp only [he]
    exact hasDerivAt_const _ _)
  have := congrFun heq i
  simp at this

def Nondegenerate (f : ((I → ℝ)) → ℝ) (J : Set I) (x : (I → ℝ)) :=
  ∀ v, Free J v → (∀ i ∈ J, fderiv ℝ (fun z => grad f z i) x v = 0) → v = 0

theorem nondegenerate (hf : ContDiff ℝ 2 f) (hx : Fixed J c x)
    (hr : Regular (test f J c J) (mask J b x)) : Nondegenerate (adjust f b) J x := by
  intro v hv hz
  have he (t : ℝ) : mask J c (mask J b x + t • v) = x + t • v := by
    ext i
    by_cases hi : i ∈ J
    · simp [mask,hi]
    simp [mask,hi,hv i hi,hx i hi]
  apply test_trivial hf hr
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i ∈ J
  · have hh := along x v ((grad_reg (adjust_reg hf b) i).differentiable le_rfl x)
    rw [hz i hi] at hh
    have he' (t : ℝ) : test f J c J (mask J b x + t • v) i =
        -(grad (adjust f b) (x+t • v) i) + b i := by
      rw [test,if_pos hi,he,grad_adjust (hf.differentiable (by norm_num) _)]
      ring
    simp only [he',Pi.zero_apply]
    simpa only [neg_zero] using hh.neg.add_const (b i)
  simp only [test,if_neg hi,Pi.add_apply,Pi.smul_apply,hv i hi,Pi.zero_apply,smul_zero,add_zero]
  exact hasDerivAt_const _ _

structure Good (f : ((I → ℝ)) → ℝ) (J : Set I) (c : (I → ℝ)) : Prop where
  nonsingular : ∀ x, Fixed J c x → Stationary f J x → Nondegenerate f J x
  transverse : ∀ x, Fixed J c x → Stationary f J x → ∀ i ∉ J, grad f x i ≠ 0
  isolated : ∀ x, Fixed J c x → Stationary f J x →
    ∀ᶠ y in 𝓝 x, Fixed J c y → Stationary f J y → y = x

theorem good_residual (hf : ContDiff ℝ 2 f) (J : Set I) (c : (I → ℝ)) :
    ∀ᶠ b in residual ((I → ℝ)), Good (adjust f b) J c := by
  have hr : ∀ᶠ b in residual ((I → ℝ)), ∀ K : Set I, ∀ u, test f J c K u = b →
      Regular (test f J c K) u := eventually_all.mpr fun K => regular_residual (test_reg hf J c K)
  filter_upwards [hr] with b hb
  constructor
  · intro x hx hs
    exact nondegenerate hf hx (hb J _ (test_eq hf hx hs Subset.rfl))
  · intro x hx hs i hi hn
    have hh : Stationary (adjust f b) (insert i J) x := by
      intro j hj
      rcases hj with rfl|hj
      · exact hn
      exact hs j hj
    have he := hb _ _ (test_eq hf hx hh (subset_insert _ _))
    exact hi (extra hf he (mem_insert _ _))
  intro x hx hs
  have he := test_eq hf hx hs Subset.rfl
  have hl := (hb J _ he).isolated (test_reg hf J c J)
  filter_upwards [(mask_reg J b).continuous.continuousAt.eventually hl] with y hy
  intro hy' hst
  have hi := hy ((test_eq hf hy' hst Subset.rfl).trans he.symm)
  exact (mask_lift hy' b).symm.trans ((congrArg (mask J c) hi).trans (mask_lift hx b))

end SG.Tilt
