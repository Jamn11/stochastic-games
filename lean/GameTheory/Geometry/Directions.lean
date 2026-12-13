import GameTheory.Geometry.Minimum

/-! Coordinate derivatives, restrictions to affine faces, and
differentiation of stationary values with respect to the tilt. -/
noncomputable section
open Set Filter Topology Function Finset
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "E" => I → ℝ

def axis (i : I) : E := Pi.single i 1
omit [Fintype I] in
@[simp] theorem axis_self (i : I) : axis i i = 1 := Pi.single_eq_same _ _
omit [Fintype I] in
theorem axis_apply (i j : I) : axis i j = if j = i then 1 else 0 := Pi.single_apply _ _ _

def grad (f : (E) → ℝ) (x : E) (i : I) := fderiv ℝ f x (axis i)

theorem sum_axes (v : E) : ∑ i, v i • axis i = v := by
  ext j
  simp [Finset.sum_apply,axis_apply]

theorem deriv_axes (f : (E) → ℝ) (x v : E) :
    fderiv ℝ f x v = ∑ i, v i * grad f x i := by
  nth_rw 1 [← sum_axes v]
  simp only [map_sum,map_smul,smul_eq_mul,grad]

theorem grad_reg {f : (E) → ℝ} (h : ContDiff ℝ 2 f) (i : I) :
    ContDiff ℝ 1 (fun x => grad f x i) :=
  (h.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

omit [DecidableEq I] in
theorem line_hasDeriv (x v : E) (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x

omit [DecidableEq I] in
theorem along {f : (E) → ℝ} (x v : E) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have ha : DifferentiableAt ℝ f (x + (0:ℝ) • v) := by simpa
  simpa only [zero_smul,add_zero,Function.comp_def] using
    ha.hasFDerivAt.comp_hasDerivAt 0 (line_hasDeriv x v 0)

namespace Tilt
open Moment

def adjust (f : (E) → ℝ) (b x : E) := f x + linear b x

omit [DecidableEq I] in
theorem adjust_reg {f : (E) → ℝ} (h : ContDiff ℝ 2 f) (b : E) :
    ContDiff ℝ 2 (adjust f b) :=
  h.add (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i))

omit [DecidableEq I] in
theorem adjust_deriv {f : (E) → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (b v : E) :
    fderiv ℝ (adjust f b) x v = fderiv ℝ f x v + linear b v := by
  have hl : HasFDerivAt (linear b)
      (∑ i, b i • (ContinuousLinearMap.proj i : (E) →L[ℝ] ℝ)) x :=
    HasFDerivAt.sum (A := fun (i : I) (y : E) => b i * y i)
      (A' := fun i => b i • (ContinuousLinearMap.proj i : (E) →L[ℝ] ℝ))
      fun i _ => (hasFDerivAt_apply i x).const_mul (b i)
  unfold adjust
  rw [(hf.hasFDerivAt.add hl).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,linear]

theorem grad_adjust {f : (E) → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (b : E) (i : I) :
    grad (adjust f b) x i = grad f x i + b i := by
  unfold grad
  rw [adjust_deriv hf]
  simp [linear,axis_apply]

def mask (J : Set I) (c x : E) (i : I) := if i ∈ J then x i else c i

def Fixed (J : Set I) (c x : E) : Prop := ∀ i ∉ J, x i = c i
def Free (J : Set I) (v : E) := Fixed J 0 v
def Stationary (f : (E) → ℝ) (J : Set I) (x : E) : Prop := ∀ i ∈ J, grad f x i = 0

omit [DecidableEq I] in
theorem mask_reg (J : Set I) (c : E) : ContDiff ℝ 2 (mask J c) := by
  apply contDiff_pi.mpr
  intro i
  by_cases h : i ∈ J
  · simp only [mask,if_pos h]; exact contDiff_apply ℝ ℝ i
  simp only [mask,if_neg h]
  exact contDiff_const

omit [Fintype I] [DecidableEq I] in
theorem mask_eq {J : Set I} {c x : E} (h : Fixed J c x) : mask J c x = x := by
  ext i
  unfold mask
  split
  · rfl
  next hi => exact (h i hi).symm

theorem Stationary.zero {J : Set I} {x v : E} {f : (E) → ℝ}
    (h : Stationary f J x) (hv : Free J v) : fderiv ℝ f x v = 0 := by
  rw [deriv_axes]
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ J
  · rw [h i hi,mul_zero]
  rw [hv i hi,Pi.zero_apply,zero_mul]

omit [DecidableEq I] in
theorem fixed_deriv {J : Set I} {c b : E} {u : (E) → E} (hu : DifferentiableAt ℝ u b)
    (hf : ∀ d, Fixed J c (u d)) (v : E) : Free J (fderiv ℝ u b v) := by
  intro i hi
  have hh := (hasFDerivAt_apply i (u b)).comp b hu.hasFDerivAt
  have he : (fun x : E => x i) ∘ u = fun _ => c i := funext fun d => hf d i hi
  rw [he] at hh
  have hm := congrArg (fun l : (E) →L[ℝ] ℝ => l v)
    (hh.unique (hasFDerivAt_const (c i) b))
  exact hm

omit [DecidableEq I] in
theorem moving_linear {b : E} {u : (E) → E} (hu : DifferentiableAt ℝ u b) (v : E) :
    fderiv ℝ (fun d => linear d (u d)) b v = linear b (fderiv ℝ u b v) + linear v (u b) := by
  let e := fun i => (ContinuousLinearMap.proj i : (E) →L[ℝ] ℝ)
  have hc (i : I) : HasFDerivAt (fun d => u d i) ((e i).comp (fderiv ℝ u b)) b := by
    exact (hasFDerivAt_apply (𝕜 := ℝ) i (u b)).comp b hu.hasFDerivAt
  have hl : HasFDerivAt (fun d => linear d (u d))
      (∑ i, (b i • (e i).comp (fderiv ℝ u b) + u b i • e i)) b :=
    HasFDerivAt.sum (A := fun i d => d i * u d i) (A' := fun i =>
      b i • (e i).comp (fderiv ℝ u b) + u b i • e i) fun i _ =>
        (hasFDerivAt_apply (𝕜 := ℝ) i b).mul (hc i)
  rw [hl.fderiv]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,e,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,linear,sum_add_distrib,mul_comm (u b _)]

theorem envelope {f : (E) → ℝ} (h : ContDiff ℝ 2 f) {J : Set I} {c b : E}
    {u : (E) → E} (hu : DifferentiableAt ℝ u b)
    (hf : ∀ d, Fixed J c (u d)) (hs : Stationary (adjust f b) J (u b)) (i : I) :
    grad (fun d => adjust f d (u d)) b i = u b i := by
  have hd := h.differentiable (by norm_num) (u b)
  have hL : DifferentiableAt ℝ (fun d => linear d (u d)) b := by
    unfold linear
    fun_prop
  have he := hs.zero (fixed_deriv hu hf (axis i))
  rw [adjust_deriv hd] at he
  unfold grad adjust
  have hdv := ((hd.hasFDerivAt.comp b hu.hasFDerivAt).add hL.hasFDerivAt).fderiv
  simp only [comp_apply] at hdv
  rw [hdv,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,moving_linear hu,
    ← add_assoc,he,zero_add]
  simp [linear,axis_apply]

end Tilt
end SG
