import GameTheory.Law
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! A common, positive, compactly supported smoothing operator. The minus
sign in the integral is the convolution convention used in mathlib. -/
noncomputable section
open MeasureTheory Function Finset
namespace SG
variable {I B : Type} [Fintype I] [Fintype B]

abbrev Kernel (I : Type) [Fintype I] := ContDiffBump (0 : I → ℝ)
namespace Kernel
variable (φ : Kernel I) {f g : (I → ℝ) → ℝ}

def avg (f : (I → ℝ) → ℝ) : ℝ := ∫ h, φ.normed volume h * f (-h)

theorem integrable (hf : Continuous f) :
    Integrable (fun h => φ.normed volume h * f (-h)) := by
  apply (φ.continuous_normed.mul (hf.comp continuous_neg)).integrable_of_hasCompactSupport
  exact φ.hasCompactSupport_normed.mul_right

@[simp] theorem const (c : ℝ) : φ.avg (fun _ => c) = c := by
  rw [avg,integral_mul_const,φ.integral_normed,one_mul]

theorem add (hf : Continuous f) (hg : Continuous g) :
    φ.avg (fun h => f h + g h) = φ.avg f + φ.avg g := by
  simp only [avg,mul_add]
  exact integral_add (φ.integrable hf) (φ.integrable hg)

theorem mono (hf : Continuous f) (hg : Continuous g)
    (h : ∀ d, ‖d‖ ≤ φ.rOut → f d ≤ g d) : φ.avg f ≤ φ.avg g := by
  apply integral_mono (φ.integrable hf) (φ.integrable hg)
  intro d
  by_cases hd : φ.normed volume d = 0
  · simp [hd]
  apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed d)
  apply h
  have hi : d ∈ support (φ.normed volume) := hd
  rw [φ.support_normed_eq,Metric.mem_ball,dist_zero_right] at hi
  simpa only [norm_neg] using hi.le

theorem exchange (p : Law B) {u : B → (I → ℝ) → ℝ} (hu : ∀ a, Continuous (u a)) :
    φ.avg (fun h => p.avg (fun a => u a h)) = p.avg (fun a => φ.avg (u a)) := by
  simp only [avg, Law.avg, mul_sum]
  have hh (a : B) : Integrable (fun h => φ.normed volume h * (p.val a * u a (-h))) :=
    φ.integrable (continuous_const.mul (hu a))
  rw [integral_finset_sum _ (fun a _ => hh a)]
  apply sum_congr rfl
  intro a _
  simp only [mul_left_comm (φ.normed volume _) (p.val a),integral_const_mul]

def smooth (f : (I → ℝ) → ℝ) (x : I → ℝ) := φ.avg (fun h => f (x+h))

theorem regular (hf : Continuous f) : ContDiff ℝ 2 (φ.smooth f) := by
  have he : φ.smooth f = convolution (φ.normed volume) f
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
    ext x
    simp only [smooth,avg,convolution_mul,sub_eq_add_neg]
  rw [he]
  exact φ.hasCompactSupport_normed.contDiff_convolution_left (n := 2)
    (ContinuousLinearMap.mul ℝ ℝ) φ.contDiff_normed hf.locallyIntegrable

end Kernel
end SG
