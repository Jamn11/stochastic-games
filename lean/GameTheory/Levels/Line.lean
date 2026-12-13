import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import GameTheory.Curvature.Saddle

/-! One-dimensional estimates along straight lines. Two uses of the
real mean value theorem suffice for the local geometry of meetings. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] {x v : I → ℝ} {f : (I → ℝ) → ℝ} {t : ℝ}

def second (f : (I → ℝ) → ℝ) (x v : I → ℝ) := fderiv ℝ (fderiv ℝ f) x v v

theorem directional (hf : ContDiff ℝ 2 f) (v : I → ℝ) :
    ContDiff ℝ 1 (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

theorem directional_deriv (hf : ContDiff ℝ 2 f) (x u v : I → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ f y u) x v = fderiv ℝ (fderiv ℝ f) x v u := by
  have hd := (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable le_rfl x
  rw [fderiv_clm_apply hd (differentiableAt_const u)]
  simp

theorem continuous_second (hf : ContDiff ℝ 2 f) :
    Continuous (fun z : (I → ℝ) × (I → ℝ) => second f z.1 z.2) :=
  (((((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv
    le_rfl).comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)

omit [Fintype I] in
@[simp] theorem second_neg (f : (I → ℝ) → ℝ) (x v : I → ℝ) :
    second f x (-v) = second f x v := by simp [second]

theorem line_mvt (hf : Differentiable ℝ f) (x v : I → ℝ) (ht : 0 < t) :
    ∃ a ∈ Ioo (0:ℝ) t, f (x+t • v) - f x = fderiv ℝ f (x+a • v) v * t := by
  have hc : Continuous (fun a : ℝ => f (x + a • v)) := hf.continuous.comp (by fun_prop)
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope _ (fun a => fderiv ℝ f (x+a • v) v)
    ht hc.continuousOn (fun a _ => (hf _).hasFDerivAt.comp_hasDerivAt _ (line_hasDeriv x v a))
  simp only [zero_smul,add_zero,sub_zero] at he
  exact ⟨a,ha,((eq_div_iff ht.ne').mp he).symm⟩

theorem line_mvt₂ (hf : ContDiff ℝ 2 f) (x v : I → ℝ) (ht : 0 < t) :
    ∃ a ∈ Ioo (0:ℝ) t, ∃ b ∈ Ioo (0:ℝ) a,
      f (x+t • v) - f x = (fderiv ℝ f x v + second f (x+b • v) v * a) * t := by
  obtain ⟨a,ha,he⟩ := line_mvt (hf.differentiable (by norm_num)) x v ht
  obtain ⟨b,hb,he'⟩ := line_mvt ((directional hf v).differentiable le_rfl) x v ha.1
  rw [directional_deriv hf] at he'
  refine ⟨a,ha,b,hb,he.trans ?_⟩
  rw [second,← he',add_sub_cancel]

theorem line_fall (hf : ContDiff ℝ 2 f) (ht : 0 < t)
    (hd : ∀ a ∈ Ioo (0:ℝ) t, fderiv ℝ f (x+a • v) v < 0) : f (x+t • v) < f x := by
  obtain ⟨a,ha,he⟩ := line_mvt (hf.differentiable (by norm_num)) x v ht
  exact sub_neg.mp (he.trans_lt (mul_neg_of_neg_of_pos (hd a ha) ht))

theorem line_fall₂ (hf : ContDiff ℝ 2 f) (ht : 0 < t) (hd : fderiv ℝ f x v ≤ 0)
    (hh : ∀ a ∈ Ioo (0:ℝ) t, second f (x+a • v) v < 0) : f (x+t • v) < f x := by
  obtain ⟨a,ha,b,hb,he⟩ := line_mvt₂ hf x v ht
  exact sub_neg.mp (he.trans_lt (mul_neg_of_neg_of_pos
    (add_neg_of_nonpos_of_neg hd (mul_neg_of_neg_of_pos (hh b ⟨hb.1,hb.2.trans ha.2⟩) ha.1)) ht))

theorem line_rise (hf : ContDiff ℝ 2 f) (ht : 0 < t)
    (hd : ∀ a ∈ Ioo (0:ℝ) t, 0 < fderiv ℝ f (x+a • v) v) : f x < f (x+t • v) := by
  obtain ⟨a,ha,he⟩ := line_mvt (hf.differentiable (by norm_num)) x v ht
  exact sub_pos.mp (he.symm ▸ mul_pos (hd a ha) ht)

theorem line_rise₂ (hf : ContDiff ℝ 2 f) (ht : 0 < t) (hd : 0 ≤ fderiv ℝ f x v)
    (hh : ∀ a ∈ Ioo (0:ℝ) t, 0 < second f (x+a • v) v) : f x < f (x+t • v) := by
  obtain ⟨a,ha,b,hb,he⟩ := line_mvt₂ hf x v ht
  rw [← sub_pos,he]
  exact mul_pos (add_pos_of_nonneg_of_pos hd (mul_pos (hh b ⟨hb.1,hb.2.trans ha.2⟩) ha.1)) ht

end SG
