import GameTheory.Levels.Line

/-! The tangent cone of a box and the symmetric quadratic form on
the face that contains a given point in its relative interior. -/
noncomputable section
open Set Filter Topology Function Finset
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] [DecidableEq I] {x v l u y : I → ℝ} {J : Set I}
  {f : (I → ℝ) → ℝ}

structure Inward (l u x v : I → ℝ) : Prop where
  lo : ∀ i, x i = l i → 0 ≤ v i
  hi : ∀ i, x i = u i → v i ≤ 0

omit [Fintype I] [DecidableEq I] in
theorem toward (hy : y ∈ Icc l u) : Inward l u x (y-x) :=
  ⟨fun i he => sub_nonneg.mpr (he.trans_le (hy.1 i)),
    fun i he => sub_nonpos.mpr ((hy.2 i).trans_eq he.symm)⟩

omit [Fintype I] [DecidableEq I] in
theorem Inward.scale (h : Inward l u x v) {r : ℝ} (hr : 0 ≤ r) : Inward l u x (r • v) :=
  ⟨fun i he => mul_nonneg hr (h.lo i he),fun i he => mul_nonpos_of_nonneg_of_nonpos hr (h.hi i he)⟩

omit [Fintype I] [DecidableEq I] in
theorem inward_closed (l u x : I → ℝ) : IsClosed {v | Inward l u x v} := by
  simp only [show ∀ v, Inward l u x v ↔ (∀ i, x i = l i → 0 ≤ v i) ∧
    (∀ i, x i = u i → v i ≤ 0) from fun _ => ⟨fun h => ⟨h.lo,h.hi⟩,fun h => ⟨h.1,h.2⟩⟩,
    setOf_and,setOf_forall]
  exact (isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply i) continuous_const)

omit [Fintype I] in
theorem Constrained.term (hc : Constrained f l u x) (hx : x ∈ Icc l u)
    (hv : Inward l u x v) (i : I) : 0 ≤ v i * grad f x i := by
  rcases lt_trichotomy 0 (v i) with h|h|h
  · exact mul_nonneg h.le (hc.plus i ((hx.2 i).lt_of_ne fun he => h.not_le (hv.hi i he)))
  · rw [← h,zero_mul]
  exact mul_nonneg_of_nonpos_of_nonpos h.le
    (hc.minus i ((hx.1 i).lt_of_ne fun he => h.not_le (hv.lo i he.symm)))

theorem Constrained.derivative (hc : Constrained f l u x) (hx : x ∈ Icc l u)
    (hv : Inward l u x v) : 0 ≤ fderiv ℝ f x v := by
  rw [deriv_axes]; exact sum_nonneg fun i _ => hc.term hx hv i

theorem Constrained.free (hc : Constrained f l u x) (hx : x ∈ Icc l u)
    (ht : ∀ i ∉ freeAt l u x, grad f x i ≠ 0) (hv : Inward l u x v)
    (he : fderiv ℝ f x v = 0) : Tilt.Free (freeAt l u x) v := by
  intro i hi
  rw [deriv_axes] at he
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hc.term hx hv j)).mp he i (mem_univ _)
  exact (mul_eq_zero.mp hh).resolve_right (ht i hi)

theorem Tilt.Nondegenerate.positive (hn : Tilt.Nondegenerate f J x)
    (hf : ContDiff ℝ 2 f) (hp : ∀ d, Tilt.Free J d → 0 ≤ second f x d)
    (hv : Tilt.Free J v) (h : v ≠ 0) : 0 < second f x v := by
  refine (hp v hv).lt_of_ne fun he => h (hn v hv ?_)
  intro i hi
  unfold grad
  rw [directional_deriv hf]
  let H := fderiv ℝ (fderiv ℝ f) x
  have hs : H (axis i) v = H v (axis i) :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  have hvv : H v v = 0 := he.symm
  have hn' (t : ℝ) : 0 ≤ H (axis i) (axis i) + 2*t*H v (axis i) := by
    have hh : Tilt.Free J (axis i + t • v) := by
      intro j hj
      have he' : j ≠ i := by rintro rfl; exact hj hi
      simp [axis_apply,he',hv j hj]
    have he' : 0 ≤ H (axis i + t • v) (axis i + t • v) := hp _ hh
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,hvv,hs] at he'
    linarith
  by_contra he'
  change H v (axis i) ≠ 0 at he'
  have hh := hn' (-(H (axis i) (axis i)+1) / (2*H v (axis i)))
  rw [mul_comm 2,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero two_ne_zero he')] at hh
  linarith

end SG
