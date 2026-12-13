import GameTheory.Levels.Sides

/-! Absence of local upper affine supports forces a strict chord
inequality. Combined with the one-sided derivative at the endpoint,
this gives the coordinate separation needed at a meeting. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {x d : I → ℝ} {a c : ℝ}

omit [Fintype I] in
theorem chord (hf : Continuous f) (ha : 0 < a)
    (he : f (x+a • d) ≤ f x + c*a)
    (hn : ∀ t ∈ Ioo 0 a, ¬Ceiling f (x+t • d) d) :
    ∀ t ∈ Ioo 0 a, f (x+t • d) < f x + c*t := by
  let F := fun t : ℝ => f (x+t • d) - c*t
  have hc : Continuous F := by unfold F; fun_prop
  have h₀ : F 0 = f x := by simp [F]
  have h₁ : F a ≤ f x := sub_le_iff_le_add.mpr he
  have hb (t) (ht : t ∈ Ioo 0 a) (hm : ∀ b ∈ Icc 0 a, F b ≤ F t) : False := by
    apply hn t ht
    refine ⟨c,?_⟩
    have hu : Tendsto (fun r : ℝ => t+r) (𝓝 0) (𝓝 t) := by
      simpa only [ContinuousAt,add_zero] using
        (show Continuous (fun r : ℝ => t+r) by fun_prop).continuousAt (x:=0)
    filter_upwards [hu.eventually (Ioo_mem_nhds ht.1 ht.2)] with r hr
    have h := hm _ (Ioo_subset_Icc_self hr)
    unfold F at h
    rw [add_smul,← add_assoc] at h
    linarith
  intro t ht
  by_contra! hh
  have hl : f x ≤ F t := le_sub_iff_add_le.mpr hh
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha.le) hc.continuousOn
  rcases hu.1.eq_or_lt with h|h
  · subst u
    exact hb t ht fun b h' => (hm h').trans (h₀.trans_le hl)
  rcases hu.2.eq_or_lt with h'|h'
  · subst u
    exact hb t ht fun b h' => (hm h').trans (h₁.trans hl)
  exact hb u ⟨h,h'⟩ fun _ hx => hm hx

theorem chord_rise (hf : ContDiff ℝ 2 f) (hd : 0 ≤ fderiv ℝ f x d)
    (hn : ∀ t ∈ Ioo (0:ℝ) 1, ¬Ceiling f (x+t • d) d) :
    f x < f (x+d) := by
  by_contra! h
  have hb := chord hf.continuous zero_lt_one (c:=0)
    (by simpa only [one_smul,zero_mul,add_zero] using h) hn (1/2) (by constructor <;> norm_num)
  rw [zero_mul,add_zero] at hb
  let c := (f (x+((1:ℝ)/2) • d)-f x)*2
  have hc : c < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hb) (by norm_num)
  have hh := chord hf.continuous (half_pos zero_lt_one : (0:ℝ) < 1/2)
    (x:=x) (d:=d) (c:=c) (by unfold c; linarith)
    (fun t ht => hn t ⟨ht.1,ht.2.trans (half_lt_self zero_lt_one)⟩)
  obtain ⟨t,ht,he⟩ := (((slope_right x d (hf.differentiable (by norm_num) x)).eventually
    (lt_mem_nhds (hc.trans_le hd))).and (Ioo_mem_nhdsGT (half_pos zero_lt_one))).exists
  have hu := (lt_inv_mul_iff₀ he.1).mp ht
  linarith [hh t he]

end SG
