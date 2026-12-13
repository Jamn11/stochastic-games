import GameTheory.Levels.Tangent

/-! A constrained critical point with strict transverse signs that
is approached from below has a negative direction in its free face.
Compactness of the unit sphere makes the one-dimensional tests uniform. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG

theorem small_interval {X : Type} [MetricSpace X] {x : X} {P : ℝ → X → Prop}
    (h : ∀ᶠ z : ℝ × X in 𝓝 (0,x), P z.1 z.2) :
    ∀ᶠ z : ℝ × X in 𝓝 (0,x), ∀ a ∈ Ioo 0 z.1, P a z.2 := by
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp h
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ,hδ,?_⟩
  rintro ⟨r,y⟩ hy a ha
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] at hy
  apply hh (y:=(a,y))
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff,abs_of_pos ha.1]
  exact ⟨ha.2.trans ((le_abs_self r).trans_lt hy.1),hy.2⟩

variable {I : Type} [Fintype I] [DecidableEq I] {x v l u : I → ℝ}
  {f : (I → ℝ) → ℝ}

theorem Constrained.minimum (hc : Constrained f l u x) (hx : x ∈ Icc l u)
    (hf : ContDiff ℝ 2 f) (ht : ∀ i ∉ freeAt l u x, grad f x i ≠ 0)
    (hp : ∀ d, Tilt.Free (freeAt l u x) d → d ≠ 0 → 0 < second f x d) :
    ∀ᶠ y in 𝓝 x, y ∈ Icc l u → f x ≤ f y := by
  let U := Metric.sphere (0 : I → ℝ) 1
  letI : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let P := fun (r : ℝ) (d : U) => Inward l u x d.val → 0 < r → f x < f (x + r • d.val)
  have ha : ∀ᶠ r in 𝓝 0, ∀ d, P r d := by
    apply eventually_compact
    intro d
    rw [← nhds_prod_eq]
    have he : Continuous (fun z : ℝ × U => x + z.1 • z.2.val) := by fun_prop
    have hd : Continuous (fun z : ℝ × U => z.2.val) := continuous_subtype_val.comp continuous_snd
    by_cases hi : Inward l u x d.val
    · rcases (hc.derivative hx hi).eq_or_lt with h|h
      · have hn : d.val ≠ 0 := by
          intro he'
          have hm : dist d.val 0 = 1 := d.property
          simp [he'] at hm
        have hs := hp _ (hc.free hx ht hi h.symm) hn
        have hh : ∀ᶠ z : ℝ × U in 𝓝 (0,d), 0 < second f (x + z.1 • z.2.val) z.2.val :=
          ((continuous_second hf).comp (he.prodMk hd)).continuousAt.eventually
            (lt_mem_nhds (by simpa only [comp_apply,zero_smul,add_zero] using hs))
        filter_upwards [small_interval (P:=fun r (v : U) =>
          0 < second f (x + r • v.val) v.val) hh] with z hz
        exact fun hv hr => line_rise₂ hf hr (hc.derivative hx hv) hz
      have hh : ∀ᶠ z : ℝ × U in 𝓝 (0,d), 0 < fderiv ℝ f (x + z.1 • z.2.val) z.2.val :=
        (((hf.continuous_fderiv (by norm_num)).comp he).clm_apply hd).continuousAt.eventually
          (lt_mem_nhds (by simpa only [comp_apply,zero_smul,add_zero] using h))
      filter_upwards [small_interval (P:=fun r (v : U) =>
        0 < fderiv ℝ f (x + r • v.val) v.val) hh] with z hz
      exact fun _ hr => line_rise hf hr hz
    filter_upwards [hd.continuousAt.eventually ((inward_closed l u x).isOpen_compl.mem_nhds
      (show d.val ∈ {w | Inward l u x w}ᶜ from hi))] with z hz
    exact fun hv => (hz hv).elim
  have he : Tendsto (fun y => ‖y - x‖) (𝓝 x) (𝓝 0) := by
    simpa only [ContinuousAt,sub_self,norm_zero] using
      (show Continuous (fun y => ‖y-x‖) by fun_prop).continuousAt (x:=x)
  filter_upwards [he.eventually ha] with y hy hy'
  by_cases he' : y = x
  · rw [he']
  have hp' := norm_pos_iff.mpr (sub_ne_zero.mpr he')
  let d : U := ⟨‖y-x‖⁻¹ • (y-x),by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr hp'),inv_mul_cancel₀ hp'.ne']⟩
  have hh := hy d ((toward (x:=x) hy').scale (inv_nonneg.mpr hp'.le)) hp'
  simpa only [d,smul_smul,mul_inv_cancel₀ hp'.ne',one_smul,add_sub_cancel] using hh.le

theorem Constrained.negative (hc : Constrained f l u x) (hx : x ∈ Icc l u)
    (hf : ContDiff ℝ 2 f) (ht : ∀ i ∉ freeAt l u x, grad f x i ≠ 0)
    (hn : Tilt.Nondegenerate f (freeAt l u x) x)
    (hl : ¬∀ᶠ y in 𝓝 x, y ∈ Icc l u → f x ≤ f y) :
    ∃ d, Tilt.Free (freeAt l u x) d ∧ second f x d < 0 := by
  by_contra! h
  exact hl (hc.minimum hx hf ht fun _ => hn.positive hf h)

end SG
