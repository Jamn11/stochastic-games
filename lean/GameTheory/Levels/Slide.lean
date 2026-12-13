import GameTheory.Levels.Positive
import GameTheory.Descent

/-! Local connections below a given level. A translated endpoint is
common up to a short path in a relatively open sublevel. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] {x v l u : I → ℝ} {C : Set (I → ℝ)}
  {f : (I → ℝ) → ℝ} {P : (I → ℝ) → Prop}

def Slide (C : Set (I → ℝ)) (f : (I → ℝ) → ℝ) (x v : I → ℝ) (P : (I → ℝ) → Prop) :=
  ∀ᶠ z : ℝ × (I → ℝ) in 𝓝 (0,x), z.2 ∈ C → P z.2 → 0 < z.1 →
    z.2 + z.1 • v ∈ C ∧ f (z.2 + z.1 • v) < f z.2

theorem Slide.local_path (h : Slide C f x v P) (hc : Convex ℝ C)
    (hf : Continuous f) (hx : x ∈ C) (hp : P x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, x+r • v ∈ sublevel C f (f x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ sublevel C f (f x) → P y →
        JoinedIn (sublevel C f (f x)) y (x+r • v) := by
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have he : x+r • v ∈ sublevel C f (f x) := hh (y:=(r,x)) (by
    simp [Prod.dist_eq,Real.dist_eq,abs_of_pos hr.1,hδ,hr.2]) hx hp hr.1
  refine ⟨he,?_⟩
  have hu : Tendsto (fun y => y+r • v) (𝓝 x) (𝓝 (x+r • v)) :=
    (continuous_id.add continuous_const).continuousAt
  filter_upwards [Metric.ball_mem_nhds x hδ,hu.eventually (near_join hc hf he)] with y hy hj
  intro ht hp'
  have hs (a : ℝ) (ha : a ∈ Icc 0 r) : y+a • v ∈ sublevel C f (f x) := by
    rcases ha.1.eq_or_lt with h₀|h₀
    · simpa [← h₀] using ht
    have hm := hh (y:=(a,y)) (by
      rw [Prod.dist_eq,max_lt_iff]
      exact ⟨by simpa [Real.dist_eq,abs_of_pos h₀] using ha.2.trans_lt hr.2,hy⟩) ht.1 hp' h₀
    exact ⟨hm.1,hm.2.trans ht.2⟩
  refine JoinedIn.trans ?_ (hj (hs r ⟨hr.1.le,le_rfl⟩).1).symm
  refine ⟨Path.ofLine (f:=fun a => y + (a*r) • v) (by fun_prop) (by simp) (by simp),?_⟩
  exact fun a => hs _ ⟨mul_nonneg a.property.1 hr.1.le,
    mul_le_of_le_one_left hr.1.le a.property.2⟩

theorem Inward.near (h : Inward l u x v) (hx : x ∈ Icc l u) :
    ∀ᶠ z : ℝ × (I → ℝ) in 𝓝 (0,x), z.2 ∈ Icc l u → 0 < z.1 →
      z.2 + z.1 • v ∈ Icc l u := by
  have he (i : I) : Continuous (fun z : ℝ × (I → ℝ) => (z.2+z.1 • v) i) := by fun_prop
  have hh : ∀ᶠ z : ℝ × (I → ℝ) in 𝓝 (0,x), ∀ i, z.2 ∈ Icc l u → 0 < z.1 →
      l i ≤ (z.2 + z.1 • v) i ∧ (z.2 + z.1 • v) i ≤ u i := by
    apply eventually_all.mpr
    intro i
    have hl : ∀ᶠ z : ℝ × (I → ℝ) in 𝓝 (0,x), z.2 ∈ Icc l u → 0 < z.1 →
        l i ≤ (z.2 + z.1 • v) i := by
      rcases (hx.1 i).eq_or_lt with hi|hi
      · exact Eventually.of_forall fun _ hy ht =>
          (hy.1 i).trans (le_add_of_nonneg_right (mul_nonneg ht.le (h.lo i hi.symm)))
      filter_upwards [(he i).continuousAt.eventually
        (lt_mem_nhds (by simpa using hi : l i < (x+(0:ℝ) • v) i))]
        with z hz
      exact fun _ _ => hz.le
    rcases (hx.2 i).eq_or_lt with hi|hi
    · filter_upwards [hl] with z hz
      exact fun hy ht => ⟨hz hy ht,(add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos ht.le (h.hi i hi))).trans (hy.2 i)⟩
    filter_upwards [hl,(he i).continuousAt.eventually
      (gt_mem_nhds (by simpa using hi : (x+(0:ℝ) • v) i < u i))] with z hz h'
    exact fun hy ht => ⟨hz hy ht,h'.le⟩
  exact hh.mono fun _ hz hy ht => ⟨fun i => (hz i hy ht).1,fun i => (hz i hy ht).2⟩

theorem Inward.first (h : Inward l u x v) (hx : x ∈ Icc l u)
    (hf : ContDiff ℝ 2 f) (hd : fderiv ℝ f x v < 0) :
    Slide (Icc l u) f x v (fun _ => True) := by
  have he : Continuous (fun z : ℝ × (I → ℝ) => z.2 + z.1 • v) := by fun_prop
  have hh : ∀ᶠ z : ℝ × (I → ℝ) in 𝓝 (0,x), fderiv ℝ f (z.2+z.1 • v) v < 0 :=
    ((directional hf v).continuous.comp he).continuousAt.eventually
      (gt_mem_nhds (by simpa only [comp_apply,zero_smul,add_zero] using hd))
  filter_upwards [h.near hx,small_interval (P:=fun r y => fderiv ℝ f (y+r • v) v < 0) hh]
    with z hz h'
  exact fun hy _ hr => ⟨hz hy hr,line_fall hf hr h'⟩

theorem Inward.second (h : Inward l u x v) (hx : x ∈ Icc l u)
    (hf : ContDiff ℝ 2 f) (hd : SG.second f x v < 0) :
    Slide (Icc l u) f x v (fun y => fderiv ℝ f y v ≤ 0) := by
  have he : Continuous (fun z : ℝ × (I → ℝ) => (z.2+z.1 • v,v)) := by fun_prop
  have hh : ∀ᶠ z : ℝ × (I → ℝ) in 𝓝 (0,x), SG.second f (z.2+z.1 • v) v < 0 :=
    ((continuous_second hf).comp he).continuousAt.eventually
      (gt_mem_nhds (by simpa only [comp_apply,zero_smul,add_zero] using hd))
  filter_upwards [h.near hx,small_interval (P:=fun r y => SG.second f (y+r • v) v < 0) hh]
    with z hz h'
  exact fun hy ha hr => ⟨hz hy hr,line_fall₂ hf hr ha h'⟩

end SG
