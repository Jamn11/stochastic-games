import GameTheory.Geometry.Transfer

/-! Common minimization using the laws of calls in the reduced games.
The comparison near the minimum is valid on a full neighborhood in
payoff space, even when the minimum is on the boundary of a box. -/
noncomputable section
open Set Finset Function Filter Topology
open scoped Classical
namespace SG
open Moment
variable {I S : Type} [Fintype I]

theorem coordinate_norm (x : I → ℝ) (i : I) : |x i| ≤ ‖x‖ := by
  simpa only [Pi.zero_apply,sub_zero,dist_zero_right] using coordinate_dist x 0 i

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I] [Fintype S]
  {G : Game S A} {T : Set S} {η : ℝ} {s t : S} {y : I → ℝ} {p : Law S}

theorem Call.target (h : G.Call T s t y p) (u : S) (hu : 0 < p.val u) (hl : u ∉ T) :
    u = t := (h.2.2.1 u hu).resolve_left hl

theorem Call.keep (h : G.Call T s t y p) (f : S → ℝ) :
    p.avg (Moment.keep (fun u => u ∈ T) f) = p.val t * f t := by
  rw [Law.avg,Fintype.sum_eq_single t]
  · simp [Moment.keep,h.1]
  intro u hu
  rcases (p.nn u).eq_or_lt with he|he
  · rw [← he,zero_mul]
  have hi : u ∈ T := by by_contra hn; exact hu (h.target u he hn)
  simp [Moment.keep,hi]

theorem Call.prob (h : G.Call T s t y p) : 1 - Moment.prob p (fun u => u ∈ T) = p.val t := by
  have he := h.keep (fun _ => 1)
  rw [mul_one] at he
  rw [Moment.prob,← he,← p.const 1,← Law.sub]
  apply p.cong
  intro a _
  simp only [Law.const,Moment.keep]
  split <;> simp

theorem output_dirac (G : Game S A) (t : S) (z : I → ℝ) :
    G.output (Law.dirac t) t z = z := by ext i; simp [output,price]

structure Bottom (G : Game S A) (T : Set S) (C : Smoothing I η) (y : I → ℝ) (w : ℝ) :
    Prop where
  member : ∀ s ∉ T, y ∈ G.innerBox s η
  value : ∀ s ∉ T, G.W T C s y = w
  least : ∀ s ∉ T, ∀ v ∈ G.innerBox s η, w ≤ G.W T C s v
  agree : ∀ s ∉ T, ∀ t ∉ T, G.W T C s =ᶠ[𝓝 y] G.W T C t
  lower : -(η^2/8) ≤ w

namespace Obstruction
variable [∀ i, Nonempty (A i)] (H : G.Obstruction T η) (C : Smoothing I η)
include H

theorem output_inner (h : G.Call T s t y p) (hy : y ∈ G.innerBox t η) :
    G.output p t y ∈ G.innerBox s η := by
  constructor
  · intro i
    exact sub_le_iff_le_add.mpr (h.floor H.bounded.normal H.terminals
      (by linarith [H.pos] : 0 ≤ η/8) (inner_floor hy) i)
  intro i
  apply p.upper
  intro u
  unfold price
  split
  · exact hy.2 i
  · exact (H.inner_level u).2 i

theorem call_transfer (hs : s ∉ T) (h : G.Call T s t y p) (hy : y ∈ G.innerBox t η) :
    G.Transfer T C s (G.output p t y) p id (G.price t y) := by
  apply H.transfer (v := G.output p t y) C hs p id (G.price t y) (fun _ => rfl)
  · intro a _ ha
    have he : a ≠ t := by rintro rfl; exact h.1 ha
    simpa only [price,if_neg he] using level_within H.bounded.normal a
  intro d hd
  simp only [id_eq,h.prob,h.keep]
  have ho : G.output p t y + p.val t • d = G.output p t (y+d) := by
    ext i
    rw [output_add G p t y (y+d)]
    simp
  rw [ho]
  simp only [price,if_true]
  apply cost_call hs h (inside_unit (H.core_inside hy))
  · intro i
    simp only [Pi.add_apply,add_sub_cancel_left]
    linarith [coordinate_norm d i,C.score,C.φ.rOut_pos]
  · rw [← ho]
    exact H.shift_inside C (H.output_inner h hy) hd ⟨p.nn _,p.le_one _⟩
  · simpa only [one_smul] using H.shift_inside C hy hd (a := 1) ⟨zero_le_one,le_rfl⟩

theorem minimum_exists :
    ∃ t ∉ T, ∃ y ∈ G.innerBox t η, ∀ s ∉ T, ∀ z ∈ G.innerBox s η,
      G.W T C t y ≤ G.W T C s z := by
  have hh (s : S) := (show IsCompact (G.innerBox s η) from isCompact_Icc).exists_isMinOn
    ⟨_,H.inner_level s⟩ (H.regular C s).continuous.continuousOn
  choose z hz hm using hh
  have hn : (univ.filter fun s => s ∉ T).Nonempty := by
    obtain ⟨s,hs⟩ := H.live
    exact ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  obtain ⟨t,ht,hmin⟩ := exists_min_image _ (fun s => G.W T C s (z s)) hn
  exact ⟨t,(mem_filter.mp ht).2,z t,hz t,fun s hs _ hv =>
    (hmin s (mem_filter.mpr ⟨mem_univ _,hs⟩)).trans (hm s hv)⟩

theorem min_call (hs : s ∉ T) (ht : t ∉ T) (hy : y ∈ G.innerBox t η)
    (hm : ∀ z ∈ G.innerBox s η, G.W T C t y ≤ G.W T C s z) :
    G.Call T s t y (Law.dirac t) ∧ y ∈ G.innerBox s η ∧ G.W T C s y = G.W T C t y := by
  obtain ⟨p,hp⟩ := H.calls.call ht (H.core_inside hy).2 (inside_unit (H.core_inside hy)) s
  have ho := H.output_inner hp hy
  have hh := H.call_transfer C hs hp hy
  have h₁ (u : S) (hu : 0 < p.val u) (hn : id u ∉ T) :
      G.W T C (id u) (G.price t y u) ≤ G.W T C t y := by
    simp [price,hp.target u hu hn]
  have he : p = Law.dirac t := p.eq_dirac_of_support fun u hu =>
    hp.target u hu (hh.rigid H.pos (H.lower C ht hy) h₁ (hm _ ho) hu).1
  have hb := hh.upper H.pos (H.lower C ht hy) h₁
  subst p
  rw [output_dirac] at ho hb
  exact ⟨hp,ho,le_antisymm hb (hm _ ho)⟩

theorem nearby_le (hs : s ∉ T) (h : G.Call T s t y (Law.dirac t))
    (hs' : y ∈ G.innerBox s η) (ht' : y ∈ G.innerBox t η) :
    ∀ᶠ z in 𝓝 y, G.W T C s z ≤ G.W T C t z := by
  filter_upwards [Metric.ball_mem_nhds y C.φ.rOut_pos] with z hz
  unfold W
  refine sub_le_sub (add_le_add ?_ le_rfl) le_rfl
  apply C.φ.mono ((H.continuous s).comp (continuous_const.add continuous_id))
    ((H.continuous t).comp (continuous_const.add continuous_id))
  intro d hd
  simp only [Function.comp_apply,id_eq]
  have hg : dist (z+d) y ≤ 2*C.φ.rOut := by
    have hx := dist_triangle (z+d) z y
    rw [dist_eq_norm (z+d) z,add_sub_cancel_left] at hx
    linarith [Metric.mem_ball.mp hz]
  have hf : dist (z+d) y ≤ η/2 := by linarith [C.room,H.pos]
  have he := cost_call (z := z+d) hs h (inside_unit (H.core_inside ht'))
    (fun i => (coordinate_dist (z+d) y i).trans (by linarith [C.score,C.φ.rOut_pos]))
    (by rw [output_dirac]; exact H.core_shift hs' hf) (H.core_shift ht' hf)
  simpa only [output_dirac,Law.dirac_at,one_mul] using he

theorem bottom : ∃ y w, G.Bottom T C y w := by
  obtain ⟨t,ht,y,hy,hm⟩ := H.minimum_exists C
  have he (s) (hs : s ∉ T) := H.min_call C hs ht hy (hm s hs)
  refine ⟨y,G.W T C t y,fun s hs => (he s hs).2.1,fun s hs => (he s hs).2.2,
    hm,?_,H.lower C ht hy⟩
  have hle (s) (hs : s ∉ T) (u) (hu : u ∉ T) : ∀ᶠ z in 𝓝 y, G.W T C s z ≤ G.W T C u z := by
    have hv := H.min_call C hs hu (he u hu).2.1
      (fun z hz => (he u hu).2.2.trans_le (hm s hs z hz))
    exact H.nearby_le C hs hv.1 hv.2.1 (he u hu).2.1
  intro s hs u hu
  filter_upwards [hle s hs u hu,hle u hu s hs] with z h₁ h₂
  exact le_antisymm h₁ h₂

end Obstruction
end Game
end SG
