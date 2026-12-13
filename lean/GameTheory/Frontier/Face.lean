import GameTheory.Frontier.Strict

/-! For a player whose floor has not been reached, an exit inequality
on the open component is strict. At a reached floor, test a binding
inequality at a point of minimum cost on that floor. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {x l u : I → ℝ}
  {f : (I → ℝ) → ℝ} {U : Set (I → ℝ)} {a : ℝ}

theorem Well.lower_coordinate (h : Well (Icc l u) f a U) (hx : x ∈ U) (hi : l i < x i) :
    ∃ y ∈ U, y i < x i := by
  have he : Tendsto (fun r : ℝ => (r,x)) (𝓝[>] 0) (𝓝 (0,x)) :=
    (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  obtain ⟨r,⟨hr,hr'⟩,hr₀⟩ := (((he.eventually ((neg_axis_in (h.sub hx).1 hi).near
    (h.sub hx).1)).and ((line_tendsto x (-axis i)).eventually (h.near hx))).and
    (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  exact ⟨_,hr' (hr (h.sub hx).1 hr₀),by simpa using
    (mul_neg_of_pos_of_neg (show 0 < r from hr₀) (by norm_num : (-1:ℝ) < 0))⟩

namespace Game
variable {S : Type} {A : I → Type} [∀ j, Fintype (A j)] [Fintype S] [∀ j, Nonempty (A j)]
  {G : Game S A} {T D : Set S} {s t : S} {η : ℝ} {C : Smoothing I η}
  {p : I → ℝ} {r : Profile A} {b : A i} {z : S → I → ℝ}

omit [∀ j, Nonempty (A j)] in
theorem Touched.minimum (h : G.Touched η s U i) (hu : G.Basin T C s a U) :
    ∃ p ∈ U, G.Floor η s p i ∧
      ∀ y ∈ closure U, G.Floor η s y i → G.W T C s p ≤ G.W T C s y := by
  obtain ⟨x,hx,hi⟩ := h
  have hc : IsClosed {p | G.Floor η s p i} :=
    isClosed_eq (continuous_apply i) (continuous_const (y:=G.low s η i))
  obtain ⟨y,⟨hy,he⟩,hh⟩ := (hu.close.inter_right hc).exists_isMinOn
    ⟨x,subset_closure hx,hi⟩ hu.cont.continuousOn
  exact ⟨y,hu.lower hy ((hh ⟨subset_closure hx,hi⟩).trans_lt (hu.sub hx).2),he,
    fun _ hp hf => hh ⟨hp,hf⟩⟩

theorem Front.high (h : G.Front T C D s a U) (hn : ¬G.Touched η s U i)
    (hr : G.Stays D s r) (hz : G.Prices T η z) (hc : G.Cheaper T C D a z)
    (hg : ∀ j, G.Touched η s U j → G.Guard s r j)
    (hb : ¬G.Stays D s (force r i b))
    (hl : ∀ p ∈ U, G.change D s p z (force r i b) i ≤ 0)
    (hp : p ∈ closure U) (ht : G.Cap s η p r) : G.change D s p z (force r i b) i < 0 := by
  apply h.strict hr hz hc hg hb _ hp ht
  intro v hv
  obtain ⟨w,hw,hw'⟩ := h.basin.lower_coordinate hv
    (((h.basin.sub hv).1.1 i).lt_of_ne fun he => hn ⟨v,hv,he.symm⟩)
  exact (change_lt hb z hw').trans_le (hl w hw)

theorem Front.rigid (h : G.Front T C D s a U) (hp : p ∈ U) (hi : G.Floor η s p i)
    (hm : ∀ y ∈ closure U, G.Floor η s y i → G.W T C s p ≤ G.W T C s y)
    (hr : G.Stays D s r) (ht : G.Cap s η p r) (hz : G.Prices T η z)
    (hc : ∀ t ∉ T, t ∉ D → G.W T C t (z t) ≤ G.W T C s p)
    (hg : ∀ j, G.Touched η s U j → G.Guard s r j)
    (hb : ¬G.Stays D s (force r i b)) (he : G.change D s p z (force r i b) i = 0)
    (ho : t ∉ D) (ht' : 0 < (G.trans s (force r i b)).val t) :
    t ∉ T ∧ z t = p ∧ G.W T C t (z t) = G.W T C s p := by
  have hp' := subset_closure hp
  have H := h.scene.obs
  have hn : 0 ≤ fderiv ℝ (G.W T C s) p (G.change D s p z (force r i b)) := by
    have hv : Inward (G.low s η) (fun _ => 7/8) p (G.change D s p z (force r i b)) :=
      ⟨fun j hj => (hg j ⟨p,hp,hj⟩).own hj (h.box p hp') hz H.pos.le he,
        fun _ hj => mono_price H h.live (h.box p hp') hz hj _⟩
    by_contra! hd
    apply hd.not_le
    apply direction_min ((h.scene.regular s).differentiable (by norm_num) p)
    filter_upwards [h.basin.enters hp' (h.scene.regular s) hv hd] with w hw
    exact hm _ (subset_closure hw) (by simp [Floor,he,show p i = _ from hi])
  obtain ⟨c,ec,hm',he'⟩ := binding_exit hr hb he
  have ha := ec.departs
  rw [he'] at ha
  have hd := ec.at_inner ec.departs H C h.live h.mem (fun _ hh => fill_in hh)
    (hz.fill h.live (h.box p hp')) (ht.test H.pos.le) hm' (h.equal p hp')
  rw [he'] at hd
  rw [depart_change ha,map_smul,smul_eq_mul] at hn
  have hw := nonneg_of_mul_nonneg_right hn ha.pos
  have hl := H.lower C (h.live h.mem) (h.box p hp' s h.mem)
  by_contra hh
  have hf := hd.strict H.pos hl (fun u hu hu' => by
    rw [fill_out (ha.out _ hu)]; exact hc u hu' (ha.out _ hu)) (fun hall => hh (by
      simpa only [fill_out ho] using hall t (ha.pull ho ht')))
  rw [Law.vector_fill ha.out] at hf
  exact hf.not_le hw

end Game
end SG
