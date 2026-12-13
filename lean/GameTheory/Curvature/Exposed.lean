import GameTheory.Curvature.Independent

/-! Binding and joint departures at a constrained stationary point
force a second individually staying action of a player on the floor.
Eligibility can be proved using a separate exterior price list per
player, while the loss test uses one list for the given departure. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {x : Profile A}
  {η : ℝ} {C : Smoothing I η} {v : I → ℝ} {i : I} {z : S → I → ℝ}
  {a : Joint A} {J : Finset I}

theorem Exit.unsupported (e : G.Exit D s x J a) (hi : i ∈ J) : ¬ 0 < (x i).val (a i) := by
  intro hp
  have he := e.minimal (J.erase i) (erase_ssubset hi)
  apply e.leaves
  rw [← insert_erase hi,replace_force]
  exact he.force (by simpa [replaceAt] using hp)

theorem Exit.not_alone (e : G.Exit D s x J a) (hi : i ∈ J) (hj : J ≠ {i}) :
    ¬G.Alone D s x i := by
  have hh := e.minimal {i} (Finset.ssubset_iff_subset_ne.mpr
    ⟨singleton_subset_iff.mpr hi,Ne.symm hj⟩)
  rw [replace_single] at hh
  intro hn
  apply e.unsupported hi
  rw [hn _ hh]; simp

theorem Exit.gain (e : G.Exit D s x J a) (hi : i ∉ J)
    (h : ∀ᶠ y in 𝓝 x, 0 ≤ G.change D s v z (update y i (x i)) i) :
    0 ≤ G.change D s v z (replaceAt x a J) i := by
  obtain ⟨r,hr,hr'⟩ := (((pulse_zero x a J).eventually h).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  have he : update (SG.pulse x a J r) i (x i) = SG.pulse x a J r := by
    apply update_eq_self_iff.mpr
    simp [SG.pulse,hi]
  rw [he,depart_change (e.pulse e.departs hr'),Pi.smul_apply,smul_eq_mul] at hr
  rw [depart_change e.departs,Pi.smul_apply,smul_eq_mul]
  exact mul_nonneg e.departs.pos.le (nonneg_of_mul_nonneg_right hr (e.pulse e.departs hr').pos)

variable [∀ i, Nonempty (A i)]

theorem Site.exposes (h : G.Site T C D s v z) (hc : G.Critical T C s v)
    (hx : G.Cap s η v x) (e : G.Exit D s x J a)
    (hm : G.Matches s x J a (fill D v z) v)
    (he : ∀ i, G.Floor η s v i → G.Eligible D s x i) :
    ∃ i, G.Floor η s v i ∧ ¬G.Alone D s x i := by
  obtain ⟨i,hi,hl⟩ := h.loss hc hx e hm
  refine ⟨i,hi,?_⟩
  by_cases hj : i ∈ J
  · by_cases hh : J = {i}
    · subst J
      rw [replace_single] at hl
      exact ((sub_eq_zero.mpr (hm _ hj)).not_lt hl).elim
    exact e.not_alone hj hh
  intro ha
  apply hl.not_le
  apply e.gain hj
  filter_upwards [ha.safe h.obs.bounded.normal (he i hi)] with y hy
  exact hy.trans (hi.weak h.box h.prices h.obs.pos.le _)

theorem Site.binding {b : A i} (h : G.Site T C D s v z) (hc : G.Critical T C s v)
    (hs : G.Stays D s x) (hx : G.Cap s η v x) (hb : ¬G.Stays D s (force x i b))
    (hm : G.change D s v z (force x i b) i = 0)
    (he : ∀ j, G.Floor η s v j → G.Eligible D s x j) :
    ∃ j, G.Floor η s v j ∧ ¬G.Alone D s x j := by
  obtain ⟨c,_⟩ := (joint x).exists_pos
  have ha : update c i b i = b := update_self _ _ _
  refine h.exposes hc hx (unilateral hs (Law.depart (leave_pos.mpr hb)) _ ha) ?_ he
  intro j hj
  obtain rfl := mem_singleton.mp hj
  rw [ha]
  exact sub_eq_zero.mp hm

end SG.Game
