import GameTheory.Frontier.Floor

/-! Signs and uniqueness of a first floor contact, including exclusion
of a simultaneous meeting at a different retained state. -/
noncomputable section
open Set Filter Topology Function Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {T : Set S} {s t : S} {i j : I}
  {η a : ℝ} {C : Smoothing I η} {x y v : I → ℝ} {U V : Set (I → ℝ)}

namespace First
variable (h : G.First T C s a U x i) (H : G.Scene T C)
include h H

theorem nonnegative (hv : Inward (G.low s η) (fun _ => 7/8) x v) (hi : v i = 0) :
    0 ≤ fderiv ℝ (G.W T C s) x v := by
  by_contra! hd
  obtain ⟨r,hr⟩ := (h.basin.enters h.here (H.regular s) hv hd).exists
  exact h.fresh ⟨_,hr,by simpa only [Floor,Pi.add_apply,Pi.smul_apply,hi,smul_zero,add_zero]
    using h.floor⟩

theorem plus (hj : j ≠ i) (hu : x j < 7/8) : 0 ≤ grad (G.W T C s) x j :=
  h.nonnegative H (axis_in (h.basin.box h.here) hu) (by simp [axis_apply,Ne.symm hj])

theorem minus (hj : j ≠ i) (hl : G.low s η j < x j) : grad (G.W T C s) x j ≤ 0 := by
  have hh := h.nonnegative H (neg_axis_in (h.basin.box h.here) hl)
    (by simp [axis_apply,Ne.symm hj])
  simpa only [map_neg,neg_nonneg,grad] using hh

theorem stationary : Tilt.Stationary (G.W T C s) (G.face s η x) x := by
  intro j hj
  have hn : j ≠ i := by rintro rfl; exact (h.floor.symm).not_lt hj.1
  exact le_antisymm (h.minus H hn hj.1) (h.plus H hn hj.2)

theorem special : G.Special T C s x := ⟨_,inner_grid (h.basin.box h.here),h.stationary H⟩

theorem negative : grad (G.W T C s) x i < 0 := by
  have he := H.generic.transverse (inner_grid (h.basin.box h.here)) (h.stationary H) i
    (fun hi => h.floor.symm.not_lt hi.1)
  refine lt_of_not_ge (fun hn => ?_)
  exact h.fresh (h.basin.descend_axis (H.regular s) h.here h.floor (hn.lt_of_ne (Ne.symm he)))

theorem moves (hd : fderiv ℝ (G.W T C s) x v < 0)
    (hl : ∀ j, j ≠ i → G.Floor η s x j → 0 ≤ v j)
    (hu : ∀ j, x j = 7/8 → v j ≤ 0) : 0 < v i := by
  let w := v - (v i) • axis i
  have hi : w i = 0 := by simp [w]
  have he (j) (hj : j ≠ i) : w j = v j := by simp [w,axis_apply,hj]
  have hw : Inward (G.low s η) (fun _ => 7/8) x w := by
    constructor
    · intro j hj
      by_cases hn : j = i
      · subst j; exact hi.ge
      rw [he j hn]; exact hl _ hn hj
    intro j hj
    by_cases hn : j = i
    · subst j; exact hi.le
    rw [he j hn]; exact hu _ hj
  have ha := h.nonnegative H hw hi
  unfold w at ha
  rw [map_sub,map_smul,smul_eq_mul] at ha
  by_contra! hn
  exact hd.not_le ((mul_nonneg_of_nonpos_of_nonpos hn (h.negative H).le).trans (sub_nonneg.mp ha))

theorem unique (h' : G.First T C t a V y j)
    (he : G.W T C s =ᶠ[𝓝 x] G.W T C t) : x = y ∧ i = j := by
  have hh := H.unique (h.special H) (h'.special H) (h.level.trans h'.level.symm)
  subst y
  refine ⟨rfl,?_⟩
  by_contra hn
  have hd := h'.plus H hn (h.floor.below H.obs)
  rw [grad,← he.fderiv_eq] at hd
  exact (h.negative H).not_le hd

theorem excludes (hm : G.Special T C t y) (hl : G.W T C t y = a)
    (hc : G.Critical T C t y) (he : G.W T C s =ᶠ[𝓝 x] G.W T C t) : False := by
  have hh := H.unique (h.special H) hm (h.level.trans hl.symm)
  subst y
  have hd := hc.plus i (h.floor.below H.obs)
  rw [grad,← he.fderiv_eq] at hd
  exact (h.negative H).not_le hd

end First
end SG.Game
