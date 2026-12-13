import GameTheory.Match.Labels

/-! For an action staying in the old domain, moving all newly discarded states to a common opposite credit yields a direct comparison. A new exit can occur only in a positive controller direction. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

variable {X : Reps S A} {J L : Set (Joint A)}

namespace Pairing
variable (h : G.Pairing T C R P a U Y p d E v b z X Q V s B J L)
include h

theorem oldUse : G.Uses T P.D R.L s B := h.old.mono h.sub

theorem lower_eq : G.component P.D s (P.X s B) = L := (h.shape.cell.eq h.lowFits).symm

theorem upper_eq : G.component P.D s (Q.X s J) = L := (h.shape.cell.eq h.highFits).symm

theorem upper_stays : G.Stays Q.D s (Q.X s J) := h.finish.web.stays _ _ h.new

theorem upper_sub : G.component Q.D s (Q.X s J) ⊆ L := by
  rw [← h.upper_eq]
  exact Stays.subset _ _ _ h.sub

theorem upper_force {c : A i} (hi : d i ≤ 0) (hf : G.Stays P.D s (force (Q.X s J) i c)) :
    G.Stays Q.D s (force (Q.X s J) i c) := by
  by_contra hn
  obtain ⟨r,hr,hr'⟩ := (h.nearUpper.and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  let y := p + r • (-d)
  have hh : p i ≤ y i := le_add_of_nonneg_right (mul_nonneg (le_of_lt hr') (neg_nonneg.mpr hi))
  have ht := (h.revalue h.new hr).strict i c hn
  have he := (G.change_le Q.D s (fill P.D y z) (force (Q.X s J) i c) hh).trans_lt ht
  rw [G.change_reprice _ _ _ _ h.sub,hf.zero] at he
  exact (lt_irrefl (0:ℝ)) he

theorem members (hi : Controller L i) (hd : d i ≤ 0) :
    L ⊆ G.component Q.D s (Q.X s J) := by
  intro c hc
  have hh : force (Q.X s J) i (c i) = point c := by
    funext j
    by_cases hj : j = i
    · subst j; simp [force,point]
    rw [force,update_of_ne hj]
    exact fixed_rivals h.shape.thin hi h.highFits (fits_point.mpr hc) j hj
  have ht := h.upper_force (c:=c i) hd (by rw [hh]; exact h.shape.cell.stays (fits_point.mpr hc))
  have he := h.upper_stays.component.force h.upper_stays.fits ht
  rw [hh] at he
  exact fits_point.mp he

theorem keep_action (hx : Fits L x) (ht : G.Stays Q.D s x)
    (hd : Controller L i → d i ≤ 0) (c : A i) (hc : G.Stays P.D s (force x i c)) :
    G.Stays Q.D s (force x i c) := by
  by_cases hi : Controller L i
  · exact h.upper_stays.component.stays ((h.shape.cell.force hx hc).mono (h.members hi (hd hi)))
  have he : force x i c = x := by
    have hh := h.shape.cell.alone hx hi c hc
    rw [force,← hh,update_eq_self]
  rw [he]; exact ht

theorem nz (hi : Controller L i) : d i ≠ 0 := by
  have ht := h.shape.cell.not_alone (h.shape.thin.rect h.shape.cell.nonempty) h.lowFits hi
  have hb := h.sides.line Subset.rfl h.oldUse.1
  exact fun he => ht (hb.alone (h.shape.cell.stays h.lowFits)
    ((h.band.capped (h.meet h.old.1).here).cap _ _ h.oldUse) he)

end Pairing

end Game
end SG
