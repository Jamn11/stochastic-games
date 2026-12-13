import GameTheory.Count.Turn

/-! Evaluation on common inputs along the two opposite rays. The departure count vanishes on the original side, and the count on the other side is the staying count at the saddle. -/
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

namespace Launch
variable (h : G.Launch T C R P a U Y p d E v b z)
include h

theorem no_departures (hs : s ∈ E) :
    G.leavingCount P.D s p z (Y s) = 0 := by
  have he := h.sides.meet s (h.peak.sub hs)
  have hb : ∀ᶠ r in 𝓝[>] (0:ℝ), G.InAll P.D η (p + r • d) :=
    h.sides.lower.mono fun _ hr _ ht => ((h.sides.meet _ ht).left.sub hr).1
  have hk : ∀ᶠ r in 𝓝[>] (0:ℝ), p + r • d ∈ Y s ↔ False :=
    h.sides.lower.mono fun _ hr => iff_false_intro fun hy =>
      he.ne (he.left.unique he.right hr hy)
  obtain ⟨r,hr,hh⟩ := (h.sides.lower.and
    (h.turn (h.peak.sub hs) (line_tendsto p d) hb hk)).exists
  rw [h.left hs hr,if_neg id,zero_add] at hh
  exact hh.symm

theorem count_eq (hs : s ∈ E) :
    G.stayingCount E s v z = G.stayingCount P.D s p z := by
  have ht : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ P.D, p + r • (-d) ∈ Y t :=
    (Set.toFinite P.D).eventually_all.mpr h.sides.upper
  have hb : ∀ᶠ r in 𝓝[>] (0:ℝ), G.InAll P.D η (p + r • (-d)) :=
    ht.mono fun _ hr _ hh => ((h.sides.meet _ hh).right.sub (hr _ hh)).1
  have hk : ∀ᶠ r in 𝓝[>] (0:ℝ), p + r • (-d) ∈ Y s ↔ True :=
    ht.mono fun _ hr => iff_true_intro (hr _ (h.peak.sub hs))
  obtain ⟨r,hr,hh⟩ := (ht.and (h.turn (h.peak.sub hs) (line_tendsto p (-d)) hb hk)).exists
  rw [h.right hs hr,if_pos trivial,h.no_departures hs,add_zero] at hh
  exact hh

end Launch

end Game
end SG
