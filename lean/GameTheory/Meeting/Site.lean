import GameTheory.Meeting.Prices

/-! One common price vector serves as exterior prices at the saddle and as the full input at the recursively selected minimum. -/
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

theorem filled : fill E v z = z := by
  funext s
  by_cases hs : s ∈ E
  · exact (fill_in hs).trans (h.ref _ hs).symm
  exact fill_out hs

theorem hole (hs : s ∈ P.D) : G.Site T C P.D s p z :=
  (h.band.front _ hs).site (h.sides.meet s hs).here (h.sides.meet s hs).level
    h.prices h.access.cheap

theorem room : G.Margin P.D η z :=
  fun _ hn => h.margin _ (fun he => hn (h.peak.sub he))

theorem pit (hs : s ∈ E) : G.Pit T C E s v z := by
  have hu := (h.sides.meet s (h.peak.sub hs)).right
  have hm := h.peak.mem s hs
  have hx : G.InAll E η v := fun t ht =>
    ((h.sides.meet t (h.peak.sub ht)).right.sub (h.peak.mem _ ht)).1
  exact ⟨⟨h.seed.scene.obs,h.peak.sub.trans h.band.web.live,hs,hx,h.prices,
    fun _ ht => (h.peak.value _ ht).trans (h.peak.value _ hs).symm,
    fun _ ht hn => (h.cheaper _ ht hn).trans_eq (h.peak.value _ hs).symm⟩,h.margin,
    (hu.near hm).mono fun _ hh hy => (h.peak.value _ hs).trans_le (h.peak.min _ hs _ (hh hy))⟩

theorem simple (hs : s ∈ P.D) (hx : G.Feasible P.D s p z x) :
    G.Simple P.D s p z (G.component P.D s x) :=
  (h.sides.saddle Subset.rfl hs).simple (h.hole hs) h.room hx.stays.component hx.stays.fits hx

theorem lower (hu : G.Uses T P.D R.L s B) : G.Feasible P.D s p z (P.X s B) := by
  have he := h.sides.meet s hu.1
  exact (h.band.move h.seed hu he.here he.level (he.critical (h.seed.scene.regular s))
    h.prices h.access).feasible

theorem above (hs : s ∈ E) : Y s = G.basin T C s a v :=
  (h.sides.meet s (h.peak.sub hs)).right.eq (h.peak.mem _ hs)

theorem outside (hs : s ∈ Tᶜ) (hd : s ∉ P.D) :
    G.basin T C s a (z s) = G.basin T C s a (R.r s) := by
  have hh := h.seed.scene.basin (show R.r s ∈ G.below T C s a from
    ⟨h.seed.prices.live _ hs,(h.seed.refBound hs).trans_lt (h.band.lower h.seed)⟩)
  exact (hh.eq (h.access s hs hd)).symm

theorem inside (hs : s ∈ P.D) : G.basin T C s a (z s) = Y s :=
  ((h.sides.meet s hs).right.eq (h.upper s hs)).symm

end Launch

end Game
end SG
