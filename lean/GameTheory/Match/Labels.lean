import GameTheory.Match.Lift

/-! The upper labels inject into the saddle components. Their counts all equal one after the lift, so the injection is onto. -/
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

structure Pairing (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) (a : ℝ) (U : Set (I → ℝ)) (Y : S → Set (I → ℝ)) (p d : I → ℝ)
    (E : Set S) (v : I → ℝ) (b : ℝ) (z : S → I → ℝ)
    (X : Reps S A) (Q : Crew S A) (V : Set (I → ℝ)) (s : S)
    (B J L : Set (Joint A)) : Prop extends G.Return T C R P a U Y p d E v b z X Q V where
  old : G.Uses T Q.D R.L s B
  new : G.Uses T Q.D (G.child E v b a z X).L s J
  shape : G.Simple P.D s p z L
  lowFits : Fits L (P.X s B)
  highFits : Fits L (Q.X s J)

namespace Return
variable (h : G.Return T C R P a U Y p d E v b z X Q V)
include h

theorem bijection (hs : s ∈ Q.D) (hn : ¬G.Marked T s) :
    (G.activeCells E s v z).image (fun J => G.component P.D s (Q.X s J)) =
      G.activeCells P.D s p z := by
  let f := fun J => G.component P.D s (Q.X s J)
  have hu (J) (hj : J ∈ G.activeCells E s v z) :
      G.Uses T Q.D (G.child E v b a z X).L s J := ⟨hs,hn,hj⟩
  have hi : Set.InjOn f ↑(G.activeCells E s v z) := by
    intro J hj L hl he
    have ha : J = {c ∈ f J | G.Pure E s c} := h.original (hu J hj)
    rw [he] at ha
    exact ha.trans (h.original (hu L hl)).symm
  have hh := h.pit (h.finish.sub hs)
  have hc : (G.activeCells E s v z).card = (G.activeCells P.D s p z).card := by
    apply counts_cast_injective
    have ho (J) (hj : J ∈ G.activeCells E s v z) :=
      hh.one (active_iff.mp hj).1 (h.thin (hu J hj)) (active_iff.mp hj).2
    exact (count_card hh.part ho).symm.trans
      ((h.count_eq (h.finish.sub hs)).trans (h.card (h.sub hs)))
  apply Finset.eq_of_subset_of_card_le
  · intro L hl
    obtain ⟨J,hj,rfl⟩ := Finset.mem_image.mp hl
    have ha := h.raised (hu J hj)
    exact active_iff.mpr ⟨ha.cell,ha.count.2.trans_ne one_ne_zero⟩
  exact (hc.symm.trans (Finset.card_image_of_injOn hi).symm).le

theorem pair (hu : G.Uses T Q.D R.L s B) :
    ∃ J L, G.Pairing T C R P a U Y p d E v b z X Q V s B J L := by
  have hh := h.represented (hu.mono h.sub)
  rw [← h.bijection hu.1 hu.2.1] at hh
  obtain ⟨J,hj,he⟩ := Finset.mem_image.mp hh
  have hm : G.Uses T Q.D (G.child E v b a z X).L s J := ⟨hu.1,hu.2.1,hj⟩
  refine ⟨J,_,h,hu,hm,h.raised hm,?_,(h.lift hm).stays.fits⟩
  rw [he]
  exact (h.lower (hu.mono h.sub)).stays.fits

end Return

end Game
end SG
