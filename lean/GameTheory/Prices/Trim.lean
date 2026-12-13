import GameTheory.Prices.Fresh

/-! Stability of the pre-merger invariants under both kinds of
restriction. The coordinate prices of a newly discarded state need
only agree with the floor in a coordinate already touched. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I S : Type}

def reprice (D : Set S) (P : I → I → ℝ) (Z : Quotes S I) : Quotes S I :=
  fun i => fill D (P i) (Z i)

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D E : Set S} {s : S} {i : I}
  {η : ℝ} {C : Smoothing I η} {x : Profile A} {P : I → I → ℝ}
  {K U : Set (I → ℝ)} {Z : Quotes S I}

theorem Fresh.trim (h : G.Fresh D η s K Z x) (hx : G.Stays D s x)
    (he : G.Trims D E η s K U x) (hh : ∀ i, G.Touched η s U i → G.Floor η s (P i) i)
    (ha : ∀ i, G.Touched η s U i → G.Eligible D s x i)
    (hn : ∀ i, G.Touched η s U i → ¬G.Touched η s K i →
      G.Strict D s (P i) (Z i) x i) :
    G.Fresh E η s U (reprice D P Z) x := by
  refine ⟨fun i hi => he.eligible _ hi (ha _ hi),fun h' => he.joint h' (h.joint (he.solo h')),?_⟩
  intro hs i hi p hp b hb j hj c hc
  have hh' : p i = P i i := hp.trans (hh i hi).symm
  simp only [reprice,change_reprice_eq G s _ _ he.sub hh'] at hb ⊢
  have hj' := mt (he.mono j) hj
  by_cases h' : G.Touched η s K i
  · exact h.pair (he.solo hs) i h' p hp b hb j hj' c (hc.mono he.sub)
  have hb' : G.Stays D s (force x i b) := by
    by_contra hd
    exact (hn i hi h' b hd).ne ((G.change_same D s _ _ hh'.symm).trans hb)
  have h₀ := (h.joint (he.solo hs)).pair hx (show i ≠ j from fun e => hj (e ▸ hi))
    hb' (hc.mono he.sub)
  rw [h₀.zero]; exact le_rfl

theorem Fresh.bottom (h : G.Fresh D η s K Z x) (hx : G.Stays D s x)
    (hp : G.Preserves D E s x) (he : E ⊆ D)
    (hh : ∀ i, G.Touched η s K i → G.Floor η s (P i) i) :
    G.Fresh E η s K (reprice D P Z) x :=
  h.trim hx (hp.trims he hx K η) hh h.eligible fun _ hi hn => (hn hi).elim

theorem Fresh.first (h : G.Fresh D η s K Z x) (hx : G.Stays D s x)
    (he : G.Trims D E η s K U x) (hh : ∀ i, G.Touched η s U i → G.Floor η s (P i) i)
    (hp : ∀ i, G.Touched η s U i → G.InAll D η (P i))
    (hz : G.FitsPrices T η Z) (hη : 0 ≤ η)
    (hn : ∀ i, G.Touched η s U i → ¬G.Touched η s K i →
      G.Strict D s (P i) (Z i) x i) :
    G.Fresh E η s U (reprice D P Z) x := by
  refine h.trim hx he hh ?_ hn
  intro i hi
  by_cases hh' : G.Touched η s K i
  · exact h.eligible i hh'
  exact (hn i hi hh').eligible (hh i hi) (hp i hi) (hz i) hη

end Game
end SG
