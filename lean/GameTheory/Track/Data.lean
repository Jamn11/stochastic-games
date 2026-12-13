import GameTheory.Variation.All

/-! A run of the sublevel argument has fixed reference points and labels.
A crew records the currently retained states, representatives, price
lists, and the discounts needed if a merger has occurred. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]

structure Run (S : Type) {I : Type} (A : I → Type) [∀ i, Fintype (A i)] where
  H : Set S
  u : I → ℝ
  w : ℝ
  top : ℝ
  r : S → I → ℝ
  L : Labels S A
  X : Reps S A
  δ : ℝ → S → I → ℝ

structure Crew (S : Type) {I : Type} (A : I → Type) [∀ i, Fintype (A i)] where
  D : Set S
  X : Reps S A
  δ : ℝ → S → I → ℝ
  Z : S → Set (Joint A) → Quotes S I
  merged : Prop

def Run.initial (R : Run S A) : Crew S A :=
  ⟨R.H,R.X,R.δ,fun _ _ _ => R.r,False⟩

def Crew.restrict (P : Crew S A) (E : Set S) (F : S → I → I → ℝ) : Crew S A :=
  ⟨E,P.X,P.δ,fun s B => reprice P.D (F s) (P.Z s B),P.merged⟩

namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

structure Seed (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A) : Prop where
  scene : G.Scene T C
  valid : G.Valid T R.H
  lt : R.w < R.top
  ref : ∀ s ∈ R.H, R.r s = R.u
  value : ∀ s ∈ R.H, G.W T C s R.u = R.w
  pit : ∀ s ∈ R.H, G.Pit T C R.H s R.u R.r
  min : ∀ s ∈ R.H, ∀ v ∈ G.basin T C s R.top R.u, R.w ≤ G.W T C s v
  endLevel : ∀ s ∈ R.H, (∀ v ∈ G.innerBox s η, G.W T C s v < R.top) ∨
    ∃ p ∈ G.innerBox s η, G.W T C s p = R.top ∧ G.Critical T C s p
  rates : G.Rates T R.δ
  list : ∀ s ∈ R.H, ¬G.Marked T s → (R.L s).Nonempty
  label : ∀ s B, G.Uses T R.H R.L s B → G.Cell R.H s B ∧ Fits B (R.X s B)
  source : ∀ s B, G.Uses T R.H R.L s B → G.Source T C R.H R.δ s (R.X s B)
  deter : ∀ s B, G.Uses T R.H R.L s B → G.Deter R.H s R.u R.r (R.X s B)

def Access (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (D : Set S) (a : ℝ) (z : S → I → ℝ) :=
  ∀ t ∈ Tᶜ, t ∉ D → z t ∈ G.basin T C t a (R.r t)

def HistoryRank (G : Game S A) (T : Set S) (R : Run S A) (P : Crew S A) :=
  ¬P.merged → (∀ s B, G.Uses T P.D R.L s B → P.X s B = R.X s B) ∧
    ∀ E ⊆ P.D, ∀ x, (∀ s ∈ E, ∃ B, G.Uses T P.D R.L s B ∧ P.X s B = x s) →
      G.Ranking E P.D x → G.Ranking E R.H x

structure Record (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) : Prop where
  sub : P.D ⊆ R.H
  listed : G.Listed T P.D R.L P.X
  rates : G.Rates T P.δ
  fits : ∀ s B, G.Uses T P.D R.L s B → Fits B (P.X s B)
  source : ∀ s B, G.Uses T P.D R.L s B → G.Source T C P.D P.δ s (P.X s B)
  rank : G.HistoryRank T R P

structure Packet (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) (a : ℝ) (K : Set (I → ℝ)) : Prop extends G.Record T C R P where
  lt : a < R.top
  here : R.u ∈ K
  island : ∀ s ∈ P.D, G.Island T C s a K
  equal : ∀ v ∈ K, ∀ s ∈ P.D, ∀ t ∈ P.D, G.W T C s v = G.W T C t v
  book : ∀ s B, G.Uses T P.D R.L s B → G.Book T C P.D s K (P.X s B) (P.Z s B) P.merged
  access : ∀ s B, G.Uses T P.D R.L s B → ∀ i b, a < b → G.Access T C R P.D b (P.Z s B i)

structure Track (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) (a : ℝ) (K : Set (I → ℝ)) : Prop extends G.Packet T C R P a K where
  web : G.Web T P.D R.L P.X
  aligned : ∀ v ∈ K, G.Aligned P.D η v

structure Band (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) (a : ℝ) (U : Set (I → ℝ)) : Prop extends G.Record T C R P where
  le : a ≤ R.top
  here : R.u ∈ U
  web : G.Web T P.D R.L P.X
  front : ∀ s ∈ P.D, G.Front T C P.D s a U
  aligned : ∀ v ∈ closure U, G.Aligned P.D η v
  touched : ∀ s ∈ P.D, ∀ i, G.Touched η s (closure U) i → G.Touched η s U i
  book : ∀ s B, G.Uses T P.D R.L s B →
    G.Book T C P.D s (closure U) (P.X s B) (P.Z s B) P.merged
  access : ∀ s B, G.Uses T P.D R.L s B → ∀ i, G.Access T C R P.D a (P.Z s B i)

omit [∀ i, Nonempty (A i)] in
theorem Access.cheap (h : G.Access T C R D a z) : G.Cheaper T C D a z :=
  fun _ ht hn => (well_sub (h _ ht hn)).2

omit [∀ i, Nonempty (A i)] in
theorem Access.mono (h : G.Access T C R D a z) (ha : a ≤ b) : G.Access T C R D b z :=
  fun _ ht hn => well_mono ha (h _ ht hn)

theorem Packet.box (h : G.Packet T C R P a K) (hv : v ∈ K) : G.InAll P.D η v :=
  fun _ hs => (h.island _ hs).box hv

theorem Seed.refBound (h : G.Seed T C R) (ht : t ∈ Tᶜ) : G.W T C t (R.r t) ≤ R.w := by
  by_cases hh : t ∈ R.H
  · rw [h.ref _ hh,h.value _ hh]
  obtain ⟨s,hs⟩ := h.valid.nonempty
  exact ((h.pit s hs).cheap _ ht hh).le.trans_eq (h.value s hs)

end Game
end SG
