import GameTheory.Imports

/-!
# A standalone formulation using only finite trajectories

This module imports only mathlib via a list of imports. It can be
read without any definitions from the proof. Strategies are indexed
by player. Probabilities are real-valued functions with explicit
constraints. Fin k indexes decision times from 0 to k-1.
-/
noncomputable section
open Function Finset
namespace PublicGame
variable {I S : Type} {A : I → Type}

abbrev Actions {I : Type} (A : I → Type) := ∀ i, A i
abbrev Rule (S : Type) {I : Type} (A : I → Type) (i : I) :=
  List (S × Actions A) → S → A i → ℝ
abbrev Strategies (S : Type) {I : Type} (A : I → Type) := ∀ i, Rule S A i

/-- Each entry records a simultaneous move and the state drawn *after* it.
The initial state is specified separately. -/
abbrev Play (S : Type) {I : Type} (A : I → Type) (k : ℕ) :=
  Fin k → Actions A × S

def current {k : ℕ} (z : S) (ω : Play S A k) (t : Fin k) : S :=
  if t.val = 0 then z else (ω ⟨t.val - 1,lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩).2

/-- Precisely the earlier states and actions in chronological order. -/
def past {k : ℕ} (z : S) (ω : Play S A k) (t : Fin k) : List (S × Actions A) :=
  List.ofFn fun j : Fin t.val =>
    let u := j.castLT (j.isLt.trans t.isLt)
    (current z ω u, (ω u).1)

def Probability {B : Type} [Fintype B] (p : B → ℝ) :=
  (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1

def Allowed [∀ i, Fintype (A i)] (i : I) (π : Rule S A i) :=
  ∀ hist s, Probability (π hist s)

def Transitions [Fintype S] (q : S → Actions A → S → ℝ) :=
  ∀ s a, Probability (q s a)

variable [Fintype I]

/-- The product over decision times includes all players' independent
action probabilities at that history and the transition probability. -/
def weight {k : ℕ} (q : S → Actions A → S → ℝ) (σ : Strategies S A)
    (z : S) (ω : Play S A k) :=
  ∏ t, (∏ i, σ i (past z ω t) (current z ω t) ((ω t).1 i)) *
    q (current z ω t) (ω t).1 (ω t).2

def rewards {k : ℕ} (r : S → Actions A → I → ℝ) (z : S) (i : I) (ω : Play S A k) :=
  ∑ t, r (current z ω t) (ω t).1 i

variable [DecidableEq I] [Fintype S] [∀ i, Fintype (A i)]

def average (r : S → Actions A → I → ℝ) (q : S → Actions A → S → ℝ)
    (k : ℕ) (z : S) (σ : Strategies S A) (i : I) :=
  ∑ ω : Play S A k, weight q σ z ω * (rewards r z i ω / (k : ℝ))

def UniformPayoff (r : S → Actions A → I → ℝ) (q : S → Actions A → S → ℝ)
    (g : S → I → ℝ) :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (σ : Strategies S A) (K : ℕ), (∀ i, Allowed i (σ i)) ∧ 0 < K ∧
      ∀ k : ℕ, K ≤ k → ∀ (z : S) (i : I),
        |average r q k z σ i - g z i| ≤ ε ∧
        ∀ π : Rule S A i, Allowed i π →
          average r q k z (update σ i π) i ≤ g z i + ε

def Existence : Prop :=
  ∀ (I S : Type) (A : I → Type) [Fintype I] [DecidableEq I] [Fintype S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : S → Actions A → I → ℝ) (q : S → Actions A → S → ℝ),
    Transitions q → ∃ g, UniformPayoff r q g

end PublicGame
