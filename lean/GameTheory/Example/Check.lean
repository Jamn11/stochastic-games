import GameTheory.Example.Obstruction
import GameTheory.Example.Rotation
import GameTheory.Specification.Quitting

/-!
The explicit reward table, the solution, and the obstruction,
expressed directly in the finite trajectory formulation.
-/
noncomputable section
open Function Finset Set
open scoped Classical
namespace SG.FTV

open PublicGame

def row (a b c : ℝ) (i : I) : ℝ := if i = 0 then a else if i = 1 then b else c

def table (p : I → Bool) : I → ℝ :=
  match p 0, p 1, p 2 with
  | false,false,false => row 0 0 0
  | true, false,false => row 1 3 0
  | false,true, false => row 0 1 3
  | false,false,true  => row 3 0 1
  | true, true, false => row 1 0 1
  | false,true, true  => row 1 1 0
  | true, false,true  => row 0 1 1
  | true, true, true  => row 0 0 0

theorem table_eq : table = reward := by
  funext p i
  obtain ⟨⟨a,b,c⟩,rfl⟩ := enumerate.surjective p
  cases a <;> cases b <;> cases c <;> fin_cases i <;> rfl

def stages : S → Actions A → I → ℝ := PublicGame.Quitting.reward (fun _ _ => 0) table
def draws : S → Actions A → S → ℝ := PublicGame.Quitting.q

theorem stages_eq : stages = game.r := by
  rw [stages,table_eq]
  rfl

theorem draws_eq : draws = draw game := (PublicGame.Quitting.draws (fun _ _ => 0) reward).symm

theorem payoff : UniformPayoff stages draws (target 0) := by
  rw [stages_eq,draws_eq]
  exact (same_payoff _ _).mpr (uniform 0)

/-- A profile cannot be constant in the live state and meet these
inequalities even if its prescriptions at terminal states are arbitrary. -/
theorem no_stationary_payoff (σ : Strategies S A) (hs : ∀ j, Allowed j (σ j))
    (stationary : ∀ i h, σ i h none = σ i [] none) (g : S → I → ℝ)
    (K : ℕ) (ε : ℝ) (he : ε ≤ 1/48) :
    ¬ ∀ k : ℕ, K ≤ k → ∀ (z : S) (i : I),
      |average stages draws k z σ i - g z i| ≤ ε ∧
      ∀ π : Rule S A i, Allowed i π →
        average stages draws k z (Function.update σ i π) i ≤ g z i + ε := by
  rw [stages_eq,draws_eq]
  intro hh
  have hc : ∃ x, ∀ h, pack hs h none = x := by
    refine ⟨pack hs [] none,?_⟩
    intro h
    funext i
    exact Subtype.ext (stationary i h)
  apply no_stationary (pack hs) hc g K ε he
  intro k hk z i
  obtain ⟨hl,hu⟩ := hh k hk z i
  rw [← value]
  refine ⟨hl,fun π => ?_⟩
  rw [← reply_value]
  exact hu (unpackRule π) (fun h s => (π h s).property)

end SG.FTV
