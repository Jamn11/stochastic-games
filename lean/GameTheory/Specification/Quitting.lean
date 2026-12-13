import GameTheory.Specification.Bridge
import GameTheory.Quitting

/-!
# Independent quitting proof in the trajectory model

This file does not import either general existence theorem. The state
records the set of players who quit on the first quitting move.
-/
noncomputable section
open scoped Classical
namespace PublicGame.Quitting
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

abbrev Terminal (I : Type) := {a : I → Bool // a ≠ fun _ => false}
abbrev State (I : Type) := Option (Terminal I)

def next (s : State I) (a : I → Bool) : State I :=
  match s with
  | some b => some b
  | none => if h : a = (fun _ => false) then none else some ⟨a,h⟩

def q (s : State I) (a : I → Bool) (t : State I) : ℝ :=
  if t = next s a then 1 else 0

def reward (r R : (I → Bool) → I → ℝ) (s : State I) (a : I → Bool) :=
  s.elim (r a) (fun b => R b.val)

omit [DecidableEq I] [Nonempty I] in
theorem live (a : I → Bool) : next none a = none ↔ ∀ i, a i = false := by
  simp only [next]
  split
  next he => exact iff_of_true rfl (fun i => congrFun he i)
  next he => exact iff_of_false (by simp) (fun ha => he (funext ha))

omit [Nonempty I] in
theorem draws (r R : (I → Bool) → I → ℝ) :
    draw (SG.Quitting.model r R).game = q := by
  funext s a t
  cases s with
  | some b => simp [draw,SG.Absorbing.game,SG.Quitting.model,next,q,SG.Law.dirac]
  | none =>
    by_cases h : a = (fun _ => false) <;>
      simp [draw,SG.Absorbing.game,SG.Quitting.model,next,q,h,SG.Law.dirac]

theorem uniform (r R : (I → Bool) → I → ℝ) :
    ∃ g, UniformPayoff (A:=fun _ : I => Bool) (reward r R) q g := by
  obtain ⟨g,hg⟩ := SG.Quitting.uniform r R
  refine ⟨g,?_⟩
  rw [← draws r R]
  exact (same_payoff _ _).mpr hg

/-- Traditional convention with the permanent reward paid starting on
the first quitting move. The constant live payoff may be any vector. -/
theorem immediate (c : I → ℝ) (R : (I → Bool) → I → ℝ) :
    ∃ g, UniformPayoff (A:=fun _ : I => Bool)
      (reward (fun a => if a = (fun _ => false) then c else R a) R) q g :=
  uniform _ _

end PublicGame.Quitting
