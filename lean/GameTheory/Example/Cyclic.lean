import GameTheory.Quitting

/-!
# The three-player cyclic example of Flesch, Thuijsman and Vrieze

The payoff is zero on every live move. Thereafter the first set of
quitters determines a permanent reward. Player indices are 0,1,2.
-/
noncomputable section
open Function Finset Set
open scoped Classical
namespace SG.FTV

abbrev I := Fin 3
abbrev A (_ : I) := Bool
abbrev S := Option (Quitting.Exit I)

def prev (i : I) := i + 2
def next (i : I) := i + 1

@[simp] theorem prev_next (i : I) : prev (next i) = i := by fin_cases i <;> rfl
@[simp] theorem next_prev (i : I) : next (prev i) = i := by fin_cases i <;> rfl
@[simp] theorem next_next (i : I) : next (next i) = prev i := by fin_cases i <;> rfl
@[simp] theorem prev_prev (i : I) : prev (prev i) = next i := by fin_cases i <;> rfl
@[simp] theorem prev_ne (i : I) : prev i ≠ i := by fin_cases i <;> decide
@[simp] theorem next_ne (i : I) : next i ≠ i := by fin_cases i <;> decide
@[simp] theorem prev_ne_next (i : I) : prev i ≠ next i := by fin_cases i <;> decide
@[simp] theorem next_ne_prev (i : I) : next i ≠ prev i := by fin_cases i <;> decide

theorem three (i j : I) : j = i ∨ j = next i ∨ j = prev i := by
  fin_cases i <;> fin_cases j <;> decide

theorem cases3 (i : I) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
@[simp] theorem prev0 : prev 0 = 2 := rfl
@[simp] theorem prev1 : prev 1 = 0 := rfl
@[simp] theorem prev2 : prev 2 = 1 := rfl
@[simp] theorem next0 : next 0 = 1 := rfl
@[simp] theorem next1 : next 1 = 2 := rfl
@[simp] theorem next2 : next 2 = 0 := rfl

def reward (a : Joint A) (i : I) : ℝ :=
  if a i then (if a (prev i) then 0 else 1)
  else if a (prev i) then (if a (next i) then 1 else 3) else 0

def model : Absorbing (Quitting.Exit I) A := Quitting.model (fun _ _ => 0) reward
def game : Game S A := model.game
def allC : Joint A := fun _ => false

def prob (x : Profile A) (i : I) := (x i).val true
theorem feasible (x : Profile A) (i : I) : prob x i ∈ Icc (0:ℝ) 1 :=
  ⟨(x i).nn _,(x i).le_one _⟩

theorem prob_false (x : Profile A) (i : I) : (x i).val false = 1 - prob x i := by
  have hh := (x i).mass
  rw [Fintype.sum_bool] at hh
  exact eq_sub_of_add_eq' hh

/-- Arguments are the previous player's, next player's, and own quitting probabilities. -/
def survival (a b c : ℝ) := (1-a)*(1-b)*(1-c)
def hazard (a b c : ℝ) := 1 - survival a b c
def cash (a b c : ℝ) := c*(1-a) + (1-c)*a*(3-2*b)

theorem survives (x : Profile A) (i : I) :
    (joint x).val allC = survival (prob x (prev i)) (prob x (next i)) (prob x i) := by
  change (∏ j, (x j).val false) = _
  rw [Fin.prod_univ_three]
  simp only [prob_false,survival]
  rcases cases3 i with rfl|rfl|rfl <;> simp only [prev0,prev1,prev2,next0,next1,next2] <;> ring

def triple (a b c : Bool) : Joint A := Fin.cons (α:=fun _ => Bool) a
  (Fin.cons (α:=fun _ => Bool) b (fun _ => c))

def enumerate : (Bool × Bool × Bool) ≃ Joint A where
  toFun p := triple p.1 p.2.1 p.2.2
  invFun x := (x 0,x 1,x 2)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

set_option maxHeartbeats 1000000 in
theorem prize (x : Profile A) (i : I) :
    (joint x).avg (fun a => reward a i) =
      cash (prob x (prev i)) (prob x (next i)) (prob x i) := by
  rw [Law.avg,← Equiv.sum_comp enumerate]
  have ht (a b c : Bool) : enumerate (a,b,c) = triple a b c := rfl
  have h₀ (a b c : Bool) : triple a b c 0 = a := rfl
  have h₁ (a b c : Bool) : triple a b c 1 = b := rfl
  have h₂ (a b c : Bool) : triple a b c 2 = c := rfl
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,ht,joint,Fin.prod_univ_three,h₀,h₁,h₂,
    prob_false,← show ∀ (i : I), prob x i = (x i).val true from fun _ => rfl]
  rcases cases3 i with rfl|rfl|rfl <;> simp [reward,h₀,h₁,h₂,cash] <;> ring

end SG.FTV
