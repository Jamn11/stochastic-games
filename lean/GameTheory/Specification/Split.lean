import GameTheory.Specification.Model

/-! Split a play into the initial action, first state draw and all
remaining moves. This also identifies the public history seen at
each later time. -/
noncomputable section
open Function Finset
namespace PublicGame
variable {I S : Type} {A : I → Type}

variable {k : ℕ}

def initial (a : Actions A) (s : S) (ω : Play S A k) : Play S A (k+1) :=
  Fin.cons (α:=fun _ => Actions A × S) (a,s) ω

def shifted (σ : Strategies S A) (z : S) (a : Actions A) : Strategies S A :=
  fun i hist => σ i ((z,a)::hist)

variable (a : Actions A) (s z : S) (ω : Play S A k)

@[simp] theorem initial_zero : initial a s ω 0 = (a,s) := rfl

@[simp] theorem initial_succ (t : Fin k) : initial a s ω t.succ = ω t := by
  simp only [initial,Fin.cons_succ]

@[simp] theorem current_zero : current z (initial a s ω) 0 = z := rfl

@[simp] theorem current_succ (t : Fin k) :
    current z (initial a s ω) t.succ = current s ω t := by
  obtain ⟨n,h⟩ := t
  cases n <;> rfl

@[simp] theorem past_zero : past z (initial a s ω) 0 = [] := by simp [past]

@[simp] theorem past_succ (t : Fin k) :
    past z (initial a s ω) t.succ = (z,a) :: past s ω t := by
  simp only [past,Fin.val_succ,List.ofFn_succ]
  change (current z (initial a s ω) 0,(initial a s ω 0).1) ::
    List.ofFn (fun j : Fin t.val =>
      let u := j.castLT (j.isLt.trans t.isLt)
      (current z (initial a s ω) u.succ, (initial a s ω u.succ).1)) = _
  simp only [current_zero,initial_zero,current_succ,initial_succ]

theorem rewards_initial (r : S → Actions A → I → ℝ) (i : I) :
    rewards r z i (initial a s ω) = r z a i + rewards r s i ω := by
  simp only [rewards,Fin.sum_univ_succ,current_zero,initial_zero,current_succ,initial_succ]

variable [Fintype I]

theorem weight_initial (q : S → Actions A → S → ℝ) (σ : Strategies S A) :
    weight q σ z (initial a s ω) = (∏ i, σ i [] z (a i)) * q z a s *
      weight q (shifted σ z a) s ω := by
  simp only [weight,Fin.prod_univ_succ,current_zero,initial_zero,current_succ,initial_succ,
    past_zero,past_succ,shifted]

variable [DecidableEq I] [Fintype S] [∀ i, Fintype (A i)]

theorem sum_plays (f : Play S A (k+1) → ℝ) :
    ∑ ω, f ω = ∑ a : Actions A, ∑ s : S, ∑ ω : Play S A k, f (initial a s ω) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Actions A × S)) f,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

end PublicGame
