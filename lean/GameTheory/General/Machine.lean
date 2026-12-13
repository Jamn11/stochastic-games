import GameTheory.General.Common

/-! Implement public automata as behavior strategies. A transition can
depend on both the observed action profile and the new state. It can
also irrevocably switch to a specified continuation strategy. -/
noncomputable section
open Function
namespace SG

variable {I S C : Type} {A : I → Type} [∀ i, Fintype (A i)]

def initial : History S A → S → S
  | [],s => s
  | (s,_)::_,_ => s

theorem start_apply (σ : S → Behavior S A) (h : History S A) (s : S) :
    start σ h s = σ (initial h s) h s := by
  cases h <;> rfl

structure Machine (C S : Type) {I : Type} (A : I → Type) [∀ i, Fintype (A i)] where
  act : C → S → Profile A
  advance : C → S → Joint A → S → C ⊕ Behavior S A

namespace Machine
variable (M : Machine C S A)

def policy (c : C) : Behavior S A
  | [],s => M.act c s
  | (s,a)::h,t => match M.advance c s a (initial h t) with
    | .inl c' => policy c' h t
    | .inr τ => τ h t

def cont (c : C) (s : S) (a : Joint A) (t : S) : Behavior S A :=
  Sum.elim M.policy id (M.advance c s a t)

@[simp] theorem first (c : C) (s : S) : M.policy c [] s = M.act c s := rfl

theorem shift (c : C) (s : S) (a : Joint A) :
    after (M.policy c) s a = start (M.cont c s a) := by
  funext h t
  rw [start_apply]
  simp only [after, policy, cont]
  cases M.advance c s a (initial h t) <;> rfl

variable [Fintype I] [DecidableEq I] [Fintype S]

theorem total (G : Game S A) (c : C) (s : S) (k : ℕ) (i : I) :
    G.total (k+1) s (M.policy c) i =
    (joint (M.act c s)).avg (fun a => G.r s a i +
      (G.q s a).avg fun t => G.total k t (M.cont c s a t) i) := by
  simp only [Game.total_step,first,shift,Game.total_start]

theorem dev_total (G : Game S A) (c : C) (s : S) (k : ℕ) (i : I) (π : Reply S A i) :
    G.total (k+1) s (deviate (M.policy c) i π) i =
    (joint (update (M.act c s) i (π [] s))).avg (fun a => G.r s a i +
      (G.q s a).avg fun t => G.total k t (deviate (M.cont c s a t) i (tailReply π s a)) i) := by
  simp only [Game.total_step,after_deviate,shift,Game.total_dev_start]
  rfl

end Machine
end SG
