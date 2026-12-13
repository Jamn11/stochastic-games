import GameTheory.Specification.Probability
import GameTheory.Game

/-!
# Comparing the two specifications

This file depends only on the two models. It establishes equivalence
for each target vector before using any equilibrium existence theorem.
-/
noncomputable section
open Function Finset
namespace PublicGame
variable {I S : Type} {A : I → Type}

variable [Fintype I] [DecidableEq I] [Fintype S] [∀ i, Fintype (A i)]
  {k : ℕ} {r : S → Actions A → I → ℝ} {q : S → Actions A → S → ℝ}
  {σ : Strategies S A} {z : S} {i : I}

def draw (G : SG.Game S A) (s : S) (a : Actions A) := (G.q s a).val

def unpack (τ : SG.Behavior S A) : Strategies S A :=
  fun j hist s => (τ hist s j).val

def pack (hs : ∀ j, Allowed j (σ j)) : SG.Behavior S A :=
  fun hist s j => ⟨σ j hist s,hs j hist s⟩

def unpackRule (π : SG.Reply S A i) : Rule S A i := fun hist s => (π hist s).val

def packRule {π : Rule S A i} (hp : Allowed i π) : SG.Reply S A i :=
  fun hist s => ⟨π hist s,hp hist s⟩

omit [DecidableEq I] [Fintype I] [Fintype S] in
theorem legal (τ : SG.Behavior S A) : ∀ j, Allowed j (unpack τ j) :=
  fun j hist s => (τ hist s j).property

omit [DecidableEq I] [Fintype I] [∀ i, Fintype (A i)] in
theorem valid (G : SG.Game S A) : Transitions (draw G) :=
  fun s a => (G.q s a).property

omit [Fintype I] [Fintype S] [DecidableEq I] in
theorem unpack_pack (hs : ∀ j, Allowed j (σ j)) : unpack (pack hs) = σ := rfl

omit [Fintype I] [Fintype S] [DecidableEq I] in
theorem pack_unpack (τ : SG.Behavior S A) : pack (legal τ) = τ := rfl

omit [Fintype I] [Fintype S] in
theorem deviation (τ : SG.Behavior S A) (i : I) (π : SG.Reply S A i) :
    unpack (SG.deviate τ i π) = update (unpack τ) i (unpackRule π) := by
  funext j hist s
  by_cases he : j = i
  · subst j
    simp only [unpack,SG.deviate,update_self,unpackRule]
  simp only [unpack,SG.deviate,update_of_ne he]

theorem sum_equals_total (G : SG.Game S A) (k : ℕ) (z : S) (τ : SG.Behavior S A) (i : I) :
    expected G.r (draw G) k z (unpack τ) i = G.total k z τ i := by
  induction k generalizing z τ with
  | zero => simp [expected,rewards]
  | succ k ih =>
    rw [expected_initial (valid G) (legal τ),G.total_step]
    have he (a) : shifted (unpack τ) z a = unpack (SG.after τ z a) := rfl
    simp only [he,ih]
    rfl

theorem value (G : SG.Game S A) (k : ℕ) (z : S) (τ : SG.Behavior S A) (i : I) :
    average G.r (draw G) k z (unpack τ) i = G.gamma k z τ i := by
  rw [average_eq,sum_equals_total]; rfl

theorem reply_value (G : SG.Game S A) (k : ℕ) (z : S) (τ : SG.Behavior S A) (i : I)
    (π : SG.Reply S A i) :
    average G.r (draw G) k z (update (unpack τ) i (unpackRule π)) i =
      G.gamma k z (SG.deviate τ i π) i := by
  rw [← deviation,value]

theorem same_payoff (G : SG.Game S A) (g : S → I → ℝ) :
    UniformPayoff G.r (draw G) g ↔ G.Uniform g := by
  constructor
  · intro h ε hε
    obtain ⟨σ,K,hs,_,hh⟩ := h ε hε
    refine ⟨pack hs,K,fun k hk z i => ?_⟩
    obtain ⟨hl,hr⟩ := hh k hk z i
    rw [← value]
    exact ⟨hl,fun π => by
      rw [← reply_value]
      exact hr (unpackRule π) (fun hist s => (π hist s).property)⟩
  intro h ε hε
  obtain ⟨τ,K,hh⟩ := h ε hε
  refine ⟨unpack τ,K+1,legal τ,Nat.succ_pos _,fun k hk z i => ?_⟩
  obtain ⟨hl,hr⟩ := hh k ((Nat.le_succ _).trans hk) z i
  rw [value]
  exact ⟨hl,fun π hp => (reply_value G k z τ i (packRule hp)).trans_le (hr _)⟩

end PublicGame
