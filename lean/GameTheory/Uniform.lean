import GameTheory.Match.Merge

/-!
# Uniform equilibrium payoff for a finite stochastic game

The only structural hypotheses are finiteness and nonempty action
sets. There are no hypotheses on the transition probabilities besides
being probability laws, and no bounds on the input payoffs. This file
does not import the independent quitting game result.
-/
noncomputable section
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)]

theorem uniform (G : Game S A) : G.HasUniform := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    refine ⟨fun _ _ => 0,fun _ _ => ⟨fun _ _ i => isEmptyElim i,1,?_⟩⟩
    exact fun _ _ _ i => isEmptyElim i
  | inr h => exact G.uniform_of_crossing (fun F T _ C => F.crossing T C)

/-- The conclusion with the order of all payoff quantifiers exposed.
The conjunction is uniform in the initial state, the player, the
horizon and the deviating behavior strategy. -/
theorem uniform_explicit (G : Game S A) :
    ∃ g : S → I → ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ (σ : History S A → S → (i : I) → Law (A i)) (K : ℕ),
        0 < K ∧ ∀ k : ℕ, K ≤ k → ∀ (z : S) (i : I),
          |G.total k z σ i / (k : ℝ) - g z i| ≤ ε ∧
          ∀ π : History S A → S → Law (A i),
            G.total k z (fun h s => Function.update (σ h s) i (π h s)) i /
              (k : ℝ) ≤ g z i + ε := by
  obtain ⟨g,hg⟩ := G.uniform
  refine ⟨g,fun ε hε => ?_⟩
  obtain ⟨σ,K,h⟩ := hg ε hε
  exact ⟨σ,K+1,Nat.succ_pos _,fun k hk => h k ((Nat.le_succ K).trans hk)⟩

end SG.Game
