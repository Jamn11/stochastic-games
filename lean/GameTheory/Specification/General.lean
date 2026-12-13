import GameTheory.Specification.Bridge
import GameTheory.Uniform

/-! The trajectory formulation for arbitrary payoff and transition arrays. -/
noncomputable section
namespace PublicGame

theorem existence : Existence := by
  intro I S A _ _ _ _ _ r q hq
  let G : SG.Game S A := ⟨r,fun s a => ⟨q s a, hq s a⟩⟩
  obtain ⟨g,hg⟩ := G.uniform
  exact ⟨g,(same_payoff G g).mpr hg⟩

theorem uniform {I S : Type} {A : I → Type}
    [Fintype I] [DecidableEq I] [Fintype S] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : S → Actions A → I → ℝ) (q : S → Actions A → S → ℝ) (hq : Transitions q) :
    ∃ g : S → I → ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ (σ : Strategies S A) (K : ℕ), (∀ j, Allowed j (σ j)) ∧ 0 < K ∧
        ∀ k : ℕ, K ≤ k → ∀ (z : S) (i : I),
          |average r q k z σ i - g z i| ≤ ε ∧ ∀ π : Rule S A i, Allowed i π →
            average r q k z (Function.update σ i π) i ≤ g z i + ε :=
  existence I S A r q hq

end PublicGame
