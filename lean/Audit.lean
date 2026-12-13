import GameTheory.Quitting

#print SG.Game
#print SG.History
#print SG.Behavior
#print SG.Reply
#print SG.deviate
#print SG.joint
#print SG.Game.total_step
#print SG.Game.gamma
#print SG.Game.Uniform
#print SG.Game.HasUniform
#print SG.Absorbing.game
#print SG.Absorbing.SingleSafe
#print SG.Quitting.model
#check SG.Absorbing.uniform_single_safe
#check SG.Quitting.uniform
#print axioms SG.Continuation.Reaches.exists
#print axioms SG.DescentData.impossible
#print axioms SG.Arena.arbitrarily_cheap
#print axioms SG.Arena.implement
#print axioms SG.Absorbing.uniform_single_safe
#print axioms SG.Quitting.uniform

/-- Restatement using fully expanded quantifiers for the instance.
Type checking this also checks that the short name has the advertised meaning. -/
example {I B : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype B]
    {A : I → Type} [∀ i, Fintype (A i)] (G : SG.Absorbing B A)
    (h : ∃ c : SG.Joint A, ∀ a, (G.q a).val none = 1 ↔ a = c) :
    ∃ g : Option B → I → ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ (σ : SG.History (Option B) A → Option B → (i : I) → SG.Law (A i)) (K : ℕ),
        ∀ k : ℕ, K ≤ k → ∀ (z : Option B) (i : I),
          |G.game.total k z σ i / (k : ℝ) - g z i| ≤ ε ∧
          ∀ π : SG.History (Option B) A → Option B → SG.Law (A i),
            G.game.total k z (fun h s => Function.update (σ h s) i (π h s)) i /
              (k : ℝ) ≤ g z i + ε :=
  SG.Absorbing.uniform_single_safe G h
