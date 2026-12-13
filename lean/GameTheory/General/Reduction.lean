import GameTheory.General.Implementation
import GameTheory.Punishment.Level

/-! The exact remaining premise for the multistate existence result. -/
noncomputable section
open Set Function
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] [Nonempty I] (G : Game S A)

theorem uniform_of_alternative
    (alt : ∀ H : Game S A, H.Normal → ∀ T, H.AbsorbingOn T → H.Alternative T H.level) :
    G.HasUniform := by
  apply G.uniform_of_data
  intro H hb T ht
  exact ⟨H.level,level_within hb,levels_terminal hb ht,lower_level hb,upper_level hb,alt H hb T ht⟩

end SG.Game
