import GameTheory.Uniform
import GameTheory.Quitting

/-! Short audit of both proof endpoints. -/
#check SG.Game.uniform
#check SG.Game.uniform_explicit
#check SG.Absorbing.uniform_single_safe
#check SG.Quitting.uniform
#print axioms SG.Game.uniform
#print axioms SG.Game.uniform_explicit
#print axioms SG.Absorbing.uniform_single_safe
#print axioms SG.Quitting.uniform
