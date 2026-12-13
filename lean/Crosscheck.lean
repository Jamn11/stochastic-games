import GameTheory

/-! A separate import root with no submodules, for Lean4Lean's --fresh check. -/
example : PublicGame.Existence := PublicGame.existence
#check PublicGame.uniform
#check PublicGame.OneLive.uniform
#check PublicGame.Quitting.immediate
#check SG.FTV.no_stationary_payoff
#check SG.FTV.payoff
