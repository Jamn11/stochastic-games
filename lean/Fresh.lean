import Lean
import Lean.Replay

/-!
Replay the transitive closure of designated theorems in a completely empty
Lean environment. No preloaded game, mathlib, or Lean core declarations are
assumed in the target environment. Fail if any needed axiom is not one
of the three listed below. This file is never imported by the proof.
-/
open Lean

def roots : List Name := [
  `SG.Game.uniform, `SG.Game.uniform_explicit, `SG.Absorbing.uniform_single_safe,
  `SG.Quitting.uniform, `PublicGame.same_payoff, `PublicGame.existence,
  `PublicGame.uniform, `PublicGame.OneLive.uniform, `PublicGame.Quitting.uniform,
  `PublicGame.Quitting.immediate, `SG.FTV.no_stationary, `SG.FTV.cyclic,
  `SG.FTV.payoff, `SG.FTV.no_stationary_payoff,
  `PublicGame.weights, `PublicGame.value, `PublicGame.reply_value, `SG.Game.full_continuation,
  `SG.Plan.best_iff, `SG.Game.finite_alternative, `SG.Game.finite_live]

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

def collect (src : Kernel.Environment) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut pending := roots
  while !pending.isEmpty do
    let n :: rest := pending | unreachable!
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := src.find? n | throw <| IO.userError s!"Missing {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe or partial {n}"
    match ci with
    | .axiomInfo _ =>
      if !allowed.contains n then throw <| IO.userError s!"Unexpected axiom {n}"
    | .inductInfo i =>
      pending := i.all ++ pending
      if i.name == `String then pending := `Char.ofNat :: pending
    | _ => pure ()
    for c in ci.getUsedConstantsAsSet do
      if !seen.contains c then pending := c :: pending
  return seen

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let loaded ← importModules #[{module := `GameTheory}] {} 0
  IO.println s!"Lean {Lean.versionString}"
  let needed ← collect loaded.toKernelEnv
  IO.println s!"Dependency closure of {roots.length} theorems contains {needed.toList.length} names."
  let mut out ← mkEmptyEnvironment 0
  if !out.constants.map₁.isEmpty || !out.constants.map₂.isEmpty then
    throw <| IO.userError "Replay must start empty"
  let mut modules := 0
  for m in loaded.header.moduleNames, data in loaded.header.moduleData do
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      if !needed.contains c.name then continue
      if (out.toKernelEnv.find? c.name).isSome then continue
      batch := batch.insert c.name c
    if !batch.isEmpty then
      modules := modules + 1
      try
        let next ← out.replay batch
        out := Environment.ofKernelEnv next.toKernelEnv
      catch e =>
        throw <| IO.userError s!"Failure in {m} ({batch.size} declarations)\n{e}"
      if modules % 500 == 0 then IO.println s!"{modules} modules replayed"
  let k := out.toKernelEnv
  for n in needed do
    let some c := k.find? n | throw <| IO.userError s!"Missing after replay {n}"
    let some ref := loaded.toKernelEnv.find? n | throw <| IO.userError s!"Missing source {n}"
    if c.type != ref.type || c.levelParams != ref.levelParams then
      throw <| IO.userError s!"Type mismatch {n}"
    if let .axiomInfo _ := c then
      if !allowed.contains n then throw <| IO.userError s!"Unexpected axiom {n}"
      IO.println s!"Axiom {n}"
  for n in roots do
    let some (.thmInfo c) := k.find? n | throw <| IO.userError s!"Missing theorem {n}"
    let some (.thmInfo ref) := loaded.toKernelEnv.find? n | throw <| IO.userError s!"Missing source theorem {n}"
    if c.value != ref.value then throw <| IO.userError s!"Proof mismatch {n}"
    IO.println s!"Verified {n}"
  IO.println s!"Replay from the empty environment passed across {modules} modules."
