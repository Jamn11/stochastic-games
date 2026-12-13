import Lean
import Lean.Replay

/-!
Replay the mathematical declarations of the project, including the
vendored cubical fixed-point proof, with Lean's kernel. The replay
base contains the library dependencies but no project declarations.
This executable is a verification aid. It is not imported by the proofs.
-/
open Lean

def inProject (m : Name) : Bool :=
  (`GameTheory).isPrefixOf m || (`FixedPointTheorems).isPrefixOf m

def targets : List Name := [
  `SG.Game.uniform, `SG.Game.uniform_explicit, `SG.Absorbing.uniform_single_safe,
  `SG.Quitting.uniform, `PublicGame.same_payoff, `PublicGame.existence,
  `PublicGame.uniform, `PublicGame.OneLive.uniform, `PublicGame.Quitting.uniform, `PublicGame.Quitting.immediate,
  `SG.FTV.no_stationary, `SG.FTV.cyclic, `SG.FTV.payoff, `SG.FTV.no_stationary_payoff,
  `PublicGame.weights, `PublicGame.value, `PublicGame.reply_value, `SG.Game.full_continuation,
  `SG.Plan.best_iff, `SG.Game.finite_alternative, `SG.Game.finite_live]

def dependenciesOf (k : Kernel.Environment) (root : Name) : IO (Array Name) := do
  let mut seen : NameSet := {}
  let mut stack := [root]
  let mut axs := #[]
  repeat
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if !seen.contains n then
        seen := seen.insert n
        let some c := k.find? n | throw <| IO.userError s!"missing dependency {n}"
        if c.isUnsafe || c.isPartial then
          throw <| IO.userError s!"non-kernel dependency {n}"
        if let .axiomInfo _ := c then axs := axs.push n
        for sub in c.getUsedConstantsAsSet do
          if !seen.contains sub then stack := sub :: stack
  return axs

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let loaded ← importModules #[{module := `GameTheory}] {} 0
  let mut modules := 0
  let mut extra := 0
  let mut dependencies : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for m in loaded.header.moduleNames, data in loaded.header.moduleData do
    if inProject m then
      modules := modules + 1
      for i in data.imports do
        if !inProject i.module then
          dependencies := dependencies.insert i.module
      for c in data.constants do
        -- Like Lean.Environment.replay, ignore compiler code outside
        -- the kernel proof language. Specializations may have
        -- axiomInfo with isUnsafe true. None are in the replay base.
        if c.isUnsafe || c.isPartial then
          extra := extra + 1
        else
          if let .axiomInfo _ := c then
            throw <| IO.userError s!"unexpected project axiom {c.name}"
          decls := decls.insert c.name c
  let mut imports := #[]
  for n in dependencies do imports := imports.push {module := n : Import}
  let base ← importModules imports {} 0
  for n in base.header.moduleNames do
    if inProject n then throw <| IO.userError s!"unexpected base module {n}"
  IO.println s!"Lean {Lean.versionString}"
  IO.println s!"Base modules {base.header.moduleNames.size}, project modules {modules}"
  IO.println s!"Replaying {decls.size} declarations. Skipping {extra} unsafe or partial auxiliary declarations."
  for (n, _) in decls do
    if base.contains n then throw <| IO.userError s!"already present {n}"
  -- Replay in import order. At each module boundary retain exactly
  -- the checked kernel environment, discarding the frontend's
  -- per-module index of unqualified private declaration names.
  let mut checked := base
  for m in loaded.header.moduleNames, data in loaded.header.moduleData do
    if inProject m then
      let mut batch : Std.HashMap Name ConstantInfo := {}
      for c in data.constants do
        if !c.isUnsafe && !c.isPartial then
          -- Two clients of a definition can both request the same
          -- equation lemma. Only an identical declaration is reused.
          if let some prev := checked.toKernelEnv.find? c.name then
            if prev.type != c.type || prev.levelParams != c.levelParams ||
                prev.value? true != c.value? true then
              throw <| IO.userError s!"conflicting duplicate {c.name} in {m}"
          else
            batch := batch.insert c.name c
      let next ← checked.replay batch
      checked := Environment.ofKernelEnv next.toKernelEnv
  for (n, _) in decls do
    if (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"missing after replay {n}"
  IO.println "Kernel replay succeeded."
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for n in targets do
    unless decls.contains n do throw <| IO.userError s!"absent from project {n}"
    let some (.thmInfo _) := checked.toKernelEnv.find? n
      | throw <| IO.userError s!"expected a theorem {n}"
    let axs ← dependenciesOf checked.toKernelEnv n
    IO.println s!"{n} uses {axs.toList}"
    for ax in axs do
      unless allowed.contains ax do throw <| IO.userError s!"unexpected axiom {ax}"
  IO.println "All endpoint declarations and axiom checks passed."
