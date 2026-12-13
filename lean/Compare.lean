import Lean

/-!
Compare the compiled endpoint types, their direct proof terms and the
definitions occurring in their types between a single file and the modular proof. This is a reading and
validation tool. It is not an input to any theorem.
-/
open Lean

def roots (short : Bool) : List Name :=
  if short then [`SG.Absorbing.uniform_single_safe, `SG.Quitting.uniform,
    `PublicGame.same_payoff, `PublicGame.OneLive.uniform,
    `PublicGame.Quitting.uniform, `PublicGame.Quitting.immediate]
  else [`SG.Game.uniform, `SG.Game.uniform_explicit, `PublicGame.same_payoff,
        `PublicGame.existence, `PublicGame.uniform]

def project (m : Name) : Bool :=
  (`GameTheory).isPrefixOf m || (`FixedPointTheorems).isPrefixOf m

abbrev Constants := Std.HashMap Name ConstantInfo

def modular : IO Constants := do
  let mut table : Constants := {}
  let mut seen : NameSet := {}
  let mut todo := [`GameTheory]
  while !todo.isEmpty do
    let n::rest := todo | unreachable!
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let (md,_) ← readModuleData (← findOLean n)
    for c in md.constants do
      if !c.isUnsafe && !c.isPartial then table := table.insert c.name c
    for m in md.imports do
      if project m.module then todo := m.module :: todo
  return table

def shape (c : ConstantInfo) : Nat :=
  match c with
  | .axiomInfo _ => 0
  | .defnInfo _ => 1
  | .thmInfo _ => 2
  | .opaqueInfo _ => 3
  | .quotInfo _ => 4
  | .inductInfo _ => 5
  | .ctorInfo _ => 6
  | .recInfo _ => 7

/-- The two synthetic names that differ inside the endpoint definitions.
The declarations themselves are checked as theorems below. -/
def renumber (n : Name) : Name :=
  if n == `SG.joint._proof_3 then `SG.joint._proof_5
  else if n == `SG.Law.dirac._proof_1 then `SG.Law.dirac._proof_3
  else n

def align (e : Expr) : Expr := e.replace fun x =>
  match x with
  | .const n u => if renumber n != n then some (.const (renumber n) u) else none
  | _ => none

def compareFile (base : Constants) (file : System.FilePath) (short : Bool) : IO Unit := do
  let (md,_) ← readModuleData file
  let label := if short then "Quitting" else "General"
  IO.println s!"{label}.lean"
  for m in md.imports do
    unless m.module == `Init || (`Mathlib).isPrefixOf m.module do
      throw <| IO.userError s!"Unexpected import {m.module}"
  IO.println "All direct imports are Init or mathlib."
  let mut single : Constants := {}
  for c in md.constants do
    if !c.isUnsafe && !c.isPartial then single := single.insert c.name c
  let opposite := if short then `SG.Game.uniform else `SG.Absorbing.uniform_single_safe
  if single.contains opposite then throw <| IO.userError s!"Found {opposite}"
  let mut todo := roots short
  let mut seen : NameSet := {}
  let mut count := 0
  while !todo.isEmpty do
    let n :: rest := todo | unreachable!
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some c := base[n]? | throw <| IO.userError s!"Missing modular declaration {n}"
    let some d := single[renumber n]? | throw <| IO.userError s!"Missing single-file declaration {n}"
    if c.type != d.type || c.levelParams != d.levelParams || shape c != shape d then
      throw <| IO.userError s!"Different declaration type at {n}"
    if renumber n != n then
      unless c.isTheorem && d.isTheorem do
        throw <| IO.userError s!"Expected generated theorem at {n}"
      if c.value? true != d.value? true then
        throw <| IO.userError s!"Different proof of {n}"
      IO.println s!"Matching helper type and proof {n} / {renumber n}"
    if (roots short).contains n then
      unless c.isTheorem do throw <| IO.userError s!"Expected theorem at {n}"
      if c.value? true != d.value? true then
        throw <| IO.userError s!"Different endpoint term at {n}"
      IO.println s!"Matching endpoint type and proof term {n}"
    -- Trace declarations in the *statements*. The endpoint proof terms
    -- themselves were compared above, without rewriting them. This is
    -- not a comparison of the bodies of all intermediate theorems.
    let mut refs := c.type.getUsedConstantsAsSet
    unless c.isTheorem do
      if (c.value? true).map align != d.value? true then
        throw <| IO.userError s!"Different defining expression at {n}"
      if (c.value? true).isSome then
        IO.println s!"Matching definition {n}"
        count := count + 1
      refs := c.getUsedConstantsAsSet
    for ref in refs do
      if base.contains ref || single.contains ref then todo := ref :: todo
  IO.println s!"Matched {seen.toList.length} declaration types and {count} defining expressions."
  IO.println s!"The alternative proof endpoint {opposite} is absent."

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [dir] := args | throw <| IO.userError "Pass the directory of the two single-file .oleans"
  let base ← modular
  let dir := System.FilePath.mk dir
  compareFile base (dir / "General.olean") false
  compareFile base (dir / "Quitting.olean") true
