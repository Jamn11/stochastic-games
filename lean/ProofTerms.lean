import GameTheory

/-!
# Collect references from the compiled terms

This optional client emits one tab-separated record per safe project
declaration. The records distinguish references in values (including
proofs) from those in types. Positions come from the Lean elaborator.
This file is not used by any proof.
-/
open Lean

namespace TermReport

def project (m : Name) : Bool :=
  (`GameTheory).isPrefixOf m || (`FixedPointTheorems).isPrefixOf m

def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

def refs (names : NameSet) (expr : Expr) : String :=
  String.intercalate " " ((expr.getUsedConstants.filter names.contains).toList.map Name.toString)

def collect : CoreM Unit := do
  let env ← getEnv
  let mut decls : Array (Name × ConstantInfo) := #[]
  let mut names : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if project m then
      for c in data.constants do
        if c.isUnsafe || c.isPartial || names.contains c.name then continue
        decls := decls.push (m,c)
        names := names.insert c.name
  for (m,c) in decls do
    let range ← findDeclarationRangesCore? c.name
    let first := range.map (·.range.pos.line) |>.getD 0
    let last := range.map (·.range.endPos.line) |>.getD 0
    let body := (c.value? true).map (refs names) |>.getD ""
    IO.println (String.intercalate "\t" [m.toString,c.name.toString,kind c,
      toString first,toString last,body,refs names c.type])

set_option maxHeartbeats 0 in
#eval collect

end TermReport
