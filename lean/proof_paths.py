"""Display and check the import separation of the two proofs.

This is a source map, independent of the checking of the mathematical terms.
The Lean replay tools validate the terms.
"""
from pathlib import Path
import re

root = Path(__file__).resolve().parent
files = [root / "GameTheory.lean"] + sorted((root / "FixedPointTheorems").rglob("*.lean"))
files += sorted((root / "GameTheory").rglob("*.lean"))
source = {".".join(p.relative_to(root).with_suffix("").parts): p.read_text() for p in files}
imports = {m: set(re.findall(r"^import\s+([\w.]+)", text, re.MULTILINE)) for m, text in source.items()}
outside = set().union(*imports.values()).difference(imports)
assert all(p.startswith("Mathlib.") for p in outside), sorted(outside)
assert outside == set((root / "cache-modules.txt").read_text().split()), sorted(outside)

def closure(*modules):
    pending = list(modules)
    seen = set()
    while pending:
        name = pending.pop()
        if name not in seen and name in source:
            seen.add(name)
            pending.extend(imports[name])
    return seen

assert set(source) == closure("GameTheory")
general = closure("GameTheory.Uniform")
quitting = closure("GameTheory.Quitting")
assert "GameTheory.Uniform" not in quitting
assert "GameTheory.Quitting" not in general
assert not any(m.startswith("GameTheory.Absorbing.") for m in general)
assert all(m.startswith(("GameTheory.Absorbing.", "FixedPointTheorems.")) or
           m in {"GameTheory." + x for x in
                 ("Quitting", "Game", "Law", "Finite", "Imports", "Nash",
                  "Continuation", "Descent", "Identification")} for m in quitting)
assert closure("GameTheory.Specification.Model") == {
    "GameTheory.Imports", "GameTheory.Specification.Model"}
assert "GameTheory.Uniform" not in closure("GameTheory.Specification.Quitting",
                                          "GameTheory.Specification.OneLive")
assert "GameTheory.Quitting" not in closure("GameTheory.Specification.General")
assert "GameTheory.Uniform" not in closure("GameTheory.Paper.Alternative")
for p in ("Fresh.lean", "Replay.lean"):
    text = (root / p).read_text()
    names = re.findall(r"`([\w.]+)", text.split(": List Name := [", 1)[1].split("]", 1)[0])
    assert names == (root / "targets.txt").read_text().split(), p
print(len(source), "project modules")
print(len(outside), "direct mathlib imports")
print("General proof", len(general), "project modules")
print("Quitting proof", len(quitting), "project modules")
print("Shared modules")
for m in sorted(general & quitting):
    print(" ", m)
print("Modules unique to the quitting proof")
for m in sorted(quitting - general):
    print(" ", m)
print("Both import paths and the replay target lists passed the checks.")
