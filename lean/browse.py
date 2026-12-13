"""Build or verify the self-contained proof browser and reference report.

Requires Python 3.10+, no Python packages. Run after 'lake build GameTheory'.
Reference edges are obtained from Lean declarations, never from string matching.
"""
from collections import deque
import argparse
import json
from pathlib import Path
import subprocess

here = Path(__file__).resolve().parent
assertions = {
    "PublicGame.uniform": [
        "SG.Game.uniform", "SG.Game.Return.merge", "SG.Game.continuation_of_crossing",
        "SG.Game.uniform_of_data", "SG.Game.alternative_of_obstruction",
        "SG.Embedding.index_moving", "PublicGame.reply_value", "PublicGame.weights",
        "fixed_point_unit_cube"],
    "PublicGame.OneLive.uniform": ["SG.Absorbing.uniform_single_safe", "SG.Absorbing.at_exit"],
    "PublicGame.Quitting.immediate": [
        "SG.Arena.safe_solution", "SG.Arena.implement", "SG.DescentData.impossible",
        "PublicGame.reply_value", "PublicGame.weights", "fixed_point_unit_cube"],
    "SG.Game.finite_alternative": ["SG.Plan.best_iff", "SG.Game.crossing"],
    "SG.FTV.payoff": ["SG.FTV.cyclic"],
    "SG.FTV.no_stationary_payoff": ["SG.FTV.obstruction"],
}


def read_table(tsv):
    table = {}
    for line in tsv.splitlines():
        m, n, k, start, end, body, tp = line.split("\t")
        if k == "axiom" or n in table:
            raise ValueError(line)
        table[n] = (m, k, int(start), int(end), sorted(set(body.split())), sorted(set(tp.split())))
    for name, (_, _, _, _, body, tp) in table.items():
        unknown = [n for n in body + tp if n not in table]
        if unknown:
            raise ValueError((name, unknown))
    return dict(sorted(table.items()))


def walk(table, root, only_theorems):
    parent = {root: None}
    todo = deque([root])
    while todo:
        n = todo.popleft()
        row = table[n]
        for name in row[4] if only_theorems else row[4] + row[5]:
            if name in parent or (only_theorems and table[name][1] != "theorem"):
                continue
            parent[name] = n
            todo.append(name)
    return parent


def trace(tree, name):
    steps = []
    while name:
        steps.append(name)
        name = tree[name]
    return " → ".join(reversed(steps))


def report(table):
    lines = [
        "References in the compiled mathematical declarations",
        "",
        f"{len(table)} safe, nonpartial project declarations, including generated auxiliaries.",
        "Each arrow follows a theorem constant appearing in the preceding proof term.",
        "Counts below include the starting theorem and generated theorems.",
        "Only project theorems are counted. Types and definition bodies are omitted",
        "from the displayed paths. These are syntactic references, not a test of necessity.",
        "See ProofPaths.txt for source imports and Fresh.txt for the full kernel replay.",
    ]
    for root, required in assertions.items():
        tree = walk(table, root, True)
        lines.extend(["", f"{root} reaches {len(tree)} project theorems including itself."])
        for name in required:
            if name not in tree:
                raise ValueError(f"Missing proof-term path from {root} to {name}")
            lines.append("  " + trace(tree, name))
    # For the separation test, include types and definition bodies as well.
    general = set(walk(table, "PublicGame.uniform", False))
    short = set(walk(table, "PublicGame.OneLive.uniform", False))
    short.update(walk(table, "PublicGame.Quitting.immediate", False))
    if any(table[n][0].startswith(("GameTheory.Absorbing.", "GameTheory.Quitting")) for n in general):
        raise ValueError("Absorbing proof in general path")
    allowed = {"GameTheory." + m for m in (
        "Imports", "Law", "Finite", "Game", "Identification", "Continuation", "Descent",
        "Nash", "Quitting", "Specification.Model", "Specification.Split", "Specification.Probability",
        "Specification.Bridge", "Specification.OneLive", "Specification.Quitting")}
    for n in short:
        m = table[n][0]
        if m not in allowed and not m.startswith(("FixedPointTheorems.", "GameTheory.Absorbing.")):
            raise ValueError(f"Unexpected module on one-live-state path {m} at {n}")
    lines += ["", "Project references including types and definition bodies",
              "The general path contains no result from the absorbing-game proof.",
              "The one-live-state and quitting paths use only their own modules, the shared",
              "tools and the trajectory specification. All required paths were found."]
    return "\n".join(lines) + "\n"


def render(table):
    modules = {}
    for f in [here / "GameTheory.lean", *sorted((here / "GameTheory").rglob("*.lean")),
              *sorted((here / "FixedPointTheorems").rglob("*.lean"))]:
        name = ".".join(f.relative_to(here).with_suffix("").parts)
        modules[name] = f.read_text(encoding="utf8")
    lens = {m: len(src.splitlines()) for m, src in modules.items()}
    for n, (m, _, a, b, _, _) in table.items():
        if not (0 <= a <= b <= lens[m]):
            raise ValueError((n, a, b, m))
    license_text = (here / "FixedPointTheorems/LICENSE").read_text(encoding="utf8")
    data = {"nodes": table, "src": modules, "roots": list(assertions), "license": license_text}
    raw = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    template = (here / "guide/BrowserTemplate.html.in").read_text(encoding="utf8")
    if template.count("@@DATABASE@@") != 1:
        raise ValueError("Template marker")
    return template.replace("@@DATABASE@@", raw)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="compare both outputs without writing")
    args = parser.parse_args()
    records = subprocess.check_output(["lake", "env", "lean", "-t", "0", "ProofTerms.lean"],
                                      cwd=here, encoding="utf8")
    table = read_table(records)
    for name, text in [("ProofTerms.txt", report(table)), ("ProofBrowser.html", render(table))]:
        path = here / name
        if args.verify:
            if path.read_text(encoding="utf8") != text:
                raise ValueError(f"Mismatch in {name}")
            print("Verified", name)
        else:
            path.write_text(text, encoding="utf8")
            print("Wrote", name)


if __name__ == "__main__":
    main()
