#!/usr/bin/env bash
# Check exported terms from each independent single-file module.
# Use after the Lean comparison in check_single.sh.
set -euo pipefail
cd "$(dirname "$0")"
if [ "$#" -ne 3 ]; then
  printf 'Provide absolute paths to the object directory, lean4export and nanoda_bin.\n' >&2
  exit 2
fi
dir=$1
exporter=$2
checker=$3
for name in Quitting General; do
  test -f "$dir/$name.olean"
  if [ "$name" = Quitting ]; then
    roots=(SG.Absorbing.uniform_single_safe SG.Quitting.uniform PublicGame.same_payoff
           PublicGame.OneLive.uniform PublicGame.Quitting.uniform PublicGame.Quitting.immediate)
  else
    roots=(SG.Game.uniform SG.Game.uniform_explicit PublicGame.same_payoff
           PublicGame.existence PublicGame.uniform)
  fi
  config="$dir/$name.json"
  python3 - "$config" "${roots[@]}" <<'PY'
from pathlib import Path
import json,sys
cfg = json.loads(Path("nanoda.json").read_text())
cfg["pp_declars"] = sys.argv[2:]
Path(sys.argv[1]).write_text(json.dumps(cfg,indent=2)+"\n")
PY
  printf 'Independent export of %s.lean\n' "$name"
  LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}" lake env "$exporter" "$name" -- "${roots[@]}" |
    "$checker" "$config"
done
