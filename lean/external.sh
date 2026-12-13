#!/usr/bin/env bash
# Optional additional validation. Build the three pinned checkers as
# described in the README before running this script.
set -euo pipefail
cd "$(dirname "$0")"
if [ "$#" -ne 3 ]; then
  printf 'Provide absolute paths to lean4lean, lean4export and nanoda_bin.\n' >&2
  exit 2
fi
lake build GameTheory
# Check one module at a time, taking its imported environment as given.
LEAN_NUM_THREADS=1 lake env "$1" --verbose FixedPointTheorems GameTheory
# Export just the dependency closure of the 21 selected theorems.
# The config causes any extra axiom to be a hard error.
names=()
while IFS= read -r n; do names+=("$n"); done < targets.txt
lake env "$2" GameTheory -- "${names[@]}" | "$3" nanoda.json
