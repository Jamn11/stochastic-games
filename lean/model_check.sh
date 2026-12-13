#!/usr/bin/env bash
# Run after building GameTheory. These extra clients do not change the library.
set -euo pipefail
cd "$(dirname "$0")"
if [ "$#" -ne 2 ]; then
  printf 'Provide absolute paths to lean4export and nanoda_bin.\n' >&2
  exit 2
fi
for n in HistoryAudit ConditionalAudit; do
  lake env lean -t 0 -o ".lake/build/lib/lean/$n.olean" "$n.lean" >&2
done
names=()
while IFS= read -r n; do names+=("$n"); done < model-targets.txt
lake env "$1" HistoryAudit ConditionalAudit -- "${names[@]}" | "$2" model-nanoda.json
