#!/bin/sh
# Run from a project with Lean and the mathlib dependencies installed.
# Use --cache on a fresh clone to fetch only the required mathlib cache.
set -eu
cd "$(dirname "$0")"
case "${1-}" in
  --cache) MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get $(cat cache-modules.txt) ;;
  '') ;;
  *) echo "Usage: sh verify.sh [--cache]" >&2; exit 2 ;;
esac
lean --version
lake --version
lake build GameTheory
for audit in Theorems SpecificationAudit Audit GeneralAudit PaperAudit ExampleAudit HistoryAudit ConditionalAudit
do
  printf '\nChecking %s.lean\n' "$audit"
  lake env lean -t 0 "$audit.lean"
done
printf '\nReplaying all project declarations\n'
lake env lean --run Replay.lean
printf '\nReplaying the theorem dependencies starting from an empty environment\n'
lake env lean --run Fresh.lean
