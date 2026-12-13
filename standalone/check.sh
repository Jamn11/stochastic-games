#!/bin/sh
# Check either file in a Lean project with only a mathlib dependency.
set -eu
cd "$(dirname "$0")"
if [ "${1-}" = "--cache" ]; then
  fetch=1
  shift
else
  fetch=0
fi
case "${1-}" in
  General|Quitting) names="$1" ;;
  '') names="Quitting General" ;;
  *) printf 'Usage: sh check.sh [--cache] [General|Quitting]\n' >&2; exit 2 ;;
esac
for name in $names; do
  if [ "$fetch" = 1 ]; then
    MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get $(sed -n 's/^import \(Mathlib\..*\)$/\1/p' "$name.lean")
  fi
  printf 'Checking %s.lean\n' "$name"
  lake env lean -t 0 -j 1 "$name.lean"
done
