#!/usr/bin/env bash
# Compile the single-file proofs separately and compare their endpoints.
# An optional pair of absolute executable paths also checks both exports.
set -euo pipefail
cd "$(dirname "$0")"
if [ "$#" -ne 0 ] && [ "$#" -ne 2 ]; then
  printf 'Usage: bash check_single.sh [lean4export_path nanoda_path]\n' >&2
  exit 2
fi
src=$(cd ../standalone && pwd)
dest="$PWD/.lake/one-file"
mkdir -p "$dest"
lake build GameTheory >&2
for name in Quitting General; do
  lake env lean -j 1 -t 0 --root="$src" -o "$dest/$name.olean" "$src/$name.lean" >&2
done
lake env lean --run Compare.lean "$dest"
if [ "$#" -eq 2 ]; then
  bash single_external.sh "$dest" "$1" "$2"
fi
