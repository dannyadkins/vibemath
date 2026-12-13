#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4\.36\.0,'
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
for module in Fourier Marking PadicDigits Crossing Baker Mixed Slope Selection; do
  lean -j 2 -DwarningAsError=true -o "$out/$module.olean" "$module.lean"
  leanchecker -v "$module"
done
