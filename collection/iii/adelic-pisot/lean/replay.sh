#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4\.36\.0,'
out=$(mktemp -d)
echo "Build directory $out"
export LEAN_PATH="$out:$LEAN_PATH"
for unit in Universal SmallPoints Jets Pairs Clusters TraceBound Bounded Balance LocalLift Independence Frobenius Adelic; do
  lean -j 2 -DwarningAsError=true -o "$out/$unit.olean" "$unit.lean"
  leanchecker -v "$unit"
done
