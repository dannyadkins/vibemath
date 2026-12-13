#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4\.36\.0,'
out=$(mktemp -d)
trap 'rm -f "$out/Lower.olean" "$out/Repeated.olean"; rmdir "$out" 2>/dev/null || true' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
for unit in Lower Repeated; do
  lean -j 2 -DwarningAsError=true -o "$out/$unit.olean" "$unit.lean"
  leanchecker -v "$unit"
done
python3 -B test.py
