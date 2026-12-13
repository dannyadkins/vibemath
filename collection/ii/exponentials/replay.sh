#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4\.36\.0,'
out=$(mktemp -d)
echo "Build directory $out"
export LEAN_PATH="$out:$LEAN_PATH"
lean -j 2 -DwarningAsError=true -o "$out/Tangent.olean" Tangent.lean
leanchecker -v Tangent
