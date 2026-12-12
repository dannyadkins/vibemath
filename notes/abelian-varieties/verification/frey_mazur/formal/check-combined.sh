#!/bin/sh
# Run inside lake env from the bundle root. Only mathlib imports survive.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
lean --version
python3 frey_mazur/formal/combine.py "$build/ColemanVerification.lean"
export LEAN_PATH="$build:$LEAN_PATH"
lean -R "$build" -o "$build/ColemanVerification.olean" "$build/ColemanVerification.lean"
leanchecker -v ColemanVerification
echo "Kernel replay passed for ColemanVerification"
