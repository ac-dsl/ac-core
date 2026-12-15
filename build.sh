#!/bin/sh
# Build and show only diagnostics; exits with lake's status, so a failed build fails the script.
# Fetches Mathlib's prebuilt cache on first run so a clean checkout does not compile Mathlib.
cd "$(dirname "$0")" || exit 1
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  lake exe cache get || echo "build.sh: warning: could not fetch Mathlib cache; building from source" >&2
fi
out=$(timeout 1800 lake build "$@" 2>&1); status=$?
printf '%s\n' "$out" | grep -v "^✔\|^⣿\|^trace:\|Building\|^info: \[\|^ *\[apply\]\|^Hint\|^Note: This linter\|^$" | head -"${LINES_MAX:-80}"
exit $status
