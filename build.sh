#!/bin/sh
# Build and show only diagnostics; exits with lake's status, so a failed build fails the script.
cd "$(dirname "$0")" || exit 1
out=$(timeout 1800 lake build "$@" 2>&1); status=$?
printf '%s\n' "$out" | grep -v "^✔\|^⣿\|^trace:\|Building\|^info: \[\|^ *\[apply\]\|^Hint\|^Note: This linter\|^$" | head -"${LINES_MAX:-80}"
exit $status
