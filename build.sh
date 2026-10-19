#!/bin/sh
# Build and show only diagnostics.
cd "$(dirname "$0")" && timeout 1800 lake build "$@" 2>&1 | grep -v "^✔\|^⣿\|^trace:\|Building\|^info: \[\|^ *\[apply\]\|^Hint\|^Note: This linter\|^$" | head -${LINES_MAX:-80}
