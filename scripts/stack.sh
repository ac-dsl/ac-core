#!/bin/sh
# Check the whole AC stack after a change anywhere in it: each package that is checked out next to
# ac-core, in dependency order, with its own build script (tests and doc checks included). Stops at
# the first failure and exits non-zero, naming the package. A package not checked out is skipped.
# Prints each package's wall time, the evidence a performance proposal needs (AGENTS.md, rule 0); for a
# clean figure, delete the package's `.lake/build` first.
#
#   scripts/stack.sh            # ac-core, ac-lang, ac-helpers, ac-classical, then the examples
#   scripts/stack.sh ac-otp     # only the named packages, still in dependency order
#   LINT=1 scripts/stack.sh     # and the linters of the packages that pass them
cd "$(dirname "$0")/../.." || exit 1
order="ac-core ac-lang ac-helpers ac-classical ac-otp ac-schnorr"
[ $# -gt 0 ] && order=$(for p in $order; do for a in "$@"; do [ "$p" = "$a" ] && echo "$p"; done; done)
# `LINT=1 scripts/stack.sh` also runs `lake lint` (Batteries' linters) where a package passes them: a few
# minutes, so off by default; CI always lints. ac-core's lint findings await the user's approval.
lint() { [ -n "$LINT" ] || return 0; out=$(cd "$1" && lake lint 2>&1) || { printf '%s\n' "$out" | tail -30; return 1; }; }
for p in $order; do
  [ -x "$p/build.sh" ] || { echo "stack: $p not checked out, skipped"; continue; }
  echo "stack: $p"
  t0=$(date +%s)
  case $p in
    ac-core) "$p/build.sh" && python3 "$p/scripts/literate.py" --check ;;
    ac-lang|ac-classical) "$p/build.sh" test && lint "$p" ;;
    ac-helpers) "$p/build.sh" && lint "$p" ;;
    *) "$p/build.sh" ;;
  esac || { echo "stack: $p FAILED"; exit 1; }
  echo "stack: $p ok, $(( $(date +%s) - t0 )) s"
done
echo "stack: all green"
