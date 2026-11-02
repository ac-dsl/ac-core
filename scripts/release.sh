#!/bin/sh
# Prepare a release of the four library packages (ac-core, ac-lang, ac-helpers, ac-classical).
#
# `main` of each repository has the DEVELOPMENT wiring: sibling checkouts (`path` requires, a shared
# `packagesDir`). A release has the PUBLISHED wiring: git requires on the tag. This script makes it, in
# clones, one package at a time in dependency order: a branch `release/vX.Y.Z` whose lakefile requires its
# dependencies from git at the tag, a manifest regenerated from scratch, a CI workflow, a build (and the
# tests of ac-lang and ac-classical), a commit, an annotated tag. Each package is pushed before the next
# is resolved, because the next one fetches it.
#
#   scripts/release.sh dry                     # bare repos under $WORK: the whole procedure, offline
#   scripts/release.sh publish https://github.com/OWNER   # push to OWNER/<package>.git (empty repos must exist)
#
# Environment: VERSION (default 0.1.0), WORK (default <checkouts>/.release). In `dry` mode the external
# packages (Mathlib, VCVio, ...) are linked from ac-core's `.lake/packages` instead of fetched, so only
# our four packages are compiled; `publish` fetches everything, as a user will.
set -e
MODE=${1:?usage: release.sh dry | publish BASE_URL}
VERSION=${VERSION:-0.1.0}
TAG=v$VERSION
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
WORK=${WORK:-$ROOT/.release}
EXT=$ROOT/ac-core/.lake/packages
case $MODE in
  dry) BASE=file://$WORK/bare ;;
  publish) BASE=${2:?publish needs the base URL, e.g. https://github.com/OWNER}
           BASE=${BASE%/} ;;
  *) echo "release.sh: mode is dry or publish"; exit 1 ;;
esac
rm -rf "$WORK/ws"; mkdir -p "$WORK/ws"
[ "$MODE" = dry ] && { rm -rf "$WORK/bare"; mkdir -p "$WORK/bare"; }

# The lakefile: local `path` requires become git requires at the tag; the shared packagesDir goes.
wire() {
  python3 - "$1" "$BASE" "$TAG" <<'EOF'
import re,sys
f,base,tag=sys.argv[1:4]
s=open(f).read()
s=re.sub(r"# Local development:[^\n]*\n# Drop this line[^\n]*\npackagesDir = [^\n]*\n\n?","",s)
s=re.sub(r'path = "\.\./([\w-]+)"',lambda m:f'git = "{base}/{m.group(1)}.git"\nrev = "{tag}"',s)
open(f,"w").write(s)
EOF
}

# The CI workflow. Unverified until the first push: Actions cannot be run here.
ci() {
  mkdir -p .github/workflows
  extra=""
  case $1 in
    ac-core) extra='      - name: The manual is not stale
        run: python3 scripts/literate.py --check' ;;
    ac-lang) extra='      - name: Tests and the manual check
        run: ./build.sh test' ;;
  esac
  cat > .github/workflows/ci.yml <<EOF
name: CI
on:
  push:
    branches: [main, 'release/**']
    tags: ['v*']
  pull_request:
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - name: No proof may switch the heartbeat limit off
        run: '! grep -rnE "set_option +maxHeartbeats +0" --include="*.lean" . --exclude-dir=.lake'
      - uses: leanprover/lean-action@v1
$extra
EOF
}

for p in ac-core ac-lang ac-helpers ac-classical; do
  echo "=========== $p"
  [ "$MODE" = dry ] && git init -q --bare "$WORK/bare/$p.git"
  git clone -q "$ROOT/$p" "$WORK/ws/$p"
  cd "$WORK/ws/$p"
  git checkout -q -b "release/$TAG"
  wire lakefile.toml
  ci "$p"
  rm -f lake-manifest.json
  if [ "$MODE" = dry ]; then
    mkdir -p .lake/packages
    for d in "$EXT"/*; do ln -s "$d" ".lake/packages/$(basename "$d")"; done
  fi
  lake update 2>&1 | grep -v '^info: \|Using cache\|No files\|Already decompressed\|post-update\|Current branch' | tail -5
  # honest only if the manifest names git sources, and no sibling path or shared packages directory
  if grep -q '"type": "path"' lake-manifest.json; then echo "FAIL: $p: the manifest has a path dependency"; exit 1; fi
  if grep -q '"packagesDir": "\.\./' lake-manifest.json; then echo "FAIL: $p: the manifest has a shared packagesDir"; exit 1; fi
  [ "$p" = ac-core ] || test -d .lake/packages/ACCore/.git || { echo "FAIL: $p: ACCore was not fetched from git"; exit 1; }
  lake build 2>&1 | tail -2
  case $p in ac-lang) ./build.sh test | tail -3 ;; ac-helpers|ac-classical) lake test 2>&1 | tail -2 ;; esac
  git add -A
  git diff --cached --quiet || git commit -q -m "Release wiring $TAG: git requires, regenerated manifest, CI"
  git tag -a "$TAG" -m "$p $TAG"
  if [ "$MODE" = dry ]; then
    git push -q "$WORK/bare/$p.git" "release/$TAG" "$TAG"
  else
    git remote add publish "$BASE/$p.git"
    git push publish "release/$TAG" "$TAG"
    # main too, so that the repository shows its README, licence and the development wiring
    (cd "$ROOT/$p" && git push "$BASE/$p.git" main)
  fi
  echo "ready: $p $(git rev-parse --short HEAD) tagged $TAG"
  cd "$ROOT"
done
echo "release.sh $MODE: done. Clones are in $WORK/ws"
