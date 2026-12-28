#!/usr/bin/env bash
# First-time setup, and again after a change of the versions in lakefile.toml: installs the toolchain,
# downloads the compiled dependencies and builds the project. Needs about 13 GB of disk and no compilation of
# Mathlib or TauCeti.
#
#   scripts/setup.sh
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/env.sh
if ! command -v lake >/dev/null; then
  echo "Lean is not installed. Install elan first: https://lean-lang.org/install/" >&2
  exit 1
fi
echo ">> sources and compiled files of Mathlib"
lake exe cache get 2>&1 | tr '\r' '\n' | grep -v '^Downloaded: [0-9]* file(s)' | tail -3
echo ">> list of the compiled files of TauCeti (they are downloaded when they are needed)"
lake cache get --package=TauCeti --mappings-only 2>&1 | tail -2
echo ">> build"
lake build 2>&1 | grep -vE '^(✔|ℹ|⚠) |declaration uses `sorry`' | tail -20
