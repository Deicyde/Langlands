#!/usr/bin/env bash
# Build the project, or some modules of it, with the settings of scripts/env.sh:
#
#   scripts/build.sh [Functoriality.Lemmas.CriticalIdeals ...]
#
# Prints errors and warnings. The warnings about `sorry` are the open goals.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/env.sh
lake build "$@" 2>&1 | grep -vE '^(✔|ℹ) |^trace: '
exit "${PIPESTATUS[0]}"
