#!/usr/bin/env bash
# Move to another snapshot of TauCeti, with the Lean version and the Mathlib commit that it uses:
#
#   scripts/bump.sh main-2027-01-10
#
# TauCeti asks other projects to use its snapshot tags (main-YYYY-MM-DD) or version tags, never main itself.
# Then run scripts/setup.sh and scripts/check.sh, repair what broke, and open a pull request.
set -euo pipefail
cd "$(dirname "$0")/.."
tag="${1:?which tag of TauCeti?}"
raw="https://raw.githubusercontent.com/TauCetiProject/TauCeti/$tag"
curl -fsSL "$raw/lean-toolchain" > /tmp/ffl-toolchain
curl -fsSL "$raw/lake-manifest.json" > /tmp/ffl-manifest
mathlib="$(python3 -c 'import json; print(next(p["rev"] for p in json.load(open("/tmp/ffl-manifest"))["packages"] if p["name"] == "mathlib"))')"
cp /tmp/ffl-toolchain lean-toolchain
python3 - "$tag" "$mathlib" <<'PY'
import re, sys
tag, mathlib = sys.argv[1:]
s = open("lakefile.toml").read()
s, a = re.subn(r'(name = "TauCeti"\n(?:.*\n)*?rev = ")[^"]*', rf'\g<1>{tag}', s, count=1)
s, b = re.subn(r'(name = "mathlib"\n(?:.*\n)*?rev = ")[^"]*', rf'\g<1>{mathlib}', s, count=1)
assert a == b == 1, "lakefile.toml has an unexpected form"
open("lakefile.toml", "w").write(s)
PY
. scripts/env.sh
lake update
echo "TauCeti $tag, Mathlib $mathlib, $(cat lean-toolchain)"
