# Settings for `lake` in this project. Source it before you run `lake` yourself:
#
#   . scripts/env.sh
#
# TauCeti publishes its compiled files for Lake's artifact cache. Without this setting Lake would compile
# TauCeti from source.
export LAKE_ARTIFACT_CACHE=true
# `lake update` and `lake build` should not start a download of all of Mathlib by themselves.
export MATHLIB_NO_CACHE_ON_UPDATE=1
export PATH="$HOME/.elan/bin:$PATH"
