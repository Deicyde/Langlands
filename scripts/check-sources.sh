#!/usr/bin/env bash
# Reject constructs that proofs never need: axioms, unsafe code, kernel
# bypasses, and code that runs when a file is compiled (it would run on every
# contributor's and reviewer's machine). Text search only, so CI runs it
# before it compiles anything.
#
#   scripts/check-sources.sh [FILE_OR_DIR...]
#
# Adapted from AnabLab/section-conjecture (Apache-2.0).
set -uo pipefail
cd "$(dirname "$0")/.." || exit 2
[ $# -gt 0 ] || set -- Functoriality Functoriality.lean roadmap
status=0

if find "$@" -type l | grep .; then
  echo "::error::symbolic links are not allowed here, because this search doesn't follow them"
  status=1
fi

scan() { grep -rnE --include='*.lean' "$1" "${@:3}" && { echo "::error::$2"; status=1; }; return 0; }

scan 'skipKernelTC|addDeclWithoutChecking|implemented_by|native_decide|\bofReduceBool\b|(@\[|attribute *\[)[^]]*\bextern\b|^\s*((private|protected|noncomputable|@\[[^]]*\]) *)*(axiom|unsafe)\s|\bunsafe\s+(def|instance|abbrev|opaque|inductive|structure|theorem)\b|set_option\s+debug\.' \
  "forbidden construct (axiom, unsafe code, native_decide or kernel bypass)" "$@"
scan '#(eval|exit|guard|synth|reduce)|\brun_(cmd|elab|meta|tac)\b|\bby_elab\b|\beval%|\bIO\b|\b(builtin_)?(initialize|simproc|dsimproc)(_decl)?\b|\b(elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat|command_elab|term_elab|app_unexpander|app_delab|delab)\b|\b(Core|Meta|Tactic|TermElab|CommandElab|Macro|Delab|Unexpand)M\b|\bLean\.(Elab|Meta|Parser)\b|\bmeta +(import|section|def|instance|abbrev|partial|unsafe|mutual)\b|(@\[|attribute *\[)[^]]*\b((builtin_)?init|tactic|norm_num|positivity)\b' \
  "code that runs at compile time (#eval, run_cmd, IO, initialize, custom syntax, macros or elaborators; in a comment, use another word)" "$@"
scan '(@\[|\battribute *\[)[^]]*$' "an attribute has to end on the line where it starts, so that this search sees all of it" "$@"
exit $status
