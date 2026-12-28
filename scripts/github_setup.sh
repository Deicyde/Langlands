#!/usr/bin/env bash
# Settings of the GitHub repository, for maintainers. Every step can be repeated.
#
#   scripts/github_setup.sh labels         # create or update the labels
#   scripts/github_setup.sh contributors   # the branch `contributors` with the list of trusted contributors
#   scripts/github_setup.sh issues         # let CI on main open one issue for each task
#   scripts/github_setup.sh live           # after the repository is public: dashboard, schedules, protection of main
set -euo pipefail
cd "$(dirname "$0")/.."
repo="$(python3 -c 'import sys; sys.path.insert(0, "scripts"); import common; print(common.REPO)')"

label() { gh label create "$1" --repo "$repo" --color "$2" --description "$3" --force >/dev/null && echo "label $1"; }

labels() {
  label task 5319e7 "A task: an open goal in Lean, or a file in roadmap/tasks" &
  label available 0e8a16 "Nobody has claimed this task: comment /claim" &
  label claimed fbca04 "Somebody is working on this task" &
  label reserved bfbfbf "For maintainers, can't be claimed" &
  label shared c2e0c6 "Several people may work on this, no claim needed" &
  wait
  label starter 7057ff "A good first task" &
  label large b60205 "Needs days, or has to be split first" &
  label standard-result c5def5 "A theorem from the literature" &
  label definition 1d76db "Define something in Lean" &
  label statement-task 1d76db "Put a theorem into Lean, with sorry" &
  label upstream 006b75 "Belongs in TauCeti or Mathlib" &
  label audit d4c5f9 "Compare with the paper or with a source; no Lean needed" &
  wait
  label infra-task ededed "Work on the scripts and the dashboard" &
  label statement d93f0b "A Lean statement or definition seems wrong" &
  label math-issue d93f0b "A step of the paper seems wrong or incomplete" &
  label question cc317c "A question" &
  label infra ededed "Build, CI, scripts" &
  label main-broken b60205 "CI fails on main" &
  wait
  python3 - <<'PY' | while IFS=$'\t' read -r name text; do label "$name" bfd4f2 "$text"; done
import json
for m in json.load(open("roadmap/milestones.json")):
    print(m["id"], m["title"], sep="\t")
for a in json.load(open("roadmap/concepts.json"))["areas"]:
    print("area:" + a["id"], a["title"], sep="\t")
PY
}

contributors() {
  if gh api "repos/$repo/contents/trusted-contributors.txt?ref=contributors" >/dev/null 2>&1; then
    echo "the branch contributors exists"
    return
  fi
  text="# GitHub logins of the trusted contributors, one per line. They can hold more tasks and review, and
# their proofs merge without a review. Maintainers (.github/CODEOWNERS) needn't be listed.
# To add somebody: scripts/contributors.py add LOGIN, or edit this file in the browser."
  blob="$(gh api "repos/$repo/git/blobs" -f content="$text
" --jq .sha)"
  tree="$(gh api "repos/$repo/git/trees" -f "tree[][path]=trusted-contributors.txt" -f "tree[][mode]=100644" \
    -f "tree[][type]=blob" -f "tree[][sha]=$blob" --jq .sha)"
  commit="$(gh api "repos/$repo/git/commits" -f message="The list of trusted contributors" -f tree="$tree" --jq .sha)"
  gh api "repos/$repo/git/refs" -f ref=refs/heads/contributors -f sha="$commit" --jq .ref
}

issues() {
  gh variable set ISSUES --repo "$repo" --body true
  gh workflow run ci.yml --repo "$repo" --ref main
  echo "CI on main now opens the issues, two seconds apart."
}

live() {
  if [ "$(gh api "repos/$repo" --jq .private)" = true ]; then
    echo "The repository is private. Pages and branch protection need a public repository (or a paid plan)." >&2
    exit 1
  fi
  gh api -X POST "repos/$repo/pages" -f build_type=workflow >/dev/null 2>&1 \
    || gh api -X PUT "repos/$repo/pages" -f build_type=workflow >/dev/null
  gh repo edit "$repo" --homepage "https://$(echo "${repo%%/*}" | tr '[:upper:]' '[:lower:]').github.io/${repo##*/}/" \
    --enable-squash-merge --enable-merge-commit=false --enable-rebase-merge=false --delete-branch-on-merge
  # `quick` and `build` come from CI, `review` from scripts/review_gate.py. Maintainers can still repair main by hand.
  gh api -X PUT "repos/$repo/branches/main/protection" --input - >/dev/null <<'JSON'
{"required_status_checks": {"strict": false, "contexts": ["quick", "build", "review"]},
 "enforce_admins": false, "required_pull_request_reviews": null, "restrictions": null,
 "allow_force_pushes": false, "allow_deletions": false}
JSON
  gh api -X PUT "repos/$repo/branches/contributors/protection" --input - >/dev/null <<'JSON'
{"required_status_checks": null, "enforce_admins": false,
 "required_pull_request_reviews": {"required_approving_review_count": 1},
 "restrictions": null, "allow_force_pushes": false, "allow_deletions": false}
JSON
  gh variable set LIVE --repo "$repo" --body true
  gh workflow run dashboard.yml --repo "$repo" --ref main
  gh workflow run maintenance.yml --repo "$repo" --ref main
  echo "live"
}

case "${1:-}" in
  labels | contributors | issues | live) "$1" ;;
  *) sed -n '2,8s/^# \{0,1\}//p' "$0"; exit 2 ;;
esac
