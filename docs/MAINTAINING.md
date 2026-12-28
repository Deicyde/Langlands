# For maintainers

Claims, review statuses, merges, issues for new goals and the dashboard run by themselves. This page lists what is left for the people named in [`.github/CODEOWNERS`](../.github/CODEOWNERS).

## What needs you

| When | What to do |
|---|---|
| A new contributor opens a first pull request | GitHub holds CI back until you press **Approve workflows to run**. Look at changes under `.github/` and `scripts/` first: CI runs the pull request's own version of them, though without secrets and with a token that can only read. |
| Somebody asks to join | `python3 scripts/contributors.py add LOGIN`. It takes effect at once. Trusted people can hold 12 tasks instead of 2 and review, and their proofs merge without a review. They need no push access. |
| A pull request changes a [protected path](../.github/CODEOWNERS) | Approve it on GitHub. A verdict in a comment is not enough here. |
| A pull request changes `.github/workflows/` | Merge it by hand when its checks pass. GitHub doesn't let the bot's token do that. |
| An issue has the label `main-broken` | CI has failed twice on `main`, and nothing merges until it passes. Merge the repair by hand. The issue closes by itself. |
| An issue has the label `statement` | Decide whether a statement is wrong. The next section says how to correct one. |

## Correcting a statement

CI rejects every change of a frozen statement or of an open goal. To allow one on purpose:

- **An open goal:** add its name and the reason to `scripts/statement-changes.txt` in the pull request that corrects it. Remove the line after the merge.
- **The main theorem or a definition it uses:** run `scripts/build.sh` and `scripts/check.sh`, read the difference it prints, and copy `.lake/check/interfaces.lock` to `scripts/interfaces.lock`.

Such a pull request needs a review by a second trusted person, also if it is yours. Without one you can only merge it by hand, so say in the pull request who has read it.

## A newer TauCeti

```bash
scripts/bump.sh main-2027-01-10     # a snapshot tag of TauCeti; it brings its own versions of Lean and Mathlib
scripts/setup.sh
scripts/check.sh
```

Repair what breaks and open a pull request. If only the hashes of frozen statements differ, because a definition of Mathlib or TauCeti changed, look at what changed there before you copy the new `interfaces.lock`.

## New tasks

An open goal in Lean becomes an issue when it reaches `main`. Any other task is a file in [`roadmap/tasks/`](../roadmap/tasks), described in the [roadmap's README](../roadmap/README.md), and becomes an issue in the same way. Don't write these issues by hand: CI updates and closes them.

## Settings of the repository

```bash
scripts/github_setup.sh live
```

This switches on GitHub Pages for the dashboard, protects the branches `main` and `contributors`, and sets the variable `LIVE`, which switches on the schedules of the maintenance bot and the dashboard. GitHub skips most scheduled runs. So the bot also starts after every CI run and every verdict, and the dashboard after every merge and claim. All of this has been set up. Run it again if a setting got lost or the repository gets a new name; every step can be repeated. GitHub redirects old links to a renamed repository, but not to its dashboard.

## When something hangs

```bash
python3 scripts/merge_ready.py --dry-run     # the state of main, then what keeps each pull request from merging
python3 scripts/review_gate.py --check 12    # whether pull request 12 has the review it needs, and why not
gh workflow run maintenance.yml              # run the bot now
gh workflow disable maintenance.yml          # stop all automatic merges; `enable` starts them again
```

After 60 days without activity GitHub switches off workflows that have a schedule. Then run `gh workflow enable maintenance.yml` and `gh workflow enable dashboard.yml`.

The bot tests `main` after every merge and merges the next pull request when that has passed, so a queue moves by one step every 10 to 20 minutes. Pull requests that only add proofs merge up to five at a time.
