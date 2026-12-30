# The roadmap

This folder describes the paper as data. The issues on GitHub and the [dashboard](https://deicyde.github.io/Langlands/) are made from it, and CI checks that it is consistent.

**All theorem numbers, pages and references in this folder are those of [version 1](https://jihaoliu.org/abs/2612.0205v1/) of the paper.** The project is moving to [version 2](https://jihaoliu.org/abs/2612.0205v2/), which has a different proof. New data for version 2 will replace this folder's.

```bash
python3 scripts/roadmap.py stats         # the state of the milestones
python3 scripts/roadmap.py show 8.1      # a theorem; also a source (130), a prerequisite (bun-g), a task, a case (E8:3)
python3 scripts/roadmap.py path 8.2      # everything a theorem rests on, in reading order
python3 scripts/roadmap.py ready         # theorems whose prerequisites all exist in Lean
python3 scripts/roadmap.py check         # what CI runs
```

## How far to trust it

AI agents read all 483 statements and wrote this map in December 2026.

- **Reliable:** theorem numbers, pages, word counts and the citations between theorems. They were extracted from the links in the PDF.
- **Good for orientation:** summaries, areas, kinds, prerequisites. A summary is one or two sentences for a statement of 800 words, so it leaves out hypotheses.
- **To be checked before use:** the pieces, and what the paper takes from a source. The entries in `sources.json` that have a `checked` field were compared with the source. The others were written from the paper's citations and from general knowledge, without opening the sources. `"sure": false` marks those where the writer was not certain which result is meant.

Corrections are welcome. A pull request that changes a row needs one review.

## The files

**`theorems/01.json` … `45.json`**: one file for each section of the paper, one row for each theorem.

| Key | Meaning |
|---|---|
| `id`, `page`, `words` | Number, page, and the lengths of the statement and of the proof |
| `title`, `summary` | What it says, in our own words |
| `kind` | `assembly` (combines others), `geometry`, `sheaves`, `automorphic`, `algebra`, `finite-check` |
| `area`, `also` | Its main area and further ones, see `concepts.json` |
| `needs`, `other` | The prerequisites that its *statement* uses, and further ones in words |
| `distance` | `now`: can be stated today. `soon`: after a few definitions. `far`: needs a theory that Lean doesn't have |
| `milestone` | The first milestone that needs it |
| `cites`, `sources` | Theorems of the paper and references that it uses |
| `lean` | Names of the Lean declarations that state it |

Whether a theorem counts as stated, reduced to others, or proved is not recorded here. The checker finds it out from the names in `lean`. If a proof uses a deep theorem from the literature that Lean does not have, this theorem is a named hypothesis of the Lean statement and the docstring says so. An example is `LafforguePurity` in Theorem 3.4.

**`concepts.json`**: 16 areas and 49 prerequisites. For each prerequisite: its status in Lean (`ready`, `partial`, `missing`), the modules that exist (`have`), what is missing (`gap`), and the roadmaps of TauCeti that cover it (`upstream`).

**`sources.json`**: the 196 references, with the results that the paper takes from each and the theorems that use them. If you have compared an entry with the source, add `"checked": "your login, date"` to it.

**`pieces.json`**: self-contained mathematical pieces of theorems that can be stated without the surrounding theory. If you turn one into a goal, add the Lean name to its `lean` list.

**`cases.json`**: the table at the heart of the proof. For each type of simple group and each characteristic: the theorems that settle it, and everything they rest on.

**`milestones.json`**: the milestones and the theorems that each of them has to reach (`roots`).

**`goals.json`**: milestone, area and difficulty of the open goals in Lean. If you add an open goal, add a line here (a goal without one still gets an issue).

**`upstream.json`**: the progress of TauCeti's roadmaps. Written by `scripts/upstream.py`.

**`tasks/`**: work that is not a `sorry` yet: definitions, statements, audits, work in other libraries. A task gets an issue when all tasks in its `needs` line are done. The front matter:

```
---
title: What the issue is called
kind: definition        (or statement, theorem, upstream, audit, infra)
area: automorphic-forms (from concepts.json)
milestone: M1
level: standard         (or starter, large)
theorems: 3.2, 3.3      (optional: theorems of the paper that it serves)
sources: 64, 131        (optional: references)
needs: cusp-forms       (optional: other tasks)
shared: yes             (optional: several people may do it, so it can't be claimed)
status: done            (optional, when it is finished)
---
```

The text also appears in the issue. Write links as usual, relative to the task's file: the issue gets full links.

**`notes/`**: what contributors found out: comparisons, plans, checked sources. Notes merge without a review.
