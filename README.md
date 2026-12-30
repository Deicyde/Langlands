# Langlands functoriality over function fields, in Lean 4

This repository formalizes Jihao Liu, [*Global Langlands functoriality over function fields*](https://jihaoliu.org/abs/2612.0205v1/) (liuxiv:2612.0205v1, December 2026, 2,596 pages).

> [!NOTE]
> **This project is moving to version 2 of the paper.** [Version 2](https://jihaoliu.org/abs/2612.0205v2/) appeared on 29 December 2026, with a new and shorter proof of the main theorem (396 pages). Our Lean statement of the theorem stays as it is. The roadmap, the issues and the comments in the Lean files use the theorem numbers of [version 1](https://jihaoliu.org/abs/2612.0205v1/) until the roadmap has been replaced. Please don't start work on milestones M3 to M8 now: they follow version 1's proof for exceptional groups and small characteristics, which version 2 replaces.

**The theorem.** Take two connected reductive groups `G` and `H` over a global function field `F`, where `H` is quasi-split, and an admissible L-homomorphism `r : ^LG → ^LH`. For every automorphic representation `π` of `G(𝔸)` there is an automorphic representation `Π` of `H(𝔸)` whose Satake parameter is the image under `r` of the Satake parameter of `π`, at every place where `G`, `H`, `r` and `π` are unramified. `Π` has a nonzero vector that is fixed by the standard hyperspecial subgroups at all of these places together.

**[Dashboard](https://deicyde.github.io/Langlands/)** · **[The Lean statement](Functoriality/Main.lean)** · **[What it says and why](docs/STATEMENT.md)** · **[Roadmap](roadmap/README.md)** · **[Contribute](CONTRIBUTING.md)**

## Status

> [!IMPORTANT]
> As far as we know, no independent reader has checked the proof in the paper. [Its page](https://jihaoliu.org/abs/2612.0205/) says that an AI system wrote the first version from the problem, ideas and prompts of humans, and that humans may have revised or checked it since. The mark "machine-verified" there stands for [checks by AI reviewers](https://jihaoliu.org/liuxiv.html#verification), not for a formal proof. This repository does not confirm the paper. Today it contains the statement, a plan, and proofs of a few steps: Theorems 4.4 and 24.14, and Theorem 3.4 with one theorem of L. Lafforgue as a hypothesis.

- **The main theorem is stated.** Every definition it uses is complete, without `sorry`: adelic points, automorphic representations, the global Weil group, dual groups and L-groups, L-homomorphisms, hyperspecial subgroups, Satake parameters. The proof is a `sorry`.
- **Facts about the definitions are proved, with one exception.** Proved are, for example: all but finitely many places are good, root data and dual groups exist, an unramified representation has exactly one Satake parameter up to conjugation, and the standard subgroups are hyperspecial. Still open: every quasi-split group has a pinned form.
- **Finite pieces of the proof are open goals**: root counts in exceptional groups, critical ideals of cubic forms, dimension estimates. They need no knowledge of the Langlands program.
- **All 483 numbered theorems are mapped:** what each one says in a few words, what it cites, which mathematics Lean must know before it can be stated, and how far away that is.

So far, AI agents (Claude) have written most of the Lean code, the roadmap and the guides. Lean and CI check the proofs, but no person has yet compared the statement of the main theorem with the paper. Critical readers are the most useful help at this point.

Most theorems of the paper can't be stated yet. They need ℓ-adic and perverse sheaves on stacks of bundles, nearby cycles, geometric Satake and shtukas. Much of that is planned or under construction in [TauCeti](https://github.com/TauCetiProject/TauCeti), on which this project builds.

## The plan

| | Milestone | What it gives |
|---|---|---|
| M0 | The statement | The main theorem in Lean, with proofs that its definitions behave as intended |
| M1 | The reduction | The main theorem follows from one *occurrence statement* for each simple factor of the Levi subgroups of `H` |
| M2 | Classical groups | Occurrence for split classical groups, unitary groups and even orthogonal groups in every characteristic, and for split exceptional groups in large characteristic |
| M3–M8 | Exceptional groups and triality | The remaining cases: exceptional groups in small characteristic, the triality forms of D₄ and the outer forms of E₆. The last case is E₈ in characteristic 3 |

*Occurrence* for a simple group means that every elliptic parameter comes from a nonzero cusp form of the expected level.

M0 to M2 cover 46 of the 483 theorems, about 7% of the text, and already give functoriality for many pairs of groups. M8 needs almost the whole paper. `python3 scripts/roadmap.py stats` prints the state of each milestone.

## Building

```bash
scripts/setup.sh
```

This installs the right Lean version, downloads the compiled files of Mathlib and TauCeti (about 12 GB) and builds the project. You need [elan](https://lean-lang.org/install/) and Python 3.9 or later. Later, `scripts/build.sh` builds what has changed and `scripts/check.sh` runs the checks of CI.

## Contributing

People and AI agents are both welcome, and most of the work is organized so that agents can do it. Every open goal and every task that can start now is a GitHub issue; a comment `/claim` reserves it. CI rejects a pull request that changes a frozen statement or adds an axiom, and a pull request that only adds proofs can merge without a review. [CONTRIBUTING.md](CONTRIBUTING.md) has the first steps, and the [discussions](https://github.com/Deicyde/Langlands/discussions) are the place to say hello or ask anything.

You don't have to prove anything to help. We need readers who [compare the statement with the paper](roadmap/tasks/audit-main-statement.md) and who [check what the paper takes from its sources](roadmap/tasks/audit-source-locations.md).

## What is in here

| Path | Contents |
|---|---|
| [`Functoriality/Main.lean`](Functoriality/Main.lean) | The main theorem |
| `Functoriality/` | Definitions, facts about them, and `Lemmas/` with the self-contained pieces |
| [`roadmap/`](roadmap/README.md) | The paper as data: theorems, sources, prerequisites, cases, milestones, tasks |
| [`docs/STATEMENT.md`](docs/STATEMENT.md) | The choices behind the statement, with the points that still need a second reader |
| [`scripts/`](scripts) | Checks, claims, reviews, merging, dashboard |
| [`AGENTS.md`](AGENTS.md), [`REVIEWING.md`](REVIEWING.md) | The working rules |
| [`docs/MAINTAINING.md`](docs/MAINTAINING.md) | What only a maintainer can do |

## The paper's text

The paper is not in this repository, and neither are its words: its page reserves all rights. Theorem numbers, page numbers and citations are facts and are used freely. Everything else here is written from scratch. Please keep it that way, also in issues and pull requests. The author welcomes formalizations that are faithful to the paper and asks people who work on one to get in touch; the [paper's page](https://jihaoliu.org/abs/2612.0205/) says how. This project is independent of the author.

## License

[Apache 2.0](LICENSE). The workflow and several scripts are adapted from [AnabLab/section-conjecture](https://github.com/AnabLab/section-conjecture); see [NOTICE](NOTICE).
