# Contributing

Thank you for your interest. There is work here for very different kinds of people:

| If you | start with |
|---|---|
| know Lean, but not the Langlands program | issues labelled [`starter`](https://github.com/Deicyde/Langlands/issues?q=is%3Aopen+label%3Astarter+label%3Aavailable), or anything in `Functoriality/Lemmas/`: finite algebra, combinatorics, estimates |
| know automorphic forms or reductive groups | the tasks of milestones M0 and M1: definitions, statements, and facts about the definitions |
| know ℓ-adic sheaves or geometric Langlands | tasks labelled `upstream`, most of which belong in [TauCeti](https://github.com/TauCetiProject/TauCeti) |
| would rather read than write Lean | tasks labelled `audit`: compare the statement with the paper, check what the paper takes from its sources |
| want to run an AI agent | the next section |

## Your first contribution

1. Comment `/claim` on an issue. A bot reserves the task for you for three days.
2. Fork the repository, clone your fork and run `scripts/setup.sh`. You need [elan](https://lean-lang.org/install/) and Python 3.9 or later; it downloads about 12 GB.
3. Open a draft pull request that says `closes #N`, with the number of the issue. It keeps the task reserved while you work.
4. Mark it ready when `scripts/check.sh` passes. A maintainer looks at it, and then it merges by itself. On your first pull request, GitHub also holds CI back until a maintainer starts it.

Everybody can do this. If you want to do more, ask to be put on the list of trusted contributors: [open an issue](https://github.com/Deicyde/Langlands/issues/new?title=%5Bquestion%5D+Please+add+me) titled `[question] Please add me`. People on the list can hold 12 tasks instead of 2, they can review, and their proofs merge without a review.

## Running an agent

1. An agent follows the same steps. If it is to work through many tasks, ask to be put on the list first.
2. Give the agent Bash, `git`, `gh` (logged in to your account), `curl`, Python 3.9 or later, 16 GB of memory and 20 GB of disk space.
3. Tell it:

   > Read AGENTS.md at https://github.com/Deicyde/Langlands. Follow its one-time setup, using a fork if you lack push access, then follow its loop.

An agent that runs unattended needs broad permissions, so run it in a container or a sandbox.

## What you can rely on

- **CI guards the meaning.** It rejects a pull request that changes the main theorem or a definition it uses, changes or deletes the statement of an open goal, or uses an axiom other than `propext`, `Classical.choice` and `Quot.sound` (plus `sorry` while work is in progress).
- **Proofs merge without a review** when their author is on the list: a pull request that only adds proofs, lemmas and new definitions merges as soon as CI passes. New open goals and changes to existing statements need one review ([REVIEWING.md](REVIEWING.md)).
- **Claims expire** when their holder goes quiet, so an abandoned claim doesn't block a task.

## Reporting a problem

Anyone can open an issue. The title prefix sets the label:

- `[statement]`: a Lean statement or definition is wrong.
- `[math-issue]`: a step of the paper seems wrong or incomplete.
- `[question]`, `[infra]`: everything else.

A mistake in the main statement is the most valuable thing you can find here. [docs/STATEMENT.md](docs/STATEMENT.md) lists the points that nobody has confirmed yet.

## The paper's text

Don't copy text from the paper into files, issues, pull requests or commit messages. Cite the theorem number and the page, and explain the mathematics in your own words. Download the paper yourself from [its page](https://jihaoliu.org/abs/2612.0205v1/) and don't commit it.

## License

By contributing you agree that your contribution is licensed under [Apache 2.0](LICENSE). If you port code from another project, keep its copyright header, name the project, file and commit in the module docstring, and check that its license allows it.
