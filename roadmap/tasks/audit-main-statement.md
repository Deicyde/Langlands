---
title: Compare the Lean statement of the main theorem with the paper
kind: audit
area: parameters
milestone: M0
level: standard
shared: yes
theorems: 1.1, 2.1
---
Everything in this repository rests on one statement. Read [Main.lean](../../Functoriality/Main.lean), [Statement.lean](../../Functoriality/Statement.lean) and every definition they use, and compare them with Theorem 2.1 of the paper: hypotheses, normalizations, the meaning of a good place, the conclusion. Look for conditions that are never satisfied, conclusions that hold for trivial reasons, and sign errors in the choice between arithmetic and geometric Frobenius.

[docs/STATEMENT.md](../../docs/STATEMENT.md) explains the choices that were made. Several independent readings are welcome: this task stays open until a maintainer closes it.

**Done when** you have written your findings into `roadmap/notes/statement-review.md` with your name and the commit you read, and opened a `[statement]` issue for each problem.
