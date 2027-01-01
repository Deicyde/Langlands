---
title: State Theorem 3.1, the map of spherical Hecke algebras
kind: statement
area: smooth-representations
milestone: M1
level: large
theorems: 3.1
sources: 73, 109, 110, 111
status: done
---
Put Theorem 3.1 into Lean. It has three parts: almost all places are good (`finite_compl_goodPlaces`); the map on Frobenius cosets respects conjugation and semisimple parts; and it corresponds to a unital homomorphism between the spherical Hecke algebras of `H` and `G`, with a formula through twisted traces.

The theorem cites nothing else in the paper, so it can be read alone. It is stated for number fields too: here only function fields are needed.

**Done when** the statement is in Lean with `sorry`, with every new definition documented and the row `3.1` of the roadmap pointing to it.
