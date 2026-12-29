---
title: State Theorem 3.4, splitting a parameter into a twist and a pure part
kind: statement
area: parameters
milestone: M1
level: large
theorems: 3.4
sources: 77
needs: curve-weil-group
status: done
---
Put Theorem 3.4 into Lean. A continuous homomorphism from the Weil group of an open curve to the ℓ-adic points of a dual group extended by a finite group, with reductive Zariski closure, is a power of a central element times a parameter that is pure of weight zero, and after conjugation both lie in a Levi subgroup where the parameter is irreducible.

43 theorems cite this one, and it cites none. The purity statement uses L. Lafforgue's theorem through source 77; the splitting itself is group theory. Consider stating the two parts separately.

TauCeti has parabolic subgroups of L-groups in `TauCeti/RepresentationTheory/Langlands/LGroup/Parabolic`.

**Done when** the statement is in Lean and the roadmap row points to it.
