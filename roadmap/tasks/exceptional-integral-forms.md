---
title: Chevalley Lie algebras of exceptional type in the normalization of the paper
kind: definition
area: exceptional-algebra
milestone: M3
level: standard
theorems: 9.4, 9.6, 10.1, 10.3, 11.3, 19.2, 22.1
sources: 102
status: done
---
Many finite checks in the paper happen in the integral Chevalley Lie algebra of an exceptional type, reduced modulo 2, 3 or 5: stabilizers of linear forms, kernels of brackets, moment maps. Provide these Lie algebras with a basis of root vectors indexed by the roots in [Lemmas/ExceptionalRoots.lean](../../Functoriality/Lemmas/ExceptionalRoots.lean) and with structure constants that Lean can compute, following source 102.

TauCeti has the exceptional Lie algebras in `TauCeti/Algebra/Lie/{G2,F4,E6,E7,E8}`. Compare its numbering and signs with the ones used here before building anything new.

As a test, prove piece `11.3a`: the linear form that is one on the positive simple root vectors has a one-dimensional kernel on the nilradical for F₄ in characteristic two and for E₇ in characteristic three.

**Done when** the bases are available for all five types and the test is proved.
