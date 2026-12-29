---
title: Excursion operators on cusp forms
kind: definition
area: shtukas
milestone: M1
level: large
theorems: 4.2, 4.3, 6.3
sources: 130, 188
needs: lafforgue-parametrization
---
The occurrence statement for simple factors, which all cases of the main theorem prove, concerns a generalized eigenspace of excursion operators. The operators are defined through the cohomology of stacks of shtukas, so a complete definition needs shtukas for general groups, geometric Satake and ℓ-adic cohomology of stacks. The step from partial Frobenius maps to an action of a product of Weil groups is available: TauCeti has Drinfeld's lemma for any number of factors (`TauCeti/FieldTheory/FrobeniusWeil/Drinfeld`).

Find a formulation that can be stated earlier and is still correct. One candidate: a structure that contains the commuting operators for all finite sets, representations, vectors and tuples of Weil group elements, with the relations of source 130, and the theorem that such a structure exists. If the relations do not determine the operators, say what is lost.

**Done when** the design is written down in `roadmap/notes/excursion-operators.md` with its justification, and the definition is in Lean.
