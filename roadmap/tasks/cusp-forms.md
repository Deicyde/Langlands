---
title: Constant terms and cusp forms
kind: definition
area: automorphic-forms
milestone: M1
level: large
theorems: 3.2, 3.3, 4.1, 4.4, 45.14
sources: 64
needs: parabolic-subgroups, automorphic-forms-space
status: done
---
Define the constant term of an automorphic form along a parabolic subgroup, as an integral over the compact quotient of the adelic points of the unipotent radical by its rational points. For a smooth function this is a finite average, so no analysis is needed: define it that way and compare with the integral.

Then define cusp forms, cuspidal automorphic representations, and their twists by characters that factor through the degree.

The degree `d(w)` of the paper is the negative of `WeilGroup.degree k F w`.

**Done when** the definitions are in Lean without `sorry`, with the lemma that cusp forms make up a subrepresentation.
