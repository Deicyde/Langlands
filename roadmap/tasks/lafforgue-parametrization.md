---
title: State V. Lafforgue's theorem for cusp forms
kind: statement
area: shtukas
milestone: M1
level: large
theorems: 4.1, 4.2, 4.3, 4.10, 6.3
sources: 130, 188
needs: cusp-forms, curve-weil-group
status: done
---
**Standard result.** The space of cusp forms of fixed level is a direct sum over semisimple parameters, and at every unramified place the Satake parameter of a form in a summand is the class of the image of Frobenius (source 130, Theorems 0.1 and 12.3, with the version for groups that are not split).

State the existence of such a decomposition, stable under the Hecke algebra. It is weaker than the theorem of the source, which fixes the decomposition through excursion operators; task `define-excursion-operators` is about the stronger form, which the proof of occurrence needs. Say so in the docstring.

**Done when** the theorem is a goal with precise references and Theorem 4.1 can be stated on top of it.
