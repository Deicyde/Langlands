---
title: Root datum, dual group, pinned form and Satake parameters of GLₙ
kind: definition
area: parameters
milestone: M0
level: standard
theorems: 2.1
needs: data-for-gm
status: done
---
[Examples/SplitTorus.lean](../../Functoriality/Examples/SplitTorus.lean) and the files next to it treat split tori. Do the same for `GLₙ` over a global function field `F`: construct `AbsoluteRootData`, `DualGroup` and `PinnedForm` for the diagonal torus, the upper triangular Borel subgroup and the lattices `ℤⁿ`. This is the first example with roots, so it tests the conditions on pinnings.

New versions of TauCeti have the absolute root datum of `GLₙ` in `TauCeti/Algebra/AlgebraicGroup/GeneralLinear`. If the version that is pinned here does not, update it with `scripts/bump.sh` in a pull request of its own.

Then compute Satake parameters. For unramified characters `χ₁, …, χₙ` of `F_vˣ`, the element `diag(χ₁(ϖ), …, χₙ(ϖ)) ⋊ Φ` must be a parameter of every representation with a hyperspecial fixed vector that is a constituent of their normalized principal series. This tests the square root of the modulus character in [Local/PrincipalSeries.lean](../../Functoriality/Local/PrincipalSeries.lean) and the order of the entries.

**Done when** the three constructions and the statement on Satake parameters are proved.
