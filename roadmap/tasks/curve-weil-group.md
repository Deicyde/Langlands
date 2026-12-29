---
title: Weil groups unramified outside a finite set, with ℓ-adic parameters
kind: definition
area: parameters
milestone: M1
level: standard
theorems: 3.4, 4.1, 6.3
sources: 182, 130
status: done
---
Define the Weil group of an open subset `U` of the curve as the quotient of the Weil group of `F` by the closed normal subgroup that the inertia groups at places of `U` generate, with its degree map and its Frobenius classes. Then define continuous parameters with values in the `ℚ̄_ℓ`-points of a dual group extended by a finite quotient of the Galois group: semisimple (the Zariski closure is reductive), irreducible, elliptic (the centralizer is finite modulo the centre).

Points over `ℚ̄_ℓ` need their topology. A parameter has values in a finite extension of `ℚ_ℓ`; decide whether to build this into the definition.

The degree `d(w)` of the paper is the negative of `WeilGroup.degree k F w`.

**Done when** the definitions are in Lean without `sorry`, with functoriality for homomorphisms of dual groups.
