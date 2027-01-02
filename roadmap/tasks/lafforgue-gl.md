---
title: State L. Lafforgue's theorem for GLᵣ
kind: statement
area: automorphic-forms
milestone: M2
level: standard
theorems: 4.11, 5.6, 6.8, 6.9, 6.14, 7.1, 7.3, 7.4, 9.2
sources: 129
needs: cusp-forms, curve-weil-group, data-for-gm
status: done
---
**Standard result.** Cuspidal automorphic representations of `GLᵣ` over a function field with central character of finite order correspond to irreducible ℓ-adic representations of the Galois group with determinant of finite order, and they match at every unramified place (source 129, Theorem VI.9); the Galois representations are pure and the automorphic representations tempered (Theorem VI.10). Theorems 4.11, 5.6 and 7.1 need the local components to be tempered at all places, also at the ramified ones. Theorem 3.4 uses only the purity of the Galois representations; it is the hypothesis [`LafforguePurity`](../../Functoriality/Dual/Parameter/Purity.lean) here.

The repository [tamnd/langlands-lean](https://github.com/tamnd/langlands-lean) (Apache-2.0) has a statement for function fields. Compare it with the definitions here before using it, and give credit if you do.

**Done when** both theorems are goals in the language of this repository.
