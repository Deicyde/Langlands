---
title: Theorem 4.8 for reductive groups, on primes that divide the order of the Weyl group
kind: theorem
area: exceptional-algebra
milestone: M1
level: large
theorems: 4.8
sources: 158
---
Let `G` be connected and reductive in characteristic `p` (the base field is algebraically closed). Three conditions on `G` are equivalent; the first is that `p` does not divide the order of the Weyl group, the second is that the Lie algebra has a nondegenerate invariant symmetric form that is also nondegenerate on the centre of the Lie algebra of every Levi subgroup. The third collects the hypotheses of source 158.

The first two conditions are equivalent for the Lie algebra that is built from a root datum: `not_dvd_card_weylGroup_iff_exists_lieInvariant` in [Lemmas/WeylGroupOrder.lean](../../Functoriality/Lemmas/WeylGroupOrder.lean). What remains:

1. The transfer to `G`. It needs that the Lie algebra of `G`, with the action of a maximal torus and of the root groups, is the one of the root datum of `G`. The root datum of `G` and its root spaces are in [Group/RootSpaces](../../Functoriality/Group/RootSpaces), in every characteristic. Open is the comparison of the brackets and of the action of the root groups.
2. Piece `4.8b`, on the restriction of invariant polynomials to the Lie algebra of a maximal torus.
3. The third condition, which the module docstring explains in words.

**Done when** the equivalence of the first two conditions is proved for `G`, and the third is stated or explained.
