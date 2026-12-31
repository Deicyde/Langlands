# Counting roots of E₆ and E₇: what is established so far

Working notes for #2 and #4, by Neal McBurnett with Claude, 31 December 2026. Nothing here is
proved in Lean yet; this records what was checked and the route that looks right.

## The counts in the statements are correct

Enumerated independently of the paper, in the file's own coordinates, over the box
`|vᵢ| ≤ highestRootᵢ`: E₆ has 72 roots there and E₇ has 126, which are the right totals.

- `E6.ncard_roots_outside_D4` (#2): the three counts are 8, 8, 8 as stated.
- `E7.ncard_roots_node6_node3` (#4): the two counts are 10 and 16 as stated, and the set with
  `v 6 = 1 ∧ v 3 = 2` is the single vector `![4, 2, 3, 2, 3, 2, 1]`, which is exactly
  `E7.highestRoot`, so the third conjunct holds as an equality of sets.

No `[statement]` issue is needed for either.

## Deciding the counts is cheap; the finiteness is the work

With `maxRecDepth` raised, the kernel evaluates `E6.form` readily, and `Finset.card` of a
2,401-element box of `Fin 6 → ℤ` decides in under two seconds. The boxes needed are small once
two coordinates are pinned: 875 for #2 and 55,125 for #4 under the sharp bound.

So the counting is not the obstacle. The obstacle is getting from a `Set` cut out of `Fin n → ℤ`
to a `Finset` at all: `Set.ncard` of an infinite carrier says nothing until the set is known to
be finite.

## The route to finiteness

`E8.IsRoot.abs_le` at line 161 of `Functoriality/Lemmas/ExceptionalRoots.lean` is the lemma that
would supply this, and its docstring says so. It is a `sorry` with no issue of its own.

Two ingredients look available:

1. **Positive definiteness.** Mathlib has `CartanMatrix.posDef_E_eight : (E 8).PosDef`, and this
   file already proves `cartan_eq_submatrix`, that the Cartan matrix here is `(CartanMatrix.E 8)`
   conjugated by the node renumbering `toBourbaki`. A permutation of rows and columns preserves
   positive definiteness, so the form of this file is positive definite.
2. **Cauchy–Schwarz against fundamental coweights.** This file proves
   `cartan_mulVec_highestRoot : cartan *ᵥ highestRoot = ![0,0,0,0,0,0,0,1]`, so for any `v`,
   `form v highestRoot = v 7`. The same trick at node `i`, with the `w` solving `cartan *ᵥ w = eᵢ`,
   gives `v i = form v w`, and Cauchy–Schwarz bounds `(v i)² ≤ 2 * form w w`. Note that `w` is
   integral only for E₈, where the determinant is 1; for E₇ and E₆ the determinants are 2 and 3,
   so the statement has to be cleared of denominators first.

## What to watch

The coordinates here are **not** Bourbaki's: node 0 is the branch node, and the arms are 1, then
2 and 3, then 4 upward. `toBourbaki` is the translation. Several published tables of coefficients
will look wrong until they are permuted.
