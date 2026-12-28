---
title: Root datum, dual group and pinned form of the multiplicative group and of GLₙ
kind: definition
area: parameters
milestone: M0
level: standard
theorems: 2.1
status: done
---
Construct `AbsoluteRootData`, `DualGroup` and `PinnedForm` for `𝔾ₘ` over `F`, then for `GLₙ`. For the torus, TauCeti has the absolute root data (`TauCeti/Algebra/AlgebraicGroup/Reductive/AbsoluteRootData`).

Then check the Satake relation in the first case: for an unramified character of `F_vˣ`, the parameter must be the value at a uniformizer. Write this as a lemma: it fixes all signs in [Local/Satake.lean](../../Functoriality/Local/Satake.lean).

**Done when** the three constructions for `𝔾ₘ` and the lemma are proved. `GLₙ` may follow in a second pull request.
