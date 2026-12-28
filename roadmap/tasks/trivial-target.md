---
title: The main theorem for the trivial target group
kind: theorem
area: automorphic-forms
milestone: M0
level: standard
theorems: 2.1
status: done
---
Take for `H` the trivial group over `F`. Construct its absolute root datum, dual group and pinned form, and prove the conclusion of `langlands_functoriality` for every `G`, `r` and `π`: the lift is the trivial one-dimensional representation.

This uses every definition in the statement once. The only real mathematics in it is that `π` has a Satake parameter at every good place (the field `exists_parameter`). That rests on the open goals `exists_isLocalComponent` and `exists_isSatakeParameter`, so take it as a hypothesis here. If anything else doesn't go through, a definition may be wrong.

**Done when** every other field of `IsFunctorialLift` is proved without `sorry`.
