---
title: Central extensions with simply connected derived group
kind: theorem
area: reductive-groups
milestone: M1
level: standard
theorems: 4.3, 6.3
sources: 74, 67
---
Show that a quasi-split connected reductive group over a field has a surjection from a quasi-split group whose derived group is simply connected, with kernel a product of Weil restrictions of multiplicative groups. Then show that it stays surjective on rational points, by Hilbert's theorem 90.

Piece `4.3a` describes the statement.

The folder [`Functoriality/Group/ZExtension/`](../../Functoriality/Group/ZExtension) has the definition for groups and for root data and shows that they agree. It proves that every absolute root datum with its Galois action has such an extension, that a z-extension of groups stays surjective on rational, local and adelic points, and that `E` is quasi-split exactly if `M` is. What is left is the existence for groups. One way: a simply connected cover of the derived group over the separable closure, the extension of the root datum, and Galois descent. The existence of split groups with a given root datum in every characteristic is part of the goal `PinnedForm.nonempty_of_isBorelOver`, so it helps to wait for it.

**Done when** every quasi-split connected reductive group over a field has a z-extension in the sense of `IsZExtension`, with a proof or as an open goal.
