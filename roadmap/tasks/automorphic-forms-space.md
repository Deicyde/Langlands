---
title: The space of automorphic forms as a representation
kind: definition
area: automorphic-forms
milestone: M0
level: standard
theorems: 2.1, 4.4
sources: 64
status: done
---
Build the subrepresentation of all automorphic forms inside the functions on `G(𝔸)` with right translation, starting from `IsAutomorphicForm` ([Automorphic/Basic.lean](../../Functoriality/Automorphic/Basic.lean)): closure under sums, scalars and translation. Closure under sums needs that a sum of two admissible subrepresentations is admissible, which uses compact open subgroups of `G(𝔸)` of invertible index; the file `Automorphic/Admissible.lean` shows the technique.

Then show that `IsAutomorphic π` holds exactly when `π` is an irreducible subquotient of this representation.

**Done when** the subrepresentation and the equivalence are in Lean without `sorry`.
