---
title: Class field theory for global function fields
kind: statement
area: function-fields
milestone: M1
level: large
theorems: 4.10, 4.11, 4.12, 5.6, 6.6, 6.8, 6.14, 7.2, 7.4, 16.8
sources: 134, 162, 180, 182
status: done
---
**Standard result.** For a global function field `F`, the reciprocity map is an isomorphism from the idele class group `𝔸ˣ/Fˣ` to the abelianized Weil group of `F`. At every place it restricts to the local reciprocity map, so the units of `F_v` go to inertia and a uniformizer goes to a Frobenius element. The paper uses it to turn characters of `𝔸ˣ/Fˣ` into characters of the Weil group and back, and to find a global character with given restrictions to some inertia groups.

State the isomorphism with its local compatibility, for the Weil group in [Weil/Global.lean](../../Functoriality/Weil/Global.lean) and the adeles in [FunctionField/Adele.lean](../../Functoriality/FunctionField/Adele.lean), and derive the correspondence of characters from it. The project uses geometric Frobenius elements, so say in the docstring which Frobenius element a uniformizer goes to.

TauCeti has a part of this in `TauCeti/NumberTheory/ClassFieldTheory` (December 2026):

- `Local`: the local Artin map in every characteristic. The local existence theorem is missing for subgroups whose index is divisible by the characteristic.
- `Formation`: abstract class formations. They give the reciprocity map as soon as the idele classes are known to be a class formation.
- `Global`: this class formation, for number fields only. For a function field, extensions of the constants can take the place of cyclotomic extensions. The second inequality needs a new argument for degrees divisible by the characteristic, because the proof there uses Kummer theory.

Its roadmap `FunctionFieldArithmetic` plans the global theory for function fields by another way, through ray class groups and generalized Jacobians (sections 4.5 to 4.11), and has not started on it. Look there again before you begin.

**Done when** the isomorphism and the correspondence of characters are goals or are proved, with the second derived from the first.
