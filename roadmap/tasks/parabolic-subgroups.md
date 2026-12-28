---
title: Parabolic subgroups, Levi quotients and their adelic points
kind: definition
area: reductive-groups
milestone: M1
level: large
theorems: 3.2, 3.3, 4.13, 45.14
sources: 74
status: done
---
For a connected reductive group over `F`, define parabolic subgroups over `F`, their unipotent radicals and their Levi quotients as reductive groups, with the maps on points over `F`, over the completions and over the adeles. Show that the adelic points of the parabolic are an extension of the points of the Levi quotient by those of the radical.

TauCeti describes parabolic subgroups through cocharacters (`Cocharacter.parabolicDefiningHopfIdeal`, `TauCeti/Algebra/AlgebraicGroup/Dynamic`) and has Levi decompositions. Decide whether a parabolic subgroup is given by a cocharacter or by an ideal, and say why in the module docstring: cusp forms and induction build on it.

**Done when** the definitions and the exact sequence on adelic points are in Lean without `sorry`.
