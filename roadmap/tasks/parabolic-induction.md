---
title: Normalized parabolic induction, local and adelic
kind: definition
area: smooth-representations
milestone: M1
level: large
theorems: 3.2, 3.3, 4.13, 6.3
sources: 64, 63
needs: parabolic-subgroups
status: done
---
Define normalized induction from the Levi quotient of a parabolic subgroup, for groups over a completion and over the adeles. The factor is the positive square root of the modulus character. [Local/PrincipalSeries.lean](../../Functoriality/Local/PrincipalSeries.lean) contains the case of a Borel subgroup and a character: the general definition must specialize to it.

Show that induction preserves smooth and admissible representations, is exact, and is transitive.

**Done when** the definition and the comparison with `principalSeries` are proved.
