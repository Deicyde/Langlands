/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Idele
public import Functoriality.Group.Points
public import TauCeti.Algebra.AlgebraicGroup.CharacterValue

/-!
# Characters of algebraic groups on adelic points

Let `G` be an affine algebraic group over a global function field `F` and `χ` a character of `G` over `F`. For every
`F`-algebra `A` it gives a homomorphism `GroupLike.characterValue A χ : G(A) → Aˣ`. For the adeles its values are
ideles. These homomorphisms commute with the embedding of the rational points in the adelic points
(`characterValue_rational`), with the components of the adelic points at the places (`characterValue_toLocal`) and with
the embeddings of the local points (`characterValue_ofLocal`). They are continuous by
`GroupLike.continuous_characterValue`.

The corresponding facts for homomorphisms of algebraic groups are in `Functoriality.Group.PointsMap`.
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (χ : GroupLike F G.obj)

/-- The values of a character of `G` are compatible with the embeddings of the rational points in the adelic points. -/
theorem characterValue_rational (γ : Points G F) :
    χ.characterValue (Adele k F) (Points.rational k G γ) = Idele.rational k (χ.characterValue F γ) :=
  χ.characterValue_mapValue _ γ

/-- The values of a character of `G` are compatible with the components of adelic points. -/
theorem characterValue_toLocal (v : Place k F) (x : Points G (Adele k F)) :
    χ.characterValue v.Completion (Points.toLocal G v x) = Idele.toLocal v (χ.characterValue (Adele k F) x) :=
  χ.characterValue_mapValue _ x

/-- The values of a character of `G` are compatible with the embeddings of the local points in the adelic points. -/
theorem characterValue_ofLocal (v : Place k F) (g : Points G v.Completion) :
    χ.characterValue (Adele k F) (Points.ofLocal G v g) = Idele.ofLocal v (χ.characterValue v.Completion g) := by
  -- compare the components at all places `w`
  refine Idele.ext_toLocal fun w ↦ ?_
  rw [← characterValue_toLocal]
  obtain rfl | hw := eq_or_ne w v
  · rw [Points.toLocal_ofLocal_same, Idele.toLocal_ofLocal_same]
  · rw [Points.toLocal_ofLocal_of_ne _ hw, Idele.toLocal_ofLocal_of_ne hw, map_one]

end Functoriality
