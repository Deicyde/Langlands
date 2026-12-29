/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Idele
public import Functoriality.Group.Points
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
import Mathlib.Topology.Algebra.Group.Units

/-!
# The values of a cocharacter

Let `G` be an affine algebraic group over a global function field `F`, and let `l : 𝔾ₘ → G` be a cocharacter over `F`.
On points with values in an `F`-algebra `A` it is the homomorphism `Cocharacter.pointsHom A l : Aˣ →* G(A)`. This file
collects what is needed for the adeles:

* `continuous_pointsHom`: the homomorphism is continuous, for every topological ring `A` over `F`.
* `rational_pointsHom`, `toLocal_pointsHom` and `ofLocal_pointsHom`: it is compatible with the maps from the rational
  points to the adelic points, from the adelic points to the ones over a completion, and back.
* `mapDomain_pointsHom`: it is compatible with homomorphisms of groups.
-/

public section

open TauCeti WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}
  (l : G.obj →ₐc[F] LaurentPolynomial F)

/-- The values of a cocharacter depend continuously on the argument. -/
theorem continuous_pointsHom {A : Type} [CommRing A] [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (Cocharacter.pointsHom A l) := by
  -- the coordinates of `l(u)` are Laurent polynomials in `u`
  have h (p : LaurentPolynomial F) : Continuous fun u : Aˣ ↦ laurentEval (R := F) u p := by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => exact (hp.add hq).congr fun u ↦ (map_add _ p q).symm
    | C_mul_T n c =>
      refine (continuous_const (y := algebraMap F A c)).mul (Units.continuous_val.comp (continuous_zpow n)) |>.congr
        fun u ↦ ?_
      simp
  exact PointTopology.continuous_withConv_iff.mpr fun a ↦ (h (l a)).congr fun u ↦ by
    rw [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply_apply]

/-- The value of a cocharacter `l` of `G` at `u`, followed by a homomorphism `f` from `G` to another group, is the value
of the cocharacter `f ∘ l`. -/
theorem mapDomain_pointsHom {A B R : Type*} [CommRing A] [HopfAlgebra F A] [CommRing B] [HopfAlgebra F B] [CommRing R]
    [Algebra F R] (l : A →ₐc[F] LaurentPolynomial F) (f : B →ₐc[F] A) (u : Rˣ) :
    BialgHom.mapDomain f (Cocharacter.pointsHom R l u) = Cocharacter.pointsHom R (l.comp f) u := by
  rw [Cocharacter.pointsHom_apply, Cocharacter.pointsHom_apply, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

variable {l} in
/-- The values of a central cocharacter are central. -/
theorem _root_.TauCeti.HopfAlgebra.IsCentralPoint.pointsHom_mem_center
    (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) {A : Type} [CommRing A] [Algebra F A] (u : Aˣ) :
    Cocharacter.pointsHom A l u ∈ Subgroup.center (Points G A) := by
  have h := HopfAlgebra.center_le_center (HopfAlgebra.mem_center.mpr (hl.mapValue (laurentEval (R := F) u)))
  rwa [show AlgHom.mapValue (laurentEval (R := F) u) (toConv l.toAlgHom) = Cocharacter.pointsHom A l u from
    WithConv.ofConv_injective (AlgHom.ext fun a ↦ by
      simp [AlgHom.mapValue_apply, Cocharacter.pointsHom_apply])] at h

variable [IsGlobalFunctionField k F]

variable (k) in
/-- The value of a cocharacter at `a ∈ Fˣ`, as an adelic point, is its value at the principal idele `a`. -/
theorem rational_pointsHom (a : Fˣ) :
    Points.rational k G (Cocharacter.pointsHom F l a) = Cocharacter.pointsHom (Adele k F) l (Idele.rational k a) :=
  Cocharacter.mapValue_pointsHom ..

/-- The component at `v` of the value of a cocharacter at an idele `a` is its value at the component of `a`. -/
theorem toLocal_pointsHom (v : Place k F) (a : Idele k F) :
    Points.toLocal G v (Cocharacter.pointsHom (Adele k F) l a) =
      Cocharacter.pointsHom v.Completion l (Idele.toLocal v a) :=
  Cocharacter.mapValue_pointsHom ..

/-- The value of a cocharacter at `c ∈ F_vˣ`, as an adelic point that is concentrated at `v`, is its value at the idele
that is concentrated at `v`. -/
theorem ofLocal_pointsHom (v : Place k F) (c : v.Completionˣ) :
    Points.ofLocal G v (Cocharacter.pointsHom v.Completion l c) =
      Cocharacter.pointsHom (Adele k F) l (Idele.ofLocal v c) := by
  refine Points.ext_toLocal fun u ↦ ?_
  rw [toLocal_pointsHom]
  obtain rfl | hu := eq_or_ne u v
  · rw [Points.toLocal_ofLocal_same, Idele.toLocal_ofLocal_same]
  · rw [Points.toLocal_ofLocal_of_ne _ hu, Idele.toLocal_ofLocal_of_ne hu, map_one]

end Functoriality
