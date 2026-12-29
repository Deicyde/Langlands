/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.SubgroupPoints
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import TauCeti.Algebra.AlgebraicGroup.Derived.Abelianization
import TauCeti.Algebra.AlgebraicGroup.Derived.Image
import TauCeti.Algebra.AlgebraicGroup.Derived.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Derived
import TauCeti.Algebra.AlgebraicGroup.Semisimple.RadicalQuotient
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Center
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Cocentral
import TauCeti.FieldTheory.IsAlgClosed.Units

/-!
# Points of a connected reductive group

Let `G` be a connected reductive group over a field `K`, given as a closed subgroup of an affine group of finite type,
by its Hopf ideal `I`. Let `S = Z(G)°` be its connected centre (TauCeti's `HopfIdeal.reducedConnectedCenter I`) and let
`G_der` be its derived group (`derivedIdeal I`), again as closed subgroups of the ambient group. This file has the
structure theorem `G = S · G_der` for the `K`-points, and other statements about the `K`-points of `S`, `G_der` and `G`.

* `semisimple_quotient_derivedIdeal`, `torus_quotient_reducedConnectedCenter`: the group `G_der` is semisimple, and `S`
  is a torus if `K` is perfect.
* `exists_pow_eq_of_mem_reducedConnectedCenter`, `finite_subgroupPoints_inf`: if `K` is algebraically closed, then the
  group `S(K)` is divisible, and only finitely many of its points lie in `G_der`.
* `exists_eq_mul_of_reductive`: if `K` is algebraically closed of characteristic zero, then every point of `G` is the
  product of a point of `S` and a point of `G_der`.
* `mem_subgroupPoints_derivedIdeal`: if `K` is algebraically closed of characteristic zero, then a point of `G` at which
  all characters of `G` have the value `1` lies in `G_der`.

The ambient group stays in the statements, because the application is to the identity component of the Zariski closure
of a subgroup of an affine group (`Functoriality.Dual.Parameter.GeometricMonodromy`).

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 12, 19 and 21.
* A. Borel, *Linear Algebraic Groups* (1991), §14.
-/

@[expose] public section

open TauCeti CategoryTheory TauCeti.CommHopfAlgCat

namespace Functoriality

universe u

variable {K : Type u} [Field K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {I : HopfIdeal K H}

/-! ### The connected centre and the derived group -/

/-- The derived group of a connected reductive group is connected and semisimple. -/
theorem semisimple_quotient_derivedIdeal
    (hI : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H I)) :
    semisimpleCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H (derivedIdeal I)) :=
  (prop_quotient_comapOfSurjective_iff (L := .quotient H I) (CommHopfAlgCat.mkQuotient H.obj I)
    (CommHopfAlgCat.mkQuotient_surjective _ _) (semisimpleCommHopfAlgProperty K) _).2 hI.semisimple_derived

variable [PerfectField K] in
/-- The connected centre of a connected reductive group is a torus. -/
theorem torus_quotient_reducedConnectedCenter
    (hI : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H I)) :
    torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H I.reducedConnectedCenter) := by
  have h := hI.torus_solvableRadical
  rw [FiniteTypeCommHopfAlgCat.solvableRadical,
    hI.solvableRadicalDefiningIdeal_eq_reducedConnectedCenterDefiningIdeal] at h
  rw [HopfIdeal.reducedConnectedCenter_eq_comapOfSurjective]
  exact (prop_quotient_comapOfSurjective_iff _ _ (torusCommHopfAlgProperty K) _).2 h

/-- The points of the derived group of the closed subgroup `I` are the images of the points of the derived group of the
affine group with the coordinate ring `H ⧸ I`. -/
private theorem subgroupPoints_derivedIdeal (I : HopfIdeal K H) : subgroupPoints (derivedIdeal I) =
    (subgroupPoints (H := .quotient H I) (derivedDefiningIdeal (CommHopfAlgCat.quotient H.obj I))).map
      (BialgHom.mapDomain (A := K) (CommHopfAlgCat.mkQuotient H.obj I).hom) :=
  BialgHom.quotientPointsSubgroup_comapOfSurjective_eq_map _ (CommHopfAlgCat.mkQuotient_surjective H.obj I) _ _

variable [PerfectField K] in
/-- The points of the connected centre of the closed subgroup `I` are the images of the points of the connected centre
of the affine group with the coordinate ring `H ⧸ I`. -/
private theorem subgroupPoints_reducedConnectedCenter (I : HopfIdeal K H) : subgroupPoints I.reducedConnectedCenter =
    (subgroupPoints (H := .quotient H I) (FiniteTypeCommHopfAlgCat.reducedConnectedCenterDefiningIdeal _)).map
      (BialgHom.mapDomain (A := K) (CommHopfAlgCat.mkQuotient H.obj I).hom) := by
  rw [HopfIdeal.reducedConnectedCenter_eq_comapOfSurjective]
  exact BialgHom.quotientPointsSubgroup_comapOfSurjective_eq_map _ (CommHopfAlgCat.mkQuotient_surjective H.obj I) _ _

/-! ### The points over an algebraically closed field -/

/-- A closed subgroup with a finite coordinate ring has only finitely many points. -/
private theorem finite_subgroupPoints {J : HopfIdeal K H} (h : Module.Finite K (H ⧸ J.toIdeal)) :
    Finite (subgroupPoints J) := by
  have : Finite (WithConv (CommHopfAlgCat.quotient H.obj J →ₐ[K] K)) :=
    .of_equiv ((H ⧸ J.toIdeal) →ₐ[K] K) (WithConv.equiv _).symm
  exact .of_surjective _ (quotientPointsHom H.obj J (.of K K)).hom.rangeRestrict_surjective

variable [IsAlgClosed K]

/-- The group of the points of the connected centre of a connected reductive group is divisible. -/
theorem exists_pow_eq_of_mem_reducedConnectedCenter
    (hI : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H I)) {m : ℕ} (hm : m ≠ 0)
    {z : WithConv (H →ₐ[K] K)} (hz : z ∈ subgroupPoints I.reducedConnectedCenter) :
    ∃ y ∈ subgroupPoints I.reducedConnectedCenter, y ^ m = z := by
  -- the connected centre is a split torus, so the group of its points is a power of `Kˣ`
  obtain ⟨n, ⟨e⟩⟩ := (splitTorusCommHopfAlgProperty_iff K _).1
    (torusCommHopfAlgProperty.split K _ (torus_quotient_reducedConnectedCenter hI))
  have he := mapDomain_surjective_of_injective K e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv.hom).1
  let f : (ULift.{u} (Fin n) → Kˣ) →* subgroupPoints I.reducedConnectedCenter :=
    (quotientPointsHom H.obj I.reducedConnectedCenter (.of K K)).hom.rangeRestrict.comp
      ((BialgHom.mapDomain (A := K) e.inv.hom.hom).comp (SplitTorus.pointsMulEquiv (R := K)).symm.toMonoidHom)
  have hf : Function.Surjective f := (MonoidHom.rangeRestrict_surjective _).comp
    (he.comp (SplitTorus.pointsMulEquiv (R := K)).symm.surjective)
  have := Function.Surjective.isRootableBy (α := ℕ) f hf (map_pow f)
  obtain ⟨y, hy⟩ := IsRootableBy.surjective_pow (subgroupPoints I.reducedConnectedCenter) ℕ hm ⟨z, hz⟩
  exact ⟨y, y.2, congrArg Subtype.val hy⟩

/-- The connected centre and the derived group of a connected reductive group have only finitely many points in
common. -/
theorem finite_subgroupPoints_inf (hI : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H I)) :
    Finite ↥(subgroupPoints I.reducedConnectedCenter ⊓ subgroupPoints (derivedIdeal I)) := by
  have h₁ := hI.moduleFinite_quotient_solvableRadical_sup_derived
  rw [hI.solvableRadicalDefiningIdeal_eq_reducedConnectedCenterDefiningIdeal] at h₁
  rw [subgroupPoints_derivedIdeal, subgroupPoints_reducedConnectedCenter,
    ← Subgroup.map_inf _ _ _ (mapDomain_mkQuotient_injective I), ← quotientPointsSubgroup_sup]
  have := finite_subgroupPoints h₁
  exact .of_surjective _ (MonoidHom.subgroupMap_surjective _ _)

variable [CharZero K]

/-- Let `f` define a homomorphism from an affine group `G` onto a semisimple group `Q`. Every point of `G` is the
product of a point of the kernel and a point of the derived group of `G`, because `Q` is its own derived group. -/
private theorem exists_eq_mul_of_semisimple {G Q : FiniteTypeCommHopfAlgCat.{u, u} K}
    (hQ : semisimpleCommHopfAlgProperty K Q) (f : Q.obj ⟶ G.obj) (hf : Function.Injective f.hom)
    (g : WithConv (G →ₐ[K] K)) :
    ∃ z ∈ subgroupPoints (kernelHopfIdeal f), ∃ x ∈ subgroupPoints (derivedDefiningIdeal G.obj), g = z * x := by
  obtain ⟨x, hx⟩ := mapDomain_surjective_of_injective K _
    (comp_mkQuotient_derivedDefiningIdeal_injective hQ.derivedDefiningIdeal_eq_bot f hf) (BialgHom.mapDomain f.hom g)
  let y := BialgHom.mapDomain (A := K) (CommHopfAlgCat.mkQuotient G.obj (derivedDefiningIdeal G.obj)).hom x
  refine ⟨g * y⁻¹, (mul_inv_mem_quotientPointsSubgroup_kernelHopfIdeal_iff f).2 (hx.symm.trans ?_), y,
    ⟨x, congrFun (coe_quotientPointsHom G.obj (derivedDefiningIdeal G.obj) (.of K K)) x⟩,
    (inv_mul_cancel_right g y).symm⟩
  rw [CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp]
  rfl

/-- **A connected reductive group is the product of its connected centre and its derived group**: every point `g` is
the product of a point `z` of the connected centre and a point `x` of the derived group. -/
theorem exists_eq_mul_of_reductive
    (hI : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H I)) {g : WithConv (H →ₐ[K] K)}
    (hg : g ∈ subgroupPoints I) :
    ∃ z ∈ subgroupPoints I.reducedConnectedCenter, ∃ x ∈ subgroupPoints (derivedIdeal I), g = z * x := by
  obtain ⟨g, rfl⟩ := hg
  let G := FiniteTypeCommHopfAlgCat.quotient H I
  have := hI.smooth
  -- the quotient by the solvable radical is semisimple, and the solvable radical is the connected centre
  have hR := G.isNormal_solvableRadicalDefiningIdeal
  obtain ⟨z, hz, x, hx, h⟩ := exists_eq_mul_of_semisimple
    (G.semisimple_coinvariants_solvableRadical hI.geometricallyConnected) (coinvariantsι hR)
    (hopfSubalgebraι_injective hR.isHopfSubalgebra_coinvariants) g
  rw [kernelHopfIdeal_coinvariantsι, hI.solvableRadicalDefiningIdeal_eq_reducedConnectedCenterDefiningIdeal] at hz
  let p := BialgHom.mapDomain (A := K) (CommHopfAlgCat.mkQuotient H.obj I).hom
  refine ⟨p z, ?_, p x, ?_, ?_⟩
  · rw [subgroupPoints_reducedConnectedCenter]
    exact Subgroup.mem_map_of_mem _ hz
  · rw [subgroupPoints_derivedIdeal]
    exact Subgroup.mem_map_of_mem _ hx
  · rw [← map_mul, ← h]
    exact congrFun (coe_quotientPointsHom H.obj I (.of K K)) g

omit [CharZero K] in
/-- A point of a linearly reductive group `G` at which all characters of `G` have the value `1` lies in the kernel of
every quotient homomorphism from `G` to a commutative group, because the characters of this group span its coordinate
ring. -/
private theorem mem_kernel_of_forall_groupLike {G B : CommHopfAlgCat.{u} K} [Coalgebra.IsCocomm K B]
    (hG : linearlyReductiveCommHopfAlgProperty K G) (f : B ⟶ G) (hf : Function.Injective f.hom)
    {g : WithConv (G →ₐ[K] K)} (h : ∀ χ : GroupLike K G, g.ofConv χ.val = 1) :
    g ∈ quotientPointsSubgroup G (kernelHopfIdeal f) (.of K K) := by
  have hspan := ((linearlyReductiveCommHopfAlgProperty_iff _ _).1
    (hG.of_injective f hf)).range_le_span_groupLike_of_cocentral (CoalgHom.id K B) fun x ↦ by simp
  refine (mapPointsFunctor_app_eq_one_iff f (.of K K) g).1 (WithConv.ofConv_injective
    (AlgHom.toLinearMap_injective (LinearMap.ext_on_range (v := GroupLike.val)
      (top_le_iff.1 (by simpa using hspan)) fun χ ↦ ?_)))
  simpa [AlgHom.convOne_apply] using h (f.hom.mapGroupLike χ)

/-- A point of a connected reductive group at which all characters of the group have the value `1` lies in the derived
group. A character of the closed subgroup with the Hopf ideal `I` is the restriction of a function `c` on the ambient
group. -/
theorem mem_subgroupPoints_derivedIdeal
    (hI : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H I)) {g : WithConv (H →ₐ[K] K)}
    (hg : g ∈ subgroupPoints I)
    (h : ∀ c : H, IsGroupLikeElem K ((CommHopfAlgCat.mkQuotient H.obj I).hom c) → g.ofConv c = 1) :
    g ∈ subgroupPoints (derivedIdeal I) := by
  obtain ⟨g, rfl⟩ := hg
  -- the derived group is the kernel of the projection to the largest commutative quotient
  let G := CommHopfAlgCat.quotient H.obj I
  have hN := isNormal_derivedDefiningIdeal G
  have := CommHopfAlgCat.isCocomm_coinvariants_derivedDefiningIdeal G
  have h₁ := mem_kernel_of_forall_groupLike hI.linearlyReductive (coinvariantsι hN)
    (hopfSubalgebraι_injective hN.isHopfSubalgebra_coinvariants) (g := g) fun χ ↦ by
      obtain ⟨c, hc⟩ := CommHopfAlgCat.mkQuotient_surjective H.obj I χ.val
      rw [← hc, CommHopfAlgCat.mkQuotient_apply, ← quotientPointsHom_apply_apply]
      exact h c (hc ▸ χ.isGroupLikeElem_val)
  rw [kernelHopfIdeal_coinvariantsι] at h₁
  rw [subgroupPoints_derivedIdeal]
  exact ⟨g, h₁, (congrFun (coe_quotientPointsHom H.obj I (.of K K)) g).symm⟩

end Functoriality
