/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.BorelIncidence
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.IteratedTensorProduct
import Functoriality.Lemmas.AffineGroupPoints
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Connected.Product
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Smooth
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Smooth.Product
import TauCeti.Algebra.AlgebraicGroup.Solvable.Reduced
import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Basic

/-!
# Borel subgroups of a finite product of affine algebraic groups

Consider the product of a finite family of affine algebraic groups over a field `k`, given by their coordinate rings
`H i`. This file determines its Borel subgroups, their unipotent radicals and the Lie algebras of these. So the question
which Borel subgroups of the product are annihilated by a linear form (see `Functoriality.Lemmas.BorelIncidence`) is
reduced to the factors.

## Main definitions and results

* `productGroup H`: the product. Its coordinate ring is the tensor product
  `TauCeti.FiniteTypeCommHopfAlgCat.iteratedTensorProduct`. The maps `includeFactorHom H i` and `projectFactorHom H i`
  of coordinate rings belong to the projection to the factor `i` and to the embedding of this factor.
* `productHopfIdeal I`: the product of closed subgroups of the factors. Its points are described by
  `mem_quotientPointsSubgroup_productHopfIdeal_iff` and its Lie algebra by `mem_lieSubalgebra_productHopfIdeal_iff`.
* `isBorelOverAlgClosed_productHopfIdeal_iff`, `productHopfIdeal_comap_of_isBorelOverAlgClosed`: over an algebraically
  closed field, the Borel subgroups of the product are the products of Borel subgroups of the factors.
* `unipotentRadical_productHopfIdeal`: the unipotent radical of a product of smooth connected solvable closed subgroups
  is the product of the unipotent radicals.
* `annihilatedBorels_productGroup`: a linear form on the Lie algebra of the product annihilates a product of Borel
  subgroups if and only if its restrictions to the Lie algebras of the factors annihilate the factors.
* `mem_finiteBorelCovectors_productGroup`, `annihilatedBorels_productGroup_eq_singleton`: so a linear form annihilates
  only finitely many Borel subgroups, or exactly one, if this is true for its restrictions.

## Choices

* The factors are arbitrary affine algebraic groups. They need not be reductive, connected or reduced.
* Closed subgroups are Hopf ideals, as in `Functoriality.Lemmas.BorelIncidence`.
* TauCeti has the embedding of a factor and the Lie algebra of a product in the category of all affine groups
  (`CommHopfAlgCat.projectFactor`, `CommHopfAlgCat.derivationPiLieEquiv`). The product of algebraic groups used here is
  equal to the product in that category, but not by definition. So the few facts that are needed are proved directly.

## References

* A. Borel, *Linear algebraic groups*, second edition, §11.
-/

@[expose] public section

open CategoryTheory TauCeti WithConv
open scoped DualNumber

namespace Functoriality

universe u v w

variable {k : Type u} [Field k] {ι : Type v} [Finite ι] (H : ι → FiniteTypeCommHopfAlgCat.{u, u} k)

/-- The product of a finite family of affine algebraic groups over a field: its coordinate ring is the tensor product
of the coordinate rings `H i`. -/
noncomputable abbrev productGroup : FiniteTypeCommHopfAlgCat.{u, u} k :=
  FiniteTypeCommHopfAlgCat.iteratedTensorProduct.{u, u} k H

/-- The Lie algebra of an affine group with coordinate ring `A`: the derivations of `A` at the identity. -/
local notation "𝔏[" A "]" => Derivation k A (Bialgebra.CounitAlgebra k A k)

section Factor

/-- The coordinate map of the projection of a finite product of affine groups to the factor `i`. -/
noncomputable abbrev includeFactorHom (i : ι) : H i →ₐc[k] productGroup H :=
  FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.includeFactor.{u, u} k H i)

open Classical in
/-- The coordinate map of the embedding of the factor `i` in a finite product of affine groups. -/
noncomputable def projectFactorHom (i : ι) : productGroup H →ₐc[k] H i :=
  FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.iteratedTensorProductDesc.{u, u} k H fun j ↦
    if h : j = i then eqToHom (congrArg H h)
    else FiniteTypeCommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom k (H i)).comp (Bialgebra.counitBialgHom k (H j))))

/-- The embedding of a factor, followed by the projection to this factor, is the identity. -/
theorem projectFactorHom_comp_includeFactorHom (i : ι) :
    (projectFactorHom H i).comp (includeFactorHom H i) = BialgHom.id k (H i) := by
  rw [projectFactorHom, includeFactorHom, ← FiniteTypeCommHopfAlgCat.toBialgHom_comp,
    FiniteTypeCommHopfAlgCat.includeFactor_iteratedTensorProductDesc, dite_eq_left rfl, eqToHom_refl,
    FiniteTypeCommHopfAlgCat.toBialgHom_id]

/-- The embedding of a factor, followed by the projection to another factor, is trivial. -/
theorem projectFactorHom_includeFactorHom_of_ne {i j : ι} (h : j ≠ i) (x : H j) :
    projectFactorHom H i (includeFactorHom H j x) = algebraMap k (H i) (Coalgebra.counit (R := k) x) := by
  have h' : (projectFactorHom H i).comp (includeFactorHom H j) =
      (Bialgebra.unitBialgHom k (H i)).comp (Bialgebra.counitBialgHom k (H j)) := by
    rw [projectFactorHom, includeFactorHom, ← FiniteTypeCommHopfAlgCat.toBialgHom_comp,
      FiniteTypeCommHopfAlgCat.includeFactor_iteratedTensorProductDesc, dite_eq_right h]
    rfl
  exact DFunLike.congr_fun h' x

variable {H} in
/-- A point of a finite product is determined by its components. -/
theorem ext_mapDomain_includeFactorHom {A : Type w} [CommRing A] [Algebra k A] {g h : WithConv (productGroup H →ₐ[k] A)}
    (hgh : ∀ i, BialgHom.mapDomain (includeFactorHom H i) g = BialgHom.mapDomain (includeFactorHom H i) h) :
    g = h := by
  refine (FiniteTypeCommHopfAlgCat.iteratedTensorProductPointsMulEquiv.{u, w, u} k (CommAlgCat.of k A) H).injective
    (funext fun i ↦ ?_)
  rw [FiniteTypeCommHopfAlgCat.iteratedTensorProductPointsMulEquiv_apply,
    FiniteTypeCommHopfAlgCat.iteratedTensorProductPointsMulEquiv_apply,
    ← FiniteTypeCommHopfAlgCat.mapDomain_eq_pointsFunctor_map,
    ← FiniteTypeCommHopfAlgCat.mapDomain_eq_pointsFunctor_map]
  exact hgh i

/-- The component at `i` of the image of a point under the embedding of the factor `i`. -/
theorem mapDomain_includeFactorHom_projectFactorHom {A : Type w} [CommRing A] [Algebra k A] (i : ι)
    (g : WithConv (H i →ₐ[k] A)) :
    BialgHom.mapDomain (includeFactorHom H i) (BialgHom.mapDomain (projectFactorHom H i) g) = g := by
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, projectFactorHom_comp_includeFactorHom]
  exact WithConv.ext (AlgHom.ext fun x ↦ by rw [BialgHom.mapDomain_apply_apply]; rfl)

/-- The other components of the image of a point under the embedding of the factor `i` are trivial. -/
theorem mapDomain_includeFactorHom_projectFactorHom_of_ne {A : Type w} [CommRing A] [Algebra k A] {i j : ι} (h : j ≠ i)
    (g : WithConv (H i →ₐ[k] A)) :
    BialgHom.mapDomain (includeFactorHom H j) (BialgHom.mapDomain (projectFactorHom H i) g) = 1 := by
  refine WithConv.ext (AlgHom.ext fun x ↦ ?_)
  rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply, projectFactorHom_includeFactorHom_of_ne H h,
    AlgHom.commutes, AlgHom.convOne_apply]

end Factor

section Subgroup

variable {H}

/-- The product of closed subgroups of the factors, as a closed subgroup of a finite product of affine groups. -/
noncomputable def productHopfIdeal (I : ∀ i, HopfIdeal k (H i)) : HopfIdeal k (productGroup H) :=
  ⨆ i, (I i).map (includeFactorHom H i)

/-- **The points of a product of closed subgroups** are the points whose components lie in the factors. -/
theorem mem_quotientPointsSubgroup_productHopfIdeal_iff {I : ∀ i, HopfIdeal k (H i)} {A : CommAlgCat.{w} k}
    {g : HopfAlgebra.points (R := k) (H := productGroup H) A} :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (productGroup H).obj (productHopfIdeal I) A ↔
      ∀ i, BialgHom.mapDomain (includeFactorHom H i) g ∈
        CommHopfAlgCat.quotientPointsSubgroup (H i).obj (I i) A := by
  rw [productHopfIdeal, CommHopfAlgCat.quotientPointsSubgroup_iSup, Subgroup.mem_iInf]
  exact forall_congr' fun i ↦ CommHopfAlgCat.mem_quotientPointsSubgroup_map_iff
    (FiniteTypeCommHopfAlgCat.includeFactor.{u, u} k H i).hom (I i) A g

/-- A closed subgroup lies in a product of closed subgroups if its projections to the factors do so. -/
theorem productHopfIdeal_le_iff {I : ∀ i, HopfIdeal k (H i)} {J : HopfIdeal k (productGroup H)} :
    productHopfIdeal I ≤ J ↔ ∀ i, ∀ x ∈ I i, includeFactorHom H i x ∈ J := by
  have h : IsLUB (Set.range fun i ↦ (I i).map (includeFactorHom H i)) (productHopfIdeal I) := isLUB_sSup _
  rw [isLUB_le_iff h, mem_upperBounds, Set.forall_mem_range]
  exact forall_congr' fun i ↦ HopfIdeal.map_le_iff

/-- The projection of a product of closed subgroups to a factor. -/
theorem includeFactorHom_mem_productHopfIdeal_iff {I : ∀ i, HopfIdeal k (H i)} {i : ι} {x : H i} :
    includeFactorHom H i x ∈ productHopfIdeal I ↔ x ∈ I i := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ productHopfIdeal_le_iff.mp le_rfl i x hx⟩
  -- The embedding of the factor maps the subgroup of `I i` to the product.
  have hle : productHopfIdeal I ≤ (I i).comap (projectFactorHom H i) := by
    refine productHopfIdeal_le_iff.mpr fun j y hy ↦ HopfIdeal.mem_comap.mpr ?_
    by_cases h : j = i
    · subst h
      have := DFunLike.congr_fun (projectFactorHom_comp_includeFactorHom H j) y
      rw [BialgHom.comp_apply] at this
      rw [this]
      exact hy
    · rw [projectFactorHom_includeFactorHom_of_ne H h, (I j).counit_eq_zero hy, map_zero]
      exact zero_mem _
  have h := HopfIdeal.mem_comap.mp (hle hx)
  have := DFunLike.congr_fun (projectFactorHom_comp_includeFactorHom H i) x
  rw [BialgHom.comp_apply] at this
  rwa [this] at h

/-- The order of the products of closed subgroups. -/
theorem productHopfIdeal_le_productHopfIdeal_iff {I J : ∀ i, HopfIdeal k (H i)} :
    productHopfIdeal I ≤ productHopfIdeal J ↔ ∀ i, I i ≤ J i := by
  rw [productHopfIdeal_le_iff]
  exact forall_congr' fun i ↦ forall₂_congr fun x _ ↦ includeFactorHom_mem_productHopfIdeal_iff

/-- A closed subgroup lies in the product of its projections to the factors. -/
theorem productHopfIdeal_comap_le (J : HopfIdeal k (productGroup H)) :
    productHopfIdeal (fun i ↦ J.comap (includeFactorHom H i)) ≤ J :=
  productHopfIdeal_le_iff.mpr fun _ _ hx ↦ HopfIdeal.mem_comap.mp hx

/-- The quotient of the coordinate ring of a product by the ideal of a product of closed subgroups is the tensor product
of the quotients. -/
private theorem nonempty_quotient_productHopfIdeal_iso (I : ∀ i, HopfIdeal k (H i)) :
    Nonempty (productGroup (fun i ↦ FiniteTypeCommHopfAlgCat.quotient (H i) (I i)) ≅
      FiniteTypeCommHopfAlgCat.quotient (productGroup H) (productHopfIdeal I)) := by
  let Q (i : ι) := FiniteTypeCommHopfAlgCat.quotient (H i) (I i)
  let p (i : ι) : H i ⟶ Q i := FiniteTypeCommHopfAlgCat.mkQuotient (H i) (I i)
  let P : productGroup H ⟶ FiniteTypeCommHopfAlgCat.quotient (productGroup H) (productHopfIdeal I) :=
    FiniteTypeCommHopfAlgCat.mkQuotient _ _
  -- The restriction of the quotient map to the factor `i` vanishes on `I i`.
  have ha (i : ι) : (I i).toIdeal ≤ RingHom.ker (FiniteTypeCommHopfAlgCat.includeFactor.{u, u} k H i ≫
      P).hom.hom.toAlgHom.toRingHom := fun x hx ↦
    (CommHopfAlgCat.mkQuotient_eq_zero_iff (productGroup H).obj (productHopfIdeal I) _).mpr
      (includeFactorHom_mem_productHopfIdeal_iff.mpr hx)
  let a' (i : ι) : Q i ⟶ FiniteTypeCommHopfAlgCat.quotient (productGroup H) (productHopfIdeal I) :=
    ObjectProperty.homMk (CommHopfAlgCat.liftQuotient (I i)
      (FiniteTypeCommHopfAlgCat.includeFactor.{u, u} k H i ≫ P).hom (ha i))
  have ha' (i : ι) : p i ≫ a' i = FiniteTypeCommHopfAlgCat.includeFactor.{u, u} k H i ≫ P :=
    ObjectProperty.hom_ext _ (CommHopfAlgCat.mkQuotient_comp_liftQuotient (I i) _ (ha i))
  let a : productGroup Q ⟶ FiniteTypeCommHopfAlgCat.quotient (productGroup H) (productHopfIdeal I) :=
    FiniteTypeCommHopfAlgCat.iteratedTensorProductDesc.{u, u} k Q a'
  -- The product of the quotient maps vanishes on the product of the ideals.
  let q : productGroup H ⟶ productGroup Q := FiniteTypeCommHopfAlgCat.iteratedTensorProductDesc.{u, u} k H fun i ↦
    p i ≫ FiniteTypeCommHopfAlgCat.includeFactor.{u, u} k Q i
  have hq (i : ι) : FiniteTypeCommHopfAlgCat.includeFactor.{u, u} k H i ≫ q =
      p i ≫ FiniteTypeCommHopfAlgCat.includeFactor.{u, u} k Q i :=
    FiniteTypeCommHopfAlgCat.includeFactor_iteratedTensorProductDesc.{u, u} k H _ i
  have hb : (productHopfIdeal I).toIdeal ≤ RingHom.ker q.hom.hom.toAlgHom.toRingHom := by
    have h : productHopfIdeal I ≤ HopfIdeal.ker q.hom.hom := productHopfIdeal_le_iff.mpr fun i x hx ↦ by
      refine (HopfIdeal.mem_ker _).mpr ((congrArg (fun f ↦ FiniteTypeCommHopfAlgCat.toBialgHom f x) (hq i)).trans ?_)
      exact (congrArg (includeFactorHom Q i) ((CommHopfAlgCat.mkQuotient_eq_zero_iff (H i).obj (I i) x).mpr hx)).trans
        (map_zero _)
    exact fun x hx ↦ (HopfIdeal.mem_ker _).mp (h hx)
  let b : FiniteTypeCommHopfAlgCat.quotient (productGroup H) (productHopfIdeal I) ⟶ productGroup Q :=
    ObjectProperty.homMk (CommHopfAlgCat.liftQuotient (productHopfIdeal I) q.hom hb)
  have hb' : P ≫ b = q :=
    ObjectProperty.hom_ext _ (CommHopfAlgCat.mkQuotient_comp_liftQuotient (productHopfIdeal I) _ hb)
  have hpe (i : ι) : Epi (p i) := ConcreteCategory.epi_of_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _)
  have hPe : Epi P := ConcreteCategory.epi_of_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _)
  refine ⟨⟨a, b, ?_, ?_⟩⟩
  · refine FiniteTypeCommHopfAlgCat.iteratedTensorProduct_hom_ext.{u, u} k Q fun i ↦ ?_
    rw [FiniteTypeCommHopfAlgCat.includeFactor_iteratedTensorProductDesc_assoc, Category.comp_id, ← cancel_epi (p i),
      ← Category.assoc, ha', Category.assoc, hb', hq]
  · rw [← cancel_epi P, ← Category.assoc, hb', Category.comp_id]
    refine FiniteTypeCommHopfAlgCat.iteratedTensorProduct_hom_ext.{u, u} k H fun i ↦ ?_
    rw [← Category.assoc, hq, Category.assoc, FiniteTypeCommHopfAlgCat.includeFactor_iteratedTensorProductDesc, ha']

/-- A finite product of smooth closed subgroups is smooth. -/
theorem smooth_quotient_productHopfIdeal {I : ∀ i, HopfIdeal k (H i)}
    (h : ∀ i, smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient (H i) (I i)).obj) :
    smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient (productGroup H) (productHopfIdeal I)).obj := by
  obtain ⟨e⟩ := nonempty_quotient_productHopfIdeal_iso I
  exact (smoothCommHopfAlgProperty k).prop_of_iso ((ObjectProperty.ι _).mapIso e)
    ((smoothCommHopfAlgProperty_iff _).mpr (FiniteTypeCommHopfAlgCat.smooth_iteratedTensorProduct.{u, u} k _ fun i ↦
      (smoothCommHopfAlgProperty_iff _).mp (h i)))

/-- A finite product of reduced affine algebraic groups over a perfect field is reduced. -/
instance isReduced_productGroup [PerfectField k] [∀ i, IsReduced (H i)] : IsReduced (productGroup H) :=
  isReduced_of_smoothCommHopfAlgProperty (R := k) ((smoothCommHopfAlgProperty_iff _).mpr
    (FiniteTypeCommHopfAlgCat.smooth_iteratedTensorProduct.{u, u} k H fun i ↦ (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k (H i).obj)))

/-- A finite product of geometrically connected affine groups is geometrically connected. -/
private theorem geometricallyConnected_productGroup [IsAlgClosed k]
    (h : ∀ i, geometricallyConnectedCommHopfAlgProperty k (H i).obj) :
    geometricallyConnectedCommHopfAlgProperty k (productGroup H).obj := by
  rw [FiniteTypeCommHopfAlgCat.iteratedTensorProduct_obj]
  refine CommHopfAlgCat.iteratedTensorProduct_induction.{u, u} k (fun i ↦ (H i).obj)
    (P := fun X ↦ geometricallyConnectedCommHopfAlgProperty k X) (fun X e ↦ ?_)
    (fun X Y hX hY ↦ geometricallyConnectedCommHopfAlgProperty.tensorProduct X Y hX hY) h
  rw [geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace]
  exact (PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv).connectedSpace_iff.mpr inferInstance

/-- A finite product of solvable affine groups is solvable. -/
private theorem geometricallySolvable_productGroup
    (h : ∀ i, geometricallySolvablePointsCommHopfAlgProperty k (H i).obj) :
    geometricallySolvablePointsCommHopfAlgProperty k (productGroup H).obj := by
  rw [FiniteTypeCommHopfAlgCat.iteratedTensorProduct_obj]
  refine CommHopfAlgCat.iteratedTensorProduct_induction.{u, u} k (fun i ↦ (H i).obj)
    (P := fun X ↦ geometricallySolvablePointsCommHopfAlgProperty k X) (fun X e ↦ ?_)
    (fun X Y hX hY ↦ (geometricallySolvablePointsCommHopfAlgProperty_tensorProduct_iff k X Y).mpr ⟨hX, hY⟩) h
  have : Subsingleton (WithConv (X →ₐ[k] AlgebraicClosure k)) := ⟨fun f g ↦ WithConv.ext (AlgHom.ext fun x ↦ by
    rw [← e.symm_apply_apply x, ← Algebra.algebraMap_self_apply (R := k) (e x), e.symm.commutes, AlgHom.commutes,
      AlgHom.commutes])⟩
  rw [geometricallySolvablePointsCommHopfAlgProperty_iff]
  infer_instance

end Subgroup

section Borel

/-- The image of a smooth connected solvable closed subgroup under a homomorphism of affine groups is smooth, connected
and solvable. -/
theorem isBorelCandidate_comap {G L : FiniteTypeCommHopfAlgCat.{u, u} k} (f : G ⟶ L) {B : HopfIdeal k L}
    (hB : B.IsBorelCandidate k L) :
    HopfIdeal.IsBorelCandidate k G (B.comap (FiniteTypeCommHopfAlgCat.toBialgHom f)) := by
  let g : G.obj ⟶ (FiniteTypeCommHopfAlgCat.quotient L B).obj := f.hom ≫ CommHopfAlgCat.mkQuotient L.obj B
  have hker : HopfIdeal.ker g.hom = B.comap (FiniteTypeCommHopfAlgCat.toBialgHom f) :=
    CommHopfAlgCat.ker_comp_mkQuotient f.hom B
  have hsmooth := smoothCommHopfAlgProperty.image g hB.smooth
  have hsolvable := geometricallySolvablePointsCommHopfAlgProperty.of_injective_of_smooth
    (CommHopfAlgCat.imageι g) (CommHopfAlgCat.imageι_injective g) ((smoothCommHopfAlgProperty_iff _).mp hB.smooth)
    hB.geometricallySolvable
  have hconnected := geometricallyConnectedCommHopfAlgProperty.image g hB.geometricallyConnected
  rw [CommHopfAlgCat.image, hker] at hsmooth hsolvable hconnected
  exact .mk hsmooth hconnected hsolvable

variable {H}

/-- A finite product of smooth connected solvable closed subgroups is smooth, connected and solvable. -/
theorem isBorelCandidate_productHopfIdeal [IsAlgClosed k] {I : ∀ i, HopfIdeal k (H i)}
    (h : ∀ i, (I i).IsBorelCandidate k (H i)) : (productHopfIdeal I).IsBorelCandidate k (productGroup H) := by
  obtain ⟨e⟩ := nonempty_quotient_productHopfIdeal_iso I
  exact .mk (smooth_quotient_productHopfIdeal fun i ↦ (h i).smooth)
    ((geometricallyConnectedCommHopfAlgProperty k).prop_of_iso ((ObjectProperty.ι _).mapIso e)
      (geometricallyConnected_productGroup fun i ↦ (h i).geometricallyConnected))
    ((geometricallySolvablePointsCommHopfAlgProperty k).prop_of_iso ((ObjectProperty.ι _).mapIso e)
      (geometricallySolvable_productGroup fun i ↦ (h i).geometricallySolvable))

/-- A Borel subgroup of a finite product is the product of its projections to the factors. -/
theorem productHopfIdeal_comap_of_isBorelOverAlgClosed {B : HopfIdeal k (productGroup H)}
    (hB : B.IsBorelOverAlgClosed k (productGroup H)) :
    productHopfIdeal (fun i ↦ B.comap (includeFactorHom H i)) = B := by
  obtain ⟨_, hB'⟩ := (HopfIdeal.isBorelOverAlgClosed_iff k _ B).mp hB
  exact hB'.eq_of_le (isBorelCandidate_productHopfIdeal fun i ↦
    isBorelCandidate_comap (FiniteTypeCommHopfAlgCat.includeFactor.{u, u} k H i) hB'.prop) (productHopfIdeal_comap_le B)

/-- **The Borel subgroups of a finite product** of affine groups over an algebraically closed field are the products of
Borel subgroups of the factors. -/
theorem isBorelOverAlgClosed_productHopfIdeal_iff [IsAlgClosed k] {I : ∀ i, HopfIdeal k (H i)} :
    (productHopfIdeal I).IsBorelOverAlgClosed k (productGroup H) ↔ ∀ i, (I i).IsBorelOverAlgClosed k (H i) := by
  classical
  have hcomap (I : ∀ i, HopfIdeal k (H i)) (i : ι) : (productHopfIdeal I).comap (includeFactorHom H i) = I i :=
    HopfIdeal.ext fun x ↦ HopfIdeal.mem_comap.trans includeFactorHom_mem_productHopfIdeal_iff
  constructor
  · intro hB i
    have hB' := ((HopfIdeal.isBorelOverAlgClosed_iff k _ _).mp hB).2
    have hI (j : ι) : (I j).IsBorelCandidate k (H j) := by
      have := isBorelCandidate_comap (FiniteTypeCommHopfAlgCat.includeFactor.{u, u} k H j) hB'.prop
      rwa [← hcomap I j]
    refine (HopfIdeal.isBorelOverAlgClosed_iff k _ _).mpr ⟨inferInstance, hI i, fun J hJ hJI ↦ ?_⟩
    -- Replace the factor `I i` by the larger subgroup `J`.
    have h := hB'.2 (y := productHopfIdeal (Function.update I i J)) (isBorelCandidate_productHopfIdeal fun j ↦ by
      by_cases h : j = i
      · subst h
        rwa [Function.update_self]
      · rw [Function.update_of_ne h]
        exact hI j) (productHopfIdeal_le_productHopfIdeal_iff.mpr fun j ↦ by
      by_cases h : j = i
      · subst h
        rwa [Function.update_self]
      · rw [Function.update_of_ne h])
    simpa using productHopfIdeal_le_productHopfIdeal_iff.mp h i
  · intro h
    have h' (i : ι) := ((HopfIdeal.isBorelOverAlgClosed_iff k _ _).mp (h i)).2
    refine (HopfIdeal.isBorelOverAlgClosed_iff k _ _).mpr ⟨inferInstance,
      isBorelCandidate_productHopfIdeal fun i ↦ (h' i).prop, fun J hJ hJI ↦ ?_⟩
    refine le_trans (productHopfIdeal_le_productHopfIdeal_iff.mpr fun i ↦ ?_) (productHopfIdeal_comap_le J)
    refine (h' i).2 (isBorelCandidate_comap (FiniteTypeCommHopfAlgCat.includeFactor.{u, u} k H i) hJ) ?_
    rw [← hcomap I i]
    exact fun x hx ↦ HopfIdeal.mem_comap.mpr (hJI (HopfIdeal.mem_comap.mp hx))

end Borel

section UnipotentRadical

variable {H}

/-- A point of a finite product of affine groups over a field is unipotent if and only if all its components are
unipotent. -/
theorem isUnipotentPoint_productGroup_iff {K : Type w} [Field K] [Algebra k K]
    {g : WithConv (productGroup H →ₐ[k] K)} :
    HopfAlgebra.IsUnipotentPoint g ↔
      ∀ i, HopfAlgebra.IsUnipotentPoint (BialgHom.mapDomain (includeFactorHom H i) g) := by
  classical
  refine ⟨fun hg i ↦ hg.mapDomain _, fun hg ↦ ?_⟩
  have := Fintype.ofFinite ι
  -- Induction on the set of the nontrivial components.
  suffices h : ∀ (s : Finset ι) (g : WithConv (productGroup H →ₐ[k] K)),
      (∀ i ∉ s, BialgHom.mapDomain (includeFactorHom H i) g = 1) →
      (∀ i, HopfAlgebra.IsUnipotentPoint (BialgHom.mapDomain (includeFactorHom H i) g)) →
      HopfAlgebra.IsUnipotentPoint g from h Finset.univ g (fun i hi ↦ absurd (Finset.mem_univ i) hi) hg
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g h _
    have : g = 1 := ext_mapDomain_includeFactorHom fun i ↦ by rw [h i (Finset.notMem_empty i), map_one]
    rw [this]
    exact HopfAlgebra.isUnipotentPoint_one
  | insert i s hi ih =>
    intro g h hg
    let a := BialgHom.mapDomain (projectFactorHom H i) (BialgHom.mapDomain (includeFactorHom H i) g)
    have ha (j : ι) : BialgHom.mapDomain (includeFactorHom H j) (a⁻¹ * g) =
        if j = i then 1 else BialgHom.mapDomain (includeFactorHom H j) g := by
      rw [map_mul, map_inv]
      split_ifs with hj
      · subst hj
        rw [mapDomain_includeFactorHom_projectFactorHom, inv_mul_cancel]
      · rw [mapDomain_includeFactorHom_projectFactorHom_of_ne H hj, inv_one, one_mul]
    have hcomm : Commute a (a⁻¹ * g) := ext_mapDomain_includeFactorHom fun j ↦ by
      rw [map_mul, map_mul _ (a⁻¹ * g) a, ha]
      split_ifs with hj
      · rw [mul_one, one_mul]
      · rw [mapDomain_includeFactorHom_projectFactorHom_of_ne H hj, mul_one, one_mul]
    rw [show g = a * (a⁻¹ * g) by group]
    refine ((hg i).mapDomain _).mul_of_commute (ih _ (fun j hj ↦ ?_) fun j ↦ ?_) hcomm
    · rw [ha]
      split_ifs with hji
      · rfl
      · exact h j (by simp [hj, hji])
    · rw [ha]
      split_ifs with hji
      · exact HopfAlgebra.isUnipotentPoint_one
      · exact hg j

/-- **The unipotent radical of a product** of smooth connected solvable closed subgroups is the product of the unipotent
radicals. -/
theorem unipotentRadical_productHopfIdeal [IsAlgClosed k] {I : ∀ i, HopfIdeal k (H i)}
    (h : ∀ i, (I i).IsBorelCandidate k (H i)) :
    (productHopfIdeal I).unipotentRadical = productHopfIdeal fun i ↦ (I i).unipotentRadical := by
  have hsmooth {G : FiniteTypeCommHopfAlgCat.{u, u} k} (J : HopfIdeal k G) :
      smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G J.unipotentRadical).obj :=
    (smoothCommHopfAlgProperty_iff _).mpr
      ((smoothUnipotentCommHopfAlgProperty_iff k _).mp (HopfIdeal.smoothUnipotent_unipotentRadical J)).1
  have hpoints (g : WithConv (productGroup H →ₐ[k] k)) :
      g ∈ CommHopfAlgCat.quotientPointsSubgroup (productGroup H).obj (productHopfIdeal I).unipotentRadical
          (CommAlgCat.of k k) ↔
        g ∈ CommHopfAlgCat.quotientPointsSubgroup (productGroup H).obj (productHopfIdeal fun i ↦ (I i).unipotentRadical)
          (CommAlgCat.of k k) := by
    rw [mem_quotientPointsSubgroup_unipotentRadical_iff (isBorelCandidate_productHopfIdeal h),
      mem_quotientPointsSubgroup_productHopfIdeal_iff, mem_quotientPointsSubgroup_productHopfIdeal_iff,
      isUnipotentPoint_productGroup_iff, ← forall_and]
    exact forall_congr' fun i ↦ (mem_quotientPointsSubgroup_unipotentRadical_iff (h i)).symm
  exact le_antisymm
    (le_of_smooth_of_quotientPointsSubgroup_le (smooth_quotient_productHopfIdeal fun i ↦ hsmooth (I i))
      fun g hg ↦ (hpoints g).mpr hg)
    (le_of_smooth_of_quotientPointsSubgroup_le (hsmooth _) fun g hg ↦ (hpoints g).mp hg)

end UnipotentRadical

section Lie

variable {H}

/-- An element of the Lie algebra of a finite product is determined by its components. -/
theorem ext_derivationComp_includeFactorHom {x y : 𝔏[productGroup H]}
    (h : ∀ i, derivationComp (includeFactorHom H i) x = derivationComp (includeFactorHom H i) y) : x = y :=
  Derivation.dualNumberPoint_injective <| ext_mapDomain_includeFactorHom fun i ↦ by
    rw [Derivation.mapDomain_dualNumberPoint, Derivation.mapDomain_dualNumberPoint, h i]

/-- The component at `i` of the image of a tangent vector to the factor `i` is this vector. -/
theorem derivationComp_includeFactorHom_projectFactorHom (i : ι) (x : 𝔏[H i]) :
    derivationComp (B := k) (includeFactorHom H i) (derivationComp (B := k) (projectFactorHom H i) x) = x :=
  derivationComp_derivationComp_eq_self_of_comp_eq_id _ _ (projectFactorHom_comp_includeFactorHom H i) x

/-- The other components of the image of a tangent vector to the factor `i` vanish. -/
theorem derivationComp_includeFactorHom_projectFactorHom_of_ne {i j : ι} (h : j ≠ i) (x : 𝔏[H i]) :
    derivationComp (B := k) (includeFactorHom H j) (derivationComp (B := k) (projectFactorHom H i) x) = 0 :=
  derivationComp_derivationComp_eq_zero_of_comp_eq_counit_smul_one _ _ (fun a ↦
    (projectFactorHom_includeFactorHom_of_ne H h a).trans (Algebra.algebraMap_eq_smul_one _)) x

/-- An element of the Lie algebra of a finite product is the sum of the images of its components. -/
theorem sum_derivationComp_projectFactorHom [Fintype ι] (x : 𝔏[productGroup H]) :
    ∑ i, derivationComp (B := k) (projectFactorHom H i) (derivationComp (includeFactorHom H i) x) = x := by
  refine ext_derivationComp_includeFactorHom fun j ↦ ?_
  rw [map_sum, Finset.sum_eq_single j
    (fun i _ hi ↦ derivationComp_includeFactorHom_projectFactorHom_of_ne hi.symm _)
    (fun h ↦ absurd (Finset.mem_univ j) h), derivationComp_includeFactorHom_projectFactorHom]

/-- The Lie algebra of a product of closed subgroups is the product of the Lie algebras. -/
theorem mem_lieSubalgebra_productHopfIdeal_iff {I : ∀ i, HopfIdeal k (H i)} {x : 𝔏[productGroup H]} :
    x ∈ (productHopfIdeal I).lieSubalgebra (B := k) ↔
      ∀ i, derivationComp (includeFactorHom H i) x ∈ (I i).lieSubalgebra (B := k) := by
  rw [← dualNumberPoint_mem_quotientPointsSubgroup_iff, mem_quotientPointsSubgroup_productHopfIdeal_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Derivation.mapDomain_dualNumberPoint]
  exact dualNumberPoint_mem_quotientPointsSubgroup_iff _

end Lie

section AnnihilatedBorels

variable {H}

/-- A product of Borel subgroups is annihilated by a linear form if and only if its factors are annihilated by the
restrictions of the linear form to the Lie algebras of the factors. -/
theorem productHopfIdeal_mem_annihilatedBorels_iff [IsAlgClosed k] {A : Module.Dual k 𝔏[productGroup H]}
    {I : ∀ i, HopfIdeal k (H i)} :
    productHopfIdeal I ∈ annihilatedBorels (productGroup H) A ↔
      ∀ i, I i ∈ annihilatedBorels (H i) (A ∘ₗ derivationComp (projectFactorHom H i)) := by
  have := Fintype.ofFinite ι
  simp only [mem_annihilatedBorels, isBorelOverAlgClosed_productHopfIdeal_iff, forall_and]
  refine and_congr_right fun hI ↦ ?_
  rw [unipotentRadical_productHopfIdeal fun i ↦ ((HopfIdeal.isBorelOverAlgClosed_iff k _ _).mp (hI i)).2.prop]
  constructor
  · refine fun h i x hx ↦ h _ (mem_lieSubalgebra_productHopfIdeal_iff.mpr fun j ↦ ?_)
    by_cases hj : j = i
    · subst hj
      exact (derivationComp_includeFactorHom_projectFactorHom j x).symm ▸ hx
    · exact (derivationComp_includeFactorHom_projectFactorHom_of_ne hj x).symm ▸ zero_mem _
  · intro h x hx
    rw [← sum_derivationComp_projectFactorHom x, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ h i _ (mem_lieSubalgebra_productHopfIdeal_iff.mp hx i)

/-- **The annihilated Borel subgroups of a finite product.** -/
theorem annihilatedBorels_productGroup [IsAlgClosed k] (A : Module.Dual k 𝔏[productGroup H]) :
    annihilatedBorels (productGroup H) A =
      productHopfIdeal '' Set.univ.pi fun i ↦ annihilatedBorels (H i) (A ∘ₗ derivationComp (projectFactorHom H i)) := by
  ext B
  constructor
  · intro hB
    have h := productHopfIdeal_comap_of_isBorelOverAlgClosed hB.1
    rw [← h] at hB
    exact ⟨_, fun i _ ↦ productHopfIdeal_mem_annihilatedBorels_iff.mp hB i, h⟩
  · rintro ⟨I, hI, rfl⟩
    exact productHopfIdeal_mem_annihilatedBorels_iff.mpr fun i ↦ hI i (Set.mem_univ i)

/-- A linear form on the Lie algebra of a finite product annihilates only finitely many Borel subgroups if this is true
for its restrictions to the factors. -/
theorem mem_finiteBorelCovectors_productGroup [IsAlgClosed k] {A : Module.Dual k 𝔏[productGroup H]}
    (h : ∀ i, A ∘ₗ derivationComp (projectFactorHom H i) ∈ finiteBorelCovectors (H i)) :
    A ∈ finiteBorelCovectors (productGroup H) := by
  refine mem_finiteBorelCovectors.mpr ?_
  rw [annihilatedBorels_productGroup]
  exact (Set.Finite.pi h).image _

/-- If every restriction of a linear form to the Lie algebra of a factor annihilates exactly one Borel subgroup, then
the linear form annihilates only the product of these. -/
theorem annihilatedBorels_productGroup_eq_singleton [IsAlgClosed k] {A : Module.Dual k 𝔏[productGroup H]}
    {B : ∀ i, HopfIdeal k (H i)}
    (h : ∀ i, annihilatedBorels (H i) (A ∘ₗ derivationComp (projectFactorHom H i)) = {B i}) :
    annihilatedBorels (productGroup H) A = {productHopfIdeal B} := by
  rw [annihilatedBorels_productGroup]
  simp only [h, Set.univ_pi_singleton, Set.image_singleton]

end AnnihilatedBorels

end Functoriality
