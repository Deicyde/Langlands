/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.Basic
import Functoriality.Group.LiftCocharacter
import Functoriality.Group.MaximalTorus.RegularCocharacter
import Functoriality.Local.ReductiveModel.TorusSplit
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Specialization
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField

/-!
# Regular cocharacters and the split torus of a reductive model

Let `𝒢` be a reductive model over the valuation ring `𝒪[F]` of a local field `F`.

* `exists_isRegularCocharacter`: the model has a regular cocharacter `ψ` over `𝒪[F]`. Then `P(ψ)` is a Borel subgroup of
  the generic fibre (`IsRegularCocharacter.isBorelOver`), so a group over `F` with a reductive model is quasi-split.
* `IsRegularCocharacter.exists_maximalSplitTorus`: every regular cocharacter `ψ` is a cocharacter of a split torus of
  `𝒢` over `𝒪[F]` with the properties in `MaximalSplitTorus`: the group `Z(ψ)(F)` is the product of the values of the
  cocharacters of this torus at a uniformizer and of the integral points of `Z(ψ)`.
* `nonempty_maximalSplitTorus`: so there is such a split torus.

## The proof

The special fibre has a cocharacter whose centralizer is a maximal torus. It lifts to a cocharacter `ψ` of `𝒢` over
`𝒪[F]`. Let `R` be the valuation ring of the completion of the maximal unramified extension of `F`. The residue field of
`R` is algebraically closed, so the base change of `Z(ψ)` to it is a split torus. Hence `Z(ψ)` is a split torus over `R`
(`splitTorus_levi`).

The cocharacter `ψ` is regular (`isRegularCocharacter_of_splitTorus`). Indeed, let `k` be an algebraically closed field
over `𝒪[F]`. The ring `k ⊗ R` is not zero, and `Z(ψ)` is a split torus over it, so `Z(ψ)` is a torus over `k`. It is a
maximal torus, because every torus that contains `Z(ψ)` is a commutative group with the cocharacter `ψ`.

Now let `ψ` be any regular cocharacter. By the first argument `Z(ψ)` is a torus over `𝒪[F]` that splits over `R`. By
`exists_splitSubtorus` it contains a closed split torus `S` over `𝒪[F]` such that every cocharacter of `Z(ψ)` over
`𝒪[F]` is a cocharacter of `S`, and such that every point of `Z(ψ)` over `F` is the product of the value of a
cocharacter of `S` at a uniformizer and of a point over `𝒪[F]`. In particular `ψ` is a cocharacter of `S`. The torus `S`
can be trivial. Then `ψ` is trivial, and `𝒢 = Z(ψ)` is a torus.
-/

@[expose] public section

open CategoryTheory IsLocalRing TauCeti TensorProduct ValuativeRel WithConv

namespace Functoriality

/-! ### Split tori and base change -/

section BaseChange

universe u

variable {O : Type u} [CommRing O] {A : FiniteTypeCommHopfAlgCat.{u, u} O}

/-- The centralizer of a cocharacter commutes with base change. -/
private theorem nonempty_quotient_levi_iso (ψ : A.obj →ₐc[O] LaurentPolynomial O) (S : Type u) [CommRing S]
    [Algebra O S] :
    Nonempty (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := S) A)
        (Cocharacter.leviDefiningHopfIdeal (ψ.baseChangeCocharacter S)) ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := S)
        (FiniteTypeCommHopfAlgCat.quotient A (Cocharacter.leviDefiningHopfIdeal ψ))) := by
  rw [← Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal]
  exact ⟨ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := S) _)⟩

/-- Let `R` be a complete noetherian local ring over `O` in a field `L`, with an algebraically closed residue field.
Let `κ` be a field between `O` and this residue field. Let `ψ` be a cocharacter of a smooth group over `O` whose fibre
over `L` is geometrically connected. If the centralizer of `ψ` is a torus over `κ`, it is a split torus over `R`. -/
private theorem splitTorus_baseChange_quotient_levi (κ : Type u) {R : Type u} (L : Type u) [Field κ] [Algebra O κ]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)]
    [Algebra O R] [Algebra κ (ResidueField R)] [IsScalarTower O κ (ResidueField R)] [Field L] [Algebra R L]
    [Algebra O L] [IsScalarTower O R L] [Algebra.Smooth O A.obj] (hRL : Function.Injective (algebraMap R L))
    (hA : geometricallyConnectedCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.baseChange (K := L) A).obj)
    {ψ : A.obj →ₐc[O] LaurentPolynomial O}
    (hψ : torusCommHopfAlgProperty κ (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := κ) A)
      (Cocharacter.leviDefiningHopfIdeal (ψ.baseChangeCocharacter κ)))) :
    splitTorusCommHopfAlgProperty R (FiniteTypeCommHopfAlgCat.baseChange (K := R)
      (FiniteTypeCommHopfAlgCat.quotient A (Cocharacter.leviDefiningHopfIdeal ψ))) := by
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hRL
  obtain ⟨i⟩ := nonempty_quotient_levi_iso ψ κ
  obtain ⟨j⟩ := nonempty_quotient_levi_iso ψ R
  obtain ⟨j'⟩ := nonempty_quotient_levi_iso (A := FiniteTypeCommHopfAlgCat.baseChange (K := R) A)
    (ψ.baseChangeCocharacter R) (ResidueField R)
  -- the base change to the algebraically closed residue field of `R` is a split torus
  have h₁ := torusCommHopfAlgProperty.split (ResidueField R) _
    (((torusCommHopfAlgProperty κ).prop_of_iso i hψ).baseChange (ResidueField R))
  have h₂ := (splitTorusCommHopfAlgProperty (ResidueField R)).prop_of_iso
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := κ) O (ResidueField R) _ ≪≫
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := R) O (ResidueField R) _).symm ≪≫
      ((FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := ResidueField R)).mapIso j).symm ≪≫ j'.symm) h₁
  -- so the centralizer over the complete local ring `R` is a split torus
  refine (splitTorusCommHopfAlgProperty R).prop_of_iso j
    (splitTorusCommHopfAlgProperty_quotient_leviDefiningHopfIdeal (F := L) ?_ h₂)
  exact (geometricallyConnectedCommHopfAlgProperty L).prop_of_iso
    (CommHopfAlgCat.baseChangeTowerIso (E := R) O L A.obj).symm hA

/-- If a group over an algebraically closed field `k` is a split torus over a nonzero `k`-algebra, then it is a split
torus over `k`. -/
private theorem splitTorus_of_baseChange {k K : Type u} [Field k] [IsAlgClosed k] [CommRing K] [Nontrivial K]
    [Algebra k K] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (h : splitTorusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)) :
    splitTorusCommHopfAlgProperty k H := by
  obtain ⟨n, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff K _).mp h
  let e := CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso i.symm)
  have hle : HopfIdeal.kerOfSurjective ((ObjectProperty.ι _).mapIso i.symm).hom.hom e.surjective ≤
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) (⊥ : HopfIdeal k H.obj) := by
    rw [(HopfIdeal.kerOfSurjective_eq_bot_iff _ e.surjective).mpr e.injective]
    exact bot_le
  have : Algebra.FiniteType k H.obj := H.property
  -- the isomorphism with the split torus over `K` specializes to an isomorphism `ψ` over `k`
  obtain ⟨ψ, hψ, hker⟩ := DiagonalizableGroup.exists_surjective_kerOfSurjective_le_of_baseChange ⊥ _ e.surjective hle
  have hinj := (HopfIdeal.kerOfSurjective_eq_bot_iff ψ.hom hψ).mp (le_bot_iff.mp hker)
  exact (splitTorusCommHopfAlgProperty_iff k H).mpr ⟨n, ⟨(ObjectProperty.isoMk _
    (_root_.CommHopfAlgCat.isoMk (BialgEquiv.ofBijective ψ.hom ⟨hinj, hψ⟩))).symm⟩⟩

/-- If a group over `O` is a split torus over a faithfully flat `O`-algebra `R`, then its geometric fibres are tori. -/
private theorem torus_baseChange_of_splitTorus {R : Type u} [CommRing R] [Algebra O R] [Module.FaithfullyFlat O R]
    (hA : splitTorusCommHopfAlgProperty R (FiniteTypeCommHopfAlgCat.baseChange (K := R) A)) (k : Type u) [Field k]
    [IsAlgClosed k] [Algebra O k] :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.baseChange (K := k) A) := by
  let _ : Algebra R (k ⊗[O] R) := Algebra.TensorProduct.rightAlgebra
  have : Nontrivial (k ⊗[O] R) := Module.FaithfullyFlat.rTensor_nontrivial O R k
  exact splitTorusCommHopfAlgProperty.torus k _ (splitTorus_of_baseChange (K := k ⊗[O] R)
    ((splitTorusCommHopfAlgProperty (k ⊗[O] R)).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := R) O (k ⊗[O] R) A ≪≫
        (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := k) O (k ⊗[O] R) A).symm) (hA.baseChange (k ⊗[O] R))))

end BaseChange

/-! ### Centralizers that are tori -/

section Centralizer

universe u

/-- A commutative closed subgroup lies in the centralizer of each of its cocharacters. -/
private theorem leviDefiningHopfIdeal_le_of_isCocomm {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
    {l : H →ₐc[R] LaurentPolynomial R} {J : HopfIdeal R H} [Coalgebra.IsCocomm R (H ⧸ J.toIdeal)]
    (hJ : J.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom) : Cocharacter.leviDefiningHopfIdeal l ≤ J := by
  have hmk := Bialgebra.Quotient.mkBialgHom_surjective (R := R) J.toIdeal
  -- the point of the subgroup given by the identity of its coordinate ring centralizes `l`
  have h : BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom J.toIdeal) (toConv (AlgHom.id R (H ⧸ J.toIdeal))) ∈
      Cocharacter.levi (H ⧸ J.toIdeal)
        ((Bialgebra.Quotient.liftBialgHom J.toIdeal l hJ).comp (Bialgebra.Quotient.mkBialgHom J.toIdeal)) := by
    rw [← Cocharacter.mem_levi_iff_of_surjective _ hmk, Cocharacter.levi_eq_top]
    exact Subgroup.mem_top _
  rw [Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom,
    ← Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal l (CommAlgCat.of R (H ⧸ J.toIdeal))] at h
  intro x hx
  have hx' := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp h x hx
  rw [BialgHom.mapDomain_apply_apply] at hx'
  exact Ideal.Quotient.eq_zero_iff_mem.mp hx'

/-- If the centralizer of a cocharacter is a torus, then it is a maximal torus. -/
private theorem isMaximalTorus_leviDefiningHopfIdeal {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    {l : H.obj →ₐc[k] LaurentPolynomial k} (h : torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (Cocharacter.leviDefiningHopfIdeal l))) :
    HopfIdeal.IsMaximalTorus k H.obj (Cocharacter.leviDefiningHopfIdeal l) := by
  refine (HopfIdeal.isMaximalTorus_iff _ _ _).mpr ⟨h, fun J hJ hJl ↦ ?_⟩
  -- a torus that contains the centralizer is commutative and has the cocharacter `l`
  have : Coalgebra.IsCocomm k (H.obj ⧸ J.toIdeal) := hJ.isCocomm k _
  exact leviDefiningHopfIdeal_le_of_isCocomm fun x hx ↦ BialgHom.leviDefiningHopfIdeal_le_ker l (hJl hx)

end Centralizer

/-! ### Reductive models over a local field -/

section LocalField

open MaxUnramifiedCompletion

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H}
  {ψ : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]}

/-- Let `R` be the valuation ring of the completion of the maximal unramified extension of `F`, and let `κ` be a field
between `𝒪[F]` and the residue field of `R`. If the centralizer of a cocharacter of a reductive model is a torus over
`κ`, then it is a split torus over `R`. -/
private theorem splitTorus_levi (h𝒢 : 𝒢.IsReductive) (κ : Type) [Field κ] [Algebra 𝒪[F] κ]
    [Algebra κ (ResidueField 𝒪[Breve F])] [IsScalarTower 𝒪[F] κ (ResidueField 𝒪[Breve F])]
    (hψ : torusCommHopfAlgProperty κ (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.baseChange (K := κ) 𝒢.coord)
      (Cocharacter.leviDefiningHopfIdeal (ψ.baseChangeCocharacter κ)))) :
    splitTorusCommHopfAlgProperty 𝒪[Breve F] (FiniteTypeCommHopfAlgCat.baseChange (K := 𝒪[Breve F])
      (FiniteTypeCommHopfAlgCat.quotient 𝒢.coord (Cocharacter.leviDefiningHopfIdeal ψ))) := by
  have := 𝒢.smooth
  refine splitTorus_baseChange_quotient_levi κ (Breve F) Subtype.val_injective ?_ hψ
  -- the generic fibre is geometrically connected
  have h := (reductiveCommHopfAlgProperty F).prop_of_iso 𝒢.genericFiberIso.symm h𝒢.genericFiber
  exact ((reductiveCommHopfAlgProperty (Breve F)).prop_of_iso
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := F) 𝒪[F] (Breve F) 𝒢.coord) h.baseChange).geometricallyConnected

/-- If the centralizer of a cocharacter `ψ` is a split torus over the valuation ring of the completion of the maximal
unramified extension of `F`, then `ψ` is regular. -/
private theorem isRegularCocharacter_of_splitTorus
    (hψ : splitTorusCommHopfAlgProperty 𝒪[Breve F] (FiniteTypeCommHopfAlgCat.baseChange (K := 𝒪[Breve F])
      (FiniteTypeCommHopfAlgCat.quotient 𝒢.coord (Cocharacter.leviDefiningHopfIdeal ψ)))) :
    IsRegularCocharacter 𝒢 ψ := by
  intro k _ _ _
  have : Module.FaithfullyFlat 𝒪[F] 𝒪[Breve F] := .of_flat_of_isLocalHom
  obtain ⟨i⟩ := nonempty_quotient_levi_iso ψ k
  rw [Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal]
  exact isMaximalTorus_leviDefiningHopfIdeal
    ((torusCommHopfAlgProperty k).prop_of_iso i.symm (torus_baseChange_of_splitTorus hψ k))

/-- **Existence of a regular cocharacter.** Every reductive model over the valuation ring of a local field has a regular
cocharacter. -/
theorem exists_isRegularCocharacter (h𝒢 : 𝒢.IsReductive) :
    ∃ ψ : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F], IsRegularCocharacter 𝒢 ψ := by
  -- lift a cocharacter of the special fibre whose centralizer is a maximal torus
  obtain ⟨φ, hφ⟩ := exists_isMaximalTorus_leviDefiningHopfIdeal h𝒢.specialFiber
  have := 𝒢.smooth
  obtain ⟨ψ, rfl⟩ := exists_lift_cocharacter φ
  exact ⟨ψ, isRegularCocharacter_of_splitTorus
    (splitTorus_levi h𝒢 𝓀[F] (.of_quotient_baseChangeHopfIdeal hφ.torus))⟩

/-- **The split torus of a regular cocharacter.** Every regular cocharacter `ψ` of a reductive model over the valuation
ring of a local field is a cocharacter of a split torus with the properties in `MaximalSplitTorus`. -/
theorem IsRegularCocharacter.exists_maximalSplitTorus (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 ψ) :
    ∃ (T : MaximalSplitTorus 𝒢) (y : T.CocharacterGroup), T.cocharacter y = ψ := by
  -- the split torus is the split part of the torus `Z(ψ)`
  have h₁ := hψ (ResidueField 𝒪[Breve F])
  rw [Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal] at h₁
  obtain ⟨r, π, hπs, hπc, hπt⟩ := exists_splitSubtorus (splitTorus_levi h𝒢 _ h₁.torus)
  let p := Bialgebra.Quotient.mkBialgHom (R := 𝒪[F]) (Cocharacter.leviDefiningHopfIdeal ψ).toIdeal
  -- the cocharacter `ψ` is a cocharacter of the split torus
  obtain ⟨y, hy⟩ := hπc (Bialgebra.Quotient.liftBialgHom _ ψ (BialgHom.leviDefiningHopfIdeal_le_ker ψ))
  have hyψ : BialgHom.cocharacter (BialgHom.comp π p) y = ψ := by
    rw [← BialgHom.cocharacter_comp, hy]
    exact Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ ψ _
  refine ⟨⟨r, BialgHom.comp π p, hπs.comp (Bialgebra.Quotient.mkBialgHom_surjective _), y, by rwa [hyψ], ?_⟩, y, hyψ⟩
  intro ϖ hϖ u hu t ht
  rw [hyψ, ← genericPointsEquiv_mem_levi_iff,
    ← Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal ψ (CommAlgCat.of 𝒪[F] F)] at ht
  -- `t` is given by a point `t'` of the torus `Z(ψ)`
  obtain ⟨t', ht'⟩ := ht
  replace ht' : BialgHom.mapDomain p t' = genericPointsEquiv 𝒢 F t :=
    (congrFun (CommHopfAlgCat.coe_quotientPointsHom _ _ (CommAlgCat.of 𝒪[F] F)) t').symm.trans ht'
  obtain ⟨z, t₀, ht₀⟩ := hπt ϖ hϖ u hu t'
  refine ⟨z, (genericPointsEquiv 𝒢 F).symm (AlgHom.mapValue (Algebra.ofId 𝒪[F] F) (BialgHom.mapDomain p t₀)),
    (mem_integralPoints_iff_exists_mapValue_eq 𝒢).mpr ⟨_, (MulEquiv.apply_symm_apply _ _).symm⟩,
    (genericPointsEquiv 𝒢 F).injective ?_⟩
  have h : BialgHom.mapDomain p (Cocharacter.pointsHom F (π.cocharacter z) u) =
      Cocharacter.pointsHom F (BialgHom.cocharacter (BialgHom.comp π p) z) u := by
    rw [← BialgHom.cocharacter_comp, Cocharacter.pointsHom_apply, Cocharacter.pointsHom_apply, BialgHom.mapDomain_comp,
      MonoidHom.comp_apply]
  rw [map_mul, MulEquiv.apply_symm_apply, genericPointsEquiv_pointsHom, ← h, ← BialgHom.mapDomain_mapValue_apply,
    ← map_mul, ← ht₀, ht']

/-- **The split torus of a reductive model.** Every reductive model over the valuation ring of a local field has a split
torus with the properties in `MaximalSplitTorus`. -/
theorem nonempty_maximalSplitTorus (h𝒢 : 𝒢.IsReductive) : Nonempty (MaximalSplitTorus 𝒢) := by
  obtain ⟨ψ, hψ⟩ := exists_isRegularCocharacter h𝒢
  obtain ⟨T, -⟩ := hψ.exists_maximalSplitTorus h𝒢
  exact ⟨T⟩

end LocalField

end Functoriality
