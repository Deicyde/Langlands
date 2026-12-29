/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Comap
import Functoriality.Group.MaximalTorus.TorusLie
import Functoriality.Group.RootSpaces.WeightSpaces
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FaithfullyFlatPoints
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Dimension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Regularity
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation

/-!
# The image of a torus under a quotient map

Let `G → Q` be a quotient map of affine groups over a field. This file contains facts about the image in `Q` of a closed
subgroup of `G`, in particular of a torus. In `Functoriality.Group.MaximalTorus.CenterQuotient` they are applied to the
quotient of a reductive group by its center.

## Main results

* `map_comap_eq_of_le_kernelHopfIdeal`: a closed subgroup of `G` that contains the kernel is the preimage of its image.
* `map_conjugate_mapDomain`: the preimage of a conjugate subgroup is a conjugate of the preimage.
* `exists_mapDomainBialgHom_comp_eq`: the image of a diagonalizable subgroup `T` is diagonalizable, and its characters
  are a subgroup of the characters of `T`.
* `range_dualCotangentMap_sup_iSup_adjointWeightSpace_eq_top`: let `T` be a split torus in the smooth group `G` that
  contains the kernel. If the Lie algebra of `G` is the sum of `Lie T` and of the weight spaces of a set `Φ` of
  nontrivial characters, then the Lie algebra of `Q` has the same form, for the image `T'` of `T`.

The kernel of `G → Q` is a group scheme that may be nonreduced, and then the differential of `G → Q` is not surjective.
So we count dimensions for the last result. The kernel of the differential lies in `Lie T`, so the differential is
injective on the sum of the weight spaces for `Φ`. Moreover `dim G - dim T = dim Q - dim T'`, because `G → Q` and
`T → T'` have the same kernel.

As everywhere in the project, a homomorphism `G → Q` is given by the homomorphism `f : B → H` between the coordinate
rings in the other direction, and a closed subgroup by the Hopf ideal of the functions that vanish on it. The preimage
of a closed subgroup of `Q` is then given by `HopfIdeal.map`, and the image of a closed subgroup of `G` by
`HopfIdeal.comap`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 5, 10 and 12.
-/

@[expose] public section

open TauCeti CategoryTheory

namespace Functoriality

universe u

section Preimage

variable {k : Type u} [Field k] {B H : _root_.CommHopfAlgCat.{u} k}

/-- **A closed subgroup that contains the kernel is the preimage of its image.** Let `f : B → H` be the coordinate
homomorphism of a homomorphism `G → Q` of affine groups over a field, and let the Hopf ideal `I` of `H` define a closed
subgroup of `G` that contains the kernel. The ideal `I.comap f` defines its image in `Q`, and the preimage of this
image in `G` is the given subgroup. -/
theorem map_comap_eq_of_le_kernelHopfIdeal (f : B ⟶ H) {I : HopfIdeal k H}
    (hI : I ≤ CommHopfAlgCat.kernelHopfIdeal f) : (I.comap f.hom).map f.hom = I := by
  have hle : (I.comap f.hom).map f.hom ≤ I := HopfIdeal.map_le_iff.mpr fun _ ↦ HopfIdeal.mem_comap.mp
  refine le_antisymm hle fun a ha ↦ ?_
  -- The universal point `x` of the preimage, and a point `t` of the subgroup with the same image in `Q`.
  let g := CommHopfAlgCat.quotientMap (I.comap f.hom) I f hle
  have hg : Function.Injective g.hom :=
    CommHopfAlgCat.quotientMap_injective_of_comap_le _ I f _ (HopfIdeal.comap_toIdeal I f.hom).ge
  let j := CommHopfAlgCat.quotientMap (I.comap f.hom) ((I.comap f.hom).map f.hom) f le_rfl
  obtain ⟨C, _, _, i, l, hi, hil⟩ := CommHopfAlgCat.exists_faithfullyFlat_mapDomain_eq_mapValue g
    (g.faithfullyFlat_of_injective hg) (WithConv.toConv j.hom.toAlgHom)
  let x : WithConv (H →ₐ[k] C) :=
    .toConv (i.comp (CommHopfAlgCat.mkQuotient H ((I.comap f.hom).map f.hom)).hom.toAlgHom)
  let t : WithConv (H →ₐ[k] C) := .toConv (l.ofConv.comp (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom)
  have ht : t ∈ CommHopfAlgCat.quotientPointsSubgroup H I (.of k C) :=
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff ..).mpr fun b hb ↦
      (congrArg l.ofConv ((CommHopfAlgCat.mkQuotient_eq_zero_iff H I b).mpr hb)).trans (map_zero _)
  have hxt : BialgHom.mapDomain f.hom x = BialgHom.mapDomain f.hom t := by
    refine WithConv.ofConv_injective (AlgHom.ext fun b ↦ ?_)
    have h := congr($(hil).ofConv (Ideal.Quotient.mk _ b))
    rw [BialgHom.mapDomain_apply, AlgHom.mapValue_apply] at h
    rw [BialgHom.mapDomain_apply, BialgHom.mapDomain_apply]
    exact (congrArg i (CommHopfAlgCat.quotientMap_mk _ _ f le_rfl b)).symm.trans
      (h.symm.trans (congrArg l.ofConv (CommHopfAlgCat.quotientMap_mk _ I f hle b)))
  -- They differ by a point of the kernel, so `x` is a point of the subgroup.
  have hker := (CommHopfAlgCat.mul_inv_mem_quotientPointsSubgroup_kernelHopfIdeal_iff f).mpr hxt
  have hx : x ∈ CommHopfAlgCat.quotientPointsSubgroup H I (.of k C) := by
    have h : x * t⁻¹ ∈ CommHopfAlgCat.quotientPointsSubgroup H I (.of k C) :=
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff ..).mpr fun b hb ↦
        (CommHopfAlgCat.mem_quotientPointsSubgroup_iff ..).mp hker b (hI hb)
    exact inv_mul_cancel_right x t ▸ mul_mem h ht
  have h0 := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff ..).mp hx a ha
  refine (CommHopfAlgCat.mkQuotient_eq_zero_iff H _ a).mp ((map_eq_zero_iff i.toRingHom hi.injective).mp ?_)
  exact h0

/-- The preimage of a conjugate subgroup is a conjugate of the preimage. -/
theorem map_conjugate_mapDomain (f : B →ₐc[k] H) (J : HopfIdeal k B) (g : WithConv (H →ₐ[k] k)) :
    (J.conjugate (BialgHom.mapDomain f g)).map f = (J.map f).conjugate g := by
  have hle (J : HopfIdeal k B) (g : WithConv (H →ₐ[k] k)) :
      (J.conjugate (BialgHom.mapDomain f g)).map f ≤ (J.map f).conjugate g := by
    refine HopfIdeal.map_le_iff.mpr fun x hx ↦ HopfIdeal.mem_conjugate.mpr ?_
    have h := AlgHom.congr_fun (f.comp_pointConjugationAlgHom_mapDomain g) x
    exact (show _ = _ from h) ▸ HopfIdeal.mem_map_of_mem f (HopfIdeal.mem_conjugate.mp hx)
  refine le_antisymm (hle J g) ((HopfIdeal.conjugate_le_iff_le_conjugate_inv ..).mpr ?_)
  have h := hle (J.conjugate (BialgHom.mapDomain f g)) g⁻¹
  rwa [map_inv, HopfIdeal.conjugate_inv_conjugate] at h

end Preimage

section Torus

variable {k : Type u} [Field k] {B H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k B] [Algebra.FiniteType k H]

/-- **The image of a diagonalizable subgroup.** Let `f : B → H` be the coordinate homomorphism of a homomorphism
`G → Q` of affine groups of finite type over a field, and let `π : H → k[X]` be surjective, so that it defines a closed
subgroup `T` of `G` with character group `X`. The image of `T` in `Q` is defined by a surjective homomorphism
`π' : B → k[M]`, and `T → Q` is given by an injective homomorphism `q : M → X` of the character groups. -/
theorem exists_mapDomainBialgHom_comp_eq (f : B ⟶ H) {X : Type u} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X}
    (hπ : Function.Surjective π) {I : HopfIdeal k H} (hI : HopfIdeal.kerOfSurjective π hπ = I) :
    ∃ (M : Type u) (_ : CommGroup M) (π' : B →ₐc[k] MonoidAlgebra k M) (hπ' : Function.Surjective π') (q : M →* X),
      HopfIdeal.kerOfSurjective π' hπ' = I.comap f.hom ∧ Function.Injective q ∧
        (MonoidAlgebra.mapDomainBialgHom k q).comp π' = π.comp f.hom := by
  subst hI
  have hJ : DiagonalizableGroup.groupLikeSpannedProperty k
      (FiniteTypeCommHopfAlgCat.quotient (.of k H) (HopfIdeal.kerOfSurjective π hπ)) := by
    rw [DiagonalizableGroup.groupLikeSpannedProperty_iff]
    exact (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv
      (HopfIdeal.kerLiftBialgEquiv π hπ).toCoalgEquiv).mpr (TauCeti.MonoidAlgebra.groupLikeSetSpan_eq_top k X)
  obtain ⟨M, _, π', hπ', hker⟩ := (DiagonalizableGroup.groupLikeSpannedProperty.quotient_comap k
    (Q := .of k B) (G := .of k H) f hJ).exists_kerOfSurjective_eq
  have hle : (HopfIdeal.kerOfSurjective π' hπ').map f.hom ≤ HopfIdeal.kerOfSurjective π hπ :=
    HopfIdeal.map_le_iff.mpr fun x hx ↦ HopfIdeal.mem_comap.mp (hker ▸ hx)
  let φ : MonoidAlgebra k M →ₐc[k] MonoidAlgebra k X :=
    ((HopfIdeal.kerLiftBialgEquiv π hπ).toBialgHom.comp
      (CommHopfAlgCat.quotientMap (HopfIdeal.kerOfSurjective π' hπ') (HopfIdeal.kerOfSurjective π hπ) f hle).hom).comp
        (HopfIdeal.kerLiftBialgEquiv π' hπ').symm.toBialgHom
  have hφ (x : B) : φ (π' x) = π (f.hom x) := by
    refine (congrArg (fun y ↦ HopfIdeal.kerLiftBialgEquiv π hπ ((CommHopfAlgCat.quotientMap _ _ f hle).hom y))
      (HopfIdeal.kerLiftBialgEquiv_symm_apply π' hπ' x)).trans ?_
    refine (congrArg (HopfIdeal.kerLiftBialgEquiv π hπ) (CommHopfAlgCat.quotientMap_mk _ _ f hle x)).trans ?_
    rw [HopfIdeal.kerLiftBialgEquiv_apply, HopfIdeal.kerLiftBialgHom_mk]
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := hπ' y
    rw [hφ] at hy
    refine (HopfIdeal.mem_kerOfSurjective (hf := hπ') ..).mp (hker ▸ HopfIdeal.mem_comap.mpr ?_)
    exact (HopfIdeal.mem_kerOfSurjective ..).mpr hy
  refine ⟨M, inferInstance, π', hπ', MonoidAlgebra.mapDomainBialgHomPreimage k φ, hker, fun a b hab ↦ ?_, ?_⟩
  · refine MonoidAlgebra.single_left_injective (R := k) one_ne_zero (hinj ?_)
    rw [← MonoidAlgebra.single_mapDomainBialgHomPreimage, hab, MonoidAlgebra.single_mapDomainBialgHomPreimage]
  · rw [MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHomPreimage]
    exact BialgHom.ext hφ

/-- The dimension of the Lie algebra of a smooth group is the dimension of the group. -/
private theorem finrank_dual_cotangentSpace_eq (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [Algebra.Smooth k H] :
    (Module.finrank k (Module.Dual k (Bialgebra.CotangentSpace k H)) : WithBot ℕ∞) = ringKrullDim H := by
  rw [← HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim.mp ‹Algebra.Smooth k H›,
    (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).finrank_eq]

omit [Algebra.FiniteType k B] [Algebra.FiniteType k H] in
/-- If the kernel of a homomorphism `f` lies in a diagonalizable subgroup, then the kernel of the differential of `f`
lies in the Lie algebra of this subgroup. -/
private theorem ker_dualCotangentMap_le_range {f : B ⟶ H} {X : Type u} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X}
    (hπ : Function.Surjective π) (hle : HopfIdeal.kerOfSurjective π hπ ≤ CommHopfAlgCat.kernelHopfIdeal f) :
    LinearMap.ker (Derivation.dualCotangentMap f.hom) ≤ LinearMap.range (Derivation.dualCotangentMap π) := by
  refine fun x hx ↦ (mem_range_dualCotangentMap_iff hπ).mpr ((HopfIdeal.mem_lieSubalgebra_iff ..).mpr fun a ha ↦ ?_)
  refine (CommHopfAlgCat.derivationComp_eq_zero_iff_vanishes_kernelHopfIdeal f _).mp ?_ a (hle ha)
  rw [← Derivation.cotangentLinearEquiv_dualCotangentMap, LinearMap.mem_ker.mp hx, map_zero]

/-- **The Lie algebra of the quotient by a subgroup of a torus.** Let `f : B → H` be the coordinate homomorphism of a
quotient map `G → Q` of affine groups of finite type over a field, with `G` smooth. Let `T` be a closed subgroup of `G`
that contains the kernel of `G → Q` and is isomorphic to a split torus with character group `X`; it is given by a
surjective homomorphism `π : H → k[X]`. Let `T'` be the image of `T` in `Q`, given by `π' : B → k[M]` and the inclusion
`q : M → X` of the character groups. If `Lie G` is the sum of `Lie T` and of the weight spaces of a set `Φ` of
nontrivial characters, then `Lie Q` is the sum of `Lie T'` and of the weight spaces of the characters in `Φ` that come
from `T'`. -/
theorem range_dualCotangentMap_sup_iSup_adjointWeightSpace_eq_top [Algebra.Smooth k H] {f : B ⟶ H}
    (hf : Function.Injective f.hom) {X : Type u} [CommGroup X] [Group.FG X] [IsMulTorsionFree X]
    {π : H →ₐc[k] MonoidAlgebra k X} (hπ : Function.Surjective π)
    (hle : HopfIdeal.kerOfSurjective π hπ ≤ CommHopfAlgCat.kernelHopfIdeal f) {Φ : Set X} (h1 : 1 ∉ Φ)
    (hΦ : LinearMap.range (Derivation.dualCotangentMap π) ⊔ ⨆ α ∈ Φ, Derivation.adjointWeightSpace π α = ⊤)
    {M : Type u} [CommGroup M] {π' : B →ₐc[k] MonoidAlgebra k M} (hπ' : Function.Surjective π') {q : M →* X}
    (hq : Function.Injective q) (hcomp : (MonoidAlgebra.mapDomainBialgHom k q).comp π' = π.comp f.hom) :
    LinearMap.range (Derivation.dualCotangentMap π') ⊔ ⨆ α ∈ q ⁻¹' Φ, Derivation.adjointWeightSpace π' α = ⊤ := by
  have : Algebra.Smooth k B := (smoothCommHopfAlgProperty_iff B).mp
    (AlgHom.smoothCommHopfAlgProperty_of_injective f.hom.toAlgHom hf)
  have : IsMulTorsionFree M := hq.isMulTorsionFree q
  have : Group.FG M := by
    have : Algebra.FiniteType k (MonoidAlgebra k M) := .of_surjective π'.toAlgHom hπ'
    exact Group.fg_iff_monoid_fg.mpr (MonoidAlgebra.fg_of_finiteType (R := k))
  have := smooth_monoidAlgebra k M
  have := smooth_monoidAlgebra k X
  -- The dimensions of the groups.
  have hdim : Module.finrank k (Module.Dual k (Bialgebra.CotangentSpace k (MonoidAlgebra k X))) +
      Module.finrank k (Module.Dual k (Bialgebra.CotangentSpace k B)) ≤
        Module.finrank k (Module.Dual k (Bialgebra.CotangentSpace k H)) +
          Module.finrank k (Module.Dual k (Bialgebra.CotangentSpace k (MonoidAlgebra k M))) := by
    let g : _root_.CommHopfAlgCat.of k (MonoidAlgebra k M) ⟶ _root_.CommHopfAlgCat.of k (MonoidAlgebra k X) :=
      _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k q)
    have hg : Function.Injective g.hom := TauCeti.MonoidAlgebra.mapDomainBialgHom_injective_of_injective k hq
    have h2 := CommHopfAlgCat.ringKrullDim_kernel_add_eq_of_injective f hf
    have h3 := CommHopfAlgCat.ringKrullDim_kernel_add_eq_of_injective g hg
    -- The kernel of `T → T'` is a closed subgroup of the kernel of `f`.
    have h4 : ringKrullDim (MonoidAlgebra k X ⧸ (CommHopfAlgCat.kernelHopfIdeal g).toIdeal) ≤
        ringKrullDim (H ⧸ (CommHopfAlgCat.kernelHopfIdeal f).toIdeal) := by
      let p : H ⟶ _root_.CommHopfAlgCat.of k (MonoidAlgebra k X) := _root_.CommHopfAlgCat.ofHom π
      have hfp : f ≫ p = _root_.CommHopfAlgCat.ofHom π' ≫ g := _root_.CommHopfAlgCat.hom_ext hcomp.symm
      have h : (CommHopfAlgCat.kernelHopfIdeal f).map p.hom ≤ CommHopfAlgCat.kernelHopfIdeal g := by
        rw [← CommHopfAlgCat.kernelHopfIdeal_comp, hfp]
        exact CommHopfAlgCat.kernelHopfIdeal_comp_le ..
      exact ringKrullDim_le_of_surjective (CommHopfAlgCat.quotientMap _ _ p h).hom.toAlgHom.toRingHom
        (CommHopfAlgCat.quotientMap_surjective _ _ p h hπ)
    have h5 := finrank_dual_cotangentSpace_eq k H
    have h6 := finrank_dual_cotangentSpace_eq k B
    have h7 := finrank_dual_cotangentSpace_eq k (MonoidAlgebra k X)
    have h8 := finrank_dual_cotangentSpace_eq k (MonoidAlgebra k M)
    have h : ringKrullDim (MonoidAlgebra k X) + ringKrullDim B ≤ ringKrullDim H + ringKrullDim (MonoidAlgebra k M) := by
      rw [← h2]
      refine (add_le_add_left (h3.symm.le.trans (add_le_add_left h4 _)) _).trans (le_of_eq ?_)
      exact add_right_comm ..
    rw [← h5, ← h6, ← h7, ← h8] at h
    exact_mod_cast h
  set df := Derivation.dualCotangentMap f.hom
  set U := ⨆ α ∈ Φ, Derivation.adjointWeightSpace π α with hU
  set U' := ⨆ α ∈ q ⁻¹' Φ, Derivation.adjointWeightSpace π' α
  -- The differential of `f` is injective on the sum of the weight spaces of the characters in `Φ`.
  have hdisj : Disjoint (Derivation.adjointWeightSpace π 1) U :=
    (iSupIndep_adjointWeightSpace π).disjoint_biSup h1
  have hinj : Function.Injective (df.domRestrict U) := LinearMap.injective_domRestrict_iff.mpr <|
    (hdisj.mono_left <| (ker_dualCotangentMap_le_range hπ hle).trans <| LinearMap.range_le_iff_comap.mpr <|
      top_unique fun z _ ↦ dualCotangentMap_mem_adjointWeightSpace_one π z).symm
  -- It maps the weight spaces of `T` to the weight spaces of the image of `T`.
  have hmap : LinearMap.range (df.domRestrict U) ≤ U' := by
    rw [LinearMap.range_domRestrict, hU]
    simp only [Submodule.map_iSup]
    refine iSup₂_le fun α hα ↦ Submodule.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    have h := f.hom.dualCotangentMap_mem_adjointWeightSpace π α hx
    rw [← hcomp, Derivation.adjointWeightSpace_mapDomainBialgHom_comp] at h
    refine (iSup₂_le fun m hm ↦ ?_ : _ ≤ U') h
    exact le_iSup₂_of_le m (show q m ∈ Φ from (show q m = α from hm) ▸ hα) le_rfl
  have hdisj' : Disjoint (LinearMap.range (Derivation.dualCotangentMap π')) U' :=
    ((iSupIndep_adjointWeightSpace π').disjoint_biSup (y := q ⁻¹' Φ)
      (show q 1 ∉ Φ from q.map_one ▸ h1)).mono_left <| LinearMap.range_le_iff_comap.mpr <|
        top_unique fun z _ ↦ dualCotangentMap_mem_adjointWeightSpace_one π' z
  -- The count of the dimensions.
  have e1 := LinearMap.finrank_range_of_inj hinj
  have e2 := Submodule.finrank_mono hmap
  have e3 := LinearMap.finrank_range_of_inj (π'.dualCotangentMap_injective_of_surjective hπ')
  have e4 := LinearMap.finrank_range_le (Derivation.dualCotangentMap π)
  have e5 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range (Derivation.dualCotangentMap π)) U
  have e6 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (Derivation.dualCotangentMap π')) U'
  rw [hΦ, finrank_top] at e5
  rw [hdisj'.eq_bot, finrank_bot] at e6
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))

end Torus

end Functoriality
