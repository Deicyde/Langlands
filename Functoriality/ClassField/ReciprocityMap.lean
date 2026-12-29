/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.Existence
public import Functoriality.FunctionField.IdeleTopology
public import Functoriality.Weil.Abelianization
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# The reciprocity isomorphism of a global function field

Let `F` be a global function field. The reciprocity map `reciprocityMap k F` goes from the ideles of `F` to the
abelianized Weil group. Its component at a place `v` is the inverse of the local Artin map, so a uniformizer of `F_v`
goes to a geometric Frobenius element. It induces an isomorphism of topological groups from the group
`IdeleClass k F = 𝔸ˣ/Fˣ` of idele classes to the abelianized Weil group (`reciprocityEquiv`).

*The components.*

* `reciprocityMapAt v`: the component at `v`, from `F_vˣ` to the abelianized Weil group of `F`. If an element `w` of the
  Weil group of `F_v` represents the Artin symbol of `x`, then `x` goes to the class of the restriction of `w⁻¹`, for
  every embedding of the algebraic closures (`reciprocityMapAt_apply`). So it is the inverse of the composition of the
  local Artin map and the homomorphism between the abelianized Weil groups (`reciprocityMapAt_eq_inv_map`).
* `reciprocityMap k F`: the image of an idele is the product of the images of its components over all places. In
  general infinitely many factors are not `1`, but the product converges (`hasProd_reciprocityMap`). The map is
  determined by its components (`eq_reciprocityMap`).
* `exists_geometricFrobenius_mk_eq_reciprocityMap`, `image_reciprocityMap_ofLocal_setOf_ord_eq_zero`: the uniformizers
  of `F_v` go to geometric Frobenius elements, and the image of the units of the ring of integers is the image of
  inertia.
* `degreeAbelianization_reciprocityMap`: an idele of degree `n` goes to an element of degree `-n`.

*Characters.* The composition with the reciprocity isomorphism is a bijection from the continuous homomorphisms on the
Weil group to the ones on `𝔸ˣ/Fˣ`, with values in any commutative topological group whose points are closed
(`reciprocityHomEquiv`). For values in `ℂˣ` this is the correspondence of characters `ideleCharacterEquiv` in
`Functoriality/ClassField/Existence.lean` (`ideleCharacterEquiv_apply_eq_reciprocityHomEquiv`), because the composition
of the reciprocity map with a character `c` of the Weil group is `ideleCharacter c` (`lift_reciprocityMap`). This
determines the map too, because the characters separate the points of the abelianized Weil group
(`WeilGroup.abelianization_ext`).

*The isomorphism.* The reciprocity map is trivial on `Fˣ` (`reciprocityMap_rational`), its kernel is `Fˣ`
(`ker_reciprocityMap`), and it is surjective (`surjective_reciprocityMap`) and open (`isOpenMap_reciprocityMap`).

## The proofs

*Construction.* All continuous characters `c` together embed the abelianized Weil group in a product of copies of `ℂˣ`.
The image is closed, because the degree is a proper map on the Weil group. In the component of `c` the infinite product
becomes the finite product that defines `ideleCharacter c`. So the infinite product converges, and it depends
continuously on the idele.

*Kernel.* The characters `ideleCharacter c` are trivial on `Fˣ` (`ideleCharacter_rational`), so the reciprocity map is
trivial on `Fˣ`. The characters of the ideles that are trivial on the closed subgroup `Fˣ` separate the points of
`𝔸ˣ/Fˣ`, and by the existence theorem (`exists_ideleCharacter_eq`) they are the characters `ideleCharacter c`. So the
kernel is not larger than `Fˣ`.

*Image.* There are only finitely many divisor classes of a given degree, and the unit ideles form a compact group. So
the degree is a proper map on `𝔸ˣ/Fˣ`, and the map from `𝔸ˣ/Fˣ` to the abelianized Weil group is proper, in particular
closed. If the image were not everything, then some character `c ≠ 1` of the Weil group would be trivial on it. This is
impossible, because the map `c ↦ ideleCharacter c` is injective (`ideleCharacter_injective`). This part does not need
the existence theorem.
-/

@[expose] public section

open TauCeti Topology
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-! ### The embedding of the abelianized Weil group in a product of copies of `ℂˣ` -/

namespace WeilGroup

variable (k F) in
/-- All continuous characters of the Weil group together, as a homomorphism from the abelianized Weil group to a product
of copies of `ℂˣ`. -/
private noncomputable def characterHom :
    TopologicalAbelianization (WeilGroup k F) →* ((WeilGroup k F →ₜ* ℂˣ) → ℂˣ) :=
  MonoidHom.pi fun c ↦ (TopologicalAbelianization.lift c).toMonoidHom

/-- The logarithm of the absolute value of `exp(1) ^ n` is `n`. -/
private theorem log_norm_exp_one_zpow (n : ℤ) :
    Real.log ‖((Units.mk0 (Complex.exp 1) (Complex.exp_ne_zero 1) ^ n : ℂˣ) : ℂ)‖ = n := by
  simp [Complex.norm_exp]

/-- The abelianized Weil group is a closed subgroup of the product of copies of `ℂˣ`. In fact the embedding is a proper
map, because the degree is one, and the degree is the logarithm of the absolute value of one of the characters. -/
private theorem isClosedEmbedding_characterHom : IsClosedEmbedding (characterHom k F) := by
  have hc : Continuous (characterHom k F) := continuous_pi fun c ↦ map_continuous (TopologicalAbelianization.lift c)
  let c₀ := degreeCharacter k F (.mk0 (Complex.exp 1) (Complex.exp_ne_zero 1))
  let g (y : (WeilGroup k F →ₜ* ℂˣ) → ℂˣ) : ℝ := Real.log ‖(y c₀ : ℂ)‖
  have hg : Continuous g := ((Units.continuous_val.comp (continuous_apply c₀)).norm).log fun y ↦ by simp
  have h : g ∘ characterHom k F = (Int.cast : ℤ → ℝ) ∘ Multiplicative.toAdd ∘ degreeAbelianization k F := by
    ext x
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    change Real.log ‖((TopologicalAbelianization.lift c₀ w : ℂˣ) : ℂ)‖ = ((degreeAbelianization k F w).toAdd : ℝ)
    rw [TopologicalAbelianization.lift_mk, degreeAbelianization_mk]
    exact log_norm_exp_one_zpow _
  have hp : IsProperMap (characterHom k F) := isProperMap_of_comp_of_t2 hc hg <|
    h ▸ Int.isClosedEmbedding_coe_real.isProperMap.comp
      ((Homeomorph.refl ℤ).isClosedEmbedding.isProperMap.comp (isProperMap_degreeAbelianization k F))
  exact .of_continuous_injective_isClosedMap hc (fun x y h ↦ abelianization_ext (congrFun h)) hp.isClosedMap

end WeilGroup

/-! ### The reciprocity map -/

/-- The **component at `v`** of the reciprocity map: the inverse of the local Artin map, from `F_vˣ` to the abelianized
Weil group of `F`. The definition uses some embedding of the algebraic closure of `F` in the one of `F_v`; by
`reciprocityMapAt_apply` every embedding gives the same map. -/
noncomputable def reciprocityMapAt (v : Place k F) : v.Completionˣ →ₜ* TopologicalAbelianization (WeilGroup k F) :=
  (ContinuousMonoidHom.comp
    ⟨TopologicalAbelianization.map (weilRestriction (v := v) IsAlgClosed.lift).toMonoidHom
        (map_continuous (weilRestriction (v := v) IsAlgClosed.lift)),
      TopologicalAbelianization.continuous_map _ _⟩
    ⟨ClassFieldTheory.weilArtinMap v.Completion, ClassFieldTheory.continuous_weilArtinMap v.Completion⟩)⁻¹

/-- The composition of the component at `v` with a character `c` of the Weil group is `ideleCharacterAt v c`. -/
@[simp]
theorem lift_reciprocityMapAt (c : WeilGroup k F →ₜ* ℂˣ) {v : Place k F} (x : v.Completionˣ) :
    TopologicalAbelianization.lift c (reciprocityMapAt v x) = ideleCharacterAt v c x := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (ClassFieldTheory.weilArtinMap v.Completion x)
  rw [ideleCharacterAt_apply c IsAlgClosed.lift hw]
  simp [reciprocityMapAt, ← hw]

/-- If an element `w` of the Weil group of `F_v` represents the Artin symbol of `x`, then the component at `v` of the
reciprocity map sends `x` to the class of the restriction of `w⁻¹`, for every embedding `i`. -/
theorem reciprocityMapAt_apply {v : Place k F} (i : PlaceEmbedding v) {x : v.Completionˣ}
    {w : ClassFieldTheory.WeilGroup v.Completion}
    (hw : (w : TopologicalAbelianization (ClassFieldTheory.WeilGroup v.Completion)) =
      ClassFieldTheory.weilArtinMap v.Completion x) :
    reciprocityMapAt v x = ((weilRestriction i w)⁻¹ : WeilGroup k F) :=
  WeilGroup.abelianization_ext fun c ↦ by
    rw [lift_reciprocityMapAt, ideleCharacterAt_apply c i hw, TopologicalAbelianization.lift_mk, map_inv]

/-- For every embedding `i` of the algebraic closures, the component at `v` of the reciprocity map is the inverse of the
composition of the local Artin map and the homomorphism between the abelianized Weil groups that belongs to `i`. -/
theorem reciprocityMapAt_eq_inv_map {v : Place k F} (i : PlaceEmbedding v) (x : v.Completionˣ) :
    reciprocityMapAt v x = (TopologicalAbelianization.map (weilRestriction i).toMonoidHom
      (map_continuous (weilRestriction i)) (ClassFieldTheory.weilArtinMap v.Completion x))⁻¹ := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (ClassFieldTheory.weilArtinMap v.Completion x)
  rw [reciprocityMapAt_apply i hw, ← hw, TopologicalAbelianization.map_mk]
  rfl

/-- The characters of the Weil group turn the infinite product of the images of the components of an idele into finite
products. -/
private theorem hasProd_characterHom_reciprocityMapAt (x : Idele k F) :
    HasProd (WeilGroup.characterHom k F ∘ fun v ↦ reciprocityMapAt v (Idele.toLocal v x))
      fun c ↦ ideleCharacter c x := by
  refine Pi.hasProd.2 fun c ↦ ?_
  have h := hasFiniteMulSupport_ideleCharacterAt c x
  have h' : (fun v ↦ WeilGroup.characterHom k F (reciprocityMapAt v (Idele.toLocal v x)) c) =
      fun v ↦ ideleCharacterAt v c (Idele.toLocal v x) := funext fun v ↦ lift_reciprocityMapAt c _
  rw [ideleCharacter_apply, ← tprod_eq_finprod (L := .unconditional _) h]
  exact h' ▸ (multipliable_of_hasFiniteMulSupport h).hasProd

/-- The values of the characters at the infinite product. -/
private theorem characterHom_tprod_reciprocityMapAt (x : Idele k F) :
    WeilGroup.characterHom k F (∏' v, reciprocityMapAt v (Idele.toLocal v x)) = fun c ↦ ideleCharacter c x :=
  (WeilGroup.isClosedEmbedding_characterHom.map_tprod _).trans (hasProd_characterHom_reciprocityMapAt x).tprod_eq

variable (k F) in
/-- **The reciprocity map** from the ideles to the abelianized Weil group, in the geometric normalization: the product
of the images of the components `x_v` of an idele `x` under the inverses of the local Artin maps. The product converges
(`hasProd_reciprocityMap`). -/
noncomputable def reciprocityMap : Idele k F →ₜ* TopologicalAbelianization (WeilGroup k F) where
  toFun x := ∏' v, reciprocityMapAt v (Idele.toLocal v x)
  map_one' := by simp
  map_mul' x y := by
    refine WeilGroup.isClosedEmbedding_characterHom.injective ?_
    refine (characterHom_tprod_reciprocityMapAt (x * y)).trans ?_
    rw [map_mul, characterHom_tprod_reciprocityMapAt x, characterHom_tprod_reciprocityMapAt y]
    exact funext fun c ↦ map_mul (ideleCharacter c) x y
  continuous_toFun := by
    refine WeilGroup.isClosedEmbedding_characterHom.continuous_iff.2 ?_
    simp only [Function.comp_def, characterHom_tprod_reciprocityMapAt]
    exact continuous_pi fun c ↦ map_continuous (ideleCharacter c)

/-- The composition of the reciprocity map with a character `c` of the Weil group is the character of the ideles that
belongs to `c`. -/
@[simp]
theorem lift_reciprocityMap (c : WeilGroup k F →ₜ* ℂˣ) (x : Idele k F) :
    TopologicalAbelianization.lift c (reciprocityMap k F x) = ideleCharacter c x :=
  congrFun (characterHom_tprod_reciprocityMapAt x) c

/-- **The infinite product**: the image of an idele `x` is the product of the images of its components. -/
theorem hasProd_reciprocityMap (x : Idele k F) :
    HasProd (fun v ↦ reciprocityMapAt v (Idele.toLocal v x)) (reciprocityMap k F x) :=
  (WeilGroup.isClosedEmbedding_characterHom.isInducing.hasProd_iff _ _).1 <| by
    rw [show WeilGroup.characterHom k F (reciprocityMap k F x) = _ from characterHom_tprod_reciprocityMapAt x]
    exact hasProd_characterHom_reciprocityMapAt x

/-- At an idele that is concentrated at the place `v` the reciprocity map is its component at `v`. -/
@[simp]
theorem reciprocityMap_ofLocal (v : Place k F) (x : v.Completionˣ) :
    reciprocityMap k F (Idele.ofLocal v x) = reciprocityMapAt v x :=
  WeilGroup.abelianization_ext fun c ↦ by rw [lift_reciprocityMap, ideleCharacter_ofLocal, lift_reciprocityMapAt]

/-- **Local compatibility**: at the place `v` the reciprocity map is the inverse of the local Artin map. If an element
`w` of the Weil group of `F_v` represents the Artin symbol of `x`, then `x` goes to the class of the restriction of
`w⁻¹`. -/
theorem reciprocityMap_ofLocal_of_mk_eq_weilArtinMap {v : Place k F} (i : PlaceEmbedding v) {x : v.Completionˣ}
    {w : ClassFieldTheory.WeilGroup v.Completion}
    (hw : (w : TopologicalAbelianization (ClassFieldTheory.WeilGroup v.Completion)) =
      ClassFieldTheory.weilArtinMap v.Completion x) :
    reciprocityMap k F (Idele.ofLocal v x) = ((weilRestriction i w)⁻¹ : WeilGroup k F) :=
  (reciprocityMap_ofLocal v x).trans (reciprocityMapAt_apply i hw)

/-- The character of the ideles that belongs to `c` is the composition of `c` with the reciprocity map. -/
theorem ideleCharacter_eq_of_mk_eq_reciprocityMap (c : WeilGroup k F →ₜ* ℂˣ) {x : Idele k F} {w : WeilGroup k F}
    (hw : (w : TopologicalAbelianization (WeilGroup k F)) = reciprocityMap k F x) : ideleCharacter c x = c w := by
  rw [← lift_reciprocityMap, ← hw, TopologicalAbelianization.lift_mk]

/-- The reciprocity map changes the sign of the degree, because a uniformizer goes to a geometric Frobenius element, and
the degree on the Weil group is positive at arithmetic ones. -/
@[simp]
theorem degreeAbelianization_reciprocityMap (x : Idele k F) :
    WeilGroup.degreeAbelianization k F (reciprocityMap k F x) = (Idele.degree x)⁻¹ := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (reciprocityMap k F x)
  have h := ideleCharacter_eq_of_mk_eq_reciprocityMap
    (WeilGroup.degreeCharacter k F (.mk0 (Complex.exp 1) (Complex.exp_ne_zero 1))) hw
  rw [ideleCharacter_degreeCharacter, WeilGroup.degreeCharacter_apply] at h
  have h' := congrArg (fun z : ℂˣ ↦ Real.log ‖(z : ℂ)‖) h
  simp only [WeilGroup.log_norm_exp_one_zpow, Int.cast_inj] at h'
  rw [← hw, WeilGroup.degreeAbelianization_mk]
  exact Multiplicative.toAdd.injective h'.symm

/-- **Frobenius elements**: a uniformizer of `F_v` goes to the class of a geometric Frobenius element at `v`, for every
embedding `i` of the algebraic closures. -/
theorem exists_geometricFrobenius_mk_eq_reciprocityMap {v : Place k F} (i : PlaceEmbedding v) {ϖ : v.Completionˣ}
    (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) : ∃ Φ : GeometricFrobenius v, Φ.embedding = i ∧
      (Φ.element : TopologicalAbelianization (WeilGroup k F)) = reciprocityMap k F (Idele.ofLocal v ϖ) := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (ClassFieldTheory.weilArtinMap v.Completion ϖ)
  refine ⟨⟨i, w⁻¹, ?_, (weilRestriction i w)⁻¹, isWeilRestriction_iff.2 (map_inv _ _)⟩, rfl,
    (reciprocityMap_ofLocal_of_mk_eq_weilArtinMap i hw).symm⟩
  rw [map_inv, weilDegree_of_mk_eq_weilArtinMap hw, hϖ, ofAdd_neg]

/-- **Inertia**: the reciprocity map sends the units of the ring of integers of `F_v` onto the image of inertia at `v`
in the abelianized Weil group. -/
theorem image_reciprocityMap_ofLocal_setOf_ord_eq_zero (v : Place k F) :
    (fun x ↦ reciprocityMap k F (Idele.ofLocal v x)) '' {x | v.completionPlace.ord (x : v.Completion) = 0} =
      QuotientGroup.mk '' {w : WeilGroup k F | IsInertiaElement v w} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (ClassFieldTheory.weilArtinMap v.Completion x)
    refine ⟨_, ⟨IsAlgClosed.lift, w⁻¹, ?_, isWeilRestriction_iff.2 (map_inv _ _)⟩,
      (reciprocityMap_ofLocal_of_mk_eq_weilArtinMap IsAlgClosed.lift hw).symm⟩
    rw [map_inv, weilDegree_of_mk_eq_weilArtinMap hw, hx, ofAdd_zero, inv_one]
  · rintro ⟨_, ⟨i, w, hw, h⟩, rfl⟩
    obtain ⟨x, hx⟩ := ClassFieldTheory.surjective_weilArtinMap v.Completion
      ((w⁻¹ : ClassFieldTheory.WeilGroup v.Completion) : TopologicalAbelianization _)
    refine ⟨x, ?_, ?_⟩
    · simpa [hw] using (weilDegree_of_mk_eq_weilArtinMap hx.symm).symm
    · exact (reciprocityMap_ofLocal_of_mk_eq_weilArtinMap i hx.symm).trans
        (by rw [map_inv, inv_inv, isWeilRestriction_iff.1 h])

/-- **Uniqueness**: a continuous homomorphism with the same components at all places is the reciprocity map. -/
theorem eq_reciprocityMap {φ : Idele k F →ₜ* TopologicalAbelianization (WeilGroup k F)}
    (h : ∀ (v : Place k F) (x : v.Completionˣ), φ (Idele.ofLocal v x) = reciprocityMapAt v x) :
    φ = reciprocityMap k F := by
  have hN : IsClosed (((φ : Idele k F →* TopologicalAbelianization (WeilGroup k F)).eqLocus (reciprocityMap k F)) :
      Set (Idele k F)) := isClosed_eq (map_continuous φ) (map_continuous (reciprocityMap k F))
  exact ContinuousMonoidHom.ext fun x ↦ Idele.mem_of_forall_ofLocal_toLocal_mem hN fun v ↦
    (h v _).trans (reciprocityMap_ofLocal v _).symm

/-! ### The reciprocity isomorphism -/

/-- **The reciprocity law**: the reciprocity map is trivial on `Fˣ`. -/
@[simp]
theorem reciprocityMap_rational (a : Fˣ) : reciprocityMap k F (Idele.rational k a) = 1 :=
  WeilGroup.abelianization_ext fun c ↦ by rw [lift_reciprocityMap, ideleCharacter_rational, map_one]

/-- The kernel of the reciprocity map is `Fˣ`. -/
theorem reciprocityMap_eq_one_iff {x : Idele k F} : reciprocityMap k F x = 1 ↔ ∃ a : Fˣ, Idele.rational k a = x := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ reciprocityMap_rational a⟩
  -- otherwise some character of the ideles is trivial on `Fˣ` but not at `x`
  by_contra hx
  obtain ⟨χ, hχ, hne⟩ := exists_continuousMonoidHom_apply_ne_one (Idele.isClosed_range_rational k F)
    ((commutator_eq_bot (Idele k F)).trans_le bot_le) (g := x) hx
  -- it belongs to a character of the Weil group
  obtain ⟨c, rfl⟩ := exists_ideleCharacter_eq (χ := χ) fun a ↦ hχ _ ⟨a, rfl⟩
  exact hne (by rw [← lift_reciprocityMap, h, map_one])

variable (k F) in
/-- The kernel of the reciprocity map is the group `Fˣ`, as an equality of subgroups. -/
theorem ker_reciprocityMap : (reciprocityMap k F : Idele k F →* TopologicalAbelianization (WeilGroup k F)).ker =
    (Idele.rational k : Fˣ →* Idele k F).range :=
  Subgroup.ext fun _ ↦ reciprocityMap_eq_one_iff

variable (k F) in
/-- The reciprocity map on the group of idele classes. -/
private noncomputable def reciprocityClassMap : IdeleClass k F →* TopologicalAbelianization (WeilGroup k F) :=
  QuotientGroup.lift _ (reciprocityMap k F).toMonoidHom <| by
    rintro _ ⟨a, rfl⟩
    exact reciprocityMap_rational a

/-- The reciprocity map on the group of idele classes is continuous. -/
private theorem continuous_reciprocityClassMap : Continuous (reciprocityClassMap k F) :=
  continuous_quot_lift _ (map_continuous (reciprocityMap k F))

/-- The reciprocity map on the group of idele classes is closed. In fact it is a proper map, because the degree is a
proper map on the group of idele classes. -/
private theorem isClosedMap_reciprocityClassMap : IsClosedMap (reciprocityClassMap k F) := by
  have hc := map_continuous (WeilGroup.degreeAbelianization k F)
  have hd := hc.comp continuous_reciprocityClassMap
  refine (isProperMap_of_comp_of_t2 continuous_reciprocityClassMap hc <|
    isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨hd, fun _ _ ↦ isClosed_discrete _, fun n ↦ ?_⟩).isClosedMap
  -- the idele classes of a given degree form a closed subset of the image of a compact set
  obtain ⟨K, hK, h⟩ := Idele.exists_isCompact_forall_exists_mul_rational (k := k) (F := F) n⁻¹
  refine (hK.image QuotientGroup.continuous_mk).of_isClosed_subset ((isClosed_discrete {n}).preimage hd) fun q hq ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨y, hy, a, rfl⟩ := h x (inv_eq_iff_eq_inv.1 ((degreeAbelianization_reciprocityMap x).symm.trans hq))
  exact ⟨y, hy, by simp⟩

/-- The reciprocity map is surjective. -/
theorem surjective_reciprocityMap : Function.Surjective (reciprocityMap k F) := by
  let R := (reciprocityMap k F : Idele k F →* TopologicalAbelianization (WeilGroup k F)).range
  have hR : IsClosed (R : Set (TopologicalAbelianization (WeilGroup k F))) := by
    rw [show (R : Set _) = Set.range (reciprocityClassMap k F) from
      QuotientGroup.mk_surjective.range_comp (reciprocityClassMap k F)]
    exact isClosedMap_reciprocityClassMap.isClosed_range
  intro y
  -- otherwise some character `c` of the Weil group is trivial on the image but not at `y`
  by_contra hy
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨c, hc, hne⟩ := exists_continuousMonoidHom_apply_ne_one (g := w)
    (N := R.comap (QuotientGroup.mk' (commutator (WeilGroup k F)).topologicalClosure))
    (hR.preimage QuotientGroup.continuous_mk)
    ((Subgroup.le_topologicalClosure _).trans <| (QuotientGroup.ker_mk' _).ge.trans (MonoidHom.ker_le_comap _ _)) hy
  -- so `c` belongs to the trivial character of the ideles, and this contradicts the injectivity
  have h : ideleCharacter c = ideleCharacter 1 := ContinuousMonoidHom.ext fun x ↦ by
    obtain ⟨w', hw'⟩ := QuotientGroup.mk_surjective (reciprocityMap k F x)
    rw [ideleCharacter_eq_of_mk_eq_reciprocityMap c hw', map_one]
    exact hc w' ⟨x, hw'.symm⟩
  exact hne (by rw [ideleCharacter_injective h]; rfl)

/-- The reciprocity map is open. -/
theorem isOpenMap_reciprocityMap : IsOpenMap (reciprocityMap k F) := by
  -- it is a quotient map, as the composition of two quotient maps
  let f : Idele k F →* TopologicalAbelianization (WeilGroup k F) := reciprocityMap k F
  have hs : Function.Surjective (reciprocityClassMap k F) := .of_comp (g := QuotientGroup.mk) surjective_reciprocityMap
  have hf : IsQuotientMap f := (isClosedMap_reciprocityClassMap.isQuotientMap continuous_reciprocityClassMap hs).comp
    (QuotientGroup.isQuotientMap_mk _)
  exact (MonoidHom.isOpenQuotientMap_of_isQuotientMap hf).isOpenMap

variable (k F) in
/-- **The reciprocity isomorphism of global class field theory**: the group of idele classes is isomorphic to the
abelianized Weil group, as a topological group. The class of an idele goes to its image under the reciprocity map
(`reciprocityEquiv_mk`). The normalization is geometric: the class of a uniformizer of `F_v` goes to the class of a
geometric Frobenius element at `v` (`exists_geometricFrobenius_mk_eq_reciprocityMap`). -/
noncomputable def reciprocityEquiv : IdeleClass k F ≃ₜ* TopologicalAbelianization (WeilGroup k F) :=
  (Subgroup.quotientContinuousMulEquivOfEq (ker_reciprocityMap k F).symm).trans <|
    .quotientKerEquivOfSurjective (reciprocityMap k F : Idele k F →* TopologicalAbelianization (WeilGroup k F))
      (isOpenMap_reciprocityMap.isStrictMap (map_continuous (reciprocityMap k F))) surjective_reciprocityMap

/-- The class of an idele goes to its image under the reciprocity map. -/
@[simp]
theorem reciprocityEquiv_mk (x : Idele k F) : reciprocityEquiv k F (QuotientGroup.mk x) = reciprocityMap k F x := by
  simp [reciprocityEquiv]

/-- The inverse of the reciprocity isomorphism sends the image of an idele to the class of the idele. -/
@[simp]
theorem reciprocityEquiv_symm_reciprocityMap (x : Idele k F) :
    (reciprocityEquiv k F).symm (reciprocityMap k F x) = QuotientGroup.mk x := by
  rw [← reciprocityEquiv_mk, ContinuousMulEquiv.symm_apply_apply]

/-! ### The correspondence of characters -/

section Coefficients

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T1Space A]

variable (k F A) in
/-- **The correspondence of characters with values in any group**: let `A` be a commutative topological group whose
points are closed. Then the composition with the reciprocity isomorphism is a bijection from the continuous
homomorphisms of the Weil group to `A` to the ones of the group of idele classes to `A`. -/
noncomputable def reciprocityHomEquiv : (WeilGroup k F →ₜ* A) ≃* (IdeleClass k F →ₜ* A) where
  toFun c := (TopologicalAbelianization.lift c).comp (reciprocityEquiv k F).toContinuousMonoidHom
  invFun χ := TopologicalAbelianization.lift.symm (χ.comp (reciprocityEquiv k F).symm.toContinuousMonoidHom)
  left_inv c := ContinuousMonoidHom.ext fun w ↦ by simp
  right_inv χ := ContinuousMonoidHom.ext fun x ↦ by simp [-TopologicalAbelianization.lift_symm_apply]
  map_mul' c c' := ContinuousMonoidHom.ext fun x ↦ by
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (reciprocityEquiv k F x)
    simp [← hw]

/-- The correspondence of characters is the composition with the reciprocity isomorphism. -/
@[simp]
theorem reciprocityHomEquiv_apply (c : WeilGroup k F →ₜ* A) (x : IdeleClass k F) :
    reciprocityHomEquiv k F A c x = TopologicalAbelianization.lift c (reciprocityEquiv k F x) := rfl

/-- The inverse of the correspondence of characters is the composition with the inverse of the reciprocity
isomorphism. -/
@[simp]
theorem reciprocityHomEquiv_symm_apply (χ : IdeleClass k F →ₜ* A) (w : WeilGroup k F) :
    (reciprocityHomEquiv k F A).symm χ w = χ ((reciprocityEquiv k F).symm w) := by
  simp [reciprocityHomEquiv]

end Coefficients

/-- **The correspondence of characters comes from the reciprocity isomorphism**: for characters with values in `ℂˣ` the
bijection `ideleCharacterEquiv` is the composition with the reciprocity isomorphism. -/
theorem ideleCharacterEquiv_apply_eq_reciprocityHomEquiv (c : WeilGroup k F →ₜ* ℂˣ) (x : Idele k F) :
    (ideleCharacterEquiv k F c : Idele k F →ₜ* ℂˣ) x = reciprocityHomEquiv k F ℂˣ c (QuotientGroup.mk x) := by
  simp

end Functoriality
