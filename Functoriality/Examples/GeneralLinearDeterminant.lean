/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.GeneralLinearBorel
public import Functoriality.Examples.GeneralLinearDual
public import Functoriality.Local.ChangeOfBorel
public import Functoriality.Local.UnramifiedCharacter
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import Functoriality.Examples.GeneralLinearModulus
import Functoriality.Examples.GeneralLinearPinnedForm
import Functoriality.Examples.GeneralLinearSatake
import Functoriality.Group.Character
import Functoriality.Local.Hyperspecial

/-!
# Satake parameters of the one-dimensional representations of `GL_n`

Let `F_v` be the completion of a global function field at a place `v`, with a uniformizer `ϖ` and `q` elements in the
residue field, and let `ω` be an unramified character of `F_vˣ`. This file computes a Satake parameter of the
one-dimensional representation `ω ∘ det` of `GL_n(F_v)`. It is a test of the normalizations in the definition of
`IsSatakeParameter`.

* `generalLinearDet F n A` is the determinant as a homomorphism on the points of `GL_n` with values in an algebra `A`:
  the value of the character `det` of the algebraic group `GL_n`. It is natural in `A`
  (`GroupLike.characterValue_mapValue`) and continuous if `A` is a topological algebra
  (`GroupLike.continuous_characterValue`).
* `isSatakeParameter_comp_generalLinearDet`: the representation `ω ∘ det` has the Satake parameter
  `ω(ϖ) diag(√q ^ (n - 1), √q ^ (n - 3), …, √q ^ (1 - n)) ⋊ Φ`.
* `isSatakeParameter_trivial_generalLinear`: so the trivial representation has the parameter with the entries
  `q ^ ((n + 1) / 2 - i)`, for `i = 1, …, n`. For `n = 2` this is `diag(q ^ (1/2), q ^ (-1/2)) ⋊ Φ`
  (`isSatakeParameter_trivial_generalLinear_two`).

*Proof.* The function `ω ∘ det` on `GL_n(F_v)` lies in the normalized principal series of the characters `χᵢ` with
`χᵢ(ϖ) = ω(ϖ) √q ^ (n + 1 - 2 i)`, because the powers of `√q` cancel the square root of the modulus character
(`comp_generalLinearDet_mem_principalSeries`). The multiples of this function form a subrepresentation, and this is
`ω ∘ det`.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv TensorProduct SemidirectProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

/-- The determinant of a point of `GL_n`: the value of the character `det` of the algebraic group `GL_n` at the point.
It is the determinant of the matrix of the point (`characterValue_determinantGroupLike`). -/
noncomputable abbrev generalLinearDet (F : Type) [Field F] (n : ℕ) (A : Type) [CommRing A] [Algebra F A] :
    Points (generalLinear F n) A →* Aˣ :=
  (GeneralLinear.determinantGroupLike F n).characterValue A

variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ} {v : Place k F}

/-- The determinant of a point of the Borel subgroup is the product of the diagonal entries. -/
theorem generalLinearDet_eq_prod (b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v)) :
    generalLinearDet F n v.Completion b = ∏ i, generalLinearBorelDiagonal n v b i := by
  refine Units.ext ?_
  rw [characterValue_determinantGroupLike, Matrix.GeneralLinearGroup.val_det_apply, ← generalLinearPoints_apply,
    Units.coe_prod]
  have h := Matrix.det_of_isUpperTriangular (UpperTriangularGroup.isUpperTriangular (generalLinearBorelPoints n v b))
  exact h.trans (Finset.prod_congr rfl fun i _ ↦ (generalLinearBorelDiagonal_apply_val b i).symm)

/-- An unramified character of `F_vˣ` is trivial on the determinants of the elements of a compact subgroup. -/
theorem IsUnramifiedCharacter.apply_generalLinearDet_eq_one {ω : v.Completionˣ →* ℂˣ} (hω : IsUnramifiedCharacter ω)
    {K : Subgroup (Points (generalLinear F n) v.Completion)}
    (hK : IsCompact (K : Set (Points (generalLinear F n) v.Completion))) {g : Points (generalLinear F n) v.Completion}
    (hg : g ∈ K) : ω (generalLinearDet F n v.Completion g) = 1 :=
  hω (K.map (generalLinearDet F n v.Completion)) (hK.image (GroupLike.continuous_characterValue _)) _ ⟨g, hg, rfl⟩

variable [IsGlobalFunctionField k F]

/-- The characters of `F_vˣ` in whose principal series the function `ω ∘ det` lies: the products of `ω` with the
unramified characters with the values `√q ^ (n + 1 - 2 i)` at the uniformizers. Here the indices `i` begin with `1`; in
the definition they begin with `0`. -/
noncomputable def generalLinearDetCharacters (n : ℕ) (ω : v.Completionˣ →* ℂˣ) (i : Fin n) : v.Completionˣ →* ℂˣ :=
  ω * unramifiedCharacter v.Completion (sqrtResidueCard v ^ ((n : ℤ) - 1 - 2 * i))

/-- For an unramified character `ω` of `F_vˣ`, the function `ω ∘ det` lies in the normalized principal series of the
characters `generalLinearDetCharacters n ω`. -/
theorem comp_generalLinearDet_mem_principalSeries {ω : v.Completionˣ →* ℂˣ} (hω : IsUnramifiedCharacter ω) :
    (fun g ↦ (ω (generalLinearDet F n v.Completion g) : ℂ)) ∈
      principalSeries (generalLinearBorel n v) (generalLinearBorelCharacter (generalLinearDetCharacters n ω)) := by
  have hK := isHyperspecial_generalLinearIntegralPoints (n := n) (v := v)
  refine ⟨Representation.mem_smoothVectors_iff_exists_openSubgroup.mpr ⟨⟨_, hK.isOpen⟩, fun u hu ↦
    Representation.mem_stabilizer.mpr (funext fun g ↦ ?_)⟩, fun b g ↦ ?_⟩
  · rw [rightTranslation_apply, map_mul, map_mul, hω.apply_generalLinearDet_eq_one hK.isCompact hu, mul_one]
  · -- the square root of the modulus character and the characters with the powers of `√q` cancel
    beta_reduce
    rw [sqrt_modularCharacter_generalLinearBorel, ← Units.val_mul, ← Units.val_mul, map_mul, map_mul,
      generalLinearDet_eq_prod, map_prod, generalLinearBorelCharacter_apply, generalLinearBorelCharacter_apply,
      ← Finset.prod_mul_distrib]
    refine congrArg (fun z : ℂˣ ↦ ((z * _ : ℂˣ) : ℂ)) (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [generalLinearDetCharacters, mul_apply, mul_left_comm, MonoidHom.coe_ofClass, MonoidHom.coe_ofClass,
      unramifiedCharacter_completion_apply, unramifiedCharacter_completion_apply, ← mul_zpow, ← zpow_add,
      show 2 * (i : ℤ) + 1 - n + (n - 1 - 2 * i) = 0 by ring, zpow_zero, one_zpow, mul_one]

/-- For an unramified character `ω` of `F_vˣ`, the one-dimensional representation `ω ∘ det` of `GL_n(F_v)` is a
constituent of the principal series of the characters `generalLinearDetCharacters n ω`. -/
theorem isConstituentOfPrincipalSeries_comp_generalLinearDet {ω : v.Completionˣ →* ℂˣ} (hω : IsUnramifiedCharacter ω) :
    IsConstituentOfPrincipalSeries (generalLinearBorelCharacter (generalLinearDetCharacters n ω))
      (Representation.ofLinearCharacter (ω.comp (generalLinearDet F n v.Completion))) := by
  let φ : (principalSeries (generalLinearBorel n v)
      (generalLinearBorelCharacter (generalLinearDetCharacters n ω))).toSubmodule :=
    ⟨_, comp_generalLinearDet_mem_principalSeries hω⟩
  have hφ (g : Points (generalLinear F n) v.Completion) : (principalSeries _ _).toRepresentation g φ =
      (ω (generalLinearDet F n v.Completion g) : ℂ) • φ :=
    Subtype.ext (funext fun x ↦ (congrArg Units.val (map_mul (ω.comp (generalLinearDet F n v.Completion)) x g)).trans
      (mul_comm _ _))
  -- the homomorphism maps `z` to `z • φ`; it is injective because `φ` has the value `1` at the unit element
  refine .of_injective (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (LinearMap.toSpanSingleton ℂ _ φ)
    fun g z ↦ ?_) fun z z' h ↦ ?_
  · rw [Representation.ofLinearCharacter_apply, LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply,
      map_smul, hφ, smul_smul, mul_comm, MonoidHom.comp_apply]
  · have h₁ : φ.1 1 = 1 := congrArg Units.val (map_one (ω.comp (generalLinearDet F n v.Completion)))
    have h₂ : z * φ.1 1 = z' * φ.1 1 := congrFun (congrArg Subtype.val h) 1
    rwa [h₁, mul_one, mul_one] at h₂

/-- **The Satake parameter of the one-dimensional representation `ω ∘ det`** of `GL_n(F_v)`, for an unramified character
`ω` of `F_vˣ`: the element `ω(ϖ) diag(√q ^ (n - 1), √q ^ (n - 3), …, √q ^ (1 - n)) ⋊ Φ`, for a uniformizer `ϖ`. -/
theorem isSatakeParameter_comp_generalLinearDet {ω : v.Completionˣ →* ℂˣ} (hω : IsUnramifiedCharacter ω)
    {Φ : GeometricFrobenius v} {ϖ : v.Completionˣ} (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) :
    IsSatakeParameter (generalLinearDualGroup F n) Φ
      (Representation.ofLinearCharacter (ω.comp (generalLinearDet F n v.Completion)))
      (generalLinearParameter (fun i ↦ ω ϖ * sqrtResidueCard v ^ ((n : ℤ) - 1 - 2 * i)) Φ.element) := by
  have hK := isHyperspecial_generalLinearIntegralPoints (n := n) (v := v)
  have h := (isConstituentOfPrincipalSeries_comp_generalLinearDet (n := n) hω).isSatakeParameter_generalLinear
    (Φ := Φ) (fun i ↦ hω.mul (isUnramifiedCharacter_unramifiedCharacter _)) ⟨_, hK, 1, one_ne_zero, fun g hg ↦ by
      rw [Representation.ofLinearCharacter_apply, MonoidHom.comp_apply,
        hω.apply_generalLinearDet_eq_one hK.isCompact hg, Units.val_one, one_mul]⟩ hϖ
  convert h using 3 with i
  rw [generalLinearDetCharacters, mul_apply, MonoidHom.coe_ofClass, unramifiedCharacter_completion_apply, hϖ, zpow_one]

/-- **The Satake parameter of the trivial representation** of `GL_n(F_v)` is the element
`diag(√q ^ (n - 1), √q ^ (n - 3), …, √q ^ (1 - n)) ⋊ Φ`: its entries are the powers `q ^ ((n + 1) / 2 - i)`, for
`i = 1, …, n`. -/
theorem isSatakeParameter_trivial_generalLinear {Φ : GeometricFrobenius v} :
    IsSatakeParameter (generalLinearDualGroup F n) Φ
      (Representation.trivial ℂ (Points (generalLinear F n) v.Completion) ℂ)
      (generalLinearParameter (fun i ↦ sqrtResidueCard v ^ ((n : ℤ) - 1 - 2 * i)) Φ.element) := by
  obtain ⟨a, ha, hϖ⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
  have h := isSatakeParameter_comp_generalLinearDet (F := F) (n := n) (ω := 1) (fun _ _ _ _ ↦ rfl) (Φ := Φ)
    (ϖ := .mk0 a ha) hϖ
  simpa only [MonoidHom.one_comp, Representation.ofLinearCharacter_one, one_apply, one_mul] using h

/-- The Satake parameter of the trivial representation of `GL₂(F_v)` is `diag(q ^ (1/2), q ^ (-1/2)) ⋊ Φ`. -/
theorem isSatakeParameter_trivial_generalLinear_two {Φ : GeometricFrobenius v} :
    IsSatakeParameter (generalLinearDualGroup F 2) Φ
      (Representation.trivial ℂ (Points (generalLinear F 2) v.Completion) ℂ)
      (generalLinearParameter ![sqrtResidueCard v, (sqrtResidueCard v)⁻¹] Φ.element) := by
  convert isSatakeParameter_trivial_generalLinear (F := F) (n := 2) (Φ := Φ) using 2
  funext i
  fin_cases i <;> simp

end Functoriality
