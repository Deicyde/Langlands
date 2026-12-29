/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CharacterFormula
import TauCeti.FieldTheory.Galois.Abelian.Maximal
import TauCeti.FieldTheory.Galois.OpenSubgroup
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Cyclic

/-!
# The Brauer class of a character and an element

Let `K` be a field, `χ` a character of its absolute Galois group with values in `ℚ/ℤ` and an open kernel, and `a ∈ Kˣ`.
The cup product `a ∪ δχ` is an element of the Brauer group of `K`. Up to the sign, which depends on conventions, it is
the class of the cyclic algebra of `χ` and `a`. Our sign is the one of `invMap_cupClass`.

* `GaloisCharacter K`: the characters of the absolute Galois group with values in `ℚ/ℤ`.
* `cupClass χ hχ a`: the class `a ∪ δχ`.
* `GaloisCharacter.restrict`: the restriction of a character to an extension of `K`.
* `brBaseChange_cupClass`: the class is compatible with extensions of the field.
* `invMap_cupClass`: over a local field, the invariant of `a ∪ δχ` is the value of `χ` at the Artin symbol of `a`. The
  Artin map is normalized arithmetically: a uniformizer goes to an arithmetic Frobenius element.
* `GaloisCharacter.field`: the extension of `K` that belongs to `χ`, the fixed field of the kernel. It is a finite
  Galois extension (`GaloisCharacter.finiteDimensional_field`, `GaloisCharacter.isGalois_field`), and its degree is the
  number of values of `χ` (`GaloisCharacter.finrank_field`).
* `cupClass_eq_zero_iff`: the class `a ∪ δχ` vanishes exactly if `a` is a norm from this extension.
* `exists_cupClass_eq_iff`: the classes `a ∪ δχ` are the Brauer classes that vanish over this extension.

TauCeti has the last two statements for a character of the Galois group of an extension of degree `n` that takes the
value `1 / n`. The character `χ` comes from such a character of the Galois group of `χ.field`, because `ℚ/ℤ` has only
one subgroup with `n` elements.
-/

@[expose] public section

open TauCeti TauCeti.ClassFieldTheory ContCohomology

namespace Functoriality

/-- The characters of the absolute Galois group of `K` with values in `ℚ/ℤ`. -/
abbrev GaloisCharacter (K : Type) [Field K] : Type := Additive (AbsoluteGaloisGroup K) →+ AddCircle (1 : ℚ)

variable {K : Type} [Field K]

/-- The **Brauer class `a ∪ δχ`** of a character `χ` with an open kernel and an element `a ∈ Kˣ`. -/
noncomputable def cupClass (χ : GaloisCharacter K) (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K))))
    (a : Kˣ) : Br K :=
  unitsRepH2Equiv K (characterCarryCocycle χ hχ (baseUnitsEquivInvariants K (.ofMul a)) :
    H2 (AbsoluteGaloisGroup K) (UnitsCoeff K))

section Restrict

variable {L : Type} [Field L] [Algebra K L] (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

/-- The **restriction** of a character to an extension `L` of `K`, along an embedding of separable closures. -/
noncomputable def GaloisCharacter.restrict (χ : GaloisCharacter K) : GaloisCharacter L :=
  χ.comp (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).toAdditive

/-- The value of the restriction at `σ` is the value of `χ` at the restriction of `σ`. -/
@[simp]
theorem GaloisCharacter.restrict_apply (χ : GaloisCharacter K) (σ : AbsoluteGaloisGroup L) :
    χ.restrict τ (.ofMul σ) = χ (.ofMul (absoluteGaloisGroupMap τ σ)) := rfl

/-- The restriction of a character with an open kernel has an open kernel. -/
theorem GaloisCharacter.isOpen_ker_restrict {χ : GaloisCharacter K}
    (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K)))) :
    IsOpen ((χ.restrict τ).ker : Set (Additive (AbsoluteGaloisGroup L))) := by
  rw [GaloisCharacter.restrict, ← AddMonoidHom.comap_ker, AddSubgroup.coe_comap]
  exact hχ.preimage (continuous_ofMul.comp ((absoluteGaloisGroupMap τ).continuous.comp continuous_toMul))

/-- The class `a ∪ δχ` is compatible with extensions of the field. -/
theorem brBaseChange_cupClass (χ : GaloisCharacter K) (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K))))
    (a : Kˣ) : brBaseChange K L (cupClass χ hχ a) =
      cupClass (χ.restrict τ) (GaloisCharacter.isOpen_ker_restrict τ hχ) (Units.map (algebraMap K L) a) :=
  brBaseChange_characterCarryCocycle K L τ χ hχ a

end Restrict

/-- Over a local field, the invariant of `a ∪ δχ` is the value of `χ` at the Artin symbol of `a`. -/
theorem invMap_cupClass [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] (χ : GaloisCharacter K)
    (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K)))) (a : Kˣ) {σ : Field.absoluteGaloisGroup K}
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K a) :
    invMap K (cupClass χ hχ a) = χ (.ofMul (absoluteGaloisGroupRestrictEquiv K σ)) :=
  invMap_characterCarryCocycle_of_mk_eq_artinMap χ hχ a σ hσ

/-- The **extension of `K` that belongs to the character** `χ`: the field fixed by the kernel of `χ`. -/
noncomputable def GaloisCharacter.field (χ : GaloisCharacter K) : IntermediateField K (SeparableClosure K) :=
  IntermediateField.fixedField (AddSubgroup.toSubgroup' χ.ker : Subgroup (AbsoluteGaloisGroup K))

/-- The extension that belongs to `χ` is Galois. -/
instance GaloisCharacter.isGalois_field (χ : GaloisCharacter K) : IsGalois K χ.field :=
  (IntermediateField.isAbelianGalois_fixedField_ker (AddMonoidHom.toMultiplicativeRight χ)).toIsGalois

variable {χ : GaloisCharacter K} (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K))))

include hχ

/-- If the kernel of `χ` is open, then the extension that belongs to `χ` is finite. -/
theorem GaloisCharacter.finiteDimensional_field : FiniteDimensional K χ.field :=
  IntermediateField.finiteDimensional_fixedField_of_isOpen (hχ.preimage continuous_ofMul)

/-- If the kernel of `χ` is open, then the degree of the extension that belongs to `χ` is the number of values of
`χ`. -/
theorem GaloisCharacter.finrank_field : Module.finrank K χ.field = Nat.card χ.range :=
  IntermediateField.finrank_fixedField_ker_of_isOpen (ψ := AddMonoidHom.toMultiplicativeRight χ)
    (hχ.preimage continuous_ofMul)

/-- The character `χ` comes from a character `ψ` of the Galois group of the extension that belongs to `χ`. The value
`1 / n` occurs among the values of `ψ`, where `n` is the degree of this extension. -/
private theorem GaloisCharacter.exists_cupClass_eq_unitsRepH2Equiv [FiniteDimensional K χ.field] :
    ∃ (ψ : Additive Gal(χ.field/K) →+ AddCircle (1 : ℚ)) (g : Gal(χ.field/K)),
      ψ (.ofMul g) = ((1 / Module.finrank K χ.field : ℚ) : AddCircle (1 : ℚ)) ∧ ∀ a : Kˣ, cupClass χ hχ a =
        unitsRepH2Equiv K (characterCarryCocycle
          (ψ.comp (AlgEquiv.restrictNormalHom (K₁ := SeparableClosure K) χ.field).toAdditive)
            (χ.field.isOpen_ker_comp_restrictNormalHom ψ) (baseUnitsEquivInvariants K (.ofMul a))) := by
  let r : AbsoluteGaloisGroup K →* Gal(χ.field/K) := AlgEquiv.restrictNormalHom χ.field
  have hr : r.ker = AddSubgroup.toSubgroup' χ.ker := χ.field.restrictNormalHom_ker.trans
    (IntermediateField.fixingSubgroup_fixedField_of_isOpen (hχ.preimage continuous_ofMul))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Additive Gal(χ.field/K) →+ AddCircle (1 : ℚ), ψ.comp r.toAdditive = χ :=
    ⟨_, r.toAdditive.liftOfRightInverse_comp _
      (Function.rightInverse_surjInv (AlgEquiv.restrictNormalHom_surjective _)) ⟨χ, hr.le⟩⟩
  -- the values of `χ` form the subgroup of `ℚ/ℤ` with `n` elements
  obtain ⟨σ, hσ⟩ : ((1 / Module.finrank K χ.field : ℚ) : AddCircle (1 : ℚ)) ∈ χ.range := by
    rw [AddCircle.eq_torsionBy_of_natCard_eq 1 (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
      (GaloisCharacter.finrank_field hχ).symm]
    exact AddCircle.coe_period_div_mem_torsionBy 1
  refine ⟨ψ, r σ.toMul, (DFunLike.congr_fun hψ σ).trans hσ, fun a ↦ ?_⟩
  simp only [show ψ.comp (AlgEquiv.restrictNormalHom χ.field).toAdditive = χ from hψ]
  rfl

omit hχ

/-- **The norm criterion**: the class `a ∪ δχ` vanishes exactly if `a` is a norm from the extension that belongs to
`χ`. -/
theorem cupClass_eq_zero_iff (χ : GaloisCharacter K) (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K))))
    (a : Kˣ) : cupClass χ hχ a = 0 ↔ ∃ y : χ.field, Algebra.norm K y = a := by
  have := GaloisCharacter.finiteDimensional_field hχ
  obtain ⟨ψ, g, hg, h⟩ := GaloisCharacter.exists_cupClass_eq_unitsRepH2Equiv hχ
  rw [h, unitsRepH2Equiv_characterCarryCocycle_eq_zero_iff χ.field hg]
  exact ⟨fun h ↦ (mem_normGroup_iff.1 h).elim fun y hy ↦ ⟨y, hy⟩, fun ⟨_, hy⟩ ↦ mem_normGroup_of_norm_eq hy⟩

/-- A Brauer class has the form `a ∪ δχ` for some `a ∈ Kˣ` exactly if it vanishes over the extension that belongs
to `χ`. -/
theorem exists_cupClass_eq_iff (χ : GaloisCharacter K) (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K))))
    {x : Br K} : (∃ a : Kˣ, cupClass χ hχ a = x) ↔ brBaseChange K χ.field x = 0 := by
  have := GaloisCharacter.finiteDimensional_field hχ
  obtain ⟨ψ, g, hg, h⟩ := GaloisCharacter.exists_cupClass_eq_unitsRepH2Equiv hχ
  rw [← mem_range_relBrInfl_iff_brBaseChange_eq_zero K χ.field χ.field.val x]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, (relBrInfl_cyclicClass χ.field (AddCircle.forall_mem_zpowers_of_apply_ofMul_eq_coe_period_div (1 : ℚ)
      (IsGalois.card_aut_eq_finrank K χ.field).le hg) hg a).trans (h a).symm⟩
  · rintro ⟨y, rfl⟩
    exact (exists_characterCarryCocycle_eq_relBrInfl χ.field hg y).imp fun a ha ↦ (h a).trans ha

end Functoriality
