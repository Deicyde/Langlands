/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CharacterFormula
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Cyclic
import TauCeti.FieldTheory.Galois.Abelian.Maximal
import TauCeti.FieldTheory.Galois.OpenSubgroup

/-!
# The Brauer class of a character and an element

Let `K` be a field, `χ` a character of its absolute Galois group with values in `ℚ/ℤ` and an open kernel, and `a ∈ Kˣ`.
The cup product `a ∪ δχ` is an element of the Brauer group of `K`. It is the class of the cyclic algebra of `χ` and `a`.

* `GaloisCharacter K`: the characters of the absolute Galois group with values in `ℚ/ℤ`.
* `cupClass χ hχ a`: the class `a ∪ δχ`.
* `GaloisCharacter.restrict`: the restriction of a character to an extension of `K`.
* `brBaseChange_cupClass`: the class is compatible with extensions of the field.
* `invMap_cupClass`: over a local field, the invariant of `a ∪ δχ` is the value of `χ` at the Artin symbol of `a`.
* `GaloisCharacter.field`: the cyclic extension of `K` that belongs to `χ`. It is a finite Galois extension
  (`GaloisCharacter.finiteDimensional_field`, `GaloisCharacter.isGalois_field`), and its degree is the number of values
  of `χ` (`GaloisCharacter.finrank_field`).
* `cupClass_eq_zero_iff`: the class vanishes exactly if `a` is a norm from this extension.

TauCeti has the norm criterion for a character of the Galois group of an extension of degree `n` that takes the value
`1 / n`. The character `χ` comes from such a character of the Galois group of `χ.field`, because `ℚ/ℤ` has only one
subgroup with `n` elements.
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

/-- The **cyclic extension** of `K` that belongs to the character `χ`: the field fixed by the kernel of `χ`. -/
noncomputable def GaloisCharacter.field (χ : GaloisCharacter K) : IntermediateField K (SeparableClosure K) :=
  IntermediateField.fixedField (AddSubgroup.toSubgroup' χ.ker : Subgroup (AbsoluteGaloisGroup K))

/-- The extension that belongs to `χ` is Galois. -/
theorem GaloisCharacter.isGalois_field (χ : GaloisCharacter K) : IsGalois K χ.field :=
  (IntermediateField.isAbelianGalois_fixedField_ker (AddMonoidHom.toMultiplicativeRight χ)).toIsGalois

/-- If the kernel of `χ` is open, then the extension that belongs to `χ` is finite. -/
theorem GaloisCharacter.finiteDimensional_field {χ : GaloisCharacter K}
    (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K)))) : FiniteDimensional K χ.field :=
  IntermediateField.finiteDimensional_fixedField_of_isOpen (hχ.preimage continuous_ofMul)

/-- If the kernel of `χ` is open, then the degree of the extension that belongs to `χ` is the number of values of
`χ`. -/
theorem GaloisCharacter.finrank_field {χ : GaloisCharacter K}
    (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K)))) :
    Module.finrank K χ.field = Nat.card χ.range :=
  IntermediateField.finrank_fixedField_ker_of_isOpen (ψ := AddMonoidHom.toMultiplicativeRight χ)
    (hχ.preimage continuous_ofMul)

/-- **The norm criterion**: the class `a ∪ δχ` vanishes exactly if `a` is a norm from the cyclic extension that belongs
to `χ`. -/
theorem cupClass_eq_zero_iff (χ : GaloisCharacter K) (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K))))
    (a : Kˣ) : cupClass χ hχ a = 0 ↔ ∃ y : χ.field, Algebra.norm K y = a := by
  have := χ.isGalois_field
  have := GaloisCharacter.finiteDimensional_field hχ
  -- `χ` is the composite of the restriction `r` to its cyclic extension and a character `ψ` of the Galois group
  let r : AbsoluteGaloisGroup K →* Gal(χ.field/K) := AlgEquiv.restrictNormalHom χ.field
  have hr : r.ker = AddSubgroup.toSubgroup' χ.ker := χ.field.restrictNormalHom_ker.trans
    (IntermediateField.fixingSubgroup_fixedField_of_isOpen (hχ.preimage continuous_ofMul))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Additive Gal(χ.field/K) →+ AddCircle (1 : ℚ), ψ.comp r.toAdditive = χ :=
    ⟨_, r.toAdditive.liftOfRightInverse_comp _
      (Function.rightInverse_surjInv (AlgEquiv.restrictNormalHom_surjective _)) ⟨χ, hr.le⟩⟩
  -- the values of `χ` form the subgroup of `ℚ/ℤ` with `n` elements, where `n` is the degree of the cyclic extension
  obtain ⟨σ, hσ⟩ : ((1 / Module.finrank K χ.field : ℚ) : AddCircle (1 : ℚ)) ∈ χ.range := by
    rw [AddCircle.eq_torsionBy_of_natCard_eq 1 (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
      (GaloisCharacter.finrank_field hχ).symm]
    exact AddCircle.coe_period_div_mem_torsionBy 1
  -- so the criterion for the cyclic extension applies
  have key {χ' : GaloisCharacter K} (hχ' : IsOpen (χ'.ker : Set (Additive (AbsoluteGaloisGroup K))))
      (h : ψ.comp r.toAdditive = χ') : cupClass χ' hχ' a = 0 ↔ a ∈ normGroup K χ.field := by
    subst h
    exact unitsRepH2Equiv_characterCarryCocycle_eq_zero_iff χ.field (g := r σ.toMul)
      ((DFunLike.congr_fun hψ σ).trans hσ)
  rw [key hχ hψ]
  exact ⟨fun h ↦ (mem_normGroup_iff.1 h).elim fun y hy ↦ ⟨y, hy⟩, fun ⟨_, hy⟩ ↦ mem_normGroup_of_norm_eq hy⟩

end Functoriality
