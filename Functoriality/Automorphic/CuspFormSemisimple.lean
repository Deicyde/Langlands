/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.CuspFormFinite
public import Functoriality.Automorphic.IrreducibleDecomposition
public import Functoriality.Automorphic.NormCharacter
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Group.ModularCharacter
import Functoriality.Automorphic.DiscreteSemisimple
import Functoriality.FunctionField.AdeleTopology
import Functoriality.Group.RationalPoints
import TauCeti.Analysis.InnerProductSpace.CoreTransport
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# The decomposition of the space of cusp forms

Let `G` be an algebraic group over the global function field `F` that has reduction theory modulo a central subgroup `A`
of `G(𝔸)` (`HasReductionTheory`). Let `Z` be a central subgroup that contains `A`, for instance `A` itself or the whole
centre, and let `ω` be a character of `Z`. The cusp forms with the character `ω` form an admissible representation `V`
of `G(𝔸)` (`HasReductionTheory.isAdmissible_cuspFormsOfCharacter`). This file has the following results.

* `V` is semisimple (`HasReductionTheory.isSemisimpleRepresentation_cuspFormsOfCharacter`). So it is a direct sum of
  irreducible cuspidal representations. For a given level `K` only finitely many summands have a vector different from
  `0` that is fixed by `K`, and every irreducible representation occurs with finite multiplicity
  (`HasReductionTheory.exists_isIrreducibleDecomposition_cuspFormsOfCharacter`).
* Up to isomorphism there are only finitely many cuspidal representations on which `Z` acts by `ω` and that have a
  vector different from `0` of a given level (`HasReductionTheory.exists_finset_forall_isCuspidal`).
* If `ω` is unitary on `A`, then `V` has an inner product that is invariant under `G(𝔸)`
  (`HasReductionTheory.exists_core_cuspFormsOfCharacter`). So the cuspidal representations whose central character is
  unitary on `A` are unitary (`HasReductionTheory.exists_core_of_isCuspidal`). These two results have the hypothesis
  that the modular character of `G(𝔸)` is trivial on `G(F)`. It holds if `G(𝔸)` is unimodular, and this is the case for
  connected reductive `G`.

The hypothesis on `A` is that the degree map `Points.degree k G` of `G` is injective on `A`. So `A` is not the whole
centre in general, but a lattice in it. This has two consequences.

* The subgroup `G(F) A` is discrete in `G(𝔸)` (`Points.discreteTopology_range_rational_sup`). So the elements of `V`
  have compact support modulo a discrete subgroup, and `Functoriality.Automorphic.DiscreteSemisimple` applies.
* The character `ω` need not be unitary. The reason is that every character of `A` extends to a norm character of
  `G(𝔸)`. So there is a continuous homomorphism `ν` from `G(𝔸)` to the positive real numbers that is trivial on `G(F)`,
  with `ν(a) = |ω(a)|⁻²` for `a ∈ A`. The functions `φ conj(ψ) ν` for `φ, ψ ∈ V` are invariant under `G(F) A`.

The results for `GL_n` are in `Functoriality.Automorphic.CuspFormSemisimpleGL`.

The character has to be fixed: the space `cuspForms k G` of all cusp forms is not semisimple in general. For example,
let `G = GL_1`. The degree of an idele and the constant function `1` span a space of cusp forms of dimension two that is
stable under right translation. The constant functions are the only subrepresentation of dimension one.
-/

@[expose] public section

open MeasureTheory Representation TauCeti
open scoped ComplexConjugate NNReal RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {A Z : Subgroup (Points G (Adele k F))}

/-! ### Central subgroups on which the degree map is injective -/

/-- **The subgroup `G(F) A` of `G(𝔸)` is discrete**, if `A` is a central subgroup on which the degree map is
injective. -/
theorem Points.discreteTopology_range_rational_sup (hA : A ≤ Subgroup.center (Points G (Adele k F)))
    (hdeg : Disjoint A (Points.degree k G).ker) :
    DiscreteTopology ((Points.rational k G).range ⊔ A : Subgroup (Points G (Adele k F))) := by
  -- near `1` the degree is zero, and there is no point of `G(F)` except `1`
  obtain ⟨U, hU, h⟩ :=
    isOpen_inter_eq_singleton_of_mem_discrete (Points.isDiscrete_range_rational k G) ⟨1, map_one _⟩
  refine discreteTopology_of_isOpen_singleton_one (isOpen_induced_iff.2 ⟨_, hU.inter (Points.isOpen_ker_degree k G),
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨(h.superset rfl).1, one_mem _⟩, fun ⟨g, hg⟩ ⟨hgU, hg1⟩ ↦ Subtype.ext ?_⟩⟩)
  have := A.normal_of_le_center hA
  obtain ⟨_, ⟨γ, rfl⟩, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  -- the degree of `γ a` is the degree of `a`, so `a = 1`
  obtain rfl : a = 1 := hdeg.le_bot ⟨ha, by simpa using hg1⟩
  exact h.subset (by simpa using hgU)

/-- If the degree map is injective on `A`, then for every character `χ` of `A` there is a continuous homomorphism `ν`
from `G(𝔸)` to the positive real numbers that is trivial on `G(F)`, with `ν(a) = |χ(a)|⁻²` for all `a ∈ A`. -/
private theorem exists_continuous_forall_norm_sq_mul_eq_one (hdeg : Disjoint A (Points.degree k G).ker) (χ : A →* ℂˣ) :
    ∃ ν : Points G (Adele k F) →* ℝ≥0, Continuous ν ∧ (∀ γ, ν (Points.rational k G γ) = 1) ∧
      ∀ a : A, ‖(χ a : ℂ)‖ ^ 2 * ν a = 1 := by
  -- the character `χ⁻¹` extends to a norm character `μ`, and `ν(g) = |μ(g)|²`
  obtain ⟨μ, hμ, h⟩ := exists_mem_normCharacters_forall_eq (ω := χ⁻¹) fun a ha ↦ by
    rw [show a = 1 from Subtype.ext (hdeg.le_bot ⟨a.2, ha⟩), map_one]
  have hc : Continuous μ :=
    (isSmoothCharacter_iff_isLocallyConstant.1 (isSmoothCharacter_of_mem_normCharacters hμ)).continuous
  refine ⟨((powMonoidHom 2).comp (nnNormHom : ℂ →*₀ ℝ≥0).toMonoidHom).comp ((Units.coeHom ℂ).comp μ),
    (Units.continuous_val.comp hc).nnNorm.pow 2, fun γ ↦ ?_, fun a ↦ ?_⟩
  · simp [apply_rational_eq_one_of_mem_normCharacters hμ]
  · simp [h a]

/-! ### Cusp forms with a given character -/

/-- Let `φ` and `ψ` be cusp forms with the character `χ` under `A`, and let `ν` be a homomorphism that is trivial on
`G(F)`, with `ν = |χ|⁻²` on `A`. Then the function `φ conj(ψ) ν` is invariant under `G(F) A`. -/
private theorem mul_conj_mul_eq {hA : A ≤ Subgroup.center (Points G (Adele k F))} {χ : A →* ℂˣ}
    {ν : Points G (Adele k F) →* ℝ≥0} (hνF : ∀ γ, ν (Points.rational k G γ) = 1)
    (hνA : ∀ a : A, ‖(χ a : ℂ)‖ ^ 2 * ν a = 1) {φ ψ : Points G (Adele k F) → ℂ} (hφ : φ ∈ cuspFormsOfCharacter hA χ)
    (hψ : ψ ∈ cuspFormsOfCharacter hA χ) {δ : Points G (Adele k F)} (hδ : δ ∈ (Points.rational k G).range ⊔ A)
    (x : Points G (Adele k F)) : φ (δ * x) * conj (ψ (δ * x)) * (ν δ : ℝ) = φ x * conj (ψ x) := by
  -- write `δ = γ a` with `γ ∈ G(F)` and `a ∈ A`
  have := A.normal_of_le_center hA
  obtain ⟨_, ⟨γ, rfl⟩, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hδ
  have key {η : Points G (Adele k F) → ℂ} (hη : η ∈ cuspFormsOfCharacter hA χ) :
      η (Points.rational k G γ * a * x) = χ ⟨a, ha⟩ * η x := by
    obtain ⟨hη, hηχ⟩ := mem_cuspFormsOfCharacter.1 hη
    rw [mul_assoc, hη.left_invariant, ← Subgroup.mem_center_iff.1 (hA ha) x]
    exact hηχ.apply_mul ⟨a, ha⟩ x
  have hχ := hνA ⟨a, ha⟩
  rw [key hφ, key hψ, map_mul ν, hνF, one_mul, map_mul]
  generalize (χ ⟨a, ha⟩ : ℂ) = z at hχ
  calc z * φ x * (conj z * conj (ψ x)) * ((ν a : ℝ) : ℂ)
    _ = z * conj z * ((ν a : ℝ) : ℂ) * (φ x * conj (ψ x)) := by ring
    _ = φ x * conj (ψ x) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, hχ, Complex.ofReal_one, one_mul]

namespace HasReductionTheory

/-- Cusp forms have compact support modulo `G(F) A`. -/
private theorem exists_isCompact_forall_exists_mul_mem (h : HasReductionTheory k G A) {φ : Points G (Adele k F) → ℂ}
    (hφ : IsCuspForm φ) : ∃ C : Set (Points G (Adele k F)), IsCompact C ∧
      ∀ x, φ x ≠ 0 → ∃ δ ∈ (Points.rational k G).range ⊔ A, δ * x ∈ C := by
  obtain ⟨K, hK⟩ := mem_smoothVectors_rightTranslation_iff.1 hφ.toIsAutomorphicForm.mem_smoothVectors
  obtain ⟨C, hC, hCK⟩ := h.exists_isCompact_support K
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  obtain ⟨γ, a, ha, c, hc, rfl⟩ := hCK φ (cuspForms_le_cuspidalFunctions k G hφ) hK x hx
  exact ⟨(Points.rational k G γ * a)⁻¹, inv_mem (mul_mem (Subgroup.mem_sup_left ⟨γ, rfl⟩) (Subgroup.mem_sup_right ha)),
    by rwa [inv_mul_cancel_left]⟩

variable (h : HasReductionTheory k G A) (hdeg : Disjoint A (Points.degree k G).ker) (hAZ : A ≤ Z)
  (hZ : Z ≤ Subgroup.center (Points G (Adele k F))) (ω : Z →* ℂˣ)

include h hdeg hAZ in
/-- **The cusp forms with a given character form a semisimple representation.** The character need not be unitary. -/
theorem isSemisimpleRepresentation_cuspFormsOfCharacter :
    (cuspFormsOfCharacter hZ ω).toRepresentation.IsSemisimpleRepresentation := by
  have := Points.discreteTopology_range_rational_sup h.le_center hdeg
  obtain ⟨ν, hν, hνF, hνA⟩ := exists_continuous_forall_norm_sq_mul_eq_one hdeg (ω.comp (Subgroup.inclusion hAZ))
  have hle := cuspFormsOfCharacter_le_of_le hAZ hZ ω
  exact isSemisimpleRepresentation_of_discrete _ (h.isAdmissible_cuspFormsOfCharacter hAZ hZ ω) hν
    (fun _ hφ _ hψ _ hδ ↦ mul_conj_mul_eq hνF hνA (hle hφ) (hle hψ) hδ)
    fun _ hφ ↦ h.exists_isCompact_forall_exists_mul_mem (mem_cuspFormsOfCharacter.1 hφ).1

include h hdeg hAZ in
/-- **The space of the cusp forms with a given character is a direct sum of irreducible cuspidal representations**, and
for every level `K` only finitely many summands have a vector different from `0` that is fixed by `K`. In particular
every irreducible representation occurs with finite multiplicity
(`IsIrreducibleDecomposition.finite_setOf_nonempty_equiv`). -/
theorem exists_isIrreducibleDecomposition_cuspFormsOfCharacter :
    ∃ (ι : Type) (W : ι → Subrepresentation (rightTranslation (Points G (Adele k F)))),
      IsIrreducibleDecomposition (cuspFormsOfCharacter hZ ω) W ∧ ∀ i, IsCuspidal (W i).toRepresentation := by
  obtain ⟨ι, W, hW⟩ := exists_isIrreducibleDecomposition (h.isAdmissible_cuspFormsOfCharacter hAZ hZ ω)
    (h.isSemisimpleRepresentation_cuspFormsOfCharacter hdeg hAZ hZ ω)
  exact ⟨ι, W, hW, fun i ↦ isCuspidal_toRepresentation ((hW.le i).trans (cuspFormsOfCharacter_le hZ ω))
    (hW.isIrreducible i)⟩

include h hdeg hAZ in
/-- **There are only finitely many cuspidal representations with a given character and level**, up to isomorphism: for
every open subgroup `K` of `G(𝔸)` there is a finite set `s` of cuspidal representations, which are spaces of cusp forms
with the character `ω`, such that every cuspidal representation `π` on which `Z` acts by `ω` and that has a vector
different from `0` fixed by `K` is isomorphic to an element of `s`. -/
theorem exists_finset_forall_isCuspidal (K : OpenSubgroup (Points G (Adele k F))) :
    ∃ s : Finset (Subrepresentation (rightTranslation (Points G (Adele k F)))),
      (∀ W ∈ s, W ≤ cuspFormsOfCharacter hZ ω ∧ IsCuspidal W.toRepresentation) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (Points G (Adele k F)) V), IsCuspidal π →
        (∀ (z : Z) v, π z v = (ω z : ℂ) • v) → (∃ v ≠ 0, ∀ u ∈ K, π u v = v) →
          ∃ W ∈ s, Nonempty (π.Equiv W.toRepresentation) := by
  classical
  obtain ⟨ι, W, hW, hc⟩ := h.exists_isIrreducibleDecomposition_cuspFormsOfCharacter hdeg hAZ hZ ω
  obtain ⟨s, hs⟩ := hW.exists_finset_forall_nonempty_equiv K
  refine ⟨s.image W, fun _ hi ↦ ?_, fun V _ _ π hπ hω hK ↦ ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hi
    exact ⟨hW.le i, hc i⟩
  -- `π` embeds into the space of the cusp forms with the character `ω`, so it is isomorphic to one of the summands
  obtain ⟨f, hf⟩ := hπ.exists_injective_cuspFormsOfCharacter hZ hω
  have hf0 : (cuspFormsOfCharacter hZ ω).subtype.comp f ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv, -⟩ := hK
    exact hv (hf (Subtype.ext (by simpa using DFunLike.congr_fun h0 v)))
  obtain ⟨i, hi, he⟩ := hs V π hπ.irreducible hK _ hf0 fun v ↦ by simp
  exact ⟨W i, Finset.mem_image_of_mem _ hi, he⟩

include h hdeg in
/-- **The invariant inner product on cusp forms.** Assume that `ω` is unitary on `A`, and that the modular character of
`G(𝔸)` is trivial on `G(F)`, for example because `G(𝔸)` is unimodular. Then the space of the cusp forms with the
character `ω` has an inner product that is invariant under right translation by `G(𝔸)`. -/
theorem exists_core_cuspFormsOfCharacter (hω : ∀ a : A, ‖(ω (Subgroup.inclusion hAZ a) : ℂ)‖ = 1)
    (hG : ∀ γ : Points G F, Measure.modularCharacter (Points.rational k G γ) = 1) :
    ∃ c : InnerProductSpace.Core ℂ (cuspFormsOfCharacter hZ ω).toSubmodule, ∀ g φ ψ,
      c.inner ((cuspFormsOfCharacter hZ ω).toRepresentation g φ) ((cuspFormsOfCharacter hZ ω).toRepresentation g ψ) =
        c.inner φ ψ := by
  have := Points.discreteTopology_range_rational_sup h.le_center hdeg
  have hle := cuspFormsOfCharacter_le_of_le hAZ hZ ω
  -- the modular character `ν` is trivial on `G(F)`, and also on `A` because `A` is central
  obtain ⟨c, hc⟩ := exists_core_of_discrete ((Points.rational k G).range ⊔ A) (S := cuspFormsOfCharacter hZ ω)
    (ν := Measure.modularCharacter)
    (fun φ hφ ↦ (mem_cuspFormsOfCharacter.1 hφ).1.toIsAutomorphicForm.isLocallyConstant.continuous)
    continuous_modularCharacter (fun _ hφ _ hψ _ hδ ↦ mul_conj_mul_eq hG
      (fun a ↦ by simp [hω, modularCharacter_eq_one_of_mem_center (h.le_center a.2)]) (hle hφ) (hle hψ) hδ)
    fun _ hφ ↦ h.exists_isCompact_forall_exists_mul_mem (mem_cuspFormsOfCharacter.1 hφ).1
  exact ⟨c, fun g φ ψ ↦ (hc g φ ψ).trans
    (by rw [((Group.isUnit g).map Measure.modularCharacter).mul_inv_cancel]; simp)⟩

include hdeg in
/-- **Cuspidal representations with a unitary central character are unitary**: if the central character of the cuspidal
representation `π` is unitary on `A`, and the modular character of `G(𝔸)` is trivial on `G(F)`, then `π` has an inner
product that is invariant under `G(𝔸)`. -/
theorem exists_core_of_isCuspidal {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (Points G (Adele k F)) V} (hπ : IsCuspidal π)
    (hω : ∀ a : A, ‖(hπ.isAutomorphic.centralCharacter (Subgroup.inclusion h.le_center a) : ℂ)‖ = 1)
    (hG : ∀ γ : Points G F, Measure.modularCharacter (Points.rational k G γ) = 1) :
    ∃ c : InnerProductSpace.Core ℂ V, ∀ g v w, c.inner (π g v) (π g w) = c.inner v w := by
  -- `π` embeds into the space of the cusp forms with the same central character
  obtain ⟨c, hc⟩ := h.exists_core_cuspFormsOfCharacter hdeg h.le_center le_rfl _ hω hG
  obtain ⟨f, hf⟩ := hπ.exists_injective_cuspFormsOfCharacter le_rfl hπ.isAutomorphic.apply_eq_centralCharacter_smul
  exact ⟨c.comap f.toLinearMap hf, fun g ↦ c.comap_invariant _ hf _ _ (f.isIntertwining _ _ g) (hc g)⟩

end HasReductionTheory

end Functoriality
