/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ChevalleyAlgebra
public import TauCeti.Algebra.Lie.Coadjoint
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Chevalley.SignComparison
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.RootSystem.Height

/-!
# Stabilizers of linear forms on a Chevalley Lie algebra

Let `𝔤` be the Chevalley Lie algebra over `R` with the structure constants `c`, let `b` be a base of the root system,
and let `n` be the span of the root vectors of the positive roots. The stabilizer of a linear form `ψ` on `𝔤` under the
coadjoint action consists of the `x` with `ψ ⁅x, y⁆ = 0` for all `y`; this is `TauCeti.lieAnnihilator`.

* `ChevalleyAlgebra.rootForm c R ψ` is the linear form with the values `ψ i` on the root vectors `e_i` and `0` on the
  Cartan part.
* `ChevalleyAlgebra.simpleForm c R b` is the form `ξ`, which is `1` on the root vectors of the simple roots, and `0` on
  the other root vectors and on the Cartan part.
* `ChevalleyAlgebra.simpleStabilizer c R b` is `s(ξ) = {x ∈ n | ξ ⁅x, y⁆ = 0 for all y}`, a Lie subalgebra. Here `y`
  runs over the whole Lie algebra.
* The form `ξ` is homogeneous for the grading by the height, so `s(ξ)` is the direct sum of its parts of positive
  height: `ChevalleyAlgebra.toSubmodule_simpleStabilizer_eq_iSup`, `ChevalleyAlgebra.finrank_simpleStabilizer_eq_sum`.
  If these parts are lines, then `ChevalleyAlgebra.exists_simpleStabilizer_eq_span` gives homogeneous generators.
* **Independence of the signs.** The structure constants of a Chevalley basis are determined by the root system up to
  signs, and a different choice of the signs multiplies the root vectors by `±1`. One can keep the root vectors of the
  simple roots. `ChevalleyAlgebra.exists_lieEquiv` is this statement over `R`; it uses the comparison over `ℤ` in
  TauCeti. The isomorphism respects the heights and `s(ξ)`; this is `ChevalleyAlgebra.exists_lieEquiv_simpleStabilizer`.
* **Other values on the simple root vectors.** If a form has units as values on the simple root vectors, and is zero on
  the other root vectors and on the Cartan part, then a point of the torus moves `s(ξ)` to its stabilizer in `n`
  (`ChevalleyAlgebra.map_torusEquiv_simpleStabilizer`).
* **Forms and elements with a parameter.** Let `ψ` and `ψ'` be linear forms that live in two different heights, and let
  `t` be a unit. Then a rescaling by the height reduces `ψ + t ψ'` to `ψ + ψ'`:
  `ChevalleyAlgebra.finrank_rootSpan_inf_orthogonal_add_smul` is about the elements `x` of a span of root vectors with
  `(ψ + t ψ') ⁅y, x⁆ = 0` for all `y` in another such span. `ChevalleyAlgebra.finrank_rootSpan_inf_ker_ad_add_smul` is
  the corresponding statement for the `x` with `⁅z + t z', x⁆ = 0`.
-/

@[expose] public section

open Module RootPairing Set TauCeti

namespace Functoriality

/-- **The stabilizer of a linear form** `ψ` on a Lie algebra under the coadjoint action consists of the elements `x` for
which `ψ` vanishes on all brackets `⁅x, y⁆`. -/
theorem mem_lieAnnihilator_dual_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {ψ : Dual R L} {x : L} :
    x ∈ lieAnnihilator R L ψ ↔ ∀ y, ψ ⁅x, y⁆ = 0 := by
  rw [← LieSubalgebra.mem_toSubmodule, ← Dual.ker_kirillovForm, LinearMap.mem_ker, LinearMap.ext_iff]
  simp

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}

namespace ChevalleyAlgebra

section Form

variable (c : P.ChevalleyConstants) (R : Type*) [CommRing R]

/-! ### Linear forms given on the root vectors -/

/-- The linear form on the Chevalley algebra with the value `ψ i` on the root vector `e_i`, for each root, and the value
zero on the Cartan part. -/
noncomputable def rootForm (ψ : ι → R) : Dual R (ChevalleyAlgebra c R) :=
  Finsupp.linearCombination R ψ ∘ₗ LinearMap.snd R _ _ ∘ₗ (coeffEquiv c R).toLinearMap

/-- The value of the form in terms of the coefficients of the root vectors. -/
theorem rootForm_apply (ψ : ι → R) (x : ChevalleyAlgebra c R) :
    rootForm c R ψ x = Finsupp.linearCombination R ψ (coeffEquiv c R x).2 :=
  rfl

/-- The form vanishes on the vectors `h_y`. -/
@[simp]
theorem rootForm_cartanVector (ψ : ι → R) (y : Y) : rootForm c R ψ (cartanVector c R y) = 0 := by
  rw [rootForm_apply, coeffEquiv_cartanVector, map_zero]

/-- The value of the form at the root vector `e_i` is `ψ i`. -/
@[simp]
theorem rootForm_rootVector (ψ : ι → R) (i : ι) : rootForm c R ψ (rootVector c R i) = ψ i := by
  simp [rootForm_apply]

/-- The form with the values `ψ + ψ'` is the sum of the two forms. -/
theorem rootForm_add (ψ ψ' : ι → R) : rootForm c R (ψ + ψ') = rootForm c R ψ + rootForm c R ψ' :=
  linearMap_ext (fun y ↦ by simp) fun i ↦ by simp

/-- The form with the values `r ψ` is a multiple of the form with the values `ψ`. -/
theorem rootForm_smul (r : R) (ψ : ι → R) : rootForm c R (r • ψ) = r • rootForm c R ψ :=
  linearMap_ext (fun y ↦ by simp) fun i ↦ by simp

variable (b : P.Base)

variable {c R b} in
/-- A form that is zero on the root vectors of height `h` vanishes on the whole part of height `h`. -/
theorem rootForm_eq_zero_of_mem_heightPart {ψ : ι → R} {h : ℤ} (hψ : ∀ i, b.height i = h → ψ i = 0)
    {x : ChevalleyAlgebra c R} (hx : x ∈ heightPart c R b h) : rootForm c R ψ x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨-, y, rfl⟩ | ⟨i, hi, rfl⟩ := hx
    · exact rootForm_cartanVector c R ψ y
    · rw [rootForm_rootVector, hψ i hi]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

variable {c R} in
/-- For the orthogonal complement of the span of the root vectors of `s`, for the alternating form `ψ ⁅x, y⁆`, it is
enough to test the brackets with these root vectors. -/
theorem mem_orthogonal_rootSpan_iff {ψ : Dual R (ChevalleyAlgebra c R)} {s : Set ι} {x : ChevalleyAlgebra c R} :
    x ∈ ψ.kirillovForm.orthogonal (rootSpan c R s) ↔ ∀ i ∈ s, ψ ⁅rootVector c R i, x⁆ = 0 := by
  have h : x ∈ ψ.kirillovForm.orthogonal (rootSpan c R s) ↔ rootSpan c R s ≤ LinearMap.ker (ψ.kirillovForm.flip x) :=
    Iff.rfl
  rw [h, rootSpan, Submodule.span_le, image_subset_iff]
  simp [subset_def]

/-! ### The form `ξ` and its stabilizer in the positive part -/

open Classical in
/-- **The linear form `ξ`**: it is `1` on the root vectors of the simple roots, and `0` on the other root vectors and on
the Cartan part. -/
noncomputable def simpleForm : Dual R (ChevalleyAlgebra c R) :=
  rootForm c R fun i ↦ if i ∈ b.support then 1 else 0

/-- The form `ξ` vanishes on the vectors `h_y`. -/
@[simp]
theorem simpleForm_cartanVector (y : Y) : simpleForm c R b (cartanVector c R y) = 0 :=
  rootForm_cartanVector c R _ y

/-- The form `ξ` is `1` on the root vectors of the simple roots. -/
theorem simpleForm_rootVector_of_mem {i : ι} (h : i ∈ b.support) : simpleForm c R b (rootVector c R i) = 1 := by
  simp [simpleForm, h]

/-- The form `ξ` is `0` on the root vectors of the roots that are not simple. -/
theorem simpleForm_rootVector_of_notMem {i : ι} (h : i ∉ b.support) : simpleForm c R b (rootVector c R i) = 0 := by
  simp [simpleForm, h]

/-- The form `ξ` vanishes on the parts of height different from one. -/
theorem simpleForm_eq_zero_of_mem_heightPart {h : ℤ} (h1 : h ≠ 1) {x : ChevalleyAlgebra c R}
    (hx : x ∈ heightPart c R b h) : simpleForm c R b x = 0 :=
  rootForm_eq_zero_of_mem_heightPart
    (fun _ hi ↦ ite_eq_right fun hi' ↦ h1 (hi.symm.trans (b.height_one_of_mem_support hi'))) hx

/-- **The stabilizer `s(ξ)` of the form `ξ` in the positive part**: the elements `x` of `n` with `ξ ⁅x, y⁆ = 0` for all
`y` in the whole Lie algebra. -/
noncomputable def simpleStabilizer : LieSubalgebra R (ChevalleyAlgebra c R) :=
  positivePart c R b ⊓ lieAnnihilator R _ (simpleForm c R b)

variable {c R b}

/-- The condition for `s(ξ)` in terms of brackets. -/
theorem mem_simpleStabilizer_iff {x : ChevalleyAlgebra c R} :
    x ∈ simpleStabilizer c R b ↔ x ∈ positivePart c R b ∧ ∀ y, simpleForm c R b ⁅x, y⁆ = 0 := by
  rw [simpleStabilizer, LieSubalgebra.mem_inf, mem_lieAnnihilator_dual_iff]

/-- The form `ξ` pairs the height `h` only with the height `1 - h`. -/
theorem simpleForm_heightComponent_lie (h : ℤ) (x y : ChevalleyAlgebra c R) :
    simpleForm c R b ⁅heightComponent c R b h x, y⁆ = simpleForm c R b ⁅x, heightComponent c R b (1 - h) y⁆ := by
  simp only [← Dual.kirillovForm_apply]
  induction x using DirectSum.Decomposition.inductionOn (heightPart c R b) with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | @homogeneous k x =>
    induction y using DirectSum.Decomposition.inductionOn (heightPart c R b) with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | @homogeneous l y =>
      have h0 (hkl : k + l ≠ 1) : (simpleForm c R b).kirillovForm x y = 0 :=
        (Dual.kirillovForm_apply _ _ _).trans
          (simpleForm_eq_zero_of_mem_heightPart c R b hkl (lie_mem_heightPart c R b x.2 y.2))
      rw [heightComponent_of_mem c R b x.2, heightComponent_of_mem c R b y.2]
      split_ifs with h₁ h₂ h₂
      · rfl
      · rw [h0 (by omega), map_zero]
      · rw [h0 (by omega), map_zero, LinearMap.zero_apply]
      · rw [map_zero, map_zero, LinearMap.zero_apply]

/-- The stabilizer of `ξ` contains the components of its elements. -/
theorem heightComponent_mem_simpleStabilizer (h : ℤ) {x : ChevalleyAlgebra c R} (hx : x ∈ simpleStabilizer c R b) :
    heightComponent c R b h x ∈ simpleStabilizer c R b := by
  rw [mem_simpleStabilizer_iff] at hx ⊢
  exact ⟨heightComponent_mem_positivePart c R b h hx.1, fun y ↦ (simpleForm_heightComponent_lie h x y).trans (hx.2 _)⟩

end Form

section Field

variable (c : P.ChevalleyConstants) (K : Type*) [Field K] (b : P.Base)

/-- The parts of `s(ξ)` are independent. -/
private theorem iSupIndep_simpleStabilizer :
    iSupIndep fun h : ℕ ↦ (simpleStabilizer c K b).toSubmodule ⊓ heightPart c K b h :=
  ((DirectSum.Decomposition.isInternal (heightPart c K b)).submodule_iSupIndep.comp Nat.cast_injective).mono
    fun _ ↦ inf_le_right

/-- The stabilizer `s(ξ)` is the sum of its parts of positive height. -/
theorem toSubmodule_simpleStabilizer_eq_iSup {H : ℕ} (hH : ∀ i, b.height i ≤ H) :
    (simpleStabilizer c K b).toSubmodule =
      ⨆ h ∈ Finset.Icc 1 H, (simpleStabilizer c K b).toSubmodule ⊓ heightPart c K b (h : ℕ) := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup₂_le fun _ _ ↦ inf_le_left)
  rw [← sum_heightComponent_of_mem_positivePart c K b hH (mem_simpleStabilizer_iff.mp hx).1]
  refine Submodule.sum_mem _ fun h hh ↦ ?_
  exact Submodule.mem_iSup_of_mem h (Submodule.mem_iSup_of_mem hh
    ⟨heightComponent_mem_simpleStabilizer h hx, heightComponent_mem c K b h x⟩)

/-- **The dimension of `s(ξ)` is the sum of the dimensions of its parts of positive height.** -/
theorem finrank_simpleStabilizer_eq_sum {H : ℕ} (hH : ∀ i, b.height i ≤ H) :
    finrank K (simpleStabilizer c K b) =
      ∑ h ∈ Finset.Icc 1 H, finrank K ↥((simpleStabilizer c K b).toSubmodule ⊓ heightPart c K b (h : ℕ)) := by
  have (h : ℕ) : Module.Finite K ↥((simpleStabilizer c K b).toSubmodule ⊓ heightPart c K b h) :=
    Submodule.finiteDimensional_of_le (S₂ := rootSpan c K {i | b.IsPos i}) fun _ hx ↦
      (mem_simpleStabilizer_iff.mp hx.1).1
  rw [← finrank_biSup_eq_sum_finrank_of_iSupIndep (iSupIndep_simpleStabilizer c K b),
    ← toSubmodule_simpleStabilizer_eq_iSup c K b hH]
  rfl

variable {c K b} in
/-- **Generators of `s(ξ)`.** If `s(ξ)` lies in the sum of the parts of the heights in `s`, and if its parts of these
heights are lines, then it is spanned by one nonzero vector of each of these heights. -/
theorem exists_simpleStabilizer_eq_span {s : Finset ℕ}
    (hs : (simpleStabilizer c K b).toSubmodule ≤ ⨆ h ∈ s, heightPart c K b (h : ℕ))
    (h1 : ∀ h ∈ s, finrank K ↥((simpleStabilizer c K b).toSubmodule ⊓ heightPart c K b (h : ℕ)) = 1) :
    ∃ x : ℕ → ChevalleyAlgebra c K, (∀ h ∈ s, x h ≠ 0 ∧ x h ∈ heightPart c K b h) ∧
      (simpleStabilizer c K b).toSubmodule = Submodule.span K (x '' s) := by
  have key (h : ℕ) : ∃ x : ChevalleyAlgebra c K, h ∈ s → x ≠ 0 ∧ x ∈ (simpleStabilizer c K b).toSubmodule ∧
      x ∈ heightPart c K b h ∧ ∀ y ∈ (simpleStabilizer c K b).toSubmodule, y ∈ heightPart c K b h →
        ∃ a : K, a • x = y := by
    by_cases hh : h ∈ s
    · obtain ⟨x, hx0, hx⟩ := finrank_eq_one_iff'.mp (h1 h hh)
      refine ⟨x, fun _ ↦ ⟨fun h0 ↦ hx0 (Subtype.ext h0), x.2.1, x.2.2, fun y hy hyh ↦ ?_⟩⟩
      obtain ⟨a, ha⟩ := hx ⟨y, hy, hyh⟩
      exact ⟨a, congrArg Subtype.val ha⟩
    · exact ⟨0, fun h ↦ absurd h hh⟩
  choose x hx using key
  refine ⟨x, fun h hh ↦ ⟨(hx h hh).1, (hx h hh).2.2.1⟩, le_antisymm (fun y hy ↦ ?_) (Submodule.span_le.mpr ?_)⟩
  · -- The summand of height `k` of `y` is its component, so it lies in `s(ξ)`.
    obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp (hs hy)
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hμ : heightComponent c K b k (∑ h ∈ s, (μ h : ChevalleyAlgebra c K)) = μ k := by
      rw [map_sum, Finset.sum_congr rfl fun h _ ↦ heightComponent_of_mem c K b (μ h).2]
      simp [Finset.sum_ite_eq', hk]
    obtain ⟨a, ha⟩ := (hx k hk).2.2.2 _ (hμ ▸ heightComponent_mem_simpleStabilizer k hy) (μ k).2
    exact ha ▸ Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ hk))
  · rintro _ ⟨h, hh, rfl⟩
    exact (hx h hh).2.1

end Field

/-! ### Rescaling the root vectors -/

section Units

variable {c c' : P.ChevalleyConstants} {R : Type*} [CommRing R] {b : P.Base} {u : ι → Rˣ}
  {e : ChevalleyAlgebra c R ≃ₗ⁅R⁆ ChevalleyAlgebra c' R}

/-- An isomorphism that fixes the vectors `h_y` and multiplies the root vectors by units has an inverse of this form. -/
private theorem symm_apply_rootVector_of_units (he : ∀ i, e (rootVector c R i) = (u i : R) • rootVector c' R i)
    (i : ι) : e.symm (rootVector c' R i) = ((u⁻¹ : ι → Rˣ) i : R) • rootVector c R i := by
  rw [LieEquiv.symm_apply_eq, map_smul, he, smul_smul, Pi.inv_apply, Units.inv_mul, one_smul]

/-- One half of `map_heightPart_of_units`. -/
private theorem heightPart_le_comap_of_units (hY : ∀ y, e (cartanVector c R y) = cartanVector c' R y)
    (he : ∀ i, e (rootVector c R i) = (u i : R) • rootVector c' R i) (h : ℤ) :
    heightPart c R b h ≤ (heightPart c' R b h).comap e.toLinearEquiv.toLinearMap := by
  refine Submodule.span_le.mpr ?_
  rintro _ (⟨rfl, y, rfl⟩ | ⟨i, rfl, rfl⟩)
  · change e _ ∈ heightPart c' R b _
    exact hY y ▸ cartanVector_mem_heightPart c' R b y
  · change e _ ∈ heightPart c' R b _
    exact he i ▸ Submodule.smul_mem _ _ (rootVector_mem_heightPart c' R b i)

/-- An isomorphism that fixes the vectors `h_y` and multiplies the root vectors by units preserves the heights. -/
theorem map_heightPart_of_units (hY : ∀ y, e (cartanVector c R y) = cartanVector c' R y)
    (he : ∀ i, e (rootVector c R i) = (u i : R) • rootVector c' R i) (h : ℤ) :
    (heightPart c R b h).map e.toLinearEquiv.toLinearMap = heightPart c' R b h := by
  have hY' (y : Y) : e.symm (cartanVector c' R y) = cartanVector c R y := by rw [LieEquiv.symm_apply_eq, hY]
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (heightPart_le_comap_of_units hY he h)) fun x hx ↦ ?_
  exact ⟨e.symm x, heightPart_le_comap_of_units hY' (symm_apply_rootVector_of_units he) h hx, e.apply_symm_apply x⟩

/-- One half of `map_positivePart_inf_lieAnnihilator_of_units`. -/
private theorem positivePart_inf_lieAnnihilator_le_comap_of_units
    (he : ∀ i, e (rootVector c R i) = (u i : R) • rootVector c' R i) {ψ : Dual R (ChevalleyAlgebra c R)}
    {ψ' : Dual R (ChevalleyAlgebra c' R)} (hψ : ∀ x, ψ' (e x) = ψ x) :
    (positivePart c R b ⊓ lieAnnihilator R _ ψ).toSubmodule ≤
      (positivePart c' R b ⊓ lieAnnihilator R _ ψ').toSubmodule.comap e.toLinearEquiv.toLinearMap := by
  have hn : (positivePart c R b).toSubmodule ≤
      (positivePart c' R b).toSubmodule.comap e.toLinearEquiv.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    change e _ ∈ rootSpan c' R _
    exact he i ▸ Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ hi))
  intro x hx
  refine LieSubalgebra.mem_inf _ _ _ |>.mpr ⟨hn hx.1, mem_lieAnnihilator_dual_iff.mpr fun y ↦ ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective y
  exact (congrArg _ (e.map_lie x y).symm).trans ((hψ _).trans (mem_lieAnnihilator_dual_iff.mp hx.2 y))

/-- An isomorphism that multiplies the root vectors by units maps the stabilizer in `n` of a linear form to the
stabilizer in `n` of the transported form. -/
theorem map_positivePart_inf_lieAnnihilator_of_units
    (he : ∀ i, e (rootVector c R i) = (u i : R) • rootVector c' R i) {ψ : Dual R (ChevalleyAlgebra c R)}
    {ψ' : Dual R (ChevalleyAlgebra c' R)} (hψ : ∀ x, ψ' (e x) = ψ x) :
    (positivePart c R b ⊓ lieAnnihilator R _ ψ).toSubmodule.map e.toLinearEquiv.toLinearMap =
      (positivePart c' R b ⊓ lieAnnihilator R _ ψ').toSubmodule := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (positivePart_inf_lieAnnihilator_le_comap_of_units he hψ))
    fun x hx ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩
  exact positivePart_inf_lieAnnihilator_le_comap_of_units (symm_apply_rootVector_of_units he)
    (fun x ↦ by rw [← hψ, e.apply_symm_apply]) hx

end Units

/-! ### Independence of the signs -/

section Signs

variable (c c' : P.ChevalleyConstants) (R : Type*) [CommRing R] (b : P.Base)

/-- **The Chevalley algebra does not depend on the signs of the structure constants.** For two tables of structure
constants there is an isomorphism of the Chevalley algebras that fixes the vectors `h_y` and the root vectors of the
simple roots, and multiplies each other root vector by a sign. -/
theorem exists_lieEquiv : ∃ (s : ι → ℤˣ) (e : ChevalleyAlgebra c R ≃ₗ⁅R⁆ ChevalleyAlgebra c' R),
    (∀ i ∈ b.support, s i = 1) ∧ (∀ y, e (cartanVector c R y) = cartanVector c' R y) ∧
      ∀ i, e (rootVector c R i) = ((s i : ℤ) : R) • rootVector c' R i := by
  obtain ⟨s, ⟨hs, e, hY, he⟩, -⟩ := ChevalleyLieAlgebra.existsUnique_exists_lieEquiv c c' b 1
  have key (x : ChevalleyLieAlgebra c) : ((tensorEquiv c R).trans (LieEquiv.baseChange R e)).trans
      (tensorEquiv c' R).symm (ofInt c R x) = ofInt c' R (e x) := by
    simp [ofInt]
  refine ⟨s, _, fun i hi ↦ hs ⟨i, hi⟩, fun y ↦ (key _).trans ?_, fun i ↦ (key _).trans ?_⟩
  · rw [hY, cartanVector]
  · rw [he, map_zsmul, Int.cast_smul_eq_zsmul, rootVector]

/-- **The stabilizer `s(ξ)` does not depend on the signs of the structure constants.** For two tables of structure
constants there is an isomorphism of the Chevalley algebras that fixes the vectors `h_y` and the root vectors of the
simple roots, and preserves the heights and the stabilizers of `ξ`. -/
theorem exists_lieEquiv_simpleStabilizer : ∃ e : ChevalleyAlgebra c R ≃ₗ⁅R⁆ ChevalleyAlgebra c' R,
    (∀ y, e (cartanVector c R y) = cartanVector c' R y) ∧
    (∀ i ∈ b.support, e (rootVector c R i) = rootVector c' R i) ∧
    (∀ h, (heightPart c R b h).map e.toLinearEquiv.toLinearMap = heightPart c' R b h) ∧
    (simpleStabilizer c R b).toSubmodule.map e.toLinearEquiv.toLinearMap = (simpleStabilizer c' R b).toSubmodule := by
  obtain ⟨s, e, hs, hY, he⟩ := exists_lieEquiv c c' R b
  let u (i : ι) : Rˣ := Units.map (Int.castRingHom R).toMonoidHom (s i)
  have he' (i : ι) : e (rootVector c R i) = (u i : R) • rootVector c' R i := he i
  have hξ : simpleForm c' R b ∘ₗ e.toLinearEquiv.toLinearMap = simpleForm c R b := by
    refine linearMap_ext (fun y ↦ ?_) fun i ↦ ?_
    · simp [hY]
    · by_cases hi : i ∈ b.support
      · simp [he, hs i hi, simpleForm_rootVector_of_mem _ _ _ hi]
      · simp [he, simpleForm_rootVector_of_notMem _ _ _ hi]
  exact ⟨e, hY, fun i hi ↦ by simp [he, hs i hi], map_heightPart_of_units hY he',
    map_positivePart_inf_lieAnnihilator_of_units he' (LinearMap.congr_fun hξ)⟩

/-- The dimensions of the parts of `s(ξ)` do not depend on the signs of the structure constants. -/
theorem finrank_simpleStabilizer_inf_heightPart_congr (h : ℤ) :
    finrank R ↥((simpleStabilizer c R b).toSubmodule ⊓ heightPart c R b h) =
      finrank R ↥((simpleStabilizer c' R b).toSubmodule ⊓ heightPart c' R b h) := by
  obtain ⟨e, -, -, hh, hs⟩ := exists_lieEquiv_simpleStabilizer c c' R b
  rw [← hh, ← hs, ← Submodule.map_inf _ e.toLinearEquiv.injective]
  exact (e.toLinearEquiv.submoduleMap _).finrank_eq

end Signs

/-! ### Other values on the simple root vectors -/

section Torus

variable {c : P.ChevalleyConstants} {R : Type*} [CommRing R] {b : P.Base}

/-- **Arbitrary units as values on the simple root vectors.** Let `ψ` be a linear form that vanishes on the Cartan part
and on the root vectors of the roots that are not simple. If `a` is a point of the torus for which `a i` is the inverse
of the value `ψ e_i`, for each simple root, then the action of `a` maps `s(ξ)` to the stabilizer of `ψ` in `n`. -/
theorem map_torusEquiv_simpleStabilizer (a : ι → Rˣ) (h0) (h) {ψ : Dual R (ChevalleyAlgebra c R)}
    (hY : ∀ y, ψ (cartanVector c R y) = 0) (ha : ∀ i ∈ b.support, (a i : R) * ψ (rootVector c R i) = 1)
    (hψ : ∀ i ∉ b.support, ψ (rootVector c R i) = 0) :
    (simpleStabilizer c R b).toSubmodule.map (torusEquiv c R a h0 h).toLinearEquiv.toLinearMap =
      (positivePart c R b ⊓ lieAnnihilator R _ ψ).toSubmodule := by
  have hξ : ψ ∘ₗ (torusEquiv c R a h0 h).toLinearEquiv.toLinearMap = simpleForm c R b := by
    refine linearMap_ext (fun y ↦ by simp [hY]) fun i ↦ ?_
    by_cases hi : i ∈ b.support
    · simp [ha i hi, simpleForm_rootVector_of_mem _ _ _ hi]
    · simp [hψ i hi, simpleForm_rootVector_of_notMem _ _ _ hi]
  exact map_positivePart_inf_lieAnnihilator_of_units (torusEquiv_rootVector c R a h0 h) (LinearMap.congr_fun hξ)

end Torus

/-! ### Forms and elements with a parameter -/

section Scaling

variable {c : P.ChevalleyConstants} {R : Type*} [CommRing R] {b : P.Base} {k k' : ℤ}

/-- Rescaling a sum of two linear forms of the heights `k` and `k'`: with `m = k - k'`, the factors in the height `h`
are `t ^ (-(h / m))` in the first argument, and `t ^ ((k - h) / m)` in the second one. -/
private theorem rootForm_add_smul_lie (hk : k ≠ k') (t : Rˣ) {ψ ψ' : ι → R} (hψ : ∀ i, b.height i ≠ k → ψ i = 0)
    (hψ' : ∀ i, b.height i ≠ k' → ψ' i = 0) (x y : ChevalleyAlgebra c R) :
    rootForm c R (ψ + (t : R) • ψ') ⁅x, y⁆ =
      rootForm c R (ψ + ψ') ⁅heightScaling c R b (fun h ↦ t ^ (-(h / (k - k')))) x,
        heightScaling c R b (fun h ↦ t ^ ((k - h) / (k - k'))) y⁆ := by
  have hm : k - k' ≠ 0 := sub_ne_zero.mpr hk
  simp only [← Dual.kirillovForm_apply]
  induction x using DirectSum.Decomposition.inductionOn (heightPart c R b) with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | @homogeneous i x =>
    induction y using DirectSum.Decomposition.inductionOn (heightPart c R b) with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | @homogeneous j y =>
      have h0 {φ : ι → R} {l : ℤ} (hφ : ∀ i, b.height i ≠ l → φ i = 0) (hl : i + j ≠ l) :
          rootForm c R φ ⁅x.1, y.1⁆ = 0 :=
        rootForm_eq_zero_of_mem_heightPart (fun i hi ↦ hφ i (hi ▸ hl)) (lie_mem_heightPart c R b x.2 y.2)
      rw [heightScaling_of_mem c R b _ x.2, heightScaling_of_mem c R b _ y.2, map_smul, map_smul, LinearMap.smul_apply,
        smul_smul, ← Units.val_mul, ← zpow_add, Dual.kirillovForm_apply, Dual.kirillovForm_apply, rootForm_add,
        rootForm_add, rootForm_smul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply]
      obtain rfl | h₁ := eq_or_ne (i + j) k
      · rw [h0 hψ' hk, add_sub_cancel_right, add_neg_cancel]
        simp
      · obtain rfl | h₂ := eq_or_ne (i + j) k'
        · rw [h0 hψ h₁, show k - j = i + 1 * (k - (i + j)) by ring, Int.add_mul_ediv_right _ _ hm, add_right_comm,
            add_neg_cancel]
          simp
        · simp [h0 hψ h₁, h0 hψ' h₂]

/-- **Linear forms with a parameter.** Let `ψ` and `ψ'` be functions on the roots that are zero outside of the height
`k` and outside of the height `k'`, with `k ≠ k'`, and let `t` be a unit. Consider the elements `x` of the span of the
root vectors of a set `s` for which the form with the values `ψ + t ψ'` is zero on the brackets `⁅y, x⁆`, for all `y` in
the span of the root vectors of a set `s'`. The dimension of the space of these `x` does not depend on `t`. -/
theorem finrank_rootSpan_inf_orthogonal_add_smul (hk : k ≠ k') (t : Rˣ) {ψ ψ' : ι → R}
    (hψ : ∀ i, b.height i ≠ k → ψ i = 0) (hψ' : ∀ i, b.height i ≠ k' → ψ' i = 0) (s s' : Set ι) :
    finrank R ↥(rootSpan c R s ⊓ (rootForm c R (ψ + (t : R) • ψ')).kirillovForm.orthogonal (rootSpan c R s')) =
      finrank R ↥(rootSpan c R s ⊓ (rootForm c R (ψ + ψ')).kirillovForm.orthogonal (rootSpan c R s')) := by
  let e := heightScaling c R b fun h ↦ t ^ ((k - h) / (k - k'))
  suffices rootSpan c R s ⊓ (rootForm c R (ψ + (t : R) • ψ')).kirillovForm.orthogonal (rootSpan c R s') =
      (rootSpan c R s ⊓ (rootForm c R (ψ + ψ')).kirillovForm.orthogonal (rootSpan c R s')).comap e.toLinearMap from
    this ▸ (e.ofSubmodule' _).finrank_eq
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, LinearEquiv.coe_toLinearMap, mem_orthogonal_rootSpan_iff, e,
    heightScaling_mem_rootSpan_iff, rootForm_add_smul_lie hk t hψ hψ', heightScaling_rootVector, smul_lie, map_smul,
    smul_eq_mul, Units.mul_right_eq_zero]

/-- **Elements with a parameter.** Let `z` and `z'` be elements of two different heights `k` and `k'`, and let `t` be a
unit. The dimension of the space of the `x` in the span of the root vectors of a set `s` with `⁅z + t z', x⁆ = 0` does
not depend on `t`. -/
theorem finrank_rootSpan_inf_ker_ad_add_smul (hk : k ≠ k') (t : Rˣ) {z z' : ChevalleyAlgebra c R}
    (hz : z ∈ heightPart c R b k) (hz' : z' ∈ heightPart c R b k') (s : Set ι) :
    finrank R ↥(rootSpan c R s ⊓ LinearMap.ker (LieAlgebra.ad R _ (z + (t : R) • z'))) =
      finrank R ↥(rootSpan c R s ⊓ LinearMap.ker (LieAlgebra.ad R _ (z + z'))) := by
  have hm : k - k' ≠ 0 := sub_ne_zero.mpr hk
  let e := heightScaling c R b fun h ↦ t ^ (h / (k - k'))
  have key (x : ChevalleyAlgebra c R) :
      heightScaling c R b (fun h ↦ t ^ ((h - k) / (k - k'))) ⁅z + (t : R) • z', x⁆ = ⁅z + z', e x⁆ := by
    induction x using DirectSum.Decomposition.inductionOn (heightPart c R b) with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, lie_add, hx, hx']
    | @homogeneous i x =>
      rw [add_lie, smul_lie, map_add, map_smul, heightScaling_of_mem c R b _ (lie_mem_heightPart c R b hz x.2),
        heightScaling_of_mem c R b _ (lie_mem_heightPart c R b hz' x.2), heightScaling_of_mem c R b _ x.2, lie_smul,
        add_lie, smul_add, smul_smul, add_sub_cancel_left,
        show k' + i - k = i + (-1) * (k - k') by ring, Int.add_mul_ediv_right _ _ hm, ← Units.val_mul, ← zpow_one_add]
      simp
  suffices rootSpan c R s ⊓ LinearMap.ker (LieAlgebra.ad R _ (z + (t : R) • z')) =
      (rootSpan c R s ⊓ LinearMap.ker (LieAlgebra.ad R _ (z + z'))).comap e.toLinearMap from
    this ▸ (e.ofSubmodule' _).finrank_eq
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearMap.mem_ker,
    LieAlgebra.ad_apply, ← key, LinearEquiv.map_eq_zero_iff]
  exact and_congr_left' (heightScaling_mem_rootSpan_iff c R b _).symm

end Scaling

end ChevalleyAlgebra

end Functoriality
