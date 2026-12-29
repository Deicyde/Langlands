/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Parameter.Twist
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
import Functoriality.Dual.Parameter.AlgebraicRepresentation
import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.FiniteIndex
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.EntryFamily
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Reductive
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Bounded parameters

A parameter with values in the points of `D ⋊ Δ` over a normed field `K` is bounded (`LParameter.IsBounded`) if every
regular function on `D` is bounded on its values. Over the algebraic closure of `ℚ_ℓ` the parameters of a profinite
group are bounded, and conversely a parameter of the Weil group of an open curve extends to the fundamental group if it
is bounded (`Functoriality.Dual.Parameter.Extension`).

The main result is `LParameter.isBounded_of_semisimple`. Let `deg : Γ → ℤ` be a homomorphism with a compact kernel `P`,
and let `φ` be a parameter over `ℚ̄_ℓ` such that the Zariski closure `J` of its image has a semisimple identity
component `J°`, and such that the Zariski closure of `φ(P)` has the same identity component. Then `φ` is bounded.

*Proof.* Take a closed immersion of `D ⋊ Δ` in `GL_n`, and let `V` be the representation of `Γ` on `K ^ n` that it
gives. The restriction of `V` to `P` is semisimple, because the Zariski closure of `φ(P)` has a reductive identity
component. Let `N` be the group of all `γ ∈ Γ` with image in the Zariski closure of `φ(P)`. It has finite index, because
the points of `J°` have finite index in the points of `J`. Let `W ⊆ V` be a simple subrepresentation for `P`. It is
stable under `N`, and the determinants of `N` on `W` are roots of unity, because the Zariski closure of `φ(N)` has the
semisimple identity component `J°`. By Burnside's theorem the image of `P` spans `End(W)`. This image is bounded,
because `P` is compact, and the elements `g` of `N` normalize it. So for every `X ∈ End(W)` the endomorphisms `g X g⁻¹`,
`g ∈ N`, are bounded. The matrix of `g⁻¹` on `W` has an entry of absolute value at least `1`, because its determinant
has the absolute value `1`. With endomorphisms `X` of rank one this shows that the entries of `g` are bounded. Finally,
`Γ` is a finite union of cosets of `N`.

No valuation of an eigenvalue is computed, and compactness is used only for `P`: the field `ℚ̄_ℓ` is not locally
compact.

## References

* Jihao Liu, preprint 2612.0205, Theorem 3.4 (page 18).
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.3.
-/

@[expose] public section

open TauCeti CategoryTheory BialgHom SemidirectProduct TauCeti.Cocharacter TauCeti.CommHopfAlgCat
open TauCeti.ConstantGroup (action semidirectPoint)

namespace Functoriality

universe u

/-! ### Bounded representations over nonarchimedean fields -/

section Representation

variable {K V : Type*} [NormedField K] [IsUltrametricDist K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A square matrix over a nonarchimedean field whose determinant has absolute value at least `1` has an entry of
absolute value at least `1`. -/
private theorem exists_one_le_norm_apply {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {M : Matrix n n K}
    (hM : 1 ≤ ‖M.det‖) : ∃ i j, 1 ≤ ‖M i j‖ := by
  by_contra! h
  -- the largest term of the Leibniz formula is a product of entries of absolute value less than `1`
  obtain ⟨σ, -, hσ⟩ := IsUltrametricDist.exists_norm_finsetSum_le Finset.univ
    fun σ : Equiv.Perm n ↦ (Equiv.Perm.sign σ : K) * ∏ i, M (σ i) i
  rw [← Matrix.det_apply'] at hσ
  obtain ⟨i⟩ := ‹Nonempty n›
  have h₁ : ‖∏ i, M (σ i) i‖ < 1 := by
    rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      fun j _ ↦ (h _ j).le)).trans_lt (h _ _)
  have h₂ : ‖((Equiv.Perm.sign σ : ℤ) : K)‖ = 1 := by
    obtain h | h := Int.units_eq_one_or (Equiv.Perm.sign σ) <;> simp [h]
  rw [norm_mul, h₂, one_mul] at hσ
  exact (hM.trans hσ).not_gt h₁

/-- Let `T i` and `T' i` be endomorphisms of a finite-dimensional vector space `V` over a nonarchimedean field, and let
the determinants of the `T' i` have absolute value at least `1`. If the family of the `T i ∘ X ∘ T' i` is bounded for
every endomorphism `X`, then the family of the `T i` is bounded. Here a family of vectors is bounded if all linear
functionals are bounded on it. -/
private theorem exists_norm_le_of_comp {ι : Type*} {T T' : ι → Module.End K V}
    (hdet : ∀ i, 1 ≤ ‖LinearMap.det (T' i)‖)
    (h : ∀ (X : Module.End K V) (f : Module.Dual K V) (v : V), ∃ C, ∀ i, ‖f (T i (X (T' i v)))‖ ≤ C)
    (f : Module.Dual K V) (v : V) : ∃ C, ∀ i, ‖f (T i v)‖ ≤ C := by
  let b := Module.finBasis K V
  obtain hn | hn := isEmpty_or_nonempty (Fin (Module.finrank K V))
  · have : Subsingleton V := b.repr.injective.subsingleton
    exact ⟨0, fun i ↦ by rw [Subsingleton.elim v 0, map_zero, map_zero, norm_zero]⟩
  -- the endomorphisms `X` of rank one with the image of `v` give products of `f (T i v)` with entries of `T' i`
  choose C hC using fun jk : Fin (Module.finrank K V) × Fin (Module.finrank K V) ↦
    h ((b.coord jk.1).smulRight v) f (b jk.2)
  refine ⟨∑ jk, |C jk|, fun i ↦ ?_⟩
  obtain ⟨j, k, hjk⟩ := exists_one_le_norm_apply (M := LinearMap.toMatrix b b (T' i))
    (by rw [LinearMap.det_toMatrix]; exact hdet i)
  rw [LinearMap.toMatrix_apply] at hjk
  have h₁ := hC (j, k) i
  rw [LinearMap.smulRight_apply, map_smul, map_smul, smul_eq_mul, norm_mul] at h₁
  calc ‖f (T i v)‖ ≤ ‖b.coord j (T' i (b k))‖ * ‖f (T i v)‖ := le_mul_of_one_le_left (norm_nonneg _) hjk
    _ ≤ C (j, k) := h₁
    _ ≤ |C (j, k)| := le_abs_self _
    _ ≤ ∑ jk, |C jk| := Finset.single_le_sum (f := fun jk ↦ |C jk|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (j, k))

/-- Let `T` be a representation of a group `N` whose determinant has the absolute value `1`, and let `σ` be a bounded
irreducible representation on the same space, such that conjugation by the `T γ` maps the image of `σ` to itself. Then
`T` is bounded, because the image of `σ` spans all endomorphisms by Burnside's theorem. -/
private theorem exists_norm_le_of_isIrreducible [IsAlgClosed K] {N P : Type*} [Group N] [Monoid P]
    {T : Representation K N V} {σ : Representation K P V} (hσ : σ.IsIrreducible)
    (hconj : ∀ γ p, ∃ p', T γ * σ p * T γ⁻¹ = σ p') (hdet : ∀ γ, ‖LinearMap.det (T γ)‖ = 1)
    (hb : ∀ (f : Module.Dual K V) (v : V), ∃ C, ∀ p, ‖f (σ p v)‖ ≤ C) (f : Module.Dual K V) (v : V) :
    ∃ C, ∀ γ, ‖f (T γ v)‖ ≤ C := by
  refine exists_norm_le_of_comp (T' := fun γ ↦ T γ⁻¹) (fun γ ↦ (hdet γ⁻¹).ge) (fun X f v ↦ ?_) f v
  have hX : X ∈ Submodule.span K (Set.range σ) :=
    (Representation.span_range_eq_top_of_isIrreducible hσ).ge Submodule.mem_top
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨p, rfl⟩ := hX
    obtain ⟨C, hC⟩ := hb f v
    refine ⟨C, fun γ ↦ ?_⟩
    obtain ⟨p', hp'⟩ := hconj γ p
    exact (congrArg (fun A : Module.End K V ↦ ‖f (A v)‖) hp').trans_le (hC p')
  | zero => exact ⟨0, fun γ ↦ by simp⟩
  | add X Y _ _ hX hY =>
    obtain ⟨C, hC⟩ := hX
    obtain ⟨D, hD⟩ := hY
    refine ⟨C + D, fun γ ↦ ?_⟩
    rw [LinearMap.add_apply, map_add, map_add]
    exact norm_add_le_of_le (hC γ) (hD γ)
  | smul a X _ hX =>
    obtain ⟨C, hC⟩ := hX
    refine ⟨‖a‖ * C, fun γ ↦ ?_⟩
    rw [LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC γ) (norm_nonneg a)

/-- Let `R` be a representation of a group `Γ`, let `P` be a normal subgroup on which `R` is semisimple and bounded, and
let `N` be a subgroup of finite index. Suppose that `N` maps the `P`-stable subspaces to themselves, and that the
determinants of `N` on its stable subspaces have the absolute value `1`. Then `R` is bounded. -/
private theorem exists_norm_le_of_isSemisimpleRepresentation [IsAlgClosed K] {Γ : Type*} [Group Γ]
    {R : Representation K Γ V} {P N : Subgroup Γ} [P.Normal] [N.FiniteIndex]
    (hR : Representation.IsSemisimpleRepresentation (R.comp P.subtype))
    (hb : ∀ (f : Module.Dual K V) (v : V), ∃ C, ∀ p ∈ P, ‖f (R p v)‖ ≤ C)
    (hN : ∀ W : Subrepresentation (R.comp P.subtype), ∀ γ ∈ N, ∀ v ∈ W, R γ v ∈ W)
    (hdet : ∀ (W : Subrepresentation (R.comp N.subtype)) (γ : N), ‖LinearMap.det (W.toRepresentation γ)‖ = 1)
    (f : Module.Dual K V) (v : V) : ∃ C, ∀ γ, ‖f (R γ v)‖ ≤ C := by
  -- the vectors with a bounded orbit form a subspace
  let B : Submodule K V :=
    { carrier := {v | ∀ f : Module.Dual K V, ∃ C, ∀ γ, ‖f (R γ v)‖ ≤ C}
      add_mem' {v w} hv hw f := by
        obtain ⟨C, hC⟩ := hv f
        obtain ⟨D, hD⟩ := hw f
        refine ⟨C + D, fun γ ↦ ?_⟩
        rw [map_add, map_add]
        exact norm_add_le_of_le (hC γ) (hD γ)
      zero_mem' f := ⟨0, fun γ ↦ by simp⟩
      smul_mem' a v hv f := by
        obtain ⟨C, hC⟩ := hv f
        refine ⟨‖a‖ * C, fun γ ↦ ?_⟩
        rw [map_smul, map_smul, smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hC γ) (norm_nonneg a) }
  suffices h : B = ⊤ from (h.ge Submodule.mem_top : v ∈ B) f
  rw [eq_top_iff, ← Representation.isSemisimpleRepresentation_iff_iSup_atoms_eq_top.1 hR]
  refine iSup_le fun ⟨W, hW⟩ w hw f ↦ ?_
  -- the orbit under `N` of a vector in an irreducible subrepresentation `W` for `P` is bounded
  have h (f : Module.Dual K V) : ∃ C, ∀ γ ∈ N, ‖f (R γ w)‖ ≤ C := by
    let W' : Subrepresentation (R.comp N.subtype) := ⟨W.toSubmodule, fun γ v hv ↦ hN W γ γ.2 v hv⟩
    have hconj (γ : N) (p : P) :
        ∃ p' : P, W'.toRepresentation γ * W.toRepresentation p * W'.toRepresentation γ⁻¹ = W.toRepresentation p' := by
      refine ⟨⟨γ * p * γ⁻¹, ‹P.Normal›.conj_mem p p.2 γ⟩, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
      change R γ (R p (R (γ⁻¹ : N) x)) = R (γ * p * γ⁻¹) x
      rw [map_mul, map_mul]
      rfl
    have hbW (f : Module.Dual K W.toSubmodule) (v : W.toSubmodule) : ∃ C, ∀ p, ‖f (W.toRepresentation p v)‖ ≤ C := by
      obtain ⟨g, rfl⟩ := LinearMap.exists_extend f
      obtain ⟨C, hC⟩ := hb g v
      exact ⟨C, fun p ↦ hC p p.2⟩
    obtain ⟨C, hC⟩ := exists_norm_le_of_isIrreducible (T := W'.toRepresentation) (σ := W.toRepresentation)
      (Representation.isIrreducible_toRepresentation_of_isAtom hW) hconj (hdet W') hbW
      (f.comp W.toSubmodule.subtype) ⟨w, hw⟩
    exact ⟨C, fun γ hγ ↦ hC ⟨γ, hγ⟩⟩
  -- the group `Γ` is a finite union of cosets of `N`
  choose C hC using fun q : Γ ⧸ N ↦ h (f ∘ₗ R q.out)
  have := Fintype.ofFinite (Γ ⧸ N)
  refine ⟨∑ q, |C q|, fun γ ↦ ?_⟩
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N γ
  have h₁ := hC γ _ (inv_mem n.2)
  rw [LinearMap.comp_apply, ← mul_apply_eq_comp, ← map_mul, hn, mul_inv_cancel_right] at h₁
  exact h₁.trans <| (le_abs_self _).trans <|
    Finset.single_le_sum (f := fun q ↦ |C q|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (γ : Γ ⧸ N))

end Representation

/-! ### Bounded families of points -/

section Points

variable {K A ι : Type*} [NormedField K] [CommRing A]

/-- If the functions in a set of algebra generators are bounded on a family of points, then all functions are. -/
theorem isBounded_range_ofConv_of_adjoin_eq_top [Algebra K A] {x : ι → WithConv (A →ₐ[K] K)} {s : Set A}
    (hs : Algebra.adjoin K s = ⊤) (h : ∀ a ∈ s, Bornology.IsBounded (Set.range fun i ↦ (x i).ofConv a)) (a : A) :
    Bornology.IsBounded (Set.range fun i ↦ (x i).ofConv a) := by
  simp only [isBounded_iff_forall_norm_le, Set.forall_mem_range] at h ⊢
  induction (hs.ge Algebra.mem_top : a ∈ Algebra.adjoin K s) using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap r => exact ⟨‖r‖, fun i ↦ by rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]⟩
  | add a b _ _ ha hb =>
    obtain ⟨C, hC⟩ := ha
    obtain ⟨D, hD⟩ := hb
    exact ⟨C + D, fun i ↦ by rw [map_add]; exact norm_add_le_of_le (hC i) (hD i)⟩
  | mul a b _ _ ha hb =>
    obtain ⟨C, hC⟩ := ha
    obtain ⟨D, hD⟩ := hb
    exact ⟨C * D, fun i ↦ by rw [map_mul]; exact norm_mul_le_of_le (hC i) (hD i)⟩

/-- The products of two bounded families of points of an affine monoid are bounded. -/
theorem isBounded_range_ofConv_mul [Bialgebra K A] {x y : ι → WithConv (A →ₐ[K] K)}
    (hx : ∀ a, Bornology.IsBounded (Set.range fun i ↦ (x i).ofConv a))
    (hy : ∀ a, Bornology.IsBounded (Set.range fun i ↦ (y i).ofConv a)) (a : A) :
    Bornology.IsBounded (Set.range fun i ↦ (x i * y i).ofConv a) := by
  simp only [isBounded_iff_forall_norm_le, Set.forall_mem_range] at hx hy ⊢
  choose C hC using hx
  choose D hD using hy
  -- if the comultiplication maps `a` to `∑ j, b j ⊗ c j`, then the value of `x * y` at `a` is `∑ j, x (b j) * y (c j)`
  let r := Coalgebra.Repr.arbitrary K a
  refine ⟨∑ j ∈ r.index, C (r.left j) * D (r.right j), fun i ↦ ?_⟩
  rw [AlgHom.convMul_apply, ← r.eq, map_sum]
  refine norm_sum_le_of_le _ fun j _ ↦ ?_
  rw [Algebra.TensorProduct.lift_tmul]
  exact norm_mul_le_of_le (hC _ i) (hD _ i)

/-- The inverses of a bounded family of points of an affine group are bounded. -/
theorem isBounded_range_ofConv_inv [HopfAlgebra K A] {x : ι → WithConv (A →ₐ[K] K)}
    (hx : ∀ a, Bornology.IsBounded (Set.range fun i ↦ (x i).ofConv a)) (a : A) :
    Bornology.IsBounded (Set.range fun i ↦ (x i)⁻¹.ofConv a) := by
  simpa only [WithConv.algHom_inv_apply] using hx (HopfAlgebra.antipode K a)

end Points

/-! ### Bounded parameters -/

namespace LParameter

/-- A parameter over a normed field `K` is **bounded** if every regular function `h` on `D` is bounded on its values. -/
def IsBounded {K : Type u} [NormedField K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type*} [Group Q]
    [TopologicalSpace Q] {ρ : Q →* Aut H.obj} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {η : Γ →ₜ* Q}
    (φ : LParameter ρ η K) : Prop :=
  ∀ h : H, Bornology.IsBounded (Set.range fun γ ↦ (φ γ).ofConv h)

section

variable {K : Type u} [NormedField K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type u} [Group Q] [Finite Q]
  [TopologicalSpace Q] {ρ : Q →* Aut H.obj} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {η : Γ →ₜ* Q}
  {φ : LParameter ρ η K}

/-- A parameter `φ` is bounded if and only if every regular function on `D ⋊ Δ` is bounded on the points
`(φ γ, η γ)`. -/
private theorem isBounded_iff_semidirectPointHom :
    IsBounded φ ↔ ∀ c : (action ρ).coordinateHopfAlgebra,
      Bornology.IsBounded (Set.range fun γ ↦ (semidirectPointHom φ γ).ofConv c) := by
  simp only [semidirectPointHom_apply]
  refine ⟨fun h c ↦ ?_, fun h x ↦ ?_⟩
  · refine (Bornology.isBounded_iUnion.2 fun q ↦ h (ConstantGroup.semidirectProductAlgEquiv ρ c q)).subset ?_
    rintro _ ⟨γ, rfl⟩
    exact Set.mem_iUnion.2 ⟨η γ, γ, (ConstantGroup.ofConv_semidirectPoint_apply ρ ⟨φ γ, η γ⟩ c).symm⟩
  · refine (h ((ConstantGroup.semidirectProductAlgEquiv ρ).symm fun _ ↦ x)).subset ?_
    rintro _ ⟨γ, rfl⟩
    refine ⟨γ, (ConstantGroup.ofConv_semidirectPoint_apply ρ _ _).trans ?_⟩
    rw [AlgEquiv.apply_symm_apply]

/-- A parameter is bounded if a closed immersion of `D ⋊ Δ` in `GL_n` maps it to a bounded representation. -/
private theorem isBounded_of_toGL (e : GeneralLinear.ClosedImmersion K (action ρ).coordinateHopfAlgebra)
    (h : ∀ (f : Module.Dual K (Fin e.dim → K)) (v : Fin e.dim → K),
      ∃ C, ∀ γ, ‖f (Representation.ofGL (toGL φ e.coord) γ v)‖ ≤ C) : IsBounded φ := by
  have h₁ (i j : Fin e.dim) : ∃ C, ∀ γ, ‖(toGL φ e.coord γ).val i j‖ ≤ C := by
    obtain ⟨C, hC⟩ := h (LinearMap.proj i) (Pi.single j 1)
    refine ⟨C, fun γ ↦ ?_⟩
    simpa [Representation.ofGL_apply] using hC γ
  -- the entries of the matrices and of their inverses generate the coordinate ring
  refine isBounded_iff_semidirectPointHom.2 fun c ↦
    isBounded_range_ofConv_of_adjoin_eq_top (GeneralLinear.adjoin_range_entryFamily e.surjective) ?_ c
  rintro _ ⟨t, rfl⟩
  have h₂ (γ : Γ) : (semidirectPointHom φ γ).ofConv (GeneralLinear.entryFamily e.coord t) =
      (toGL φ e.coord γ).entriesAndInv t :=
    (congrFun (GeneralLinear.entriesAndInv_pointsMulEquiv_mapDomain e.coord _) t).symm
  simp only [h₂, isBounded_iff_forall_norm_le, Set.forall_mem_range]
  obtain ⟨i, j⟩ | ⟨i, j⟩ := t
  · simpa only [Matrix.GeneralLinearGroup.entriesAndInv_inl] using h₁ i j
  · obtain ⟨C, hC⟩ := h₁ i j
    exact ⟨C, fun γ ↦ by rw [Matrix.GeneralLinearGroup.entriesAndInv_inr, ← map_inv]; exact hC γ⁻¹⟩

/-- If the Zariski closures of the images of `Γ` and of a subgroup `P` have the same identity component, then the
elements of `Γ` with image in the Zariski closure of the image of `P` form a subgroup of finite index. -/
private theorem finiteIndex_comap_subgroupPoints_zariskiClosureOn {P : Subgroup Γ}
    (h : (zariskiClosure φ).identityComponent = (zariskiClosureOn φ P).identityComponent) :
    ((subgroupPoints (zariskiClosureOn φ P)).comap (semidirectPointHom φ)).FiniteIndex := by
  have h₁ : (subgroupPoints (zariskiClosure φ)).comap (semidirectPointHom φ) = ⊤ :=
    eq_top_iff.2 fun γ _ ↦ semidirectPointHom_mem_subgroupPoints_zariskiClosure φ γ
  have h₂ : (subgroupPoints (zariskiClosure φ).identityComponent).IsFiniteRelIndex
      (subgroupPoints (zariskiClosure φ)) :=
    HopfIdeal.isFiniteRelIndex_quotientPointsSubgroup_identityComponent (H := semidirectGroup ρ) (zariskiClosure φ)
  have h₃ := h₂.comap (semidirectPointHom φ)
  rw [h₁, Subgroup.isFiniteRelIndex_top_iff, h] at h₃
  exact Subgroup.finiteIndex_of_le <|
    Subgroup.comap_mono (subgroupPoints_antitone (HopfIdeal.le_identityComponent (zariskiClosureOn φ P)))

/-- The restriction of a parameter to a subgroup `P` has a semisimple connected monodromy group if `φ` has and the
Zariski closures of the images of `Γ` and of `P` have the same identity component. -/
private theorem semisimple_comap {P : Subgroup Γ}
    (h : (zariskiClosure φ).identityComponent = (zariskiClosureOn φ P).identityComponent)
    (hφ : semisimpleCommHopfAlgProperty K (connectedMonodromyGroup φ)) :
    semisimpleCommHopfAlgProperty K (connectedMonodromyGroup (φ.comap ⟨P.subtype, continuous_subtypeVal⟩)) := by
  rw [connectedMonodromyGroup, h] at hφ
  rwa [connectedMonodromyGroup, zariskiClosure_comap_subtype]

/-- The representation of the restriction of a parameter to a subgroup is the restriction of its representation. -/
private theorem ofGL_toGL_comap (φ : LParameter ρ η K) (P : Subgroup Γ) {n : ℕ}
    (r : GeneralLinear.coordinateHopfAlgebra K n →ₐc[K] (action ρ).coordinateHopfAlgebra) :
    Representation.ofGL (toGL (φ.comap ⟨P.subtype, continuous_subtypeVal⟩) r) =
      (Representation.ofGL (toGL φ r)).comp P.subtype :=
  (congrArg _ (MonoidHom.ext fun γ ↦ toGL_comap_apply _ φ r γ)).trans (Representation.ofGL_comp (toGL φ r) P.subtype)

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {H : FiniteTypeCommHopfAlgCat.{0, 0} (PadicAlgCl ℓ)} {Q : Type} [Group Q] [Finite Q]
  [TopologicalSpace Q] [DiscreteTopology Q] {ρ : Q →* Aut H.obj} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  [WeaklyLocallyCompactSpace Γ] {η : Γ →ₜ* Q} {φ : LParameter ρ η (PadicAlgCl ℓ)}

/-- **Parameters with a semisimple geometric monodromy group are bounded.** Let `deg : Γ → ℤ` be a homomorphism with a
compact kernel. Let the Zariski closure of the image of `φ` have a semisimple identity component, and let the Zariski
closure of the image of the kernel of `deg` have the same identity component. Then `φ` is bounded. -/
theorem isBounded_of_semisimple {deg : Γ →* Multiplicative ℤ} (hP : IsCompact (deg.ker : Set Γ))
    (hφ : semisimpleCommHopfAlgProperty (PadicAlgCl ℓ) (connectedMonodromyGroup φ))
    (h : (zariskiClosure φ).identityComponent = (zariskiClosureOn φ deg.ker).identityComponent) : IsBounded φ := by
  obtain ⟨e⟩ : Nonempty (GeneralLinear.ClosedImmersion (PadicAlgCl ℓ) (action ρ).coordinateHopfAlgebra) :=
    inferInstance
  -- the elements of `Γ` with image in the Zariski closure of the image of the kernel `P` of `deg`
  let N := (subgroupPoints (zariskiClosureOn φ deg.ker)).comap (semidirectPointHom φ)
  have : N.FiniteIndex := finiteIndex_comap_subgroupPoints_zariskiClosureOn h
  refine isBounded_of_toGL e (exists_norm_le_of_isSemisimpleRepresentation (P := deg.ker) (N := N)
    ?_ (fun f v ↦ ?_) (fun W γ hγ v hv ↦ ?_) ?_)
  · -- the representation of `P` is semisimple
    rw [← ofGL_toGL_comap]
    exact isSemisimpleRepresentation_toGL (semisimple_comap h hφ).reductive e.coord
  · -- the image of `P` is compact
    have hc : Continuous fun γ ↦ f (Representation.ofGL (toGL φ e.coord) γ v) := by
      simp only [ofGL_toGL_apply]
      exact (LinearMap.continuous_on_pi f).comp
        ((Units.continuous_val.comp (continuous_toGL φ e.coord)).matrix_mulVec continuous_const)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hP.image hc).isBounded
    exact ⟨C, fun p hp ↦ hC _ (Set.mem_image_of_mem _ hp)⟩
  · -- the elements of `N` map the subspaces that are stable under `P` to themselves
    rw [ofGL_toGL_apply]
    refine mulVec_mem_of_mem_subgroupPoints_zariskiClosure (r := e.coord) (W := W.toSubmodule)
      (φ := φ.comap ⟨deg.ker.subtype, continuous_subtypeVal⟩) (fun p w hw ↦ ?_) ?_ hv
    · rw [← ofGL_toGL_apply, ofGL_toGL_comap]
      exact W.apply_mem_toSubmodule p hw
    · rw [zariskiClosure_comap_subtype]
      exact hγ
  · -- the determinants of `N` on stable subspaces are roots of unity
    rw [← ofGL_toGL_comap]
    intro W γ
    obtain ⟨m, hm, hW⟩ := exists_det_pow_eq_one
      (semisimple_comap (identityComponent_zariskiClosureOn_eq_of_finiteIndex φ N).symm hφ) e.coord W
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne', ← norm_pow, hW, norm_one]

end LParameter

end Functoriality
