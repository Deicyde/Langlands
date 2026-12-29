/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import Functoriality.Group.MaximalTorus.Coordinates
import Functoriality.Group.MaximalTorus.FiniteField
import Functoriality.Group.RootSpaces.Borel
import Functoriality.Group.RootSpaces.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange

/-!
# A regular cocharacter over a finite field

A connected reductive group `G` over a finite field `κ` has a cocharacter `ψ` over `κ` whose centralizer `Z(ψ)` is a
maximal torus over the algebraic closure of `κ`.

## The proof

Let `B` be a Borel subgroup over `κ` and `T` a maximal torus in it over `κ`. Over the algebraic closure `B = P(ψ₀)` for
a cocharacter `ψ₀` of `T`. No root is zero on `ψ₀`, and the positive ones are the weights of `T` on the Lie algebra of
`B`. The Frobenius permutes the cocharacters of `T`, with finite orbits, and it preserves `B`. So all cocharacters in
the orbit of `ψ₀` have the same sign on a given root. Their sum `ψ` is a cocharacter over `κ`, and it has this sign too.
Hence no root is zero on `ψ`, and `Z(ψ) = T`.

A cocharacter of `T` over the algebraic closure is a homomorphism from the group of characters of `T` to `ℤ`. The
Frobenius acts on the characters, and the lemmas of this file translate this action into the action on cocharacters of
`G`. A cocharacter of `G` over the algebraic closure that is fixed by the Frobenius is defined over `κ`.
-/

@[expose] public section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace Functoriality

universe u

/-! ### Automorphisms of the scalars -/

section Scalars

variable {F K L : Type u} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]

/-- An isomorphism `e : K ≃ L` over `F` carries `P(l)` to `P(l')`, if it carries the cocharacter `l` to `l'`. -/
private theorem mapBaseChangeHopfIdeal_parabolicDefiningHopfIdeal {G : FiniteTypeCommHopfAlgCat.{u, u} F}
    (e : K ≃ₐ[F] L) {l : K ⊗[F] G.obj →ₐc[K] LaurentPolynomial K} {l' : L ⊗[F] G.obj →ₐc[L] LaurentPolynomial L}
    (h : ∀ x, l' (1 ⊗ₜ x) = AddMonoidAlgebra.mapRingEquiv ℤ e.toRingEquiv (l (1 ⊗ₜ x))) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal (H := G.obj) e (Cocharacter.parabolicDefiningHopfIdeal l) =
      Cocharacter.parabolicDefiningHopfIdeal l' := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  have : IsScalarTower F K L := .of_algebraMap_eq fun a ↦ (e.commutes a).symm
  let t := FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := K) F L G).inv
  have ht : Function.Bijective t :=
    ConcreteCategory.bijective_of_isIso (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := K) F L G).inv
  have hl : (l.baseChangeCocharacter L).comp t = l' := by
    refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_))
    have hx : t (1 ⊗ₜ x) = (1 : L) ⊗ₜ[K] ((1 : K) ⊗ₜ[F] x) :=
      FiniteTypeCommHopfAlgCat.baseChangeTowerIso_inv_apply (E := K) F L G 1 x
    change ((l.baseChangeCocharacter L).comp t) (1 ⊗ₜ x) = l' (1 ⊗ₜ x)
    rw [BialgHom.comp_apply, hx, BialgHom.baseChangeCocharacter_tmul, one_smul, h]
    ext n
    simp [Algebra.ofId_apply, RingHom.algebraMap_toAlgebra]
  rw [FiniteTypeCommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso e fun _ ↦ rfl,
    Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal, ← hl,
    BialgHom.parabolicDefiningHopfIdeal_eq_map_of_surjective t ht.2 (l.baseChangeCocharacter L)]
  exact HopfIdeal.comapOfSurjective_map_of_bijective _ _ ht

/-- An automorphism `σ` of `K` carries the cocharacter `ψ` of `T` to the cocharacter `χ ↦ ψ (σ⁻¹ • χ)`. -/
private theorem scalarConjCocharacter_cocharacter {H A : Type u} [CommRing H] [HopfAlgebra F H] [CommRing A]
    [HopfAlgebra F A] (f : H →ₐc[F] A)
    (hK : Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[F] A))) = ⊤) (σ : K ≃ₐ[F] K)
    {ψ ψ' : GroupLike K (K ⊗[F] A) →* Multiplicative ℤ} (hψ : ∀ χ, ψ' (σ • χ) = ψ χ) :
    ((f.characterRestriction hK).cocharacter ψ).scalarConjCocharacter σ =
      (f.characterRestriction hK).cocharacter ψ' := by
  let t := Bialgebra.TensorProduct.map (BialgHom.id K K) f
  let ev := GroupLike.evaluationBialgEquiv K (K ⊗[F] A) hK
  -- the restriction of functions to `T`, followed by a cocharacter `m φ` of `T`
  have hf : f.characterRestriction hK = ev.symm.toBialgHom.comp t := BialgHom.ext fun x ↦
    (f.characterRestriction_eq_iff hK).mpr <| by
      rw [BialgHom.comp_apply, ← GroupLike.evaluationBialgEquiv_apply K (K ⊗[F] A) hK]
      exact (ev.apply_symm_apply _).symm
  let m (φ : GroupLike K (K ⊗[F] A) →* Multiplicative ℤ) : K ⊗[F] A →ₐc[K] LaurentPolynomial K :=
    ev.symm.toBialgHom.cocharacter φ
  have hm (φ : GroupLike K (K ⊗[F] A) →* Multiplicative ℤ) (χ : GroupLike K (K ⊗[F] A)) :
      m φ χ.val = AddMonoidAlgebra.single (φ χ).toAdd 1 := by
    have h₁ : m φ = ((BialgHom.id K _).cocharacter φ).comp ev.symm.toBialgHom :=
      (BialgHom.cocharacter_id_comp _ _).symm
    have h₂ : ev.symm.toBialgHom χ.val = MonoidAlgebra.single χ 1 :=
      GroupLike.evaluationBialgEquiv_symm_val K (K ⊗[F] A) hK χ
    rw [h₁, BialgHom.comp_apply, h₂, BialgHom.cocharacter_id_single]
  -- the characters span the ring of functions on `T`
  have key : (m ψ).scalarConjCocharacter σ = m ψ' := by
    refine BialgHom.ext fun x ↦ LinearMap.congr_fun (LinearMap.ext_on
      (f := ((m ψ).scalarConjCocharacter σ).toAlgHom.toLinearMap) (g := (m ψ').toAlgHom.toLinearMap) hK ?_) x
    rintro _ ⟨χ, rfl⟩
    obtain ⟨χ, rfl⟩ := MulAction.surjective σ χ
    have h₁ : (m ψ).scalarConjCocharacter σ (σ • χ).val = m ψ χ.val := by
      rw [ScalarAut.val_smul]
      exact BialgHom.scalarConjCocharacter_smul_of_isGroupLikeElem σ _ χ.isGroupLikeElem_val
    refine h₁.trans ?_
    rw [hm, ← hψ, ← hm]
    rfl
  rw [hf, ← BialgHom.cocharacter_comp, ← BialgHom.cocharacter_comp, BialgHom.scalarConjCocharacter_comp,
    BialgHom.scalarConj_baseChange]
  exact congrArg (BialgHom.comp · t) key

/-- A cocharacter over `K` that is fixed by an automorphism with the fixed field `F` is defined over `F`. -/
private theorem exists_baseChangeCocharacter_eq {H : Type u} [CommRing H] [HopfAlgebra F H] {σ : K ≃ₐ[F] K}
    (hσ : {x | σ x = x} = Set.range (algebraMap F K)) {l : K ⊗[F] H →ₐc[K] LaurentPolynomial K}
    (hl : l.scalarConjCocharacter σ = l) :
    ∃ l₀ : H →ₐc[F] LaurentPolynomial F, l₀.baseChangeCocharacter K = l := by
  obtain ⟨l₁, hl₁⟩ := (BialgHom.scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter F
    (algebraMap F K).injective hσ l).mp hl
  refine ⟨l₁.comp (Bialgebra.TensorProduct.lid F H).symm.toBialgHom, ?_⟩
  rw [← hl₁]
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_))
  simp

/-- An automorphism of the algebraic closure acts with finite order on the characters of a torus. -/
private theorem exists_pow_smul_eq {A : FiniteTypeCommHopfAlgCat.{u, u} F} (hA : torusCommHopfAlgProperty F A)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    ∃ m : ℕ, 0 < m ∧ ∀ χ : CommHopfAlgCat.geometricCharacterGroup A.obj, σ ^ m • χ = χ := by
  obtain ⟨E, hE⟩ := (hA.multiplicativeType F _).exists_finiteGalois_groupLikeSpanned_baseChange
  refine ⟨orderOf (AlgEquiv.restrictNormalHom E σ), orderOf_pos _, fun χ ↦ ?_⟩
  refine Additive.ofMul.injective (CommHopfAlgCat.smul_eq_self_of_split hE (σ := σ ^ _) (fun a ↦ ?_) (.ofMul χ))
  have h : AlgEquiv.restrictNormalHom E (σ ^ orderOf (AlgEquiv.restrictNormalHom E σ)) = 1 := by
    rw [map_pow, pow_orderOf_eq_one]
  have h' := AlgEquiv.restrictNormal_commutes (σ ^ orderOf (AlgEquiv.restrictNormalHom E σ)) E a
  exact h'.symm.trans (congrArg _ (DFunLike.congr_fun h a))

end Scalars

/-- Renaming the characters of a diagonalizable group does not change its cocharacters. -/
private theorem cocharacter_domCongr_comp {R H M N : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [CommGroup M]
    [CommGroup N] (c : M ≃* N) (π : H →ₐc[R] MonoidAlgebra R M) (ψ : M →* Multiplicative ℤ) :
    ((MonoidAlgebra.domCongrBialgEquiv R R c).toBialgHom.comp π).cocharacter (ψ.comp c.symm.toMonoidHom) =
      π.cocharacter ψ := by
  rw [← BialgHom.cocharacter_id_comp, ← BialgHom.cocharacter_id_comp π, ← BialgHom.comp_assoc]
  congr 1
  exact MonoidAlgebra.bialgHom_ext (fun χ ↦ by simp [-BialgHom.cocharacter_id_comp]) (Subsingleton.elim _ _)

/-! ### The sum of an orbit -/

/-- Let `s` be an element of a group that acts on the abelian group `M`, such that `s ^ m` acts trivially. For every
`ψ : M → ℤ`, the sum of the maps `χ ↦ ψ (s ^ n • χ)` with `n < m` is fixed by `s`. -/
private theorem exists_pairing_eq_sum {Γ M : Type*} [Group Γ] [CommGroup M] [MulDistribMulAction Γ M] (s : Γ) {m : ℕ}
    (hm : ∀ χ : M, s ^ m • χ = χ) (ψ : M →* Multiplicative ℤ) :
    ∃ ψ' : M →* Multiplicative ℤ, (∀ χ, ψ' (s • χ) = ψ' χ) ∧ ∀ χ, DiagonalizableGroup.pairing χ ψ' =
      ∑ n ∈ Finset.range m, DiagonalizableGroup.pairing (s ^ n • χ) ψ := by
  let ψ' : M →* Multiplicative ℤ := ∏ n ∈ Finset.range m, ψ.comp (MulDistribMulAction.toMonoidHom M (s ^ n))
  have h (χ : M) : ψ' χ = ∏ n ∈ Finset.range m, ψ (s ^ n • χ) := by
    simp [ψ']
  refine ⟨ψ', fun χ ↦ ?_, fun χ ↦ ?_⟩
  · have h₁ := (Finset.prod_range_succ (fun n ↦ ψ (s ^ n • χ)) m).symm.trans
      (Finset.prod_range_succ' (fun n ↦ ψ (s ^ n • χ)) m)
    rw [hm, pow_zero, one_smul] at h₁
    rw [h, h, mul_right_cancel h₁]
    exact Finset.prod_congr rfl fun n _ ↦ by rw [pow_succ, mul_smul]
  · rw [DiagonalizableGroup.pairing_def, h, toAdd_prod]
    exact Finset.sum_congr rfl fun n _ ↦ (DiagonalizableGroup.pairing_def _ _).symm

/-! ### Cocharacters of a maximal torus over the algebraic closure -/

section Torus

variable {F : Type u} [Field F] {G : FiniteTypeCommHopfAlgCat.{u, u} F} {T : HopfIdeal F G.obj}

/-- The restriction to a torus `T` of the functions on `G`, over the algebraic closure. The functions on `T` are written
as linear combinations of the characters of `T` over the algebraic closure. -/
private noncomputable abbrev torusRestriction
    (hT : torusCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.quotient G T)) :
    AlgebraicClosure F ⊗[F] G.obj →ₐc[AlgebraicClosure F] MonoidAlgebra (AlgebraicClosure F)
      (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj T)) :=
  (CommHopfAlgCat.mkQuotient G.obj T).hom.characterRestriction
    (hT.multiplicativeType F _).span_groupLike_algebraicClosure_eq_top

/-- Let `T` be a maximal torus. If no root is zero on the cocharacter `ψ` of `T`, then `Z(ψ) = T`. Every Borel subgroup
that contains `T` is `P(ψ)` for such a cocharacter `ψ`. -/
private theorem leviDefiningHopfIdeal_eq_and_exists_eq (hG : reductiveCommHopfAlgProperty F G)
    (hT : torusCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.quotient G T))
    (hT' : HopfIdeal.IsMaximalTorus (AlgebraicClosure F)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) T)) :
    (∀ ψ, (∀ α ∈ Derivation.nontrivialAdjointWeights (torusRestriction hT), DiagonalizableGroup.pairing α ψ ≠ 0) →
      Cocharacter.leviDefiningHopfIdeal ((torusRestriction hT).cocharacter ψ) =
        CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) T) ∧
    ∀ B, HopfIdeal.IsBorelOverAlgClosed (AlgebraicClosure F)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G) B →
      B ≤ CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) T →
        ∃ ψ, (∀ α ∈ Derivation.nontrivialAdjointWeights (torusRestriction hT), DiagonalizableGroup.pairing α ψ ≠ 0) ∧
          B = Cocharacter.parabolicDefiningHopfIdeal ((torusRestriction hT).cocharacter ψ) := by
  -- coordinates `S` of the torus, which rename its characters by the isomorphism `c`
  obtain ⟨r, S, c, hS, hST⟩ := exists_splitMaximalTorus_characterRestriction hT hT'
  have hG' := hG.baseChange (K := AlgebraicClosure F)
  have hπ (ψ) : S.coordinateMap.hom.cocharacter (ψ.comp c.symm.toMonoidHom) =
      (torusRestriction hT).cocharacter ψ := by
    rw [hS]
    exact cocharacter_domCongr_comp c (torusRestriction hT) ψ
  have hroots (α) : c α ∈ Derivation.nontrivialAdjointWeights S.coordinateMap.hom ↔
      α ∈ Derivation.nontrivialAdjointWeights (torusRestriction hT) := by
    rw [hS, Derivation.mem_nontrivialAdjointWeights, Derivation.mem_nontrivialAdjointWeights,
      Derivation.adjointWeightSpace_domCongr, Ne, EmbeddingLike.map_eq_one_iff]
  refine ⟨fun ψ hψ ↦ ?_, fun B hB hBT ↦ ?_⟩
  · rw [← hπ, ← hST]
    refine leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hG' S fun α hα ↦ ?_
    obtain ⟨α, rfl⟩ := c.surjective α
    simpa [DiagonalizableGroup.pairing_def] using hψ α ((hroots α).mp hα)
  · obtain ⟨φ, hφ, rfl⟩ := exists_eq_parabolicDefiningHopfIdeal_cocharacter hG' S hB (hST ▸ hBT)
    refine ⟨φ.comp c.toMonoidHom, fun α hα ↦ ?_, ?_⟩
    · simpa [DiagonalizableGroup.pairing_def] using hφ (c α) ((hroots α).mpr hα)
    · rw [← hπ]
      congr
      ext
      simp

/-- If `P(ψ)` is defined over `F`, then the signs of the values of `ψ` on the roots do not change under the
automorphisms of the algebraic closure. -/
private theorem pairing_smul_nonneg_iff (hG : reductiveCommHopfAlgProperty F G)
    (hT : torusCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.quotient G T)) {B : HopfIdeal F G.obj}
    {ψ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj T) →* Multiplicative ℤ}
    (hB : CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) B =
      Cocharacter.parabolicDefiningHopfIdeal ((torusRestriction hT).cocharacter ψ))
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    {α : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj T)}
    (hα : α ∈ Derivation.nontrivialAdjointWeights (torusRestriction hT)) :
    0 ≤ DiagonalizableGroup.pairing (σ • α) ψ ↔ 0 ≤ DiagonalizableGroup.pairing α ψ := by
  have hG' := hG.baseChange (K := AlgebraicClosure F)
  have := hG'.smooth
  have := hG'.geometricallyConnected.connectedSpace
  -- `σ⁻¹` carries `ψ` to `ψ'`, and it preserves `B`, so `P(ψ') = P(ψ)`
  let ψ' := ψ.comp (MulDistribMulAction.toMonoidHom _ σ)
  have h₁ : ((torusRestriction hT).cocharacter ψ).scalarConjCocharacter σ⁻¹ = (torusRestriction hT).cocharacter ψ' :=
    scalarConjCocharacter_cocharacter _ _ σ⁻¹ fun χ ↦ congrArg ψ (smul_inv_smul σ χ)
  have h₂ : Cocharacter.parabolicDefiningHopfIdeal ((torusRestriction hT).cocharacter ψ') =
      Cocharacter.parabolicDefiningHopfIdeal ((torusRestriction hT).cocharacter ψ) := by
    rw [← h₁, ← mapBaseChangeHopfIdeal_parabolicDefiningHopfIdeal σ⁻¹
      (BialgHom.scalarConjCocharacter_one_tmul σ⁻¹ _), ← hB]
    exact CommHopfAlgCat.mapBaseChangeHopfIdeal_baseChangeHopfIdeal σ⁻¹ B
  have h₃ : DiagonalizableGroup.pairing (σ • α) ψ = DiagonalizableGroup.pairing α ψ' := by
    simp [DiagonalizableGroup.pairing_def, ψ']
  rw [h₃]
  exact ⟨(BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff
      (H := FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G) _ ψ' ψ).mp h₂.ge α hα,
    (BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff
      (H := FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G) _ ψ ψ').mp h₂.le α hα⟩

end Torus

/-- **A regular cocharacter over a finite field.** A connected reductive group over a finite field `κ` has a cocharacter
over `κ` whose centralizer is a maximal torus over the algebraic closure. -/
theorem exists_isMaximalTorus_leviDefiningHopfIdeal {κ : Type u} [Field κ] [Finite κ]
    {G : FiniteTypeCommHopfAlgCat.{u, u} κ} (hG : reductiveCommHopfAlgProperty κ G) :
    ∃ ψ : G →ₐc[κ] LaurentPolynomial κ, HopfIdeal.IsMaximalTorus (AlgebraicClosure κ)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure κ) G).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure κ) (Cocharacter.leviDefiningHopfIdeal ψ)) := by
  have := Fintype.ofFinite κ
  -- a Borel subgroup `B` and a maximal torus `T` in it, and a cocharacter `ψ₀` of `T` with `B = P(ψ₀)`
  obtain ⟨B, T, hBT, hB, hT'⟩ := exists_isBorelOver_le_isMaximalTorus hG.geometricallyConnected
  have hT : torusCommHopfAlgProperty κ (FiniteTypeCommHopfAlgCat.quotient G T) :=
    hT'.of_baseChange_of_isAlgebraic.torus
  obtain ⟨hZ, hP⟩ := leviDefiningHopfIdeal_eq_and_exists_eq hG hT hT'
  obtain ⟨ψ₀, hψ₀, hBψ₀⟩ := hP _ (hB.geometricFiber (AlgebraicClosure κ)) (CommHopfAlgCat.baseChangeHopfIdeal_mono hBT)
  -- the sum `ψ` of the orbit of `ψ₀` under the Frobenius has the same signs on the roots
  let σ := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic κ (AlgebraicClosure κ)
  obtain ⟨m, hm, hσm⟩ := exists_pow_smul_eq hT σ
  obtain ⟨ψ, hσψ, hψ⟩ := exists_pairing_eq_sum σ hσm ψ₀
  have hreg : ∀ α ∈ Derivation.nontrivialAdjointWeights (torusRestriction hT),
      DiagonalizableGroup.pairing α ψ ≠ 0 := by
    intro α hα
    have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
    have hsign (n : ℕ) := pairing_smul_nonneg_iff hG hT hBψ₀ (σ ^ n) hα
    have hweight (n : ℕ) : DiagonalizableGroup.pairing (σ ^ n • α) ψ₀ ≠ 0 :=
      hψ₀ _ ((BialgHom.smul_mem_nontrivialAdjointWeights_iff _ _ (σ ^ n) α).mpr hα)
    rw [hψ]
    rcases (hψ₀ α hα).lt_or_gt with h | h
    · exact (Finset.sum_neg (fun n _ ↦ not_le.mp fun h' ↦ h.not_ge ((hsign n).mp h')) hne).ne
    · exact (Finset.sum_pos (fun n _ ↦ ((hsign n).mpr h.le).lt_of_ne' (hweight n)) hne).ne'
  -- it is fixed by the Frobenius, so it is defined over `κ`
  have hσ : {x | σ x = x} = Set.range (algebraMap κ (AlgebraicClosure κ)) := by
    ext x
    rw [← FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap, Nat.card_eq_fintype_card]
    rfl
  obtain ⟨l, hl⟩ := exists_baseChangeCocharacter_eq hσ
    (show ((torusRestriction hT).cocharacter ψ).scalarConjCocharacter σ = (torusRestriction hT).cocharacter ψ from
      scalarConjCocharacter_cocharacter _ _ σ hσψ)
  refine ⟨l, ?_⟩
  rwa [Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal, hl, hZ ψ hreg]

end Functoriality
