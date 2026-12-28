/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.LieGraph
public import Functoriality.Lemmas.PinnedLieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex
import TauCeti.Algebra.AlgebraicGroup.Pinning.UnipotentRadical
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.Lie.Presentation.Serre.Injective
import TauCeti.Algebra.Lie.Prod

/-!
# Pinned groups with the same root datum are isomorphic

Let `G` and `G'` be connected reductive groups over an algebraically closed field of characteristic zero, each with a
pinning: a maximal torus, a Borel subgroup that contains it, and a root vector for every simple root. If the characters
of the two tori can be identified so that the simple roots and the simple coroots agree, then there is an isomorphism
`G ≅ G'` that respects the pinnings and this identification (`IsPinnedBy.exists_iso_of_addEquiv`). It is the only one,
by `comapOfIso_injective` in `Functoriality/Lemmas/PinnedAutomorphisms.lean`. Together these are the isomorphism theorem
for pinned reductive groups over such a field.

*Proof.*

* The derived algebras of the two Lie algebras are semisimple with the same Cartan matrix. By Serre's theorem there is
  an isomorphism between them that respects the simple coroots and the root vectors
  (`IsPinnedBy.exists_derived_lieEquiv`). TauCeti has this as `LieAlgebra.Basis.lieEquivOfCartanMatrixEq`.
* A reductive Lie algebra is the direct sum of its centre and its derived algebra. The centre consists of the tangent
  vectors of the torus on which all simple roots vanish. So the isomorphism extends to the whole Lie algebras, and it
  can be chosen so that it respects all tangent vectors of the tori (`IsPinnedBy.exists_lieEquiv`).
* By `exists_iso_of_lieEquiv` it is the differential of an isomorphism of the groups.
* A Borel subgroup that contains the maximal torus is determined by its simple roots (`borel_eq_of_isSimpleRoot_iff`),
  because it is connected and its Lie algebra is spanned by the Lie algebra of the torus and the root spaces of the
  positive roots. So the isomorphism respects the Borel subgroups.

## References

* B. Conrad, *Reductive group schemes* (2014), Theorem 6.1.17: the isomorphism theorem, over any base.
* M. Demazure, *Groupes réductifs : unicité des groupes épinglés*, SGA 3, Exposé XXIII, Théorème 4.1: the uniqueness
  theorem for pinned reductive groups in general.
* J. E. Humphreys, *Introduction to Lie algebras and representation theory* (1972), §18.3: Serre's theorem.
-/

@[expose] public section

open CategoryTheory Module TauCeti

universe u

namespace Functoriality

attribute [local instance] Derivation.adjointComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A A' : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k A] [Algebra.FiniteType k A'] {r : ℕ}

/-! ### The isomorphism of the Lie algebras -/

namespace IsPinnedBy

variable {S : Type*} [Finite S]
  {T : SplitMaximalTorus k A r} {B : HopfIdeal k A} {T' : SplitMaximalTorus k A' r} {B' : HopfIdeal k A'}
  {a : S → ULift.{u} (Fin r) →₀ ℤ} {c : S → (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ}
  {e : S → Dual k (Bialgebra.CotangentSpace k A)} {e' : S → Dual k (Bialgebra.CotangentSpace k A')}

local notation "𝔤" => Dual k (Bialgebra.CotangentSpace k A)
local notation "𝔤'" => Dual k (Bialgebra.CotangentSpace k A')

/-- Two pinned groups with the same simple roots and coroots have isomorphic derived Lie algebras. -/
theorem exists_derived_lieEquiv (h : IsPinnedBy T B a c e) (h' : IsPinnedBy T' B' a c e') :
    ∃ ψ : LieAlgebra.derivedSeries k 𝔤 1 ≃ₗ⁅k⁆ LieAlgebra.derivedSeries k 𝔤' 1,
      (∀ i (x : LieAlgebra.derivedSeries k 𝔤 1), (x : 𝔤) = cocharacterLie T (c i) →
        (ψ x : 𝔤') = cocharacterLie T' (c i)) ∧
      ∀ i (x : LieAlgebra.derivedSeries k 𝔤 1), (x : 𝔤) = e i → (ψ x : 𝔤') = e' i := by
  have := h.reductive.hasCentralRadical_dual_cotangentSpace
  have := h'.reductive.hasCentralRadical_dual_cotangentSpace
  obtain ⟨C, b, hbA, hbh, hbe⟩ := h.exists_lieBasis
  obtain ⟨C', b', hbA', hbh', hbe'⟩ := h'.exists_lieBasis
  refine ⟨b.lieEquivOfCartanMatrixEq b' (hbA.trans hbA'.symm), fun i x hx ↦ ?_, fun i x hx ↦ ?_⟩
  · obtain rfl : b.h i = x := Subtype.ext ((hbh i).trans hx.symm)
    rw [LieAlgebra.Basis.lieEquivOfCartanMatrixEq_h, hbh']
  · obtain rfl : b.e i = x := Subtype.ext ((hbe i).trans hx.symm)
    rw [LieAlgebra.Basis.lieEquivOfCartanMatrixEq_e, hbe']

/-- **Two pinned groups with the same simple roots and coroots have isomorphic Lie algebras.** The isomorphism respects
the maximal tori and the root vectors. -/
theorem exists_lieEquiv (h : IsPinnedBy T B a c e) (h' : IsPinnedBy T' B' a c e') :
    ∃ φ : 𝔤 ≃ₗ⁅k⁆ 𝔤', (∀ d, φ (torusLie T d) = torusLie T' d) ∧ ∀ i, φ (e i) = e' i := by
  have := h.reductive.hasCentralRadical_dual_cotangentSpace
  have := h'.reductive.hasCentralRadical_dual_cotangentSpace
  have := Fintype.ofFinite S
  obtain ⟨ψ, hψh, hψe⟩ := h.exists_derived_lieEquiv h'
  obtain ⟨ζ, hζ⟩ := h.exists_center_equiv
  obtain ⟨ζ', hζ'⟩ := h'.exists_center_equiv
  let ζc : LieAlgebra.center k 𝔤 ≃ₗ⁅k⁆ LieAlgebra.center k 𝔤' :=
    { ζ.symm.trans ζ' with
      map_lie' := fun {x y} ↦ by
        rw [trivial_lie_zero, trivial_lie_zero]
        exact (ζ.symm.trans ζ').map_zero }
  let φ := (centerDerivedEquiv k 𝔤).trans ((ζc.prodCongr ψ).trans (centerDerivedEquiv k 𝔤').symm)
  have hφ₁ (d : simpleKernel k a) : φ (torusLie T d) = torusLie T' d := by
    have h₁ : ζc (ζ d) = ζ' d := congrArg ζ' (ζ.symm_apply_apply d)
    rw [← hζ, ← hζ', LieEquiv.trans_apply, LieEquiv.trans_apply, centerDerivedEquiv_center, LieEquiv.prodCongr_apply,
      centerDerivedEquiv_symm_apply, map_zero, h₁]
    exact add_zero _
  have hφ₂ (x : LieAlgebra.derivedSeries k 𝔤 1) : φ x = ψ x := by
    rw [LieEquiv.trans_apply, LieEquiv.trans_apply, centerDerivedEquiv_derivedSeries, LieEquiv.prodCongr_apply,
      centerDerivedEquiv_symm_apply, map_zero]
    exact zero_add _
  refine ⟨φ, fun d ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨d₀, hd₀, g, rfl⟩ := h.exists_mem_simpleKernel_add_sum d
    rw [map_add, map_add, map_add, hφ₁ ⟨d₀, hd₀⟩, map_sum, map_sum, map_sum]
    refine congrArg (torusLie T' d₀ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_smul, map_smul, map_smul]
    exact congrArg (g i • ·) ((hφ₂ ⟨_, h.cocharacterLie_mem_derivedSeries i⟩).trans (hψh i _ rfl))
  · exact (hφ₂ ⟨e i, mem_derivedSeries_of_mem_adjointWeightSpace T (c := c i)
      (by rw [h.apply_self]; decide) (h.rootVector_mem i)⟩).trans (hψe i _ rfl)

end IsPinnedBy

/-! ### Borel subgroups with the same simple roots -/

/-- Let `B` be a Borel subgroup and `I` a closed subgroup, both containing the maximal torus `T`, and let all simple
roots for `B` be positive for `I`. Then `B` is contained in `I`. -/
theorem le_borel_of_isSimpleRoot {T : SplitMaximalTorus k A r} {B I : HopfIdeal k A}
    (hA : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k A)) (hB : B.IsBorelOver k A)
    (hBT : B ≤ T.definingIdeal) (hIT : I ≤ T.definingIdeal) (h : ∀ α, T.IsSimpleRoot B α → T.IsPositiveRoot I α) :
    I ≤ B := by
  have hpos {α} (hα : T.IsPositiveRoot B α) :
      ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α),
        Derivation.cotangentLinearEquiv (B := k) x ∈ I.lieSubalgebra (B := k) := by
    refine isPositiveRoot_induction hA hB hBT (p := fun α ↦
      ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α),
        Derivation.cotangentLinearEquiv (B := k) x ∈ I.lieSubalgebra (B := k)) (fun α hα ↦ ?_)
      (fun β γ hβ hγ hβγ h₁ h₂ x hx ↦ ?_) hα
    · exact ((T.isPositiveRoot_iff _ _).mp (h α hα)).2
    · have wβ := ((T.isPositiveRoot_iff _ _).mp hβ).1
      have wγ := ((T.isPositiveRoot_iff _ _).mp hγ).1
      have wβγ : Multiplicative.ofAdd β * Multiplicative.ofAdd γ ∈
        Derivation.nontrivialAdjointWeights T.coordinateMap.hom := ((T.isPositiveRoot_iff _ _).mp hβγ).1
      obtain ⟨u, hu, hu₀⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot ((Derivation.mem_nontrivialAdjointWeights ..).mp wβ).2
      obtain ⟨v, hv, hv₀⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot ((Derivation.mem_nontrivialAdjointWeights ..).mp wγ).2
      obtain ⟨b, rfl⟩ := exists_smul_eq_of_mem_adjointWeightSpace hA T wβγ
        (Derivation.lie_mem_adjointWeightSpace_mul hu hv)
        (lie_ne_zero_of_mem_adjointWeightSpace hA T wβ wγ wβγ hu hu₀ hv hv₀) hx
      rw [map_smul, Derivation.cotangentLinearEquiv_bracket]
      exact LieSubalgebra.smul_mem _ _ (LieSubalgebra.lie_mem _ (h₁ u hu) (h₂ v hv))
  refine HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected hB.isBorel.isBorelCandidate.geometricallyConnected
    (?_ : (B.lieSubalgebra (B := k)).toSubmodule ≤ (I.lieSubalgebra (B := k)).toSubmodule)
  rw [T.lieSubalgebra_eq_sup_iSup_isPositiveRoot hA hBT]
  refine sup_le (HopfIdeal.lieSubalgebra_antitone hIT) (Submodule.map_le_iff_le_comap.mpr ?_)
  exact iSup₂_le fun α hα x hx ↦ hpos hα x hx

/-- A Borel subgroup that contains the maximal torus is determined by its simple roots. -/
theorem borel_eq_of_isSimpleRoot_iff {T : SplitMaximalTorus k A r} {B B' : HopfIdeal k A}
    (hA : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k A)) (hB : B.IsBorelOver k A)
    (hB' : B'.IsBorelOver k A) (hBT : B ≤ T.definingIdeal) (hBT' : B' ≤ T.definingIdeal)
    (h : ∀ α, T.IsSimpleRoot B α ↔ T.IsSimpleRoot B' α) : B = B' :=
  le_antisymm (le_borel_of_isSimpleRoot hA hB' hBT' hBT fun α hα ↦ ((T.isSimpleRoot_iff _ _).mp ((h α).mpr hα)).1)
    (le_borel_of_isSimpleRoot hA hB hBT hBT' fun α hα ↦ ((T.isSimpleRoot_iff _ _).mp ((h α).mp hα)).1)

/-! ### The isomorphism of the groups -/

section Isomorphism

local notation "𝔤" => Dual k (Bialgebra.CotangentSpace k A)
local notation "𝔤'" => Dual k (Bialgebra.CotangentSpace k A')

variable {S : Type*} [Finite S] {T : SplitMaximalTorus k A r} {B : HopfIdeal k A} {T' : SplitMaximalTorus k A' r}
  {B' : HopfIdeal k A'} {a : S → ULift.{u} (Fin r) →₀ ℤ} {c : S → (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ}
  {e : S → Dual k (Bialgebra.CotangentSpace k A)} {e' : S → Dual k (Bialgebra.CotangentSpace k A')}

/-- **Two pinned groups with the same simple roots and coroots are isomorphic**, by an isomorphism that respects the
maximal tori with their coordinates, the Borel subgroups, and the root vectors of the simple roots. -/
theorem IsPinnedBy.exists_iso (h : IsPinnedBy T B a c e) (h' : IsPinnedBy T' B' a c e') :
    ∃ E : A' ≅ A, E.hom ≫ T.coordinateMap = T'.coordinateMap ∧ (∀ x, E.hom.hom x ∈ B ↔ x ∈ B') ∧
      ∀ i, Derivation.dualCotangentMap E.hom.hom (e i) = e' i := by
  obtain ⟨φ, hφT, hφe⟩ := h.exists_lieEquiv h'
  let ε : 𝔤 ≃ₗ⁅k⁆ Derivation k A (Bialgebra.CounitAlgebra k A k) := Derivation.cotangentDualLieEquiv
  let ε' : 𝔤' ≃ₗ⁅k⁆ Derivation k A' (Bialgebra.CounitAlgebra k A' k) := Derivation.cotangentDualLieEquiv
  obtain ⟨E, hET, hEφ⟩ := exists_iso_of_lieEquiv h.reductive h'.reductive T T' (ε.symm.trans (φ.trans ε')) fun d ↦ by
    rw [LieEquiv.trans_apply, LieEquiv.trans_apply, ← cotangentDualLieEquiv_torusLie, LieEquiv.symm_apply_apply, hφT,
      cotangentDualLieEquiv_torusLie]
  have hE (x : 𝔤) : Derivation.dualCotangentMap E.hom.hom x = φ x := by
    refine (Derivation.cotangentLinearEquiv (B := k)).injective ?_
    have h₁ := hEφ (ε x)
    rw [LieEquiv.trans_apply, LieEquiv.trans_apply, LieEquiv.symm_apply_apply, derivationCompLieHom_apply] at h₁
    rw [Derivation.cotangentLinearEquiv_dualCotangentMap, ← Derivation.cotangentDualLieEquiv_apply,
      ← Derivation.cotangentDualLieEquiv_apply]
    exact h₁
  refine ⟨E, hET, ?_, fun i ↦ (hE (e i)).trans (hφe i)⟩
  have hT : T.comapOfIso E = T' := SplitMaximalTorus.ext ((T.comapOfIso_coordinateMap E).trans hET)
  have hB : B.comapOfSurjective E.hom.hom (ConcreteCategory.bijective_of_isIso E.hom).2 = B' := by
    have hBE := h.isBorelOver.comapOfIso E
    have hBT : B.comapOfSurjective E.hom.hom (ConcreteCategory.bijective_of_isIso E.hom).2 ≤ T'.definingIdeal := by
      rw [← hT, SplitMaximalTorus.definingIdeal_comapOfIso]
      exact HopfIdeal.comapOfSurjective_mono _ _ h.borel_le
    refine borel_eq_of_isSimpleRoot_iff h'.reductive hBE h'.isBorelOver hBT h'.borel_le fun α ↦ ?_
    rw [← hT, SplitMaximalTorus.isSimpleRoot_comapOfIso_iff, h.isSimpleRoot_iff, hT, h'.isSimpleRoot_iff]
  intro x
  rw [← hB, HopfIdeal.mem_comapOfSurjective]

omit [IsAlgClosed k] [CharZero k] in
private theorem domCongr_conj {M N : Type*} [CommMonoid M] [CommMonoid N] (φ : M ≃* N) (w : M ≃* M)
    (p : MonoidAlgebra k M) :
    MonoidAlgebra.domCongr k k φ (MonoidAlgebra.domCongr k k w p) =
      MonoidAlgebra.domCongr k k (φ.symm.trans (w.trans φ)) (MonoidAlgebra.domCongr k k φ p) := by
  have h : (MonoidAlgebra.domCongr k k φ).toAlgHom.comp (MonoidAlgebra.domCongr k k w).toAlgHom =
      (MonoidAlgebra.domCongr k k (φ.symm.trans (w.trans φ))).toAlgHom.comp (MonoidAlgebra.domCongr k k φ).toAlgHom :=
    MonoidAlgebra.algHom_ext (fun x ↦ by simp) (Subsingleton.elim _ _)
  exact DFunLike.congr_fun h p

omit [IsAlgClosed k] [CharZero k] in
/-- An element `w` of the Weyl group becomes `φ ∘ w ∘ φ⁻¹` when the characters of the torus are renamed by `φ`. -/
theorem conj_mem_weylGroup_reindex (T : SplitMaximalTorus k A r)
    (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ))
    {w : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (hw : AddEquiv.toMultiplicative w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective) :
    AddEquiv.toMultiplicative (φ.symm.trans (w.trans φ)) ∈
      BialgHom.weylGroup (T.reindex φ).coordinateMap.hom (T.reindex φ).surjective := by
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff _ _).mp hw
  refine (BialgHom.mem_weylGroup_iff _ _).mpr ⟨g, AlgHom.ext fun x ↦ ?_⟩
  have hφ (y : A) : (T.reindex φ).coordinateMap.hom y =
      MonoidAlgebra.domCongr k k (AddEquiv.toMultiplicative φ) (T.coordinateMap.hom y) := by
    rw [T.reindex_coordinateMap, CommHopfAlgCat.hom_comp, SplitTorus.hom_characterCoordinateRingIso_hom]
    rfl
  exact (hφ _).trans ((congrArg _ (DFunLike.congr_fun hg x)).trans ((domCongr_conj _ _ _).trans
    (congrArg _ (hφ x).symm)))

omit [IsAlgClosed k] [CharZero k] [Finite S] in
/-- Renaming the characters of the torus by `φ` renames the simple roots and coroots. -/
theorem IsPinnedBy.reindex (h : IsPinnedBy T B a c e)
    (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)) :
    IsPinnedBy (T.reindex φ) B (fun i ↦ φ (a i)) (fun i ↦ (c i).comp φ.symm.toAddMonoidHom) e where
  reductive := h.reductive
  isBorelOver := h.isBorelOver
  borel_le := h.borel_le.trans_eq (T.definingIdeal_reindex φ).symm
  isSimpleRoot_iff χ := by
    rw [T.isSimpleRoot_reindex_iff, h.isSimpleRoot_iff]
    exact exists_congr fun i ↦ φ.toEquiv.eq_symm_apply
  apply_self i := (congrArg (c i) (φ.symm_apply_apply (a i))).trans (h.apply_self i)
  linearIndependent := by
    refine LinearIndependent.of_comp (AddMonoidHom.compHom' (P := ℤ) φ.toAddMonoidHom).toIntLinearMap ?_
    convert h.linearIndependent using 1
    exact funext fun i ↦ AddMonoidHom.ext fun χ ↦ congrArg (c i) (φ.symm_apply_apply χ)
  reflection i := by
    obtain ⟨w, hw, hw'⟩ := h.reflection i
    refine ⟨φ.symm.trans (w.trans φ), fun χ ↦ ?_, conj_mem_weylGroup_reindex T φ hw'⟩
    change φ (w (φ.symm χ)) = _
    rw [hw, map_sub, map_zsmul, φ.apply_symm_apply]
    rfl
  rootVector_mem i := by
    rw [T.adjointWeightSpace_reindex, φ.symm_apply_apply]
    exact h.rootVector_mem i
  rootVector_ne_zero := h.rootVector_ne_zero

/-- **Two pinned groups with the same simple roots and coroots are isomorphic**, where the simple roots and coroots are
compared along an isomorphism `φ` of the character lattices. -/
theorem IsPinnedBy.exists_iso_of_addEquiv {s : ℕ} {T' : SplitMaximalTorus k A' s}
    {a' : S → ULift.{u} (Fin s) →₀ ℤ} {c' : S → (ULift.{u} (Fin s) →₀ ℤ) →+ ℤ}
    (h : IsPinnedBy T B a c e) (h' : IsPinnedBy T' B' a' c' e')
    (φ : (ULift.{u} (Fin s) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)) (ha : ∀ i, φ (a' i) = a i)
    (hc : ∀ i χ, c i (φ χ) = c' i χ) :
    ∃ E : A' ≅ A, E.hom ≫ T.coordinateMap =
        T'.coordinateMap ≫ (SplitTorus.characterCoordinateRingIso k φ).hom ∧
      (∀ x, E.hom.hom x ∈ B ↔ x ∈ B') ∧ ∀ i, Derivation.dualCotangentMap E.hom.hom (e i) = e' i := by
  obtain rfl : s = r := by simpa using φ.toIntLinearEquiv.finrank_eq
  have h₁ := h'.reindex φ
  rw [funext ha, show (fun i ↦ (c' i).comp φ.symm.toAddMonoidHom) = c from funext fun i ↦ AddMonoidHom.ext fun χ ↦
    (hc i (φ.symm χ)).symm.trans (congrArg (c i) (φ.apply_symm_apply χ))] at h₁
  have h₂ := h.exists_iso h₁
  rw [T'.reindex_coordinateMap] at h₂
  exact h₂

end Isomorphism

end Functoriality
