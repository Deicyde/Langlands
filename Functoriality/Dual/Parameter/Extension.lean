/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Parameter.Bounded
public import Functoriality.Weil.Unramified
import Functoriality.Dual.Parameter.GeometricMonodromy
import Functoriality.Weil.OpenSubgroup
import Functoriality.Weil.Parameter
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.Algebra.AlgebraicGroup.CharacterValue
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Analysis.Normed.Field.ZPowers
import TauCeti.FieldTheory.Galois.Quotient

/-!
# Extension of parameters to the fundamental group

Let `U` be an open curve over a finite field, with the function field `F` and the closed points outside `S`. The Weil
group `WeilGroupOutside S` of `U` has a homomorphism with a dense image to the fundamental group `GaloisGroupOutside S`
of `U`. This file is about the parameters of the Weil group over `ℚ̄_ℓ` that extend to the fundamental group. An
extension is unique, because the image is dense (`LParameter.comap_injective_of_denseRange`).

* `LParameter.exists_comap_toGalois_eq_iff_isBounded`: a parameter of the Weil group extends to the fundamental group if
  and only if it is bounded.
* `LParameter.IsNormalization.isBounded_iff`: let `φ γ = s ^ deg γ * φ' γ` be a normalization of a parameter `φ` with a
  bounded `φ'`. Then `φ` is bounded if and only if `χ(s)` has the absolute value `1` for all characters `χ` of the
  connected centre.

*Proof of the first statement.* A continuous image of a compact group is bounded. Conversely, finitely many functions
generate the coordinate ring of `D`, and their values on the image of a bounded parameter lie in a finite extension `E`
of `ℚ_ℓ` (`LParameter.exists_finiteDimensional_forall_mem`). The field `E` is locally compact. So the image in
`D(ℚ̄_ℓ) ⋊ Δ` has a compact closure `Z`, a profinite group. The preimage of an open normal subgroup of `Z` in the Weil
group is open of finite index, so it contains the preimage of an open subgroup of the fundamental group
(`WeilGroupOutside.exists_openSubgroup_comap_toGalois_le`). This means that the homomorphism from the Weil group to `Z`
is uniformly continuous for the topology of the fundamental group. It extends to the fundamental group, because `Z` is
complete.

*Proof of the second statement.* Products and inverses of bounded families of points are bounded. So `φ` is bounded if
and only if the powers `s ^ j`, `j ∈ ℤ`, are a bounded subset of the connected centre. This is a torus, so its
characters span its coordinate ring, and the powers of an element `x` of `ℚ̄_ℓˣ` are bounded if and only if `‖x‖ = 1`.

## References

* Jihao Liu, preprint 2612.0205, Theorem 3.4 (page 18).
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.3.
-/

@[expose] public section

open TauCeti CategoryTheory BialgHom SemidirectProduct TauCeti.Cocharacter TauCeti.CommHopfAlgCat
open TauCeti.ConstantGroup (action semidirectPoint)

namespace Functoriality

/-! ### Extension of homomorphisms from dense subgroups -/

section Dense

open Filter Topology

variable {D G X : Type*} [Group D] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group X] [TopologicalSpace X]
  [IsTopologicalGroup X] [T2Space X] {ι : D →* G}

/-- Let `ι : D → G` be a homomorphism with dense image. A homomorphism `f` from `D` to a compact Hausdorff group extends
to a continuous homomorphism on `G` if `f d` tends to `1` when `ι d` tends to `1`. -/
private theorem exists_continuousMonoidHom_of_tendsto [CompactSpace X] (hι : DenseRange ι) {f : D →* X}
    (hf : Tendsto f (comap ι (𝓝 1)) (𝓝 1)) : ∃ F : G →ₜ* X, ∀ d, F (ι d) = f d := by
  let _ : UniformSpace X := IsTopologicalGroup.rightUniformSpace X
  let _ : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  let _ : UniformSpace D := .comap ι inferInstance
  have he : IsUniformInducing ι := ⟨rfl⟩
  -- the homomorphism `f` is uniformly continuous, and `X` is complete
  have hf' : UniformContinuous f := by
    rw [UniformContinuous, uniformity_eq_comap_nhds_one' X, tendsto_comap_iff, ← he.comap_uniformity,
      uniformity_eq_comap_nhds_one' G, comap_comap]
    simp only [Function.comp_def, ← map_inv, ← map_mul]
    exact hf.comp (tendsto_comap_iff.2 tendsto_comap)
  let F : G → X := (he.isDenseInducing hι).extend f
  have hF : Continuous F := (uniformContinuous_uniformly_extend he hι hf').continuous
  have hFι (d : D) : F (ι d) = f d := uniformly_extend_of_ind he hι hf' d
  have hmul (x y : G) : F (x * y) = F x * F y :=
    (hι.prodMap hι).induction_on (p := fun p ↦ F (p.1 * p.2) = F p.1 * F p.2) (x, y)
      (isClosed_eq (hF.comp continuous_mul) ((hF.comp continuous_fst).mul (hF.comp continuous_snd)))
      fun d ↦ by simp only [Prod.map_fst, Prod.map_snd, ← map_mul, hFι]
  exact ⟨⟨MonoidHom.mk' F hmul, hF⟩, hFι⟩

/-- Let `ι : D → G` be a homomorphism with dense image such that every open subgroup of finite index in `D` contains the
preimage of an open subgroup of `G`. A continuous homomorphism from `D` to a totally disconnected Hausdorff group
extends to `G` if its image has a compact closure. -/
private theorem exists_continuousMonoidHom_of_isCompact_closure [TopologicalSpace D] [TotallyDisconnectedSpace X]
    (hι : DenseRange ι)
    (hV : ∀ K : Subgroup D, IsOpen (K : Set D) → K.FiniteIndex → ∃ V : OpenSubgroup G, V.toSubgroup.comap ι ≤ K)
    {f : D →ₜ* X} (hf : IsCompact (closure (Set.range f))) : ∃ F : G →ₜ* X, ∀ d, F (ι d) = f d := by
  -- the closure `Z` of the image is a profinite group
  let Z : Subgroup X := (f : D →* X).range.topologicalClosure
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hf
  let g : D →* Z := (f : D →* X).codRestrict Z fun d ↦ subset_closure ⟨d, rfl⟩
  have hg : Continuous g := f.continuous.subtype_mk _
  obtain ⟨F, hF⟩ := exists_continuousMonoidHom_of_tendsto hι (f := g) fun U hU ↦ by
    obtain ⟨W, hWU, hW, h1⟩ := mem_nhds_iff.1 hU
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1
    have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
    have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    obtain ⟨V, hV⟩ := hV (N.toSubgroup.comap g) (N.isOpen'.preimage hg) inferInstance
    exact ⟨V, V.isOpen.mem_nhds (one_mem V), fun d hd ↦ hWU (hN (hV hd))⟩
  exact ⟨(⟨Z.subtype, continuous_subtypeVal⟩ : Z →ₜ* X).comp F, fun d ↦ congrArg Subtype.val (hF d)⟩

end Dense

namespace LParameter

/-! ### Compactness of the image -/

section Compact

open scoped TauCeti.PointTopology

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- A bounded subset of a finite extension of `ℚ_ℓ` has a compact closure in `ℚ̄_ℓ`. -/
private theorem isCompact_closure_of_isBounded {E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)} [FiniteDimensional ℚ_[ℓ] E]
    {B : Set (PadicAlgCl ℓ)} (hB : Bornology.IsBounded B) (hBE : B ⊆ E) : IsCompact (closure B) := by
  have : ProperSpace E := FiniteDimensional.proper ℚ_[ℓ] E
  have hB' : Bornology.IsBounded (Subtype.val ⁻¹' B : Set E) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hB
    exact isBounded_iff_forall_norm_le.2 ⟨C, fun x hx ↦ hC x hx⟩
  have h : IsCompact (Subtype.val '' closure (Subtype.val ⁻¹' B : Set E)) :=
    hB'.isCompact_closure.image continuous_subtypeVal
  exact h.of_isClosed_subset isClosed_closure <| closure_minimal
    (fun x hx ↦ ⟨⟨x, hBE hx⟩, subset_closure hx, rfl⟩) h.isClosed

variable {H : FiniteTypeCommHopfAlgCat.{0, 0} (PadicAlgCl ℓ)} {Q : Type} [Group Q] [Finite Q] [TopologicalSpace Q]
  [DiscreteTopology Q] {ρ : Q →* Aut H.obj} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [NonarchimedeanGroup Γ]
  [WeaklyLocallyCompactSpace Γ] {η : Γ →ₜ* Q}

/-- The image of a bounded parameter of a compactly generated locally profinite group has a compact closure. -/
private theorem isCompact_closure_range (hΓ : IsCompactlyGeneratedGroup Γ) {φ : LParameter ρ η (PadicAlgCl ℓ)}
    (hφ : IsBounded φ) : IsCompact (closure (Set.range φ)) := by
  -- finitely many generators of the coordinate ring have values in a finite extension `E` of `ℚ_ℓ`
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := PadicAlgCl ℓ) (A := H)
  obtain ⟨E, _, hE⟩ := exists_finiteDimensional_forall_mem hΓ (continuous φ) s.finite_toSet
  have he : Topology.IsClosedEmbedding fun (x : WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ)) (h : s) ↦ x.ofConv h :=
    (PointTopology.isClosedEmbedding_eval_generators (a := ((↑) : s → H)) (by simpa using hs)).comp
      PointTopology.isHomeomorph_ofConv.isClosedEmbedding
  have hK (h : s) : IsCompact (closure (Set.range fun γ ↦ (φ γ).ofConv h)) :=
    isCompact_closure_of_isBounded (E := E) (hφ h) (Set.range_subset_iff.2 fun γ ↦ hE γ h h.2)
  -- so the image lies in the preimage of a compact set under a closed embedding in an affine space
  have hc := he.isCompact_preimage (isCompact_univ_pi hK)
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rintro _ ⟨γ, rfl⟩ h -
  exact subset_closure ⟨γ, rfl⟩

end Compact

/-! ### Extension of bounded parameters -/

section Extension

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {S : Set (Place k F)}
  {ℓ : ℕ} [Fact ℓ.Prime] {H : FiniteTypeCommHopfAlgCat.{0, 0} (PadicAlgCl ℓ)} {Q : Type} [Group Q] [Finite Q]
  [TopologicalSpace Q] [DiscreteTopology Q] {ρ : Q →* Aut H.obj} {η : GaloisGroupOutside S →ₜ* Q}

omit [Finite Q] in
/-- The points of `D ⋊ Δ` over `ℚ̄_ℓ` form a topological group, because `Δ` is discrete and acts by homeomorphisms. -/
private theorem isTopologicalGroup_semidirectProduct (ρ : Q →* Aut H.obj) :
    IsTopologicalGroup (WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ) ⋊[pointsAction ρ (PadicAlgCl ℓ)] Q) :=
  isTopologicalGroup_of_continuous_action <| continuous_prod_of_discrete_left.2 fun q ↦
    PointTopology.continuous_withConv_iff.2 fun h ↦ by
      simpa only [pointsAction_apply_apply] using PointTopology.continuous_eval_ofConv _

/-- **Parameters of the Weil group that extend to the fundamental group.** A parameter over `ℚ̄_ℓ` of the Weil group of
an open curve is the restriction of a parameter of the fundamental group if and only if it is bounded. -/
theorem exists_comap_toGalois_eq_iff_isBounded
    {φ : LParameter ρ (η.comp (WeilGroupOutside.toGalois S)) (PadicAlgCl ℓ)} :
    (∃ ψ : LParameter ρ η (PadicAlgCl ℓ), ψ.comap (WeilGroupOutside.toGalois S) = φ) ↔ IsBounded φ := by
  constructor
  · -- a continuous function on a compact group is bounded
    rintro ⟨ψ, rfl⟩ h
    refine (isCompact_range ((PointTopology.continuous_eval_ofConv h).comp (continuous ψ))).isBounded.subset ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨WeilGroupOutside.toGalois S w, by simp⟩
  · intro hφ
    -- the group `D(ℚ̄_ℓ) ⋊ Δ` is a totally disconnected Hausdorff group
    have := isTopologicalGroup_semidirectProduct ρ
    have : T2Space (WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ) ⋊[pointsAction ρ (PadicAlgCl ℓ)] Q) :=
      homeomorphProd.isEmbedding.t2Space
    have : TotallyDisconnectedSpace (WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ) ⋊[pointsAction ρ (PadicAlgCl ℓ)] Q) :=
      homeomorphProd.symm.totallyDisconnectedSpace
    -- the image of the homomorphism `w ↦ (φ w, η w)` has a compact closure
    have hc : IsCompact (closure (Set.range (continuousHomEquiv φ).val)) := by
      have h := (homeomorphProd (φ := pointsAction ρ (PadicAlgCl ℓ))).isCompact_preimage.2 <|
        (isCompact_closure_range (WeilGroupOutside.isCompactlyGeneratedGroup S) hφ).prod (isCompact_univ (X := Q))
      refine h.of_isClosed_subset isClosed_closure (closure_minimal ?_ h.isClosed)
      rintro _ ⟨w, rfl⟩
      rw [Set.mem_preimage, homeomorphProd_apply, left_continuousHomEquiv]
      exact ⟨subset_closure ⟨w, rfl⟩, trivial⟩
    -- so this homomorphism extends to the fundamental group, and the extension is again a homomorphism over `Δ`
    obtain ⟨F, hF⟩ := exists_continuousMonoidHom_of_isCompact_closure
      (ι := (WeilGroupOutside.toGalois S : WeilGroupOutside S →* GaloisGroupOutside S))
      WeilGroupOutside.denseRange_toGalois
      (fun K hK _ ↦ WeilGroupOutside.exists_openSubgroup_comap_toGalois_le hK) hc
    have hη (σ : GaloisGroupOutside S) : (F σ).right = η σ := by
      refine congrFun (WeilGroupOutside.denseRange_toGalois.equalizer (continuous_right.comp F.continuous)
        η.continuous (funext fun w ↦ ?_)) σ
      exact (congrArg SemidirectProduct.right (hF w)).trans ((continuousHomEquiv φ).property w)
    refine ⟨continuousHomEquiv.symm ⟨F, hη⟩, LParameter.ext fun w ↦ ?_⟩
    rw [LParameter.comap_apply, continuousHomEquiv_symm_apply]
    exact (congrArg SemidirectProduct.left (hF w)).trans (left_continuousHomEquiv φ w)

end Extension

/-! ### When a parameter is bounded -/

section Criterion

/-- Let `I` be a closed subgroup of an affine group over a normed field, and let the characters of `I` span its
coordinate ring. The powers of a point `s` of `I` are bounded if and only if `χ(s)` has the absolute value `1` for all
characters `χ` of `I`. -/
private theorem isBounded_range_ofConv_zpow_iff {K : Type*} [NormedField K] {H : CommHopfAlgCat K} {I : HopfIdeal K H}
    (hI : Submodule.span K (Set.range (GroupLike.val (R := K) (A := CommHopfAlgCat.quotient H I))) = ⊤)
    {s : WithConv (H →ₐ[K] K)} (hs : ∀ h ∈ I, s.ofConv h = 0) :
    (∀ h, Bornology.IsBounded (Set.range fun j : ℤ ↦ (s ^ j).ofConv h)) ↔
      ∀ c : H, IsGroupLikeElem K ((CommHopfAlgCat.mkQuotient H I).hom c) → ‖s.ofConv c‖ = 1 := by
  -- the point `s` as a homomorphism on the coordinate ring of `I`
  let t := liftQuotientPoint H I (.of K K) s hs
  have ht (j : ℤ) (c : H) : (s ^ j).ofConv c = (t ^ j).ofConv ((CommHopfAlgCat.mkQuotient H I).hom c) := by
    have h : (quotientPointsHom H I (.of K K)).hom (t ^ j) = s ^ j := by
      rw [map_zpow]
      exact congrArg (· ^ j) (quotientPointsHom_liftQuotientPoint H I (.of K K) s hs)
    rw [← h]
    exact (quotientPointsHom_apply_apply H I (.of K K) (t ^ j) c).trans
      (congrArg (t ^ j).ofConv (CommHopfAlgCat.mkQuotient_apply H I c).symm)
  have hχ (χ : GroupLike K (CommHopfAlgCat.quotient H I)) (j : ℤ) : (t ^ j).ofConv χ.val = t.ofConv χ.val ^ j := by
    rw [← GroupLike.val_characterValue, map_zpow, Units.val_zpow_eq_zpow_val, GroupLike.val_characterValue]
  simp only [ht]
  refine ⟨fun hb c hc ↦ ?_, fun hb h ↦ ?_⟩
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb c)
    have h := ht 1 c
    rw [zpow_one, zpow_one] at h
    rw [h]
    exact norm_eq_one_of_forall_norm_zpow_le (GroupLike.ofConv_apply_ne_zero ⟨_, hc⟩ t)
      fun j ↦ (congrArg norm (hχ ⟨_, hc⟩ j)).symm.trans_le (hC _ ⟨j, rfl⟩)
  · refine isBounded_range_ofConv_of_adjoin_eq_top (s := Set.range GroupLike.val)
      (eq_top_iff.2 fun a _ ↦ Algebra.span_le_adjoin K _ (hI.ge Submodule.mem_top)) ?_ _
    rintro _ ⟨χ, rfl⟩
    refine isBounded_iff_forall_norm_le.2 ⟨1, Set.forall_mem_range.2 fun j ↦ ?_⟩
    obtain ⟨c, hc⟩ := CommHopfAlgCat.mkQuotient_surjective H I χ.val
    have h := hb c (hc ▸ χ.isGroupLikeElem_val)
    rw [← zpow_one s, ht, zpow_one, hc] at h
    rw [hχ, norm_zpow, h, one_zpow]

variable {ℓ : ℕ} [Fact ℓ.Prime] {H : FiniteTypeCommHopfAlgCat.{0, 0} (PadicAlgCl ℓ)} {Q : Type} [Group Q] [Finite Q]
  [TopologicalSpace Q] [DiscreteTopology Q] {ρ : Q →* Aut H.obj} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {η : Γ →ₜ* Q} {φ φ' : LParameter ρ η (PadicAlgCl ℓ)} {deg : Γ →* Multiplicative ℤ}
  {s : WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ)}

omit [DiscreteTopology Q] in
/-- **When a parameter is bounded.** Let `φ γ = s ^ deg γ * φ' γ` be a normalization of `φ` with a bounded parameter
`φ'`, and let `deg` be surjective. Then `φ` is bounded if and only if `χ(s)` has the absolute value `1` for all
characters `χ` of the connected centre of `φ`. A character of the connected centre is the restriction of a function `c`
on `D`. -/
theorem IsNormalization.isBounded_iff
    (hφ : reductiveCommHopfAlgProperty (PadicAlgCl ℓ) (connectedMonodromyGroup φ)) (hsurj : Function.Surjective deg)
    (h : IsNormalization φ deg s φ') (h' : IsBounded φ') :
    IsBounded φ ↔ ∀ c : H, IsGroupLikeElem (PadicAlgCl ℓ)
      ((CommHopfAlgCat.mkQuotient H.obj (connectedCenter φ)).hom c) → ‖s.ofConv c‖ = 1 := by
  -- the connected centre is a torus, so its characters span its coordinate ring
  have hS := ((torus_quotient_connectedCenter hφ).split _ _).groupLikeSpanned
  rw [DiagonalizableGroup.groupLikeSpannedProperty_iff, Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top] at hS
  rw [← isBounded_range_ofConv_zpow_iff hS (mem_subgroupPoints_iff.1 h.mem_connectedCenter)]
  refine ⟨fun hb c ↦ ?_, fun hb c ↦ ?_⟩
  · refine (isBounded_range_ofConv_mul hb (isBounded_range_ofConv_inv h') c).subset ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨γ, hγ⟩ := hsurj (.ofAdd j)
    exact ⟨γ, by simp only [h.apply_eq γ, mul_inv_cancel_right, hγ, toAdd_ofAdd]⟩
  · refine (isBounded_range_ofConv_mul (x := fun γ ↦ s ^ (deg γ).toAdd) (fun c ↦ ?_) h' c).subset ?_
    · exact (hb c).subset (Set.range_comp_subset_range (fun γ ↦ (deg γ).toAdd) fun j ↦ (s ^ j).ofConv c)
    · rintro _ ⟨γ, rfl⟩
      exact ⟨γ, by simp only [h.apply_eq γ]⟩

end Criterion

end LParameter

end Functoriality
