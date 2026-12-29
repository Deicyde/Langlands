/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Parameter.MonodromyGroup
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import Functoriality.Dual.Parameter.Twist
import Functoriality.Lemmas.TorusPoints
import TauCeti.Algebra.AlgebraicGroup.Center.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.FiniteIndex
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Vanishing
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Closure
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.CentralSubgroup
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.Finite
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.GroupTheory.SemidirectProduct

/-!
# The fixed centre and the centralizer of an irreducible parameter

Let `K` be an algebraically closed field of characteristic zero, let `D` be an affine group of finite type over `K` with
an action of a finite group `Δ`, and let `L` be a closed subgroup of `D` that `Δ` maps to itself, given by its Hopf
ideal `I`. In the applications `D` is connected and reductive, and `L` is `D` itself or a Levi subgroup of `D`. This
file is about the group `(Z(L)^Δ)°` (`connectedFixedCenter ρ I`), and about its meaning for the parameters with values
in `L ⋊ Δ`:

* `subgroupPoints_connectedFixedCenter_le`, `torus_quotient_connectedFixedCenter`: the points of `(Z(L)^Δ)°` lie in the
  centre of `L`, and `Δ` fixes them. If `L` is connected and reductive, then `(Z(L)^Δ)°` is a torus.
* `finite_fixedCenterPoints_bot`: if `D` is semisimple, then the group `Z(D)^Δ` is finite.
* `LParameter.IsIrreducibleIn.connectedFixedCenter_le`: if a parameter is irreducible in `L ⋊ Δ`, then every torus in
  `L` that centralizes its image is contained in `(Z(L)^Δ)°`.
* `LParameter.IsIrreducibleIn.identityComponent_stabilizer`: if `L` is connected and reductive, and if a parameter is
  irreducible in `L ⋊ Δ`, then its centralizer in `L` has the identity component `(Z(L)^Δ)°`.
* `LParameter.isIrreducibleIn_iff_of_mul`: multiplication of a parameter by elements of the centre of `L(K)` does not
  change whether it is irreducible in `L ⋊ Δ`.
* `LParameter.isFiniteRelIndex_derivedIdeal_image`: a parameter with values in `L ⋊ Δ` and with a semisimple connected
  monodromy group has a finite image in `(L / L_der) ⋊ Δ`.

*Proof of the statements on centralizers.* First let `L = D`, and let `λ` be a cocharacter of `D` that centralizes the
image of an irreducible parameter `φ`. Then the subgroups `P_λ` of `D ⋊ Δ` for `λ` and for `λ⁻¹` contain the image. So
both are everything, because `φ` is irreducible, and this says that `λ` is central in `D` and that `Δ` fixes it. The
points of a torus are products of values of its cocharacters, so every torus in the centralizer lies in `(Z(D)^Δ)°`. If
`D` is connected and reductive, then `φ` is elliptic (`LParameter.IsIrreducible.isElliptic`), so the points of `Z(D)^Δ`
have finite index in the centralizer, and both groups have the same identity component. For general `L`, apply this to
`φ` as a parameter for the group `L`.

## References

* Jihao Liu, preprint 2612.0205, Theorem 3.4 (page 18).
* J. S. Milne, *Algebraic Groups* (2017), Chapters 12, 13 and 22.
-/

@[expose] public section

open TauCeti CategoryTheory BialgHom SemidirectProduct TauCeti.Cocharacter TauCeti.CommHopfAlgCat
open TauCeti.ConstantGroup (action semidirectPoint)

namespace Functoriality

universe u

/-! ### The fixed centre -/

section FixedCenter

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type u}
  [Group Q] {ρ : Q →* Aut H.obj} {I : HopfIdeal K H}

omit [IsAlgClosed K] [CharZero K] in
/-- The points of `(Z(L)^Δ)°` lie in the centre of `L`, and `Δ` fixes them. -/
theorem subgroupPoints_connectedFixedCenter_le : subgroupPoints (connectedFixedCenter ρ I) ≤ fixedCenterPoints ρ I := by
  -- the equations of `Z(L)^Δ` hold on the Zariski closure of its points
  refine (subgroupPoints_antitone (HopfIdeal.le_identityComponent _)).trans fun g hg ↦ ⟨?_, fun x hx ↦ ?_, fun q ↦ ?_⟩
  · exact subgroupPoints_antitone ((HopfIdeal.le_vanishingIdeal_iff (fixedCenterPoints ρ I) I).2 fun _ hy ↦ hy.1) hg
  · have h (S : Set (WithConv (H →ₐ[K] K))) :
        subgroupPoints (HopfIdeal.pointCentralizer S : HopfIdeal K H) = Subgroup.centralizer S :=
      HopfIdeal.quotientPointsSubgroup_pointCentralizer S
    have h' : HopfIdeal.pointCentralizer (subgroupPoints I) ≤ HopfIdeal.vanishingIdeal (fixedCenterPoints ρ I) :=
      (HopfIdeal.le_vanishingIdeal_iff _ _).2 fun y hy ↦ (h _).ge (Subgroup.mem_centralizer_iff.2 hy.2.1)
    exact Subgroup.mem_centralizer_iff.1 ((h _).le (subgroupPoints_antitone h' hg)) x hx
  · ext h
    rw [pointsAction_apply_apply, ← sub_eq_zero, ← map_sub]
    refine mem_subgroupPoints_iff.1 hg _ ((HopfIdeal.mem_vanishingIdeal _ _).2 fun y ↦ ?_)
    rw [map_sub, ← pointsAction_apply_apply, y.2.2.2 q, sub_self]

/-- If `D` is semisimple, then the group `Z(D)^Δ` is finite. -/
theorem finite_fixedCenterPoints_bot (hD : semisimpleCommHopfAlgProperty K H) :
    Finite (fixedCenterPoints ρ (⊥ : HopfIdeal K H)) := by
  have : IsReduced H := HopfAlgebra.isReduced_of_charZero K _
  have : Module.Finite K (CommHopfAlgCat.centerCoordinateHopfAlgebra H.obj) := hD.moduleFinite_centerCoordinate
  have : Finite (WithConv (CommHopfAlgCat.quotient H.obj (centerDefiningIdeal H.obj) →ₐ[K] K)) :=
    .of_equiv (CommHopfAlgCat.centerCoordinateHopfAlgebra H.obj →ₐ[K] K) (WithConv.equiv _).symm
  have : Finite (Subgroup.center (WithConv (H →ₐ[K] K))) := .of_equiv _ (centerPointsEquiv H.obj).toEquiv
  have h : fixedCenterPoints ρ (⊥ : HopfIdeal K H) ≤ Subgroup.center _ := fun g hg ↦
    Subgroup.mem_center_iff.2 fun x ↦ hg.2.1 x (by simp)
  exact .of_injective _ (Subgroup.inclusion_injective h)

omit [IsAlgClosed K] [CharZero K] in
/-- The points of `Z(L)^Δ`, as points of `L` and as points of `D`. -/
private theorem map_comap_fixedCenterPoints :
    ((fixedCenterPoints ρ I).comap (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient H.obj I).hom)).map
      (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient H.obj I).hom) = fixedCenterPoints ρ I :=
  (Subgroup.map_comap_eq _ _).trans (inf_eq_right.2 fun _ hg ↦ (range_mapDomain_mkQuotient I).ge hg.1)

/-- For a connected reductive group `L` the group `(Z(L)^Δ)°` is a torus. -/
theorem torus_quotient_connectedFixedCenter
    (hI : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H I)) :
    torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H (connectedFixedCenter ρ I)) := by
  rw [connectedFixedCenter, ← map_comap_fixedCenterPoints, ← comapOfSurjective_vanishingIdeal (L := .quotient H I) _
    (CommHopfAlgCat.mkQuotient_surjective H.obj I), identityComponent_comapOfSurjective]
  refine (prop_quotient_comapOfSurjective_iff (L := .quotient H I) _ _ (torusCommHopfAlgProperty K) _).2 ?_
  -- the group `Z(L)^Δ` is central in `L`, so it is diagonalizable, because `L` is linearly reductive
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient H I) := HopfAlgebra.isReduced_of_charZero K _
  refine torusCommHopfAlgProperty_quotient_identityComponent <|
    (DiagonalizableGroup.groupLikeSpannedProperty_iff K _).2 <|
    ((HopfIdeal.isCentral_vanishingIdeal_iff _).2 fun g hg ↦ ?_).groupLikeSetSpan_quotient_eq_top hI.linearlyReductive
  refine Subgroup.mem_center_iff.2 fun x ↦ mapDomain_mkQuotient_injective I ?_
  rw [map_mul, map_mul]
  exact hg.2.1 _ ((range_mapDomain_mkQuotient I).le ⟨x, rfl⟩)

omit [IsAlgClosed K] [CharZero K] in
/-- The points of `Z(L)^Δ` are the same for the closed subgroup `L` of `D` and for the group `L` with its action. -/
private theorem fixedCenterPoints_stableAction (hI : I.IsStable ρ) :
    fixedCenterPoints (stableAction hI) ⊥ =
      (fixedCenterPoints ρ I).comap (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient H.obj I).hom) := by
  ext g
  have hinj := mapDomain_mkQuotient_injective I
  have h (q : Q) := mapDomain_pointsAction (A := K) (CommHopfAlgCat.mkQuotient H.obj I)
    (asIso_hom_comp_mkQuotient hI q) g
  rw [Subgroup.mem_comap, mem_fixedCenterPoints_iff, mem_fixedCenterPoints_iff, ← range_mapDomain_mkQuotient I,
    subgroupPoints, quotientPointsSubgroup_bot]
  simp only [← h, hinj.eq_iff, MonoidHom.mem_range, forall_exists_index, forall_apply_eq_imp_iff, exists_eq, ← map_mul,
    Subgroup.mem_top, true_and, forall_true_left]

omit [IsAlgClosed K] [CharZero K] in
/-- The group `(Z(L)^Δ)°` is the same for the closed subgroup `L` of `D` and for the group `L` with its action. -/
private theorem connectedFixedCenter_eq_comapOfSurjective (hI : I.IsStable ρ) :
    connectedFixedCenter ρ I = (connectedFixedCenter (stableAction hI) ⊥).comapOfSurjective
      (CommHopfAlgCat.mkQuotient H.obj I).hom (CommHopfAlgCat.mkQuotient_surjective H.obj I) := by
  rw [connectedFixedCenter, ← map_comap_fixedCenterPoints, ← fixedCenterPoints_stableAction hI,
    ← comapOfSurjective_vanishingIdeal (L := .quotient H I) _ (CommHopfAlgCat.mkQuotient_surjective H.obj I),
    identityComponent_comapOfSurjective, ← connectedFixedCenter]

end FixedCenter

namespace LParameter

variable {K : Type u} [Field K] [TopologicalSpace K] [IsAlgClosed K] [CharZero K]
  {H : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type u} [Group Q] [Finite Q] [TopologicalSpace Q] {ρ : Q →* Aut H.obj}
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {η : Γ →ₜ* Q} {φ φ' : LParameter ρ η K} {I C : HopfIdeal K H}

/-! ### Parameters with a semisimple connected monodromy group -/

omit [IsAlgClosed K] in
/-- **Finite image modulo the derived group.** Let `φ` be a parameter with a semisimple connected monodromy group and
with values in the closed subgroup `L` of `D`. Then a subgroup of finite index of its image lies in the derived group of
`L`. So the image of `φ` in `(L / L_der) ⋊ Δ` is finite. -/
theorem isFiniteRelIndex_derivedIdeal_image (hφ : semisimpleCommHopfAlgProperty K (connectedMonodromyGroup φ))
    (hφI : ∀ γ, φ γ ∈ subgroupPoints I) :
    ((subgroupPoints (derivedIdeal I)).map (inl (φ := pointsAction ρ K))).IsFiniteRelIndex (image φ) := by
  have hJ := normalFactorIdeal_le_identityComponent (zariskiClosure φ)
  -- the group `J°` lies in `L`, and it is its own derived group, so it lies in the derived group of `L`
  have hI : derivedIdeal I ≤ inlPreimage (zariskiClosure φ).identityComponent :=
    (derivedIdeal_mono ((le_inlPreimage_zariskiClosure hφI).trans
      (HopfIdeal.map_mono _ (HopfIdeal.le_identityComponent _)))).trans_eq
      (derivedIdeal_eq_self ((prop_quotient_inlPreimage_iff _ hJ).2 hφ))
  -- the group `J°(K)` has finite index in `J(K)`, which contains the image of `φ`
  have h₁ : (subgroupPoints (zariskiClosure φ).identityComponent).IsFiniteRelIndex
      ((image φ).map (semidirectPoint ρ K)) := by
    have := HopfIdeal.isFiniteRelIndex_quotientPointsSubgroup_identityComponent (zariskiClosure φ)
    refine Subgroup.isFiniteRelIndex_of_le_right (L := subgroupPoints (zariskiClosure φ)) _ ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨γ, h, h'⟩ := mem_image_iff.1 hx
    rw [show x = ⟨φ γ, η γ⟩ from SemidirectProduct.ext h.symm h'.symm, ← semidirectPointHom_apply]
    exact semidirectPointHom_mem_subgroupPoints_zariskiClosure φ γ
  rw [← map_subgroupPoints_inlPreimage hJ, ← Subgroup.map_map, ← Subgroup.isFiniteRelIndex_comap_iff,
    Subgroup.comap_map_eq_self_of_injective (ConstantGroup.semidirectPoint_injective ρ)] at h₁
  exact Subgroup.isFiniteRelIndex_of_le_left _ (Subgroup.map_mono (subgroupPoints_antitone hI))

/-! ### Products with central elements -/

omit [IsAlgClosed K] [CharZero K] in
/-- One direction of `isIrreducible_iff_of_mul`. -/
private theorem isIrreducible_of_mul [Infinite K]
    (h : ∀ γ, ∃ z ∈ Subgroup.center (WithConv (H →ₐ[K] K)), φ γ = z * φ' γ) (hφ : IsIrreducible φ) :
    IsIrreducible φ' := by
  refine fun l hl ↦ hφ l fun x hx ↦ ?_
  obtain ⟨γ, h₁, h₂⟩ := mem_image_iff.1 hx
  obtain ⟨z, hz, h₃⟩ := h γ
  -- the central point `z` lies in the centralizer of `λ`, so it lies in `P_λ`
  have h₄ : inl z ∈ dynamicParabolic ρ l := by
    refine inl_mem_dynamicParabolic_iff.2 (levi_le_parabolic (mem_levi_of_infinite_commute_pointsHom l ?_))
    exact Set.infinite_univ.mono fun t _ ↦ (Subgroup.mem_center_iff.1 hz (pointsHom K l t)).symm
  have h₅ : x = inl z * ⟨φ' γ, η γ⟩ := by
    rw [← inl_left_mul_inr_right x, ← h₁, ← h₂, h₃, mk_eq_inl_mul_inr, map_mul, mul_assoc]
  exact h₅ ▸ mul_mem h₄ (hl (mem_image_iff.2 ⟨γ, rfl, rfl⟩))

omit [IsAlgClosed K] [CharZero K] in
/-- Let `φ` and `φ'` be parameters that differ by elements of the centre of `D(K)`. Then `φ` is irreducible if and only
if `φ'` is. -/
theorem isIrreducible_iff_of_mul [Infinite K]
    (h : ∀ γ, ∃ z ∈ Subgroup.center (WithConv (H →ₐ[K] K)), φ γ = z * φ' γ) :
    IsIrreducible φ ↔ IsIrreducible φ' := by
  refine ⟨isIrreducible_of_mul h, isIrreducible_of_mul fun γ ↦ ?_⟩
  obtain ⟨z, hz, h₁⟩ := h γ
  exact ⟨z⁻¹, inv_mem hz, by rw [h₁, inv_mul_cancel_left]⟩

omit [IsAlgClosed K] [CharZero K] in
/-- Let `φ` and `φ'` be parameters that differ by elements of the centre of `L(K)`, for a closed subgroup `L` of `D`.
Then `φ` is irreducible in `L ⋊ Δ` if and only if `φ'` is. -/
theorem isIrreducibleIn_iff_of_mul [Infinite K]
    (h : ∀ γ, ∃ z ∈ subgroupPoints I, (∀ x ∈ subgroupPoints I, x * z = z * x) ∧ φ γ = z * φ' γ) :
    IsIrreducibleIn φ I ↔ IsIrreducibleIn φ' I := by
  have h₁ (γ : Γ) : φ γ ∈ subgroupPoints I ↔ φ' γ ∈ subgroupPoints I := by
    obtain ⟨z, hz, -, h₂⟩ := h γ
    rw [h₂, Subgroup.mul_mem_cancel_left _ hz]
  have h₂ (hI : I.IsStable ρ) (hφ : ∀ γ, φ γ ∈ subgroupPoints I) (hφ' : ∀ γ, φ' γ ∈ subgroupPoints I) :
      IsIrreducible (codRestrict φ I hI hφ) ↔ IsIrreducible (codRestrict φ' I hI hφ') := by
    refine isIrreducible_iff_of_mul fun γ ↦ ?_
    obtain ⟨z, hz, hz', h₃⟩ := h γ
    obtain ⟨z, rfl⟩ := (range_mapDomain_mkQuotient I).ge hz
    refine ⟨z, Subgroup.mem_center_iff.2 fun x ↦ ?_, ?_⟩ <;> apply mapDomain_mkQuotient_injective I
    · rw [map_mul, map_mul, hz' _ ((range_mapDomain_mkQuotient I).le ⟨x, rfl⟩)]
    · rw [map_mul, mapDomain_codRestrict_apply, mapDomain_codRestrict_apply, h₃]
  exact ⟨fun h ↦ ⟨h.isStable, fun γ ↦ (h₁ γ).1 (h.apply_mem γ), (h₂ _ _ _).1 h.isIrreducible⟩,
    fun h ↦ ⟨h.isStable, fun γ ↦ (h₁ γ).2 (h.apply_mem γ), (h₂ _ _ _).2 h.isIrreducible⟩⟩

variable [IsTopologicalRing K] [DiscreteTopology Q]

/-! ### The centralizer of an irreducible parameter -/

omit [CharZero K] in
/-- Let `φ` be irreducible, and let `λ` be a cocharacter of `D` with values in the centralizer of the image of `φ`. Then
the values of `λ` lie in the centre of `D(K)`, and `Δ` fixes them. -/
private theorem pointsHom_mem_fixedCenterPoints (hφ : IsIrreducible φ) {l : H →ₐc[K] LaurentPolynomial K}
    (hl : ∀ u, pointsHom K l u • φ = φ) (u : Kˣ) : pointsHom K l u ∈ fixedCenterPoints ρ ⊥ := by
  have hu (u : Kˣ) :
      pointsHom K (l.comp (action ρ).coordinateInl.hom) u = semidirectPoint ρ K (inl (pointsHom K l u)) := by
    rw [pointsHom_apply, pointsHom_apply, BialgHom.mapDomain_comp]
    exact (ConstantGroup.semidirectPoint_inl ρ _).symm
  -- the image of `φ` lies in the centralizer of `λ`
  have h₁ : image φ ≤ (levi K (l.comp (action ρ).coordinateInl.hom)).comap (semidirectPoint ρ K) := by
    refine fun x hx ↦ mem_levi_of_infinite_commute_pointsHom _ (Set.infinite_univ.mono fun u _ ↦ ?_)
    rw [Set.mem_ofPred_eq, hu, commute_iff_eq, ← map_mul, ← map_mul,
      Subgroup.mem_centralizer_iff.1 (inl_mem_centralizer_image_iff.2 (hl u)) x hx]
  have h₂ := dynamicParabolic_eq_top_iff.1 (hφ l (h₁.trans (Subgroup.comap_mono levi_le_parabolic)))
  have h₃ := dynamicParabolic_eq_top_iff.1 (hφ l.oppositeCocharacter (h₁.trans (Subgroup.comap_mono (by
    rw [← oppositeCocharacter_comp, ← levi_oppositeCocharacter]
    exact levi_le_parabolic))))
  -- so this centralizer is everything
  have h₄ : levi K (l.comp (action ρ).coordinateInl.hom) = ⊤ := by
    rw [← parabolic_inf_oppositeCocharacter, oppositeCocharacter_comp, h₂, h₃, inf_top_eq]
  have h₅ : inl (pointsHom K l u) ∈ Subgroup.center (_ ⋊[pointsAction ρ K] Q) := by
    refine Subgroup.mem_center_iff.2 fun x ↦ ConstantGroup.semidirectPoint_injective ρ ?_
    rw [map_mul, map_mul, ← hu]
    exact (commute_pointsHom_of_mem_levi _ (h₄.ge (Subgroup.mem_top _)) u).eq
  obtain ⟨h₆, h₇⟩ := SemidirectProduct.inl_mem_center_iff.1 h₅
  exact ⟨by simp, fun x _ ↦ Subgroup.mem_center_iff.1 h₆ x, h₇⟩

/-- The statement `IsIrreducibleIn.connectedFixedCenter_le` for `L = D`. -/
private theorem connectedFixedCenter_bot_le (hφ : IsIrreducible φ)
    (hC : torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H C))
    (hCφ : ∀ t ∈ subgroupPoints C, t • φ = φ) : connectedFixedCenter ρ ⊥ ≤ C := by
  have h : subgroupPoints C ≤ fixedCenterPoints ρ ⊥ :=
    subgroupPoints_le_of_forall_pointsHom_mem hC fun l hl ↦ pointsHom_mem_fixedCenterPoints hφ fun u ↦ hCφ _ (hl u)
  exact HopfIdeal.identityComponent_le_of_le (subgroupPoints_le_iff.1
    (h.trans (HopfIdeal.le_quotientPointsSubgroup_vanishingIdeal _))) (hC.geometricallyConnected K _)

/-- The statement `IsIrreducibleIn.identityComponent_stabilizer` for `L = D`. -/
private theorem identityComponent_stabilizer_bot (hD : reductiveCommHopfAlgProperty K H) (hφ : IsIrreducible φ) :
    (HopfIdeal.vanishingIdeal (MulAction.stabilizer (WithConv (H →ₐ[K] K)) φ)).identityComponent =
      connectedFixedCenter ρ ⊥ := by
  -- `φ` is elliptic, so the points of `Z(D)^Δ` have finite index in the centralizer
  have h₁ := (isElliptic_iff_stabilizer.1 (hφ.isElliptic hD)).2
  have h₂ : (Subgroup.center (_ ⋊[pointsAction ρ K] Q)).comap inl = fixedCenterPoints ρ (⊥ : HopfIdeal K H) := by
    ext g
    rw [Subgroup.mem_comap, SemidirectProduct.inl_mem_center_iff, Subgroup.mem_center_iff, mem_fixedCenterPoints_iff]
    simp
  rw [h₂] at h₁
  refine (HopfIdeal.identityComponent_vanishingIdeal_eq_of_isFiniteRelIndex fun s hs ↦ ?_).symm
  exact smul_eq_self_iff.2 fun γ ↦ by rw [hs.2.2, hs.2.1 _ (by simp)]

/-- **Tori that centralize an irreducible parameter lie in the fixed centre.** Let `φ` be irreducible in `L ⋊ Δ`. Then
every torus `C` in `L` whose points centralize the image of `φ` is contained in `(Z(L)^Δ)°`. -/
theorem IsIrreducibleIn.connectedFixedCenter_le (hφ : IsIrreducibleIn φ I)
    (hC : torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H C)) (hIC : I ≤ C)
    (hCφ : ∀ t ∈ subgroupPoints C, t • φ = φ) : connectedFixedCenter ρ I ≤ C := by
  have hs := CommHopfAlgCat.mkQuotient_surjective H.obj I
  -- let `C'` be the torus `C` as a closed subgroup of `L`
  have : RingHomSurjective ((CommHopfAlgCat.mkQuotient H.obj I).hom : H →+* CommHopfAlgCat.quotient H.obj I) := ⟨hs⟩
  let C' : HopfIdeal K (FiniteTypeCommHopfAlgCat.quotient H I) := C.map (CommHopfAlgCat.mkQuotient H.obj I).hom
  have hC' : C'.comapOfSurjective (CommHopfAlgCat.mkQuotient H.obj I).hom hs = C :=
    HopfIdeal.comapOfSurjective_map_mkBialgHom hIC
  rw [← hC'] at hC hCφ ⊢
  rw [connectedFixedCenter_eq_comapOfSurjective hφ.isStable]
  have h := comap_stabilizer_mapDomain (asIso_hom_comp_mkQuotient hφ.isStable) (mapDomain_mkQuotient_injective I)
    (codRestrict φ I hφ.isStable hφ.apply_mem)
  rw [mapDomain_codRestrict] at h
  refine HopfIdeal.comapOfSurjective_mono _ _ <| connectedFixedCenter_bot_le hφ.isIrreducible
    ((prop_quotient_comapOfSurjective_iff (L := .quotient H I) _ hs (torusCommHopfAlgProperty K) C').1 hC) fun t ht ↦ ?_
  exact h.le (hCφ _ ((mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff _ _ _ _ _).2 ht))

/-- **The centralizer of an irreducible parameter.** Let `L` be a connected reductive closed subgroup of `D`, and let
`φ` be irreducible in `L ⋊ Δ`. Then the centralizer of the image of `φ` in `L` has the identity component
`(Z(L)^Δ)°`. -/
theorem IsIrreducibleIn.identityComponent_stabilizer (hφ : IsIrreducibleIn φ I)
    (hL : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H I)) :
    (HopfIdeal.vanishingIdeal (subgroupPoints I ⊓ MulAction.stabilizer (WithConv (H →ₐ[K] K)) φ)).identityComponent =
      connectedFixedCenter ρ I := by
  have h := comap_stabilizer_mapDomain (asIso_hom_comp_mkQuotient hφ.isStable) (mapDomain_mkQuotient_injective I)
    (codRestrict φ I hφ.isStable hφ.apply_mem)
  rw [mapDomain_codRestrict] at h
  rw [← range_mapDomain_mkQuotient, ← Subgroup.map_comap_eq, h,
    ← comapOfSurjective_vanishingIdeal (L := .quotient H I) _ (CommHopfAlgCat.mkQuotient_surjective H.obj I),
    identityComponent_comapOfSurjective, identityComponent_stabilizer_bot hL hφ.isIrreducible,
    connectedFixedCenter_eq_comapOfSurjective hφ.isStable]

end LParameter

end Functoriality
