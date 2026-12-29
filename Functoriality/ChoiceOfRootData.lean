/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.RootDataTransport
public import Functoriality.LiftOn
import Functoriality.ChoiceOfDualGroups
import Functoriality.Dual.PinnedIsoExistence
import Functoriality.Lemmas.ParametrizedTorusPoints

/-!
# The main theorem does not depend on the choice of the root data

The main theorem takes absolute root data `D` of `G` and `D'` of `H` as data: a maximal torus, an identification of its
characters with a lattice, a base, and so on. Here they are replaced by other absolute root data of the same groups. Two
absolute root data of the same group are isomorphic by a unique inner isomorphism, that is, by one that comes from the
conjugation by a point over the algebraic closure (`exists_rootDataIso_isInner` and `RootDataIso.IsInner.eq`). The dual
groups and the L-homomorphisms are transported along these isomorphisms.

## Main results

* `RootDataIso.isUnramifiedAt_iff` and `goodPlaces_transport`: the unramified places and the good places stay the same.
* `RootDataIso.IsInner.isConjugateTo_iff`: a cocharacter over `F_v` is conjugate to a cocharacter of the one torus if
  and only if it is conjugate to the corresponding cocharacter of the other torus.
* `RootDataIso.IsInner.isSatakeParameter_iff`: the Satake parameters correspond to each other.
* `isLiftOn_transport_iff` and `isFunctorialLift_transport_iff`: the functorial lifts are the same.
* `exists_lHom_equiv_isLiftOn_iff` and `exists_lHom_equiv_isFunctorialLift_iff_of_absoluteRootData`: for any two choices
  of the root data and of the dual groups, the L-homomorphisms correspond to each other, and corresponding
  L-homomorphisms have the same functorial lifts. So the main theorem for one choice of the data implies it for all.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology SemidirectProduct TensorProduct

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G H : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {ι₁ X₁ Y₁ ι₂ X₂ Y₂ ι₁' X₁' Y₁' ι₂' X₂' Y₂' : Type}
  [AddCommGroup X₁] [AddCommGroup Y₁] [AddCommGroup X₂] [AddCommGroup Y₂]
  [AddCommGroup X₁'] [AddCommGroup Y₁'] [AddCommGroup X₂'] [AddCommGroup Y₂'] {v : Place k F}
  {D₁ : AbsoluteRootData G ι₁ X₁ Y₁} {D₂ : AbsoluteRootData G ι₂ X₂ Y₂}
  {D₁' : AbsoluteRootData H ι₁' X₁' Y₁'} {D₂' : AbsoluteRootData H ι₂' X₂' Y₂'}

/-! ### Conjugacy of cocharacters -/

section Cocharacters

variable {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y)

/-- The character of `X` with values in the units of a field that belongs to a cocharacter `y` and a unit `c`: it maps
`x` to `c ^ ⟨x, y⟩`. -/
private noncomputable def cocharacterValue {Ω : Type} [Field Ω] (y : Y) (c : Ωˣ) :
    Multiplicative X →* Ω where
  toFun m := ((c ^ D.rootDatum.toLinearMap m.toAdd y : Ωˣ) : Ω)
  map_one' := by simp
  map_mul' m n := by simp [zpow_add]

/-- The values of a cocharacter of the torus of `D` in terms of the parametrized torus over the algebraic closure. -/
private theorem isTorusCocharacterValue_iff (i : PlaceEmbedding v)
    [Algebra (AlgebraicClosure F) (AlgebraicClosure v.Completion)]
    [IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure v.Completion)]
    (hi : ∀ x, algebraMap (AlgebraicClosure F) (AlgebraicClosure v.Completion) x = i x) (y : Y)
    (c : (AlgebraicClosure v.Completion)ˣ) (p : Points G (AlgebraicClosure v.Completion)) :
    IsTorusCocharacterValue D i y c p ↔
      ∀ x, AlgHom.liftEquiv F (AlgebraicClosure F) G.obj (AlgebraicClosure v.Completion) p.ofConv x =
        MonoidAlgebra.lift (AlgebraicClosure F) (AlgebraicClosure v.Completion) (Multiplicative X)
          (cocharacterValue D y c) (torusCoordinate D x) := by
  -- the values of characters at a point of the torus
  have hval (t : WithConv (CommHopfAlgCat.quotient G.obj D.torus →ₐ[F] AlgebraicClosure v.Completion)) (χ : X) :
      torusCharacterValue D i χ t = AlgHom.liftEquiv F (AlgebraicClosure F) _ (AlgebraicClosure v.Completion) t.ofConv
        (D.characterEquiv χ).toMul.val := by
    rw [torusCharacterValue]
    generalize (D.characterEquiv χ).toMul.val = z
    induction z using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul a b => simp [← hi, Algebra.smul_def]
  refine Iff.trans ?_ (exists_comp_eq_and_forall_eq_iff (CommHopfAlgCat.mkQuotient_surjective G.obj D.torus)
    (cocharacterValue D y c) p.ofConv)
  constructor
  · rintro ⟨t, rfl, ht⟩
    refine ⟨t.ofConv, (congrArg WithConv.ofConv (BialgHom.mapDomain_apply ..)).symm, fun χ ↦ ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, (D.characterEquiv x).toMul = χ := ⟨D.characterEquiv.symm (.ofMul χ), by simp⟩
    rw [← hval, ht, torusCharacterMulEquiv_characterEquiv]
    rfl
  · rintro ⟨t, ht, hχ⟩
    refine ⟨toConv t, (BialgHom.mapDomain_apply ..).trans (WithConv.ofConv_injective ht), fun χ ↦ ?_⟩
    rw [hval]
    refine (hχ _).trans ?_
    rw [torusCharacterMulEquiv_characterEquiv]
    rfl

end Cocharacters

/-- Dominant cocharacters correspond to dominant cocharacters. -/
theorem RootDataIso.isDominantCoweight_iff {G' : FiniteTypeCommHopfAlgCat.{0, 0} F} {D₂ : AbsoluteRootData G' ι₂ X₂ Y₂}
    (e : RootDataIso D₁ D₂) (y : Y₁) : IsDominantCoweight D₂ (e.cocharacterEquiv y) ↔ IsDominantCoweight D₁ y := by
  refine e.equiv.indexEquiv.surjective.forall.trans (forall_congr' fun i ↦ ?_)
  refine imp_congr (e.mem_support_iff i) (iff_of_eq (congrArg (0 ≤ ·) ?_))
  rw [← e.toLinearMap_weightEquiv_cocharacterEquiv]
  exact congrArg (fun x ↦ D₂.rootDatum.toLinearMap x (e.cocharacterEquiv y))
    (RootPairing.Hom.root_weightMap_apply _ _ i e.equiv.toHom).symm

/-- A cocharacter over `F_v` that is conjugate to the cocharacter `y` of the one torus is conjugate to the corresponding
cocharacter of the other torus. -/
private theorem LocalCocharacter.IsConjugateTo.transport {e : RootDataIso D₁ D₂} (he : e.IsInner)
    {l : LocalCocharacter G v} {i : PlaceEmbedding v} {y : Y₁} (hl : l.IsConjugateTo D₁ i y) :
    l.IsConjugateTo D₂ i (e.cocharacterEquiv y) := by
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure v.Completion) := i.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure v.Completion) :=
    .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  obtain ⟨g, hg⟩ := he
  obtain ⟨p, hp⟩ := hl
  obtain ⟨q, hq⟩ := exists_forall_liftEquiv_conj_eq (Ω := AlgebraicClosure v.Completion) hg
  refine ⟨q * p, fun c ↦ (isTorusCocharacterValue_iff D₂ i (fun _ ↦ rfl) _ c _).mpr ?_⟩
  have hφ : (cocharacterValue D₂ (e.cocharacterEquiv y) c).comp e.characterMulEquiv.toMonoidHom =
      cocharacterValue D₁ y c := MonoidHom.ext fun m ↦ by
    have h := e.toLinearMap_weightEquiv_cocharacterEquiv m.toAdd y
    exact congrArg (fun n : ℤ ↦ ((c ^ n : (AlgebraicClosure v.Completion)ˣ) : AlgebraicClosure v.Completion)) h
  have h := hq (cocharacterValue D₂ (e.cocharacterEquiv y) c) (p * l.eval (AlgebraicClosure v.Completion) c * p⁻¹) (by
    rw [hφ]
    exact (isTorusCocharacterValue_iff D₁ i (fun _ ↦ rfl) y c _).mp (hp c))
  simpa only [mul_assoc, mul_inv_rev] using h

/-- **Conjugacy of cocharacters does not depend on the root data**: the cocharacter `l` over `F_v` is conjugate to the
cocharacter `y` of the one torus if and only if it is conjugate to the corresponding cocharacter of the other torus. -/
theorem RootDataIso.IsInner.isConjugateTo_iff {e : RootDataIso D₁ D₂} (he : e.IsInner) (l : LocalCocharacter G v)
    (i : PlaceEmbedding v) (y : Y₁) : l.IsConjugateTo D₂ i (e.cocharacterEquiv y) ↔ l.IsConjugateTo D₁ i y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.transport he⟩
  have h' := h.transport he.symm
  rwa [e.cocharacterEquiv_symm, AddEquiv.symm_apply_apply] at h'

/-! ### Satake parameters and functorial lifts -/

variable [IsGlobalFunctionField k F]

/-- **Whether a group is unramified at a place does not depend on the root data.** -/
theorem RootDataIso.isUnramifiedAt_iff (e : RootDataIso D₁ D₂) : IsUnramifiedAt D₂ v ↔ IsUnramifiedAt D₁ v := by
  have h (σ : Field.absoluteGaloisGroup F) : D₂.galoisAction σ = 1 ↔ D₁.galoisAction σ = 1 := by
    rw [← e.autCongr_galoisAction, EmbeddingLike.map_eq_one_iff]
  exact ⟨fun hv ↦ ⟨hv.exists_isBorelOver, fun w hw ↦ (h _).mp (hv.galoisAction_eq_one w hw)⟩,
    fun hv ↦ ⟨hv.exists_isBorelOver, fun w hw ↦ (h _).mpr (hv.galoisAction_eq_one w hw)⟩⟩

variable {W : Type} [AddCommGroup W] [Module ℂ W] {Gd : DualGroup D₁} {Hd : DualGroup D₁'}

/-- **Satake parameters do not depend on the root data.** -/
theorem RootDataIso.IsInner.isSatakeParameter_iff {e : RootDataIso D₁ D₂} (he : e.IsInner) {Φ : GeometricFrobenius v}
    {σ : Representation ℂ (Points G v.Completion) W} {x : Gd.LGroup k} :
    IsSatakeParameter (Gd.transport e) Φ σ ((Gd.toTransport k e).toMonoidHom x) ↔ IsSatakeParameter Gd Φ σ x := by
  constructor
  · intro hx
    obtain ⟨B, χ, τ, hB, hχ, hS, ⟨g, hg⟩, hτ⟩ := hx.exists_principalSeries
    refine ⟨hx.exists_fixed, B, χ, τ.comp (AddEquiv.toMultiplicative e.cocharacterEquiv).toMonoidHom, hB, hχ, hS,
      ⟨g, hg⟩, fun l y hl hy hc ϖ b hϖ hb ↦ ?_⟩
    exact hτ l (e.cocharacterEquiv y) hl ((e.isDominantCoweight_iff y).mpr hy) ((he.isConjugateTo_iff l _ y).mpr hc)
      ϖ b hϖ hb
  · intro hx
    obtain ⟨B, χ, τ, hB, hχ, hS, ⟨g, rfl⟩, hτ⟩ := hx.exists_principalSeries
    refine ⟨hx.exists_fixed, B, χ, τ.comp (AddEquiv.toMultiplicative e.cocharacterEquiv.symm).toMonoidHom, hB, hχ, hS,
      ⟨g, ?_⟩, fun l y hl hy hc ϖ b hϖ hb ↦ ?_⟩
    · rw [map_mul, map_mul, map_mul, map_inv, DualGroup.toTransport_inl_torusPoint, DualGroup.toTransport_inr]
      rfl
    · obtain ⟨y, rfl⟩ := e.cocharacterEquiv.surjective y
      rw [hτ l y hl ((e.isDominantCoweight_iff y).mp hy) ((he.isConjugateTo_iff l _ y).mp hc) ϖ b hϖ hb]
      exact congrArg τ (congrArg Multiplicative.ofAdd (e.cocharacterEquiv.symm_apply_apply y).symm)

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ (Points G (Adele k F)) V} {π' : Representation ℂ (Points H (Adele k F)) V'}

/-- The Satake parameters of the local components do not depend on the root data. -/
theorem RootDataIso.IsInner.isSatakeParameterAt_iff {e : RootDataIso D₁ D₂} (he : e.IsInner)
    {Φ : GeometricFrobenius v} {x : Gd.LGroup k} :
    IsSatakeParameterAt (Gd.transport e) π Φ ((Gd.toTransport k e).toMonoidHom x) ↔ IsSatakeParameterAt Gd π Φ x := by
  constructor
  · rintro ⟨W, _, _, σ, hσ, h⟩
    exact ⟨W, _, _, σ, hσ, he.isSatakeParameter_iff.mp h⟩
  · rintro ⟨W, _, _, σ, hσ, h⟩
    exact ⟨W, _, _, σ, hσ, he.isSatakeParameter_iff.mpr h⟩

/-- **The good places do not depend on the root data.** -/
theorem goodPlaces_transport (e : RootDataIso D₁ D₂) (e' : RootDataIso D₁' D₂') (r : LHom k Gd Hd) :
    goodPlaces (LHom.transport e e' r) π = goodPlaces r π :=
  Set.ext fun _ ↦
    ⟨fun hv ↦ ⟨e.isUnramifiedAt_iff.mp hv.source, e'.isUnramifiedAt_iff.mp hv.target, hv.lHom, hv.exists_fixed⟩,
      fun hv ↦ ⟨e.isUnramifiedAt_iff.mpr hv.source, e'.isUnramifiedAt_iff.mpr hv.target, hv.lHom, hv.exists_fixed⟩⟩

/-- **Functorial lifts on a set of places do not depend on the root data.** -/
theorem isLiftOn_transport_iff {P : PinnedForm k H} {r : LHom k Gd Hd} {S : Set (Place k F)} {e : RootDataIso D₁ D₂}
    (he : e.IsInner) {e' : RootDataIso D₁' D₂'} (he' : e'.IsInner) :
    IsLiftOn P (LHom.transport e e' r) π π' S ↔ IsLiftOn P r π π' S := by
  constructor
  · intro h
    refine ⟨⟨fun v hv Φ ↦ ?_, fun v hv Φ x hx ↦ ?_⟩, h.isAutomorphic, h.isAdmissible, h.exists_fixed⟩
    · obtain ⟨x, hx⟩ := h.exists_parameter v hv Φ
      exact ⟨(Gd.ofTransport k e).toMonoidHom x, he.isSatakeParameterAt_iff.mp hx⟩
    · exact he'.isSatakeParameterAt_iff.mp (h.map_parameter v hv Φ _ (he.isSatakeParameterAt_iff.mpr hx))
  · intro h
    refine ⟨⟨fun v hv Φ ↦ ?_, fun v hv Φ x hx ↦ ?_⟩, h.isAutomorphic, h.isAdmissible, h.exists_fixed⟩
    · obtain ⟨x, hx⟩ := h.exists_parameter v hv Φ
      exact ⟨_, he.isSatakeParameterAt_iff.mpr hx⟩
    · exact he'.isSatakeParameterAt_iff.mpr (h.map_parameter v hv Φ ((Gd.ofTransport k e).toMonoidHom x)
        (he.isSatakeParameterAt_iff.mp hx))

/-- **Functorial lifts do not depend on the root data.** -/
theorem isFunctorialLift_transport_iff {P : PinnedForm k H} {r : LHom k Gd Hd} {e : RootDataIso D₁ D₂} (he : e.IsInner)
    {e' : RootDataIso D₁' D₂'} (he' : e'.IsInner) :
    IsFunctorialLift P (LHom.transport e e' r) π π' ↔ IsFunctorialLift P r π π' := by
  rw [isFunctorialLift_iff_isLiftOn, isFunctorialLift_iff_isLiftOn, goodPlaces_transport, isLiftOn_transport_iff he he']

/-- Functorial lifts on a set of places do not depend on the choice of the dual groups. -/
theorem isLiftOn_congr_iff {P : PinnedForm k H} {Gd' : DualGroup D₁} {Hd' : DualGroup D₁'} {r : LHom k Gd Hd}
    {S : Set (Place k F)} (e : DualGroup.PinnedIso Gd Gd') (e' : DualGroup.PinnedIso Hd Hd') :
    IsLiftOn P (LHom.congr e e' r) π π' S ↔ IsLiftOn P r π π' S := by
  have h {Gd Gd' : DualGroup D₁} {Hd Hd' : DualGroup D₁'} (e : DualGroup.PinnedIso Gd Gd')
      (e' : DualGroup.PinnedIso Hd Hd') {r : LHom k Gd Hd} (h : IsLiftOn P r π π' S) :
      IsLiftOn P (LHom.congr e e' r) π π' S := by
    refine ⟨⟨fun v hv Φ ↦ ?_, fun v hv Φ x hx ↦ ?_⟩, h.isAutomorphic, h.isAdmissible, h.exists_fixed⟩
    · obtain ⟨x, hx⟩ := h.exists_parameter v hv Φ
      exact ⟨_, hx.toLHom e⟩
    · exact (h.map_parameter v hv Φ _ (hx.toLHom e.symm)).toLHom e'
  refine ⟨fun h' ↦ ?_, h e e'⟩
  simpa [← LHom.congr_symm] using h e.symm e'.symm h'

/-- **Functorial lifts do not depend on the choice of the root data and the dual groups.** For any two choices the
L-homomorphisms correspond to each other. Corresponding L-homomorphisms have the same good places, and they have the
same functorial lifts on every set of places. -/
theorem exists_lHom_equiv_isLiftOn_iff (Gd₁ : DualGroup D₁) (Gd₂ : DualGroup D₂) (Hd₁ : DualGroup D₁')
    (Hd₂ : DualGroup D₂') :
    ∃ Θ : LHom k Gd₁ Hd₁ ≃ LHom k Gd₂ Hd₂, ∀ (r : LHom k Gd₁ Hd₁) {V : Type} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (Points G (Adele k F)) V), goodPlaces (Θ r) π = goodPlaces r π ∧
        ∀ (P : PinnedForm k H) (S : Set (Place k F)) {V' : Type} [AddCommGroup V'] [Module ℂ V']
          (π' : Representation ℂ (Points H (Adele k F)) V'), IsLiftOn P (Θ r) π π' S ↔ IsLiftOn P r π π' S := by
  obtain ⟨e, he⟩ := exists_rootDataIso_isInner D₁ D₂
  obtain ⟨e', he'⟩ := exists_rootDataIso_isInner D₁' D₂'
  let a := DualGroup.pinnedIso (Gd₁.transport e) Gd₂
  let a' := DualGroup.pinnedIso (Hd₁.transport e') Hd₂
  exact ⟨(LHom.transport e e').trans (LHom.congr a a'), fun r _ _ _ π ↦
    ⟨(goodPlaces_congr a a' _).trans (goodPlaces_transport e e' r), fun P S _ _ _ π' ↦
      (isLiftOn_congr_iff a a').trans (isLiftOn_transport_iff he he')⟩⟩

/-- **The main theorem does not depend on the choice of the root data and the dual groups.** For any two choices the
L-homomorphisms correspond to each other, and corresponding L-homomorphisms have the same functorial lifts. -/
theorem exists_lHom_equiv_isFunctorialLift_iff_of_absoluteRootData (Gd₁ : DualGroup D₁) (Gd₂ : DualGroup D₂)
    (Hd₁ : DualGroup D₁') (Hd₂ : DualGroup D₂') :
    ∃ Θ : LHom k Gd₁ Hd₁ ≃ LHom k Gd₂ Hd₂, ∀ (r : LHom k Gd₁ Hd₁) {V V' : Type} [AddCommGroup V] [Module ℂ V]
      [AddCommGroup V'] [Module ℂ V'] (π : Representation ℂ (Points G (Adele k F)) V)
      (π' : Representation ℂ (Points H (Adele k F)) V') (P : PinnedForm k H),
      IsFunctorialLift P (Θ r) π π' ↔ IsFunctorialLift P r π π' := by
  obtain ⟨Θ, hΘ⟩ := exists_lHom_equiv_isLiftOn_iff (k := k) Gd₁ Gd₂ Hd₁ Hd₂
  refine ⟨Θ, fun r _ _ _ _ _ _ π π' P ↦ ?_⟩
  rw [isFunctorialLift_iff_isLiftOn, isFunctorialLift_iff_isLiftOn, (hΘ r π).1, (hΘ r π).2]

end Functoriality
