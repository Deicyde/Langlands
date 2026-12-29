/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.PrincipalSeries
import Functoriality.Group.Fibers.Reductive
import Functoriality.Group.Fibers.Smooth
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FlatModel
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure

/-!
# Hyperspecial subgroups at almost all places

A connected reductive group over a global function field has a reductive model over the complement of finitely many
places. Its integral points are hyperspecial subgroups at almost all places, and every open subgroup of `G(𝔸)` contains
almost all of them.

## The proof

Let `O` be the ring of functions that are regular outside one place. It is a Dedekind domain with fraction field `F`, so
`G` has a model `A` of finite type over `O`, the closure of `G` in some `GL_n`. Almost all fibres of `A` are smooth and
reductive (see `Functoriality/Group/Fibers/`). So `A` is a reductive model of `G` over the integers of `F_v` for almost
all `v`, and `K v` is the group of its integral points.

The second statement needs only one property of the model. Every regular function on `G` is a linear combination over
`F` of elements of `A`, and so it takes integral values on almost all `K v`. Hence points of the groups `K v`, one for
each place, tend to `1` in `G(𝔸)` when `v` leaves every finite set (`Points.tendsto_ofLocal_cofinite`).
-/

@[expose] public section

open TauCeti CategoryTheory FiniteTypeCommHopfAlgCat
open scoped PlaceCompletionExtension TauCeti.PointTopology TensorProduct

namespace Functoriality

/-- **Reductive models over local rings.** Let `O` be a Dedekind domain with fraction field `F`. A connected reductive
group `G` over `F` has a model `A` of finite type over `O`, and there is a nonzero `s` in `O`, such that the base change
of `A` to every local `O`-algebra in which `s` is a unit is smooth and has a reductive special fibre. -/
theorem exists_model_forall_smooth_reductive (O : Type) [CommRing O] [IsDedekindDomain O] {F : Type} [Field F]
    [Algebra O F] [IsFractionRing O F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (hG : reductiveCommHopfAlgProperty F G) :
    ∃ (A : FiniteTypeCommHopfAlgCat.{0, 0} O) (_ : baseChange (K := F) A ≅ G) (s : O), s ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [IsLocalRing R] [Algebra O R], IsUnit (algebraMap O R s) →
        Algebra.Smooth R (R ⊗[O] A) ∧ reductiveCommHopfAlgProperty (IsLocalRing.ResidueField R) (baseChange A) := by
  obtain ⟨A₀, -, _, ⟨f⟩⟩ := CommHopfAlgCat.exists_flat_bialgEquiv_baseChange O F G.obj
  let A : FiniteTypeCommHopfAlgCat.{0, 0} O := ⟨A₀, inferInstanceAs (Algebra.FiniteType O A₀)⟩
  let e : baseChange (K := F) A ≅ G := ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk f)
  have hA := (reductiveCommHopfAlgProperty F).prop_of_iso e.symm hG
  -- `A` is smooth where `s` is a unit, and its fibres are reductive where `t ≠ 0`
  obtain ⟨s, hs, hsA⟩ := exists_forall_smooth_baseChange F A hA.smooth
  obtain ⟨t, ht, htA⟩ := forAlmostAllFibers_reductive F A hA
  refine ⟨A, e, s * t, mul_ne_zero hs ht, fun R _ _ _ hst ↦ ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hst
  exact ⟨hsA R hst.1, htA _ (hst.2.map (algebraMap R _)).ne_zero⟩

open IntegralModel in
/-- Let `A` be a model over `O` of a connected reductive group `G` over `F`. If the base change of `A` to a local
`O`-algebra `R` is smooth and has a reductive special fibre, then it is a reductive model of `G_L` for every field `L`
over `F` and `R`. Under both identifications, `e` and `i`, the elements of `A` are the same functions on `G_L`. -/
theorem exists_iso_isReductive_baseChange {O F R L : Type} [CommRing O] [Field F] [Algebra O F] [CommRing R]
    [IsLocalRing R] [Algebra O R] [Field L] [Algebra F L] [Algebra R L]
    (h : ∀ a : O, algebraMap F L (algebraMap O F a) = algebraMap R L (algebraMap O R a))
    {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (hG : reductiveCommHopfAlgProperty F G)
    {A : FiniteTypeCommHopfAlgCat.{0, 0} O} (e : baseChange (K := F) A ≅ G) (hs : Algebra.Smooth R (R ⊗[O] A))
    (hr : reductiveCommHopfAlgProperty (IsLocalRing.ResidueField R) (baseChange A)) :
    ∃ i : baseChange (K := L) (baseChange (K := R) A) ≅ baseChange G,
      (SmoothModel.mk (baseChange A) hs i).IsReductive ∧
        ∀ a : A, toBialgHom i.hom (1 ⊗ₜ (1 ⊗ₜ a)) = 1 ⊗ₜ toBialgHom e.hom (1 ⊗ₜ a) := by
  let _ : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F L := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower O R L := .of_algebraMap_eq h
  -- `R ⊗ A` is a model of `G`, since `L ⊗ (R ⊗ A) = L ⊗ A = L ⊗ (F ⊗ A) = L ⊗ G`
  refine ⟨baseChangeTowerIso O L A ≪≫ (baseChangeTowerIso O L A).symm ≪≫ baseChangeFunctor.mapIso e,
    (SmoothModel.isReductive_iff _).2 ⟨hG.baseChange,
      (reductiveCommHopfAlgProperty _).prop_of_iso (baseChangeTowerIso O _ A).symm hr⟩, fun a ↦ ?_⟩
  rw [Iso.trans_hom, toBialgHom_comp, BialgHom.comp_apply, baseChangeTowerIso_hom_apply, one_smul,
    Iso.trans_hom, toBialgHom_comp, BialgHom.comp_apply, Iso.symm_hom, baseChangeTowerIso_inv_apply,
    Functor.mapIso_hom, baseChangeFunctor_map, baseChangeMap_apply_tmul]

open IntegralModel in
/-- If a model `A` of `G` is reductive over `R`, then `A` takes values in `R` on a hyperspecial subgroup of `G(L)`. -/
private theorem exists_isHyperspecialSubgroup_forall_mem {O F L : Type} [CommRing O] [Field F] [Algebra O F] [Field L]
    [Algebra F L] {R : ValuationSubring L} [Algebra O R]
    (h : ∀ a : O, algebraMap F L (algebraMap O F a) = algebraMap O R a)
    {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (hG : reductiveCommHopfAlgProperty F G)
    {A : FiniteTypeCommHopfAlgCat.{0, 0} O} (e : baseChange (K := F) A ≅ G) (hs : Algebra.Smooth R (R ⊗[O] A))
    (hr : reductiveCommHopfAlgProperty (IsLocalRing.ResidueField R) (baseChange A)) :
    ∃ P : Subgroup (WithConv (baseChange (K := L) G →ₐ[L] L)), IsHyperspecialSubgroup R P ∧
      ∀ g ∈ P, ∀ a : A, g.ofConv (1 ⊗ₜ toBialgHom e.hom (1 ⊗ₜ a)) ∈ R := by
  obtain ⟨i, hi, hiA⟩ := exists_iso_isReductive_baseChange (L := L) h hG e hs hr
  refine ⟨_, hi.isHyperspecialSubgroup, fun g hg a ↦ ?_⟩
  simpa [hiA] using ((SmoothModel.mk (baseChange A) hs i).mem_integralPoints_iff g).1 hg (1 ⊗ₜ a)

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F}

variable (k F) in
/-- `F` is the fraction field of a Dedekind domain `O`, and each nonzero `s` in `O` is a unit at almost all places. -/
private theorem exists_isDedekindDomain_forall_isUnit :
    ∃ O : Subalgebra k F, IsDedekindDomain O ∧ IsFractionRing O F ∧ ∀ s : O, s ≠ 0 →
      ∀ᶠ v : Place k F in Filter.cofinite, ∃ φ : O →+* v.completionPlace.integers,
        (∀ a : O, algebraMap F v.Completion a = φ a) ∧ IsUnit (φ s) := by
  have hF := IsGlobalFunctionField.isFunctionField k F
  obtain ⟨v₀⟩ := Place.nonempty hF
  have hv₀ := Set.finite_singleton v₀
  -- the functions that are regular outside one place `v₀`
  refine ⟨holomorphyRing {v₀}ᶜ, isDedekindDomain_holomorphyRing_compl hF hv₀,
    isFractionRing_holomorphyRing hF ⟨v₀, by simp⟩, fun s hs ↦ ?_⟩
  filter_upwards [hv₀.compl_mem_cofinite, Adele.eventually_mem_integers k F (s : F)⁻¹] with v hv hsv
  refine ⟨((algebraMap F v.Completion).comp (algebraMap _ F)).codRestrict _ fun a ↦ ?_, fun a ↦ rfl,
    .of_mul_eq_one ⟨_, hsv⟩ (Subtype.ext ?_)⟩
  · simpa [Place.mem_integers_iff] using mem_holomorphyRing_iff.1 a.2 v hv
  · change algebraMap F v.Completion s * v.completionEmbedding (s : F)⁻¹ = 1
    rw [v.algebraMap_completion, ← map_mul, mul_inv_cancel₀ (by simpa using hs), map_one]

open scoped ValuativeRel in
variable (k F) in
/-- `F` is the fraction field of a Dedekind domain `O`, and each nonzero `s` in `O` is a unit in `𝒪[F_v]` at almost all
places `v`. -/
theorem exists_isDedekindDomain_forall_isUnit_integer :
    ∃ O : Subalgebra k F, IsDedekindDomain O ∧ IsFractionRing O F ∧ ∀ s : O, s ≠ 0 →
      ∀ᶠ v : Place k F in Filter.cofinite, ∃ φ : O →+* 𝒪[v.Completion],
        (∀ a : O, algebraMap F v.Completion a = φ a) ∧ IsUnit (φ s) := by
  obtain ⟨O, h₁, h₂, hO⟩ := exists_isDedekindDomain_forall_isUnit k F
  refine ⟨O, h₁, h₂, fun s hs ↦ (hO s hs).mono fun v ⟨φ, hφ, hφs⟩ ↦
    ⟨(v.integerCompletionEquiv.symm : _ →+* _).comp φ, fun a ↦ ?_, hφs.map v.integerCompletionEquiv.symm⟩⟩
  simp [hφ]

/-- There are `K v`, hyperspecial at almost all `v`, such that each function on `G` is integral on almost all `K v`. -/
private theorem exists_isHyperspecial_forall_mem_integers (hG : reductiveCommHopfAlgProperty F G) :
    ∃ K : ∀ v : Place k F, Subgroup (Points G v.Completion),
      (∀ᶠ v in Filter.cofinite, IsHyperspecial G v (K v)) ∧
        ∀ a : G.obj, ∀ᶠ v in Filter.cofinite, ∀ g ∈ K v, g.ofConv a ∈ v.completionPlace.integers := by
  -- a model `A` of `G` over a Dedekind domain `O` that is reductive where `s` is a unit
  obtain ⟨O, _, _, hO⟩ := exists_isDedekindDomain_forall_isUnit k F
  obtain ⟨A, e, s, hs, hA⟩ := exists_model_forall_smooth_reductive O hG
  -- the integral points of the model at the places where `s` is a unit
  have h : ∀ᶠ v : Place k F in Filter.cofinite, ∃ K : Subgroup (Points G v.Completion), IsHyperspecial G v K ∧
      ∀ g ∈ K, ∀ a : A, g.ofConv (toBialgHom e.hom (1 ⊗ₜ a)) ∈ v.completionPlace.integers := by
    filter_upwards [hO s hs] with v ⟨φ, hφ, hφs⟩
    let _ := φ.toAlgebra
    obtain ⟨hAs, hAr⟩ := hA v.completionPlace.integers hφs
    obtain ⟨P, hP, hPA⟩ := exists_isHyperspecialSubgroup_forall_mem hφ hG e hAs hAr
    refine ⟨P.comap (localPointsEquiv G v).toMulEquiv.toMonoidHom, ?_, fun g hg a ↦ ?_⟩
    · rwa [IsHyperspecial, Subgroup.map_comap_eq_self_of_surjective (localPointsEquiv G v).surjective]
    · simpa [localPointsEquiv] using hPA _ hg a
  obtain ⟨K, hK⟩ := Filter.skolem.1 h
  refine ⟨K, hK.mono fun v hv ↦ hv.1, fun a ↦ ?_⟩
  -- the elements of `A` span the coordinate ring of `G` over `F`
  obtain ⟨a, rfl⟩ : ∃ b, toBialgHom e.hom b = a := ⟨_, toBialgHom_hom_inv_apply e a⟩
  induction a using TensorProduct.inductionOn with
  | tmul c a =>
    filter_upwards [hK, Adele.eventually_mem_integers k F c] with v hv hc g hg
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, Algebra.smul_def, v.algebraMap_completion]
    exact mul_mem hc (hv.2 g hg a)
  | add x y hx hy =>
    filter_upwards [hx, hy] with v hx hy g hg
    simpa using add_mem (hx g hg) (hy g hg)

/-- A connected reductive group over a global function field has subgroups `K v` of `G(F_v)` that are hyperspecial at
almost all places `v` and such that every open subgroup of `G(𝔸)` contains almost all of them. -/
theorem exists_isHyperspecial_forall_openSubgroup (hG : reductiveCommHopfAlgProperty F G) :
    ∃ K : ∀ v : Place k F, Subgroup (Points G v.Completion),
      (∀ᶠ v in Filter.cofinite, IsHyperspecial G v (K v)) ∧
        ∀ U : OpenSubgroup (Points G (Adele k F)),
          ∀ᶠ v in Filter.cofinite, (K v).map (Points.ofLocal G v) ≤ (U : Subgroup (Points G (Adele k F))) := by
  obtain ⟨K, hK, hKG⟩ := exists_isHyperspecial_forall_mem_integers (k := k) hG
  refine ⟨K, hK, fun U ↦ ?_⟩
  -- choose a point of each `K v` whose image is not in `U`, if there is one; the images of these points tend to `1`
  have h (v : Place k F) : ∃ g ∈ K v, Points.ofLocal G v g ∈ U →
      (K v).map (Points.ofLocal G v) ≤ (U : Subgroup (Points G (Adele k F))) := by
    by_contra! hv
    exact (hv 1 (one_mem _)).2 (Subgroup.map_le_iff_le_comap.2 fun g hg ↦ (hv g hg).1)
  choose g hg hgU using h
  have hlim := Points.tendsto_ofLocal_cofinite G fun a ↦ (hKG a).mono fun v hv ↦ hv _ (hg v)
  exact (hlim.eventually_mem (U.isOpen.mem_nhds U.one_mem)).mono hgU

end Functoriality
