/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.Fibers.Model
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.Algebra.Algebra.Subalgebra.CodRestrictBase
import TauCeti.Algebra.MonoidAlgebra.Adjoin
import TauCeti.Algebra.MonoidAlgebra.SubalgebraCoefficients

/-!
# Flat models of a group with a split torus and finitely many points

Let `G` be an affine group of finite type over a field `K` with a split maximal torus `T` of rank `r`. A `SplitModel` of
`(G, T)` over a ring `O` with a homomorphism `O → K` is a flat model `A` of `G` over `O`
(`Functoriality.FlatModel`) together with a closed subgroup of `A` that is a split torus of rank `r` over `O`, with the
same characters `ℤ^r` as `T`, and that becomes `T` over `K`. A point `g` of `G` over `K` is *integral* for the model if
it comes from a point of `A` over `O` (`SplitModel.IsIntegralPoint`).

If `K` is an extension of a field `k₀`, then for every finite set of points of `G` over `K` there is a split model over
a finitely generated `k₀`-subalgebra `O` of `K` for which these points are integral (`exists_splitModel`).

In the application the points normalize `T` and induce the reflections in the roots. As the characters of the torus over
`O` are those of `T`, an integral point that normalizes `T` also normalizes the torus over `O`, and it induces the same
automorphism of the characters (`SplitModel.mem_weylGroup_of_isIntegralPoint`). So the fibres of the model have the same
coroots as `G`, by `SplitMaximalTorus.coroot_rootDatum_eq_of_mem_weylGroup`.

The torus over `O` is not required to be a maximal torus in the fibres of `A`. For a reductive group `G` this is true
over a nonempty open subset of the spectrum of `O`, but it is not proved here. To pass to an open subset one inverts an
element of `O`. If `O → K` factors over `O'`, then a split model over `O` gives one over `O'`
(`SplitModel.baseChange`), and integral points stay integral (`SplitModel.IsIntegralPoint.baseChange`).

## The construction

Start with a flat model over a finitely generated subalgebra `O₀` of `K` (`exists_flatModel`), and let `b` run through
finitely many generators of its coordinate ring. There are finitely many elements of `K` such that every subalgebra `O`
of `K` that contains `O₀` and these elements has the following properties.

* The restrictions of the functions `b` to `T` are linear combinations of characters with coefficients in `O`. So the
  restriction of functions from `G` to `T` is defined over `O`.
* For each `χ` in a finite set that generates the characters as a monoid, some function on `G` that restricts to `χ` is
  a polynomial in the functions `b` with coefficients in `O`. So the restriction of functions over `O` is surjective,
  and the torus over `O` is a closed subgroup of the base change of the model to `O`.
* The values of the functions `b` at the given points are in `O`. So the points are integral; it is enough to check this
  on generators (`SplitModel.isIntegralPoint_iff_of_adjoin_eq_top`).

## References

* A. Grothendieck, *Éléments de géométrie algébrique* IV₃, §8.
* B. Conrad, *Reductive Group Schemes* (2014), §3.1.
-/

@[expose] public section

open CategoryTheory TauCeti WithConv
open scoped TensorProduct

universe u v

namespace Functoriality

variable {K : Type u} [Field K] {H : CommHopfAlgCat.{u} K} [Algebra.FiniteType K H] {r : ℕ}

/-- A **split model** over `O` of an affine group `G` over `K` with a split maximal torus `T`: a flat model of `G` with
a closed subgroup that is a split torus over `O` and that becomes `T` over `K`, with the same coordinates of the
characters. -/
structure SplitModel (O : Type u) [CommRing O] [Algebra O K] (T : SplitMaximalTorus K H r) extends FlatModel O H where
  /-- The restriction of functions from the model to the split torus over `O`. -/
  torus : obj →ₐc[O] MonoidAlgebra O (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
  /-- The split torus is a closed subgroup of the model. -/
  torus_surjective : Function.Surjective torus
  /-- Over `K` the split torus becomes `T`. -/
  torus_compat (a : obj) : T.coordinateMap.hom (iso.hom.hom (1 ⊗ₜ a)) =
    MonoidAlgebra.mapAlgHom _ (Algebra.ofId O K) (torus a)

/-- A point `g` of `G` over `K` is **integral** for a split model over `O` if the functions on the model have values in
`O` at `g`, that is, if `g` comes from a point of the model over `O`. -/
def SplitModel.IsIntegralPoint {O : Type u} [CommRing O] [Algebra O K] {T : SplitMaximalTorus K H r}
    (M : SplitModel O T) (g : WithConv (H →ₐ[K] K)) : Prop :=
  ∃ g₀ : WithConv (M.obj →ₐ[O] O), ∀ a : M.obj, g.ofConv (M.iso.hom.hom (1 ⊗ₜ a)) = algebraMap O K (g₀.ofConv a)

/-- Integrality of a point `g` can be checked on generators: if `s` generates the coordinate ring of the model over `O`,
then `g` is integral if and only if the functions in `s` have values in `O` at `g`. -/
theorem SplitModel.isIntegralPoint_iff_of_adjoin_eq_top {O : Type u} [CommRing O] [Algebra O K] [FaithfulSMul O K]
    {T : SplitMaximalTorus K H r} (M : SplitModel O T) {s : Set M.obj} (hs : Algebra.adjoin O s = ⊤)
    {g : WithConv (H →ₐ[K] K)} :
    M.IsIntegralPoint g ↔ ∀ a ∈ s, g.ofConv (M.iso.hom.hom (1 ⊗ₜ a)) ∈ (⊥ : Subalgebra O K) := by
  refine ⟨fun ⟨g₀, hg₀⟩ a _ ↦ ⟨g₀.ofConv a, (hg₀ a).symm⟩, fun h ↦ ?_⟩
  let φ : M.obj →ₐ[O] K :=
    ((g.ofConv.comp M.iso.hom.hom.toAlgHom).restrictScalars O).comp Algebra.TensorProduct.includeRight
  have hφ (a : M.obj) : φ a ∈ (⊥ : Subalgebra O K) := by
    have : Algebra.adjoin O s ≤ (⊥ : Subalgebra O K).comap φ := Algebra.adjoin_le h
    exact this (hs ▸ Algebra.mem_top)
  exact ⟨toConv (φ.codRestrictBase hφ), fun a ↦ (φ.algebraMap_codRestrictBase hφ a).symm⟩

/-- The base change of a split model along `O → O'`, for a homomorphism `O → K` that factors over `O'`. The main example
is a localization `O'` of `O`. -/
noncomputable def SplitModel.baseChange {O : Type u} [CommRing O] [Algebra O K] {T : SplitMaximalTorus K H r}
    (M : SplitModel O T) (O' : Type u) [CommRing O'] [Algebra O O'] [Algebra O' K] [IsScalarTower O O' K] :
    SplitModel O' T where
  toFlatModel := M.toFlatModel.baseChange O'
  torus := M.torus.monoidAlgebraBaseChange O'
  torus_surjective := by
    rw [BialgHom.monoidAlgebraBaseChange_def]
    exact (MonoidAlgebra.scalarTensorBialgEquiv O O' (G := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))).surjective.comp
      (Algebra.TensorProduct.map_surjective (.id O' O') M.torus.toAlgHom Function.surjective_id M.torus_surjective)
  torus_compat a := by
    -- both sides are homomorphisms of algebras over `O'`, so it is enough to compare them on the functions `1 ⊗ a`
    let f : O' ⊗[O] M.obj →ₐ[O'] MonoidAlgebra K (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :=
      ((T.coordinateMap.hom.comp (M.toFlatModel.baseChange O').iso.hom.hom).toAlgHom.restrictScalars O').comp
        Algebra.TensorProduct.includeRight
    refine DFunLike.congr_fun (f := f) (g := (MonoidAlgebra.mapAlgHom _ (Algebra.ofId O' K)).comp
      (M.torus.monoidAlgebraBaseChange O').toAlgHom) (Algebra.TensorProduct.ext (Subsingleton.elim _ _) ?_) a
    ext a : 1
    change T.coordinateMap.hom ((M.toFlatModel.baseChange O').iso.hom.hom (1 ⊗ₜ (1 ⊗ₜ a))) =
      MonoidAlgebra.mapAlgHom _ (Algebra.ofId O' K) (M.torus.monoidAlgebraBaseChange O' (1 ⊗ₜ a))
    rw [M.toFlatModel.baseChange_iso_hom_one_tmul, M.torus_compat, BialgHom.monoidAlgebraBaseChange_tmul, one_smul]
    ext χ
    simp [Algebra.ofId_apply]

/-- A point of `G` over `K` that is integral for a split model over `O` is integral for its base change to `O'`. -/
theorem SplitModel.IsIntegralPoint.baseChange {O : Type u} [CommRing O] [Algebra O K] {T : SplitMaximalTorus K H r}
    {M : SplitModel O T} {g : WithConv (H →ₐ[K] K)} (hg : M.IsIntegralPoint g) (O' : Type u) [CommRing O']
    [Algebra O O'] [Algebra O' K] [IsScalarTower O O' K] : (M.baseChange O').IsIntegralPoint g := by
  obtain ⟨g₀, hg₀⟩ := hg
  let φ : O' ⊗[O] M.obj →ₐ[O'] O' :=
    Algebra.TensorProduct.lift (.id O' O') ((Algebra.ofId O O').comp g₀.ofConv) fun _ _ ↦ .all ..
  refine ⟨toConv φ, fun a ↦ ?_⟩
  let f : O' ⊗[O] M.obj →ₐ[O'] K :=
    ((g.ofConv.comp (M.toFlatModel.baseChange O').iso.hom.hom.toAlgHom).restrictScalars O').comp
      Algebra.TensorProduct.includeRight
  refine DFunLike.congr_fun (f := f) (g := (Algebra.ofId O' K).comp φ)
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _) ?_) a
  ext a : 1
  change g.ofConv ((M.toFlatModel.baseChange O').iso.hom.hom (1 ⊗ₜ (1 ⊗ₜ a))) = algebraMap O' K (φ (1 ⊗ₜ a))
  rw [M.toFlatModel.baseChange_iso_hom_one_tmul, hg₀]
  simp [φ, ← IsScalarTower.algebraMap_apply]

/-- Let `M` be a flat model over `O`. Suppose that the restrictions to `T` of generators of its coordinate ring have
coefficients in `O`, and that generators of the monoid of characters of `T` are restrictions of functions on the model.
Then `T` comes from a closed subgroup of `M` that is a split torus over `O`. -/
private theorem FlatModel.exists_torus {O : Type u} [CommRing O] [Algebra O K] [FaithfulSMul O K] (M : FlatModel O H)
    (T : SplitMaximalTorus K H r) {s : Set M.obj} (hs : Algebra.adjoin O s = ⊤)
    (h : ∀ a ∈ s, T.coordinateMap.hom (M.iso.hom.hom (1 ⊗ₜ a)) ∈ (MonoidAlgebra.mapAlgHom _ (Algebra.ofId O K)).range)
    {X : Set (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))} (hX : Submonoid.closure X = ⊤)
    (hX' : ∀ χ ∈ X, ∃ a : M.obj, T.coordinateMap.hom (M.iso.hom.hom (1 ⊗ₜ a)) = .single χ 1) :
    ∃ π : M.obj →ₐc[O] MonoidAlgebra O (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)), Function.Surjective π ∧
      ∀ a, T.coordinateMap.hom (M.iso.hom.hom (1 ⊗ₜ a)) = MonoidAlgebra.mapAlgHom _ (Algebra.ofId O K) (π a) := by
  have hinj := FaithfulSMul.algebraMap_injective O K
  let φ : MonoidAlgebra O (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[O] MonoidAlgebra K _ :=
    MonoidAlgebra.mapAlgHom _ (Algebra.ofId O K)
  let f : K ⊗[O] M.obj →ₐc[K] MonoidAlgebra K (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :=
    T.coordinateMap.hom.comp M.iso.hom.hom
  -- all functions on the model have restrictions with coefficients in `O`, so `f` is defined over `O`
  have hf (a : M.obj) : f (1 ⊗ₜ a) ∈ φ.range := by
    have : Algebra.adjoin O s ≤
        φ.range.comap ((f.toAlgHom.restrictScalars O).comp Algebra.TensorProduct.includeRight) :=
      Algebra.adjoin_le h
    exact this (hs ▸ Algebra.mem_top)
  obtain ⟨π, hπ⟩ := (BialgHom.exists_monoidAlgebraBaseChange_eq_iff hinj (F := f)).2 fun a χ ↦ by
    obtain ⟨x, hx⟩ := hf a
    rw [← hx]
    simp [φ]
  have hπ' (a : M.obj) : f (1 ⊗ₜ a) = φ (π a) := by
    rw [← hπ, BialgHom.monoidAlgebraBaseChange_tmul, one_smul]
  -- the image contains generators of the monoid algebra
  have hrange : π.toAlgHom.range = ⊤ := by
    rw [eq_top_iff, ← MonoidAlgebra.adjoin_image_of_eq_top hX, Algebra.adjoin_le_iff]
    rintro _ ⟨χ, hχ, rfl⟩
    obtain ⟨a, ha⟩ := hX' χ hχ
    refine ⟨a, MonoidAlgebra.mapAlgHom_injective hinj ((hπ' a).symm.trans (ha.trans ?_))⟩
    simp
  exact ⟨π, (AlgHom.range_eq_top π.toAlgHom).1 hrange, hπ'⟩

/-- If `G` has a flat model over a finitely generated subalgebra `O₀` of `K`, then for every finite set of points of `G`
over `K` the pair `(G, T)` has a split model over a finitely generated subalgebra for which the points are integral. -/
private theorem FlatModel.exists_splitModel {k₀ : Type v} [Field k₀] [Algebra k₀ K] {O₀ : Subalgebra k₀ K} (hO₀ : O₀.FG)
    (M₀ : FlatModel O₀ H) (T : SplitMaximalTorus K H r) (s : Finset (WithConv (H →ₐ[K] K))) :
    ∃ O : Subalgebra k₀ K, O.FG ∧ ∃ M : SplitModel O T, ∀ g ∈ s, M.IsIntegralPoint g := by
  classical
  -- generators `j b` of `H` that come from the given model, and functions `y χ` on `G` that restrict to generators `χ`
  -- of the characters
  let j (b : M₀.obj) : H := M₀.iso.hom.hom (1 ⊗ₜ b)
  obtain ⟨t, ht⟩ := M₀.finiteType.out
  obtain ⟨X, hX⟩ := Monoid.exists_of_isMulFG (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
  choose y hy using fun χ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) ↦ T.surjective (.single χ 1)
  -- `O` is generated by `O₀`, the coefficients of the restrictions of `j b` to `T`, the coefficients of `y χ` as a
  -- polynomial in the `j b`, and the values of `j b` at the points
  choose C₁ hC₁ using fun b ↦ MonoidAlgebra.exists_finset_mem_range_mapAlgHom (R := k₀) (T.coordinateMap.hom (j b))
  choose C₂ hC₂ using fun χ ↦ TauCeti.Algebra.exists_finset_forall_mem_adjoin.{u, u, u}
    (M₀.adjoin_image_eq_top ht ▸ Algebra.mem_top : y χ ∈ Algebra.adjoin K (j '' t))
  let C : Finset K := t.biUnion C₁ ∪ X.biUnion C₂ ∪ s.biUnion fun g ↦ t.image fun b ↦ g.ofConv (j b)
  let O : Subalgebra k₀ K := O₀ ⊔ Algebra.adjoin k₀ C
  have hC : (C : Set K) ⊆ O := Algebra.subset_adjoin.trans (le_sup_right (a := O₀))
  simp only [C, Finset.coe_union, Finset.coe_biUnion, Finset.coe_image, Set.union_subset_iff, Set.iUnion₂_subset_iff,
    Set.image_subset_iff] at hC
  obtain ⟨⟨hO₁, hO₂⟩, hO₃⟩ := hC
  let : Algebra O₀ O := (Subalgebra.inclusion le_sup_left).toAlgebra
  have : IsScalarTower O₀ O K := .of_algebraMap_eq fun _ ↦ rfl
  let M := M₀.baseChange O
  have hM (b : M₀.obj) : M.iso.hom.hom (1 ⊗ₜ (1 ⊗ₜ b)) = j b := M₀.baseChange_iso_hom_one_tmul O b
  have hM' : Algebra.adjoin O ((fun b : M₀.obj ↦ (1 ⊗ₜ b : M.obj)) '' t) = ⊤ :=
    Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ ht
  -- the torus over `O`
  have h₁ : ∀ a ∈ (fun b : M₀.obj ↦ (1 ⊗ₜ b : M.obj)) '' t,
      T.coordinateMap.hom (M.iso.hom.hom (1 ⊗ₜ a)) ∈ (MonoidAlgebra.mapAlgHom _ (Algebra.ofId O K)).range := by
    rintro _ ⟨b, hb, rfl⟩
    rw [hM]
    exact hC₁ b O (hO₁ b hb)
  have h₂ : ∀ χ ∈ X, ∃ a : M.obj, T.coordinateMap.hom (M.iso.hom.hom (1 ⊗ₜ a)) = .single χ 1 := by
    intro χ hχ
    let i : M.obj →ₐ[O] H := (M.iso.hom.hom.toAlgHom.restrictScalars O).comp Algebra.TensorProduct.includeRight
    have hi : Algebra.adjoin O (j '' t) ≤ i.range :=
      Algebra.adjoin_le <| Set.image_subset_iff.2 fun b _ ↦ ⟨1 ⊗ₜ b, hM b⟩
    obtain ⟨a, ha⟩ := hi (hC₂ χ O fun c hc ↦ ⟨⟨c, hO₂ χ hχ hc⟩, rfl⟩)
    exact ⟨a, (congrArg T.coordinateMap.hom ha).trans (hy χ)⟩
  obtain ⟨π, hπ, hπ'⟩ := M.exists_torus T hM' h₁ hX h₂
  -- the points are integral
  refine ⟨O, hO₀.sup (Subalgebra.fg_adjoin_finset _),
    { M with torus := π, torus_surjective := hπ, torus_compat := hπ' }, fun g hg ↦ ?_⟩
  refine (SplitModel.isIntegralPoint_iff_of_adjoin_eq_top _ hM').2 ?_
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨⟨g.ofConv (j b), hO₃ g hg hb⟩, congrArg g.ofConv (hM b).symm⟩

/-- **Spreading out a group with a split torus.** Let `G` be an affine group of finite type over an extension `K` of a
field `k₀`, with a split maximal torus `T`. For every finite set of points of `G` over `K` there is a finitely generated
`k₀`-subalgebra `O` of `K` with a split model of `(G, T)` for which the points are integral. -/
theorem exists_splitModel (k₀ : Type v) [Field k₀] [Algebra k₀ K] (T : SplitMaximalTorus K H r)
    (s : Finset (WithConv (H →ₐ[K] K))) :
    ∃ O : Subalgebra k₀ K, O.FG ∧ ∃ M : SplitModel O T, ∀ g ∈ s, M.IsIntegralPoint g := by
  obtain ⟨O₀, hO₀, ⟨M₀⟩⟩ := exists_flatModel k₀ H
  exact M₀.exists_splitModel hO₀ T s

/-- **Weyl elements over the base of a model.** Let `g` be a point of `G` over `K` that is integral for a split model
over a domain `O` contained in `K`. If `g` normalizes `T` and acts on the characters by `w`, then `w` is in the Weyl
group of the split torus over `O`. The hypothesis on `g` is the equation of `BialgHom.mem_weylGroup_iff`. -/
theorem SplitModel.mem_weylGroup_of_isIntegralPoint {O : Type u} [CommRing O] [ConnectedSpace (PrimeSpectrum O)]
    [Algebra O K] [FaithfulSMul O K] {T : SplitMaximalTorus K H r} (M : SplitModel O T) {g : WithConv (H →ₐ[K] K)}
    (hg : M.IsIntegralPoint g) {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (h : T.coordinateMap.hom.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr K K w).toAlgHom.comp T.coordinateMap.hom.toAlgHom) :
    w ∈ BialgHom.weylGroup M.torus M.torus_surjective := by
  obtain ⟨g₀, hg₀⟩ := hg
  -- as a point of the model over `K`, `g` is the image of `g₀`
  have hpt : M.iso.hom.hom.mapDomain g⁻¹ =
      AlgHom.baseChangePointsMulEquiv (K := K) (AlgHom.mapValue (Algebra.ofId O K) g₀⁻¹) := by
    simp only [map_inv]
    congr 1
    apply AlgHom.baseChangePointsMulEquiv.symm.injective
    refine WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)
    simpa using hg₀ a
  -- the equation for `g₀` holds over `O` because it holds over `K`
  refine (BialgHom.mem_weylGroup_iff _ _).2 ⟨g₀, ?_⟩
  rw [← BialgHom.conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom] at h ⊢
  have := h.comp M.iso.hom.hom
  rw [hpt, BialgHom.conjugatesBy_baseChangePointsMulEquiv_iff M.torus_compat] at this
  exact (BialgHom.conjugatesBy_mapValue_iff (FaithfulSMul.algebraMap_injective O K)).1 this

end Functoriality
