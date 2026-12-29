/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.PinnedForm
public import Functoriality.Local.PrincipalSeries
import Functoriality.Group.ReductiveModel
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.RestrictedProduct.Box
import TauCeti.Topology.Algebra.RestrictedProduct.ContinuousRng

/-!
# Levels in the adelic group

Let `G` be an affine algebraic group over a global function field `F`. A **level** is a compact open subgroup `K` of
`G(𝔸)`. Its factor at a place `u` is the subgroup `K_u = K.comap (Points.ofLocal G u)` of `G(F_u)`: the local points
that lie in `K` as points supported at `u`. It is again compact and open.

* `IsProductAt K u` says that `K` is a product at `u`: it contains the component at `u` of each of its elements. The
  definition mentions only `K` and `u`, and it is easy to check. By `forall_isProductAt_iff` it says for all places of a
  set `U`, finite or not, that `K` is a product of subgroups of the `G(F_u)` for `u ∈ U` and a subgroup of the points
  that are trivial at all places of `U`. This is the form `K = (∏_{u ∈ U} K_u) × J` in Theorem 4.4 of the paper.
* Every level is a product at all but finitely many places (`eventually_isProductAt`). If `G` is connected reductive,
  its factors are hyperspecial subgroups at all but finitely many places (`eventually_isHyperspecial_comap_ofLocal`). So
  the hypotheses of Theorem 4.4 on the places of `U` are satisfied at almost all places, for every level.
* `Points.away G U` is the endomorphism of `G(𝔸)` that replaces the components at the places of `U` by `1`.
* The level subgroup `P.level S` of a pinned form contains the standard subgroups at the places of `S`
  (`PinnedForm.ofLocal_mem_level`).

## Almost all places

On a compact subset of `G(𝔸)` a regular function on `G` is integral at almost all places. Let `K` be a level, and choose
an element of `K` for every place `u`. Then the components of these elements at `u`, as points supported at `u`, tend to
`1` when `u` leaves every finite set, so `K` contains almost all of them. Hence `K` is a product at almost all places.

For the second statement let `A` be a reductive model of `G` over the complement of finitely many places. The points at
which `A` is integral form a hyperspecial subgroup `P_u` of `G(F_u)`, for almost all `u`. The algebra `A` is finitely
generated and integral on `K` at almost all places, so `K_u` is contained in `P_u` for almost all `u`. Conversely `K`
contains almost all `P_u`, by the same argument as before.
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension TauCeti.PointTopology TensorProduct

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {K : Subgroup (Points G (Adele k F))} {u : Place k F}

/-! ### The factors of a level -/

/-- The subgroup `K` of `G(𝔸)` is a **product at the place** `u` if it contains the component at `u` of each of its
elements, as a point supported at `u`. Then `K = K_u × K'`, where `K_u = K.comap (Points.ofLocal G u)` is a subgroup of
`G(F_u)` and `K'` consists of the elements of `K` that are trivial at `u`. -/
structure IsProductAt (K : Subgroup (Points G (Adele k F))) (u : Place k F) : Prop where
  /-- The group `K` contains the components at `u` of its elements. -/
  ofLocal_toLocal_mem : ∀ g ∈ K, Points.ofLocal G u (Points.toLocal G u g) ∈ K

/-- The factor of an open subgroup of `G(𝔸)` at a place is open. -/
theorem isOpen_comap_ofLocal (hK : IsOpen (K : Set (Points G (Adele k F)))) (u : Place k F) :
    IsOpen (K.comap (Points.ofLocal G u) : Set (Points G u.Completion)) :=
  hK.preimage (Points.continuous_ofLocal G u)

/-- The factor of a compact subgroup of `G(𝔸)` at a place is compact. -/
theorem isCompact_comap_ofLocal (hK : IsCompact (K : Set (Points G (Adele k F)))) (u : Place k F) :
    IsCompact (K.comap (Points.ofLocal G u) : Set (Points G u.Completion)) :=
  (Function.LeftInverse.isClosedEmbedding (Points.toLocal_ofLocal_same G u) (Points.continuous_toLocal G u)
    (Points.continuous_ofLocal G u)).isCompact_preimage hK

/-- The level subgroup `∏_{v ∈ S} H(𝒪_v)` of a pinned form of `H` contains the factor at each place of `S`. So a vector
that is fixed by the level subgroup is fixed by all these factors. -/
theorem PinnedForm.ofLocal_mem_level (P : PinnedForm k G) {S : Set (Place k F)} (hu : u ∈ S)
    {g : Points G u.Completion} (hg : g ∈ P.standardSubgroup u) : Points.ofLocal G u g ∈ P.level S := by
  refine ⟨fun v _ ↦ ?_, fun v hv ↦ Points.toLocal_ofLocal_of_ne G (fun h : v = u ↦ hv (h ▸ hu)) g⟩
  rcases eq_or_ne v u with rfl | hvu
  · rwa [Points.toLocal_ofLocal_same]
  · rw [Points.toLocal_ofLocal_of_ne G hvu]
    exact one_mem _

/-! ### Almost all places -/

/-- On a compact subset of `G(𝔸)` a regular function on `G` is integral at almost all places. -/
private theorem eventually_forall_toLocal_mem_integers {C : Set (Points G (Adele k F))} (hC : IsCompact C) (a : G.obj) :
    ∀ᶠ v in Filter.cofinite, ∀ g ∈ C, (Points.toLocal G v g).ofConv a ∈ v.completionPlace.integers :=
  (RestrictedProduct.eventually_forall_mem_open_of_isCompact
    (hC.image (PointTopology.continuous_eval_ofConv a))).mono fun v hv g hg ↦ by
      simpa using hv _ ⟨g, hg, rfl⟩ _ v.isOpen_completionPlace_integers subset_rfl

/-- Let `S v` be subgroups of the groups `G(F_v)` such that each regular function on `G` is integral on almost all of
them. Then the factors of an open subgroup of `G(𝔸)` contain almost all of them. -/
private theorem eventually_le_comap_ofLocal (hK : IsOpen (K : Set (Points G (Adele k F))))
    {S : ∀ v : Place k F, Subgroup (Points G v.Completion)}
    (hS : ∀ a : G.obj, ∀ᶠ v in Filter.cofinite, ∀ g ∈ S v, g.ofConv a ∈ v.completionPlace.integers) :
    ∀ᶠ v in Filter.cofinite, S v ≤ K.comap (Points.ofLocal G v) := by
  -- choose a point of each `S v` that is not in the factor, if there is one; these points tend to `1` in `G(𝔸)`
  have h (v : Place k F) : ∃ g ∈ S v, Points.ofLocal G v g ∈ K → S v ≤ K.comap (Points.ofLocal G v) := by
    by_contra! hv
    exact (hv 1 (one_mem _)).2 fun g hg ↦ (hv g hg).1
  choose g hg hgK using h
  have hlim := Points.tendsto_ofLocal_cofinite G fun a ↦ (hS a).mono fun v hv ↦ hv _ (hg v)
  exact (hlim.eventually_mem (hK.mem_nhds K.one_mem)).mono hgK

/-- **A level is a product at almost all places.** A compact open subgroup of `G(𝔸)` is a product at all but finitely
many places. -/
theorem eventually_isProductAt (hKo : IsOpen (K : Set (Points G (Adele k F))))
    (hKc : IsCompact (K : Set (Points G (Adele k F)))) : ∀ᶠ u in Filter.cofinite, IsProductAt K u := by
  have h := eventually_le_comap_ofLocal hKo (S := fun v ↦ K.map (Points.toLocal G v)) fun a ↦
    (eventually_forall_toLocal_mem_integers hKc a).mono fun v hv ↦ by rintro _ ⟨g, hg, rfl⟩; exact hv g hg
  exact h.mono fun v hv ↦ ⟨fun g hg ↦ hv ⟨g, hg, rfl⟩⟩

open FiniteTypeCommHopfAlgCat IntegralModel in
/-- Let `A` be a model over `O` of a connected reductive group `G` over `F`, and let `A` be reductive over a valuation
ring `R` of an extension `L` of `F`. Then the points of `G(L)` at which `A` takes values in `R` form a hyperspecial
subgroup. It is enough to know the values of generators `T` of the algebra `A`. -/
private theorem exists_isHyperspecialSubgroup_of_adjoin_eq_top {O F L : Type} [CommRing O] [Field F] [Algebra O F]
    [Field L] [Algebra F L] {R : ValuationSubring L} [Algebra O R]
    (h : ∀ a : O, algebraMap F L (algebraMap O F a) = algebraMap O R a)
    {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (hG : reductiveCommHopfAlgProperty F G)
    {A : FiniteTypeCommHopfAlgCat.{0, 0} O} (e : baseChange (K := F) A ≅ G) (hs : Algebra.Smooth R (R ⊗[O] A))
    (hr : reductiveCommHopfAlgProperty (IsLocalRing.ResidueField R) (baseChange A)) {T : Set A}
    (hT : Algebra.adjoin O T = ⊤) :
    ∃ P : Subgroup (WithConv (baseChange (K := L) G →ₐ[L] L)), IsHyperspecialSubgroup R P ∧
      (∀ g ∈ P, ∀ a : A, g.ofConv (1 ⊗ₜ toBialgHom e.hom (1 ⊗ₜ a)) ∈ R) ∧
        ∀ g, (∀ a ∈ T, g.ofConv (1 ⊗ₜ toBialgHom e.hom (1 ⊗ₜ a)) ∈ R) → g ∈ P := by
  obtain ⟨i, hi, hiA⟩ := exists_iso_isReductive_baseChange (L := L) h hG e hs hr
  have hP (g) := (SmoothModel.mk (baseChange A) hs i).mem_integralPoints_iff g
  refine ⟨_, hi.isHyperspecialSubgroup, fun g hg a ↦ by simpa [hiA] using (hP g).1 hg (1 ⊗ₜ a), fun g hg ↦ (hP g).2 ?_⟩
  -- the algebra `R ⊗ A` is generated by `T`, and the values of the elements of `T` at `g` lie in `R`
  let ψ : R ⊗[O] A →ₐ[R] L := ((g.ofConv.comp (toBialgHom i.hom :
    L ⊗[R] (R ⊗[O] A) →ₐ[L] L ⊗[F] G.obj)).restrictScalars R).comp Algebra.TensorProduct.includeRight
  have hψ : Algebra.adjoin R ((1 ⊗ₜ[O] ·) '' T) ≤ (Algebra.ofId R L).range.comap ψ := Algebra.adjoin_le <| by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨_, hg a ha⟩, congrArg g.ofConv (hiA a).symm⟩
  rw [Algebra.TensorProduct.adjoin_one_tmul_image_eq_top T hT] at hψ
  exact fun b ↦ hψ (Algebra.mem_top (x := b))

open FiniteTypeCommHopfAlgCat in
/-- **The factors of a level are hyperspecial at almost all places.** Let `G` be connected reductive, and let `K` be a
compact open subgroup of `G(𝔸)`. Then its factor in `G(F_u)` is a hyperspecial subgroup for all but finitely many places
`u`. -/
theorem eventually_isHyperspecial_comap_ofLocal (hG : reductiveCommHopfAlgProperty F G)
    (hKo : IsOpen (K : Set (Points G (Adele k F)))) (hKc : IsCompact (K : Set (Points G (Adele k F)))) :
    ∀ᶠ u in Filter.cofinite, IsHyperspecial G u (K.comap (Points.ofLocal G u)) := by
  -- a model `A` of `G` over a Dedekind domain `O` that is reductive where `s` is a unit, with generators `T`
  obtain ⟨O, _, _, hO⟩ := exists_isDedekindDomain_forall_isUnit_integer k F
  obtain ⟨A, e, s, hs, hA⟩ := exists_model_forall_smooth_reductive O hG
  obtain ⟨T, hT⟩ := A.2.out
  -- the integral points of the model at the places where `s` is a unit
  have h : ∀ᶠ v : Place k F in Filter.cofinite, ∃ P : Subgroup (Points G v.Completion), IsHyperspecial G v P ∧
      (∀ g ∈ P, ∀ a : A, g.ofConv (toBialgHom e.hom (1 ⊗ₜ a)) ∈ v.completionPlace.integers) ∧
        ∀ g, (∀ a ∈ T, g.ofConv (toBialgHom e.hom (1 ⊗ₜ a)) ∈ v.completionPlace.integers) → g ∈ P := by
    filter_upwards [hO s hs] with v ⟨φ', hφ', hφs⟩
    let φ : O →+* v.completionPlace.integers := (v.integerCompletionEquiv : _ →+* _).comp φ'
    have hφ (a : O) : algebraMap F v.Completion a = φ a := by simp [φ, hφ']
    let _ := φ.toAlgebra
    obtain ⟨hAs, hAr⟩ := hA v.completionPlace.integers (hφs.map v.integerCompletionEquiv)
    obtain ⟨P, hP, hPA, hPT⟩ := exists_isHyperspecialSubgroup_of_adjoin_eq_top hφ hG e hAs hAr hT
    refine ⟨P.comap (localPointsEquiv G v).toMulEquiv.toMonoidHom, ?_, fun g hg a ↦ ?_, fun g hg ↦ hPT _ fun a ha ↦ ?_⟩
    · rwa [IsHyperspecial, Subgroup.map_comap_eq_self_of_surjective (localPointsEquiv G v).surjective]
    · simpa [localPointsEquiv] using hPA _ hg a
    · simpa [localPointsEquiv] using hg a ha
  obtain ⟨P, hP⟩ := Filter.skolem.1 h
  -- the functions in `T` are integral on `K` at almost all places, so `P v` contains the factor of `K`
  have hKP := (Filter.eventually_all_finset T).2 fun a _ ↦
    eventually_forall_toLocal_mem_integers hKc (toBialgHom e.hom (1 ⊗ₜ a))
  -- the elements of `A` span the coordinate ring of `G` over `F`, so the factor contains `P v`
  have hPK := eventually_le_comap_ofLocal hKo (S := P) fun a ↦ by
    obtain ⟨a, rfl⟩ : ∃ b, toBialgHom e.hom b = a := ⟨_, toBialgHom_hom_inv_apply e a⟩
    induction a using TensorProduct.inductionOn with
    | tmul c a =>
      filter_upwards [hP, Adele.eventually_mem_integers k F c] with v hv hc g hg
      rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, Algebra.smul_def, v.algebraMap_completion]
      exact mul_mem hc (hv.2.1 g hg a)
    | add x y hx hy =>
      filter_upwards [hx, hy] with v hx hy g hg
      simpa using add_mem (hx g hg) (hy g hg)
  filter_upwards [hP, hKP, hPK] with v hv hKv hPv
  have : K.comap (Points.ofLocal G v) = P v := le_antisymm (fun g hg ↦ hv.2.2 g fun a ha ↦ by
    simpa using hKv a ha _ hg) hPv
  exact this ▸ hv.1

/-! ### The product decomposition -/

variable (G) in
open Classical in
/-- The endomorphism of `G(𝔸)` that replaces the components at the places of `U` by `1`. -/
noncomputable def Points.away (U : Set (Place k F)) : Points G (Adele k F) →* Points G (Adele k F) where
  toFun g := Points.ofFamily (fun v ↦ if v ∈ U then 1 else Points.toLocal G v g) fun a ↦ by
    filter_upwards [(g.ofConv a).2, Adele.eventually_mem_integers k F (Coalgebra.counit (R := F) a)] with v hv hε
    split_ifs
    · simpa [AlgHom.convOne_apply] using hε
    · exact (Points.toLocal_ofConv_apply v g a).symm ▸ hv
  map_one' := Points.ext_toLocal fun v ↦ by simp
  map_mul' g g' := Points.ext_toLocal fun v ↦ by by_cases hv : v ∈ U <;> simp [hv]

/-- The components of `Points.away G U g` at the places of `U` are `1`. -/
theorem Points.toLocal_away_of_mem {U : Set (Place k F)} {v : Place k F} (hv : v ∈ U) (g : Points G (Adele k F)) :
    Points.toLocal G v (Points.away G U g) = 1 := by
  simp [Points.away, hv]

/-- The components of `Points.away G U g` at the places outside `U` are those of `g`. -/
theorem Points.toLocal_away_of_notMem {U : Set (Place k F)} {v : Place k F} (hv : v ∉ U) (g : Points G (Adele k F)) :
    Points.toLocal G v (Points.away G U g) = Points.toLocal G v g := by
  simp [Points.away, hv]

/-- If the sets `S n` converge to `U`, then the points `Points.away G (S n) g` converge to `Points.away G U g`. -/
private theorem tendsto_away {α : Type*} {l : Filter α} {S : α → Set (Place k F)} {U : Set (Place k F)}
    (hS : ∀ v, ∀ᶠ n in l, v ∈ S n ↔ v ∈ U) (g : Points G (Adele k F)) :
    Filter.Tendsto (fun n ↦ Points.away G (S n) g) l (nhds (Points.away G U g)) := by
  refine (PointTopology.isEmbedding_coeFn.comp PointTopology.isHomeomorph_ofConv.isEmbedding).tendsto_nhds_iff.2
    (tendsto_pi_nhds.2 fun a ↦ ?_)
  -- the coordinate `a` of all these points is integral at the places where `g` and `1` have an integral coordinate
  refine (tendsto_restrictedProduct_iff_of_eventually_mem (T := {v | g.ofConv a v ∈ v.completionPlace.integers ∧
    v.completionEmbedding (Coalgebra.counit (R := F) a) ∈ v.completionPlace.integers})
    (Filter.le_principal_iff.2 (Filter.inter_mem (g.ofConv a).2 (Adele.eventually_mem_integers k F _)))
    (.of_forall fun n v hv ↦ ?_)).2 fun v ↦ tendsto_const_nhds.congr' ((hS v).mono fun n hn ↦ ?_)
  · change (Points.away G (S n) g).ofConv a v ∈ _
    rw [← Points.toLocal_ofConv_apply]
    by_cases h : v ∈ S n
    · simpa [Points.toLocal_away_of_mem h, AlgHom.convOne_apply] using hv.2
    · simpa [Points.toLocal_away_of_notMem h] using hv.1
  · change (Points.away G U g).ofConv a v = (Points.away G (S n) g).ofConv a v
    rw [← Points.toLocal_ofConv_apply, ← Points.toLocal_ofConv_apply]
    by_cases h : v ∈ U
    · rw [Points.toLocal_away_of_mem h, Points.toLocal_away_of_mem (hn.2 h)]
    · rw [Points.toLocal_away_of_notMem h, Points.toLocal_away_of_notMem (mt hn.1 h)]

omit [IsGlobalFunctionField k F] in
/-- The finite subsets of `U` converge to `U`. -/
private theorem eventually_mem_image_iff (U : Set (Place k F)) (v : Place k F) :
    ∀ᶠ T : Finset U in Filter.atTop, v ∈ Subtype.val '' (T : Set U) ↔ v ∈ U := by
  by_cases hv : v ∈ U
  · filter_upwards [Filter.eventually_ge_atTop {⟨v, hv⟩}] with T hT
    exact ⟨fun _ ↦ hv, fun _ ↦ ⟨⟨v, hv⟩, hT (Finset.mem_singleton_self _), rfl⟩⟩
  · exact .of_forall fun T ↦ ⟨by rintro ⟨w, -, rfl⟩; exact w.2, fun h ↦ (hv h).elim⟩

/-- Replacing the component at `u` by `1` does not matter for `K`, if `K` contains this component. -/
private theorem away_insert_mem_iff {S : Set (Place k F)} (hu : u ∉ S) {g : Points G (Adele k F)}
    (hg : Points.ofLocal G u (Points.toLocal G u g) ∈ K) :
    Points.away G (insert u S) g ∈ K ↔ Points.away G S g ∈ K := by
  have h : Points.away G S g = Points.away G (insert u S) g * Points.ofLocal G u (Points.toLocal G u g) := by
    refine Points.ext_toLocal fun v ↦ ?_
    rw [map_mul]
    rcases eq_or_ne v u with rfl | hv
    · rw [Points.toLocal_away_of_notMem hu, Points.toLocal_away_of_mem (Set.mem_insert _ _),
        Points.toLocal_ofLocal_same, one_mul]
    · rw [Points.toLocal_ofLocal_of_ne G hv, mul_one]
      by_cases hvS : v ∈ S
      · rw [Points.toLocal_away_of_mem hvS, Points.toLocal_away_of_mem (Set.mem_insert_of_mem _ hvS)]
      · rw [Points.toLocal_away_of_notMem hvS, Points.toLocal_away_of_notMem (by simp [hv, hvS])]
  rw [h, K.mul_mem_cancel_right hg]

/-- **The product decomposition.** Let `K` be a closed subgroup of `G(𝔸)`, for instance an open one, that is a product
at every place of a set `U`, finite or not. Then `K = (∏_{u ∈ U} K_u) × J`, where `J` consists of the elements of `K`
that are trivial at all places of `U`: a point `g` lies in `K` if and only if its components at the places `u` of `U`
lie in the factors `K_u`, and the point with these components replaced by `1` lies in `K`. -/
theorem mem_iff_of_isProductAt {U : Set (Place k F)} (hK : IsClosed (K : Set (Points G (Adele k F))))
    (hU : ∀ u ∈ U, IsProductAt K u) (g : Points G (Adele k F)) :
    g ∈ K ↔ (∀ u ∈ U, Points.toLocal G u g ∈ K.comap (Points.ofLocal G u)) ∧ Points.away G U g ∈ K := by
  have hempty (g : Points G (Adele k F)) : Points.away G ∅ g = g :=
    Points.ext_toLocal fun v ↦ Points.toLocal_away_of_notMem (Set.notMem_empty v) g
  refine ⟨fun hg ↦ ⟨fun u hu ↦ (hU u hu).ofLocal_toLocal_mem g hg, ?_⟩, fun ⟨hgU, hg⟩ ↦ ?_⟩
  · -- replace the components at finitely many places of `U`, and pass to the limit
    refine hK.mem_of_tendsto (tendsto_away (eventually_mem_image_iff U) g) (.of_forall fun T ↦ ?_)
    change Points.away G (Subtype.val '' (T : Set U)) g ∈ K
    classical
    induction T using Finset.induction_on with
    | empty => simpa [hempty] using hg
    | insert u T hu ih =>
      rw [Finset.coe_insert, Set.image_insert_eq]
      exact (away_insert_mem_iff (by simpa using hu) ((hU u u.2).ofLocal_toLocal_mem g hg)).2 ih
  · -- put the components at finitely many places of `U` back, and pass to the limit
    have hlim := tendsto_away (S := fun T : Finset U ↦ U \ Subtype.val '' (T : Set U)) (U := ∅) (fun v ↦
      (eventually_mem_image_iff U v).mono fun T hT ↦ by simp only [Set.mem_sdiff, hT]; simp) g
    rw [hempty] at hlim
    refine hK.mem_of_tendsto hlim (.of_forall fun T ↦ ?_)
    change Points.away G (U \ Subtype.val '' (T : Set U)) g ∈ K
    classical
    induction T using Finset.induction_on with
    | empty => simpa using hg
    | insert u T hu ih =>
      have hins : U \ Subtype.val '' (T : Set U) =
          insert (u : Place k F) (U \ Subtype.val '' ((insert u T : Finset U) : Set U)) := by
        have huT : (u : Place k F) ∈ U \ Subtype.val '' (T : Set U) := ⟨u.2, by simpa using hu⟩
        rw [Finset.coe_insert, Set.image_insert_eq]
        ext v
        rcases eq_or_ne v u with rfl | hv
        · simpa using huT
        · simp [hv]
      rw [hins] at ih
      exact (away_insert_mem_iff (by simp) (hgU u u.2)).1 ih

/-- A closed subgroup `K` of `G(𝔸)` is a product at every place of `U` if and only if it has the form
`(∏_{u ∈ U} L_u) × J`: there are subgroups `L_u` of `G(F_u)` and `J` of `G(𝔸)` such that a point `g` lies in `K` if and
only if its components at the places `u` of `U` lie in `L_u`, and the point with these components replaced by `1` lies
in `J`. -/
theorem forall_isProductAt_iff {U : Set (Place k F)} (hK : IsClosed (K : Set (Points G (Adele k F)))) :
    (∀ u ∈ U, IsProductAt K u) ↔
      ∃ (L : ∀ u : Place k F, Subgroup (Points G u.Completion)) (J : Subgroup (Points G (Adele k F))),
        ∀ g, g ∈ K ↔ (∀ u ∈ U, Points.toLocal G u g ∈ L u) ∧ Points.away G U g ∈ J := by
  refine ⟨fun hU ↦ ⟨fun u ↦ K.comap (Points.ofLocal G u), K, mem_iff_of_isProductAt hK hU⟩, ?_⟩
  rintro ⟨L, J, hLJ⟩ u hu
  refine ⟨fun g hg ↦ (hLJ _).2 ⟨fun v hv ↦ ?_, ?_⟩⟩
  · rcases eq_or_ne v u with rfl | hvu
    · simpa only [Points.toLocal_ofLocal_same] using ((hLJ g).1 hg).1 v hv
    · simpa only [Points.toLocal_ofLocal_of_ne G hvu] using (L v).one_mem
  · suffices h : Points.away G U (Points.ofLocal G u (Points.toLocal G u g)) = 1 from h ▸ J.one_mem
    refine Points.ext_toLocal fun v ↦ ?_
    by_cases hv : v ∈ U
    · rw [Points.toLocal_away_of_mem hv, map_one]
    · rw [Points.toLocal_away_of_notMem hv, Points.toLocal_ofLocal_of_ne G (fun h : v = u ↦ hv (h ▸ hu)), map_one]

end Functoriality
