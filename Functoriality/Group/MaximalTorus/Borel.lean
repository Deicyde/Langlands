/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import Functoriality.Group.MaximalTorus.BaseChange
import Functoriality.Group.MaximalTorus.FiniteField
import Functoriality.Group.MaximalTorus.RegularElement
import Functoriality.Group.MaximalTorus.RootLattice
import Functoriality.Group.MaximalTorus.TorusImage
import Functoriality.Group.MaximalTorus.TorusLie
import Functoriality.Group.RootSpaces.Centralizer
import Functoriality.Group.RootSpaces.WeightSpaces
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Containment
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation

/-!
# A maximal torus in a given Borel subgroup

Let `G` be a connected reductive group over a field `F`, and let `B` be a Borel subgroup of `G` over `F`. Then there is
a closed subgroup `T` of `B` over `F` that is a maximal torus of `G` over the algebraic closure of `F`
(`exists_isMaximalTorus_of_isBorelOver`). So every quasi-split group has a pair `T ⊂ B` over the ground field. The field
is arbitrary: it can be finite, and it need not be perfect.

The proof uses only that `B` is smooth and connected and that it contains a maximal torus of `G` over the algebraic
closure. We state the theorem for every closed subgroup with these properties (`exists_isMaximalTorus_baseChange_ge`).
Parabolic subgroups are examples, and `G` itself is one.

## The proof

Let `K` be an algebraic closure of `F`, and let `S` be a maximal torus of `G` over `K` that lies in `B`. We look for a
closed subgroup of `B` over `F` that becomes a conjugate of `S` over `K`.

*Infinite fields.* Let `Z` be the center of `G`, which need not be smooth, let `Q = G / Z`, and let `B'` be the image of
`B` in `Q`. Over `K` the torus `S` contains `Z`, so it is the preimage in `B` of its image `S / Z`. The Lie algebra of
`B'` is the sum of the Lie algebra of `S / Z` and of weight spaces for roots of `G`. These roots have nonzero
differentials, because the characters of `S / Z` lie in the root lattice, and in this lattice no root is divisible by
the characteristic. So for `x` in a nonempty open subset of the Lie algebra of `B'` the identity component of the
centralizer of `x` in `B'` is a conjugate of `S / Z`
(`Functoriality.exists_ne_zero_forall_identityComponent_centralizerHopfIdeal_eq_conjugate`, for the group `B'`). As `F`
is infinite, there is such an `x` over `F`. The preimage in `B` of the identity component of its centralizer is defined
over `F`, and over `K` it is a conjugate of `S`. For `B = G` this is the argument in
`Functoriality.Group.MaximalTorus.CenterQuotient` and `Functoriality.Group.MaximalTorus.InfiniteField`.

*Finite fields.* By `Functoriality.exists_isBorelOver_le_isMaximalTorus` the connected group `B` over the finite field
`F` has a closed subgroup over `F` that is a maximal torus of `B` over `K`. This torus is a conjugate of `S`, because
the maximal tori of `B` over `K` are conjugate.

As everywhere in the project, a homomorphism of affine groups is given by the homomorphism between the coordinate rings
in the other direction, and a closed subgroup by the Hopf ideal of the functions that vanish on it. So `B ≤ I` means
that the subgroup given by `I` lies in the subgroup given by `B`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XIV.
* B. Conrad, *Reductive Group Schemes* (2014), Appendix A.
-/

@[expose] public section

open TauCeti CategoryTheory
open scoped TensorProduct

namespace Functoriality

universe u

/-! ### Generic centralizers over an algebraically closed field -/

section AlgClosed

variable {k : Type u} [Field k] {Q H C L : _root_.CommHopfAlgCat.{u} k}

/-- Let `G → Q` be a homomorphism whose kernel is the center of the connected group `G`, given by the coordinate
homomorphism `i`. If the pullback of a function on `Q` to a diagonalizable subgroup of `G` is a character, then this
character lies in the subgroup that the nontrivial weights on the Lie algebra of `G` generate. -/
private theorem mem_closure_nontrivialAdjointWeights [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    {i : Q ⟶ H} (hker : CommHopfAlgCat.kernelHopfIdeal i = CommHopfAlgCat.centerDefiningIdeal H) {X : Type u}
    [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} (hπ : Function.Surjective π) {b : Q} {x : X}
    (hb : π (i.hom b) = .single x 1) : x ∈ Subgroup.closure (Derivation.nontrivialAdjointWeights π) := by
  -- The intersection `D` of the kernels of the weights is central, so its image in the quotient is trivial.
  let c := QuotientGroup.mk' (Subgroup.closure (Derivation.nontrivialAdjointWeights π))
  let ρ := (MonoidAlgebra.mapDomainBialgHom k c).comp π
  have hρ : Function.Surjective ρ :=
    (TauCeti.MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k (QuotientGroup.mk'_surjective _)).comp hπ
  have hle : CommHopfAlgCat.kernelHopfIdeal i ≤ HopfIdeal.kerOfSurjective ρ hρ :=
    hker ▸ (CommHopfAlgCat.centerDefiningIdeal_le_iff H _).mpr ((BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral ρ
      hρ).mp (BialgHom.centralizerHopfIdeal_mapDomainBialgHom_mk'_closure_comp_eq_bot π))
  -- Hence the restriction of the character to `D` is trivial.
  have hε : Coalgebra.counit (R := k) b = 1 := by
    rw [← CoalgHomClass.counit_comp_apply i.hom b, ← CoalgHomClass.counit_comp_apply π, hb]
    simp
  have h0 := (HopfIdeal.mem_kerOfSurjective ..).mp <| hle <|
    CommHopfAlgCat.mem_kernelHopfIdeal_of_mem_augmentation i (x := b - 1) (by simp [hε])
  have h1 : ρ (i.hom b) = .single (c x) 1 := by simp [ρ, hb]
  rw [map_sub, map_sub, map_one, map_one, h1, sub_eq_zero, MonoidAlgebra.one_def] at h0
  exact (QuotientGroup.eq_one_iff _).mp (MonoidAlgebra.single_left_injective one_ne_zero h0)

variable [Algebra.FiniteType k H] [Algebra.FiniteType k L] {j : H ⟶ L} {r : ℕ}

/-- Let `T` be a diagonalizable subgroup of a closed subgroup `B` of `G`. The nontrivial weights of `T` on the Lie
algebra of `B` are weights of `T` on the Lie algebra of `G`. -/
private theorem mem_nontrivialAdjointWeights_comp (hj : Function.Surjective j.hom) {X : Type u} [CommGroup X]
    {π : L →ₐc[k] MonoidAlgebra k X} {α : X} (hα : α ∈ Derivation.nontrivialAdjointWeights π) :
    α ∈ Derivation.nontrivialAdjointWeights (π.comp j.hom) := by
  obtain ⟨h1, h0⟩ := Derivation.mem_nontrivialAdjointWeights.mp hα
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp h0
  exact Derivation.mem_nontrivialAdjointWeights.mpr ⟨h1, (Submodule.ne_bot_iff _).mpr
    ⟨_, (Derivation.dualCotangentMap_mem_adjointWeightSpace_iff j.hom hj π α y).mpr hy,
      (map_ne_zero_iff _ (j.hom.dualCotangentMap_injective_of_surjective hj)).mpr hy0⟩⟩

/-- Let `B` be a closed subgroup of a connected reductive group `G` that contains the maximal torus `T`. The Lie algebra
of `B` is the sum of the Lie algebra of `T` and of the weight spaces of the nontrivial weights of `T`. -/
private theorem range_dualCotangentMap_sup_iSup_nontrivialAdjointWeights_eq_top
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    (hj : Function.Surjective j.hom) {π : L →ₐc[k] MonoidAlgebra k (SplitTorus.characterGroup (ULift.{u} (Fin r)))}
    (hπ : π.comp j.hom = T.coordinateMap.hom) :
    LinearMap.range (Derivation.dualCotangentMap π) ⊔
      ⨆ α ∈ Derivation.nontrivialAdjointWeights π, Derivation.adjointWeightSpace π α = ⊤ := by
  refine top_unique ((Derivation.sup_iSup_adjointWeightSpace_eq_top π).ge.trans (sup_le_sup_right (fun y hy ↦ ?_) _))
  -- In the Lie algebra of `G`, the vectors of weight zero are the Lie algebra of the torus.
  have h := (Derivation.dualCotangentMap_mem_adjointWeightSpace_iff j.hom hj π 1 y).mpr hy
  rw [hπ, mem_adjointWeightSpace_one_iff hH T, T.definingIdeal_eq_kerOfSurjective,
    ← mem_range_dualCotangentMap_iff T.surjective, ← hπ, Derivation.dualCotangentMap_comp] at h
  obtain ⟨z, hz⟩ := h
  exact ⟨z, j.hom.dualCotangentMap_injective_of_surjective hj hz⟩

/-- **Generic centralizers in the image of a subgroup of maximal rank.** Let `G` be a connected reductive group over an
algebraically closed field with a split maximal torus `T`, let `B` be a smooth connected closed subgroup of `G` that
contains `T`, and let `B'` be its image in the quotient `Q` of `G` by its center. These groups are given by the
coordinate homomorphisms `i` for `G → Q`, `j` for `B → G`, `s` for `B' → Q` and `f` for `B → B'`. Then there is a
nonzero polynomial function on the Lie algebra of `B'` such that for every `x` at which it does not vanish, the preimage
in `B` of the identity component of the centralizer of `x` in `B'` is a conjugate of `T` in `B`. -/
private theorem exists_ne_zero_forall_map_identityComponent_eq_conjugate_map [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r) {i : Q ⟶ H}
    (hker : CommHopfAlgCat.kernelHopfIdeal i = CommHopfAlgCat.centerDefiningIdeal H) [Algebra.FiniteType k C]
    [Algebra.Smooth k L] [ConnectedSpace (PrimeSpectrum L)] (hj : Function.Surjective j.hom)
    (hjT : ∀ a, j.hom a = 0 → a ∈ T.definingIdeal) {s : Q ⟶ C} (hs : Function.Surjective s.hom) {f : C ⟶ L}
    (hf : Function.Injective f.hom) (hcomm : i ≫ j = s ≫ f) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k (Module.Dual k (Bialgebra.CotangentSpace k C))) :
    ∃ p : MvPolynomial ι k, p ≠ 0 ∧ ∀ x, MvPolynomial.eval (b.repr x) p ≠ 0 →
      ∃ g : WithConv (L →ₐ[k] k),
        (HopfIdeal.identityComponent (H := .of k C) (centralizerHopfIdeal C x)).map f.hom =
          (T.definingIdeal.map j.hom).conjugate g := by
  have hconn := hH.geometricallyConnected.connectedSpace
  have : IsReduced L := isReduced_of_smooth k L
  have : IsDomain L := _root_.CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace k L
  have : IsDomain C := hf.isDomain f.hom.toAlgHom.toRingHom
  -- The torus `T` as a subgroup of `B`.
  let φ := (CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso j hj).inv ≫ CommHopfAlgCat.liftQuotient _ T.coordinateMap
    fun a ha ↦ (T.mem_definingIdeal a).mp (hjT a ((HopfIdeal.mem_kerOfSurjective ..).mp ha))
  have hφ : j ≫ φ = T.coordinateMap := (CommHopfAlgCat.Hom.comp_quotientKerOfSurjectiveIso_inv_assoc j hj _).trans
    (CommHopfAlgCat.mkQuotient_comp_liftQuotient ..)
  let π := φ.hom
  have hπ : π.comp j.hom = T.coordinateMap.hom := congr($(hφ).hom)
  have hπj (a : H) : π (j.hom a) = T.coordinateMap.hom a := DFunLike.congr_fun hπ a
  have hπ' : Function.Surjective π := fun y ↦ (T.surjective y).imp' j.hom fun a ha ↦ (hπj a).trans ha
  have hT : T.definingIdeal.map j.hom = HopfIdeal.kerOfSurjective π hπ' := by
    have : RingHomSurjective (RingHomClass.toRingHom j.hom) := ⟨hj⟩
    refine (congrArg (HopfIdeal.map · j.hom) (HopfIdeal.ext fun a ↦ ?_)).trans (HopfIdeal.map_comapOfSurjective _ _ hj)
    rw [T.mem_definingIdeal, HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_kerOfSurjective, hπj]
  -- The torus contains the center of `G`, so it contains the kernel of `B → B'`.
  have hN : T.definingIdeal.map j.hom ≤ CommHopfAlgCat.kernelHopfIdeal f := by
    refine (HopfIdeal.map_mono j.hom (?_ : _ ≤ CommHopfAlgCat.kernelHopfIdeal i)).trans ?_
    · rw [hker, H.centerDefiningIdeal_eq_centralizerHopfIdeal, ← centralizerHopfIdeal_eq_definingIdeal hH T]
      exact BialgHom.centralizerHopfIdeal_comp_le (BialgHom.id k H) T.coordinateMap.hom
    · rw [← CommHopfAlgCat.kernelHopfIdeal_comp, hcomm]
      exact CommHopfAlgCat.kernelHopfIdeal_comp_le s f
  rw [hT] at hN ⊢
  -- The image `T'` of `T` in `B'` is a torus, and its characters lie in the root lattice.
  obtain ⟨M, _, π', hπ'', q, hker', hq, hcomp⟩ := exists_mapDomainBialgHom_comp_eq f hπ' rfl
  have : IsMulTorsionFree M := hq.isMulTorsionFree q
  have : Group.FG M := by
    have : Algebra.FiniteType k (MonoidAlgebra k M) := .of_surjective π'.toAlgHom hπ''
    exact Group.fg_iff_monoid_fg.mpr (MonoidAlgebra.fg_of_finiteType (R := k))
  have hq' (m : M) : q m ∈ Subgroup.closure (Derivation.nontrivialAdjointWeights T.coordinateMap.hom) := by
    obtain ⟨c, hc⟩ := hπ'' (.single m 1)
    obtain ⟨a, rfl⟩ := hs c
    refine mem_closure_nontrivialAdjointWeights hker T.surjective (b := a) ?_
    have h1 : j.hom (i.hom a) = f.hom (s.hom a) := congr($(hcomm).hom a)
    have h2 : MonoidAlgebra.mapDomainBialgHom k q (π' (s.hom a)) = π (f.hom (s.hom a)) := DFunLike.congr_fun hcomp _
    rw [← hπj, h1, ← h2, hc]
    simp
  -- So the weights of `T'` on the Lie algebra of `B'` have nonzero differentials.
  have htop := range_dualCotangentMap_sup_iSup_adjointWeightSpace_eq_top hf hπ' hN
    (fun h ↦ (Derivation.mem_nontrivialAdjointWeights.mp h).1 rfl)
    (range_dualCotangentMap_sup_iSup_nontrivialAdjointWeights_eq_top hH T hj hπ) hπ'' hq hcomp
  have hne (α : M) (hα : α ∈ q ⁻¹' Derivation.nontrivialAdjointWeights π) :
      Bialgebra.cotangentMap k (MonoidAlgebra k M) (.single α 1) ≠ 0 :=
    cotangentMap_single_ne_zero fun x hx ↦ ne_pow_of_mem_closure_nontrivialAdjointWeights hH T
      (hπ ▸ mem_nontrivialAdjointWeights_comp hj hα) (hq' x) CharP.ringChar_ne_one
      ((congrArg q hx).trans (map_pow q x _))
  obtain ⟨p, hp, h⟩ := exists_ne_zero_forall_identityComponent_centralizerHopfIdeal_eq_conjugate (H := .of k C) hπ''
    ((Derivation.finite_nontrivialAdjointWeights π).preimage hq.injOn) htop hne b
  refine ⟨p, hp, fun x hx ↦ ?_⟩
  obtain ⟨g', hg'⟩ := h x hx
  -- A point of `B'` lifts to a point of `B`.
  obtain ⟨g, rfl⟩ := CommHopfAlgCat.mapDomain_surjective_of_injective k f hf g'
  exact ⟨g, by rw [hg', map_conjugate_mapDomain, hker', map_comap_eq_of_le_kernelHopfIdeal f hN]⟩

end AlgClosed

/-! ### Descent to an infinite field -/

section Descent

/-- A nonzero polynomial function on the extension of a vector space from an infinite field `F` to a larger field does
not vanish at some vector over `F`. -/
private theorem exists_eval_repr_tmul_ne_zero {F K V ι : Type*} [Field F] [Infinite F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module F V] [Finite ι] (b : Module.Basis ι F V) {p : MvPolynomial ι K} (hp : p ≠ 0) :
    ∃ v : V, MvPolynomial.eval ((b.baseChange K).repr (1 ⊗ₜ v)) p ≠ 0 := by
  by_contra! h0
  refine hp (MvPolynomial.funext_set (fun _ ↦ Set.range (algebraMap F K))
    (fun _ ↦ Set.infinite_range_of_injective (algebraMap F K).injective) fun x hx ↦ ?_)
  choose c hc using fun i ↦ hx i (Set.mem_univ i)
  rw [map_zero, ← h0 (b.equivFun.symm c)]
  refine congrArg (fun y ↦ MvPolynomial.eval y p) (funext fun i ↦ ?_)
  rw [Module.Basis.baseChange_repr_tmul, ← b.equivFun_apply, LinearEquiv.apply_symm_apply,
    ← Algebra.algebraMap_eq_smul_one, hc]

/-- **Infinite fields.** Let `B` be a smooth connected closed subgroup over the infinite field `F` of the connected
reductive group `G`, and let `T` be a maximal torus of `G` over the algebraically closed field `K` that lies in `B`.
Then there is a closed subgroup of `B` over `F` that becomes a conjugate of `T` in `B` over `K`. -/
private theorem exists_baseChangeHopfIdeal_eq_conjugate_map {F K : Type u} [Field F] [Infinite F] [Field K]
    [Algebra F K] [IsAlgClosed K] {G : FiniteTypeCommHopfAlgCat.{u, u} F} (hG : reductiveCommHopfAlgProperty F G)
    {B : HopfIdeal F G.obj} (hB : Algebra.Smooth F (CommHopfAlgCat.quotient G.obj B))
    (hB' : geometricallyConnectedCommHopfAlgProperty F (CommHopfAlgCat.quotient G.obj B)) {r : ℕ}
    (T : SplitMaximalTorus K (FiniteTypeCommHopfAlgCat.baseChange (K := K) G).obj r)
    (hBT : CommHopfAlgCat.baseChangeHopfIdeal (K := K) B ≤ T.definingIdeal) :
    ∃ (J : HopfIdeal F (CommHopfAlgCat.quotient G.obj B)) (g : WithConv (_ →ₐ[K] K)),
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) J = (T.definingIdeal.map
        (CommHopfAlgCat.baseChangeMap (K := K) (CommHopfAlgCat.mkQuotient G.obj B)).hom).conjugate g := by
  -- The quotient map `i` of `G` by the center, and the quotient map `f` from `B` to its image `B'`.
  let i := G.centerQuotientι
  let I := B.comap i.hom
  let C := CommHopfAlgCat.quotient G.centerQuotient.obj I
  let f : C ⟶ _ := CommHopfAlgCat.quotientMap I B i (HopfIdeal.map_le_iff.mpr fun _ ↦ HopfIdeal.mem_comap.mp)
  have hf : Function.Injective f.hom :=
    CommHopfAlgCat.quotientMap_injective_of_comap_le _ B i _ (HopfIdeal.comap_toIdeal B i.hom).ge
  -- They commute with the extension of the field.
  have hker : CommHopfAlgCat.kernelHopfIdeal (CommHopfAlgCat.baseChangeMap (K := K) i) =
      CommHopfAlgCat.centerDefiningIdeal (CommHopfAlgCat.baseChange (K := K) G.obj) := by
    rw [← CommHopfAlgCat.baseChangeHopfIdeal_kernelHopfIdeal, G.kernelHopfIdeal_centerQuotientι_eq,
      CommHopfAlgCat.baseChangeHopfIdeal_centerDefiningIdeal]
  have hcomm : CommHopfAlgCat.baseChangeMap (K := K) i ≫
      CommHopfAlgCat.baseChangeMap (K := K) (CommHopfAlgCat.mkQuotient G.obj B) =
        CommHopfAlgCat.baseChangeMap (K := K) (CommHopfAlgCat.mkQuotient _ I) ≫
          CommHopfAlgCat.baseChangeMap (K := K) f := by
    rw [← CommHopfAlgCat.baseChangeFunctor_map, ← CommHopfAlgCat.baseChangeFunctor_map,
      ← CommHopfAlgCat.baseChangeFunctor_map, ← CommHopfAlgCat.baseChangeFunctor_map, ← Functor.map_comp,
      ← Functor.map_comp, CommHopfAlgCat.mkQuotient_comp_quotientMap]
  have := (hB'.baseChange F K _).connectedSpace
  let b := Module.finBasis F (Module.Dual F (Bialgebra.CotangentSpace F C))
  let e := Derivation.cotangentDualBaseChangeEquiv F K C
  obtain ⟨p, hp, h⟩ := exists_ne_zero_forall_map_identityComponent_eq_conjugate_map (hG.baseChange (K := K)) T hker
    (CommHopfAlgCat.baseChangeMap_surjective _ (CommHopfAlgCat.mkQuotient_surjective G.obj B))
    (fun a ha ↦ hBT ((CommHopfAlgCat.mem_baseChangeHopfIdeal_iff B a).mpr ha))
    (CommHopfAlgCat.baseChangeMap_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ I))
    (CommHopfAlgCat.baseChangeMap_injective f hf) hcomm ((b.baseChange K).map e)
  -- An element `v` of the Lie algebra of `B'` over `F` at which the polynomial does not vanish.
  obtain ⟨v, hv⟩ := exists_eval_repr_tmul_ne_zero b hp
  obtain ⟨g, hg⟩ := h (e (1 ⊗ₜ v)) (by
    rwa [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply])
  refine ⟨(HopfIdeal.identityComponent (H := .of F C) (centralizerHopfIdeal C v)).map f.hom, g, ?_⟩
  rw [CommHopfAlgCat.baseChangeHopfIdeal_map, baseChangeHopfIdeal_identityComponent,
    baseChangeHopfIdeal_centralizerHopfIdeal]
  exact hg

end Descent

/-! ### Maximal tori over the ground field -/

/-- **A maximal torus over the ground field in a subgroup of maximal rank.** Let `G` be a connected reductive group over
an arbitrary field `F`, and let `B` be a smooth connected closed subgroup of `G` over `F` that contains a maximal torus
`S` of `G` over the algebraic closure of `F`. Then `B` has a closed subgroup over `F` that is a maximal torus of `G`
over the algebraic closure of `F`. -/
theorem exists_isMaximalTorus_baseChange_ge {F : Type u} [Field F] {G : FiniteTypeCommHopfAlgCat.{u, u} F}
    (hG : reductiveCommHopfAlgProperty F G) {B : HopfIdeal F G.obj}
    (hB : Algebra.Smooth F (CommHopfAlgCat.quotient G.obj B))
    (hB' : geometricallyConnectedCommHopfAlgProperty F (CommHopfAlgCat.quotient G.obj B))
    {S : HopfIdeal (AlgebraicClosure F) (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj}
    (hS : HopfIdeal.IsMaximalTorus (AlgebraicClosure F)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj S)
    (hBS : CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) B ≤ S) :
    ∃ I : HopfIdeal F G.obj, B ≤ I ∧ HopfIdeal.IsMaximalTorus (AlgebraicClosure F)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) I) := by
  let K := AlgebraicClosure F
  -- The torus `S` as a subgroup of `B`; it is a maximal torus of `B`.
  let j := CommHopfAlgCat.baseChangeMap (K := K) (CommHopfAlgCat.mkQuotient G.obj B)
  have hj : Function.Surjective j.hom :=
    CommHopfAlgCat.baseChangeMap_surjective _ (CommHopfAlgCat.mkQuotient_surjective G.obj B)
  have : RingHomSurjective (RingHomClass.toRingHom j.hom) := ⟨hj⟩
  have hSj : (S.map j.hom).comapOfSurjective j.hom hj = S := by
    rw [HopfIdeal.comapOfSurjective_map, sup_eq_left]
    exact fun x hx ↦ hBS ((CommHopfAlgCat.mem_baseChangeHopfIdeal_iff B x).mpr
      ((HopfIdeal.mem_kerOfSurjective ..).mp hx))
  have hS' := HopfIdeal.IsMaximalTorus.of_comapOfSurjective (J := S.map j.hom)
    (H := FiniteTypeCommHopfAlgCat.baseChange (K := K) G)
    (K := FiniteTypeCommHopfAlgCat.baseChange (K := K) (FiniteTypeCommHopfAlgCat.quotient G B)) ⟨j⟩ hj (hSj.symm ▸ hS)
  -- A closed subgroup of `B` over `F` that becomes a conjugate of `S` in `B` over `K`.
  obtain ⟨J, g, hJ⟩ : ∃ (J : HopfIdeal F (CommHopfAlgCat.quotient G.obj B)) (g : WithConv (_ →ₐ[K] K)),
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) J = (S.map j.hom).conjugate g := by
    rcases finite_or_infinite F with hF | hF
    · obtain ⟨-, J, -, -, hJ⟩ := exists_isBorelOver_le_isMaximalTorus (G := FiniteTypeCommHopfAlgCat.quotient G B) hB'
      obtain ⟨g, hg⟩ := hS'.exists_conjugate_eq hJ
      exact ⟨J, g, hg.symm⟩
    · obtain ⟨T, hT⟩ := hS.exists_splitMaximalTorus
      obtain ⟨J, g, hJ⟩ := exists_baseChangeHopfIdeal_eq_conjugate_map hG hB hB' T (hBS.trans hT.ge)
      exact ⟨J, g, hT ▸ hJ⟩
  refine ⟨_, CommHopfAlgCat.le_comapOfSurjective_mkQuotient J, ?_⟩
  obtain ⟨g', hg'⟩ := HopfIdeal.exists_conjugate_eq_comapOfSurjective _ _ j.hom hj ⟨g, hJ.symm⟩
  rw [CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective, ← hg', hSj]
  exact hS.conjugate g'

/-- **A maximal torus in a Borel subgroup over the ground field.** Let `B` be a Borel subgroup over `F` of a connected
reductive group over an arbitrary field `F`. Then `B` has a closed subgroup over `F` that is a maximal torus of the
group over the algebraic closure of `F`. -/
theorem exists_isMaximalTorus_of_isBorelOver {F : Type u} [Field F] {G : FiniteTypeCommHopfAlgCat.{u, u} F}
    (hG : reductiveCommHopfAlgProperty F G) {B : HopfIdeal F G.obj} (hB : B.IsBorelOver F G.obj) :
    ∃ I : HopfIdeal F G.obj, B ≤ I ∧ HopfIdeal.IsMaximalTorus (AlgebraicClosure F)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) I) := by
  obtain ⟨S, hBS, hS⟩ := (hB.geometricFiber (AlgebraicClosure F)).exists_isMaximalTorus_ge
  exact exists_isMaximalTorus_baseChange_ge hG hB.smooth hB.isBorel.isBorelCandidate.geometricallyConnected hS hBS

end Functoriality
