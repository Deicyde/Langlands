/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.TorusRootDatum
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Closure
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Filtration
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Normalizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Reductive.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Reductive.Solvable
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Naturality
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Character
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Root groups, and the centralizer of a maximal torus of a reductive group

Let `G` be a smooth connected affine group over an algebraically closed field `K` of any characteristic, `T` a maximal
torus of `G` with root datum `P` (`HasRootDatum`), and `i` a simple root of a base `b`.

* `rootGroupIdeal π b i` is the root group of `i`: the intersection of the dynamic unipotent subgroup of `2ρ^∨` with the
  centralizer of the wall of `i`. It is a smooth closed subgroup, and the root space of `i` lies in its Lie algebra.
* **Rigidity** (`HasRootDatum.mapDomain_eq_self_of_mem_rootGroup`): an endomorphism of `G` that is the identity on `T`
  and on the root space of `i` fixes the points of the root group. The dynamic unipotent subgroup of a cocharacter has a
  filtration whose graded pieces embed into the weight spaces of the Lie algebra; for the root group only one of these
  is not zero.
* **A density criterion** (`vanishingIdeal_eq_bot_of_forall_exists`): a group of points is dense if every weight vector
  is tangent to a smooth closed subgroup whose points belong to the group.
* **The centralizer of `T` is `T`** if `G` is reductive and the root spaces are lines
  (`HasRootDatum.centralizerHopfIdeal_eq`). A unipotent point of the centralizer acts on each root space by a unipotent
  scalar, so trivially, and commutes with all root groups by rigidity. So the unipotent radical of the centralizer is
  normalized by a dense group of points, and it is trivial because `G` is reductive.

TauCeti proves the last theorem in characteristic zero, by means of the Lie algebra. The proof here works in every
characteristic.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §13.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 13, 17 and 21.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv RootPairing TauCeti.Cocharacter

namespace Functoriality

universe u v w

variable {K H M : Type u} {ι : Type v} {N : Type w} [Field K] [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H]
  [AddCommGroup M] [AddCommGroup N]

section Rigidity

/-- The linear form of a point of the `n`-th term of the filtration of the dynamic unipotent subgroup is a vector of
weight `n` in the Lie algebra. -/
private theorem toAdd_unipotentFiltrationCotangentHom_mem_adjointWeightSpace (l : H →ₐc[K] LaurentPolynomial K) {n : ℕ}
    (hn : 0 < n) (g : unipotentFiltration K l n) :
    (unipotentFiltrationCotangentHom l hn g).toAdd ∈ Derivation.adjointWeightSpace
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ).toBialgHom.comp l) (Multiplicative.ofAdd (n : ℤ)) := by
  have h := (BialgHom.mem_iSup_adjointWeightSpace_iff_coeff_conjugationAlgHom l {(n : ℤ)}
    (unipotentFiltrationCotangentHom l hn g).toAdd).mpr fun x m hm ↦ ?_
  · simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left] using h
  · rw [Derivation.cotangentLinearEquiv_apply_apply, toAdd_unipotentFiltrationCotangentHom_cotangentMap,
      conjugationCoeff_apply, coeff_conjugationAlgHom_coeff, ite_eq_right fun h ↦ hm h.symm, map_zero]
    rfl

/-- **Rigidity of the dynamic unipotent subgroup of a cocharacter with one positive weight.** An endomorphism that fixes
the cocharacter and the vectors of this weight fixes the points of the dynamic unipotent subgroup. -/
private theorem mapDomain_eq_self_of_mem_unipotent (l : H →ₐc[K] LaurentPolynomial K) {n : ℕ} (hn : 0 < n)
    (hl : ∀ m : ℕ, 0 < m → m ≠ n → Derivation.adjointWeightSpace
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ).toBialgHom.comp l) (Multiplicative.ofAdd (m : ℤ)) = ⊥)
    {θ : H →ₐc[K] H} (hθ : l.comp θ = l)
    (hd : ∀ x ∈ Derivation.adjointWeightSpace ((AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ).toBialgHom.comp l)
      (Multiplicative.ofAdd (n : ℤ)), Derivation.dualCotangentMap θ x = x)
    {g : WithConv (H →ₐ[K] K)} (hg : g ∈ unipotent K l) : BialgHom.mapDomain θ g = g := by
  -- the terms of the filtration jump only at `n`
  have hstep (m : ℕ) (hm : 0 < m) (hmn : m ≠ n) : unipotentFiltration K l m ≤ unipotentFiltration K l (m + 1) := by
    intro x hx
    have h0 := toAdd_unipotentFiltrationCotangentHom_mem_adjointWeightSpace l hm ⟨x, hx⟩
    rw [hl m hm hmn, Submodule.mem_bot, toAdd_eq_zero, ← MonoidHom.mem_ker, ker_unipotentFiltrationCotangentHom] at h0
    exact h0
  have hlow (m : ℕ) (hm : m + 1 ≤ n) : unipotent K l ≤ unipotentFiltration K l (m + 1) := by
    induction m with
    | zero => rw [zero_add, unipotentFiltration_one]
    | succ m ih => exact (ih (by lia)).trans (hstep _ (by lia) (by lia))
  have hhigh (m : ℕ) : unipotentFiltration K l (n + 1) ≤ unipotentFiltration K l (n + 1 + m) := by
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact ih.trans (hstep _ (by lia) (by lia))
  have hbot : unipotentFiltration K l (n + 1) = ⊥ := by
    obtain ⟨m, hm⟩ := exists_unipotentFiltration_eq_bot (A := K) l
    exact le_bot_iff.mp ((hhigh m).trans ((unipotentFiltration_antitone K l (by lia)).trans hm.le))
  have hinj : Function.Injective (unipotentFiltrationCotangentHom (A := K) l hn) := by
    rw [← MonoidHom.ker_eq_bot_iff, ker_unipotentFiltrationCotangentHom, hbot, Subgroup.bot_subgroupOf]
  have hle : unipotent K l ≤ unipotentFiltration K l n := by
    simpa only [Nat.sub_add_cancel hn] using hlow (n - 1) (by lia)
  have hθg : BialgHom.mapDomain θ g ∈ unipotent K l := by
    have := BialgHom.mapDomain_mem_unipotent θ l hg
    rwa [hθ] at this
  refine congrArg Subtype.val (@hinj ⟨_, hle hθg⟩ ⟨g, hle hg⟩ (Multiplicative.toAdd.injective ?_))
  rw [← hd _ (toAdd_unipotentFiltrationCotangentHom_mem_adjointWeightSpace l hn ⟨g, hle hg⟩)]
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨x, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective K H c
  rw [Derivation.dualCotangentMap_apply_cotangentMap, toAdd_unipotentFiltrationCotangentHom_cotangentMap,
    toAdd_unipotentFiltrationCotangentHom_cotangentMap, conjugationCoeff_apply, conjugationCoeff_apply,
    BialgHom.coeff_conjugationAlgHom_map, hθ, BialgHom.mapDomain_apply_apply]

end Rigidity

section RootGroup

/-- **The root group of a simple root** `i`: the points of the dynamic unipotent subgroup of `2ρ^∨` that centralize the
wall of `i`. -/
noncomputable def rootGroupIdeal [Finite ι] (π : H →ₐc[K] MonoidAlgebra K (Multiplicative M)) {P : RootDatum ι M N}
    (b : P.Base) (i : ι) : HopfIdeal K H :=
  leviDefiningHopfIdeal (π.cocharacter (wallCocharacter b i)) ⊔
    (π.cocharacter (P.twoWeylCocharacter b)).unipotentDefiningHopfIdeal

omit [Algebra.FiniteType K H] in
/-- The points of the root group of a simple root. -/
theorem mem_quotientPointsSubgroup_rootGroupIdeal_iff [Finite ι] (π : H →ₐc[K] MonoidAlgebra K (Multiplicative M))
    {P : RootDatum ι M N} (b : P.Base) (i : ι) (u : WithConv (H →ₐ[K] K)) :
    u ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K H) (rootGroupIdeal π b i) (.of K K) ↔
      u ∈ levi K (π.cocharacter (wallCocharacter b i)) ∧
        u ∈ unipotent K (π.cocharacter (P.twoWeylCocharacter b)) := by
  rw [rootGroupIdeal, CommHopfAlgCat.quotientPointsSubgroup_sup, quotientPointsSubgroup_leviDefiningHopfIdeal,
    BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal, Subgroup.mem_inf]

/-- The root group of a simple root is smooth. -/
theorem smooth_quotient_rootGroupIdeal [Finite ι] [Algebra.Smooth K H]
    (π : H →ₐc[K] MonoidAlgebra K (Multiplicative M)) {P : RootDatum ι M N} (b : P.Base) (i : ι) :
    Algebra.Smooth K (H ⧸ (rootGroupIdeal π b i).toIdeal) :=
  (smoothCommHopfAlgProperty_iff _).mp <|
    BialgHom.smoothCommHopfAlgProperty_quotient_sup_unipotentDefiningHopfIdeal (H := _root_.CommHopfAlgCat.of K H)
      ((π.leviDefiningHopfIdeal_cocharacter_le_ker _).trans (π.ker_le_ker_cocharacter _))
      (BialgHom.smoothCommHopfAlgProperty_quotient_leviDefiningHopfIdeal (H := FiniteTypeCommHopfAlgCat.of K H) _)

/-- The root space of a simple root lies in the Lie algebra of the root group. -/
theorem mem_lieSubalgebra_rootGroupIdeal [Finite ι] (π : H →ₐc[K] MonoidAlgebra K (Multiplicative M))
    {P : RootDatum ι M N} (b : P.Base) {i : ι} (hi : i ∈ b.support) {x}
    (hx : x ∈ Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i))) :
    Derivation.cotangentLinearEquiv (B := K) x ∈ (rootGroupIdeal π b i).lieSubalgebra (B := K) := by
  have := b.isReduced
  rw [rootGroupIdeal, HopfIdeal.mem_lieSubalgebra_sup_iff, ← LieSubalgebra.mem_toSubmodule,
    ← LieSubalgebra.mem_toSubmodule, BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule,
    BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_toSubmodule]
  exact ⟨Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
      (pairing_root_wallCocharacter_self b i) hx)),
    Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
      (P.pairing_ofAdd_root_twoWeylCocharacter_pos b
        ((mem_posRoots ..).mpr (RootPairing.Base.isPos_of_mem_support hi))) hx))⟩

/-- The nontrivial weights on the Lie algebra of the centralizer of a cocharacter `ψ` of a diagonalizable subgroup are
adjoint weights that pair to zero with `ψ`. -/
theorem mem_and_pairing_eq_zero_of_mem_nontrivialAdjointWeights_lift {X : Type u} [CommGroup X]
    [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth K H]
    (π : H →ₐc[K] MonoidAlgebra K X) (ψ : X →* Multiplicative ℤ) {χ : X}
    (hχ : χ ∈ Derivation.nontrivialAdjointWeights (Bialgebra.Quotient.liftBialgHom
      (leviDefiningHopfIdeal (π.cocharacter ψ)).toIdeal π (π.leviDefiningHopfIdeal_cocharacter_le_ker ψ))) :
    χ ∈ Derivation.nontrivialAdjointWeights π ∧ DiagonalizableGroup.pairing χ ψ = 0 := by
  set I := leviDefiningHopfIdeal (π.cocharacter ψ)
  set πI := Bialgebra.Quotient.liftBialgHom I.toIdeal π (π.leviDefiningHopfIdeal_cocharacter_le_ker ψ)
  let q := Bialgebra.Quotient.mkBialgHom (R := K) I.toIdeal
  have hq : Function.Surjective q := Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal
  have hπ : πI.comp q = π := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _
  constructor
  · obtain ⟨h1, h2⟩ := Derivation.mem_nontrivialAdjointWeights.mp hχ
    refine Derivation.mem_nontrivialAdjointWeights.mpr ⟨h1, fun h ↦ h2 ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_)⟩
    have hx' := q.dualCotangentMap_mem_adjointWeightSpace πI χ hx
    rw [hπ, h, Submodule.mem_bot] at hx'
    exact (map_eq_zero_iff _ (q.dualCotangentMap_injective_of_surjective hq)).mp hx'
  · -- the cocharacter is central in its centralizer
    refine (BialgHom.leviDefiningHopfIdeal_cocharacter_eq_bot_iff (H := FiniteTypeCommHopfAlgCat.of K (H ⧸ I.toIdeal))
      (BialgHom.geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal (π.cocharacter ψ))
      πI ψ).mp ?_ χ hχ
    rw [BialgHom.leviDefiningHopfIdeal_eq_map_of_surjective q hq, BialgHom.cocharacter_comp, hπ,
      HopfIdeal.map_eq_bot_iff_le_ker _ _ hq, HopfIdeal.kerOfSurjective_mkBialgHom]

omit [Algebra.FiniteType K H] in
/-- A homomorphism maps the centralizer of a cocharacter to the centralizer of the image of this cocharacter. -/
private theorem map_mem_leviDefiningHopfIdeal {L : Type u} [CommRing L] [HopfAlgebra K L] (φ : H →ₐc[K] L)
    (l : L →ₐc[K] LaurentPolynomial K) {x : H} (hx : x ∈ leviDefiningHopfIdeal (l.comp φ)) :
    φ x ∈ leviDefiningHopfIdeal l := by
  -- look at the universal point of the centralizer
  let A : CommAlgCat.{u} K := .of K (L ⧸ (leviDefiningHopfIdeal l).toIdeal)
  have hg : toConv (Ideal.Quotient.mkₐ K (leviDefiningHopfIdeal l).toIdeal) ∈ levi A l := by
    rw [← quotientPointsSubgroup_leviDefiningHopfIdeal l A, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    exact fun y hy ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have h := mapDomain_mem_levi φ l hg
  rw [← quotientPointsSubgroup_leviDefiningHopfIdeal _ A, CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((BialgHom.mapDomain_apply_apply ..).symm.trans (h x hx))

/-- **Rigidity of root groups.** An endomorphism of `G` that is the identity on the torus and on the root space of a
simple root `i` fixes the points of the root group of `i`. -/
theorem HasRootDatum.mapDomain_eq_self_of_mem_rootGroup [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth K H]
    [Finite ι] {π : H →ₐc[K] MonoidAlgebra K (Multiplicative M)} {P : RootDatum ι M N} (h : HasRootDatum π P)
    (b : P.Base) {i : ι} (hi : i ∈ b.support) {θ : H →ₐc[K] H} (hθ : π.comp θ = π)
    (hd : ∀ x ∈ Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i)),
      Derivation.dualCotangentMap θ x = x)
    {u : WithConv (H →ₐ[K] K)}
    (hu : u ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K H) (rootGroupIdeal π b i) (.of K K)) :
    BialgHom.mapDomain θ u = u := by
  have := b.isReduced
  obtain ⟨hu', hu⟩ := (mem_quotientPointsSubgroup_rootGroupIdeal_iff π b i u).mp hu
  let l := π.cocharacter (P.twoWeylCocharacter b)
  let m := π.cocharacter (wallCocharacter b i)
  -- the centralizer `L` of the wall, with its torus
  let I := leviDefiningHopfIdeal m
  let q := Bialgebra.Quotient.mkBialgHom (R := K) I.toIdeal
  have hq : Function.Surjective q := Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal
  let πL := Bialgebra.Quotient.liftBialgHom I.toIdeal π (π.leviDefiningHopfIdeal_cocharacter_le_ker _)
  have hπL : πL.comp q = π := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _
  let lL := πL.cocharacter (P.twoWeylCocharacter b)
  have hlL : lL.comp q = l := by rw [BialgHom.cocharacter_comp, hπL]
  have hinj := q.dualCotangentMap_injective_of_surjective hq
  -- the endomorphism induces an endomorphism of `L`
  have hI : I.toIdeal ≤ RingHom.ker (q.comp θ).toAlgHom.toRingHom := fun x hx ↦ by
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (map_mem_leviDefiningHopfIdeal θ m ?_)
    rwa [BialgHom.cocharacter_comp, hθ]
  let θL := Bialgebra.Quotient.liftBialgHom I.toIdeal (q.comp θ) hI
  have hθL : θL.comp q = q.comp θ := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _
  -- the weights of the torus on the Lie algebra of `L` are the root `i` and its negative
  have hw (χ) (hχ : χ ∈ Derivation.nontrivialAdjointWeights πL)
      (hp : 0 < DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b)) :
      χ = Multiplicative.ofAdd (P.root i) := by
    obtain ⟨h1, h2⟩ := mem_and_pairing_eq_zero_of_mem_nontrivialAdjointWeights_lift π _ hχ
    rw [h.nontrivialAdjointWeights_eq] at h1
    obtain ⟨j, rfl⟩ := h1
    dsimp only at hp h2 ⊢
    rcases eq_or_eq_of_pairing_root_wallCocharacter_eq_zero b hi h2 with hj | hj
    · exact congrArg _ hj
    · rw [hj, P.pairing_ofAdd_neg_root_twoWeylCocharacter_of_mem_support b hi] at hp
      norm_num at hp
  have hi2 : DiagonalizableGroup.pairing (Multiplicative.ofAdd (P.root i)) (P.twoWeylCocharacter b) = 2 := by
    rw [P.pairing_ofAdd_root_twoWeylCocharacter, b.height_one_of_mem_support hi, mul_one]
  -- the point `u` comes from the dynamic unipotent subgroup of `L`
  obtain ⟨u, rfl⟩ : ∃ u' : WithConv (H ⧸ I.toIdeal →ₐ[K] K), BialgHom.mapDomain q u' = u := by
    rw [← quotientPointsSubgroup_leviDefiningHopfIdeal _ (.of K K)] at hu'
    exact (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff I).mpr fun x hx ↦
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hu' x hx
  have huL : u ∈ unipotent K lL := by
    rw [BialgHom.mem_unipotent_iff_of_surjective q hq, hlL]
    exact hu
  have key : BialgHom.mapDomain θL u = u := by
    refine mapDomain_eq_self_of_mem_unipotent lL two_pos (fun n hn hn2 ↦ ?_) ?_ (fun x hx ↦ hinj ?_) huL
    · refine (πL.adjointWeightSpace_cocharacter_eq_bot_iff _ (by exact_mod_cast hn.ne')).mpr fun χ hχ hp ↦ hn2 ?_
      rw [hw χ hχ (by rw [hp]; exact_mod_cast hn), hi2] at hp
      exact_mod_cast hp.symm
    · have h1 : (lL.comp θL).comp q = lL.comp q := by
        rw [BialgHom.comp_assoc, hθL, ← BialgHom.comp_assoc, hlL, BialgHom.cocharacter_comp, hθ]
      exact BialgHom.ext (hq.forall.mpr fun x ↦ DFunLike.congr_fun h1 x)
    · have hx' : Derivation.dualCotangentMap q x ∈
          Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i)) := by
        have h1 : x ∈ Derivation.adjointWeightSpace πL (Multiplicative.ofAdd (P.root i)) := by
          rw [πL.adjointWeightSpace_cocharacter] at hx
          revert x
          refine IsMemLE.le_iff_mem_imp_mem.mp (iSup₂_le fun χ hp y hy ↦ ?_)
          by_cases hy0 : y = 0
          · rw [hy0]
            exact zero_mem _
          have hχ : χ ∈ Derivation.nontrivialAdjointWeights πL := Derivation.mem_nontrivialAdjointWeights.mpr
            ⟨fun h1 ↦ by simp [h1] at hp, fun h ↦ hy0 ((Submodule.eq_bot_iff _).mp h y hy)⟩
          rwa [← hw χ hχ (by rw [hp]; norm_num)]
        have h2 := q.dualCotangentMap_mem_adjointWeightSpace πL _ h1
        rwa [hπL] at h2
      rw [← LinearMap.comp_apply, ← Derivation.dualCotangentMap_comp, hθL, Derivation.dualCotangentMap_comp,
        LinearMap.comp_apply, hd _ hx']
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← hθL, BialgHom.mapDomain_comp, MonoidHom.comp_apply, key]

end RootGroup

section Density

/-- **A density criterion.** Let `Γ` be a group of points of a smooth connected group over an algebraically closed
field. If every weight vector of a diagonalizable group on the Lie algebra is tangent to a smooth closed subgroup whose
points belong to `Γ`, then `Γ` is dense. -/
theorem vanishingIdeal_eq_bot_of_forall_exists [Algebra.Smooth K H] [ConnectedSpace (PrimeSpectrum H)] [IsAlgClosed K]
    {X : Type u} [CommGroup X] (π : H →ₐc[K] MonoidAlgebra K X) (Γ : Subgroup (WithConv (H →ₐ[K] K)))
    (hΓ : ∀ χ, ∀ x ∈ Derivation.adjointWeightSpace π χ, ∃ S : HopfIdeal K H, Algebra.Smooth K (H ⧸ S.toIdeal) ∧
      CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K H) S (.of K K) ≤ Γ ∧
        Derivation.cotangentLinearEquiv (B := K) x ∈ S.lieSubalgebra (B := K)) :
    HopfIdeal.vanishingIdeal Γ = ⊥ := by
  classical
  have : _root_.IsReduced (H ⧸ (HopfIdeal.vanishingIdeal Γ).toIdeal) := HopfIdeal.isReduced_quotient_vanishingIdeal Γ
  have : Algebra.Smooth K (H ⧸ (HopfIdeal.vanishingIdeal Γ).toIdeal) := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_perfectField_of_isReduced K
      (_root_.CommHopfAlgCat.of K (H ⧸ (HopfIdeal.vanishingIdeal Γ).toIdeal)))
  refine HopfIdeal.eq_bot_of_lieSubalgebra_eq_top (H := _root_.CommHopfAlgCat.of K H)
    ((geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K _).mpr ‹_›) _ ?_
  -- the Lie algebra of the closure contains all weight spaces
  have h (χ) (x) (hx : x ∈ Derivation.adjointWeightSpace π χ) : Derivation.cotangentLinearEquiv (B := K) x ∈
      (HopfIdeal.vanishingIdeal Γ).lieSubalgebra (B := K) := by
    obtain ⟨S, hS, hSΓ, hxS⟩ := hΓ χ x hx
    have : _root_.IsReduced (H ⧸ S.toIdeal) := isReduced_of_smooth K (H ⧸ S.toIdeal)
    exact HopfIdeal.lieSubalgebra_antitone (HopfIdeal.le_of_quotientPointsSubgroup_le (K := K)
      (H := _root_.CommHopfAlgCat.of K H) (hSΓ.trans (HopfIdeal.le_quotientPointsSubgroup_vanishingIdeal Γ))) hxS
  refine eq_top_iff.mpr fun d _ ↦ ?_
  obtain ⟨x, rfl⟩ := (Derivation.cotangentLinearEquiv (R := K) (A := H) (B := K)).surjective d
  have hx : x ∈ ⨆ χ, Derivation.adjointWeightSpace π χ := by
    rw [(Derivation.isInternal_adjointWeightSpace π).submodule_iSup_eq_top]
    exact Submodule.mem_top
  have hle : ⨆ χ, Derivation.adjointWeightSpace π χ ≤ ((HopfIdeal.vanishingIdeal Γ).lieSubalgebra
      (B := K)).toSubmodule.comap (Derivation.cotangentLinearEquiv (R := K) (A := H) (B := K)).toLinearMap :=
    iSup_le fun χ x hx ↦ h χ x hx
  exact hle hx

end Density

/-! ### The centralizer of the torus -/

section Subgroups

omit [Algebra.FiniteType K H] in
/-- A point centralizes the torus if and only if conjugation by it fixes the coordinate map of the torus. -/
private theorem mem_centralizerHopfIdeal_iff {X : Type u} [CommGroup X] (π : H →ₐc[K] MonoidAlgebra K X)
    (v : WithConv (H →ₐ[K] K)) :
    v ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K H) (BialgHom.centralizerHopfIdeal π)
      (.of K K) ↔ π.comp (HopfAlgebra.pointConjugationBialgEquiv v).toBialgHom = π := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker]
  refine (BialgHom.centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq π v).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom] at h
    exact BialgHom.ext fun x ↦ DFunLike.congr_fun h x
  · rw [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]
    exact AlgHom.ext fun x ↦ DFunLike.congr_fun h x

/-- A unipotent point that centralizes the torus acts trivially on each weight space that is a line. -/
private theorem dualCotangentMap_pointConjugation_eq_self {X : Type u} [CommGroup X] {π : H →ₐc[K] MonoidAlgebra K X}
    (α : X) (hα : Module.finrank K (Derivation.adjointWeightSpace π α) = 1) {v : WithConv (H →ₐ[K] K)}
    (hv : HopfAlgebra.IsUnipotentPoint v)
    (hvπ : π.comp (HopfAlgebra.pointConjugationBialgEquiv v).toBialgHom = π) {x}
    (hx : x ∈ Derivation.adjointWeightSpace π α) :
    Derivation.dualCotangentMap (HopfAlgebra.pointConjugationBialgEquiv v).toBialgHom x = x := by
  let _ := Derivation.adjointComodule (R := K) (H := H)
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
  have hy := (HopfAlgebra.pointConjugationBialgEquiv v).toBialgHom.dualCotangentMap_mem_adjointWeightSpace π α hx
  rw [hvπ] at hy
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨x, hx⟩ : Derivation.adjointWeightSpace π α)
    fun h0 ↦ hx0 (congrArg Subtype.val h0)).mp hα ⟨_, hy⟩
  replace hc := congrArg Subtype.val hc
  rw [Submodule.coe_smul] at hc
  dsimp only at hc
  -- the scalar is unipotent
  obtain ⟨n, hn⟩ := hv.isNilpotent_basePointsRepresentation_sub_one (Module.Dual K (Bialgebra.CotangentSpace K H))
  have he : Module.End.HasEigenvector (Comodule.basePointsRepresentation (H := H)
      (Module.Dual K (Bialgebra.CotangentSpace K H)) v - 1) (c - 1) x := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hx0⟩
    rw [LinearMap.sub_apply, ← Derivation.dualCotangentMap_pointConjugationBialgEquiv, ← hc, one_apply_eq_self,
      sub_smul, one_smul]
  have hp := he.pow_apply n
  rw [hn, LinearMap.zero_apply] at hp
  have hc1 : c = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hp.symm).resolve_right hx0))
  rw [← hc, hc1, one_smul]

/-- A closed subgroup is normalized by the whole group if the points of its normalizer contain, for every weight vector,
the points of a smooth closed subgroup tangent to it. -/
private theorem normalizer_eq_bot_of_forall_exists [Algebra.Smooth K H] [ConnectedSpace (PrimeSpectrum H)]
    [IsAlgClosed K] {X : Type u} [CommGroup X] (π : H →ₐc[K] MonoidAlgebra K X) (V : HopfIdeal K H)
    (hV : ∀ χ, ∀ x ∈ Derivation.adjointWeightSpace π χ, ∃ S : HopfIdeal K H, Algebra.Smooth K (H ⧸ S.toIdeal) ∧
      CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K H) S (.of K K) ≤
        CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K H) V.normalizer (.of K K) ∧
          Derivation.cotangentLinearEquiv (B := K) x ∈ S.lieSubalgebra (B := K)) :
    V.normalizer = ⊥ :=
  le_bot_iff.mp (((HopfIdeal.le_vanishingIdeal_iff
    (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K H) V.normalizer (.of K K)) V.normalizer).mpr
      le_rfl).trans (vanishingIdeal_eq_bot_of_forall_exists π _ hV).le)

variable {G : FiniteTypeCommHopfAlgCat.{u, u} K} [IsAlgClosed K]

/-- A smooth connected solvable closed subgroup with trivial unipotent radical is a torus. -/
private theorem torus_quotient_of_unipotentRadical_eq_augmentation {C : HopfIdeal K G}
    (hs : Algebra.Smooth K (FiniteTypeCommHopfAlgCat.quotient G C))
    (hc : geometricallyConnectedCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient G C).obj)
    (hS : geometricallySolvablePointsCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient G C).obj)
    (h : C.unipotentRadical = HopfIdeal.augmentation K G) :
    torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient G C) := by
  refine reductiveCommHopfAlgProperty.torus_of_geometricallySolvable
    ((reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation K _).mpr ⟨hs, hc, ?_⟩) hS
  refine le_antisymm (HopfIdeal.le_augmentation K _ _) fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective G.obj C y
  rw [← HopfIdeal.mem_unipotentRadical, h, HopfIdeal.mem_augmentation]
  rw [HopfIdeal.mem_augmentation] at hy
  rw [← hy]
  exact (CoalgHomClass.counit_comp_apply (CommHopfAlgCat.mkQuotient G.obj C).hom x).symm

/-- The unipotent radical of a closed subgroup is trivial if it is normal in a reductive group. -/
private theorem unipotentRadical_eq_augmentation_of_isNormal (hG : reductiveCommHopfAlgProperty K G) {C : HopfIdeal K G}
    (hn : C.unipotentRadical.IsNormal) : C.unipotentRadical = HopfIdeal.augmentation K G :=
  (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_iff G).mp
    ((reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation K G).mp hG).2.2 _
    (.mk hn C.geometricallyConnected_unipotentRadical C.smoothUnipotent_unipotentRadical)

omit [IsAlgClosed K] in
/-- The points of the unipotent radical of a closed subgroup are unipotent. -/
private theorem isUnipotentPoint_of_mem_unipotentRadical {C : HopfIdeal K G} {v : WithConv (G →ₐ[K] K)}
    (hv : v ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj C.unipotentRadical (.of K K)) :
    HopfAlgebra.IsUnipotentPoint v := by
  rw [HopfIdeal.unipotentRadical_def] at hv
  replace hv : v ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K G) _ (.of K K) := hv
  rw [BialgHom.quotientPointsSubgroup_comapOfSurjective_eq_map] at hv
  obtain ⟨v', hv', rfl⟩ := hv
  exact (FiniteTypeCommHopfAlgCat.isUnipotentPoint_of_mem_quotientPointsSubgroup_unipotentRadical _ hv').mapDomain _

end Subgroups

namespace HasRootDatum

variable {π : H →ₐc[K] MonoidAlgebra K (Multiplicative M)} {P : RootDatum ι M N}

/-- If the root spaces of the simple roots are lines, then all root spaces are lines. -/
theorem finrank_adjointWeightSpace_eq_one (h : HasRootDatum π P) (b : P.Base)
    (hb : ∀ i ∈ b.support, Module.finrank K
      (Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i))) = 1) (i : ι) :
    Module.finrank K (Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i))) = 1 := by
  have := h.finite_index
  have := b.isReduced
  have step (i j : ι) (hi : Module.finrank K
      (Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i))) = 1) :
      Module.finrank K (Derivation.adjointWeightSpace π
        (Multiplicative.ofAdd (P.root (P.reflectionPerm j i)))) = 1 := by
    rw [P.root_reflectionPerm]
    exact (BialgHom.finrank_adjointWeightSpace_apply_of_mem_weylGroup π h.surjective (h.reflection_mem_weylGroup j)
      (Multiplicative.ofAdd (P.root i))).trans hi
  exact b.induction_reflect i (fun i ↦ step i i) hb fun i j hi _ ↦ step i j hi

variable [Algebra.Smooth K H] [ConnectedSpace (PrimeSpectrum H)]

/-- **Unipotent points of the centralizer of the torus commute with root groups**, if the root space is a line. -/
private theorem commute_of_isUnipotentPoint [Finite ι] (h : HasRootDatum π P) (b : P.Base) {i : ι} (hi : i ∈ b.support)
    (hα : Module.finrank K (Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i))) = 1)
    {v u : WithConv (H →ₐ[K] K)} (hv : HopfAlgebra.IsUnipotentPoint v)
    (hvπ : v ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K H) (BialgHom.centralizerHopfIdeal π)
      (.of K K))
    (hu : u ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K H) (rootGroupIdeal π b i) (.of K K)) :
    v * u = u * v := by
  rw [mem_centralizerHopfIdeal_iff] at hvπ
  have h1 := h.mapDomain_eq_self_of_mem_rootGroup b hi hvπ
    (fun x hx ↦ dualCotangentMap_pointConjugation_eq_self _ hα hv hvπ hx) hu
  rwa [HopfAlgebra.mapDomain_pointConjugationBialgEquiv_self, mul_inv_eq_iff_eq_mul] at h1

variable [IsAlgClosed K]

/-- The unipotent radical of the centralizer of the torus is normal if the root spaces are lines: it commutes with all
root groups. -/
private theorem normalizer_unipotentRadical_centralizerHopfIdeal (h : HasRootDatum π P) (b : P.Base)
    (hb : ∀ i ∈ b.support, Module.finrank K
      (Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i))) = 1) :
    (HopfIdeal.unipotentRadical (G := FiniteTypeCommHopfAlgCat.of K H)
      (BialgHom.centralizerHopfIdeal π)).normalizer = ⊥ := by
  have := h.finite_index
  have := b.isReduced
  let C : HopfIdeal K (FiniteTypeCommHopfAlgCat.of K H) := BialgHom.centralizerHopfIdeal π
  have hVs : Algebra.Smooth K (H ⧸ C.unipotentRadical.toIdeal) :=
    ((smoothUnipotentCommHopfAlgProperty_iff K _).mp C.smoothUnipotent_unipotentRadical).1
  have hVr : _root_.IsReduced (H ⧸ C.unipotentRadical.toIdeal) := isReduced_of_smooth K _
  refine normalizer_eq_bot_of_forall_exists π _ fun χ x hx ↦ ?_
  by_cases hχ : χ = 1 ∨ x = 0
  · -- the centralizer normalizes its unipotent radical
    refine ⟨C, smooth_quotient_centralizerHopfIdeal π, fun g hg ↦ ?_, ?_⟩
    · rw [HopfIdeal.mem_quotientPointsSubgroup_normalizer_iff_conjugate_eq]
      exact (C.unipotentRadical_conjugate g).symm.trans
        (congrArg HopfIdeal.unipotentRadical (HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup C hg))
    · rw [← LieSubalgebra.mem_toSubmodule, BialgHom.lieSubalgebra_centralizerHopfIdeal_toSubmodule]
      refine Submodule.mem_map_of_mem ?_
      rcases hχ with rfl | rfl
      · exact hx
      · exact zero_mem _
  · -- the root groups commute with it
    push Not at hχ
    have hχ' : χ ∈ Derivation.nontrivialAdjointWeights π := Derivation.mem_nontrivialAdjointWeights.mpr
      ⟨hχ.1, fun h0 ↦ hχ.2 ((Submodule.eq_bot_iff _).mp h0 x hx)⟩
    rw [h.nontrivialAdjointWeights_eq] at hχ'
    obtain ⟨i, rfl⟩ := hχ'
    obtain ⟨b', hi⟩ := exists_base_mem_support b i
    refine ⟨rootGroupIdeal π b' i, smooth_quotient_rootGroupIdeal π b' i, fun u hu ↦ ?_,
      mem_lieSubalgebra_rootGroupIdeal π b' hi hx⟩
    rw [HopfIdeal.mem_quotientPointsSubgroup_normalizer_iff_conjugate_eq]
    refine (HopfIdeal.conjugate_eq_self_iff_mem_normalizer (H := _root_.CommHopfAlgCat.of K H) _ u).mpr ?_
    refine Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr fun v hv ↦ ?_)
    refine h.commute_of_isUnipotentPoint b' hi (h.finrank_adjointWeightSpace_eq_one b hb i)
      (isUnipotentPoint_of_mem_unipotentRadical (G := FiniteTypeCommHopfAlgCat.of K H) hv)
      (CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ C.le_unipotentRadical _ hv) hu

/-- **The centralizer of a maximal torus of a reductive group is the torus**, provided the root spaces are lines. The
unipotent radical of the centralizer commutes with the root groups, so it is normalized by a dense group of points. As
the group is reductive, this radical is trivial, and the centralizer is a torus. -/
theorem centralizerHopfIdeal_eq (h : HasRootDatum π P)
    (hG : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K H)) (b : P.Base)
    (hb : ∀ i ∈ b.support, Module.finrank K
      (Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i))) = 1) :
    BialgHom.centralizerHopfIdeal π = HopfIdeal.kerOfSurjective π h.surjective := by
  let C : HopfIdeal K (FiniteTypeCommHopfAlgCat.of K H) := BialgHom.centralizerHopfIdeal π
  have hT := torus_quotient_of_unipotentRadical_eq_augmentation (G := FiniteTypeCommHopfAlgCat.of K H) (C := C)
    (smooth_quotient_centralizerHopfIdeal π) (h.geometricallyConnected_centralizer b)
    (h.geometricallySolvable_centralizer b) (unipotentRadical_eq_augmentation_of_isNormal hG
      (C.unipotentRadical.normalizer_eq_bot_iff.mp (h.normalizer_unipotentRadical_centralizerHopfIdeal b hb)))
  have hle := π.centralizerHopfIdeal_le_kerOfSurjective h.surjective
  exact le_antisymm hle (((HopfIdeal.isMaximalTorus_iff ..).mp h.isMaximalTorus).2 _ hT hle)

end HasRootDatum

end Functoriality
