/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ParabolicAdele
import Functoriality.FunctionField.AdeleQuotient
import Functoriality.Group.ParabolicGL
import Functoriality.Group.RationalPoints
import Functoriality.Group.UnipotentCosets
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.RestrictedProduct.Box
import TauCeti.Topology.Algebra.RestrictedProduct.Reduced
import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Compactness for the unipotent radical of a parabolic subgroup

Let `G` be an affine algebraic group over a global function field `F` and `P` a parabolic subgroup, given by a
cocharacter, with the group `N`.

* Every compact subset of `N(𝔸)`, and of `N(F_v)` for a place `v`, lies in a compact open subgroup.
* There is a compact open subgroup `C` of `N(𝔸)` with `N(𝔸) = N(F) * C`. So the quotient `N(F) \ N(𝔸)` is compact.

## Compact open subgroups

Let `λ` be the cocharacter. If the unit `t` of `𝔸` tends to `0`, then the elements `λ(t) n λ(t)⁻¹` tend to `1`,
uniformly for `n` in a compact subset of `N(𝔸)` (`eventually_forall_conj_mem`). So the conjugation by `λ(t)` for a
suitable `t` maps a given compact set into a compact open subgroup `K` that was chosen before, and the inverse image of
`K` is the subgroup we look for. The same argument works for the points of `N` with values in every topological
`F`-algebra that is locally compact, totally disconnected and Hausdorff, and in which each neighbourhood of `0` contains
a unit (`exists_isCompact_isOpen_subgroup`).

## The quotient

After a change of basis over `F`, a parabolic subgroup of `GL_m` is given by weights, and its group `N` consists of
block unitriangular matrices. Row operations over `F` and the decomposition `𝔸 = F + C` with a compact set `C` give a
compact set `K` with `N(𝔸) ⊆ GL_m(F) * K`.

In general we embed `G` in `GL_m`. Then `N` lies in the corresponding group for `GL_m`, so again `N(𝔸) ⊆ GL_m(F) * K`,
and it remains to replace `GL_m(F)` by `N(F)`. Finitely many functions on `GL_m` separate the cosets of `N`
(`Points.exists_inv_mul_mem_iff_forall_ofConv_eq`). If `γ * n ∈ K` with `γ ∈ GL_m(F)` and `n ∈ N(𝔸)`, then these
functions have the same values at `γ` and at `γ * n`. The values lie in `F` and in a compact subset of `𝔸`, so there are
only finitely many possibilities. Hence finitely many cosets `δ N(F)` contain all these elements `γ`. The element
`δ⁻¹ * γ` lies in `N(F)`, and it maps `n` into the compact set `δ⁻¹ * K`.
-/

@[expose] public section

open TauCeti Topology WithConv
open scoped RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

/-! ### Units close to zero -/

section Units

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- Every neighbourhood of `0` in the completion at `v` contains a unit. -/
theorem Adele.frequently_isUnit_completion (v : Place k F) : ∃ᶠ t in 𝓝 (0 : v.Completion), IsUnit t := by
  refine Filter.frequently_iff.2 fun {U} hU ↦ ?_
  obtain ⟨b, hb⟩ := v.exists_forall_sub_mem_completionPlace_filtration_mem hU
  obtain ⟨t, ht, hord⟩ := v.completionPlace.exists_ne_zero_ord_eq b
  exact ⟨t, hb t (by simpa using (v.completionPlace.mem_filtration_iff_le_ord ht).2 hord.ge), ht.isUnit⟩

variable (k F) in
/-- Every neighbourhood of `0` in the adeles contains a unit. -/
theorem Adele.frequently_isUnit : ∃ᶠ t in 𝓝 (0 : Adele k F), IsUnit t := by
  refine Filter.frequently_iff.2 fun {U} hU ↦ ?_
  obtain ⟨C, ⟨h0, hC, hCA⟩, hCU⟩ := (RestrictedProduct.hasBasis_nhds_open_box
    (.of_forall fun v : Place k F ↦ v.isOpen_completionPlace_integers) 0).mem_iff.1 hU
  -- choose a unit at every place, and `1` at almost all places
  have h (v : Place k F) : ∃ t : v.Completion, t ≠ 0 ∧ t ∈ C v ∧ (C v = v.completionPlace.integers → t = 1) := by
    by_cases hv : C v = v.completionPlace.integers
    · exact ⟨1, one_ne_zero, hv ▸ one_mem _, fun _ ↦ rfl⟩
    · obtain ⟨t, ht, htu⟩ :=
        Filter.frequently_iff.1 (Adele.frequently_isUnit_completion v) ((hC v).mem_nhds (h0 v))
      exact ⟨t, htu.ne_zero, ht, fun h ↦ absurd h hv⟩
  choose t ht0 htC ht1 using h
  refine ⟨⟨t, hCA.mono fun v hv ↦ ht1 v hv ▸ one_mem _⟩, hCU (RestrictedProduct.mem_box.2 htC), .of_mul_eq_one
    ⟨fun v ↦ (t v)⁻¹, hCA.mono fun v hv ↦ ?_⟩ (RestrictedProduct.ext _ _ fun v ↦ mul_inv_cancel₀ (ht0 v))⟩
  simp [ht1 v hv]

end Units

namespace ParabolicSubgroup

/-! ### Contraction of compact sets -/

section Contraction

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : ParabolicSubgroup G)
variable {A : Type} [CommRing A] [Algebra F A]

/-- The family `t ↦ λ(t) p λ(t)⁻¹` for an element `p` of `P(A)`, extended from the units `t` to all `t` in `A`. -/
private noncomputable def contract (t : A) (p : P.points A) : Points G A :=
  AlgHom.mapValue ((Polynomial.aeval t).restrictScalars F) (Cocharacter.extend A P.cocharacter p)

/-- For a unit `u` the element `contract u p` is the conjugate of `p` by `λ(u)`. -/
private theorem contract_unit (u : Aˣ) (p : P.points A) : P.contract (u : A) p =
    Cocharacter.pointsHom A P.cocharacter u * p * (Cocharacter.pointsHom A P.cocharacter u)⁻¹ :=
  (AlgHom.mapValue_apply ..).trans (Cocharacter.toConv_aeval_unit_comp_extend p u)

/-- For an element `p` of `N(A)` the limit for `t → 0` is `1`. -/
private theorem contract_zero {p : P.points A} (hp : (p : Points G A) ∈ P.unipotentPoints A) :
    P.contract 0 p = 1 := by
  obtain ⟨_, h⟩ := Cocharacter.mem_unipotent_iff.1 hp
  rwa [Cocharacter.limit_apply, Cocharacter.evalZeroPoint_apply, ← AlgHom.mapValue_apply] at h

variable (A) in
/-- The coordinates of `contract t p` are polynomials in `t`, whose coefficients are functions of `p`. -/
private theorem exists_contract_ofConv_eq_sum (h : G.obj) : ∃ N : ℕ, ∀ (t : A) (p : P.points A),
    (P.contract t p).ofConv h =
      ∑ n ∈ Finset.range N, (p : Points G A).ofConv (Cocharacter.conjugationCoeff P.cocharacter n h) * t ^ n := by
  obtain ⟨b, hb⟩ := (Cocharacter.conjugationAlgHom P.cocharacter h).coeff.support.exists_le
  refine ⟨b.toNat + 1, fun t p ↦ ?_⟩
  have h1 : (P.contract t p).ofConv h = Polynomial.aeval t ((Cocharacter.extend A P.cocharacter p).ofConv h) := by
    simp [contract, AlgHom.mapValue_apply]
  have h2 : ((Cocharacter.extend A P.cocharacter p).ofConv h).natDegree < b.toNat + 1 := by
    refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_)
    have h0 : Cocharacter.conjugationCoeff P.cocharacter n h = 0 := by
      rw [Cocharacter.conjugationCoeff_apply]
      by_contra hne
      have := hb n (Finsupp.mem_support_iff.mpr hne)
      omega
    rw [Cocharacter.coeff_extend, h0, map_zero]
  rw [h1, Polynomial.aeval_eq_sum_range' h2]
  simp [Cocharacter.coeff_extend, mul_comm]

variable [TopologicalSpace A] [IsTopologicalRing A]

/-- The element `contract t p` depends continuously on `t` and `p`. -/
private theorem continuous_contract : Continuous fun x : A × P.points A ↦ P.contract x.1 x.2 := by
  refine PointTopology.continuous_withConv_iff.2 fun h ↦ ?_
  obtain ⟨N, hN⟩ := P.exists_contract_ofConv_eq_sum A h
  simp only [hN]
  exact continuous_finsetSum _ fun n _ ↦ (((PointTopology.continuous_eval_ofConv _).comp
    continuous_subtypeVal).comp continuous_snd).mul (continuous_fst.pow n)

/-- **Conjugation by `λ(t)` contracts `N(A)` for `t → 0`**, uniformly on compact sets: let `V` be a neighbourhood of `1`
in `G(A)` and `S` a compact subset of `N(A)`. Then all elements `λ(t) n λ(t)⁻¹` with `n ∈ S` lie in `V` if the unit `t`
of `A` is close enough to `0`. -/
theorem eventually_forall_conj_mem {V : Set (Points G A)} (hV : V ∈ 𝓝 1) {S : Set (P.unipotentPoints A)}
    (hS : IsCompact S) : ∀ᶠ t : Aˣ in Filter.comap Units.val (𝓝 0), ∀ n ∈ S,
      Cocharacter.pointsHom A P.cocharacter t * n * (Cocharacter.pointsHom A P.cocharacter t)⁻¹ ∈ V := by
  let ι : P.unipotentPoints A → P.points A := Subgroup.inclusion (P.unipotentPoints_le_points A)
  have hι : Continuous ι := continuous_inclusion (P.unipotentPoints_le_points A)
  have h : ∀ᶠ t in 𝓝 (0 : A), ∀ n ∈ S, P.contract t (ι n) ∈ V := by
    refine hS.eventually_forall_of_forall_eventually fun n _ ↦ ?_
    refine (P.continuous_contract.comp (continuous_id.prodMap hι)).continuousAt.eventually_mem ?_
    exact (congrArg (V ∈ 𝓝 ·) (P.contract_zero (p := ι n) n.2)).mpr hV
  refine Filter.eventually_comap.2 (h.mono ?_)
  rintro _ ht u rfl n hn
  exact P.contract_unit u (ι n) ▸ ht n hn

/-- Let `A` be a topological `F`-algebra that is locally compact, totally disconnected and Hausdorff, and in which `0`
is a limit of units, such as a completion of a global function field or its ring of adeles. Then every compact subset
of `N(A)` lies in a compact open subgroup. -/
theorem exists_isCompact_isOpen_subgroup [T2Space A] [LocallyCompactSpace A] [TotallyDisconnectedSpace A]
    (hA : ∃ᶠ t in 𝓝 (0 : A), IsUnit t) {S : Set (P.unipotentPoints A)} (hS : IsCompact S) :
    ∃ C : Subgroup (P.unipotentPoints A), IsCompact (C : Set (P.unipotentPoints A)) ∧
      IsOpen (C : Set (P.unipotentPoints A)) ∧ S ⊆ C := by
  -- some compact open subgroup `K` of `N(A)`, and an open set `V` of `G(A)` that intersects `N(A)` in `K`
  have : NonarchimedeanGroup (P.unipotentPoints A) :=
    IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace
  obtain ⟨K, hK, -⟩ := (NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup
    (G := P.unipotentPoints A)).mem_iff.1 Filter.univ_mem
  obtain ⟨V, hV, hVK⟩ := isOpen_induced_iff.1 K.isOpen
  have h1 : (1 : P.unipotentPoints A) ∈ Subtype.val ⁻¹' V := hVK ▸ K.one_mem
  -- a unit `u` such that the conjugation by `p = λ(u)` maps `S` into `K`
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ :=
    (hA.and_eventually (Filter.eventually_comap.1 (P.eventually_forall_conj_mem (hV.mem_nhds h1) hS))).exists
  let p : P.points A := ⟨Cocharacter.pointsHom A P.cocharacter u,
    Cocharacter.levi_le_parabolic (Cocharacter.pointsHom_mem_levi u)⟩
  -- the preimage of `K` under this conjugation is as desired
  let c (p : P.points A) : P.unipotentPoints A →* P.unipotentPoints A :=
    { toFun n := ⟨p * n * (p : Points G A)⁻¹, P.conj_mem_unipotentPoints p.2 n.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' x y := Subtype.ext (by simp [mul_assoc]) }
  have hc (p : P.points A) : Continuous (c p) := continuous_induced_rng.2
    (by fun_prop : Continuous fun n : P.unipotentPoints A ↦ (p : Points G A) * n * (p : Points G A)⁻¹)
  have hinv (p : P.points A) : Function.LeftInverse (c p) (c p⁻¹) := fun n ↦ Subtype.ext (by simp [c, mul_assoc])
  refine ⟨K.toSubgroup.comap (c p), ?_, K.isOpen.preimage (hc p), fun n hn ↦ hVK.subset (hu u rfl n hn)⟩
  have h2 : c p⁻¹ '' K = c p ⁻¹' K :=
    congrFun (Set.image_eq_preimage_of_inverse (hinv p) fun n ↦ by simpa using hinv p⁻¹ n) _
  exact (h2 ▸ hK.image (hc p⁻¹) : IsCompact (c p ⁻¹' K))

end Contraction

/-! ### Unipotent matrices

Let `w : Fin n → ℤ` be a family of weights. The matrices `u` with `u i j = δ i j` for `w i ≤ w j` form the group `U` for
the parabolic subgroup `ofWeight F w` of `GL_n`. We show that `U(𝔸)` lies in `GL_n(F) * K` for a compact set `K`. -/

section Matrix

variable {F R : Type} [Field F] [CommRing R] [Algebra F R] {n : ℕ} {w : Fin n → ℤ} {u : Matrix (Fin n) (Fin n) R}
  {C : Set R}

/-- The matrices in `U` have determinant `1`. -/
private theorem det_eq_one_of_weight (hu : ∀ i j, w i ≤ w j → u i j = (1 : Matrix (Fin n) (Fin n) R) i j) :
    u.det = 1 := by
  have h : u.BlockTriangular (OrderDual.toDual ∘ w) := fun i j hij ↦ by
    have hij' : w i < w j := hij
    rw [hu i j hij'.le, Matrix.one_apply_ne fun e ↦ hij'.ne (congrArg w e)]
  rw [h.det]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  have h1 : u.toSquareBlock (OrderDual.toDual ∘ w) a = 1 := by
    ext i j
    have hij : w i = w j := i.2.trans j.2.symm
    simp [hu i j hij.le, Matrix.one_apply, Subtype.ext_iff]
  rw [h1, Matrix.det_one]

/-- Suppose that `R = F + C`, and let `u ∈ U`. For a row vector `a` over `R` and a set `S` of columns there is a row
vector `r` over `F`, with zeros outside `S`, such that the entries of `a + r u` in the columns of `S` lie in `C`. -/
private theorem exists_row_add_vecMul_mem (hC : ∀ a : R, ∃ x : F, a + algebraMap F R x ∈ C)
    (hu : ∀ i j, w i ≤ w j → u i j = (1 : Matrix (Fin n) (Fin n) R) i j) (a : Fin n → R) (S : Finset (Fin n)) :
    ∃ r : Fin n → F, (∀ j ∉ S, r j = 0) ∧ ∀ j ∈ S, a j + ∑ k, algebraMap F R (r k) * u k j ∈ C := by
  -- for a column `j` of `S` with the smallest weight, `r j` has no effect on the entries in the other columns of `S`
  induction S using Finset.induction_on_min_value w with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert j S hj hw ih =>
    obtain ⟨r, hr0, hr⟩ := ih
    obtain ⟨x, hx⟩ := hC (a j + ∑ k, algebraMap F R (r k) * u k j)
    have h (l : Fin n) : a l + ∑ k, algebraMap F R ((r + Pi.single j x : Fin n → F) k) * u k l =
        (a l + ∑ k, algebraMap F R (r k) * u k l) + algebraMap F R x * u j l := by
      have h1 : ∑ k, algebraMap F R ((Pi.single j x : Fin n → F) k) * u k l = algebraMap F R x * u j l :=
        (Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)).trans (by simp)
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, h1, add_assoc]
    refine ⟨r + Pi.single j x, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · rw [Finset.mem_insert, not_or] at hl
      simp [hr0 l hl.2, hl.1]
    · rw [h]
      rcases Finset.mem_insert.1 hl with rfl | hl
      · simpa [hu l l le_rfl] using hx
      · have hne : j ≠ l := fun e ↦ hj (e ▸ hl)
        simpa [hu j l (hw l hl), hne] using hr l hl

/-- Suppose that `R = F + C`. For every `u ∈ U` there is a matrix `γ` in `U` over `F` such that all entries of `γ u`
with `w j < w i` lie in `C`. -/
private theorem exists_mul_apply_mem (hC : ∀ a : R, ∃ x : F, a + algebraMap F R x ∈ C)
    (hu : ∀ i j, w i ≤ w j → u i j = (1 : Matrix (Fin n) (Fin n) R) i j) :
    ∃ γ : Matrix (Fin n) (Fin n) F, (∀ i j, w i ≤ w j → γ i j = (1 : Matrix (Fin n) (Fin n) F) i j) ∧
      ∀ i j, (w i ≤ w j → (γ.map (algebraMap F R) * u) i j = (1 : Matrix (Fin n) (Fin n) R) i j) ∧
        (w j < w i → (γ.map (algebraMap F R) * u) i j ∈ C) := by
  -- treat the rows one by one
  choose r hr0 hr using fun i ↦ exists_row_add_vecMul_mem hC hu (u i) {j | w j < w i}
  have h (i j : Fin n) : (((1 : Matrix (Fin n) (Fin n) F) + Matrix.of r).map (algebraMap F R) * u) i j =
      u i j + ∑ k, algebraMap F R (r i k) * u k j := by
    simp [Matrix.mul_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, apply_ite]
  refine ⟨1 + Matrix.of r, fun i j hij ↦ ?_, fun i j ↦ ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩⟩
  · simp [hr0 i j (by simpa using hij)]
  · rw [h, hu i j hij, Finset.sum_eq_zero fun k _ ↦ ?_, add_zero]
    by_cases hk : w k < w i
    · rw [hu k j (hk.le.trans hij), Matrix.one_apply_ne fun e ↦ (hk.trans_le hij).ne (congrArg w e), mul_zero]
    · rw [hr0 i k (by simpa using hk), map_zero, zero_mul]
  · rw [h]
    exact hr i j (by simpa using hij)

/-- The matrices in `U` whose entries with `w j < w i` lie in a compact set `C` form a compact subset of `GL_n`. -/
private theorem isCompact_setOf_weight [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] (hC : IsCompact C)
    (w : Fin n → ℤ) : IsCompact {g : GL (Fin n) R | ∀ i j,
      (w i ≤ w j → g.val i j = (1 : Matrix (Fin n) (Fin n) R) i j) ∧ (w j < w i → g.val i j ∈ C)} := by
  -- they form a compact set `K` of matrices, and `K` lies in `SL_n`
  let K : Set (Matrix (Fin n) (Fin n) R) :=
    Set.univ.pi fun i ↦ Set.univ.pi fun j ↦ if w i ≤ w j then {(1 : Matrix (Fin n) (Fin n) R) i j} else C
  have hK : IsCompact K := isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦ by
    split_ifs
    exacts [isCompact_singleton, hC]
  have mem_K (x : Matrix (Fin n) (Fin n) R) : x ∈ K ↔ ∀ i j,
      (w i ≤ w j → x i j = (1 : Matrix (Fin n) (Fin n) R) i j) ∧ (w j < w i → x i j ∈ C) := by
    refine Set.mem_univ_pi.trans (forall_congr' fun i ↦ Set.mem_univ_pi.trans (forall_congr' fun j ↦ ?_))
    split_ifs with h
    · simp [h, h.not_gt]
    · simp [h, not_le.1 h]
  convert (Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage hK).image
    Matrix.SpecialLinearGroup.continuous_toGL using 1
  ext g
  refine ⟨fun hg ↦ ⟨⟨g.val, det_eq_one_of_weight fun i j ↦ (hg i j).1⟩, (mem_K _).2 hg, Units.ext rfl⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact (mem_K _).1 hx

end Matrix

section GeneralLinear

variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {n : ℕ}

/-- For the parabolic subgroup of `GL_n` with the weights `w` there is a compact set `K` with `U(𝔸) ⊆ GL_n(F) * K`. -/
private theorem exists_isCompact_ofWeight (w : Fin n → ℤ) :
    ∃ K : Set (Points (generalLinear F n) (Adele k F)), IsCompact K ∧
      ∀ u ∈ (ofWeight F w).unipotentPoints (Adele k F), ∃ γ : Points (generalLinear F n) F,
        Points.rational k _ γ * u ∈ K := by
  obtain ⟨C, hC, -, h⟩ := Adele.exists_isCompact_isOpen_forall_exists_sub_mem k F
  have h' (a : Adele k F) : ∃ x : F, a + algebraMap F (Adele k F) x ∈ (C : Set (Adele k F)) := by
    obtain ⟨x, hx⟩ := h a
    exact ⟨-x, by simpa [sub_eq_add_neg] using hx⟩
  let e := GeneralLinear.pointsContinuousMulEquiv (k := F) (R := Adele k F) n
  refine ⟨e ⁻¹' _, e.toHomeomorph.isCompact_preimage.2 (isCompact_setOf_weight hC w), fun u hu ↦ ?_⟩
  obtain ⟨γ, hγ, h⟩ := exists_mul_apply_mem h' (mem_unipotentPoints_ofWeight_iff.1 hu)
  let g : GL (Fin n) F := Matrix.SpecialLinearGroup.toGL ⟨γ, det_eq_one_of_weight hγ⟩
  refine ⟨(GeneralLinear.pointsMulEquiv n).symm g, ?_⟩
  have h1 : e (Points.rational k _ ((GeneralLinear.pointsMulEquiv n).symm g) * u) =
      Matrix.GeneralLinearGroup.map (algebraMap F (Adele k F)) g * GeneralLinear.pointsMulEquiv n u := by
    rw [map_mul, GeneralLinear.pointsContinuousMulEquiv_apply, GeneralLinear.pointsContinuousMulEquiv_apply]
    congr 1
    refine (GeneralLinear.pointsMulEquiv_mapValue n _ _).trans ?_
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [Set.mem_preimage, h1]
  exact h

/-- For every parabolic subgroup of `GL_n` there is a compact set `K` with `U(𝔸) ⊆ GL_n(F) * K`. -/
private theorem exists_isCompact_generalLinear (Q : ParabolicSubgroup (generalLinear F n)) :
    ∃ K : Set (Points (generalLinear F n) (Adele k F)), IsCompact K ∧
      ∀ u ∈ Q.unipotentPoints (Adele k F), ∃ γ : Points (generalLinear F n) F, Points.rational k _ γ * u ∈ K := by
  -- `Q` is conjugate, by an element of `GL_n(F)`, to a parabolic subgroup that is given by weights
  obtain ⟨g, w, rfl⟩ := Q.exists_eq_smul_ofWeight
  obtain ⟨K, hK, h⟩ := exists_isCompact_ofWeight k (F := F) w
  refine ⟨_, hK.image (continuous_mul_const (Points.rational k _ g)⁻¹), fun u hu ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := h _ ((mem_unipotentPoints_smul_iff _ g).1 hu)
  refine ⟨γ * g⁻¹, _, hγ, ?_⟩
  have key (a b c : Points (generalLinear F n) (Adele k F)) : a * (b⁻¹ * c * b) * b⁻¹ = a * b⁻¹ * c := by group
  rw [map_mul, map_inv]
  exact key _ _ _

end GeneralLinear

/-! ### The groups `N(F_v)` and `N(𝔸)` -/

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
variable {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : ParabolicSubgroup G)

/-- Every compact subset of `N(F_v)` lies in a compact open subgroup. -/
theorem exists_isCompact_isOpen_subgroup_completion (v : Place k F) {S : Set (P.unipotentPoints v.Completion)}
    (hS : IsCompact S) : ∃ C : Subgroup (P.unipotentPoints v.Completion),
      IsCompact (C : Set (P.unipotentPoints v.Completion)) ∧ IsOpen (C : Set (P.unipotentPoints v.Completion)) ∧
        S ⊆ C :=
  P.exists_isCompact_isOpen_subgroup (Adele.frequently_isUnit_completion v) hS

/-- Every compact subset of `N(𝔸)` lies in a compact open subgroup. -/
theorem exists_isCompact_isOpen_subgroup_adele {S : Set (P.unipotentPoints (Adele k F))} (hS : IsCompact S) :
    ∃ C : Subgroup (P.unipotentPoints (Adele k F)), IsCompact (C : Set (P.unipotentPoints (Adele k F))) ∧
      IsOpen (C : Set (P.unipotentPoints (Adele k F))) ∧ S ⊆ C :=
  P.exists_isCompact_isOpen_subgroup (Adele.frequently_isUnit k F) hS

/-- Let `δ` be a map whose fibres are the cosets `x N`, and `K` a compact set with `N ⊆ Γ * K`. If `δ` has only finitely
many common values on `Γ` and `K`, then `N ⊆ (Γ ∩ N) * S` for a compact set `S`. -/
private theorem exists_isCompact_forall_exists_mem_inf_mul_mem {E X : Type*} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {Γ N : Subgroup E} {δ : E → X} (hδ : ∀ x y, x⁻¹ * y ∈ N ↔ δ x = δ y) {K : Set E}
    (hK : IsCompact K) (hN : ∀ n ∈ N, ∃ γ ∈ Γ, γ * n ∈ K) (hfin : (δ '' Γ ∩ δ '' K).Finite) :
    ∃ S : Set E, IsCompact S ∧ ∀ n ∈ N, ∃ γ ∈ Γ ⊓ N, γ * n ∈ S := by
  -- for every value `t` of `δ` on `Γ` choose an element `s t` of `Γ` with this value
  choose! s hsΓ hs using fun (t : X) (ht : t ∈ δ '' Γ) ↦ ht
  refine ⟨⋃ t ∈ δ '' Γ ∩ δ '' K, (s t * ·) ⁻¹' K,
    hfin.isCompact_biUnion fun t _ ↦ (Homeomorph.mulLeft (s t)).isCompact_preimage.2 hK, fun n hn ↦ ?_⟩
  -- if `γ n ∈ K`, then `t = δ γ = δ (γ n)` is one of the finitely many values, and `(s t)⁻¹ γ ∈ N`
  obtain ⟨γ, hγ, hγn⟩ := hN n hn
  have h1 : δ γ = δ (γ * n) := (hδ _ _).1 (by simpa using hn)
  have ht : δ γ ∈ δ '' Γ := ⟨γ, hγ, rfl⟩
  exact ⟨(s (δ γ))⁻¹ * γ, ⟨Γ.mul_mem (Γ.inv_mem (hsΓ _ ht)) hγ, (hδ _ _).2 (hs _ ht)⟩,
    Set.mem_biUnion ⟨ht, _, hγn, h1.symm⟩ (by simpa [mul_assoc] using hγn)⟩

/-- Let `f` be a surjection of Hopf algebras, that is, a closed embedding of `G` in an algebraic group `G'`. The inverse
image of the ideal of `N` under `f` defines the image of `N` in `G'`. -/
private theorem forall_mem_comapOfSurjective_iff {G' : FiniteTypeCommHopfAlgCat.{0, 0} F} {f : G'.obj →ₐc[F] G.obj}
    (hf : Function.Surjective f) {A : Type} [CommRing A] [Algebra F A] {x : Points G' A} :
    (∀ h ∈ P.unipotentIdeal.comapOfSurjective f hf, x.ofConv h = 0) ↔
      x ∈ (P.unipotentPoints A).map (BialgHom.mapDomain f) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · -- such a point vanishes on the kernel of `f`, so it factors through `f`
    let y : G.obj →ₐ[F] A := AlgHom.liftOfSurjective (f : G'.obj →ₐ[F] G.obj) hf x.ofConv fun h hh ↦
      hx h (HopfIdeal.mem_comapOfSurjective.2 ((congrArg (· ∈ P.unipotentIdeal) hh).mpr (zero_mem _)))
    have hy (h : G'.obj) : y (f h) = x.ofConv h := AlgHom.liftOfSurjective_apply _ hf _ _ h
    refine ⟨toConv y, P.mem_unipotentPoints_iff.2 fun h hh ↦ ?_,
      WithConv.ofConv_injective (AlgHom.ext fun h ↦ (BialgHom.mapDomain_apply_apply ..).trans (hy h))⟩
    obtain ⟨h, rfl⟩ := hf h
    exact (hy h).trans (hx h (HopfIdeal.mem_comapOfSurjective.2 hh))
  · rintro ⟨n, hn, rfl⟩ h hh
    exact (BialgHom.mapDomain_apply_apply ..).trans
      (P.mem_unipotentPoints_iff.1 hn _ (HopfIdeal.mem_comapOfSurjective.1 hh))

variable (k) in
/-- A compact set of adelic vectors contains only finitely many vectors over `F`. -/
private theorem finite_range_algebraMap_inter {r : ℕ} {C : Set (Fin r → Adele k F)} (hC : IsCompact C) :
    (Set.range (fun (t : Fin r → F) i ↦ algebraMap F (Adele k F) (t i)) ∩ C).Finite := by
  have h (i : Fin r) : (algebraMap F (Adele k F) ⁻¹' ((· i) '' C)).Finite := by
    have h := ((hC.image (continuous_apply i)).inter_right (Adele.isClosed_range_algebraMap k F)).finite
      ((Adele.isDiscrete_range_algebraMap k F).mono Set.inter_subset_right)
    exact (h.preimage (algebraMap F (Adele k F)).injective.injOn).subset fun x hx ↦ ⟨hx, x, rfl⟩
  refine ((Set.Finite.pi h).image fun t i ↦ algebraMap F (Adele k F) (t i)).subset ?_
  rintro _ ⟨⟨t, rfl⟩, ht⟩
  exact ⟨t, fun i _ ↦ ⟨_, ht, rfl⟩, rfl⟩

variable (k) in
/-- There is a compact subset `S` of `N(𝔸)` with `N(𝔸) = N(F) * S`. -/
private theorem exists_isCompact_forall_exists_mul_mem : ∃ S : Set (P.unipotentPoints (Adele k F)), IsCompact S ∧
    ∀ n, ∃ γ : P.unipotentPoints F, P.mapUnipotentPoints (Algebra.ofId F (Adele k F)) γ * n ∈ S := by
  -- a closed embedding `f` of `G` in `GL_m` maps `N` into the group `U` for the same cocharacter
  obtain ⟨M, m, b, hf⟩ := Comodule.exists_coordinateBialgHom_surjective (k := F) (H := G.obj)
  let f : (generalLinear F m).obj →ₐc[F] G.obj := Comodule.coordinateBialgHom (H := G.obj) b
  let Q : ParabolicSubgroup (generalLinear F m) := ⟨P.cocharacter.comp f⟩
  let fA : Points G (Adele k F) →* Points (generalLinear F m) (Adele k F) := BialgHom.mapDomain f
  let N' : Subgroup (Points (generalLinear F m) (Adele k F)) := (P.unipotentPoints (Adele k F)).map fA
  have hN' : N' ≤ Q.unipotentPoints (Adele k F) := fun x hx ↦ by
    refine Q.mem_unipotentPoints_iff.2 fun h hh ↦ (P.forall_mem_comapOfSurjective_iff hf).2 hx h ?_
    rw [unipotentIdeal, BialgHom.comapOfSurjective_unipotentDefiningHopfIdeal f hf]
    exact le_sup_left (α := HopfIdeal F (generalLinear F m).obj) hh
  have hfA : IsClosedEmbedding fA := BialgHom.isClosedEmbedding_mapDomain_of_surjective hf
  -- so `N(𝔸) ⊆ GL_m(F) * K` for a compact set `K`
  obtain ⟨K, hK, hQ⟩ := exists_isCompact_generalLinear k Q
  -- finitely many functions on `GL_m` separate the cosets of `N`, and they map `GL_m(F)` to `F`
  obtain ⟨r, c, hc⟩ := Points.exists_inv_mul_mem_iff_forall_ofConv_eq (P.unipotentIdeal.comapOfSurjective f hf)
    fun A _ _ _ x hx ↦ by
      obtain ⟨n, hn, rfl⟩ := (P.forall_mem_comapOfSurjective_iff hf).1 hx
      exact (Cocharacter.isUnipotentPoint_of_mem_unipotent P.cocharacter hn).mapDomain f
  have hcF (γ : Points (generalLinear F m) F) (h : (generalLinear F m).obj) :
      (Points.rational k _ γ).ofConv h = algebraMap F (Adele k F) (γ.ofConv h) := by
    simp [Points.rational, AlgHom.mapValue_apply]
  have hδ : Continuous fun (x : Points (generalLinear F m) (Adele k F)) i ↦ x.ofConv (c i) :=
    continuous_pi fun i ↦ PointTopology.continuous_eval_ofConv (c i)
  -- so `N(𝔸) ⊆ (GL_m(F) ∩ N(𝔸)) * S` for a compact set `S`
  obtain ⟨S, hS, h⟩ := exists_isCompact_forall_exists_mem_inf_mul_mem (Γ := (Points.rational k _).range) (N := N')
    (fun x y ↦ (P.forall_mem_comapOfSurjective_iff hf).symm.trans ((hc _ x y).trans funext_iff.symm)) hK
    (fun n hn ↦ (hQ n (hN' hn)).imp' _ fun γ hγ ↦ ⟨⟨γ, rfl⟩, hγ⟩)
    ((finite_range_algebraMap_inter k (hK.image hδ)).subset <| Set.inter_subset_inter_left _ <| by
      rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
      exact ⟨fun i ↦ γ.ofConv (c i), funext fun i ↦ (hcF γ (c i)).symm⟩)
  refine ⟨_, (hfA.comp (P.isClosed_unipotentPoints _).isClosedEmbedding_subtypeVal).isCompact_preimage hS,
    fun n ↦ ?_⟩
  obtain ⟨_, ⟨⟨γ, rfl⟩, hγ⟩, hn⟩ := h _ ⟨n, n.2, rfl⟩
  -- and `GL_m(F) ∩ N(𝔸) = N(F)`
  obtain ⟨ν, hν, rfl⟩ := (P.forall_mem_comapOfSurjective_iff hf (x := γ)).1 fun h hh ↦
    (algebraMap F (Adele k F)).injective <| by
      rw [← hcF, map_zero]
      exact (P.forall_mem_comapOfSurjective_iff hf).2 hγ h hh
  have h1 : fA (Points.rational k G ν * n) = Points.rational k _ (BialgHom.mapDomain f ν) * fA n :=
    (map_mul fA _ _).trans (congrArg (· * fA n) (BialgHom.mapDomain_mapValue_apply ..))
  exact ⟨⟨ν, hν⟩, (congrArg (· ∈ S) h1).mpr hn⟩

variable (k) in
/-- There is a compact open subgroup `C` of `N(𝔸)` with `N(𝔸) = N(F) * C`. -/
theorem exists_isCompact_isOpen_subgroup_forall_exists_mul_mem : ∃ C : Subgroup (P.unipotentPoints (Adele k F)),
    IsCompact (C : Set (P.unipotentPoints (Adele k F))) ∧ IsOpen (C : Set (P.unipotentPoints (Adele k F))) ∧
      ∀ n, ∃ γ : P.unipotentPoints F, P.mapUnipotentPoints (Algebra.ofId F (Adele k F)) γ * n ∈ C := by
  obtain ⟨S, hS, h⟩ := P.exists_isCompact_forall_exists_mul_mem k
  obtain ⟨C, hC, hC', hSC⟩ := P.exists_isCompact_isOpen_subgroup_adele hS
  exact ⟨C, hC, hC', fun n ↦ (h n).imp fun _ hγ ↦ hSC hγ⟩

variable (k) in
/-- The quotient of `N(𝔸)` by `N(F)` is compact. -/
instance compactSpace_quotient_range_mapUnipotentPoints : CompactSpace
    (P.unipotentPoints (Adele k F) ⧸ (P.mapUnipotentPoints (Algebra.ofId F (Adele k F))).range) := by
  obtain ⟨C, hC, -, h⟩ := P.exists_isCompact_isOpen_subgroup_forall_exists_mul_mem k
  refine ⟨Set.eq_univ_of_forall (fun q ↦ ?_) ▸ hC.image QuotientGroup.continuous_mk⟩
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
  -- if `γ * n⁻¹ ∈ C`, then `n * γ⁻¹ ∈ C` represents the same coset as `n`
  obtain ⟨γ, hγ⟩ := h n⁻¹
  exact ⟨_, inv_mem hγ, QuotientGroup.eq.2 (by simp)⟩

end ParabolicSubgroup

end Functoriality
