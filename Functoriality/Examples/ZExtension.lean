/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ZExtension.RootDatum
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Datum
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.DiagonalTorus.RootDatum
public import TauCeti.LinearAlgebra.RootSystem.CentralExtension
public import TauCeti.LinearAlgebra.RootSystem.Neg
public import TauCeti.LinearAlgebra.RootSystem.WeightAction
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance

/-!
# Examples of z-extensions of root data

This file tests the definition `IsRootZExtension` of `Functoriality/Group/ZExtension/RootDatum.lean` with the root data
of some classical groups.

* **General linear groups.** The projection `GL_{r+1} → PGL_{r+1}` is a z-extension
  (`isRootZExtension_projectiveRootHom`). The derived group of `PGL_{r+1}` is not simply connected for `r ≥ 1`
  (`not_isTorsionFree_quotient_corootSpan_projectiveGeneralLinear`), so the identity of `PGL_{r+1}` is not a
  z-extension. The root data are the ones that TauCeti has for the diagonal tori. The same example on the level of
  groups is in `Functoriality/Examples/GeneralLinearZExtension.lean`.
* **Tori.** The identity of a torus is a z-extension for every action of the Galois group
  (`isRootZExtension_id_of_isEmpty`).
* **Unitary groups.** Here the Galois group of a quadratic extension, which is the group `ℤˣ = {1, -1}`, acts in a
  nontrivial way. The projection `U_{r+1} → PU_{r+1}` is not a z-extension: its kernel is the torus `U_1`, and this is
  not an induced torus (`not_isRootZExtension_signAction`). The projection `GU_{r+1} → PU_{r+1}` from the group of
  unitary similitudes is a z-extension (`isRootZExtension_similitudeRootHom`).

For the unitary groups we use the action on the characters of the diagonal torus `U_1^n` of the group `U_n` of the
standard Hermitian form. The nontrivial element of the Galois group acts by `-1`, so for `n ≥ 2` it does not preserve a
base. The action on the based root datum differs from this one by the longest element of the Weyl group. By
`IsRootZExtension.of_mul_inv_mem_weylGroup` this makes no difference for the question whether a morphism of root data is
a z-extension.
-/

@[expose] public section

open Module Representation TauCeti TauCeti.SplitTorus

namespace Functoriality

universe u

/-! ### The general linear group and the projective linear group -/

/-- The pairing of the character `e_i - e_j` with a cocharacter. -/
private theorem dotPairing_diagonalRoot {n : ℕ} (i j : Fin n) (y : ULift.{u} (Fin n) → ℤ) :
    dotPairing (GeneralLinear.diagonalRoot i j) y = y (.up i) - y (.up j) := by
  rw [GeneralLinear.diagonalRoot_eq_coordinateRoot, coordinateRoot_def, map_sub, LinearMap.sub_apply]
  simp

/-- The pairing of a root of `PGL_{r+1}` with the class of a cocharacter of `GL_{r+1}`. -/
private theorem dotPairing_diagonalRootDatum_root {r : ℕ} (p : CoordinateRootIndex (Fin (r + 1)))
    (y : ULift.{u} (Fin (r + 1)) → ℤ) :
    dotPairing ((ProjectiveGeneralLinear.diagonalRootDatum.{u} r).root p)
      (fun i ↦ y (.up i.down.castSucc) - y (.up (Fin.last r))) = y (.up p.1.1) - y (.up p.1.2) := by
  have h (a : Fin (r + 1)) :
      ∑ i : Fin r, (if a = i.castSucc then y (.up i.castSucc) - y (.up (Fin.last r)) else 0) =
        y (.up a) - y (.up (Fin.last r)) := by
    induction a using Fin.lastCases with
    | last => simp [(Fin.castSucc_ne_last _).symm]
    | cast a => simp
  rw [dotPairing_apply, Finsupp.sum_fintype _ _ (by simp), ← Equiv.ulift.symm.sum_comp]
  simp [ProjectiveGeneralLinear.diagonalTorusWeight_apply, sub_mul, h]

/-- The two maps of `projectiveRootHom` are transposes of each other. -/
private theorem dotPairing_linearCombination_diagonalRoot {r : ℕ} (x : ULift.{u} (Fin r) →₀ ℤ)
    (y : ULift.{u} (Fin (r + 1)) → ℤ) :
    dotPairing (Finsupp.linearCombination ℤ (fun i : ULift.{u} (Fin r) ↦
      GeneralLinear.diagonalRoot.{u} i.down.castSucc (Fin.last r)) x) y =
        dotPairing x (fun i ↦ y (.up i.down.castSucc) - y (.up (Fin.last r))) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx']
  | single i c =>
    rw [Finsupp.linearCombination_single, map_smul, LinearMap.smul_apply, dotPairing_diagonalRoot]
    simp

/-- **The projection from `GL_{r+1}` to `PGL_{r+1}` on root data.** The cocharacters of the diagonal torus of `GL_{r+1}`
are the vectors in `ℤ^{r+1}`, and the ones of `PGL_{r+1}` are the vectors in `ℤ^r`: the diagonal matrix
`(t₀, …, t_r)` has the class of `(t₀/t_r, …, t_{r-1}/t_r, 1)`. -/
noncomputable def projectiveRootHom (r : ℕ) :
    (ProjectiveGeneralLinear.diagonalRootDatum.{u} r).Hom (GeneralLinear.diagonalRootDatum.{u} (r + 1)) where
  weightMap := Finsupp.linearCombination ℤ fun i ↦ GeneralLinear.diagonalRoot i.down.castSucc (Fin.last r)
  coweightMap :=
    { toFun y i := y (.up i.down.castSucc) - y (.up (Fin.last r))
      map_add' y z := by ext i; simp only [Pi.add_apply]; ring
      map_smul' c y := by ext i; simp [mul_sub] }
  indexEquiv := (Equiv.ulift.symm.prodCongr Equiv.ulift.symm).subtypeEquiv fun p ↦ by simp
  weight_coweight_transpose := by
    refine LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ ?_
    have h := dotPairing_linearCombination_diagonalRoot x y
    rwa [← GeneralLinear.diagonalRootDatum_toLinearMap, ← ProjectiveGeneralLinear.diagonalRootDatum_toLinearMap] at h
  root_weightMap := by
    refine funext fun p ↦ dotPairing.toPerfPair.injective <| LinearMap.ext fun y ↦ ?_
    refine (dotPairing_linearCombination_diagonalRoot _ y).trans ?_
    rw [dotPairing_diagonalRootDatum_root]
    simpa using (dotPairing_diagonalRoot p.1.1 p.1.2 y).symm
  coroot_coweightMap := by
    ext p i
    simp [eq_comm]

/-- The map on characters of the projection from `GL_{r+1}` to `PGL_{r+1}`. -/
theorem weightMap_projectiveRootHom_single (r : ℕ) (i : ULift.{u} (Fin r)) :
    (projectiveRootHom r).weightMap (Finsupp.single i 1) =
      GeneralLinear.diagonalRoot i.down.castSucc (Fin.last r) := by
  simp [projectiveRootHom]

/-- The map on cocharacters of the projection from `GL_{r+1}` to `PGL_{r+1}`. -/
@[simp]
theorem coweightMap_projectiveRootHom_apply (r : ℕ) (y : ULift.{u} (Fin (r + 1)) → ℤ) (i : ULift.{u} (Fin r)) :
    (projectiveRootHom r).coweightMap y i = y (.up i.down.castSucc) - y (.up (Fin.last r)) := rfl

/-- The map on roots of the projection from `GL_{r+1}` to `PGL_{r+1}`. -/
@[simp]
theorem indexEquiv_projectiveRootHom_coe (r : ℕ) (p : CoordinateRootIndex (Fin (r + 1))) :
    ((projectiveRootHom.{u} r).indexEquiv p).1 = (.up p.1.1, .up p.1.2) := rfl

/-- The kernel of the map on cocharacters consists of the constant vectors, which are the cocharacters of the scalar
matrices. -/
theorem coweightMap_projectiveRootHom_eq_zero_iff {r : ℕ} {y : ULift.{u} (Fin (r + 1)) → ℤ} :
    (projectiveRootHom r).coweightMap y = 0 ↔ ∀ i, y i = y (.up (Fin.last r)) := by
  refine ⟨fun h ⟨i⟩ ↦ ?_, fun h ↦ funext fun i ↦ by simp [h (.up i.down.castSucc)]⟩
  induction i using Fin.lastCases with
  | last => rfl
  | cast i => exact sub_eq_zero.1 congr($h (.up i))

/-- The map on cocharacters is surjective. -/
theorem coweightMap_projectiveRootHom_surjective (r : ℕ) :
    Function.Surjective (projectiveRootHom.{u} r).coweightMap :=
  fun y ↦ ⟨fun i ↦ (Fin.snoc (fun i ↦ y (.up i)) 0 : Fin (r + 1) → ℤ) i.down, funext fun i ↦ by simp⟩

/-- The coroots of `GL_n` generate the vectors in `ℤ^n` whose entries have the sum `0`. -/
theorem mem_corootSpan_generalLinear_iff {n : ℕ} {y : ULift.{u} (Fin n) → ℤ} :
    y ∈ (GeneralLinear.diagonalRootDatum n).corootSpan ℤ ↔ ∑ i, y i = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle : (GeneralLinear.diagonalRootDatum.{u} n).corootSpan ℤ ≤
        LinearMap.ker (∑ i, LinearMap.proj (R := ℤ) (φ := fun _ : ULift.{u} (Fin n) ↦ ℤ) i) :=
      Submodule.span_le.2 (by
        rintro _ ⟨p, rfl⟩
        simp)
    simpa using hle h
  · cases isEmpty_or_nonempty (ULift.{u} (Fin n)) with
    | inl _ => simp [Subsingleton.elim y 0]
    | inr hn =>
      obtain ⟨j⟩ := hn
      -- `y` is the sum of the vectors `y i • (e_i - e_j)`
      have hy : y = ∑ i, y i • GeneralLinear.diagonalCoroot i.down j.down := funext fun a ↦ by
        simp [mul_sub, Finset.sum_sub_distrib, h]
      rw [hy]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hij : i = j
      · have h0 : GeneralLinear.diagonalCoroot i.down j.down = 0 := funext fun a ↦ by simp [hij]
        rw [h0, smul_zero]
        exact zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(i, j), hij⟩, by simp⟩)

/-- The quotient of the cocharacters of `GL_n` by the coroots is torsion-free: the derived group `SL_n` of `GL_n` is
simply connected. -/
theorem isTorsionFree_quotient_corootSpan_generalLinear (n : ℕ) : Module.IsTorsionFree ℤ
    ((ULift.{u} (Fin n) → ℤ) ⧸ (GeneralLinear.diagonalRootDatum.{u} n).corootSpan ℤ) := by
  refine Submodule.isTorsionFree_quotient_iff.2 fun c y hc hy ↦ ?_
  rw [mem_corootSpan_generalLinear_iff] at hy ⊢
  simpa [← Finset.mul_sum, hc.ne_zero] using hy

/-- **`GL_{r+1} → PGL_{r+1}` is a z-extension**, for the trivial action of any group. The kernel consists of the
constant vectors, with the vector `(1, …, 1)` as a basis. -/
theorem isRootZExtension_projectiveRootHom (r : ℕ) (Γ : Type*) [Group Γ] :
    IsRootZExtension (Γ := Γ) (projectiveRootHom.{u} r) 1 1 := by
  let e : LinearMap.ker (projectiveRootHom.{u} r).coweightMap ≃ₗ[ℤ] (Unit → ℤ) :=
    { toFun y _ := y.1 (.up (Fin.last r))
      invFun c := ⟨fun _ ↦ c (), coweightMap_projectiveRootHom_eq_zero_iff.2 fun _ ↦ rfl⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv y := Subtype.ext <| funext fun i ↦ (coweightMap_projectiveRootHom_eq_zero_iff.1 y.2 i).symm
      right_inv _ := rfl }
  have := RootPairing.isTrivial_dualGaloisRepresentation_one (Γ := Γ)
    (P := GeneralLinear.diagonalRootDatum.{u} (r + 1))
  have := RootPairing.isTrivial_dualGaloisRepresentation_one (Γ := Γ)
    (P := ProjectiveGeneralLinear.diagonalRootDatum.{u} r)
  exact .of_basis (fun σ y ↦ by simp only [isTrivial_apply]) (coweightMap_projectiveRootHom_surjective r)
    (Basis.ofEquivFun e) (fun σ t ↦ ⟨t, isTrivial_apply _ _ _⟩)
    (isTorsionFree_quotient_corootSpan_generalLinear _)

/-- **The derived group of `PGL_n` is not simply connected** for `n ≥ 2`: the class of the cocharacter
`t ↦ diag (t, 1, …, 1)` is not an integral combination of coroots, but its `n`-th multiple is one. -/
theorem not_isTorsionFree_quotient_corootSpan_projectiveGeneralLinear {r : ℕ} (hr : r ≠ 0) :
    ¬ Module.IsTorsionFree ℤ
      ((ULift.{u} (Fin r) → ℤ) ⧸ (ProjectiveGeneralLinear.diagonalRootDatum.{u} r).corootSpan ℤ) := fun h ↦ by
  let y : ULift.{u} (Fin (r + 1)) → ℤ := Pi.single (.up 0) 1
  let f := (projectiveRootHom.{u} r).coweightMap
  have hmap := map_coweightMap_corootSpan (projectiveRootHom.{u} r)
  -- the vector `(r + 1) • y - (1, …, 1)` has the sum `0`
  have hy : ((r + 1 : ℕ) : ℤ) • f y ∈ (ProjectiveGeneralLinear.diagonalRootDatum.{u} r).corootSpan ℤ := by
    have h1 : ((r + 1 : ℕ) : ℤ) • y - 1 ∈ (GeneralLinear.diagonalRootDatum.{u} (r + 1)).corootSpan ℤ := by
      rw [mem_corootSpan_generalLinear_iff]
      simp [y, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : f 1 = 0 := coweightMap_projectiveRootHom_eq_zero_iff.2 fun _ ↦ rfl
    rw [← hmap]
    exact ⟨_, h1, by rw [map_sub, map_smul, h2, sub_zero]⟩
  have hy' := Submodule.isTorsionFree_quotient_iff.1 h _ _ (isRegular_iff_ne_zero.2 (by positivity)) hy
  rw [← hmap] at hy'
  obtain ⟨q, hq, hqy⟩ := hy'
  -- the difference of `y` and a combination `q` of coroots has the sum `1`, but it is a constant vector
  have hc := coweightMap_projectiveRootHom_eq_zero_iff.1 (show f (y - q) = 0 by rw [map_sub, hqy, sub_self])
  have hq' : ∑ i, q i = 0 := mem_corootSpan_generalLinear_iff.1 hq
  have hsum : ∑ i, (y - q) i = 1 := by simp [y, Finset.sum_sub_distrib, hq']
  rw [Finset.sum_congr rfl fun i _ ↦ hc i, Finset.sum_const, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have := Int.eq_one_or_neg_one_of_mul_eq_one hsum
  omega

/-! ### Tori -/

/-- **Tori.** The root datum of a torus has no roots, and the identity is a z-extension. -/
theorem isRootZExtension_id_of_isEmpty {ι X Y Γ : Type*} [IsEmpty ι] [AddCommGroup X] [AddCommGroup Y] [Group Γ]
    (P : RootDatum ι X Y) (μ : Γ →* P.Aut) : IsRootZExtension (RootPairing.Hom.id P) μ μ :=
  isRootZExtension_id μ (isTorsionFree_quotient_corootSpan_of_isEmpty P)

/-! ### Unitary groups -/

/-- The homomorphism from the group `ℤˣ = {1, -1}` given by an element whose square is trivial. The examples below use
it for the Galois group of a quadratic extension. -/
noncomputable def involutionHom {G : Type*} [Group G] (g : G) (hg : g * g = 1) : ℤˣ →* G where
  toFun u := if u = 1 then 1 else g
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;> simp [hg]

/-- The nontrivial element acts by the given element. -/
@[simp]
theorem involutionHom_neg_one {G : Type*} [Group G] (g : G) (hg : g * g = 1) : involutionHom g hg (-1) = g := by
  simp [involutionHom]

section Unitary

variable {ι ι' X Y X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'}

/-- The action of `ℤˣ` on a root datum for which `-1` acts on characters and cocharacters as `-1`. For the root datum of
`GL_n` and the Galois group of a quadratic extension, this is the action on the characters of the maximal torus `U_1^n`
of the unitary group `U_n`. -/
noncomputable def signAction (P : RootDatum ι X Y) : ℤˣ →* P.Aut :=
  involutionHom (RootPairing.Equiv.neg P) (RootPairing.Equiv.neg_mul_neg P)

/-- The element `-1` acts on the cocharacters as `-1`. -/
theorem dualGaloisRepresentation_signAction_neg_one (y : Y) :
    P.dualGaloisRepresentation (signAction P) (-1) y = -y := by
  rw [RootPairing.dualGaloisRepresentation_apply_eq_coweightEquiv_symm, signAction, involutionHom_neg_one,
    LinearEquiv.symm_apply_eq]
  simp

/-- **An extension of root data on which `-1` acts as `-1` is not a z-extension**, unless its kernel is trivial: the
negative of a basis vector is not a basis vector. For example, the kernel of `U_n → PU_n` is the torus `U_1`, which is
not an induced torus. -/
theorem not_isRootZExtension_signAction {f : P.Hom P'} (hf : LinearMap.ker f.coweightMap ≠ ⊥) :
    ¬ IsRootZExtension f (signAction P) (signAction P') := fun h ↦ by
  obtain ⟨T, b, hb⟩ := h.exists_basis
  have : Nonempty T := by
    by_contra hT
    rw [not_nonempty_iff] at hT
    have := b.repr.toEquiv.subsingleton
    exact hf ((Submodule.eq_bot_iff _).2 fun y hy ↦
      congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : LinearMap.ker _) 0))
  obtain ⟨t⟩ := this
  obtain ⟨t', ht'⟩ := hb (-1) t
  rw [dualGaloisRepresentation_signAction_neg_one] at ht'
  -- compare the coefficients of `b t` in `b t' = -b t`
  have h' : b t' = -b t := Subtype.ext ht'.symm
  have hc := congr(b.repr $h' t)
  classical
  rw [map_neg, neg_apply, b.repr_self, b.repr_self, Finsupp.single_eq_same, Finsupp.single_apply] at hc
  split_ifs at hc

end Unitary

/-- **The root datum of the group of unitary similitudes** `GU_n`. Over a quadratic extension this group is the product
`GL_n × 𝔾ₘ`, by the matrix and its factor of similitude, so the cocharacters are the pairs `(a, m)` of a vector and an
integer. The roots and the coroots are the ones of `GL_n`. -/
noncomputable def similitudeRootDatum (n : ℕ) : RootDatum (GeneralLinear.DiagonalRootIndex.{u} n)
    ((ULift.{u} (Fin n) →₀ ℤ) × ℤ) ((ULift.{u} (Fin n) → ℤ) × ℤ) :=
  (GeneralLinear.diagonalRootDatum n).extendCoroot 0 0 fun _ ↦ rfl

/-- The pairing of the characters and the cocharacters of `GU_n`. -/
theorem similitudeRootDatum_toLinearMap_apply (n : ℕ) (x : (ULift.{u} (Fin n) →₀ ℤ) × ℤ)
    (y : (ULift.{u} (Fin n) → ℤ) × ℤ) :
    (similitudeRootDatum n).toLinearMap x y = dotPairing x.1 y.1 + x.2 * y.2 := by
  rw [similitudeRootDatum, RootPairing.extendCoroot_toLinearMap, GeneralLinear.diagonalRootDatum_toLinearMap,
    RootPairing.extendPairing_apply]

/-- The automorphism `(x, k) ↦ (-x, k + ∑ x)` of the characters of `GU_n`. -/
noncomputable def similitudeWeightEquiv (n : ℕ) :
    ((ULift.{u} (Fin n) →₀ ℤ) × ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin n) →₀ ℤ) × ℤ :=
  .ofInvolutive ((-LinearMap.fst ℤ _ _).prod
    (LinearMap.snd ℤ _ _ + (dotPairing.flip fun _ ↦ 1) ∘ₗ LinearMap.fst ℤ _ _)) fun x ↦ by
      ext <;> simp

/-- The automorphism of the characters of `GU_n` on a character. -/
theorem similitudeWeightEquiv_apply {n : ℕ} (x : (ULift.{u} (Fin n) →₀ ℤ) × ℤ) :
    similitudeWeightEquiv n x = (-x.1, x.2 + dotPairing x.1 fun _ ↦ 1) := rfl

/-- The roots of `GU_n`. -/
theorem similitudeRootDatum_root {n : ℕ} (p : GeneralLinear.DiagonalRootIndex.{u} n) :
    (similitudeRootDatum n).root p = ((GeneralLinear.diagonalRootDatum n).root p, 0) := by
  rw [similitudeRootDatum, RootPairing.extendCoroot_root]

/-- The coroots of `GU_n`. -/
theorem similitudeRootDatum_coroot {n : ℕ} (p : GeneralLinear.DiagonalRootIndex.{u} n) :
    (similitudeRootDatum n).coroot p = ((GeneralLinear.diagonalRootDatum n).coroot p, 0) := by
  rw [similitudeRootDatum, RootPairing.extendCoroot_coroot, Pi.zero_apply]

/-- **The Galois action on the root datum of `GU_n`.** The nontrivial automorphism of the quadratic extension acts on
the characters of the diagonal torus by `similitudeWeightEquiv`, and on the cocharacters by
`(a, m) ↦ (m • (1, …, 1) - a, m)`; see `dualGaloisRepresentation_similitudeAction_neg_one`. -/
noncomputable def similitudeAut (n : ℕ) : (similitudeRootDatum.{u} n).Aut :=
  .ofWeightEquiv _ _ (similitudeWeightEquiv n)
    (RootPairing.Equiv.neg (GeneralLinear.diagonalRootDatum n)).indexEquiv
    (fun p ↦ by
      rw [similitudeWeightEquiv_apply, similitudeRootDatum_root, similitudeRootDatum_root,
        RootPairing.Equiv.neg_indexEquiv_apply, RootPairing.root_reflectionPerm_self,
        GeneralLinear.diagonalRootDatum_root, dotPairing_diagonalRoot, sub_self, add_zero])
    (fun p x ↦ by
      rw [RootPairing.coroot', RootPairing.coroot', LinearMap.flip_apply, LinearMap.flip_apply,
        similitudeRootDatum_toLinearMap_apply, similitudeRootDatum_toLinearMap_apply, similitudeRootDatum_coroot,
        similitudeRootDatum_coroot, RootPairing.Equiv.neg_indexEquiv_apply, similitudeWeightEquiv_apply]
      have h : (GeneralLinear.diagonalRootDatum n).coroot ((GeneralLinear.diagonalRootDatum n).reflectionPerm p p) =
        -(GeneralLinear.diagonalRootDatum n).coroot p :=
          (GeneralLinear.diagonalRootDatum n).flip.root_reflectionPerm_self p
      simp only [h, map_neg, LinearMap.neg_apply, neg_neg, mul_zero])

/-- The Galois action on the root datum of `GU_n`, for the Galois group `ℤˣ` of a quadratic extension. -/
noncomputable def similitudeAction (n : ℕ) : ℤˣ →* (similitudeRootDatum.{u} n).Aut :=
  involutionHom (similitudeAut n) <| RootPairing.Equiv.weightHom_injective _ <| LinearEquiv.ext fun x ↦ by
    rw [map_mul, map_one, mul_apply_eq_comp, RootPairing.Equiv.weightHom_apply, similitudeAut,
      RootPairing.Equiv.weightEquiv_ofWeightEquiv]
    exact (similitudeWeightEquiv n).symm_apply_apply x

/-- The Galois action on the cocharacters of `GU_n`. -/
theorem dualGaloisRepresentation_similitudeAction_neg_one {n : ℕ} (y : (ULift.{u} (Fin n) → ℤ) × ℤ) :
    (similitudeRootDatum n).dualGaloisRepresentation (similitudeAction n) (-1) y = ((fun i ↦ y.2 - y.1 i), y.2) := by
  rw [RootPairing.dualGaloisRepresentation_apply_eq_coweightEquiv_symm, similitudeAction, involutionHom_neg_one,
    LinearEquiv.symm_apply_eq]
  refine (similitudeRootDatum n).flip.toLinearMap.toPerfPair.injective <| LinearMap.ext fun x ↦ ?_
  change (similitudeRootDatum n).toLinearMap x _ = (similitudeRootDatum n).toLinearMap x _
  rw [← RootPairing.Equiv.toLinearMap_weightEquiv, similitudeAut, RootPairing.Equiv.weightEquiv_ofWeightEquiv,
    similitudeWeightEquiv_apply, similitudeRootDatum_toLinearMap_apply, similitudeRootDatum_toLinearMap_apply]
  have h : (fun i ↦ y.2 - y.1 i) = y.2 • (fun _ ↦ 1) - y.1 := funext fun i ↦ by simp
  simp only [h, map_neg, map_sub, map_smul, LinearMap.neg_apply, smul_eq_mul]
  ring

/-- The morphism of root data that belongs to the projection from `GL_n × 𝔾ₘ` to `GL_n`. -/
noncomputable def similitudeRootHom (n : ℕ) :
    (GeneralLinear.diagonalRootDatum.{u} n).Hom (similitudeRootDatum n) where
  weightMap := LinearMap.inl ℤ _ _
  coweightMap := LinearMap.fst ℤ _ _
  indexEquiv := .refl _
  weight_coweight_transpose := LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ by
    have h := similitudeRootDatum_toLinearMap_apply n (x, 0) y
    rw [zero_mul, add_zero, ← GeneralLinear.diagonalRootDatum_toLinearMap] at h
    exact h
  root_weightMap := funext fun p ↦ (similitudeRootDatum_root p).symm
  coroot_coweightMap := funext fun p ↦ congrArg Prod.fst (similitudeRootDatum_coroot p)

/-- The subgroup of the cocharacters of `GU_n` that the coroots generate. -/
theorem mem_corootSpan_similitudeRootDatum_iff {n : ℕ} {y : (ULift.{u} (Fin n) → ℤ) × ℤ} :
    y ∈ (similitudeRootDatum n).corootSpan ℤ ↔
      y.1 ∈ (GeneralLinear.diagonalRootDatum n).corootSpan ℤ ∧ y.2 = 0 := by
  have h : (similitudeRootDatum n).corootSpan ℤ = ((GeneralLinear.diagonalRootDatum n).corootSpan ℤ).map
      (LinearMap.inl ℤ (ULift.{u} (Fin n) → ℤ) ℤ) := by
    rw [RootPairing.corootSpan, RootPairing.corootSpan, Submodule.map_span, ← Set.range_comp]
    exact congrArg _ (congrArg _ (funext similitudeRootDatum_coroot))
  rw [h]
  exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ ⟨hz, rfl⟩, fun hy ↦ ⟨y.1, hy.1, Prod.ext rfl hy.2.symm⟩⟩

/-- **`GU_{r+1} → PU_{r+1}` is a z-extension**, in contrast to `U_{r+1} → PU_{r+1}`
(`not_isRootZExtension_signAction`). The kernel is the group of scalar matrices in `GU_{r+1}`, which is the Weil
restriction of `𝔾ₘ` from the quadratic extension: the nontrivial element of the Galois group exchanges the vectors
`((1, …, 1), 1)` and `(0, 1)`, which form a basis of the kernel. -/
theorem isRootZExtension_similitudeRootHom (r : ℕ) :
    IsRootZExtension ((similitudeRootHom (r + 1)).comp (projectiveRootHom.{u} r))
      (signAction (ProjectiveGeneralLinear.diagonalRootDatum.{u} r)) (similitudeAction (r + 1)) := by
  let f := (similitudeRootHom (r + 1)).comp (projectiveRootHom.{u} r)
  have hf (y : (ULift.{u} (Fin (r + 1)) → ℤ) × ℤ) :
      f.coweightMap y = (projectiveRootHom r).coweightMap y.1 := rfl
  -- coordinates on the kernel, for the basis `((1, …, 1), 1)`, `(0, 1)`
  let e : LinearMap.ker f.coweightMap ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun y := ![y.1.1 (.up (Fin.last r)), y.1.2 - y.1.1 (.up (Fin.last r))]
      invFun c := ⟨(fun _ ↦ c 0, c 0 + c 1), coweightMap_projectiveRootHom_eq_zero_iff.2 fun _ ↦ rfl⟩
      map_add' y z := by ext i; fin_cases i <;> simp; ring
      map_smul' c y := by ext i; fin_cases i <;> simp [mul_sub]
      left_inv y := Subtype.ext <| Prod.ext
        (funext fun i ↦ (coweightMap_projectiveRootHom_eq_zero_iff.1 (LinearMap.mem_ker.1 y.2) i).symm) (by simp)
      right_inv c := by ext i; fin_cases i <;> simp }
  refine .of_basis (fun σ y ↦ ?_) (fun y ↦ ?_) (Basis.ofEquivFun e) (fun σ t ↦ ?_) ?_
  · -- equivariance
    rcases Int.units_eq_one_or σ with rfl | rfl
    · rw [map_one, map_one, one_apply_eq_self, one_apply_eq_self]
    · rw [dualGaloisRepresentation_signAction_neg_one, dualGaloisRepresentation_similitudeAction_neg_one]
      ext i
      simp [f, hf]
  · -- surjectivity
    obtain ⟨y, rfl⟩ := coweightMap_projectiveRootHom_surjective r y
    exact ⟨(y, 0), rfl⟩
  · -- the action on the basis
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact ⟨t, by rw [map_one, one_apply_eq_self]⟩
    · refine ⟨Equiv.swap 0 1 t, ?_⟩
      have hb (t : Fin 2) : (Basis.ofEquivFun e t : (ULift.{u} (Fin (r + 1)) → ℤ) × ℤ) =
          ((fun _ ↦ (Pi.single t 1 : Fin 2 → ℤ) 0),
            (Pi.single t 1 : Fin 2 → ℤ) 0 + (Pi.single t 1 : Fin 2 → ℤ) 1) := by
        rw [Basis.coe_ofEquivFun]
        rfl
      rw [dualGaloisRepresentation_similitudeAction_neg_one, hb, hb]
      fin_cases t <;> simp
  · -- the coroots
    refine Submodule.isTorsionFree_quotient_iff.2 fun c y hc hy ↦ ?_
    have := isTorsionFree_quotient_corootSpan_generalLinear.{u} (r + 1)
    rw [mem_corootSpan_similitudeRootDatum_iff] at hy ⊢
    exact ⟨Submodule.isTorsionFree_quotient_iff.1 this _ _ hc hy.1, by simpa [hc.ne_zero] using hy.2⟩

end Functoriality
