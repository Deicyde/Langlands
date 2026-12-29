/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.BoundedWidth.SchurFunctor
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.RepresentationTheory.Rep.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Symmetric.Specht.Decomposition

/-!
# The values of additive functors on Schur functors

Let `ρ` be a representation of a group `G` on a vector space `V` over a field `k` of characteristic zero. This file
studies additive functors on representations of `G` and their values on the representations `S_μ V`. The first part of
Theorem 24.14 follows from `exists_isLeast_rectangleDegrees`.

## The setting

* The class of representations on which the functors are defined is an arbitrary `P : ObjectProperty (Rep k G)` that
  contains the tensor powers of `V` and is stable under direct summands (`P.IsStableUnderRetracts`). Then it contains
  the representations `S_μ V` (`prop_schurRep`). Nothing else is assumed, in particular not that the representations in
  `P` are completely reducible. An example is the class of the finite-dimensional algebraic representations of an
  algebraic group; see `Functoriality.Lemmas.BoundedWidth.AlgebraicRepresentations`.
* A functor to graded vector spaces is given by its parts `T j` of the degrees `j : ℤ`, which are additive functors from
  `P.FullSubcategory` to vector spaces. For a functor `F` with values in `GradedObject ℤ (ModuleCat k)` these are the
  functors `F ⋙ GradedObject.eval j`. For a functor to complexes, or to a derived category, they are its composites with
  the cohomology functors.
* The values need not be finite-dimensional. What is needed is a lower bound for the degrees in which `T` is not zero on
  a fixed tensor power of `V`. If the total dimension is finite, then only finitely many degrees occur, and
  `Set.Finite.bddBelow` gives the bound.
* `V^{⊗ 0}` is the trivial representation (`nonempty_iso_tensorPowerObj_zero`).

## Results

* `valueRep F a`: if a monoid acts on an object `X`, then it acts on `F X`. So the symmetric group `S_n` acts on the
  value of `F` at `V^{⊗ n}` (`tensorPowerPerm`).
* `schurObjEquivRange`: the value of an additive functor `F` at `S_μ V` is the image of the Young symmetrizer of `μ` on
  `F (V^{⊗ n})`. Here `F` need not be linear over `k`, because the Young symmetrizer has integral coefficients and
  because a nonzero integer is invertible on all values of `F`. In particular `F (S_μ V)` is not zero if and only if the
  Young symmetrizer is not zero on `F (V^{⊗ n})` (`nontrivial_schurObj_iff`).
* `finrank_tensorPowerObj`: the dimension of `F (V^{⊗ n})` is the sum of the products `dim [μ] * dim F (S_μ V)`, where
  `[μ]` is the Specht module of `μ`.
* `rectangleDegrees hP T r M` is the set of the degrees in which `T` is not zero at `S_μ V` for some partition `μ` with
  at most `r` rows and first row at most `M`. By `exists_isLeast_rectangleDegrees` it has a least element, and this
  occurs for a partition that is nearly a rectangle, if `V` has dimension `2 * r` and an invariant nondegenerate
  symmetric form.

## References

* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1, Theorem 24.14 (page 1118).
-/

@[expose] public section

open CategoryTheory Module TauCeti
open scoped TensorProduct

universe u w w'

namespace Functoriality

/-! ### Values of a functor on an object with a group action -/

section Values

variable {k 𝒞 G : Type*} [Field k] [Category* 𝒞] [Monoid G] {X Y : 𝒞}

/-- A monoid `G` that acts on an object `X` acts on the value `F X` of a functor `F` to vector spaces. -/
noncomputable def valueRep (F : 𝒞 ⥤ ModuleCat.{w'} k) (a : G →* End X) : Representation k G (F.obj X) where
  toFun g := (F.map (a g).asHom).hom
  map_one' := by rw [map_one, End.one_asHom, F.map_id, ModuleCat.hom_id]; rfl
  map_mul' g h := by rw [map_mul, End.mul_asHom, F.map_comp, ModuleCat.hom_comp]; rfl

/-- An element of `G` acts on the value `F X` by the value of `F` at its action on `X`. -/
theorem valueRep_apply (F : 𝒞 ⥤ ModuleCat.{w'} k) (a : G →* End X) (g : G) :
    valueRep F a g = (F.map (a g).asHom).hom := rfl

/-- If the identity of `Y` is a sum of maps that factor through objects `X i`, and an additive functor `F` is not zero
at `Y`, then `F` is not zero at one of the `X i`. -/
private theorem exists_nontrivial_obj_of_sum_comp_eq_id [Preadditive 𝒞]
    (F : 𝒞 ⥤ ModuleCat.{w'} k) [F.Additive] {Y : 𝒞} {N : ℕ} {X : Fin N → 𝒞} (a : ∀ i, Y ⟶ X i) (b : ∀ i, X i ⟶ Y)
    (h : ∑ i, a i ≫ b i = 𝟙 Y) (hY : Nontrivial (F.obj Y)) : ∃ i, Nontrivial (F.obj (X i)) := by
  by_contra! h0
  obtain ⟨y, hy⟩ := exists_ne (0 : F.obj Y)
  refine hy ?_
  have h1 := congrArg (fun f : Y ⟶ Y ↦ (F.map f).hom y) h
  simp only [F.map_sum, F.map_comp, F.map_id, ModuleCat.hom_sum, ModuleCat.hom_id, LinearMap.sum_apply,
    LinearMap.id_apply] at h1
  rw [← h1]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have := h0 i
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, Subsingleton.elim ((F.map (a i)).hom y) 0, map_zero]

variable [Preadditive 𝒞] [CharZero k] [Fintype G]

/-- **Values of an additive functor on the image of an operator.** Let the finite monoid `G` act on `X`, and let the
composition of `p : X → Y` and `i : Y → X` be the operator `∑ g, z g • g` with integers `z g`, such that `i ≫ p` is a
nonzero rational multiple `N / m` of the identity of `Y`. Then an additive functor `F` maps `i` to an injective map, and
the image of this map is the image of the operator `∑ g, z g • g` on `F X`. -/
private theorem injective_map_and_range_map_eq (F : 𝒞 ⥤ ModuleCat.{w'} k) [F.Additive] (a : G →* End X) (p : X ⟶ Y)
    (i : Y ⟶ X) (z : G → ℤ) (hpi : p ≫ i = ∑ g, z g • (a g).asHom) {m N : ℤ} (hN : N ≠ 0)
    (hip : m • (i ≫ p) = N • 𝟙 Y) {x : MonoidAlgebra k G} (hx : ∀ g, x.coeff g = z g) :
    Function.Injective (F.map i).hom ∧
      LinearMap.range (F.map i).hom = LinearMap.range ((valueRep F a).asAlgebraHom x) := by
  have h1 : (valueRep F a).asAlgebraHom x = (F.map i).hom ∘ₗ (F.map p).hom := by
    rw [← ModuleCat.hom_comp, ← F.map_comp, hpi, F.map_sum, ModuleCat.hom_sum, Representation.asAlgebraHom_eq_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [F.map_zsmul, ModuleCat.hom_zsmul, hx, Int.cast_smul_eq_zsmul, valueRep_apply]
  -- a multiple of `F p` is a left inverse of `F i`
  have h2 (y : F.obj Y) : ((N : k)⁻¹ * m) • (F.map p).hom ((F.map i).hom y) = y := by
    have := congrArg (fun f : Y ⟶ Y ↦ (F.map f).hom y) hip
    simp only [F.map_zsmul, F.map_comp, F.map_id, ModuleCat.hom_zsmul, ModuleCat.hom_comp, ModuleCat.hom_id,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [mul_smul, Int.cast_smul_eq_zsmul, this, ← Int.cast_smul_eq_zsmul k, inv_smul_smul₀ (Int.cast_ne_zero.2 hN)]
  refine ⟨Function.HasLeftInverse.injective ⟨fun x ↦ ((N : k)⁻¹ * m) • (F.map p).hom x, h2⟩, ?_⟩
  rw [h1, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun y ↦ ⟨_, (map_smul _ _ _).trans (h2 y)⟩)]

end Values

/-! ### Tensor powers and Schur functors as objects of a category of representations -/

section Objects

variable {k : Type u} [Field k] [CharZero k] {G : Type*} [Group G] {V : Type w} [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {P : ObjectProperty (Rep.{max u w} k G)} (hP : ∀ n, P (Rep.of (ρ.tensorPower n)))

/-- The tensor power `V^{⊗ n}` as an object of a full subcategory of the category of representations. -/
noncomputable abbrev tensorPowerObj (n : ℕ) : P.FullSubcategory := ⟨Rep.of (ρ.tensorPower n), hP n⟩

omit [CharZero k] in
/-- The tensor power `V^{⊗ 0}` is the trivial representation: every one-dimensional object with trivial action is
isomorphic to it. -/
theorem nonempty_iso_tensorPowerObj_zero (X : P.FullSubcategory) (hX : finrank k X.obj = 1) (h : ∀ g, X.obj.ρ g = 1) :
    Nonempty (X ≅ tensorPowerObj hP 0) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_of_finrank_eq_one hX
  let f : X.obj ≃ₗ[k] ⨂[k]^0 V := e.symm.trans (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  have hf (g : G) : f.toLinearMap ∘ₗ X.obj.ρ g = ρ.tensorPower 0 g ∘ₗ f.toLinearMap := by
    rw [h, Representation.tensorPower_zero_apply]
    rfl
  exact ⟨P.fullyFaithfulι.preimageIso (Rep.mkIso (.mk f hf))⟩

omit [CharZero k] in
/-- The identity of the symmetric group acts trivially on the tensor power. -/
private theorem tensorPowerPermMap_single_one (n : ℕ) :
    tensorPowerPermMap ρ n (MonoidAlgebra.single 1 1) = .id (ρ.tensorPower n) :=
  Representation.IntertwiningMap.ext <| by
    rw [tensorPowerPermMap_toLinearMap, Representation.asAlgebraHom_single_one, map_one]
    rfl

omit [CharZero k] in
/-- The action of a product of permutations on the tensor power. -/
private theorem tensorPowerPermMap_single_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    tensorPowerPermMap ρ n (MonoidAlgebra.single (σ * τ) 1) =
      (tensorPowerPermMap ρ n (MonoidAlgebra.single σ 1)).comp (tensorPowerPermMap ρ n (MonoidAlgebra.single τ 1)) :=
  Representation.IntertwiningMap.ext <| by
    rw [Representation.IntertwiningMap.comp_toLinearMap, tensorPowerPermMap_toLinearMap, tensorPowerPermMap_toLinearMap,
      tensorPowerPermMap_toLinearMap, Representation.asAlgebraHom_single_one, Representation.asAlgebraHom_single_one,
      Representation.asAlgebraHom_single_one, map_mul]
    rfl

/-- The symmetric group `S_n` acts on `V^{⊗ n}` by permutations of the factors. -/
noncomputable def tensorPowerPerm (n : ℕ) : Equiv.Perm (Fin n) →* End (tensorPowerObj hP n) where
  toFun σ := .of (ObjectProperty.homMk (Rep.ofHom (tensorPowerPermMap ρ n (MonoidAlgebra.single σ 1))))
  map_one' := by exact End.ext (ObjectProperty.hom_ext _ (Rep.hom_ext (tensorPowerPermMap_single_one n)))
  map_mul' σ τ := by exact End.ext (ObjectProperty.hom_ext _ (Rep.hom_ext (tensorPowerPermMap_single_mul σ τ)))

/-- The Young symmetrizer of `μ` acts on the tensor power through the Schur functor of `μ`. -/
private theorem subtype_comp_schurProj {n : ℕ} (μ : n.Partition) :
    (schurRep ρ μ).subtype.comp (schurProj ρ μ) = tensorPowerPermMap ρ n (μ.youngSymmetrizer k) := by
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)
  rw [tensorPowerPermMap_toLinearMap, ← coe_schurProj_apply ρ]
  exact congrFun (Subrepresentation.coe_subtype _) _

/-- The statement `schurProj_coe` with integral coefficients. -/
private theorem zsmul_schurProj_comp_subtype {n : ℕ} (μ : n.Partition) :
    (finrank ℚ (spechtModule (R := ℚ) μ) : ℤ) • (schurProj ρ μ).comp (schurRep ρ μ).subtype =
      (n.factorial : ℤ) • .id (schurRep ρ μ).toRepresentation := by
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)
  have hf : (finrank ℚ (spechtModule (R := ℚ) μ) : k) ≠ 0 := by exact_mod_cast (finrank_spechtModule_pos μ).ne'
  change (finrank ℚ (spechtModule (R := ℚ) μ) : ℤ) • schurProj ρ μ ((schurRep ρ μ).subtype x) = (n.factorial : ℤ) • x
  rw [Subrepresentation.coe_subtype, schurProj_coe, ← Int.cast_smul_eq_zsmul k, ← Int.cast_smul_eq_zsmul k, smul_smul,
    map_div₀, map_natCast, map_natCast, Int.cast_natCast, Int.cast_natCast, mul_div_cancel₀ _ hf]

variable [P.IsStableUnderRetracts]

include hP in
/-- The value of a Schur functor is a direct summand of a tensor power, so it belongs to every class of representations
that contains the tensor powers and is closed under direct summands. -/
theorem prop_schurRep {n : ℕ} (μ : n.Partition) : P (Rep.of (schurRep ρ μ).toRepresentation) := by
  -- the projection to the summand is the Young symmetrizer, up to a scalar
  obtain ⟨c, hc⟩ := μ.isUnit_algebraMap_factorial_div_finrank_spechtModule k
  refine P.prop_of_retract ⟨Rep.ofHom (schurRep ρ μ).subtype, Rep.ofHom ((c⁻¹.1 : k) • schurProj ρ μ), ?_⟩ (hP n)
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
  have h : c⁻¹.1 • schurProj ρ μ ((schurRep ρ μ).subtype x) = x := by
    rw [Subrepresentation.coe_subtype, schurProj_coe, ← hc, smul_smul, Units.inv_mul, one_smul]
  exact h

/-- The value `S_μ V` of a Schur functor as an object of a full subcategory of the category of representations that is
closed under direct summands. -/
noncomputable abbrev schurObj {n : ℕ} (μ : n.Partition) : P.FullSubcategory :=
  ⟨Rep.of (schurRep ρ μ).toRepresentation, prop_schurRep hP μ⟩

/-- The value of an additive functor at the inclusion of `S_μ V` into `V^{⊗ n}` is injective, and its image is the image
of the Young symmetrizer of `μ`. -/
private theorem injective_map_subtype_and_range_eq (F : P.FullSubcategory ⥤ ModuleCat.{w'} k) [F.Additive] {n : ℕ}
    (μ : n.Partition) :
    let i : schurObj hP μ ⟶ tensorPowerObj hP n := ObjectProperty.homMk (Rep.ofHom (schurRep ρ μ).subtype)
    Function.Injective (F.map i).hom ∧ LinearMap.range (F.map i).hom =
      LinearMap.range ((valueRep F (tensorPowerPerm hP n)).asAlgebraHom (μ.youngSymmetrizer k)) := by
  obtain ⟨z, hz⟩ := exists_intCast_eq_coeff_youngSymmetrizer k μ
  refine injective_map_and_range_map_eq F (tensorPowerPerm hP n) (ObjectProperty.homMk (Rep.ofHom (schurProj ρ μ))) _ z
    ?_ (m := finrank ℚ (spechtModule (R := ℚ) μ)) (N := n.factorial) (by exact_mod_cast n.factorial_ne_zero) ?_ hz
  · refine P.ι.map_injective ?_
    rw [P.ι.map_sum]
    refine (congrArg Rep.ofHom (subtype_comp_schurProj μ)).trans (Eq.trans ?_ (Rep.ofHom_sum
      (fun g ↦ z g • tensorPowerPermMap ρ n (MonoidAlgebra.single g 1)) Finset.univ))
    refine congrArg Rep.ofHom (Representation.IntertwiningMap.ext ?_)
    rw [tensorPowerPermMap_toLinearMap, Representation.asAlgebraHom_eq_sum,
      Representation.IntertwiningMap.toLinearMap_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    refine Eq.trans ?_ (congrArg (z g • ·) (tensorPowerPermMap_toLinearMap ρ n (MonoidAlgebra.single g 1))).symm
    rw [Representation.asAlgebraHom_single_one, hz]
    exact LinearMap.ext fun x ↦
      Int.cast_smul_eq_zsmul k (z g) (PiTensorProduct.reindexRepresentation k V (Fin n) g x)
  · exact ObjectProperty.hom_ext _ (Rep.hom_ext (zsmul_schurProj_comp_subtype μ))

/-- **Values of an additive functor on Schur functors.** The value of an additive functor `F` to vector spaces at
`S_μ V` is isomorphic to the image of the Young symmetrizer of `μ` on `F (V^{⊗ n})`. The isomorphism is the value of `F`
at the inclusion of `S_μ V` into `V^{⊗ n}`. -/
noncomputable def schurObjEquivRange (F : P.FullSubcategory ⥤ ModuleCat.{w'} k) [F.Additive] {n : ℕ} (μ : n.Partition) :
    F.obj (schurObj hP μ) ≃ₗ[k]
      LinearMap.range ((valueRep F (tensorPowerPerm hP n)).asAlgebraHom (μ.youngSymmetrizer k)) :=
  let i : schurObj hP μ ⟶ tensorPowerObj hP n := ObjectProperty.homMk (Rep.ofHom (schurRep ρ μ).subtype)
  (LinearEquiv.ofInjective (F.map i).hom (by exact (injective_map_subtype_and_range_eq hP F μ).1)).trans
    (LinearEquiv.ofEq _ _ (by exact (injective_map_subtype_and_range_eq hP F μ).2))

/-- An additive functor `F` to vector spaces is not zero on `S_μ V` if and only if the Young symmetrizer of `μ` is not
zero on `F (V^{⊗ n})`. -/
theorem nontrivial_schurObj_iff (F : P.FullSubcategory ⥤ ModuleCat.{w'} k) [F.Additive] {n : ℕ} (μ : n.Partition) :
    Nontrivial (F.obj (schurObj hP μ)) ↔
      (valueRep F (tensorPowerPerm hP n)).asAlgebraHom (μ.youngSymmetrizer k) ≠ 0 := by
  rw [(schurObjEquivRange hP F μ).toEquiv.nontrivial_congr, Submodule.nontrivial_iff_ne_bot, Ne, LinearMap.range_eq_bot]

/-- **The dimension of the value at a tensor power.** If the value of an additive functor `F` at `V^{⊗ n}` has finite
dimension, then this dimension is the sum of the products `dim [μ] * dim F (S_μ V)` over the partitions `μ` of `n`. Here
`[μ]` is the Specht module of `μ`. -/
theorem finrank_tensorPowerObj (F : P.FullSubcategory ⥤ ModuleCat.{w'} k) [F.Additive] (n : ℕ)
    [FiniteDimensional k (F.obj (tensorPowerObj hP n))] : finrank k (F.obj (tensorPowerObj hP n)) =
      ∑ μ : n.Partition, finrank k (spechtModule (R := k) μ) * finrank k (F.obj (schurObj hP μ)) := by
  rw [(valueRep F (tensorPowerPerm hP n)).finrank_eq_sum_finrank_spechtModule_mul_finrank_range]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [(schurObjEquivRange hP F μ).finrank_eq, finrank_spechtModule, finrank_spechtModule]

/-- If the value of an additive functor `F` at `V^{⊗ n}` has finite dimension, then `dim [μ] * dim F (S_μ V)` is at most
this dimension, because it is one of the summands in `finrank_tensorPowerObj`.

Used for Theorems 25.4 and 28.10. -/
theorem finrank_spechtModule_mul_finrank_schurObj_le (F : P.FullSubcategory ⥤ ModuleCat.{w'} k) [F.Additive] {n : ℕ}
    (μ : n.Partition) [FiniteDimensional k (F.obj (tensorPowerObj hP n))] :
    finrank k (spechtModule (R := k) μ) * finrank k (F.obj (schurObj hP μ)) ≤
      finrank k (F.obj (tensorPowerObj hP n)) := by
  rw [finrank_tensorPowerObj]
  exact Finset.single_le_sum (f := fun μ : n.Partition ↦
    finrank k (spechtModule (R := k) μ) * finrank k (F.obj (schurObj hP μ))) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ μ)

end Objects

/-! ### The least degree in a rectangle -/

section LeastDegree

variable {k : Type u} [Field k] [CharZero k] {G : Type*} [Group G] {V : Type w} [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {P : ObjectProperty (Rep.{max u w} k G)} (hP : ∀ n, P (Rep.of (ρ.tensorPower n)))
  [P.IsStableUnderRetracts] (T : ℤ → P.FullSubcategory ⥤ ModuleCat.{w'} k)

/-- The degrees `j` for which there is a partition `μ` with at most `r` rows and first row at most `M` such that the
part of degree `j` of `T (S_μ V)` is not zero. -/
def rectangleDegrees (r M : ℕ) : Set ℤ :=
  {j | ∃ (n : ℕ) (μ : n.Partition), μ.parts.card ≤ r ∧ (YoungDiagram.ofPartition μ).rowLen 0 ≤ M ∧
    Nontrivial ((T j).obj (schurObj hP μ))}

variable {T} [∀ j, (T j).Additive]

/-- If `T (V^{⊗ 0})` is not zero, then the empty partition contributes to `rectangleDegrees`. -/
private theorem rectangleDegrees_nonempty (h0 : ∃ j, Nontrivial ((T j).obj (tensorPowerObj hP 0))) (r M : ℕ) :
    (rectangleDegrees hP T r M).Nonempty := by
  obtain ⟨j, hj⟩ := h0
  let μ : Nat.Partition 0 := default
  refine ⟨j, 0, μ, ?_, ?_, ?_⟩
  · simp [μ]
  · exact ((YoungDiagram.rowLen_le_card _ 0).trans_eq (YoungDiagram.card_ofPartition μ)).trans (Nat.zero_le M)
  · rw [nontrivial_schurObj_iff]
    have : μ.youngSymmetrizer k = 1 := MonoidAlgebra.coeff_injective <| Finsupp.ext fun σ ↦ by
      rw [Subsingleton.elim σ 1, Nat.Partition.youngSymmetrizer_coeff_one, MonoidAlgebra.coeff_one_one]
    rw [this, map_one]
    exact one_ne_zero

/-- If the values of `T` on every tensor power are bounded below, then `rectangleDegrees` is bounded below. -/
private theorem rectangleDegrees_bddBelow (hb : ∀ n, BddBelow {j | Nontrivial ((T j).obj (tensorPowerObj hP n))})
    (r M : ℕ) : BddBelow (rectangleDegrees hP T r M) := by
  choose a ha using hb
  -- a partition in the rectangle has size at most `r * M`
  obtain ⟨c, hc⟩ := ((Finset.range (r * M + 1)).image a).finite_toSet.bddBelow
  refine ⟨c, fun j ⟨n, μ, hr, hM, hj⟩ ↦ ?_⟩
  have hn : n ≤ r * M := by
    calc n = ∑ i ∈ Finset.range r, (YoungDiagram.ofPartition μ).rowLen i := by
          rw [← YoungDiagram.card_eq_sum_range_rowLen _ (by rwa [YoungDiagram.colLen_zero_ofPartition]),
            YoungDiagram.card_ofPartition]
      _ ≤ ∑ _i ∈ Finset.range r, M :=
          Finset.sum_le_sum fun i _ ↦ ((YoungDiagram.ofPartition μ).rowLen_anti 0 i (Nat.zero_le i)).trans hM
      _ = r * M := by simp
  refine (hc (Finset.mem_coe.2 (Finset.mem_image_of_mem a (Finset.mem_range.2 (by lia))))).trans (ha n ?_)
  -- the Young symmetrizer is not zero on the value at the tensor power, so this value is not zero
  rw [nontrivial_schurObj_iff] at hj
  obtain ⟨x, hx⟩ := not_forall.1 (mt LinearMap.ext hj)
  exact ⟨_, _, hx⟩

/-- **The least degree occurs for a nearly rectangular partition.** Let `V` be a representation of dimension `2 * r`
with an invariant nondegenerate symmetric form, and let `T` be a family of additive functors to vector spaces, defined
on a class of representations that contains the tensor powers of `V` and is closed under direct summands. Suppose that
the degrees in which `T` is not zero on a fixed tensor power are bounded below, and that `T` is not zero on `V^{⊗ 0}`,
the trivial representation. For every `M` there is a least degree `b` in which `T (S_μ V)` is not zero for some
partition `μ` with at most `r` rows and first row at most `M`, and it occurs for a partition `μ` whose rows satisfy
`M - i ≤ μ_i ≤ M` for `1 ≤ i ≤ r`.

Used for Theorem 24.14. -/
theorem exists_isLeast_rectangleDegrees [IsAlgClosed k] [FiniteDimensional k V] {β : LinearMap.BilinForm k V}
    (hβ : TauCeti.Representation.IsInvariantForm ρ β) (hs : β.IsSymm) (hn : β.Nondegenerate) {r : ℕ}
    (hV : finrank k V = 2 * r) (h0 : ∃ j, Nontrivial ((T j).obj (tensorPowerObj hP 0)))
    (hb : ∀ n, BddBelow {j | Nontrivial ((T j).obj (tensorPowerObj hP n))}) (M : ℕ) :
    ∃ b, IsLeast (rectangleDegrees hP T r M) b ∧
      ∃ (n : ℕ) (μ : n.Partition), IsNearRectangle r M μ ∧ Nontrivial ((T b).obj (schurObj hP μ)) := by
  obtain ⟨b, hb⟩ : ∃ b, IsLeast (rectangleDegrees hP T r M) b := by
    obtain ⟨c, hc⟩ := rectangleDegrees_bddBelow hP hb r M
    obtain ⟨b, hb, hb'⟩ := Int.exists_least_of_bdd ⟨c, fun _ h ↦ hc h⟩ (rectangleDegrees_nonempty hP h0 r M)
    exact ⟨b, hb, fun _ h ↦ hb' _ h⟩
  refine ⟨b, hb, ?_⟩
  obtain ⟨n, μ, hr, hM, hμ⟩ := hb.1
  obtain ⟨N, e, ν, a, c, hν, h⟩ := exists_sum_comp_eq_id_schurRep hβ hs hn hV hr hM
  obtain ⟨i, hi⟩ := exists_nontrivial_obj_of_sum_comp_eq_id (T b)
    (Y := schurObj hP μ) (X := fun i ↦ schurObj hP (ν i))
    (fun i ↦ ObjectProperty.homMk (Rep.ofHom (a i))) (fun i ↦ ObjectProperty.homMk (Rep.ofHom (c i))) (by
      refine P.ι.map_injective ?_
      rw [P.ι.map_sum]
      exact (Rep.ofHom_sum (fun i ↦ (c i).comp (a i)) Finset.univ).symm.trans (congrArg Rep.ofHom h)) hμ
  exact ⟨e i, ν i, hν i, hi⟩

end LeastDegree

end Functoriality
