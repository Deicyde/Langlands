/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.BoundedWidth.NearRectangle
public import Functoriality.Lemmas.BoundedWidth.SpechtConstituents
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Decomposition
public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.Tensor.PermRange
import Functoriality.Lemmas.BoundedWidth.ExtensionOfScalars
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Intertwiner

/-!
# Schur functors of an orthogonal representation

Let `ρ` be a representation of a group `G` on a vector space `V` over a field `k` of characteristic zero, and let `μ` be
a partition of `d`.

* `schurRep ρ μ` is the representation `S_μ V` of `G`: the image of the Young symmetrizer of `μ` on `V^{⊗ d}`.
* `schurRepEquivHom` identifies it with the multiplicity space `Hom_{S_d}([μ], V^{⊗ d})` of the Specht module `[μ]`,
  compatibly with `G` (`schurRepEquivHom_apply_of_forall_eq`).
* `schurProj` is the Young symmetrizer as a map from `V^{⊗ d}` onto `S_μ V`. The composite `S_μ V → V^{⊗ d} → S_μ V` of
  the inclusion and this map is the multiplication by `d! / dim [μ]` (`schurProj_coe`), so `S_μ V` is a direct summand
  of `V^{⊗ d}`.
* `schurRepEquivWeylRep`: in coordinates, `S_μ V` is the restriction of the Weyl module of `μ`.

The main result is `exists_sum_comp_eq_id_schurRep`. Let `V` have dimension `2 * r` and an invariant nondegenerate
symmetric form, over an algebraically closed field `k` of characteristic zero. If `μ` has at most `r` parts and first
part at most `M`, then `S_μ V` is a direct summand of a finite direct sum of representations `S_ν V` for partitions `ν`
that are nearly rectangles with `r` rows of length `M`.

The image of the Young symmetrizer is chosen as the definition, and not the space of homomorphisms, because it is a
subrepresentation of the tensor power. So it lies in every class of representations that contains the tensor powers of
`V` and is stable under direct summands, and an additive functor on such a class can be computed on it from the action
of the symmetric group on its value at `V^{⊗ d}`; see `Functoriality.Lemmas.BoundedWidth.FunctorValues`.

In the main result `G` is an arbitrary group, and `k` lies in an arbitrary universe. The proof takes the maps for the
group of all isometries of the split form over an algebraic closure of the rational numbers, from
`Functoriality.Lemmas.BoundedWidth.NearRectangle`, and extends the scalars to `k` with the results of
`Functoriality.Lemmas.BoundedWidth.ExtensionOfScalars`.

## References

* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1, Theorem 24.14 (page 1118).
-/

@[expose] public section

open Matrix Module TauCeti
open TauCeti.AntidiagonalSpecialOrthogonal
open TauCeti.Representation (IsInvariantForm)
open scoped TensorProduct

namespace Functoriality

/-! ### The definition -/

section Definition

variable {k G V : Type*} [Field k] [CharZero k] [Monoid G] [AddCommGroup V] [Module k V] {d : ℕ}

/-- The **Schur functor** of a partition `μ` of `d`, applied to a representation `ρ` of `G` on `V`: the image of the
Young symmetrizer of `μ` on `V^{⊗ d}`, a subrepresentation of the tensor power. -/
noncomputable abbrev schurRep (ρ : Representation k G V) (μ : d.Partition) : Subrepresentation (ρ.tensorPower d) :=
  tensorPowerRange ρ d (μ.youngSymmetrizer k)

/-- **The Schur functor as a multiplicity space.** The value of the Schur functor of `μ` on `ρ` is the space of the maps
from the Specht module of `μ` to `V^{⊗ d}` that commute with the symmetric group. -/
noncomputable def schurRepEquivHom (ρ : Representation k G V) (μ : d.Partition) :
    (spechtRep k μ).IntertwiningMap (PiTensorProduct.reindexRepresentation k V (Fin d)) ≃ₗ[k]
      (schurRep ρ μ).toSubmodule :=
  (spechtModuleHomEquiv _ μ).trans (LinearEquiv.ofEq _ _ (tensorPowerRange_toSubmodule ρ d _).symm)

/-- The isomorphism `schurRepEquivHom` commutes with `G`, which acts on the maps from the Specht module to `V^{⊗ d}` by
its action on `V^{⊗ d}`. -/
theorem schurRepEquivHom_apply_of_forall_eq (ρ : Representation k G V) (μ : d.Partition) (g : G)
    {f f' : (spechtRep k μ).IntertwiningMap (PiTensorProduct.reindexRepresentation k V (Fin d))}
    (h : ∀ x, f' x = ρ.tensorPower d g (f x)) :
    schurRepEquivHom ρ μ f' = (schurRep ρ μ).toRepresentation g (schurRepEquivHom ρ μ f) :=
  Subtype.ext <| (coe_spechtModuleHomEquiv_apply _ f').trans <| (h _).trans <|
    congrArg (ρ.tensorPower d g) (coe_spechtModuleHomEquiv_apply _ f).symm

/-- The values of the Young symmetrizer lie in `S_μ V`. -/
private theorem tensorPowerPermMap_mem (ρ : Representation k G V) (μ : d.Partition) (x : ⨂[k]^d V) :
    tensorPowerPermMap ρ d (μ.youngSymmetrizer k) x ∈ (schurRep ρ μ).toSubmodule := by
  rw [tensorPowerRange_toSubmodule, ← tensorPowerPermMap_toLinearMap ρ]
  exact ⟨x, rfl⟩

/-- The Young symmetrizer of `μ`, as a map from the tensor power `V^{⊗ d}` onto `S_μ V`. -/
noncomputable def schurProj (ρ : Representation k G V) (μ : d.Partition) :
    (ρ.tensorPower d).IntertwiningMap (schurRep ρ μ).toRepresentation :=
  (tensorPowerPermMap ρ d (μ.youngSymmetrizer k)).codRestrict (schurRep ρ μ) (by exact tensorPowerPermMap_mem ρ μ)

/-- The composition of `schurProj` and the inclusion of `S_μ V` into the tensor power is the Young symmetrizer. -/
theorem coe_schurProj_apply (ρ : Representation k G V) (μ : d.Partition) (x : ⨂[k]^d V) :
    (schurProj ρ μ x : ⨂[k]^d V) =
      (PiTensorProduct.reindexRepresentation k V (Fin d)).asAlgebraHom (μ.youngSymmetrizer k) x :=
  (Representation.IntertwiningMap.codRestrict_apply_coe _ _ _ x).trans <|
    LinearMap.congr_fun (tensorPowerPermMap_toLinearMap ρ d (μ.youngSymmetrizer k)) x

/-- The map from the tensor power to `S_μ V` is surjective. -/
theorem schurProj_surjective (ρ : Representation k G V) (μ : d.Partition) : Function.Surjective (schurProj ρ μ) := by
  intro x
  obtain ⟨y, hy⟩ := (tensorPowerRange_toSubmodule ρ d (μ.youngSymmetrizer k)).le x.2
  exact ⟨y, Subtype.ext ((coe_schurProj_apply ρ μ y).trans hy)⟩

/-- On `S_μ V` the Young symmetrizer is the multiplication by `d! / dim [μ]`. -/
theorem schurProj_coe (ρ : Representation k G V) (μ : d.Partition) (x : (schurRep ρ μ).toSubmodule) :
    schurProj ρ μ (x : ⨂[k]^d V) =
      algebraMap ℚ k (d.factorial / finrank ℚ (spechtModule (R := ℚ) μ)) • x := by
  obtain ⟨y, rfl⟩ := schurProj_surjective ρ μ x
  refine Subtype.ext ?_
  have h := LinearMap.congr_fun (congrArg (PiTensorProduct.reindexRepresentation k V (Fin d)).asAlgebraHom
    (μ.youngSymmetrizer_mul_self k)) y
  rw [map_mul, map_smul] at h
  rw [Submodule.coe_smul, coe_schurProj_apply, coe_schurProj_apply]
  exact h

end Definition

/-! ### Coordinates -/

section Coordinates

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {d n : ℕ}

/-- An isomorphism `V ≃ W` is compatible with the actions of the group algebra on `V^{⊗ d}` and on `W^{⊗ d}`. -/
private theorem congr_comp_asAlgebraHom (e : V ≃ₗ[k] W) (a : MonoidAlgebra k (Equiv.Perm (Fin d))) :
    (PiTensorProduct.congr (R := k) fun _ : Fin d ↦ e : (⨂[k]^d V) →ₗ[k] ⨂[k]^d W) ∘ₗ
        (PiTensorProduct.reindexRepresentation k V (Fin d)).asAlgebraHom a =
      (PiTensorProduct.reindexRepresentation k W (Fin d)).asAlgebraHom a ∘ₗ
        (PiTensorProduct.congr (R := k) fun _ : Fin d ↦ e : (⨂[k]^d V) →ₗ[k] ⨂[k]^d W) := by
  induction a using MonoidAlgebra.induction_on with
  | of σ =>
    rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
    ext v
    simp [PiTensorProduct.reindexRepresentation_apply]
  | add a b ha hb => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
  | smul c a ha => rw [map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, ha]

/-- An isomorphism `V ≃ W` maps the image of an element of the group algebra on `V^{⊗ d}` to its image on `W^{⊗ d}`. -/
private theorem map_congr_range (e : V ≃ₗ[k] W) (a : MonoidAlgebra k (Equiv.Perm (Fin d))) :
    (LinearMap.range ((PiTensorProduct.reindexRepresentation k V (Fin d)).asAlgebraHom a)).map
        (PiTensorProduct.congr (R := k) fun _ : Fin d ↦ e : (⨂[k]^d V) →ₗ[k] ⨂[k]^d W) =
      LinearMap.range ((PiTensorProduct.reindexRepresentation k W (Fin d)).asAlgebraHom a) := by
  rw [← LinearMap.range_comp, congr_comp_asAlgebraHom,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- If `e` carries the action of `ρ` to the matrices `φ g`, then `e^{⊗ d}` carries the tensor power of `ρ` to the tensor
powers of these matrices. -/
private theorem congr_tensorPower (ρ : Representation k G V) (e : V ≃ₗ[k] (Fin n → k)) (g : G) (h : GL (Fin n) k)
    (hg : ∀ v, e (ρ g v) = h.1 *ᵥ e v) (x : ⨂[k]^d V) :
    PiTensorProduct.congr (R := k) (fun _ : Fin d ↦ e) (ρ.tensorPower d g x) =
      tensorPowerRep k n d h (PiTensorProduct.congr (R := k) (fun _ : Fin d ↦ e) x) := by
  have : (PiTensorProduct.congr (R := k) fun _ : Fin d ↦ e : (⨂[k]^d V) →ₗ[k] ⨂[k]^d (Fin n → k)) ∘ₗ
      ρ.tensorPower d g = tensorPowerRep k n d h ∘ₗ
        (PiTensorProduct.congr (R := k) fun _ : Fin d ↦ e : (⨂[k]^d V) →ₗ[k] ⨂[k]^d (Fin n → k)) := by
    ext v
    simp [Representation.tensorPower_apply, hg]
  exact LinearMap.congr_fun this x

variable [CharZero k]

/-- The case of the Young symmetrizer in `map_congr_range`. -/
private theorem map_congr_schurRep (ρ : Representation k G V) (e : V ≃ₗ[k] (Fin n → k)) (μ : d.Partition) :
    (schurRep ρ μ).toSubmodule.map
        (PiTensorProduct.congr (R := k) fun _ : Fin d ↦ e : (⨂[k]^d V) →ₗ[k] ⨂[k]^d (Fin n → k)) =
      LinearMap.range ((permTensorAction k n d).asAlgebraHom (μ.youngSymmetrizer k)) := by
  rw [tensorPowerRange_toSubmodule, map_congr_range, permTensorAction_def]

/-- The isomorphism of a Weyl module with the image of the Young symmetrizer commutes with the general linear group. -/
private theorem weylRepOfShapeEquivRange_symm_apply (μ : d.Partition) (h : GL (Fin n) k)
    (y : LinearMap.range ((permTensorAction k n d).asAlgebraHom (μ.youngSymmetrizer k))) :
    (weylRepOfShapeEquivRange k n d μ).symm ((tensorPowerRep k n d).subrepresentation _
        (range_asAlgebraHom_permTensorAction_le_comap k n d _) h y) =
      weylRepOfShape k n (.ofPartition μ) h ((weylRepOfShapeEquivRange k n d μ).symm y) :=
  LinearMap.congr_fun ((weylRepOfShapeEquivRange k n d μ).symm.isIntertwining' h) y

/-- **The Schur functor in coordinates.** Let `e : V ≃ kⁿ` be an isomorphism that carries `ρ` to the action of matrices
`φ g`. Then the Schur functor of `μ` on `ρ` is the restriction along `φ` of the Weyl module of `μ`. -/
noncomputable def schurRepEquivWeylRep {G : Type*} [Group G] (ρ : Representation k G V) (e : V ≃ₗ[k] (Fin n → k))
    (φ : G →* GL (Fin n) k) (h : ∀ g v, e (ρ g v) = (φ g).1 *ᵥ e v) (μ : d.Partition) :
    (schurRep ρ μ).toRepresentation.Equiv ((weylRepOfShape k n (.ofPartition μ)).comp φ) :=
  .mk ((((PiTensorProduct.congr (R := k) fun _ : Fin d ↦ e).submoduleMap _).trans
      (LinearEquiv.ofEq _ _ (by exact map_congr_schurRep ρ e μ))).trans
        (weylRepOfShapeEquivRange k n d μ).symm.toLinearEquiv) fun g ↦ LinearMap.ext fun x ↦ by
    refine Eq.trans ?_ (weylRepOfShapeEquivRange_symm_apply μ (φ g) _)
    refine congrArg (weylRepOfShapeEquivRange k n d μ).symm (Subtype.ext ?_)
    exact congr_tensorPower ρ e g (φ g) (h g) x.1

end Coordinates

/-! ### Orthogonal representations -/

section Orthogonal

variable {k G V : Type*} [Field k] [IsAlgClosed k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {β : LinearMap.BilinForm k V}

/-- **Hyperbolic bases.** Over an algebraically closed field of characteristic different from two, every nondegenerate
symmetric form is isomorphic to the split form `∑ l, x l * y l.rev`. -/
private theorem exists_linearEquiv_formMatrix (h2 : (2 : k) ≠ 0) (hs : β.IsSymm) (hn : β.Nondegenerate) {n : ℕ}
    (hV : finrank k V = n) :
    ∃ e : V ≃ₗ[k] (Fin n → k), ∀ x y, e x ⬝ᵥ formMatrix k n *ᵥ e y = β x y := by
  -- the theorem on isometries that intertwine families of endomorphisms, for the empty family
  obtain ⟨h, -⟩ := LinearMap.BilinForm.exists_isometryEquiv_of_intertwine h2 hn
    (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (isUnit_det_formMatrix (l := n)).ne_zero) (ε := 1)
    (fun x y ↦ by rw [one_mul, hs.eq])
    (fun x y ↦ by rw [one_mul, (isSymm_toBilin'_iff_isSymm.2 (transpose_formMatrix k n)).eq])
    (X := fun i : Empty ↦ i.elim) (X' := fun i ↦ i.elim) (Y := fun i ↦ i.elim) (Y' := fun i ↦ i.elim)
    (fun i ↦ i.elim) (fun i ↦ i.elim) (LinearEquiv.ofFinrankEq V (Fin n → k) (by rw [hV, finrank_fin_fun]))
    (fun i ↦ i.elim) (fun i ↦ i.elim)
  exact ⟨h.toLinearEquiv, fun x y ↦ (toBilin'_apply' _ _ _).symm.trans (h.map_app' x y)⟩

omit [IsAlgClosed k] [FiniteDimensional k V] in
/-- In coordinates in which an invariant form becomes the split form, the group acts by matrices that preserve the split
form. -/
private theorem exists_hom_mem_pointsSubgroup {ρ : Representation k G V} (hβ : IsInvariantForm ρ β) {n : ℕ}
    {e : V ≃ₗ[k] (Fin n → k)} (he : ∀ x y, e x ⬝ᵥ formMatrix k n *ᵥ e y = β x y) :
    ∃ φ : G →* GL (Fin n) k, (∀ g v, e (ρ g v) = (φ g).1 *ᵥ e v) ∧
      ∀ g, φ g ∈ ConstantForm.pointsSubgroup (formMatrix k n) := by
  let φ : G →* GL (Fin n) k :=
    ((LinearMap.toMatrixAlgEquiv (Basis.ofEquivFun e)).toAlgHom.toMonoidHom.comp ρ).toHomUnits
  have hφ (g : G) (v : V) : e (ρ g v) = (φ g).1 *ᵥ e v :=
    (LinearMap.toMatrix_mulVec_repr (Basis.ofEquivFun e) (Basis.ofEquivFun e) (ρ g) v).symm
  refine ⟨φ, hφ, fun g ↦ ?_⟩
  -- compare the values of both forms on the standard basis
  have h (x y : Fin n → k) : x ⬝ᵥ ((φ g).1ᵀ * formMatrix k n * (φ g).1) *ᵥ y = x ⬝ᵥ formMatrix k n *ᵥ y := by
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [he, ← hβ.apply g, ← he, hφ, hφ]
    simp only [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, Matrix.mul_assoc]
  rw [ConstantForm.mem_pointsSubgroup_iff, mul_formMatrix_mul_transpose_eq_iff,
    ← transpose_mul_formMatrix_mul_eq_iff]
  exact Matrix.ext fun i j ↦ by simpa using h (Pi.single i 1) (Pi.single j 1)

end Orthogonal

/-! ### Factorization through nearly rectangular partitions -/

section Factorization

/-- The factorization of the identity of a Schur functor through nearly rectangular partitions, in the case that the
coefficient field lies in the lowest universe and that `V` has coordinates in which the group acts by isometries of the
split form. -/
private theorem exists_sum_comp_eq_id_schurRep_of_type {k : Type} [Field k] [CharZero k] {G V : Type*} [Group G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} {r M d : ℕ} (e : V ≃ₗ[k] (Fin (2 * r) → k))
    (φ : G →* GL (Fin (2 * r)) k) (hφ : ∀ g v, e (ρ g v) = (φ g).1 *ᵥ e v)
    (hiso : ∀ g, φ g ∈ ConstantForm.pointsSubgroup (formMatrix k (2 * r))) {μ : d.Partition}
    (hμ : μ.parts.card ≤ r) (hM : (YoungDiagram.ofPartition μ).rowLen 0 ≤ M) :
    ∃ (N : ℕ) (e : Fin N → ℕ) (ν : ∀ i, (e i).Partition)
      (a : ∀ i, (schurRep ρ μ).toRepresentation.IntertwiningMap (schurRep ρ (ν i)).toRepresentation)
      (b : ∀ i, (schurRep ρ (ν i)).toRepresentation.IntertwiningMap (schurRep ρ μ).toRepresentation),
      (∀ i, IsNearRectangle r M (ν i)) ∧ ∑ i, (b i).comp (a i) = .id _ := by
  obtain ⟨N, l, ν, a, b, hν, ha, hb, hab⟩ := exists_sum_comp_eq_id_weylRep k hμ hM
  let E {d : ℕ} (κ : d.Partition) := schurRepEquivWeylRep ρ e φ hφ κ
  -- a map between Weyl modules that commutes with the isometries commutes with the group in the old coordinates
  have key {d d' : ℕ} (κ : d.Partition) (κ' : d'.Partition) (f : WeylMod k (2 * r) κ →ₗ[k] WeylMod k (2 * r) κ')
      (hf : ∀ g ∈ ConstantForm.pointsSubgroup (formMatrix k (2 * r)), ∀ x,
        f (weylRep k (2 * r) κ g x) = weylRep k (2 * r) κ' g (f x)) (g : G) :
      ((E κ').symm.toLinearMap ∘ₗ f ∘ₗ (E κ).toLinearMap) ∘ₗ (schurRep ρ κ).toRepresentation g =
        (schurRep ρ κ').toRepresentation g ∘ₗ (E κ').symm.toLinearMap ∘ₗ f ∘ₗ (E κ).toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    have h1 := LinearMap.congr_fun ((E κ).isIntertwining' g) x
    have h2 := LinearMap.congr_fun ((E κ').symm.isIntertwining' g) (f (E κ x))
    exact (congrArg (fun y ↦ (E κ').symm (f y)) h1).trans ((congrArg (E κ').symm (hf _ (hiso g) _)).trans h2)
  refine ⟨N, l, ν, fun i ↦ ⟨(E (ν i)).symm.toLinearMap ∘ₗ a i ∘ₗ (E μ).toLinearMap, key μ (ν i) (a i) (ha i)⟩,
    fun i ↦ ⟨(E μ).symm.toLinearMap ∘ₗ b i ∘ₗ (E (ν i)).toLinearMap, key (ν i) μ (b i) (hb i)⟩, hν, ?_⟩
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)
  have h (i : Fin N) (y : WeylMod k (2 * r) (ν i)) : E (ν i) ((E (ν i)).symm y) = y :=
    Representation.Equiv.apply_symm_apply _ y
  calc _ = ∑ i, (E μ).symm (b i (E (ν i) ((E (ν i)).symm (a i (E μ x))))) := by
        rw [Representation.IntertwiningMap.toLinearMap_sum, LinearMap.sum_apply]
        rfl
    _ = (E μ).symm ((∑ i, b i ∘ₗ a i) (E μ x)) := by
        rw [LinearMap.sum_apply, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [h i, LinearMap.comp_apply]
    _ = x := by
        rw [hab]
        exact (E μ).symm_apply_apply x

/-- The factorization of the identity of a Schur functor, written in terms of maps between tensor powers and Young
symmetrizers. The coefficient field lies in the lowest universe. -/
private theorem exists_sum_youngSymmetrizer_eq (k : Type) [Field k] [CharZero k] {r M d : ℕ}
    {μ : d.Partition} (hμ : μ.parts.card ≤ r) (hM : (YoungDiagram.ofPartition μ).rowLen 0 ≤ M) :
    ∃ (N : ℕ) (e : Fin N → ℕ) (ν : ∀ i, (e i).Partition)
      (A : ∀ i, (⨂[k]^d (Fin (2 * r) → k)) →ₗ[k] ⨂[k]^(e i) (Fin (2 * r) → k))
      (B : ∀ i, (⨂[k]^(e i) (Fin (2 * r) → k)) →ₗ[k] ⨂[k]^d (Fin (2 * r) → k)),
      (∀ i, IsNearRectangle r M (ν i)) ∧
      (∀ i, ∀ g ∈ ConstantForm.pointsSubgroup (formMatrix k (2 * r)),
        A i ∘ₗ tensorPowerRep k (2 * r) d g = tensorPowerRep k (2 * r) (e i) g ∘ₗ A i) ∧
      (∀ i, ∀ g ∈ ConstantForm.pointsSubgroup (formMatrix k (2 * r)),
        B i ∘ₗ tensorPowerRep k (2 * r) (e i) g = tensorPowerRep k (2 * r) d g ∘ₗ B i) ∧
      ∑ i, (permTensorAction k (2 * r) d).asAlgebraHom (μ.youngSymmetrizer k) ∘ₗ B i ∘ₗ
        (permTensorAction k (2 * r) (e i)).asAlgebraHom ((ν i).youngSymmetrizer k) ∘ₗ A i ∘ₗ
          (permTensorAction k (2 * r) d).asAlgebraHom (μ.youngSymmetrizer k) =
        (permTensorAction k (2 * r) d).asAlgebraHom (μ.youngSymmetrizer k) := by
  let O := ConstantForm.pointsSubgroup (formMatrix k (2 * r))
  let ρ : Representation k O (Fin (2 * r) → k) := (stdRep k (2 * r)).comp O.subtype
  obtain ⟨N, e, ν, a, b, hν, hab⟩ := exists_sum_comp_eq_id_schurRep_of_type (ρ := ρ) (.refl k _) O.subtype
    (fun g v ↦ LinearMap.congr_fun (stdRep_apply k (2 * r) g.1) v) (fun g ↦ g.2) hμ hM
  replace hab (y) : ∑ i, b i (a i y) = y := by
    have h := LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap hab) y
    rwa [Representation.IntertwiningMap.toLinearMap_sum, LinearMap.sum_apply] at h
  -- the scalars by which the Young symmetrizers act on their images
  let m {d : ℕ} (κ : d.Partition) : k := algebraMap ℚ k (d.factorial / finrank ℚ (spechtModule (R := ℚ) κ))
  have hm {d : ℕ} (κ : d.Partition) : m κ ≠ 0 := (κ.isUnit_algebraMap_factorial_div_finrank_spechtModule k).ne_zero
  have hc {d : ℕ} (κ : d.Partition) (x : ⨂[k]^d (Fin (2 * r) → k)) :
      (permTensorAction k (2 * r) d).asAlgebraHom (κ.youngSymmetrizer k) x =
        (schurProj ρ κ x : ⨂[k]^d (Fin (2 * r) → k)) := by
    rw [permTensorAction_def, coe_schurProj_apply]
  have hρ {d : ℕ} (g : O) : tensorPowerRep k (2 * r) d g.1 = ρ.tensorPower d g := by
    rw [Representation.tensorPower_apply, Representation.tensorPower_apply]
    rfl
  let A (i : Fin N) : (ρ.tensorPower d).IntertwiningMap (ρ.tensorPower (e i)) :=
    (m μ * m (ν i) * m (ν i) * m μ)⁻¹ • ((schurRep ρ (ν i)).subtype.comp (a i)).comp (schurProj ρ μ)
  let B (i : Fin N) : (ρ.tensorPower (e i)).IntertwiningMap (ρ.tensorPower d) :=
    ((schurRep ρ μ).subtype.comp (b i)).comp (schurProj ρ (ν i))
  refine ⟨N, e, ν, fun i ↦ (A i).toLinearMap, fun i ↦ (B i).toLinearMap, hν, fun i g hg ↦ ?_, fun i g hg ↦ ?_, ?_⟩
  · rw [hρ ⟨g, hg⟩, hρ ⟨g, hg⟩]
    exact (A i).isIntertwining' ⟨g, hg⟩
  · rw [hρ ⟨g, hg⟩, hρ ⟨g, hg⟩]
    exact (B i).isIntertwining' ⟨g, hg⟩
  refine LinearMap.ext fun x ↦ ?_
  have hA (i : Fin N) (y) : A i y = (m μ * m (ν i) * m (ν i) * m μ)⁻¹ • (a i (schurProj ρ μ y)).1 :=
    congrArg _ (congrFun (Subrepresentation.coe_subtype _) _)
  have hB (i : Fin N) (y) : B i y = (b i (schurProj ρ (ν i) y)).1 := congrFun (Subrepresentation.coe_subtype _) _
  have h (i : Fin N) : schurProj ρ μ (B i (schurProj ρ (ν i) (A i (schurProj ρ μ x).1)).1) =
      b i (a i (schurProj ρ μ x)) := by
    simp only [hA, hB, schurProj_coe, map_smul, smul_smul]
    convert one_smul k _
    have h1 := hm μ
    have h2 := hm (ν i)
    simp only [m] at h1 h2 ⊢
    field_simp
  calc _ = ∑ i, (schurProj ρ μ (B i (schurProj ρ (ν i) (A i (schurProj ρ μ x).1)).1)).1 := by
        rw [LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [LinearMap.comp_apply, hc]; rfl
    _ = (∑ i, b i (a i (schurProj ρ μ x))).1 := by rw [Submodule.coe_sum, Finset.sum_congr rfl fun i _ ↦ by rw [h i]]
    _ = _ := by rw [hab, hc]

/-- **Factorization of Schur functors through nearly rectangular partitions.** Let `ρ` be a representation of a group on
a space `V` of dimension `2 * r` with an invariant nondegenerate symmetric form, over an algebraically closed field of
characteristic zero. Let `μ` be a partition with at most `r` rows and with first row at most `M`. Then the identity of
`S_μ V` is a finite sum of compositions `S_μ V → S_ν V → S_μ V` of maps of representations, for partitions `ν` with
`M - i ≤ ν_i ≤ M` for `i = 1, …, r`. So `S_μ V` is a direct summand of a finite direct sum of such `S_ν V`, and an
additive functor that is not zero on `S_μ V` is not zero on one of the `S_ν V`. -/
theorem exists_sum_comp_eq_id_schurRep {k G V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k G V} {β : LinearMap.BilinForm k V}
    (hβ : IsInvariantForm ρ β) (hs : β.IsSymm) (hn : β.Nondegenerate) {r M d : ℕ} (hV : finrank k V = 2 * r)
    {μ : d.Partition} (hμ : μ.parts.card ≤ r) (hM : (YoungDiagram.ofPartition μ).rowLen 0 ≤ M) :
    ∃ (N : ℕ) (e : Fin N → ℕ) (ν : ∀ i, (e i).Partition)
      (a : ∀ i, (schurRep ρ μ).toRepresentation.IntertwiningMap (schurRep ρ (ν i)).toRepresentation)
      (b : ∀ i, (schurRep ρ (ν i)).toRepresentation.IntertwiningMap (schurRep ρ μ).toRepresentation),
      (∀ i, IsNearRectangle r M (ν i)) ∧ ∑ i, (b i).comp (a i) = .id _ := by
  obtain ⟨u, hu⟩ := exists_linearEquiv_formMatrix two_ne_zero hs hn hV
  obtain ⟨φ, hφ, hiso⟩ := exists_hom_mem_pointsSubgroup hβ hu
  -- the statement holds over an algebraic closure `K` of the rational numbers, which embeds into `k`
  let K := AlgebraicClosure ℚ
  let _ : Algebra K k := (IsAlgClosed.lift (R := ℚ) (S := K) (M := k)).toRingHom.toAlgebra
  obtain ⟨N, e, ν, A, B, hν, hA, hB, hAB⟩ := exists_sum_youngSymmetrizer_eq K hμ hM
  -- the maps over `k` in the old coordinates
  let Θ (d : ℕ) : (⨂[k]^d V) ≃ₗ[k] ⨂[k]^d (Fin (2 * r) → k) := PiTensorProduct.congr (R := k) fun _ : Fin d ↦ u
  have key {d d' : ℕ} (f : (⨂[K]^d (Fin (2 * r) → K)) →ₗ[K] ⨂[K]^d' (Fin (2 * r) → K))
      (hf : ∀ g ∈ ConstantForm.pointsSubgroup (formMatrix K (2 * r)),
        f ∘ₗ tensorPowerRep K (2 * r) d g = tensorPowerRep K (2 * r) d' g ∘ₗ f) (g : G) :
      ((Θ d').symm.toLinearMap ∘ₗ tensorMapBaseChange K k f ∘ₗ (Θ d).toLinearMap) ∘ₗ ρ.tensorPower d g =
        ρ.tensorPower d' g ∘ₗ (Θ d').symm.toLinearMap ∘ₗ tensorMapBaseChange K k f ∘ₗ (Θ d).toLinearMap := by
    refine LinearMap.ext fun x ↦ (Θ d').injective ?_
    set y := tensorMapBaseChange K k f (Θ d x)
    calc _ = tensorMapBaseChange K k f (Θ d (ρ.tensorPower d g x)) := (Θ d').apply_symm_apply _
      _ = tensorPowerRep k (2 * r) d' (φ g) y := (congrArg _ (congr_tensorPower ρ u g (φ g) (hφ g) x)).trans <|
        LinearMap.congr_fun (tensorMapBaseChange_comp_tensorPowerRep k hf (hiso g)) (Θ d x)
      _ = tensorPowerRep k (2 * r) d' (φ g) (Θ d' ((Θ d').symm y)) := by rw [LinearEquiv.apply_symm_apply]
      _ = _ := (congr_tensorPower ρ u g (φ g) (hφ g) _).symm
  let A' (i : Fin N) : (ρ.tensorPower d).IntertwiningMap (ρ.tensorPower (e i)) := ⟨_, key (A i) (hA i)⟩
  let B' (i : Fin N) : (ρ.tensorPower (e i)).IntertwiningMap (ρ.tensorPower d) := ⟨_, key (B i) (hB i)⟩
  refine ⟨N, e, ν, fun i ↦ ((schurProj ρ (ν i)).comp (A' i)).comp (schurRep ρ μ).subtype,
    fun i ↦ ((schurProj ρ μ).comp (B' i)).comp (schurRep ρ (ν i)).subtype, hν, ?_⟩
  -- the Young symmetrizers in the old and in the new coordinates
  have hc {d : ℕ} (κ : d.Partition) (x : ⨂[k]^d V) : Θ d (schurProj ρ κ x).1 =
      (permTensorAction k (2 * r) d).asAlgebraHom (κ.youngSymmetrizer k) (Θ d x) := by
    rw [coe_schurProj_apply, permTensorAction_def]
    exact LinearMap.congr_fun (congr_comp_asAlgebraHom u _) x
  replace hAB := congrArg (tensorMapBaseChange K k) hAB
  simp only [map_sum, tensorMapBaseChange_comp, tensorMapBaseChange_youngSymmetrizer] at hAB
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)
  obtain ⟨x, rfl⟩ := schurProj_surjective ρ μ x
  refine Subtype.ext ((Θ d).injective ?_)
  have hA' (i : Fin N) (y) : Θ _ (A' i y) = tensorMapBaseChange K k (A i) (Θ _ y) := (Θ _).apply_symm_apply _
  have hB' (i : Fin N) (y) : Θ _ (B' i y) = tensorMapBaseChange K k (B i) (Θ _ y) := (Θ _).apply_symm_apply _
  calc _ = ∑ i, Θ d (schurProj ρ μ (B' i (schurProj ρ (ν i) (A' i (schurProj ρ μ x).1)).1)).1 := by
        rw [Representation.IntertwiningMap.toLinearMap_sum, LinearMap.sum_apply, Submodule.coe_sum, map_sum]
        simp only [Representation.IntertwiningMap.toLinearMap_apply, Representation.IntertwiningMap.comp_apply,
          Subrepresentation.coe_subtype]
    _ = Θ d (schurProj ρ μ x).1 := by
        simp only [hc, hA', hB']
        exact (LinearMap.sum_apply _ _ _).symm.trans (LinearMap.congr_fun hAB (Θ d x))

end Factorization

end Functoriality
