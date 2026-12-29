/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.StandardSubgroup.Constants
public import Functoriality.Local.PrincipalSeries
public import Functoriality.Weil.Decomposition
import Functoriality.Group.StandardSubgroup.Points
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.FieldTheory.Normal.FixedField
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# A quasi-split group over a completion is a twist of a constant group

Let `P` be a pinned form of `H`, with the split group `H₀` over the constants `k`, and let `v` be a place. Suppose that
a group `B` over the constants `κ` of `F_v` is the form of `H₀` for the action of the Galois group of `F_v` through `P`.
Then `B` and `H` are isomorphic over `F_v`. The isomorphism is compatible with the isomorphisms with `H₀` over the
algebraic closure of `F_v`, so it computes the point of `H₀` that belongs to a point of `H(F_v)`.

*Proof.* Let `Ω` be the algebraic closure of `F_v`. Over `Ω` both groups are isomorphic to `H₀`, and so to each other.
The image of a function of `B` is a function of `H` over `Ω` that the Galois group of `F_v` fixes. Its coefficients are
separable over `F_v`, since the algebraic closure of `κ` is separable over `F_v` and since the isomorphism of `H₀` and
`H` is defined over the separable closure of `F`. So the coefficients belong to `F_v`, and the isomorphism descends.
-/

@[expose] public section

open TauCeti TensorProduct
open scoped PlaceCompletionExtension

namespace Functoriality

/-! ### Extension and descent of isomorphisms between groups over different fields -/

section Scalars

variable {R S L Ω M N : Type*} [Field R] [Field S] [Field L] [Field Ω] [Algebra R L] [Algebra S L] [Algebra R Ω]
  [Algebra S Ω] [CommRing M] [CommRing N]

/-- An isomorphism over `L` between a group over `R` and a group over `S` extends to every extension `Ω` of `L`. The
embedding of `L` in `Ω` is given as a map over `R` and as a map over `S`. -/
private theorem exists_bialgEquiv_extend [Bialgebra R M] [Bialgebra S N] (f : L →ₐ[R] Ω) (g : L →ₐ[S] Ω)
    (hfg : ∀ x, f x = g x) (e : L ⊗[R] M ≃ₐc[L] L ⊗[S] N) :
    ∃ E : Ω ⊗[R] M ≃ₐc[Ω] Ω ⊗[S] N, ∀ c m,
      E (c ⊗ₜ m) = c • Algebra.TensorProduct.rTensor N g (e (1 ⊗ₜ m)) := by
  let _ : Algebra L Ω := g.toRingHom.toAlgebra
  have : IsScalarTower S L Ω := .of_algebraMap_eq fun x ↦ (g.commutes x).symm
  have : IsScalarTower R L Ω := .of_algebraMap_eq fun x ↦ (f.commutes x).symm.trans (hfg _)
  refine ⟨(Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R L M Ω).symm.trans
    ((e.baseChange Ω).trans (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv S L N Ω)), fun c m ↦ ?_⟩
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul]
  exact congrArg (c • ·) (by simp : _ = Algebra.TensorProduct.rTensor N (IsScalarTower.toAlgHom S L Ω) (e (1 ⊗ₜ m)))

variable [Algebra L Ω] [IsScalarTower R L Ω] [IsScalarTower S L Ω]

/-- An isomorphism over `Ω` between a group over `R` and a group over `S` descends to a subfield `L` of `Ω`, if it maps
the functions over `R` to functions over `L`. -/
private theorem exists_bialgEquiv_descend [Bialgebra R M] [Bialgebra S N] (E : Ω ⊗[R] M ≃ₐc[Ω] Ω ⊗[S] N)
    (hE : ∀ m, E (1 ⊗ₜ m) ∈ (Algebra.TensorProduct.rTensor N (IsScalarTower.toAlgHom S L Ω)).range) :
    ∃ e : L ⊗[R] M ≃ₐc[L] L ⊗[S] N, ∀ m,
      Algebra.TensorProduct.rTensor N (IsScalarTower.toAlgHom S L Ω) (e (1 ⊗ₜ m)) = E (1 ⊗ₜ m) := by
  -- the isomorphism between the base changes of the groups over `L`
  let t := Bialgebra.TensorProduct.baseChangeTowerBialgEquiv S L N Ω
  let E' : Ω ⊗[L] (L ⊗[R] M) ≃ₐc[Ω] Ω ⊗[L] (L ⊗[S] N) :=
    (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R L M Ω).trans (E.trans t.symm)
  let φ : L ⊗[R] M →ₐ[L] Ω ⊗[L] (L ⊗[S] N) :=
    ((E' : Ω ⊗[L] (L ⊗[R] M) →ₐ[Ω] Ω ⊗[L] (L ⊗[S] N)).restrictScalars L).comp Algebra.TensorProduct.includeRight
  have hφ (m : M) : t (φ (1 ⊗ₜ m)) = E (1 ⊗ₜ m) := by simp [φ, E', t]
  -- it maps the functions over `L` to functions over `L`
  let ι : L ⊗[S] N →ₐ[L] Ω ⊗[L] (L ⊗[S] N) := Algebra.TensorProduct.includeRight
  have hι : Function.Injective ι := Algebra.TensorProduct.includeRight_injective (algebraMap L Ω).injective
  have hr (x : L ⊗[R] M) : φ x ∈ ι.range := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => exact map_add φ x y ▸ add_mem hx hy
    | tmul c m =>
      obtain ⟨y, hy⟩ := hE m
      rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul]
      exact ι.range.smul_mem ⟨y, EquivLike.injective t (by simpa [t, ι, hφ] using hy)⟩ c
  obtain ⟨f, hf⟩ := (AlgHom.range_comp_left_of_injective ι hι).ge hr
  have hf' (x : L ⊗[R] M) : E'.toBialgHom (1 ⊗ₜ x) = 1 ⊗ₜ f x := (DFunLike.congr_fun hf x).symm
  -- the resulting map is an isomorphism of groups, since this holds after the extension from `L` to `Ω`
  have hbij : Function.Bijective (BialgHom.ofBaseChange (algebraMap L Ω).injective f E'.toBialgHom hf') := by
    rw [funext (BialgHom.ofBaseChange_apply _ f _ hf')]
    refine (LinearMap.baseChange_bijective_iff (A := Ω) (f := f.toLinearMap)).1 ?_
    have : f.toLinearMap.baseChange Ω = (E' : Ω ⊗[L] (L ⊗[R] M) →ₐ[Ω] Ω ⊗[L] (L ⊗[S] N)).toLinearMap := by
      ext x
      exact (hf' _).symm
    rw [this]
    exact EquivLike.bijective E'
  refine ⟨.ofBijective _ hbij, fun m ↦ ?_⟩
  rw [← hφ, BialgEquiv.coe_ofBijective, BialgHom.ofBaseChange_apply, ← TensorProduct.baseChangeTowerBialgEquiv_one_tmul]
  exact congrArg t (hf' _).symm

/-- An element of `Ω ⊗ N` whose coefficients are separable over `L` and are fixed by the automorphisms of the normal
extension `Ω / L` has coefficients in `L`. -/
private theorem mem_range_of_forall_smul_eq [Algebra S N] [Normal L Ω] {x : Ω ⊗[S] N}
    (hs : x ∈ (Algebra.TensorProduct.rTensor N ((separableClosure L Ω).val.restrictScalars S)).range)
    (hx : ∀ σ : Gal(Ω/L), σ • x = x) :
    x ∈ (Algebra.TensorProduct.rTensor N (IsScalarTower.toAlgHom S L Ω)).range := by
  let b := Module.Free.chooseBasis S N
  refine (b.mem_range_rTensor_iff (IsScalarTower.toAlgHom S L Ω).toLinearMap).2 fun i ↦ ?_
  obtain ⟨c, hc⟩ := (b.mem_range_rTensor_iff ((separableClosure L Ω).val.restrictScalars S).toLinearMap).1 hs i
  exact mem_range_algebraMap_of_isSeparable_of_fixed (hc ▸ mem_separableClosure_iff.1 c.2) fun σ ↦
    (b.baseChange_repr_smul σ x i).symm.trans (by rw [hx])

end Scalars

/-! ### The isomorphism of a pinned form over the algebraic closure of `F_v` -/

namespace PinnedForm

variable {k F : Type} [Field k] [Field F] [Algebra k F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : PinnedForm k H)
  {v : Place k F} (i : PlaceEmbedding v)

/-- The Galois group of `F_v` acts on the functions of the split group through the action of the pinned form. -/
private theorem smul_rTensor_equiv (g : Gal(AlgebraicClosure v.Completion/v.Completion)) (a : P.split) :
    g • Algebra.TensorProduct.rTensor H.obj i (P.equiv (1 ⊗ₜ a)) =
      Algebra.TensorProduct.rTensor H.obj i (P.equiv (1 ⊗ₜ (P.action (decompositionHom i g)).asIso.hom a)) := by
  rw [← P.smul_equiv]
  induction P.equiv (1 ⊗ₜ a) using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, TensorProduct.smul_add, hx, hy, ← map_add]
    exact congrArg _ (smul_add _ x y).symm
  | tmul x a => exact congrArg (· ⊗ₜ[F] a) (apply_decompositionHom_smul i g x).symm

/-- The functions of the split group are functions of `H` over the separable closure of `F_v`. -/
private theorem rTensor_equiv_mem_range (a : P.split) :
    Algebra.TensorProduct.rTensor H.obj i (P.equiv (1 ⊗ₜ a)) ∈ (Algebra.TensorProduct.rTensor H.obj
      ((separableClosure v.Completion (AlgebraicClosure v.Completion)).val.restrictScalars F)).range := by
  have h := P.equiv_mem_range a
  generalize P.equiv (1 ⊗ₜ a) = y at h ⊢
  obtain ⟨w, rfl⟩ := h
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul x a => exact ⟨⟨i x, ((mem_separableClosure_iff.1 x.2).map i i.injective).tower_top _⟩ ⊗ₜ a, rfl⟩

variable [IsGlobalFunctionField k F]

/-- **The comparison over `F_v`.** Let `B` be a group over the constants of `F_v` with an isomorphism `e` with the split
group `H₀` over the algebraic closure of the constants, such that the twisted action of the Galois group of `F_v` on
`H₀` fixes the functions of `B`. Then `B` and `H` are isomorphic over `F_v`. The value of a point `h` of `H(F_v)` at a
function `b` of `B` is the value of the point `P.splitPoint i h` of `H₀` at the function `e b`. -/
theorem exists_bialgEquiv_localGroup {B : Type} [CommRing B] [HopfAlgebra (LocalConstants v) B]
    (e : ClosedConstants v ⊗[LocalConstants v] B ≃ₐc[ClosedConstants v] ClosedConstants v ⊗[k] P.split)
    (he : ∀ (g : Field.absoluteGaloisGroup v.Completion) (b : B),
      Algebra.TensorProduct.map ((localConstantAction v g : ClosedConstants v →ₐ[LocalConstants v]
        ClosedConstants v).restrictScalars k) ((P.action (decompositionHom i g)).asIso.hom.hom : P.split →ₐ[k] P.split)
          (e (1 ⊗ₜ b)) = e (1 ⊗ₜ b)) :
    ∃ ψ : v.Completion ⊗[LocalConstants v] B ≃ₐc[v.Completion] (localGroup H v).obj,
      ∀ (h : Points H v.Completion) (b : B),
        algebraMap v.Completion (AlgebraicClosure v.Completion) ((localPointsEquiv H v h).ofConv (ψ (1 ⊗ₜ b))) =
          Algebra.TensorProduct.productMap (closedConstantsVal v) (P.splitPoint i h).ofConv (e (1 ⊗ₜ b)) := by
  -- the isomorphisms of `B` with `H₀` and of `H₀` with `H` over the algebraic closure of `F_v`
  obtain ⟨E₁, hE₁⟩ := exists_bialgEquiv_extend (algebraicClosure (LocalConstants v) (AlgebraicClosure v.Completion)).val
    (closedConstantsVal v) (fun _ ↦ rfl) e
  obtain ⟨E₂, hE₂⟩ := exists_bialgEquiv_extend (i.restrictScalars k) i (fun _ ↦ rfl) P.equiv
  -- `j` is the inclusion of the functions of `H₀` over the algebraic closure of the constants
  let j : ClosedConstants v ⊗[k] P.split →ₐ[k] AlgebraicClosure v.Completion ⊗[k] P.split :=
    Algebra.TensorProduct.rTensor P.split (closedConstantsVal v)
  have hE (b : B) : E₁.trans E₂ (1 ⊗ₜ b) = E₂ (j (e (1 ⊗ₜ b))) := congrArg E₂ ((hE₁ 1 b).trans (one_smul _ _))
  have hj (c : ClosedConstants v) (a : P.split) : E₂ (j (c ⊗ₜ a)) =
      (c : AlgebraicClosure v.Completion) • Algebra.TensorProduct.rTensor H.obj i (P.equiv (1 ⊗ₜ a)) := hE₂ _ _
  -- the Galois group of `F_v` fixes the images of the functions of `B`
  have hgal (g : Gal(AlgebraicClosure v.Completion/v.Completion)) (b : B) :
      g • E₂ (j (e (1 ⊗ₜ b))) = E₂ (j (e (1 ⊗ₜ b))) := by
    refine .trans ?_ (congrArg (fun y ↦ E₂ (j y)) (he g b))
    generalize e (1 ⊗ₜ b) = y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, TensorProduct.smul_add, hx, hy]
    | tmul c a =>
      refine (congrArg (g • ·) (hj c a)).trans (.trans ?_ (hj _ _).symm)
      refine (ScalarAut.smul_smulₛₗ (g.restrictScalars F) _ _).trans ?_
      exact congrArg₂ (· • ·) (coe_localConstantAction_apply v g c).symm (P.smul_rTensor_equiv i g a)
  -- their coefficients are separable over `F_v`
  have hsep (y : ClosedConstants v ⊗[k] P.split) : E₂ (j y) ∈ (Algebra.TensorProduct.rTensor H.obj
      ((separableClosure v.Completion (AlgebraicClosure v.Completion)).val.restrictScalars F)).range := by
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | tmul c a =>
      rw [hj, Algebra.smul_def]
      exact mul_mem ⟨⟨c, mem_separableClosure_iff.2 c.isSeparable⟩ ⊗ₜ 1, rfl⟩ (P.rTensor_equiv_mem_range i a)
  -- so they belong to `F_v`
  obtain ⟨ψ, hψ⟩ := exists_bialgEquiv_descend (L := v.Completion) (E₁.trans E₂) fun b ↦
    hE b ▸ mem_range_of_forall_smul_eq (hsep _) (hgal · b)
  refine ⟨ψ, fun h b ↦ ?_⟩
  -- the values of the point `h` at the functions of `H` over the algebraic closure of `F_v`
  let ev := AlgHom.liftEquiv F (AlgebraicClosure v.Completion) H.obj (AlgebraicClosure v.Completion)
    (((Algebra.ofId v.Completion (AlgebraicClosure v.Completion)).restrictScalars F).comp h.ofConv)
  have h₁ (y : v.Completion ⊗[F] H.obj) : algebraMap v.Completion (AlgebraicClosure v.Completion)
      ((localPointsEquiv H v h).ofConv y) = ev (Algebra.TensorProduct.rTensor H.obj
        (IsScalarTower.toAlgHom F v.Completion (AlgebraicClosure v.Completion)) y) := by
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul c a => simp [ev, localPointsEquiv]
  have h₂ (y : ClosedConstants v ⊗[k] P.split) :
      Algebra.TensorProduct.productMap (closedConstantsVal v) (P.splitPoint i h).ofConv y = ev (E₂ (j y)) := by
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c a =>
      rw [Algebra.TensorProduct.productMap_apply_tmul, hj, P.splitPoint_apply, map_smul]
      refine congrArg (_ * ·) ?_
      induction P.equiv (1 ⊗ₜ a) using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      | tmul c a => rfl
  rw [h₂, ← hE, ← hψ]
  exact h₁ _

end PinnedForm

end Functoriality
