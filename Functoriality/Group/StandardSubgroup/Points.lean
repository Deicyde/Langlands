/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.StandardSubgroup.Constants
public import Functoriality.Local.PrincipalSeries
import Functoriality.Weil.Decomposition

/-!
# The standard subgroup as a group of integral points

Let `P` be a pinned form of `H`, with the split group `H₀`, and let `v` be a place.

* `PinnedForm.splitPoint_apply`: the values of the point of `H₀` that corresponds to a point of `H(F_v)`.
* `PinnedForm.mem_standardSubgroup_iff`: the definition of the standard subgroup of `H(F_v)` has a condition for every
  embedding of the algebraic closure of `F` in the one of `F_v`. The condition is the same for all embeddings, because
  two embeddings differ by an element of the Galois group, which acts on `H₀`.
* `PinnedForm.isHyperspecial_standardSubgroup_of_bialgEquiv`: let `B` be a reductive group over the constants of `F_v`
  that becomes isomorphic to `H` over `F_v` and to `H₀` over the algebraic closure of the constants. Then `B` over the
  ring of integers of `F_v` is a reductive model of `H`, and its group of integral points is the standard subgroup. The
  reason is that the functions on `B` and the ones on `H₀` generate the same algebra over the algebraic closure of the
  constants, and the constants are integral.
-/

@[expose] public section

open TauCeti CategoryTheory TensorProduct WithConv
open scoped PlaceCompletionExtension

namespace Functoriality

/-! ### Constant models -/

/-- Let `φ` be a homomorphism on `C ⊗ A` with values in `s` on `C`. All values of `φ` belong to `s` exactly if the
values on `A` do. -/
private theorem forall_mem_iff_forall_one_tmul_mem {R C A L S : Type*} [CommRing R] [CommRing C] [CommRing A]
    [CommRing L] [Algebra R C] [Algebra R A] [SetLike S L] [SubsemiringClass S L] {s : S} (φ : C ⊗[R] A →+* L)
    (hC : ∀ c, φ (c ⊗ₜ 1) ∈ s) : (∀ z, φ z ∈ s) ↔ ∀ a, φ (1 ⊗ₜ a) ∈ s := by
  refine ⟨fun h a ↦ h _, fun h z ↦ ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul c a => simpa [← map_mul] using mul_mem (hC c) (h a)
  | add x y hx hy => simpa using add_mem hx hy

open IntegralModel FiniteTypeCommHopfAlgCat in
/-- Let `R` be a valuation ring of `L` that contains a field `κ`, and let `B` be a reductive group over `κ`. If `ψ`
identifies `B` over `L` with `G`, then the points of `G` over `L` with values in `R` on the functions of `B` form a
hyperspecial subgroup. -/
private theorem isHyperspecialSubgroup_of_baseChange {κ L : Type} [Field κ] [Field L] [Algebra κ L]
    {R : ValuationSubring L} (hR : ∀ c : κ, algebraMap κ L c ∈ R) {B : FiniteTypeCommHopfAlgCat.{0, 0} κ}
    (hB : reductiveCommHopfAlgProperty κ B) {G : FiniteTypeCommHopfAlgCat.{0, 0} L} (ψ : L ⊗[κ] B.obj ≃ₐc[L] G.obj)
    {K : Subgroup (WithConv (G →ₐ[L] L))} (hK : ∀ g, g ∈ K ↔ ∀ b : B.obj, g.ofConv (ψ (1 ⊗ₜ b)) ∈ R) :
    IsHyperspecialSubgroup R K := by
  let _ : Algebra κ R := ((algebraMap κ L).codRestrict R hR).toAlgebra
  have : IsScalarTower κ R L := .of_algebraMap_eq fun _ ↦ rfl
  -- `R ⊗ B` is a reductive model of `G`, since `L ⊗ (R ⊗ B) = L ⊗ B`
  have hBR := (reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.2 hB).baseChange R
  let 𝒢 : SmoothModel R L G :=
    ⟨baseChange B, hBR.smooth, baseChangeTowerIso κ L B ≪≫ ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk ψ)⟩
  refine (isHyperspecialSubgroup_iff R K).2 ⟨𝒢, SmoothModel.isReductive_of_reductiveCommHopfAlgPropertyOver hBR, ?_⟩
  ext g
  rw [𝒢.mem_integralPoints_iff, hK]
  -- the value of `g` at the function `c ⊗ b` on the model
  have hg (c : R) (b : B.obj) :
      g.ofConv (toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ (c ⊗ₜ b))) = c * g.ofConv (ψ (1 ⊗ₜ b)) := by
    rw [Iso.trans_hom, toBialgHom_comp, BialgHom.comp_apply, baseChangeTowerIso_hom_apply]
    change g.ofConv (ψ ((c • 1) ⊗ₜ b)) = _
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, smul_eq_mul, Algebra.smul_def, mul_one]
    rfl
  refine ⟨fun h b ↦ ?_, fun h a ↦ ?_⟩
  · simpa [hg] using h (1 ⊗ₜ b)
  · induction a using TensorProduct.inductionOn with
    | tmul c b => exact ⟨c * ⟨_, h b⟩, (hg c b).symm⟩
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add]
      exact add_mem hx hy

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- An element of `F_v` is integral exactly if it is integral as an element of the algebraic closure of `F_v`. -/
private theorem algebraMap_mem_closureIntegers_iff {v : Place k F} {x : v.Completion} :
    algebraMap v.Completion (AlgebraicClosure v.Completion) x ∈ PinnedForm.closureIntegers v ↔
      x ∈ v.completionPlace.integers := by
  change IsIntegral v.completionPlace.integers (algebraMap v.Completion (AlgebraicClosure v.Completion) x) ↔ _
  rw [isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

namespace PinnedForm

variable {H : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : PinnedForm k H) {v : Place k F} (i : PlaceEmbedding v)

/-! ### The points of the split group -/

/-- The value at `a` of the point of the split group that corresponds to `h`. The function `P.equiv (1 ⊗ a)` on `H` has
coefficients in the algebraic closure of `F`. Its value is computed with `i` on the coefficients and with `h` on the
functions of `H`. -/
theorem splitPoint_apply (h : Points H v.Completion) (a : P.split) :
    (P.splitPoint i h).ofConv a = Algebra.TensorProduct.productMap i
      (((Algebra.ofId v.Completion (AlgebraicClosure v.Completion)).restrictScalars F).comp h.ofConv)
        (P.equiv (1 ⊗ₜ a)) := by
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure v.Completion) := i.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure v.Completion) :=
    .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  have : IsScalarTower k (AlgebraicClosure F) (AlgebraicClosure v.Completion) :=
    .of_algebraMap_eq fun x ↦ ((i.restrictScalars k).commutes x).symm
  -- both sides are values of the homomorphism on `F̄ ⊗ H` that extends `h` and is `i` on `F̄`
  have h₁ (x : Points H (AlgebraicClosure v.Completion)) : (P.pointsEquiv _ x).ofConv a =
      AlgHom.liftEquiv F (AlgebraicClosure F) H.obj _ x.ofConv (P.equiv (1 ⊗ₜ a)) := by
    simp [pointsEquiv]
  have h₂ (f : H.obj →ₐ[F] AlgebraicClosure v.Completion) :
      (AlgHom.liftEquiv F (AlgebraicClosure F) H.obj _ f).restrictScalars F =
        Algebra.TensorProduct.productMap i f :=
    Algebra.TensorProduct.ext' fun c b ↦ Algebra.smul_def c (f b)
  refine (h₁ _).trans ?_
  rw [AlgHom.mapValue_apply, ofConv_toConv]
  exact DFunLike.congr_fun (h₂ _) _

/-- The condition for one embedding `i`: all values of the point of the split group are integral. -/
private theorem mem_comap_splitPoint_iff {h : Points H v.Completion} :
    h ∈ (AlgHom.mapValue (H := P.split) (closureIntegers v).val).range.comap (P.splitPoint i) ↔
      ∀ a, (P.splitPoint i h).ofConv a ∈ closureIntegers v := by
  rw [Subgroup.mem_comap, MonoidHom.mem_range, ← MonoidHom.mem_mrange,
    AlgHom.mem_mrange_mapValue_iff Subtype.val_injective, Subalgebra.range_val]

/-! ### The standard subgroup -/

variable [IsGlobalFunctionField k F]

/-- An element of `H(F_v)` belongs to the **standard subgroup** exactly if the corresponding point of the split group
has integral values. It is enough to know this for one embedding `i` of the algebraic closures. -/
theorem mem_standardSubgroup_iff {h : Points H v.Completion} :
    h ∈ P.standardSubgroup v ↔ ∀ a, (P.splitPoint i h).ofConv a ∈ closureIntegers v := by
  rw [standardSubgroup, Subgroup.mem_iInf]
  refine ⟨fun hh ↦ (P.mem_comap_splitPoint_iff i).1 (hh i), fun hh j ↦ (P.mem_comap_splitPoint_iff j).2 fun a ↦ ?_⟩
  -- the embedding `j` differs from `i` by an element `σ` of the absolute Galois group of `F`
  obtain ⟨σ, hσ⟩ : ∃ σ : Field.absoluteGaloisGroup F, ∀ x, j x = i (σ • x) := by
    obtain ⟨w, g, hj⟩ := i.exists_eq_smul j
    exact ⟨decompositionHom i g * WeilGroup.toGalois k F w, fun x ↦ by
      rw [hj, ← apply_decompositionHom_smul, smul_smul]⟩
  -- so the value along `j` at `a` is the value along `i` at the image of `a` under the action of `σ`
  have h₁ : (P.splitPoint j h).ofConv a = (P.splitPoint i h).ofConv ((P.action σ).asIso.hom a) := by
    rw [P.splitPoint_apply, P.splitPoint_apply, ← P.smul_equiv]
    induction P.equiv (1 ⊗ₜ a) using TensorProduct.inductionOn with
    | tmul c b => rw [Field.absoluteGaloisGroup.smul_tmul]; simp [hσ]
    | add x y hx hy => rw [map_add, hx, hy, smul_add, map_add]
  exact h₁ ▸ hh _

/-- **The integral points of a constant model.** Let `B` be a reductive group over the constants of `F_v`, with an
isomorphism `e` with the split group `H₀` over the algebraic closure of the constants and an isomorphism `ψ` with `H`
over `F_v`. Suppose that they are compatible: the value of a point `h` of `H(F_v)` at a function `b` on `B` is the value
of the corresponding point of `H₀` at `e b`. Then the standard subgroup of `H(F_v)` is hyperspecial. -/
theorem isHyperspecial_standardSubgroup_of_bialgEquiv {B : FiniteTypeCommHopfAlgCat.{0, 0} (LocalConstants v)}
    (hB : reductiveCommHopfAlgProperty (LocalConstants v) B)
    (e : ClosedConstants v ⊗[LocalConstants v] B.obj ≃ₐc[ClosedConstants v] ClosedConstants v ⊗[k] P.split)
    (ψ : v.Completion ⊗[LocalConstants v] B.obj ≃ₐc[v.Completion] (localGroup H v).obj)
    (hψ : ∀ (h : Points H v.Completion) (b : B.obj),
      algebraMap v.Completion (AlgebraicClosure v.Completion) ((localPointsEquiv H v h).ofConv (ψ (1 ⊗ₜ b))) =
        Algebra.TensorProduct.productMap (closedConstantsVal v) (P.splitPoint i h).ofConv (e (1 ⊗ₜ b))) :
    IsHyperspecial H v (P.standardSubgroup v) := by
  refine isHyperspecialSubgroup_of_baseChange (fun c ↦ v.completionPlace.mem_integers_of_mem_algebraicClosure c.2) hB ψ
    fun x ↦ ?_
  obtain ⟨h, rfl⟩ := (localPointsEquiv H v).surjective x
  -- the point of `H₀` at the functions on `H₀` over the algebraic closure of the constants; the constants are integral
  let φ := Algebra.TensorProduct.productMap (closedConstantsVal v) (P.splitPoint i h).ofConv
  have hφ (c : ClosedConstants v) : φ (c ⊗ₜ 1) ∈ closureIntegers v := by
    simpa [φ] using c.mem_closureIntegers
  have he (c : ClosedConstants v) : e (c ⊗ₜ 1) = c ⊗ₜ 1 := AlgHomClass.commutes e c
  -- so its values are integral exactly if they are integral on `H₀`, and also exactly if they are integral on `B`
  calc _ ↔ ∀ a, (P.splitPoint i h).ofConv a ∈ closureIntegers v :=
        (Subgroup.mem_map_iff_mem (localPointsEquiv H v).injective).trans (P.mem_standardSubgroup_iff i)
    _ ↔ ∀ a, φ (1 ⊗ₜ a) ∈ closureIntegers v := by simp [φ]
    _ ↔ ∀ z, φ z ∈ closureIntegers v := (forall_mem_iff_forall_one_tmul_mem φ.toRingHom hφ).symm
    _ ↔ ∀ z, φ (e z) ∈ closureIntegers v := (EquivLike.surjective e).forall
    _ ↔ ∀ b, φ (e (1 ⊗ₜ b)) ∈ closureIntegers v :=
        forall_mem_iff_forall_one_tmul_mem (φ.toRingHom.comp (RingHomClass.toRingHom e)) fun c ↦ by
          simpa [he] using hφ c
    _ ↔ _ := forall_congr' fun b ↦ by rw [← hψ, algebraMap_mem_closureIntegers_iff]

end PinnedForm

end Functoriality
