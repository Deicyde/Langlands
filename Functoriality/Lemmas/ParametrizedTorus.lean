/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.AdjointWeight
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
public import TauCeti.Algebra.Bialgebra.SemilinearAut
public import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Parametrized diagonalizable subgroups, conjugation and automorphisms of the scalars

Let `G` be an affine group over a field `K` with coordinate algebra `A`. A diagonalizable closed subgroup of `G` with
character group `M` is given by a surjective homomorphism `π : A → K[M]`, the restriction of functions. This file
collects what is needed to compare two such parametrizations.

* `reindexTorus π j` renames the characters along `j : M ≃* N`. Two parametrizations of the same subgroup differ by a
  unique renaming (`exists_reindexTorus_eq`). Two maximal tori over an algebraically closed field differ by conjugation
  by a point and a renaming (`exists_reindexTorus_pointConjugation_eq`).
* Let `G` be defined over a subfield `F` of `K`. An automorphism `σ` of `K` over `F` acts on the functions on `G` over
  `K`. If the subgroup is stable under `σ`, then `σ` acts on its characters, and `ActsThrough σ π r` says that this
  action is `r`. The main result is `ActsThrough.mem_weylGroup`: if two parametrizations differ by conjugation by a
  point and a renaming, then the two actions of `σ` differ by an element of the Weyl group. This is the reason why the
  Galois action on a based root datum does not depend on the choice of the torus.
* `characterCoordinate` is the parametrization of a subgroup that is defined over `F` by its characters over `K`. The
  automorphisms of `K` act on it through the action on the characters (`actsThrough_characterCoordinate`).
-/

@[expose] public section

open TauCeti CategoryTheory WithConv
open scoped TensorProduct

namespace Functoriality

universe u

/-- Successive renamings of the elements of the group in a group algebra. -/
private theorem domCongr_domCongr {K L M N : Type u} [Field K] [CommGroup L] [CommGroup M] [CommGroup N] (e : L ≃* M)
    (f : M ≃* N) (y : MonoidAlgebra K L) :
    MonoidAlgebra.domCongr K K f (MonoidAlgebra.domCongr K K e y) = MonoidAlgebra.domCongr K K (e.trans f) y :=
  DFunLike.congr_fun (MonoidAlgebra.trans_domCongr_domCongr e f) y

/-! ### Renaming the characters -/

section Reindex

variable {K A M N : Type u} [Field K] [CommRing A] [HopfAlgebra K A] [CommGroup M] [CommGroup N]

/-- A parametrized diagonalizable subgroup with its characters renamed along `j`. -/
noncomputable def reindexTorus (π : A →ₐc[K] MonoidAlgebra K M) (j : M ≃* N) : A →ₐc[K] MonoidAlgebra K N :=
  (MonoidAlgebra.domCongrBialgEquiv K K j).toBialgHom.comp π

/-- The restriction of a function to a parametrized subgroup with renamed characters. -/
theorem reindexTorus_apply (π : A →ₐc[K] MonoidAlgebra K M) (j : M ≃* N) (a : A) :
    reindexTorus π j a = MonoidAlgebra.domCongr K K j (π a) := rfl

/-- Renaming the characters twice. -/
theorem reindexTorus_reindexTorus {L : Type u} [CommGroup L] (π : A →ₐc[K] MonoidAlgebra K M) (j : M ≃* N)
    (e : N ≃* L) : reindexTorus (reindexTorus π j) e = reindexTorus π (j.trans e) :=
  BialgHom.ext fun a ↦ domCongr_domCongr j e (π a)

/-- Renaming the characters is injective. -/
theorem reindexTorus_apply_eq_iff (π : A →ₐc[K] MonoidAlgebra K M) (j : M ≃* N) {a b : A} :
    reindexTorus π j a = reindexTorus π j b ↔ π a = π b :=
  (MonoidAlgebra.domCongr K K j).injective.eq_iff

/-- A parametrized closed subgroup remains one after a renaming of the characters. -/
theorem reindexTorus_surjective {π : A →ₐc[K] MonoidAlgebra K M} (hπ : Function.Surjective π) (j : M ≃* N) :
    Function.Surjective (reindexTorus π j) :=
  (MonoidAlgebra.domCongr K K j).surjective.comp hπ

/-- A renaming of the characters does not change the functions that vanish on the subgroup. -/
theorem reindexTorus_eq_zero_iff (π : A →ₐc[K] MonoidAlgebra K M) (j : M ≃* N) (a : A) :
    reindexTorus π j a = 0 ↔ π a = 0 := by
  rw [reindexTorus_apply, EmbeddingLike.map_eq_zero_iff]

/-- The weight spaces on the Lie algebra after renaming the characters. -/
theorem adjointWeightSpace_reindexTorus [Algebra.FiniteType K A] (π : A →ₐc[K] MonoidAlgebra K M) (j : M ≃* N)
    (m : M) : Derivation.adjointWeightSpace (reindexTorus π j) (j m) = Derivation.adjointWeightSpace π m :=
  Derivation.adjointWeightSpace_domCongr j π m

/-- The weights on the Lie algebra after renaming the characters. -/
theorem mem_nontrivialAdjointWeights_reindexTorus_iff [Algebra.FiniteType K A] (π : A →ₐc[K] MonoidAlgebra K M)
    (j : M ≃* N) (m : M) :
    j m ∈ Derivation.nontrivialAdjointWeights (reindexTorus π j) ↔ m ∈ Derivation.nontrivialAdjointWeights π := by
  rw [Derivation.mem_nontrivialAdjointWeights, Derivation.mem_nontrivialAdjointWeights,
    adjointWeightSpace_reindexTorus, Ne, EmbeddingLike.map_eq_one_iff]

/-- The Weyl group after renaming the characters. -/
theorem conj_mem_weylGroup_reindexTorus {π : A →ₐc[K] MonoidAlgebra K M} (hπ : Function.Surjective π) (j : M ≃* N)
    {w : MulAut M} (hw : w ∈ BialgHom.weylGroup π hπ) :
    (j.symm.trans w).trans j ∈ BialgHom.weylGroup (reindexTorus π j) (reindexTorus_surjective hπ j) := by
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff ..).mp hw
  refine (BialgHom.mem_weylGroup_iff ..).mpr ⟨g, AlgHom.ext fun x ↦ ?_⟩
  refine (congrArg (MonoidAlgebra.domCongr K K j) (DFunLike.congr_fun hg x)).trans ?_
  refine (domCongr_domCongr w j (π x)).trans (Eq.trans ?_ (domCongr_domCongr j ((j.symm.trans w).trans j) (π x)).symm)
  congr 2
  ext m
  simp

/-- A homomorphism that vanishes on the kernel of a surjective homomorphism factors through it. -/
private theorem exists_comp_eq_of_forall_eq_zero {B C : Type u} [CommRing B] [HopfAlgebra K B] [CommRing C]
    [HopfAlgebra K C] {π : A →ₐc[K] B} (hπ : Function.Surjective π) {ρ : A →ₐc[K] C} (h : ∀ a, π a = 0 → ρ a = 0) :
    ∃ f : B →ₐc[K] C, f.comp π = ρ := by
  let l := Bialgebra.Quotient.liftBialgHom (HopfIdeal.kerOfSurjective π hπ).toIdeal ρ fun x hx ↦
    h x ((HopfIdeal.mem_kerOfSurjective ..).mp hx)
  refine ⟨l.comp (HopfIdeal.kerLiftBialgEquiv π hπ).symm.toBialgHom, BialgHom.ext fun a ↦ ?_⟩
  exact (congrArg l (HopfIdeal.kerLiftBialgEquiv_symm_apply π hπ a)).trans (Bialgebra.Quotient.liftBialgHom_mk ..)

/-- **A diagonalizable subgroup determines its characters**: two parametrizations of the same subgroup differ by an
isomorphism of the character groups. -/
theorem exists_reindexTorus_eq {π₁ : A →ₐc[K] MonoidAlgebra K M} {π₂ : A →ₐc[K] MonoidAlgebra K N}
    (h₁ : Function.Surjective π₁) (h₂ : Function.Surjective π₂) (h : ∀ a, π₁ a = 0 ↔ π₂ a = 0) :
    ∃ j : M ≃* N, reindexTorus π₁ j = π₂ := by
  obtain ⟨f, hf⟩ := exists_comp_eq_of_forall_eq_zero h₁ fun a ↦ (h a).mp
  obtain ⟨g, hg⟩ := exists_comp_eq_of_forall_eq_zero h₂ fun a ↦ (h a).mpr
  have hgf : g.comp f = BialgHom.id K _ := BialgHom.ext <| h₁.forall.mpr fun a ↦ by
    rw [BialgHom.comp_apply, ← BialgHom.comp_apply f, hf, ← BialgHom.comp_apply, hg]
    rfl
  have hfg : f.comp g = BialgHom.id K _ := BialgHom.ext <| h₂.forall.mpr fun a ↦ by
    rw [BialgHom.comp_apply, ← BialgHom.comp_apply g, hg, ← BialgHom.comp_apply, hf]
    rfl
  let j : M ≃* N := MonoidHom.toMulEquiv (MonoidAlgebra.mapDomainOfBialgHom f) (MonoidAlgebra.mapDomainOfBialgHom g)
    (by rw [← MonoidAlgebra.mapDomainOfBialgHom_comp, hgf, MonoidAlgebra.mapDomainOfBialgHom_id])
    (by rw [← MonoidAlgebra.mapDomainOfBialgHom_comp, hfg, MonoidAlgebra.mapDomainOfBialgHom_id])
  have hj : (MonoidAlgebra.domCongrBialgEquiv K K j).toBialgHom = f :=
    MonoidAlgebra.bialgHom_ext (fun x ↦ (MonoidAlgebra.domCongrBialgEquiv_single j x (1 : K)).trans
      (MonoidAlgebra.single_mapDomainOfBialgHom f x 1)) (by ext)
  exact ⟨j, by rw [reindexTorus, hj, hf]⟩

/-- **Two parametrized maximal tori are conjugate**: over an algebraically closed field they differ by conjugation by a
point and an isomorphism of the character groups. -/
theorem exists_reindexTorus_pointConjugation_eq [IsAlgClosed K] [Algebra.FiniteType K A]
    {π₁ : A →ₐc[K] MonoidAlgebra K M} {π₂ : A →ₐc[K] MonoidAlgebra K N} (h₁ : Function.Surjective π₁)
    (h₂ : Function.Surjective π₂)
    (hT₁ : HopfIdeal.IsMaximalTorus K (_root_.CommHopfAlgCat.of K A) (HopfIdeal.kerOfSurjective π₁ h₁))
    (hT₂ : HopfIdeal.IsMaximalTorus K (_root_.CommHopfAlgCat.of K A) (HopfIdeal.kerOfSurjective π₂ h₂)) :
    ∃ (g : WithConv (A →ₐ[K] K)) (j : M ≃* N),
      ∀ x, reindexTorus π₁ j (HopfAlgebra.pointConjugationAlgHom g x) = π₂ x := by
  obtain ⟨g, hg⟩ := HopfIdeal.IsMaximalTorus.exists_conjugate_eq (H := FiniteTypeCommHopfAlgCat.of K A) hT₁ hT₂
  let c := HopfAlgebra.pointConjugationBialgEquiv g
  have hc (x : A) : c x = HopfAlgebra.pointConjugationAlgHom g x :=
    DFunLike.congr_fun (HopfAlgebra.pointConjugationBialgEquiv_toAlgHom g) x
  have hker (x : A) : π₁.comp c.toBialgHom x = 0 ↔ π₂ x = 0 := by
    refine Iff.trans ?_ (HopfIdeal.mem_kerOfSurjective _ h₂)
    refine Iff.trans ?_ (SetLike.ext_iff.mp hg x)
    refine Iff.trans ?_ HopfIdeal.mem_conjugate.symm
    rw [HopfIdeal.mem_kerOfSurjective, ← hc]
    rfl
  obtain ⟨j, hj⟩ := exists_reindexTorus_eq (π₁ := π₁.comp c.toBialgHom) (h₁.comp c.surjective) h₂ hker
  refine ⟨g, j, fun x ↦ ?_⟩
  rw [← hj, ← hc]
  rfl

end Reindex

/-! ### Automorphisms of the scalars -/

section ActsThrough

variable {F K A : Type u} [Field F] [Field K] [Algebra F K] [CommRing A] [HopfAlgebra F A]

/-- **The action of an automorphism of the scalars on the characters of a subgroup.** Let `π` be a parametrization of a
diagonalizable subgroup over `K` of a group that is defined over `F`. The automorphism `σ` of `K` over `F` acts on the
characters through `r` if the restriction of `σ • x` to the subgroup is obtained from the restriction of `x` by applying
`σ` to the coefficients and `r` to the characters. -/
def ActsThrough {M : Type u} [CommGroup M] (σ : K ≃ₐ[F] K) (π : K ⊗[F] A →ₐc[K] MonoidAlgebra K M) (r : M ≃* M) :
    Prop :=
  ∀ x : K ⊗[F] A, π (σ • x) = MonoidAlgebra.domCongr K K r (MonoidAlgebra.mapRingHom M (σ : K →+* K) (π x))

/-- The action on the characters after renaming the characters. -/
theorem ActsThrough.reindexTorus {M N : Type u} [CommGroup M] [CommGroup N] {σ : K ≃ₐ[F] K}
    {π : K ⊗[F] A →ₐc[K] MonoidAlgebra K M} {r : M ≃* M} (h : ActsThrough σ π r) (j : M ≃* N) :
    ActsThrough σ (reindexTorus π j) ((j.symm.trans r).trans j) := by
  intro x
  rw [reindexTorus_apply, reindexTorus_apply, h, MonoidAlgebra.mapRingHom_domCongr, domCongr_domCongr,
    domCongr_domCongr]
  congr 2
  ext m
  simp

/-- The action on the characters can be checked on functions that span the coordinate algebra. -/
theorem actsThrough_of_span {M : Type u} [CommGroup M] {σ : K ≃ₐ[F] K} {π : K ⊗[F] A →ₐc[K] MonoidAlgebra K M}
    {r : M ≃* M} {S : Set (K ⊗[F] A)} (hS : Submodule.span K S = ⊤)
    (h : ∀ x ∈ S, π (σ • x) = MonoidAlgebra.domCongr K K r (MonoidAlgebra.mapRingHom M (σ : K →+* K) (π x))) :
    ActsThrough σ π r := by
  intro x
  have hx : x ∈ Submodule.span K S := hS ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero =>
    have h0 : σ • (0 : K ⊗[F] A) = 0 := smul_zero σ
    rw [h0]
    simp
  | add x y _ _ hx hy => rw [ScalarAut.smul_add_tensor, map_add, map_add, map_add, map_add, hx, hy]
  | smul a x _ hx =>
    rw [ScalarAut.smul_smulₛₗ]
    have h₁ : π (σ a • σ • x) = σ a • π (σ • x) := map_smul π _ _
    have h₂ : π (a • x) = a • π x := map_smul π _ _
    rw [h₁, h₂, hx, MonoidAlgebra.mapRingHom_smul, map_smul]
    rfl

/-- An automorphism of the scalars carries conjugation by a point to conjugation by its image. -/
theorem pointConjugationAlgHom_smul (σ : K ≃ₐ[F] K) (g : WithConv (K ⊗[F] A →ₐ[K] K)) (x : K ⊗[F] A) :
    HopfAlgebra.pointConjugationAlgHom ((SemilinearAut.standard A σ).toPointsAut g) (σ • x) =
      σ • HopfAlgebra.pointConjugationAlgHom g x := by
  have h := CommHopfAlgCat.scalarConj_innerConjugation (H := _root_.CommHopfAlgCat.of F A) σ g (𝟙 _)
  have hid : (_root_.CommHopfAlgCat.Hom.hom
      (𝟙 (CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of F A)))).scalarConj σ =
        _root_.CommHopfAlgCat.Hom.hom (𝟙 (CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of F A))) := by
    rw [TauCeti.CommHopfAlgCat.hom_id_eq_bialgHom_id, AlgEquiv.scalarConj_bialgHom_id]
  rw [Category.comp_id, hid, _root_.CommHopfAlgCat.ofHom_hom, Category.comp_id] at h
  have h' := DFunLike.congr_fun (congrArg BialgHom.toAlgHom h) (σ • x)
  rw [CommHopfAlgCat.innerConjugationIso_hom_toAlgHom] at h'
  refine h'.symm.trans ((BialgHom.scalarConj_apply σ _ (σ • x)).trans ?_)
  refine congrArg (σ • ·) ((congrArg _ (inv_smul_smul σ x)).trans ?_)
  exact DFunLike.congr_fun (CommHopfAlgCat.innerConjugationIso_hom_toAlgHom (R := K)
    (CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of F A)) g) x

/-- **The action on the characters depends on the parametrization only up to the Weyl group.** Let `π₂` be the
parametrization `π₁` conjugated by the point `g`, with characters renamed along `j`. If `σ` acts on the characters
through `r₁` and `r₂`, then `r₁⁻¹ ∘ j⁻¹ ∘ r₂ ∘ j` belongs to the Weyl group of the first subgroup: it is induced by the
point `g⁻¹ · σ⁻¹(g)`. -/
theorem ActsThrough.mem_weylGroup {M₁ M₂ : Type u} [CommGroup M₁] [CommGroup M₂] {σ : K ≃ₐ[F] K}
    {π₁ : K ⊗[F] A →ₐc[K] MonoidAlgebra K M₁} {π₂ : K ⊗[F] A →ₐc[K] MonoidAlgebra K M₂} {r₁ : M₁ ≃* M₁} {r₂ : M₂ ≃* M₂}
    (h₁ : ActsThrough σ π₁ r₁) (h₂ : ActsThrough σ π₂ r₂) (hπ₁ : Function.Surjective π₁)
    {g : WithConv (K ⊗[F] A →ₐ[K] K)} {j : M₁ ≃* M₂}
    (hj : ∀ x, Functoriality.reindexTorus π₁ j (HopfAlgebra.pointConjugationAlgHom g x) = π₂ x) :
    ((j.trans r₂).trans j.symm).trans r₁.symm ∈ BialgHom.weylGroup π₁ hπ₁ := by
  -- the point `σ⁻¹(g)`
  let g' : WithConv (K ⊗[F] A →ₐ[K] K) := (SemilinearAut.standard A σ).toPointsAut.symm g
  have hg' (x : K ⊗[F] A) : HopfAlgebra.pointConjugationAlgHom g (σ • x) =
      σ • HopfAlgebra.pointConjugationAlgHom g' x := by
    rw [← pointConjugationAlgHom_smul, MulEquiv.apply_symm_apply]
  -- compute the restriction of `σ • x` to the second subgroup in two ways
  simp only [reindexTorus_apply] at hj
  have key (x : K ⊗[F] A) : MonoidAlgebra.domCongr K K (r₁.trans j) (π₁ (HopfAlgebra.pointConjugationAlgHom g' x)) =
      MonoidAlgebra.domCongr K K (j.trans r₂) (π₁ (HopfAlgebra.pointConjugationAlgHom g x)) := by
    refine MonoidAlgebra.mapRingHom_injective (f := (σ : K →+* K)) σ.injective ?_
    rw [MonoidAlgebra.mapRingHom_domCongr, MonoidAlgebra.mapRingHom_domCongr, ← domCongr_domCongr, ← domCongr_domCongr,
      ← h₁, ← hg', hj, h₂, ← hj, MonoidAlgebra.mapRingHom_domCongr]
  refine (BialgHom.mem_weylGroup_iff ..).mpr ⟨(g⁻¹ * g')⁻¹, AlgHom.ext fun x ↦ ?_⟩
  have h := key (HopfAlgebra.pointConjugationAlgHom g⁻¹ x)
  rw [← AlgHom.comp_apply (HopfAlgebra.pointConjugationAlgHom g), ← HopfAlgebra.pointConjugationAlgHom_mul,
    ← AlgHom.comp_apply (HopfAlgebra.pointConjugationAlgHom g'), ← HopfAlgebra.pointConjugationAlgHom_mul,
    inv_mul_cancel, HopfAlgebra.pointConjugationAlgHom_one, AlgHom.id_apply] at h
  rw [inv_inv]
  refine (MonoidAlgebra.domCongr K K (r₁.trans j)).injective (h.trans ?_)
  refine Eq.trans ?_ (domCongr_domCongr ..).symm
  congr 2
  ext m
  simp

end ActsThrough

/-! ### Subgroups that are defined over the small field -/

section CharacterCoordinate

variable {F K A B X : Type u} [Field F] [Field K] [Algebra F K] [CommRing A] [HopfAlgebra F A] [CommRing B]
  [HopfAlgebra F B] [AddCommGroup X]

/-- **A subgroup that is defined over `F` and diagonalizable over `K`, parametrized by its characters over `K`.** The
characters are identified with a group `X`, in additive notation, by `c`. -/
noncomputable def characterCoordinate (f : A →ₐc[F] B)
    (hK : Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[F] B))) = ⊤)
    (c : GroupLike K (K ⊗[F] B) ≃* Multiplicative X) : K ⊗[F] A →ₐc[K] MonoidAlgebra K (Multiplicative X) :=
  reindexTorus (f.characterRestriction hK) c

variable {f : A →ₐc[F] B} {hK : Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[F] B))) = ⊤}
  {c : GroupLike K (K ⊗[F] B) ≃* Multiplicative X}

/-- The parametrization of a closed subgroup by its characters is surjective. -/
theorem characterCoordinate_surjective (hf : Function.Surjective f) :
    Function.Surjective (characterCoordinate f hK c) :=
  reindexTorus_surjective (BialgHom.characterRestriction_surjective hK hf) c

/-- The functions that vanish on the parametrized subgroup are those that vanish on the given one. -/
theorem characterCoordinate_eq_zero_iff (a : K ⊗[F] A) :
    characterCoordinate f hK c a = 0 ↔ Bialgebra.TensorProduct.map (BialgHom.id K K) f a = 0 := by
  rw [characterCoordinate, reindexTorus_eq_zero_iff, BialgHom.characterRestriction_eq_iff, map_zero]

/-- The weights of the subgroup on the Lie algebra. -/
theorem mem_nontrivialAdjointWeights_characterCoordinate_iff [Algebra.FiniteType F A] (χ : GroupLike K (K ⊗[F] B)) :
    c χ ∈ Derivation.nontrivialAdjointWeights (characterCoordinate f hK c :) ↔
      χ ∈ Derivation.nontrivialAdjointWeights (f.characterRestriction hK) :=
  mem_nontrivialAdjointWeights_reindexTorus_iff ..

/-- The Weyl group of the subgroup. -/
theorem mem_weylGroup_characterCoordinate (hf : Function.Surjective f) {r : MulAut (Multiplicative X)}
    {w : MulAut (GroupLike K (K ⊗[F] B))}
    (hw : w ∈ BialgHom.weylGroup (f.characterRestriction hK) (BialgHom.characterRestriction_surjective hK hf))
    (h : ∀ χ, c (w χ) = r (c χ)) :
    r ∈ BialgHom.weylGroup (characterCoordinate f hK c :) (characterCoordinate_surjective hf) := by
  have h' := conj_mem_weylGroup_reindexTorus (BialgHom.characterRestriction_surjective hK hf) c hw
  have hr : r = (c.symm.trans w).trans c := MulEquiv.ext fun m ↦ by simp [h]
  rw [hr]
  exact h'

/-- An automorphism of the scalars acts on the characters by its action on group-like elements. -/
private theorem actsThrough_characterRestriction (σ : K ≃ₐ[F] K) :
    ActsThrough σ (f.characterRestriction hK)
      (MulDistribMulAction.toMulAut (K ≃ₐ[F] K) (GroupLike K (K ⊗[F] B)) σ) := by
  intro x
  rw [BialgHom.characterRestriction_eq_iff]
  have hx : Bialgebra.TensorProduct.map (BialgHom.id K K) f (σ • x) =
      σ • Bialgebra.TensorProduct.map (BialgHom.id K K) f x :=
    (BialgHom.scalarConj_eq_self_iff σ _).mp (BialgHom.scalarConj_baseChange σ f) x
  rw [hx, (BialgHom.characterRestriction_eq_iff f hK).mp rfl]
  generalize f.characterRestriction hK x = y
  induction y using MonoidAlgebra.induction_linear with
  | zero =>
    simp only [map_zero]
    exact smul_zero σ
  | add y z hy hz => simp only [map_add, ScalarAut.smul_add_tensor, hy, hz]
  | single χ a =>
    rw [MonoidAlgebra.mapRingHom_single, MonoidAlgebra.domCongr_single, GroupLike.liftGroupLikeBialgHom_single,
      GroupLike.liftGroupLikeBialgHom_single]
    exact (ScalarAut.smul_smulₛₗ σ a χ.val).trans (congrArg _ (ScalarAut.val_smul σ χ).symm)

/-- An automorphism of the scalars acts on the parametrized subgroup through its action on the characters. -/
theorem actsThrough_characterCoordinate (σ : K ≃ₐ[F] K) {r : Multiplicative X ≃* Multiplicative X}
    (hr : ∀ χ, c (σ • χ) = r (c χ)) : ActsThrough σ (characterCoordinate f hK c :) r := by
  have h := (actsThrough_characterRestriction (f := f) (hK := hK) σ).reindexTorus c
  have hr' : r = (c.symm.trans (MulDistribMulAction.toMulAut (K ≃ₐ[F] K) (GroupLike K (K ⊗[F] B)) σ)).trans c :=
    MulEquiv.ext fun m ↦ by simp [hr]
  rw [hr']
  exact h

end CharacterCoordinate

end Functoriality
