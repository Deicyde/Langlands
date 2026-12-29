/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.WeylGroupOrder
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
public import TauCeti.LinearAlgebra.SymmetricAlgebra.GradedMap
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
public import TauCeti.RingTheory.MvPolynomial.Dominant
public import TauCeti.RingTheory.MvPolynomial.Matrix.Exponential
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The Chevalley restriction theorem on the Chevalley Lie algebra

For a finite reduced root datum `P : RootPairing ι ℤ X Y` with Chevalley constants `c : P.ChevalleyConstants`, a base
`b : P.Base`, and a field `K` of characteristic `p` not dividing `Nat.card P.weylGroup` (including `p = 0`), this file
develops piece `4.8b` of Theorem 4.8 (page 48) on the Lie algebra `K ⊗[ℤ] ChevalleyLieAlgebra c` and on every standard
Levi subalgebra `leviSubalgebra K c b J` (`J : Set b.support`):

* **Polynomial functions and restriction (`PolyFun`, `chevalleyRestrict`, `leviChevalleyRestrict`)**: polynomial
  functions on a `K`-module `V` are modeled by `SymmetricAlgebra K (Module.Dual K V)`, functorially pulled back along
  the Cartan inclusion `cartanInclusion K c : K ⊗[ℤ] Y →ₗ[K] K ⊗[ℤ] ChevalleyLieAlgebra c` and its Levi refinement
  `leviCartanInclusion K c b J : K ⊗[ℤ] Y →ₗ[K] leviSubalgebra K c b J`.
* **Well-definedness into Weyl invariants**: invariance under the maximal torus and the truncated root-group
  exponentials `rootExp K c i s = ∑_{n < 4} (n.factorial : K)⁻¹ • ad(s ⊗ₜ root c i) ^ n` implies invariance of the
  Cartan restriction under `P.weylGroup` (respectively the standard parabolic Weyl subgroup
  `W_J = (TauCeti.weylCoxeterSystem P b).parabolic J`), via the reflection operators
  `rootExp K c i 1 ∘ₗ rootExp K c (P.reflectionPerm i i) (-1) ∘ₗ rootExp K c i 1`.
* **Injectivity in all degrees**: when `K` is infinite (in particular algebraically closed) and
  `¬ p ∣ Nat.card P.weylGroup`, `chevalleyRestrict` and `leviChevalleyRestrict` are injective on group-invariant
  polynomial functions of arbitrary degree, proved via Jacobian surjectivity of the ordered root-exponential
  parametrization `List.expProdPoly` at a regular Cartan element.
* **Induced homomorphisms, Levi compatibility, and low-degree surjectivity (`0`, `1`, `2`, and `≤ 2`)**: over every
  field `K` with `¬ p ∣ Nat.card P.weylGroup`, restriction induces `K`-algebra homomorphisms
  `chevalleyRestrictHom : groupInvariants K c →ₐ[K] weylInvariants K P` and
  `leviChevalleyRestrictHom : leviGroupInvariants K c b J →ₐ[K] leviWeylInvariants K P b J` commuting with Levi
  restriction, and lifts every homogeneous degree-`0` and degree-`1` invariant (on `K ⊗[ℤ] ChevalleyLieAlgebra c` and
  every `leviSubalgebra K c b J`) as well as every homogeneous degree-`2` quadratic and filtered degree-`≤ 2` Weyl
  invariant on `K ⊗[ℤ] ChevalleyLieAlgebra c` via `InvariantLieForm`.
* **All-degree algebra isomorphisms (`AlgEquiv`)**: Chevalley restriction is a full `K`-algebra isomorphism in all
  degrees for root-free data (`[IsEmpty ι]`), maximal-torus Levi subalgebras (`J = ∅`), every rank-one `sl₂` Levi
  subalgebra (`J = {j}`, `j : b.support`), and every root datum of semisimple rank at most `1`
  (`[Subsingleton b.support]`).
-/

@[expose] public section

open scoped Matrix TensorProduct
open Module
open RootPairing (ChevalleyLieAlgebra)
open RootPairing.ChevalleyLieAlgebra (baseChangeEquiv)

namespace Functoriality

/-! ### Polynomial functions on a module -/

/-- The `K`-algebra of polynomial functions on a `K`-module `V`, modeled as the symmetric algebra of the linear dual
`Module.Dual K V`. -/
abbrev PolyFun (K V : Type*) [CommSemiring K] [AddCommMonoid V] [Module K V] : Type _ :=
  SymmetricAlgebra K (Module.Dual K V)

/-- Pointwise evaluation of a polynomial function `p : PolyFun K V` at a vector `x : V`. -/
noncomputable def evalPoly {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V] (x : V) :
    PolyFun K V →ₐ[K] K :=
  SymmetricAlgebra.lift (Module.Dual.eval K V x)

/-- Evaluation of a linear generator `SymmetricAlgebra.ι K _ ψ` at `x` is `ψ x`. -/
@[simp]
theorem evalPoly_ι {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V] (x : V) (ψ : Module.Dual K V) :
    evalPoly x (SymmetricAlgebra.ι K (Module.Dual K V) ψ) = ψ x := by
  simp [evalPoly]

/-- Contravariant pullback (restriction) of polynomial functions along a `K`-linear map `f : U →ₗ[K] V`. -/
noncomputable def restrictPoly {K U V : Type*} [CommSemiring K] [AddCommMonoid U] [Module K U]
    [AddCommMonoid V] [Module K V] (f : U →ₗ[K] V) : PolyFun K V →ₐ[K] PolyFun K U :=
  SymmetricAlgebra.map K f.dualMap

/-- Pullback of a degree-one generator `SymmetricAlgebra.ι K _ ψ` along `f` is `ψ ∘ₗ f`. -/
@[simp]
theorem restrictPoly_ι {K U V : Type*} [CommSemiring K] [AddCommMonoid U] [Module K U]
    [AddCommMonoid V] [Module K V] (f : U →ₗ[K] V) (ψ : Module.Dual K V) :
    restrictPoly f (SymmetricAlgebra.ι K (Module.Dual K V) ψ) =
      SymmetricAlgebra.ι K (Module.Dual K U) (ψ ∘ₗ f) := by
  rw [restrictPoly, SymmetricAlgebra.map_apply_ι]
  rfl

/-- Evaluating a pulled-back polynomial function at `u` agrees with evaluating at `f u`. -/
@[simp]
theorem evalPoly_restrictPoly {K U V : Type*} [CommSemiring K] [AddCommMonoid U] [Module K U]
    [AddCommMonoid V] [Module K V] (f : U →ₗ[K] V) (u : U) (p : PolyFun K V) :
    evalPoly u (restrictPoly f p) = evalPoly (f u) p :=
  SymmetricAlgebra.lift_eval_map_dualMap K f u p

/-- Pullback along the identity linear map is the identity algebra homomorphism. -/
@[simp]
theorem restrictPoly_id {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V] :
    restrictPoly (LinearMap.id : V →ₗ[K] V) = AlgHom.id K (PolyFun K V) := by
  apply SymmetricAlgebra.algHom_ext
  ext ψ
  simp

/-- Contravariant composition law for polynomial pullback: `(restrictPoly f).comp (restrictPoly g) =
restrictPoly (g ∘ₗ f)`. -/
theorem restrictPoly_comp {K U V W : Type*} [CommSemiring K] [AddCommMonoid U] [Module K U]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] (f : U →ₗ[K] V) (g : V →ₗ[K] W) :
    (restrictPoly f).comp (restrictPoly g) = restrictPoly (g ∘ₗ f) := by
  rw [restrictPoly, restrictPoly, restrictPoly, SymmetricAlgebra.map_comp_map]
  rfl

/-- Pointwise form of `restrictPoly_comp`: `restrictPoly f (restrictPoly g p) = restrictPoly (g ∘ₗ f) p`. -/
theorem restrictPoly_restrictPoly {K U V W : Type*} [CommSemiring K] [AddCommMonoid U] [Module K U]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] (f : U →ₗ[K] V) (g : V →ₗ[K] W)
    (p : PolyFun K W) : restrictPoly f (restrictPoly g p) = restrictPoly (g ∘ₗ f) p :=
  AlgHom.congr_fun (restrictPoly_comp f g) p

/-- Two `restrictPoly` compositions agree whenever the underlying linear maps agree pointwise. -/
theorem restrictPoly_comp_eq {K U V W V' : Type*} [CommSemiring K] [AddCommMonoid U] [Module K U]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] [AddCommMonoid V'] [Module K V']
    (f₁ : U →ₗ[K] V) (g₁ : V →ₗ[K] W) (f₂ : U →ₗ[K] V') (g₂ : V' →ₗ[K] W)
    (h : ∀ u : U, g₁ (f₁ u) = g₂ (f₂ u)) (p : PolyFun K W) :
    restrictPoly f₁ (restrictPoly g₁ p) = restrictPoly f₂ (restrictPoly g₂ p) := by
  have hd : f₁.dualMap ∘ₗ g₁.dualMap = f₂.dualMap ∘ₗ g₂.dualMap := by
    ext ψ u
    exact congrArg ψ (h u)
  change ((restrictPoly f₁).comp (restrictPoly g₁)) p = ((restrictPoly f₂).comp (restrictPoly g₂)) p
  rw [restrictPoly, restrictPoly, restrictPoly, restrictPoly, SymmetricAlgebra.map_comp_map,
    SymmetricAlgebra.map_comp_map, hd]

/-- Pulling back a homogeneous polynomial function of degree `n` preserves homogeneous degree `n`. -/
theorem restrictPoly_mem_homogeneousSubmodule {K U V : Type*} [CommSemiring K] [AddCommMonoid U] [Module K U]
    [AddCommMonoid V] [Module K V] (f : U →ₗ[K] V) {n : ℕ} {p : PolyFun K V}
    (hp : p ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K V) n) :
    restrictPoly f p ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K U) n := by
  rw [restrictPoly, ← SymmetricAlgebra.gradedMap_apply]
  exact (SymmetricAlgebra.gradedMap K f.dualMap).map_mem hp

/-- Over an infinite field, two polynomial functions with equal evaluations at every vector are equal. -/
theorem polyFun_ext {K V : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V] {p q : PolyFun K V}
    (h : ∀ x : V, evalPoly x p = evalPoly x q) : p = q :=
  TauCeti.SymmetricAlgebra.eq_of_forall_lift_eval_eq h

/-- Over an infinite field, the union of finitely many proper subspaces cannot cover the ambient vector space: given
finitely many nonzero linear forms, some vector avoids all of their kernels simultaneously. -/
private theorem exists_forall_ne_zero {K U κ : Type*} [Field K] [Infinite K] [AddCommGroup U] [Module K U]
    [Finite κ] (ψ : κ → Module.Dual K U) (hψ : ∀ k, ψ k ≠ 0) : ∃ u : U, ∀ k, ψ k u ≠ 0 := by
  classical
  cases nonempty_fintype κ
  suffices ∀ s : Finset κ, ∃ u : U, ∀ k ∈ s, ψ k u ≠ 0 by
    obtain ⟨u, hu⟩ := this Finset.univ
    exact ⟨u, fun k ↦ hu k (Finset.mem_univ k)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hψ a)
    let bad : Finset K := (insert a s).image fun k ↦ -ψ k u * (ψ k v)⁻¹
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨u + t • v, fun k hk h0 ↦ ?_⟩
    rw [map_add, map_smul, smul_eq_mul] at h0
    rcases Finset.mem_insert.1 hk with rfl | hks
    · refine ht (Finset.mem_image.2 ⟨k, Finset.mem_insert_self k s, ?_⟩)
      have h1 : t = -ψ k u * (ψ k v)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hv]
        linear_combination h0
      exact h1.symm
    · by_cases hkv : ψ k v = 0
      · rw [hkv, mul_zero, add_zero] at h0
        exact hu k hks h0
      · refine ht (Finset.mem_image.2 ⟨k, Finset.mem_insert_of_mem hks, ?_⟩)
        have h1 : t = -ψ k u * (ψ k v)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hkv]
          linear_combination h0
        exact h1.symm

/-! ### Cartan inclusions, Levi restrictions, and group / Weyl invariant subalgebras -/

section Setup

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] (K : Type*) [Field K]
  {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants)

/-- The `K`-linear inclusion of the Cartan subalgebra `K ⊗[ℤ] Y` into `K ⊗[ℤ] ChevalleyLieAlgebra c`. -/
noncomputable def cartanInclusion : (K ⊗[ℤ] Y) →ₗ[K] (K ⊗[ℤ] ChevalleyLieAlgebra c) :=
  (ChevalleyLieAlgebra.cartan c).baseChange K

/-- Every Cartan vector belongs to every standard Levi subalgebra `leviSubalgebra K c b J`. -/
theorem cartanInclusion_mem_leviSubalgebra (b : P.Base) (J : Set b.support) (h : K ⊗[ℤ] Y) :
    cartanInclusion K c h ∈ leviSubalgebra K c b J := fun _ _ ↦ by
  simp [cartanInclusion]

/-- The `K`-linear inclusion of the Cartan subalgebra `K ⊗[ℤ] Y` into the standard Levi subalgebra
`leviSubalgebra K c b J`. -/
noncomputable def leviCartanInclusion (b : P.Base) (J : Set b.support) :
    (K ⊗[ℤ] Y) →ₗ[K] leviSubalgebra K c b J :=
  (cartanInclusion K c).codRestrict (leviSubalgebra K c b J).toSubmodule
    (cartanInclusion_mem_leviSubalgebra K c b J)

/-- The ambient `K`-linear inclusion of `leviSubalgebra K c b J` into `K ⊗[ℤ] ChevalleyLieAlgebra c`. -/
noncomputable def leviInclusion (b : P.Base) (J : Set b.support) :
    leviSubalgebra K c b J →ₗ[K] (K ⊗[ℤ] ChevalleyLieAlgebra c) :=
  (leviSubalgebra K c b J).toSubmodule.subtype

/-- The Levi Cartan inclusion followed by the ambient Levi inclusion equals `cartanInclusion`. -/
@[simp]
theorem leviInclusion_comp_leviCartanInclusion (b : P.Base) (J : Set b.support) :
    leviInclusion K c b J ∘ₗ leviCartanInclusion K c b J = cartanInclusion K c :=
  rfl

/-- Coercing `leviCartanInclusion K c b J h` to the ambient Lie algebra gives `cartanInclusion K c h`. -/
@[simp]
theorem coe_leviCartanInclusion (b : P.Base) (J : Set b.support) (h : K ⊗[ℤ] Y) :
    (leviCartanInclusion K c b J h : K ⊗[ℤ] ChevalleyLieAlgebra c) = cartanInclusion K c h :=
  rfl

/-- Under `baseChangeEquiv c K`, `cartanInclusion K c h` has coordinates `(h, 0)`. -/
@[simp]
theorem baseChangeEquiv_cartanInclusion (h : K ⊗[ℤ] Y) :
    baseChangeEquiv c K (cartanInclusion K c h) = (h, 0) :=
  ChevalleyLieAlgebra.baseChangeEquiv_cartan c K h

/-- Bracket of `cartanInclusion K c h` with a root vector `a ⊗ₜ root c i`. -/
theorem cartanInclusion_lie_root (h : K ⊗[ℤ] Y) (a : K) (i : ι) :
    ⁅cartanInclusion K c h, a ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i⁆ =
      ((P.root' i).baseChange K h * a) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i := by
  rw [cartanInclusion, ChevalleyLieAlgebra.baseChange_cartan_lie_root]

/-- The Chevalley restriction `K`-algebra homomorphism on polynomial functions, pulling back from
`K ⊗[ℤ] ChevalleyLieAlgebra c` to `K ⊗[ℤ] Y`. -/
noncomputable def chevalleyRestrict :
    PolyFun K (K ⊗[ℤ] ChevalleyLieAlgebra c) →ₐ[K] PolyFun K (K ⊗[ℤ] Y) :=
  restrictPoly (cartanInclusion K c)

/-- The Chevalley restriction `K`-algebra homomorphism for a standard Levi subalgebra `leviSubalgebra K c b J`,
pulling back polynomial functions from `leviSubalgebra K c b J` to `K ⊗[ℤ] Y`. -/
noncomputable def leviChevalleyRestrict (b : P.Base) (J : Set b.support) :
    PolyFun K (leviSubalgebra K c b J) →ₐ[K] PolyFun K (K ⊗[ℤ] Y) :=
  restrictPoly (leviCartanInclusion K c b J)

/-- Restriction of polynomial functions from `K ⊗[ℤ] ChevalleyLieAlgebra c` to `leviSubalgebra K c b J`. -/
noncomputable def leviAmbientRestrict (b : P.Base) (J : Set b.support) :
    PolyFun K (K ⊗[ℤ] ChevalleyLieAlgebra c) →ₐ[K] PolyFun K (leviSubalgebra K c b J) :=
  restrictPoly (leviInclusion K c b J)

/-- Restricting from `K ⊗[ℤ] ChevalleyLieAlgebra c` to a Levi subalgebra and then to `K ⊗[ℤ] Y` equals
`chevalleyRestrict K c`. -/
@[simp]
theorem leviChevalleyRestrict_comp_leviAmbientRestrict (b : P.Base) (J : Set b.support) :
    (leviChevalleyRestrict K c b J).comp (leviAmbientRestrict K c b J) = chevalleyRestrict K c :=
  restrictPoly_comp (leviCartanInclusion K c b J) (leviInclusion K c b J)

variable {K} in
/-- The linear action of a maximal-torus point `τ : Multiplicative X →* Kˣ` on `K ⊗[ℤ] ChevalleyLieAlgebra c`:
it fixes `K ⊗[ℤ] Y` pointwise and scales each root vector `e_i` by `τ(α_i)`. -/
noncomputable def torusEnd (τ : Multiplicative X →* Kˣ) :
    Module.End K (K ⊗[ℤ] ChevalleyLieAlgebra c) := by
  classical
  exact (baseChangeEquiv c K).symm.toLinearMap ∘ₗ
    LinearMap.prodMap (LinearMap.id : (K ⊗[ℤ] Y) →ₗ[K] (K ⊗[ℤ] Y))
      (Finsupp.linearCombination K fun i ↦ Finsupp.single i (τ (.ofAdd (P.root i)) : K)) ∘ₗ
    (baseChangeEquiv c K).toLinearMap

variable {K}

/-- Coordinates of `torusEnd c τ x` under `baseChangeEquiv c K`. -/
theorem baseChangeEquiv_torusEnd_snd (τ : Multiplicative X →* Kˣ) (x : K ⊗[ℤ] ChevalleyLieAlgebra c) (i : ι) :
    (baseChangeEquiv c K (torusEnd c τ x)).2 i =
      (baseChangeEquiv c K x).2 i * (τ (.ofAdd (P.root i)) : K) := by
  classical
  have := Fintype.ofFinite ι
  simp [torusEnd, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Finsupp.single_apply]

/-- Toral coordinate of `torusEnd c τ x` under `baseChangeEquiv c K`. -/
@[simp]
theorem baseChangeEquiv_torusEnd_fst (τ : Multiplicative X →* Kˣ) (x : K ⊗[ℤ] ChevalleyLieAlgebra c) :
    (baseChangeEquiv c K (torusEnd c τ x)).1 = (baseChangeEquiv c K x).1 := by
  simp [torusEnd]

/-- On Cartan elements, `torusEnd c τ` acts as the identity. -/
@[simp]
theorem torusEnd_cartanInclusion (τ : Multiplicative X →* Kˣ) (h : K ⊗[ℤ] Y) :
    torusEnd c τ (cartanInclusion K c h) = cartanInclusion K c h := by
  apply (baseChangeEquiv c K).injective
  refine Prod.ext (by simp) (Finsupp.ext fun i ↦ ?_)
  rw [baseChangeEquiv_torusEnd_snd]
  simp [cartanInclusion]

/-- On integral Cartan generators `1 ⊗ₜ cartan c y`, `torusEnd c τ` acts as the identity. -/
@[simp]
theorem torusEnd_tmul_cartan (τ : Multiplicative X →* Kˣ) (y : Y) :
    torusEnd c τ ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y) =
      (1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y := by
  simpa [cartanInclusion] using torusEnd_cartanInclusion c τ ((1 : K) ⊗ₜ[ℤ] y)

/-- On root vectors `a ⊗ₜ root c i`, `torusEnd c τ` scales by `τ(α_i)`. -/
@[simp]
theorem torusEnd_tmul_root (τ : Multiplicative X →* Kˣ) (a : K) (i : ι) :
    torusEnd c τ (a ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) =
      (τ (.ofAdd (P.root i)) : K) • (a ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) := by
  classical
  apply (baseChangeEquiv c K).injective
  refine Prod.ext (by simp) (Finsupp.ext fun j ↦ ?_)
  rw [baseChangeEquiv_torusEnd_snd]
  rcases eq_or_ne j i with rfl | hji
  · simp [mul_comm]
  · simp [hji.symm]

/-- The torus action preserves every standard Levi subalgebra `leviSubalgebra K c b J`. -/
theorem torusEnd_mem_leviSubalgebra (b : P.Base) (J : Set b.support) (τ : Multiplicative X →* Kˣ)
    {x : K ⊗[ℤ] ChevalleyLieAlgebra c} (hx : x ∈ leviSubalgebra K c b J) :
    torusEnd c τ x ∈ leviSubalgebra K c b J := by
  intro i hi
  rw [baseChangeEquiv_torusEnd_snd, hx i hi, zero_mul]

/-- The restricted torus action on `leviSubalgebra K c b J`. -/
noncomputable def leviTorusEnd (b : P.Base) (J : Set b.support) (τ : Multiplicative X →* Kˣ) :
    Module.End K (leviSubalgebra K c b J) :=
  ((torusEnd c τ).comp (leviInclusion K c b J)).codRestrict (leviSubalgebra K c b J).toSubmodule
    fun x ↦ torusEnd_mem_leviSubalgebra c b J τ x.2

variable (K) in
/-- The truncated root-group exponential `∑_{n < 4} (n.factorial : K)⁻¹ • ad(s ⊗ₜ root c i) ^ n` acting on
`K ⊗[ℤ] ChevalleyLieAlgebra c`, matching `isOrthogonal_exp_ad_root` and
`exists_isOrthogonal_of_not_dvd_card_weylGroup`. -/
noncomputable def rootExp (i : ι) (s : K) : Module.End K (K ⊗[ℤ] ChevalleyLieAlgebra c) :=
  ∑ n ∈ Finset.range 4, (n.factorial : K)⁻¹ •
    LieAlgebra.ad K (K ⊗[ℤ] ChevalleyLieAlgebra c) (s ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) ^ n

/-- Every root vector `s ⊗ₜ root c i` of a Levi root `i ∈ TauCeti.leviRoots P b J` belongs to
`leviSubalgebra K c b J`. -/
theorem tmul_root_mem_leviSubalgebra {b : P.Base} {J : Set b.support} {i : ι}
    (hi : i ∈ TauCeti.leviRoots P b J) (s : K) :
    s ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i ∈ leviSubalgebra K c b J := by
  classical
  intro j hj
  have hij : i ≠ j := by rintro rfl; exact hj hi
  simp [hij]

/-- For a Levi root `i ∈ TauCeti.leviRoots P b J`, `rootExp K c i s` preserves `leviSubalgebra K c b J`. -/
theorem rootExp_mem_leviSubalgebra {b : P.Base} {J : Set b.support} {i : ι}
    (hi : i ∈ TauCeti.leviRoots P b J) (s : K) {x : K ⊗[ℤ] ChevalleyLieAlgebra c}
    (hx : x ∈ leviSubalgebra K c b J) : rootExp K c i s x ∈ leviSubalgebra K c b J := by
  have hpow (n : ℕ) :
      (LieAlgebra.ad K (K ⊗[ℤ] ChevalleyLieAlgebra c) (s ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) ^ n) x ∈
        leviSubalgebra K c b J := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
      exact (leviSubalgebra K c b J).lie_mem (tmul_root_mem_leviSubalgebra c hi s) ih
  rw [rootExp, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (hpow n)

variable (K) in
/-- The restricted root-group exponential on `leviSubalgebra K c b J` for a Levi root
`i ∈ TauCeti.leviRoots P b J`. -/
noncomputable def leviRootExp (b : P.Base) (J : Set b.support) {i : ι}
    (hi : i ∈ TauCeti.leviRoots P b J) (s : K) : Module.End K (leviSubalgebra K c b J) :=
  ((rootExp K c i s).comp (leviInclusion K c b J)).codRestrict (leviSubalgebra K c b J).toSubmodule
    fun x ↦ rootExp_mem_leviSubalgebra c hi s x.2

/-- Coercing `leviRootExp` back to the ambient Lie algebra agrees with `rootExp`. -/
@[simp]
theorem coe_leviRootExp_apply (b : P.Base) (J : Set b.support) {i : ι}
    (hi : i ∈ TauCeti.leviRoots P b J) (s : K) (x : leviSubalgebra K c b J) :
    (leviRootExp K c b J hi s x : K ⊗[ℤ] ChevalleyLieAlgebra c) = rootExp K c i s x :=
  rfl

/-- Inside `leviSubalgebra K c b J`, `leviRootExp K c b J hi s` coincides with the truncated exponential of the
intrinsic adjoint operator `LieAlgebra.ad K (leviSubalgebra K c b J) ⟨s ⊗ₜ root c i, _⟩`. -/
theorem leviRootExp_eq_sum_ad (b : P.Base) (J : Set b.support) {i : ι}
    (hi : i ∈ TauCeti.leviRoots P b J) (s : K) :
    leviRootExp K c b J hi s =
      ∑ n ∈ Finset.range 4, (n.factorial : K)⁻¹ •
        LieAlgebra.ad K (leviSubalgebra K c b J) ⟨s ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i,
          tmul_root_mem_leviSubalgebra c hi s⟩ ^ n := by
  ext x
  have hpow (n : ℕ) :
      (LieAlgebra.ad K (K ⊗[ℤ] ChevalleyLieAlgebra c) (s ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) ^ n) x =
        ((LieAlgebra.ad K (leviSubalgebra K c b J) ⟨s ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i,
          tmul_root_mem_leviSubalgebra c hi s⟩ ^ n) x : K ⊗[ℤ] ChevalleyLieAlgebra c) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LieAlgebra.ad_apply, LieAlgebra.ad_apply]
      exact congrArg (⁅s ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i, ·⁆) ih
  simp only [coe_leviRootExp_apply, rootExp, LinearMap.sum_apply, LinearMap.smul_apply,
    AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg ((n.factorial : K)⁻¹ • ·) (hpow n)

variable (K) in
/-- The `K`-subalgebra of polynomial functions on `K ⊗[ℤ] ChevalleyLieAlgebra c` that are invariant under the maximal
torus and all root-group exponentials. -/
noncomputable def groupInvariants : Subalgebra K (PolyFun K (K ⊗[ℤ] ChevalleyLieAlgebra c)) where
  carrier := {p | (∀ τ, restrictPoly (torusEnd c τ) p = p) ∧ ∀ i s, restrictPoly (rootExp K c i s) p = p}
  mul_mem' {p q} hp hq := ⟨fun τ ↦ by rw [map_mul, hp.1 τ, hq.1 τ], fun i s ↦ by rw [map_mul, hp.2 i s, hq.2 i s]⟩
  one_mem' := ⟨fun _ ↦ map_one _, fun _ _ ↦ map_one _⟩
  add_mem' {p q} hp hq := ⟨fun τ ↦ by rw [map_add, hp.1 τ, hq.1 τ], fun i s ↦ by rw [map_add, hp.2 i s, hq.2 i s]⟩
  zero_mem' := ⟨fun _ ↦ map_zero _, fun _ _ ↦ map_zero _⟩
  algebraMap_mem' r := ⟨fun _ ↦ AlgHom.commutes _ r, fun _ _ ↦ AlgHom.commutes _ r⟩

/-- Membership in `groupInvariants K c`. -/
theorem mem_groupInvariants {p : PolyFun K (K ⊗[ℤ] ChevalleyLieAlgebra c)} :
    p ∈ groupInvariants K c ↔
      (∀ τ, restrictPoly (torusEnd c τ) p = p) ∧ ∀ i s, restrictPoly (rootExp K c i s) p = p :=
  Iff.rfl

variable (K) in
/-- The `K`-subalgebra of polynomial functions on `leviSubalgebra K c b J` that are invariant under the maximal torus
and all root-group exponentials of Levi roots `i ∈ TauCeti.leviRoots P b J`. -/
noncomputable def leviGroupInvariants (b : P.Base) (J : Set b.support) :
    Subalgebra K (PolyFun K (leviSubalgebra K c b J)) where
  carrier := {p | (∀ τ, restrictPoly (leviTorusEnd c b J τ) p = p) ∧
    ∀ i (hi : i ∈ TauCeti.leviRoots P b J) s, restrictPoly (leviRootExp K c b J hi s) p = p}
  mul_mem' {p q} hp hq := ⟨fun τ ↦ by rw [map_mul, hp.1 τ, hq.1 τ],
    fun i hi s ↦ by rw [map_mul, hp.2 i hi s, hq.2 i hi s]⟩
  one_mem' := ⟨fun _ ↦ map_one _, fun _ _ _ ↦ map_one _⟩
  add_mem' {p q} hp hq := ⟨fun τ ↦ by rw [map_add, hp.1 τ, hq.1 τ],
    fun i hi s ↦ by rw [map_add, hp.2 i hi s, hq.2 i hi s]⟩
  zero_mem' := ⟨fun _ ↦ map_zero _, fun _ _ _ ↦ map_zero _⟩
  algebraMap_mem' r := ⟨fun _ ↦ AlgHom.commutes _ r, fun _ _ _ ↦ AlgHom.commutes _ r⟩

/-- Membership in `leviGroupInvariants K c b J`. -/
theorem mem_leviGroupInvariants (b : P.Base) (J : Set b.support) {p : PolyFun K (leviSubalgebra K c b J)} :
    p ∈ leviGroupInvariants K c b J ↔
      (∀ τ, restrictPoly (leviTorusEnd c b J τ) p = p) ∧
        ∀ i (hi : i ∈ TauCeti.leviRoots P b J) s, restrictPoly (leviRootExp K c b J hi s) p = p :=
  Iff.rfl

/-- Restricting a `G`-invariant polynomial function from `K ⊗[ℤ] ChevalleyLieAlgebra c` to `leviSubalgebra K c b J`
yields an `M_J`-invariant polynomial function. -/
theorem leviAmbientRestrict_mem_leviGroupInvariants (b : P.Base) (J : Set b.support)
    {p : PolyFun K (K ⊗[ℤ] ChevalleyLieAlgebra c)} (hp : p ∈ groupInvariants K c) :
    leviAmbientRestrict K c b J p ∈ leviGroupInvariants K c b J := by
  refine ⟨fun τ ↦ ?_, fun i hi s ↦ ?_⟩
  · have hcomp : leviInclusion K c b J ∘ₗ leviTorusEnd c b J τ = torusEnd c τ ∘ₗ leviInclusion K c b J := rfl
    rw [leviAmbientRestrict, ← AlgHom.comp_apply, restrictPoly_comp, hcomp, ← restrictPoly_comp, AlgHom.comp_apply,
      hp.1 τ]
  · have hcomp : leviInclusion K c b J ∘ₗ leviRootExp K c b J hi s = rootExp K c i s ∘ₗ leviInclusion K c b J := rfl
    rw [leviAmbientRestrict, ← AlgHom.comp_apply, restrictPoly_comp, hcomp, ← restrictPoly_comp, AlgHom.comp_apply,
      hp.2 i s]

variable (K P) in
/-- The linear representation of `P.weylGroup` on the Cartan subalgebra `K ⊗[ℤ] Y`, acting via
`P.weylGroupMulEquivCoreflectionGroup` (`w ↦ (w : P.Aut).coweightEquiv.symm`). -/
noncomputable def weylTorusRep : Representation K P.weylGroup (K ⊗[ℤ] Y) :=
  (Module.End.baseChangeHom ℤ K Y).toMonoidHom.comp
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      ((Subgroup.closure (Set.range P.coreflection)).subtype.comp
        P.weylGroupMulEquivCoreflectionGroup.toMonoidHom))

omit [Finite ι] in
/-- Applying `weylTorusRep K P w` agrees with base-changing `(P.weylGroupMulEquivCoreflectionGroup w : Y ≃ₗ[ℤ] Y)`. -/
theorem weylTorusRep_apply (w : P.weylGroup) (h : K ⊗[ℤ] Y) :
    weylTorusRep K P w h = (P.weylGroupMulEquivCoreflectionGroup w : Y ≃ₗ[ℤ] Y).toLinearMap.baseChange K h :=
  rfl

omit [Finite ι] in
/-- On a reflection generator `weylGroup.ofIdx P i`, `weylTorusRep` acts by the scalar-extended coreflection
`(P.coreflection i).toLinearMap.baseChange K`. -/
theorem weylTorusRep_ofIdx (i : ι) :
    weylTorusRep K P (RootPairing.weylGroup.ofIdx P i) = (P.coreflection i).toLinearMap.baseChange K := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a y
  change a ⊗ₜ[ℤ] (P.weylGroupMulEquivCoreflectionGroup (RootPairing.weylGroup.ofIdx P i) : Y ≃ₗ[ℤ] Y) y =
    a ⊗ₜ[ℤ] P.coreflection i y
  rw [RootPairing.coe_weylGroupMulEquivCoreflectionGroup_apply]
  congr 1
  exact (RootPairing.Equiv.reflection P i).coweightEquiv.symm_apply_eq.2 (by simp)

omit [Finite ι] in
/-- Pointwise action of `weylTorusRep K P (weylGroup.ofIdx P i)` on `K ⊗[ℤ] Y`. -/
@[simp]
theorem weylTorusRep_ofIdx_apply (i : ι) (h : K ⊗[ℤ] Y) :
    weylTorusRep K P (RootPairing.weylGroup.ofIdx P i) h = (P.coreflection i).toLinearMap.baseChange K h :=
  LinearMap.congr_fun (weylTorusRep_ofIdx i) h

variable (K P) in
/-- The `K`-subalgebra of `P.weylGroup`-invariant polynomial functions on `K ⊗[ℤ] Y`. -/
noncomputable def weylInvariants : Subalgebra K (PolyFun K (K ⊗[ℤ] Y)) where
  carrier := {q | ∀ w : P.weylGroup, restrictPoly (weylTorusRep K P w) q = q}
  mul_mem' {p q} hp hq w := by rw [map_mul, hp w, hq w]
  one_mem' _ := map_one _
  add_mem' {p q} hp hq w := by rw [map_add, hp w, hq w]
  zero_mem' _ := map_zero _
  algebraMap_mem' r _ := AlgHom.commutes _ r

omit [Finite ι] in
/-- A polynomial function `q` on `K ⊗[ℤ] Y` lies in `weylInvariants K P` if and only if
`restrictPoly (weylTorusRep K P w) q = q` for every `w : P.weylGroup`. -/
theorem mem_weylInvariants {q : PolyFun K (K ⊗[ℤ] Y)} :
    q ∈ weylInvariants K P ↔ ∀ w : P.weylGroup, restrictPoly (weylTorusRep K P w) q = q :=
  Iff.rfl

variable (K P) in
/-- The `K`-subalgebra of polynomial functions on `K ⊗[ℤ] Y` invariant under the Levi Weyl group
`W_J = (TauCeti.weylCoxeterSystem P b).parabolic J`. -/
noncomputable def leviWeylInvariants [P.IsReduced] (b : P.Base) (J : Set b.support) :
    Subalgebra K (PolyFun K (K ⊗[ℤ] Y)) where
  carrier := {q | ∀ w ∈ (TauCeti.weylCoxeterSystem P b).parabolic J, restrictPoly (weylTorusRep K P w) q = q}
  mul_mem' {p q} hp hq w hw := by rw [map_mul, hp w hw, hq w hw]
  one_mem' _ _ := map_one _
  add_mem' {p q} hp hq w hw := by rw [map_add, hp w hw, hq w hw]
  zero_mem' _ _ := map_zero _
  algebraMap_mem' r _ _ := AlgHom.commutes _ r

/-- A polynomial function `q` on `K ⊗[ℤ] Y` lies in `leviWeylInvariants K P b J` if and only if
`restrictPoly (weylTorusRep K P w) q = q` for every `w ∈ (TauCeti.weylCoxeterSystem P b).parabolic J`. -/
theorem mem_leviWeylInvariants [P.IsReduced] (b : P.Base) (J : Set b.support) {q : PolyFun K (K ⊗[ℤ] Y)} :
    q ∈ leviWeylInvariants K P b J ↔
      ∀ w ∈ (TauCeti.weylCoxeterSystem P b).parabolic J, restrictPoly (weylTorusRep K P w) q = q :=
  Iff.rfl

/-! ### Reflections of Levi roots generate the parabolic Levi Weyl group -/

/-- For a reduced finite root datum `P` with base `b` and simple-root subset `J`, the subgroup of `P.weylGroup`
generated by the reflections `weylGroup.ofIdx P i` of all Levi roots `i ∈ TauCeti.leviRoots P b J` equals the Coxeter
parabolic subgroup `(TauCeti.weylCoxeterSystem P b).parabolic J`. -/
theorem closure_ofIdx_leviRoots_eq_parabolic [P.IsReduced] (b : P.Base) (J : Set b.support) :
    Subgroup.closure (RootPairing.weylGroup.ofIdx P '' TauCeti.leviRoots P b J) =
      (TauCeti.weylCoxeterSystem P b).parabolic J := by
  classical
  let cs := TauCeti.weylCoxeterSystem P b
  have : Finite P.weylGroup := P.finite_weylGroup_of_base b
  have := Fintype.ofFinite (cs.parabolic J)
  refine le_antisymm ((Subgroup.closure_le (cs.parabolic J)).2 ?_) (cs.parabolic_le_iff.2 fun j hj ↦ ?_)
  · rintro _ ⟨i, hi, rfl⟩
    let H : Subgroup P.weylGroup :=
      { carrier := {w | w ∈ cs.parabolic J ∧
          ∀ k ∈ TauCeti.inversions P b w, RootPairing.weylGroup.ofIdx P k ∈ cs.parabolic J}
        one_mem' := ⟨one_mem _, by simp⟩
        mul_mem' {u v} hu hv := ⟨(cs.parabolic J).mul_mem hu.1 hv.1, fun k hk ↦ by
          obtain ⟨hkpos, hkneg⟩ := (TauCeti.mem_inversions P b (u * v) k).1 hk
          by_cases hvk : b.IsPos (P.weylGroupToPerm v k)
          · have hu_mem : P.weylGroupToPerm v k ∈ TauCeti.inversions P b u := by
              rw [TauCeti.mem_inversions]
              refine ⟨hvk, ?_⟩
              rwa [map_mul, Equiv.Perm.mul_apply] at hkneg
            have hconj := hu.2 (P.weylGroupToPerm v k) hu_mem
            rw [RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj P] at hconj
            have h1 := (cs.parabolic J).mul_mem ((cs.parabolic J).inv_mem hv.1)
              ((cs.parabolic J).mul_mem hconj hv.1)
            simpa [mul_assoc] using h1
          · exact hv.2 k ((TauCeti.mem_inversions P b v k).2 ⟨hkpos, hvk⟩)⟩
        inv_mem' {u} hu := ⟨(cs.parabolic J).inv_mem hu.1, fun k hk ↦ by
          let _ := P.indexNeg
          have hku : -P.weylGroupToPerm u⁻¹ k ∈ TauCeti.inversions P b u := by
            simpa using (TauCeti.neg_weylGroupToPerm_mem_inversions_inv_iff P b u⁻¹ k).2 hk
          have hconj := hu.2 _ hku
          rw [RootPairing.weylGroup.ofIdx_neg P, RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj P] at hconj
          have h1 := (cs.parabolic J).mul_mem hu.1
            ((cs.parabolic J).mul_mem hconj ((cs.parabolic J).inv_mem hu.1))
          simpa [mul_assoc] using h1⟩ }
    have hle : cs.parabolic J ≤ H := cs.parabolic_le_iff.2 fun j hj ↦ ⟨cs.simple_mem_parabolic hj, fun k hk ↦ by
      rw [TauCeti.weylCoxeterSystem_simple, TauCeti.inversions_ofIdx P b j.2, Set.mem_singleton_iff] at hk
      subst hk
      rw [← TauCeti.weylCoxeterSystem_simple]
      exact cs.simple_mem_parabolic hj⟩
    have hinv : ∀ w ∈ cs.parabolic J, ∀ k ∈ TauCeti.inversions P b w,
        RootPairing.weylGroup.ofIdx P k ∈ cs.parabolic J := fun w hw ↦ (hle hw).2
    obtain ⟨w₀, -, hw₀max⟩ := Finset.exists_max_image (Finset.univ : Finset (cs.parabolic J))
      (fun w ↦ cs.length w.1) Finset.univ_nonempty
    have hmax : ∀ v ∈ cs.parabolic J, cs.length v ≤ cs.length w₀.1 :=
      fun v hv ↦ hw₀max ⟨v, hv⟩ (Finset.mem_univ _)
    have hinveq := TauCeti.inversions_eq_posRoots_inter_leviRoots w₀.2 hmax
    by_cases hipos : b.IsPos i
    · refine hinv w₀.1 w₀.2 i ?_
      rw [hinveq]
      exact ⟨(TauCeti.mem_posRoots P b i).2 hipos, hi⟩
    · let _ := P.indexNeg
      have hnegpos : b.IsPos (P.reflectionPerm i i) := by
        rw [← P.indexNeg_neg, RootPairing.Base.IsPos.neg_iff_not]
        exact hipos
      have hneglevi : P.reflectionPerm i i ∈ TauCeti.leviRoots P b J := by
        rw [TauCeti.mem_leviRoots] at hi ⊢
        simpa using neg_mem hi
      rw [← RootPairing.weylGroup.ofIdx_reflectionPerm_self P i]
      refine hinv w₀.1 w₀.2 (P.reflectionPerm i i) ?_
      rw [hinveq]
      exact ⟨(TauCeti.mem_posRoots P b _).2 hnegpos, hneglevi⟩
  · rw [TauCeti.weylCoxeterSystem_simple]
    exact Subgroup.subset_closure ⟨(j : ι), TauCeti.coe_mem_leviRoots hj, rfl⟩

/-! ### Part (a): Well-definedness of Chevalley restriction into Weyl invariants -/

variable (K) in
/-- The Weyl reflection operator `rootExp K c i 1 ∘ₗ rootExp K c (-i) (-1) ∘ₗ rootExp K c i 1` on
`K ⊗[ℤ] ChevalleyLieAlgebra c` constructed from the opposite root-group exponentials of `i`. -/
noncomputable def weylReflectionEnd (i : ι) : Module.End K (K ⊗[ℤ] ChevalleyLieAlgebra c) :=
  rootExp K c i 1 ∘ₗ rootExp K c (P.reflectionPerm i i) (-1) ∘ₗ rootExp K c i 1

/-- Action of `rootExp K c i s` on a Cartan element `cartanInclusion K c h`:
`rootExp K c i s (cartanInclusion K c h) = cartanInclusion K c h - (α_i(h) * s) ⊗ₜ root c i`. -/
theorem rootExp_cartanInclusion (i : ι) (s : K) (h : K ⊗[ℤ] Y) :
    rootExp K c i s (cartanInclusion K c h) =
      cartanInclusion K c h - ((P.root' i).baseChange K h * s) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i := by
  have h1 : ⁅s ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i, cartanInclusion K c h⁆ =
      (-((P.root' i).baseChange K h * s)) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i := by
    rw [cartanInclusion, ← lie_skew, ChevalleyLieAlgebra.baseChange_cartan_lie_root, TensorProduct.neg_tmul]
  simp [rootExp, Finset.sum_range_succ, pow_succ', LieAlgebra.ad_apply, h1, sub_eq_add_neg, TensorProduct.neg_tmul]

/-- Action of `rootExp K c i s` on its own root vector `a ⊗ₜ root c i` is the identity. -/
@[simp]
theorem rootExp_tmul_root_self (i : ι) (s a : K) :
    rootExp K c i s (a ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) = a ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i := by
  have h1 : ⁅s ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i, a ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i⁆ = 0 := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, lie_self, TensorProduct.tmul_zero]
  simp [rootExp, Finset.sum_range_succ, pow_succ', LieAlgebra.ad_apply, h1]

/-- When `(2 : K) ≠ 0`, `rootExp K c (-i) (-1)` maps `(1 : K) ⊗ₜ root c i` to `e_i + α_i^∨ - e_{-i}`. -/
private theorem rootExp_neg_one_tmul_root (h2 : (2 : K) ≠ 0) (i : ι) :
    rootExp K c (P.reflectionPerm i i) (-1) ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) =
      (1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i +
        cartanInclusion K c ((1 : K) ⊗ₜ[ℤ] P.coroot i) -
        (1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (P.reflectionPerm i i) := by
  let j := P.reflectionPerm i i
  have hroot : P.root j + P.root i = 0 := by
    simp [j, P.root_reflectionPerm, P.reflection_apply_self]
  have h1 : ⁅(-1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c j, (1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i⁆ =
      cartanInclusion K c ((1 : K) ⊗ₜ[ℤ] P.coroot i) := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one, ChevalleyLieAlgebra.root_lie_root_of_add_eq_zero c hroot,
      P.coroot_reflectionPerm, P.coreflection_apply_self, map_neg, TensorProduct.tmul_neg, TensorProduct.neg_tmul,
      neg_neg]
    rfl
  have hpair : (P.root' j).baseChange K ((1 : K) ⊗ₜ[ℤ] P.coroot i) = -2 := by
    simp [j]
  have h2' : ⁅(-1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c j, cartanInclusion K c ((1 : K) ⊗ₜ[ℤ] P.coroot i)⁆ =
      (-2 : K) • ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c j) := by
    rw [cartanInclusion, ← lie_skew, ChevalleyLieAlgebra.baseChange_cartan_lie_root, hpair, ← TensorProduct.neg_tmul,
      TensorProduct.smul_tmul', smul_eq_mul]
    congr 1
    norm_num
  have h3 : ⁅(-1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c j,
      (-2 : K) • ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c j)⁆ = 0 := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, LieAlgebra.ExtendScalars.bracket_tmul, lie_self,
      TensorProduct.tmul_zero]
  simp only [rootExp, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, j, h1, h2', h3, smul_zero, add_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_two]
  have hhalf : (2 : K)⁻¹ * (-2 : K) = -1 := by
    rw [mul_neg, inv_mul_cancel₀ h2]
  rw [smul_smul, hhalf, neg_one_smul, ← sub_eq_add_neg]

/-- **Weyl reflection formula on the Cartan subalgebra.** Whenever `(2 : K) ≠ 0`, `weylReflectionEnd K c i` restricts
on `cartanInclusion K c` to the scalar-extended coreflection `(P.coreflection i).toLinearMap.baseChange K`. -/
theorem weylReflectionEnd_cartanInclusion (h2 : (2 : K) ≠ 0) (i : ι) (h : K ⊗[ℤ] Y) :
    weylReflectionEnd K c i (cartanInclusion K c h) =
      cartanInclusion K c ((P.coreflection i).toLinearMap.baseChange K h) := by
  let a : K := (P.root' i).baseChange K h
  let j := P.reflectionPerm i i
  have hcoref : (P.coreflection i).toLinearMap.baseChange K h = h - a • ((1 : K) ⊗ₜ[ℤ] P.coroot i) := by
    induction h using TensorProduct.inductionOn with
    | tmul r y => simp [a, RootPairing.coreflection_apply, TensorProduct.tmul_sub, TensorProduct.smul_tmul']
    | add x y hx hy =>
      simp only [a, map_add, add_smul] at hx hy ⊢
      rw [hx, hy]
      abel
  have step1 : rootExp K c i 1 (cartanInclusion K c h) =
      cartanInclusion K c h - a • ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) := by
    rw [rootExp_cartanInclusion]
    simp [a, TensorProduct.smul_tmul']
  have hj_eval : (P.root' j).baseChange K h = -a := by
    simp [j, a]
  have step2 : rootExp K c j (-1) (cartanInclusion K c h - a • ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i)) =
      cartanInclusion K c (h - a • ((1 : K) ⊗ₜ[ℤ] P.coroot i)) -
        a • ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) := by
    rw [map_sub, map_smul, rootExp_cartanInclusion, hj_eval, neg_mul_neg, mul_one,
      show a ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c j = a • ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c j) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      rootExp_neg_one_tmul_root c h2 i, map_sub (cartanInclusion K c), map_smul (cartanInclusion K c)]
    simp only [j, smul_sub, smul_add]
    abel
  have h'_eval : (P.root' i).baseChange K (h - a • ((1 : K) ⊗ₜ[ℤ] P.coroot i)) = -a := by
    rw [map_sub, map_smul, smul_eq_mul]
    have hself : (P.root' i).baseChange K ((1 : K) ⊗ₜ[ℤ] P.coroot i) = 2 := by simp
    rw [hself]
    change a - a * 2 = -a
    ring
  rw [weylReflectionEnd, LinearMap.comp_apply, LinearMap.comp_apply, step1, step2, map_sub, map_smul,
    rootExp_cartanInclusion, h'_eval, mul_one,
    show (-a) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i = -(a • ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i)) by
      rw [TensorProduct.neg_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    sub_neg_eq_add, rootExp_tmul_root_self, add_sub_cancel_right, hcoref]

/-- **Well-definedness of Levi Chevalley restriction into Levi Weyl invariants.** If `(Nat.card P.weylGroup : K) ≠ 0`,
every torus-and-Levi-root-group-invariant polynomial function on `leviSubalgebra K c b J` restricts to a
`W_J`-invariant polynomial function on `K ⊗[ℤ] Y`. -/
theorem leviChevalleyRestrict_mem_leviWeylInvariants (hW : (Nat.card P.weylGroup : K) ≠ 0) (b : P.Base)
    (J : Set b.support) {p : PolyFun K (leviSubalgebra K c b J)} (hp : p ∈ leviGroupInvariants K c b J) :
    haveI := c.isReduced
    leviChevalleyRestrict K c b J p ∈ leviWeylInvariants K P b J := by
  let _ := c.isReduced
  rw [mem_leviWeylInvariants, ← closure_ofIdx_leviRoots_eq_parabolic b J]
  intro w hw
  have hrefl (i : ι) (hi : i ∈ TauCeti.leviRoots P b J) :
      restrictPoly (weylTorusRep K P (RootPairing.weylGroup.ofIdx P i)) (leviChevalleyRestrict K c b J p) =
        leviChevalleyRestrict K c b J p := by
    have h2 : (2 : K) ≠ 0 := two_ne_zero_of_card_weylGroup hW i
    have hni : P.reflectionPerm i i ∈ TauCeti.leviRoots P b J := by
      rw [TauCeti.mem_leviRoots] at hi ⊢
      simpa using neg_mem hi
    let wEnd : (leviSubalgebra K c b J) →ₗ[K] (leviSubalgebra K c b J) :=
      leviRootExp K c b J hi 1 ∘ₗ leviRootExp K c b J hni (-1) ∘ₗ leviRootExp K c b J hi 1
    have hwEnd_p : restrictPoly wEnd p = p := by
      dsimp only [wEnd]
      rw [← restrictPoly_comp, AlgHom.comp_apply, ← restrictPoly_comp, AlgHom.comp_apply,
        hp.2 i hi 1, hp.2 _ hni (-1), hp.2 i hi 1]
    have hpt :
        leviCartanInclusion K c b J ∘ₗ weylTorusRep K P (RootPairing.weylGroup.ofIdx P i) =
          wEnd ∘ₗ leviCartanInclusion K c b J := by
      apply LinearMap.ext
      intro h
      apply Subtype.ext
      dsimp only [wEnd, LinearMap.comp_apply]
      rw [coe_leviCartanInclusion, weylTorusRep_ofIdx_apply,
        coe_leviRootExp_apply, coe_leviRootExp_apply, coe_leviRootExp_apply, coe_leviCartanInclusion,
        ← weylReflectionEnd_cartanInclusion c h2 i h, weylReflectionEnd,
        LinearMap.comp_apply, LinearMap.comp_apply]
    calc restrictPoly (weylTorusRep K P (RootPairing.weylGroup.ofIdx P i)) (leviChevalleyRestrict K c b J p)
      _ = restrictPoly (leviCartanInclusion K c b J ∘ₗ weylTorusRep K P (RootPairing.weylGroup.ofIdx P i)) p :=
          restrictPoly_restrictPoly _ (leviCartanInclusion K c b J) p
      _ = restrictPoly (wEnd ∘ₗ leviCartanInclusion K c b J) p := by rw [hpt]
      _ = restrictPoly (leviCartanInclusion K c b J) (restrictPoly wEnd p) :=
          (restrictPoly_restrictPoly (leviCartanInclusion K c b J) wEnd p).symm
      _ = leviChevalleyRestrict K c b J p := by rw [hwEnd_p, leviChevalleyRestrict]
  induction hw using Subgroup.closure_induction with
  | one => simp [map_one, Module.End.one_eq_id]
  | mem s hs =>
    obtain ⟨i, hi, rfl⟩ := hs
    exact hrefl i hi
  | mul u v _ _ ihu ihv =>
    rw [map_mul, Module.End.mul_eq_comp, ← restrictPoly_comp, AlgHom.comp_apply, ihu, ihv]
  | inv u _ ihu =>
    calc restrictPoly (weylTorusRep K P u⁻¹) (leviChevalleyRestrict K c b J p)
      _ = restrictPoly (weylTorusRep K P u⁻¹)
            (restrictPoly (weylTorusRep K P u) (leviChevalleyRestrict K c b J p)) :=
          congrArg (restrictPoly (weylTorusRep K P u⁻¹)) ihu.symm
      _ = ((restrictPoly (weylTorusRep K P u⁻¹)).comp (restrictPoly (weylTorusRep K P u)))
            (leviChevalleyRestrict K c b J p) := rfl
      _ = leviChevalleyRestrict K c b J p := by
          rw [restrictPoly_comp, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one,
            Module.End.one_eq_id, restrictPoly_id, AlgHom.id_apply]

/-- **Well-definedness of Chevalley restriction into Weyl invariants (Theorem 4.8 Piece `4.8b`, part (a)).** If
`(Nat.card P.weylGroup : K) ≠ 0`, every torus-and-root-group-invariant polynomial function on
`K ⊗[ℤ] ChevalleyLieAlgebra c` restricts to a `P.weylGroup`-invariant polynomial function on `K ⊗[ℤ] Y`. -/
theorem chevalleyRestrict_mem_weylInvariants (hW : (Nat.card P.weylGroup : K) ≠ 0)
    {p : PolyFun K (K ⊗[ℤ] ChevalleyLieAlgebra c)} (hp : p ∈ groupInvariants K c) :
    chevalleyRestrict K c p ∈ weylInvariants K P := by
  rw [mem_weylInvariants]
  intro w
  let S := Subgroup.closure (RootPairing.weylGroup.ofIdx P '' Set.univ)
  have hw : w ∈ S := by
    obtain ⟨g, hg⟩ := w
    induction hg using RootPairing.weylGroup.induction with
    | mem i => exact Subgroup.subset_closure ⟨i, Set.mem_univ i, rfl⟩
    | one => exact S.one_mem
    | mul u v hu hv ihu ihv => exact S.mul_mem ihu ihv
  have hrefl (i : ι) :
      restrictPoly (weylTorusRep K P (RootPairing.weylGroup.ofIdx P i)) (chevalleyRestrict K c p) =
        chevalleyRestrict K c p := by
    have h2 : (2 : K) ≠ 0 := two_ne_zero_of_card_weylGroup hW i
    have hwEnd : restrictPoly (weylReflectionEnd K c i) p = p := by
      dsimp only [weylReflectionEnd]
      rw [← restrictPoly_comp, AlgHom.comp_apply, ← restrictPoly_comp, AlgHom.comp_apply,
        hp.2 i 1, hp.2 (P.reflectionPerm i i) (-1), hp.2 i 1]
    have hpt :
        cartanInclusion K c ∘ₗ weylTorusRep K P (RootPairing.weylGroup.ofIdx P i) =
          weylReflectionEnd K c i ∘ₗ cartanInclusion K c := by
      apply LinearMap.ext
      intro h
      dsimp only [LinearMap.comp_apply]
      rw [weylTorusRep_ofIdx_apply, weylReflectionEnd_cartanInclusion c h2 i h]
    rw [chevalleyRestrict, restrictPoly_restrictPoly, hpt, ← restrictPoly_restrictPoly, hwEnd]
  induction hw using Subgroup.closure_induction with
  | one => simp [map_one, Module.End.one_eq_id]
  | mem s hs =>
    obtain ⟨i, -, rfl⟩ := hs
    exact hrefl i
  | mul u v _ _ ihu ihv =>
    rw [map_mul, Module.End.mul_eq_comp, ← restrictPoly_comp, AlgHom.comp_apply, ihu, ihv]
  | inv u _ ihu =>
    calc restrictPoly (weylTorusRep K P u⁻¹) (chevalleyRestrict K c p)
      _ = restrictPoly (weylTorusRep K P u⁻¹)
            (restrictPoly (weylTorusRep K P u) (chevalleyRestrict K c p)) :=
          congrArg (restrictPoly (weylTorusRep K P u⁻¹)) ihu.symm
      _ = ((restrictPoly (weylTorusRep K P u⁻¹)).comp (restrictPoly (weylTorusRep K P u)))
            (chevalleyRestrict K c p) := rfl
      _ = chevalleyRestrict K c p := by
          rw [restrictPoly_comp, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one,
            Module.End.one_eq_id, restrictPoly_id, AlgHom.id_apply]

/-- Characteristic-`p` form of `chevalleyRestrict_mem_weylInvariants` when `¬ p ∣ Nat.card P.weylGroup`. -/
theorem chevalleyRestrict_mem_weylInvariants_of_not_dvd (p : ℕ) [CharP K p] (h : ¬ p ∣ Nat.card P.weylGroup)
    {f : PolyFun K (K ⊗[ℤ] ChevalleyLieAlgebra c)} (hf : f ∈ groupInvariants K c) :
    chevalleyRestrict K c f ∈ weylInvariants K P :=
  chevalleyRestrict_mem_weylInvariants c (by rwa [ne_eq, CharP.cast_eq_zero_iff K p]) hf

/-- Characteristic-`p` form of `leviChevalleyRestrict_mem_leviWeylInvariants` when `¬ p ∣ Nat.card P.weylGroup`. -/
theorem leviChevalleyRestrict_mem_leviWeylInvariants_of_not_dvd (b : P.Base) (J : Set b.support) (p : ℕ) [CharP K p]
    (h : ¬ p ∣ Nat.card P.weylGroup) {f : PolyFun K (leviSubalgebra K c b J)} (hf : f ∈ leviGroupInvariants K c b J) :
    haveI := c.isReduced
    leviChevalleyRestrict K c b J f ∈ leviWeylInvariants K P b J :=
  leviChevalleyRestrict_mem_leviWeylInvariants c (by rwa [ne_eq, CharP.cast_eq_zero_iff K p]) b J hf

/-! ### Part (b): All-degree injectivity of Chevalley restriction over an infinite field -/

section Injectivity

variable [Module.Finite ℤ Y]

omit [Module.Finite ℤ Y] in
/-- Matrix representation of `rootExp K c i t` in a basis equals `Matrix.expSeries` truncated below degree `4`. -/
private theorem toMatrix_rootExp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (bG : Module.Basis κ K (K ⊗[ℤ] ChevalleyLieAlgebra c)) (i : ι) (t : K) :
    LinearMap.toMatrixAlgEquiv bG (rootExp K c i t) =
      Matrix.expSeries (LinearMap.toMatrixAlgEquiv bG
        (LieAlgebra.ad K (K ⊗[ℤ] ChevalleyLieAlgebra c) ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i))) 4 t := by
  have hsmul : t ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i =
      t • ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hmap (M : Matrix κ κ K) : M.map (algebraMap K K) = M := by
    ext r s
    simp
  rw [rootExp, Matrix.expSeries_def, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hmap]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hsmul, map_smul, smul_pow, smul_smul, map_pow,
    mul_comm (t ^ n)]

omit [Module.Finite ℤ Y] in
/-- Matrix representation of `leviRootExp K c b J hi t` in a basis equals `Matrix.expSeries` truncated below degree
`4`. -/
private theorem toMatrix_leviRootExp {b : P.Base} {J : Set b.support} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (bL : Module.Basis κ K (leviSubalgebra K c b J)) {i : ι} (hi : i ∈ TauCeti.leviRoots P b J) (t : K) :
    LinearMap.toMatrixAlgEquiv bL (leviRootExp K c b J hi t) =
      Matrix.expSeries (LinearMap.toMatrixAlgEquiv bL
        (LieAlgebra.ad K (leviSubalgebra K c b J) ⟨(1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i,
          tmul_root_mem_leviSubalgebra c hi 1⟩)) 4 t := by
  have hsmul : (⟨t ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i, tmul_root_mem_leviSubalgebra c hi t⟩ :
      leviSubalgebra K c b J) =
      t • ⟨(1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i, tmul_root_mem_leviSubalgebra c hi 1⟩ := by
    ext
    simp [TensorProduct.smul_tmul']
  have hmap (M : Matrix κ κ K) : M.map (algebraMap K K) = M := by
    ext r s
    simp
  rw [leviRootExp_eq_sum_ad, Matrix.expSeries_def, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hmap]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hsmul, map_smul, smul_pow, smul_smul, map_pow,
    mul_comm (t ^ n)]

/-- Every scalar-extended root functional `(P.root' i).baseChange K` is nonzero when
`(Nat.card P.weylGroup : K) ≠ 0`. -/
theorem baseChange_root'_ne_zero_of_card_weylGroup (hW : (Nat.card P.weylGroup : K) ≠ 0) (i : ι) :
    (P.root' i).baseChange K ≠ 0 := by
  obtain ⟨B, hB, -⟩ := exists_invariantLieForm (K := K) (P := P) hW
  exact baseChange_root'_ne_zero hB.1 B.torusForm_coroot i

/-- Over an infinite field `K` in which `Nat.card P.weylGroup` is nonzero, there exists a regular Cartan element
`h₀ : K ⊗[ℤ] Y` on which no root functional vanishes. -/
theorem exists_regular_cartan [Infinite K] (hW : (Nat.card P.weylGroup : K) ≠ 0) :
    ∃ h₀ : K ⊗[ℤ] Y, ∀ i : ι, (P.root' i).baseChange K h₀ ≠ 0 :=
  exists_forall_ne_zero (fun i ↦ (P.root' i).baseChange K) (baseChange_root'_ne_zero_of_card_weylGroup (P := P) hW)

/-- **All-degree injectivity of Levi Chevalley restriction.** Over an infinite field `K` with
`(Nat.card P.weylGroup : K) ≠ 0`, any `M_J`-invariant polynomial function on `leviSubalgebra K c b J` that vanishes on
`K ⊗[ℤ] Y` is identically zero. -/
theorem eq_zero_of_mem_leviGroupInvariants_of_leviChevalleyRestrict_eq_zero [Infinite K]
    (hW : (Nat.card P.weylGroup : K) ≠ 0) (b : P.Base) (J : Set b.support)
    {p : PolyFun K (leviSubalgebra K c b J)} (hp : p ∈ leviGroupInvariants K c b J)
    (h0 : leviChevalleyRestrict K c b J p = 0) : p = 0 := by
  classical
  have := Fintype.ofFinite ι
  let L := leviSubalgebra K c b J
  have : Module.Finite K (K ⊗[ℤ] Y) := inferInstance
  have : Module.Finite K ((K ⊗[ℤ] Y) × (ι →₀ K)) := inferInstance
  have : Module.Finite K (K ⊗[ℤ] ChevalleyLieAlgebra c) := Module.Finite.equiv (baseChangeEquiv c K).symm
  have : Module.Finite K L := inferInstance
  let bL := Module.finBasis K L
  let bT := Module.finBasis K (K ⊗[ℤ] Y)
  let S := {i : ι // i ∈ TauCeti.leviRoots P b J}
  let eRoot (a : S) : L := ⟨(1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c a.1, tmul_root_mem_leviSubalgebra c a.2 1⟩
  let l : List S := (Finset.univ : Finset S).toList
  let A (a : S) := LinearMap.toMatrixAlgEquiv bL (LieAlgebra.ad K L (eRoot a))
  let d : S → ℕ := fun _ ↦ 4
  let cVec (j : Fin (Module.finrank K (K ⊗[ℤ] Y))) := bL.equivFun (leviCartanInclusion K c b J (bT j))
  obtain ⟨h₀, hh₀⟩ := exists_regular_cartan (P := P) hW
  let s := bT.equivFun h₀
  have hs_cVec : ∑ j, s j • cVec j = bL.equivFun (leviCartanInclusion K c b J h₀) := by
    simp only [s, cVec, ← map_smul, ← map_sum]
    rw [bT.sum_equivFun]
  have hJac : (TauCeti.jacobiMatrixAt (List.expProdPoly l A d cVec) (Sum.elim 0 s)).mulVec.Surjective := by
    intro y
    let z : L := bL.equivFun.symm y
    let zt : K ⊗[ℤ] Y := (baseChangeEquiv c K z.1).1
    let zr (a : S) : K := (baseChangeEquiv c K z.1).2 a.1
    let w : S ⊕ Fin (Module.finrank K (K ⊗[ℤ] Y)) → K :=
      Sum.elim (fun a ↦ -zr a * ((P.root' a.1).baseChange K h₀)⁻¹) (bT.equivFun zt)
    refine ⟨w, ?_⟩
    rw [List.jacobiMatrixAt_expProdPoly_mulVec l A (fun _ ↦ by decide) cVec s w, hs_cVec]
    have hA : (l.map fun a ↦ w (Sum.inl a) • A a).sum =
        LinearMap.toMatrixAlgEquiv bL (∑ a : S, w (Sum.inl a) • LieAlgebra.ad K L (eRoot a)) := by
      simp [l, A, Finset.sum_map_toList, map_sum]
    have hT : ∑ j, w (Sum.inr j) • cVec j = bL.equivFun (leviCartanInclusion K c b J zt) := by
      simp only [w, Sum.elim_inr, cVec, ← map_smul, ← map_sum]
      rw [bT.sum_equivFun]
    rw [hA, hT]
    have hmul := LinearMap.toMatrix_mulVec_repr bL bL
      (∑ a : S, w (Sum.inl a) • LieAlgebra.ad K L (eRoot a)) (leviCartanInclusion K c b J h₀)
    change (LinearMap.toMatrix bL bL _) *ᵥ (bL.repr _ : _ → K) + bL.equivFun _ = y
    rw [hmul]
    change bL.equivFun _ + bL.equivFun _ = y
    rw [← map_add]
    suffices (∑ a : S, w (Sum.inl a) • LieAlgebra.ad K L (eRoot a)) (leviCartanInclusion K c b J h₀) +
        leviCartanInclusion K c b J zt = z by
      rw [this]
      exact bL.equivFun.apply_symm_apply y
    apply Subtype.ext
    apply (baseChangeEquiv c K).injective
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LieAlgebra.ad_apply, AddMemClass.coe_add,
      AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, LieSubalgebra.coe_bracket, coe_leviCartanInclusion,
      map_add, map_sum, map_smul, eRoot]
    refine Prod.ext ?_ (Finsupp.ext fun i ↦ ?_)
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, baseChangeEquiv_cartanInclusion]
      have hfst0 : ∑ a : S, w (Sum.inl a) •
          (baseChangeEquiv c K ⁅(1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c a.1,
            cartanInclusion K c h₀⁆).1 = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [← lie_skew, cartanInclusion_lie_root]
        simp
      rw [hfst0, zero_add]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, baseChangeEquiv_cartanInclusion, add_zero,
        sum_apply, smul_apply, smul_eq_mul]
      by_cases hi : i ∈ TauCeti.leviRoots P b J
      · rw [Finset.sum_eq_single ⟨i, hi⟩]
        · rw [← lie_skew, cartanInclusion_lie_root, mul_one, map_neg,
            ChevalleyLieAlgebra.baseChangeEquiv_tmul_root, Prod.snd_neg, neg_apply, Finsupp.single_eq_same]
          dsimp only [w, Sum.elim_inl, zr]
          rw [neg_mul, neg_mul_neg, mul_assoc, inv_mul_cancel₀ (hh₀ i), mul_one]
        · rintro a _ ha
          have hai : a.1 ≠ i := fun h ↦ ha (Subtype.ext h)
          rw [← lie_skew, cartanInclusion_lie_root, mul_one, map_neg,
            ChevalleyLieAlgebra.baseChangeEquiv_tmul_root, Prod.snd_neg, neg_apply,
            Finsupp.single_eq_of_ne hai.symm, neg_zero, mul_zero]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      · rw [z.2 i hi]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hai : a.1 ≠ i := fun h ↦ hi (h ▸ a.2)
        rw [← lie_skew, cartanInclusion_lie_root, mul_one, map_neg,
          ChevalleyLieAlgebra.baseChangeEquiv_tmul_root, Prod.snd_neg, neg_apply,
          Finsupp.single_eq_of_ne hai.symm, neg_zero, mul_zero]
  refine (SymmetricAlgebra.equivMvPolynomial bL.dualBasis).injective ?_
  rw [map_zero]
  refine TauCeti.eq_zero_of_forall_eval_eq_zero_of_mulVec_surjective_jacobiMatrixAt hJac fun x ↦ ?_
  let u : L := leviCartanInclusion K c b J (∑ j, x (Sum.inr j) • bT j)
  let g : Module.End K L := (l.map fun a ↦ leviRootExp K c b J a.2 (x (Sum.inl a))).prod
  have hvec : (fun k ↦ MvPolynomial.eval x (List.expProdPoly l A d cVec k)) = bL.equivFun (g u) := by
    ext k
    rw [List.eval_expProdPoly]
    have hc : ∑ j, x (Sum.inr j) • cVec j = bL.equivFun u := by
      simp [u, cVec, map_sum]
    have hprod : (l.map fun a ↦ Matrix.expSeries (A a) 4 (x (Sum.inl a))).prod =
        LinearMap.toMatrixAlgEquiv bL g := by
      dsimp only [g]
      rw [map_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun a _ ↦ ?_)
      exact (toMatrix_leviRootExp c bL a.2 (x (Sum.inl a))).symm
    rw [hc, hprod]
    exact congrFun (LinearMap.toMatrix_mulVec_repr bL bL g u) k
  rw [hvec, ← bL.lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis]
  change evalPoly (g u) p = 0
  have hginv : ∀ m : List S, ∀ v : L,
      evalPoly ((m.map fun a ↦ leviRootExp K c b J a.2 (x (Sum.inl a))).prod v) p = evalPoly v p := by
    intro m
    induction m with
    | nil => intro v; simp
    | cons a m ih =>
      intro v
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ← evalPoly_restrictPoly, hp.2 a.1 a.2 (x (Sum.inl a)), ih]
  rw [hginv l u]
  dsimp only [u]
  rw [← evalPoly_restrictPoly]
  change evalPoly _ (leviChevalleyRestrict K c b J p) = 0
  rw [h0, map_zero]

/-- **Injectivity of Levi Chevalley restriction (`Set.InjOn` form).** Over an infinite field `K` with
`(Nat.card P.weylGroup : K) ≠ 0`, `leviChevalleyRestrict K c b J` is injective on `leviGroupInvariants K c b J`. -/
theorem leviChevalleyRestrict_injOn [Infinite K] (hW : (Nat.card P.weylGroup : K) ≠ 0) (b : P.Base)
    (J : Set b.support) : Set.InjOn (leviChevalleyRestrict K c b J) (leviGroupInvariants K c b J) := by
  intro p hp q hq hpq
  rw [← sub_eq_zero]
  refine eq_zero_of_mem_leviGroupInvariants_of_leviChevalleyRestrict_eq_zero c hW b J
    ((leviGroupInvariants K c b J).sub_mem hp hq) ?_
  rw [map_sub, hpq, sub_self]

/-- **All-degree injectivity of Chevalley restriction (Theorem 4.8 Piece `4.8b`, part (b)).** Over an infinite field
`K` with `(Nat.card P.weylGroup : K) ≠ 0`, every torus-and-root-group-invariant polynomial function on
`K ⊗[ℤ] ChevalleyLieAlgebra c` vanishing on `K ⊗[ℤ] Y` vanishes identically. -/
theorem eq_zero_of_mem_groupInvariants_of_chevalleyRestrict_eq_zero [Infinite K]
    (hW : (Nat.card P.weylGroup : K) ≠ 0) {p : PolyFun K (K ⊗[ℤ] ChevalleyLieAlgebra c)}
    (hp : p ∈ groupInvariants K c) (h0 : chevalleyRestrict K c p = 0) : p = 0 := by
  classical
  have := Fintype.ofFinite ι
  let G := K ⊗[ℤ] ChevalleyLieAlgebra c
  have : Module.Finite K (K ⊗[ℤ] Y) := inferInstance
  have : Module.Finite K ((K ⊗[ℤ] Y) × (ι →₀ K)) := inferInstance
  have : Module.Finite K G := Module.Finite.equiv (baseChangeEquiv c K).symm
  let bG := Module.finBasis K G
  let bT := Module.finBasis K (K ⊗[ℤ] Y)
  let l : List ι := (Finset.univ : Finset ι).toList
  let A (i : ι) := LinearMap.toMatrixAlgEquiv bG (LieAlgebra.ad K G ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i))
  let d : ι → ℕ := fun _ ↦ 4
  let cVec (j : Fin (Module.finrank K (K ⊗[ℤ] Y))) := bG.equivFun (cartanInclusion K c (bT j))
  obtain ⟨h₀, hh₀⟩ := exists_regular_cartan (P := P) hW
  let s := bT.equivFun h₀
  have hs_cVec : ∑ j, s j • cVec j = bG.equivFun (cartanInclusion K c h₀) := by
    simp only [s, cVec, ← map_smul, ← map_sum]
    rw [bT.sum_equivFun]
  have hJac : (TauCeti.jacobiMatrixAt (List.expProdPoly l A d cVec) (Sum.elim 0 s)).mulVec.Surjective := by
    intro y
    let z : G := bG.equivFun.symm y
    let zt : K ⊗[ℤ] Y := (baseChangeEquiv c K z).1
    let zr (i : ι) : K := (baseChangeEquiv c K z).2 i
    let w : ι ⊕ Fin (Module.finrank K (K ⊗[ℤ] Y)) → K :=
      Sum.elim (fun i ↦ -zr i * ((P.root' i).baseChange K h₀)⁻¹) (bT.equivFun zt)
    refine ⟨w, ?_⟩
    rw [List.jacobiMatrixAt_expProdPoly_mulVec l A (fun _ ↦ by decide) cVec s w, hs_cVec]
    have hA : (l.map fun i ↦ w (Sum.inl i) • A i).sum =
        LinearMap.toMatrixAlgEquiv bG
          (∑ i : ι, w (Sum.inl i) • LieAlgebra.ad K G ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i)) := by
      simp [l, A, Finset.sum_map_toList, map_sum]
    have hT : ∑ j, w (Sum.inr j) • cVec j = bG.equivFun (cartanInclusion K c zt) := by
      simp only [w, Sum.elim_inr, cVec, ← map_smul, ← map_sum]
      rw [bT.sum_equivFun]
    rw [hA, hT]
    have hmul := LinearMap.toMatrix_mulVec_repr bG bG
      (∑ i : ι, w (Sum.inl i) • LieAlgebra.ad K G ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i))
      (cartanInclusion K c h₀)
    change (LinearMap.toMatrix bG bG _) *ᵥ (bG.repr _ : _ → K) + bG.equivFun _ = y
    rw [hmul]
    change bG.equivFun _ + bG.equivFun _ = y
    rw [← map_add]
    suffices (∑ i : ι, w (Sum.inl i) • LieAlgebra.ad K G ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i))
        (cartanInclusion K c h₀) + cartanInclusion K c zt = z by
      rw [this]
      exact bG.equivFun.apply_symm_apply y
    apply (baseChangeEquiv c K).injective
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LieAlgebra.ad_apply, map_add, map_sum, map_smul]
    refine Prod.ext ?_ (Finsupp.ext fun i ↦ ?_)
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, baseChangeEquiv_cartanInclusion]
      have hfst0 : ∑ a : ι, w (Sum.inl a) •
          (baseChangeEquiv c K ⁅(1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c a,
            cartanInclusion K c h₀⁆).1 = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [← lie_skew, cartanInclusion_lie_root]
        simp
      rw [hfst0, zero_add]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, baseChangeEquiv_cartanInclusion, add_zero,
        sum_apply, smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [← lie_skew, cartanInclusion_lie_root, mul_one, map_neg,
          ChevalleyLieAlgebra.baseChangeEquiv_tmul_root, Prod.snd_neg, neg_apply, Finsupp.single_eq_same]
        dsimp only [w, Sum.elim_inl, zr]
        rw [neg_mul, neg_mul_neg, mul_assoc, inv_mul_cancel₀ (hh₀ i), mul_one]
      · rintro a _ ha
        rw [← lie_skew, cartanInclusion_lie_root, mul_one, map_neg,
          ChevalleyLieAlgebra.baseChangeEquiv_tmul_root, Prod.snd_neg, neg_apply,
          Finsupp.single_eq_of_ne ha.symm, neg_zero, mul_zero]
      · intro hmem
        exact (hmem (Finset.mem_univ i)).elim
  refine (SymmetricAlgebra.equivMvPolynomial bG.dualBasis).injective ?_
  rw [map_zero]
  refine TauCeti.eq_zero_of_forall_eval_eq_zero_of_mulVec_surjective_jacobiMatrixAt hJac fun x ↦ ?_
  let u : G := cartanInclusion K c (∑ j, x (Sum.inr j) • bT j)
  let g : Module.End K G := (l.map fun i ↦ rootExp K c i (x (Sum.inl i))).prod
  have hvec : (fun k ↦ MvPolynomial.eval x (List.expProdPoly l A d cVec k)) = bG.equivFun (g u) := by
    ext k
    rw [List.eval_expProdPoly]
    have hc : ∑ j, x (Sum.inr j) • cVec j = bG.equivFun u := by
      simp [u, cVec, map_sum]
    have hprod : (l.map fun i ↦ Matrix.expSeries (A i) 4 (x (Sum.inl i))).prod =
        LinearMap.toMatrixAlgEquiv bG g := by
      dsimp only [g]
      rw [map_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
      exact (toMatrix_rootExp c bG i (x (Sum.inl i))).symm
    rw [hc, hprod]
    exact congrFun (LinearMap.toMatrix_mulVec_repr bG bG g u) k
  rw [hvec, ← bG.lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis]
  change evalPoly (g u) p = 0
  have hginv : ∀ m : List ι, ∀ v : G,
      evalPoly ((m.map fun i ↦ rootExp K c i (x (Sum.inl i))).prod v) p = evalPoly v p := by
    intro m
    induction m with
    | nil => intro v; simp
    | cons i m ih =>
      intro v
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ← evalPoly_restrictPoly, hp.2 i (x (Sum.inl i)), ih]
  rw [hginv l u]
  dsimp only [u]
  rw [← evalPoly_restrictPoly]
  change evalPoly _ (chevalleyRestrict K c p) = 0
  rw [h0, map_zero]

/-- **Injectivity of Chevalley restriction (`Set.InjOn` form, Theorem 4.8 Piece `4.8b`, part (b)).** Over an infinite
field `K` with `(Nat.card P.weylGroup : K) ≠ 0`, `chevalleyRestrict K c` is injective on `groupInvariants K c`. -/
theorem chevalleyRestrict_injOn [Infinite K] (hW : (Nat.card P.weylGroup : K) ≠ 0) :
    Set.InjOn (chevalleyRestrict K c) (groupInvariants K c) := by
  intro p hp q hq hpq
  rw [← sub_eq_zero]
  refine eq_zero_of_mem_groupInvariants_of_chevalleyRestrict_eq_zero c hW ((groupInvariants K c).sub_mem hp hq) ?_
  rw [map_sub, hpq, sub_self]

/-- Characteristic-`p` form of `chevalleyRestrict_injOn` when `¬ p ∣ Nat.card P.weylGroup`. -/
theorem chevalleyRestrict_injOn_of_not_dvd [Infinite K] (p : ℕ) [CharP K p] (h : ¬ p ∣ Nat.card P.weylGroup) :
    Set.InjOn (chevalleyRestrict K c) (groupInvariants K c) :=
  chevalleyRestrict_injOn c (by rwa [ne_eq, CharP.cast_eq_zero_iff K p])

/-- Characteristic-`p` form of `leviChevalleyRestrict_injOn` when `¬ p ∣ Nat.card P.weylGroup`. -/
theorem leviChevalleyRestrict_injOn_of_not_dvd [Infinite K] (b : P.Base) (J : Set b.support) (p : ℕ) [CharP K p]
    (h : ¬ p ∣ Nat.card P.weylGroup) : Set.InjOn (leviChevalleyRestrict K c b J) (leviGroupInvariants K c b J) :=
  leviChevalleyRestrict_injOn c (by rwa [ne_eq, CharP.cast_eq_zero_iff K p]) b J

end Injectivity

/-! ### Part (c): Induced invariant homomorphisms, Levi compatibility, and low-degree surjectivity -/

section LowDegree

/-- The `K`-algebra homomorphism `groupInvariants K c →ₐ[K] weylInvariants K P` induced by `chevalleyRestrict K c`
when `(Nat.card P.weylGroup : K) ≠ 0`. -/
noncomputable def chevalleyRestrictHom (hW : (Nat.card P.weylGroup : K) ≠ 0) :
    groupInvariants K c →ₐ[K] weylInvariants K P :=
  ((chevalleyRestrict K c).comp (groupInvariants K c).val).codRestrict (weylInvariants K P)
    fun p ↦ chevalleyRestrict_mem_weylInvariants c hW p.2

/-- Underlying value of `chevalleyRestrictHom`. -/
@[simp]
theorem coe_chevalleyRestrictHom_apply (hW : (Nat.card P.weylGroup : K) ≠ 0) (p : groupInvariants K c) :
    (chevalleyRestrictHom c hW p : PolyFun K (K ⊗[ℤ] Y)) = chevalleyRestrict K c p.1 :=
  rfl

/-- Over an infinite field `K` with `(Nat.card P.weylGroup : K) ≠ 0`, `chevalleyRestrictHom c hW` is injective. -/
theorem chevalleyRestrictHom_injective [Module.Finite ℤ Y] [Infinite K] (hW : (Nat.card P.weylGroup : K) ≠ 0) :
    Function.Injective (chevalleyRestrictHom c hW) := fun p q h ↦
  Subtype.ext (chevalleyRestrict_injOn c hW p.2 q.2 (congrArg Subtype.val h))

/-- The `K`-algebra homomorphism `leviGroupInvariants K c b J →ₐ[K] leviWeylInvariants K P b J` induced by
`leviChevalleyRestrict K c b J` when `(Nat.card P.weylGroup : K) ≠ 0`. -/
noncomputable def leviChevalleyRestrictHom (hW : (Nat.card P.weylGroup : K) ≠ 0) (b : P.Base) (J : Set b.support) :
    haveI := c.isReduced
    leviGroupInvariants K c b J →ₐ[K] leviWeylInvariants K P b J :=
  letI := c.isReduced
  ((leviChevalleyRestrict K c b J).comp (leviGroupInvariants K c b J).val).codRestrict (leviWeylInvariants K P b J)
    fun p ↦ leviChevalleyRestrict_mem_leviWeylInvariants c hW b J p.2

/-- Underlying value of `leviChevalleyRestrictHom`. -/
@[simp]
theorem coe_leviChevalleyRestrictHom_apply (hW : (Nat.card P.weylGroup : K) ≠ 0) (b : P.Base) (J : Set b.support)
    (p : leviGroupInvariants K c b J) :
    haveI := c.isReduced
    (leviChevalleyRestrictHom c hW b J p : PolyFun K (K ⊗[ℤ] Y)) = leviChevalleyRestrict K c b J p.1 :=
  rfl

/-- Over an infinite field `K` with `(Nat.card P.weylGroup : K) ≠ 0`, `leviChevalleyRestrictHom c hW b J` is
injective. -/
theorem leviChevalleyRestrictHom_injective [Module.Finite ℤ Y] [Infinite K] (hW : (Nat.card P.weylGroup : K) ≠ 0)
    (b : P.Base) (J : Set b.support) :
    haveI := c.isReduced
    Function.Injective (leviChevalleyRestrictHom c hW b J) := by
  let _ := c.isReduced
  exact fun p q h ↦ Subtype.ext (leviChevalleyRestrict_injOn c hW b J p.2 q.2 (congrArg Subtype.val h))

/-- The `K`-algebra homomorphism `groupInvariants K c →ₐ[K] leviGroupInvariants K c b J` restricting invariant
polynomial functions from `K ⊗[ℤ] ChevalleyLieAlgebra c` to `leviSubalgebra K c b J`. -/
noncomputable def leviAmbientRestrictHom (b : P.Base) (J : Set b.support) :
    groupInvariants K c →ₐ[K] leviGroupInvariants K c b J :=
  ((leviAmbientRestrict K c b J).comp (groupInvariants K c).val).codRestrict (leviGroupInvariants K c b J)
    fun p ↦ leviAmbientRestrict_mem_leviGroupInvariants c b J p.2

/-- Inclusion of full Weyl invariants `weylInvariants K P` into parabolic Levi Weyl invariants
`leviWeylInvariants K P b J`. -/
noncomputable def weylToLeviInvariantsHom [P.IsReduced] (b : P.Base) (J : Set b.support) :
    weylInvariants K P →ₐ[K] leviWeylInvariants K P b J :=
  (weylInvariants K P).val.codRestrict (leviWeylInvariants K P b J) fun q w _ ↦ q.2 w

/-- **Levi compatibility of Chevalley restriction.** Restricting `G`-invariant polynomial functions to a standard Levi
subalgebra `leviSubalgebra K c b J` and then to `K ⊗[ℤ] Y` agrees with `chevalleyRestrictHom` followed by the inclusion
`weylInvariants K P →ₐ[K] leviWeylInvariants K P b J`. -/
theorem leviChevalleyRestrictHom_comp_leviAmbientRestrictHom (hW : (Nat.card P.weylGroup : K) ≠ 0) (b : P.Base)
    (J : Set b.support) :
    haveI := c.isReduced
    (leviChevalleyRestrictHom c hW b J).comp (leviAmbientRestrictHom c b J) =
      (weylToLeviInvariantsHom b J).comp (chevalleyRestrictHom c hW) := by
  let _ := c.isReduced
  ext p
  change leviChevalleyRestrict K c b J (leviAmbientRestrict K c b J p.1) = chevalleyRestrict K c p.1
  exact AlgHom.congr_fun (leviChevalleyRestrict_comp_leviAmbientRestrict K c b J) p.1

/-- Toral projection `(K ⊗[ℤ] ChevalleyLieAlgebra c) →ₗ[K] (K ⊗[ℤ] Y)` reading off the first coordinate of
`baseChangeEquiv c K`. -/
noncomputable def toralProj : (K ⊗[ℤ] ChevalleyLieAlgebra c) →ₗ[K] (K ⊗[ℤ] Y) :=
  LinearMap.fst K (K ⊗[ℤ] Y) (ι →₀ K) ∘ₗ (baseChangeEquiv c K).toLinearMap

/-- `toralProj` is a left inverse to `cartanInclusion K c`. -/
@[simp]
theorem toralProj_cartanInclusion (h : K ⊗[ℤ] Y) : toralProj c (cartanInclusion K c h) = h := by
  simp [toralProj]

/-- Operator form of `toralProj_cartanInclusion`. -/
@[simp]
theorem toralProj_comp_cartanInclusion : toralProj c ∘ₗ cartanInclusion K c = LinearMap.id := by
  apply LinearMap.ext
  intro h
  simp

/-- `toralProj` is invariant under `torusEnd c τ`. -/
@[simp]
theorem toralProj_comp_torusEnd (τ : Multiplicative X →* Kˣ) : toralProj c ∘ₗ torusEnd c τ = toralProj c := by
  apply LinearMap.ext
  intro x
  simp [toralProj]

omit [Finite ι] in
/-- Homogeneous decomposition preserves `weylInvariants K P`. -/
theorem decompose_mem_weylInvariants {q : PolyFun K (K ⊗[ℤ] Y)} (hq : q ∈ weylInvariants K P) (n : ℕ) :
    (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (K ⊗[ℤ] Y))) q n :
      PolyFun K (K ⊗[ℤ] Y)) ∈ weylInvariants K P := fun w ↦ by
  have hqw : SymmetricAlgebra.map K (weylTorusRep K P w).dualMap q = q := hq w
  rw [restrictPoly, SymmetricAlgebra.map_decompose, hqw]

/-- **Degree-`0` surjectivity of Chevalley restriction** on `K ⊗[ℤ] ChevalleyLieAlgebra c`. -/
theorem exists_mem_groupInvariants_degree_zero {q : PolyFun K (K ⊗[ℤ] Y)}
    (hq : q ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (K ⊗[ℤ] Y)) 0) :
    ∃ p ∈ groupInvariants K c,
      p ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (K ⊗[ℤ] ChevalleyLieAlgebra c)) 0 ∧
        chevalleyRestrict K c p = q := by
  let r : K := TauCeti.SymmetricAlgebra.homogeneousSubmoduleZeroEquiv K (Module.Dual K (K ⊗[ℤ] Y)) ⟨q, hq⟩
  have hr : algebraMap K (PolyFun K (K ⊗[ℤ] Y)) r = q :=
    TauCeti.SymmetricAlgebra.algebraMap_homogeneousSubmoduleZeroEquiv_apply K (Module.Dual K (K ⊗[ℤ] Y)) ⟨q, hq⟩
  refine ⟨algebraMap K _ r, (groupInvariants K c).algebraMap_mem r, ?_, (AlgHom.commutes _ r).trans hr⟩
  rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_zero]
  exact Submodule.algebraMap_mem _

/-- **Degree-`0` surjectivity of Levi Chevalley restriction** on `leviSubalgebra K c b J`. -/
theorem exists_mem_leviGroupInvariants_degree_zero (b : P.Base) (J : Set b.support) {q : PolyFun K (K ⊗[ℤ] Y)}
    (hq : q ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (K ⊗[ℤ] Y)) 0) :
    ∃ p ∈ leviGroupInvariants K c b J,
      p ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (leviSubalgebra K c b J)) 0 ∧
        leviChevalleyRestrict K c b J p = q := by
  obtain ⟨p, hp, hp0, hpq⟩ := exists_mem_groupInvariants_degree_zero c hq
  refine ⟨leviAmbientRestrict K c b J p, leviAmbientRestrict_mem_leviGroupInvariants c b J hp,
    restrictPoly_mem_homogeneousSubmodule (leviInclusion K c b J) hp0, ?_⟩
  rw [← AlgHom.comp_apply, leviChevalleyRestrict_comp_leviAmbientRestrict, hpq]

/-- If a linear form `ψ` on `K ⊗[ℤ] Y` annihilates `(1 : K) ⊗ₜ[ℤ] P.coroot i`, then `ψ ∘ₗ toralProj c` annihilates the
adjoint action of `s ⊗ₜ[ℤ] root c i` and is fixed by `rootExp K c i s`. -/
private theorem comp_toralProj_comp_rootExp_eq {ψ : Module.Dual K (K ⊗[ℤ] Y)} {i : ι}
    (hψ : ψ ((1 : K) ⊗ₜ[ℤ] P.coroot i) = 0) (s : K) :
    (ψ ∘ₗ toralProj c) ∘ₗ rootExp K c i s = ψ ∘ₗ toralProj c := by
  have had : (ψ ∘ₗ toralProj c) ∘ₗ
      LieAlgebra.ad K (K ⊗[ℤ] ChevalleyLieAlgebra c) (s ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) = 0 := by
    refine ChevalleyLieAlgebra.baseChange_linearMap_ext c (fun y ↦ ?_) fun j ↦ ?_
    · simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, LinearMap.zero_apply]
      have hy : ⁅s ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i, (1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y⁆ =
          (-((P.root' i).baseChange K ((1 : K) ⊗ₜ[ℤ] y) * s)) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i := by
        rw [← lie_skew, ← LinearMap.baseChange_tmul, ChevalleyLieAlgebra.baseChange_cartan_lie_root,
          TensorProduct.neg_tmul]
      rw [hy]
      simp [toralProj]
    · simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, LinearMap.zero_apply,
        LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
      by_cases h0 : P.root i + P.root j = 0
      · rw [ChevalleyLieAlgebra.root_lie_root_of_add_eq_zero c h0, show s ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c
            (P.coroot i) = cartanInclusion K c (s • ((1 : K) ⊗ₜ[ℤ] P.coroot i)) by
          simp [cartanInclusion, TensorProduct.smul_tmul'], toralProj_cartanInclusion, map_smul, hψ, smul_zero]
      · rw [ChevalleyLieAlgebra.root_lie_root]
        by_cases hmem : P.root i + P.root j ∈ Set.range P.root
        · obtain ⟨k, hk⟩ := hmem
          rw [ChevalleyLieAlgebra.rootBracket_of_root_eq_add c hk, TensorProduct.tmul_smul]
          simp [toralProj]
        · rw [ChevalleyLieAlgebra.rootBracket_of_notMem_of_add_ne_zero c hmem h0, TensorProduct.tmul_zero, map_zero,
            map_zero]
  apply LinearMap.ext
  intro x
  have had_x (z : K ⊗[ℤ] ChevalleyLieAlgebra c) :
      ψ (toralProj c ⁅s ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i, z⁆) = 0 :=
    LinearMap.congr_fun had z
  simp [rootExp, Finset.sum_range_succ, pow_succ', LieAlgebra.ad_apply, had_x]

/-- Pulling back a linear form `ψ` on `K ⊗[ℤ] Y` that vanishes on all Levi coroots `i ∈ TauCeti.leviRoots P b J` gives a
degree-`1` element of `leviGroupInvariants K c b J` restricting to `SymmetricAlgebra.ι K _ ψ`. -/
theorem ι_comp_toralProj_mem_leviGroupInvariants (b : P.Base) (J : Set b.support) {ψ : Module.Dual K (K ⊗[ℤ] Y)}
    (hψ : ∀ i ∈ TauCeti.leviRoots P b J, ψ ((1 : K) ⊗ₜ[ℤ] P.coroot i) = 0) :
    SymmetricAlgebra.ι K (Module.Dual K (leviSubalgebra K c b J))
        (ψ ∘ₗ toralProj c ∘ₗ leviInclusion K c b J) ∈ leviGroupInvariants K c b J := by
  refine ⟨fun τ ↦ ?_, fun i hi s ↦ ?_⟩
  · rw [restrictPoly_ι]
    congr 1
    apply LinearMap.ext
    intro x
    change ψ (toralProj c (torusEnd c τ x.1)) = ψ (toralProj c x.1)
    exact congrArg ψ (LinearMap.congr_fun (toralProj_comp_torusEnd c τ) x.1)
  · rw [restrictPoly_ι]
    congr 1
    apply LinearMap.ext
    intro x
    change ψ (toralProj c (rootExp K c i s x.1)) = ψ (toralProj c x.1)
    exact LinearMap.congr_fun (comp_toralProj_comp_rootExp_eq c (hψ i hi) s) x.1

/-- **Degree-`1` surjectivity of Levi Chevalley restriction** on `leviSubalgebra K c b J` when
`(Nat.card P.weylGroup : K) ≠ 0`. -/
theorem exists_mem_leviGroupInvariants_degree_one (hW : (Nat.card P.weylGroup : K) ≠ 0) (b : P.Base)
    (J : Set b.support) {q : PolyFun K (K ⊗[ℤ] Y)}
    (hqW : haveI := c.isReduced; q ∈ leviWeylInvariants K P b J)
    (hq1 : q ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (K ⊗[ℤ] Y)) 1) :
    ∃ p ∈ leviGroupInvariants K c b J,
      p ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (leviSubalgebra K c b J)) 1 ∧
        leviChevalleyRestrict K c b J p = q := by
  let _ := c.isReduced
  let ψ : Module.Dual K (K ⊗[ℤ] Y) :=
    TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv K (Module.Dual K (K ⊗[ℤ] Y)) ⟨q, hq1⟩
  have hψq : SymmetricAlgebra.ι K (Module.Dual K (K ⊗[ℤ] Y)) ψ = q :=
    TauCeti.SymmetricAlgebra.ι_homogeneousSubmoduleOneEquiv_apply K (Module.Dual K (K ⊗[ℤ] Y)) ⟨q, hq1⟩
  have hψcoroot (i : ι) (hi : i ∈ TauCeti.leviRoots P b J) : ψ ((1 : K) ⊗ₜ[ℤ] P.coroot i) = 0 := by
    have hmem : RootPairing.weylGroup.ofIdx P i ∈ (TauCeti.weylCoxeterSystem P b).parabolic J := by
      rw [← closure_ofIdx_leviRoots_eq_parabolic b J]
      exact Subgroup.subset_closure ⟨i, hi, rfl⟩
    have hinv := hqW (RootPairing.weylGroup.ofIdx P i) hmem
    rw [← hψq, restrictPoly_ι] at hinv
    have hfun := LinearMap.congr_fun (SymmetricAlgebra.ι_injective K _ hinv) ((1 : K) ⊗ₜ[ℤ] P.coroot i)
    simp only [LinearMap.comp_apply, weylTorusRep_ofIdx_apply, LinearMap.baseChange_tmul,
      LinearEquiv.coe_toLinearMap, P.coreflection_apply_self, TensorProduct.tmul_neg, map_neg] at hfun
    have h2 : (2 : K) ≠ 0 := two_ne_zero_of_card_weylGroup hW i
    exact (mul_eq_zero.1 (show (2 : K) * ψ ((1 : K) ⊗ₜ[ℤ] P.coroot i) = 0 by linear_combination -hfun)).resolve_left h2
  let p := SymmetricAlgebra.ι K (Module.Dual K (leviSubalgebra K c b J)) (ψ ∘ₗ toralProj c ∘ₗ leviInclusion K c b J)
  refine ⟨p, ι_comp_toralProj_mem_leviGroupInvariants c b J hψcoroot,
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K _ _, ?_⟩
  rw [leviChevalleyRestrict, restrictPoly_ι, ← hψq]
  congr 1
  apply LinearMap.ext
  intro h
  change ψ (toralProj c (cartanInclusion K c h)) = ψ h
  rw [toralProj_cartanInclusion]

/-- **Degree-`1` surjectivity of Chevalley restriction** on `K ⊗[ℤ] ChevalleyLieAlgebra c` when
`(Nat.card P.weylGroup : K) ≠ 0`. -/
theorem exists_mem_groupInvariants_degree_one (hW : (Nat.card P.weylGroup : K) ≠ 0) {q : PolyFun K (K ⊗[ℤ] Y)}
    (hqW : q ∈ weylInvariants K P)
    (hq1 : q ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (K ⊗[ℤ] Y)) 1) :
    ∃ p ∈ groupInvariants K c,
      p ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (K ⊗[ℤ] ChevalleyLieAlgebra c)) 1 ∧
        chevalleyRestrict K c p = q := by
  let ψ : Module.Dual K (K ⊗[ℤ] Y) :=
    TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv K (Module.Dual K (K ⊗[ℤ] Y)) ⟨q, hq1⟩
  have hψq : SymmetricAlgebra.ι K (Module.Dual K (K ⊗[ℤ] Y)) ψ = q :=
    TauCeti.SymmetricAlgebra.ι_homogeneousSubmoduleOneEquiv_apply K (Module.Dual K (K ⊗[ℤ] Y)) ⟨q, hq1⟩
  have hψcoroot (i : ι) : ψ ((1 : K) ⊗ₜ[ℤ] P.coroot i) = 0 := by
    have hinv := hqW (RootPairing.weylGroup.ofIdx P i)
    rw [← hψq, restrictPoly_ι] at hinv
    have hfun := LinearMap.congr_fun (SymmetricAlgebra.ι_injective K _ hinv) ((1 : K) ⊗ₜ[ℤ] P.coroot i)
    simp only [LinearMap.comp_apply, weylTorusRep_ofIdx_apply, LinearMap.baseChange_tmul,
      LinearEquiv.coe_toLinearMap, P.coreflection_apply_self, TensorProduct.tmul_neg, map_neg] at hfun
    have h2 : (2 : K) ≠ 0 := two_ne_zero_of_card_weylGroup hW i
    exact (mul_eq_zero.1 (show (2 : K) * ψ ((1 : K) ⊗ₜ[ℤ] P.coroot i) = 0 by linear_combination -hfun)).resolve_left h2
  let p := SymmetricAlgebra.ι K (Module.Dual K (K ⊗[ℤ] ChevalleyLieAlgebra c)) (ψ ∘ₗ toralProj c)
  have hp : p ∈ groupInvariants K c :=
    ⟨fun τ ↦ by rw [restrictPoly_ι]; congr 1; rw [LinearMap.comp_assoc, toralProj_comp_torusEnd c τ],
     fun i s ↦ by rw [restrictPoly_ι]; congr 1; exact comp_toralProj_comp_rootExp_eq c (hψcoroot i) s⟩
  refine ⟨p, hp, TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K _ _, ?_⟩
  rw [chevalleyRestrict, restrictPoly_ι, ← hψq]
  congr 1
  apply LinearMap.ext
  intro h
  simp

/-- The homogeneous degree-`2` quadratic polynomial function attached to a bilinear form `Φ : LinearMap.BilinForm K V`
in a finite basis `bV : Module.Basis κ K V`. -/
noncomputable def quadPolyOfBilin {V κ : Type*} [AddCommGroup V] [Module K V] [Fintype κ]
    (bV : Module.Basis κ K V) (Φ : LinearMap.BilinForm K V) : PolyFun K V :=
  ∑ r : κ, ∑ s : κ, Φ (bV r) (bV s) •
    (SymmetricAlgebra.ι K (Module.Dual K V) (bV.coord r) *
      SymmetricAlgebra.ι K (Module.Dual K V) (bV.coord s))

/-- `quadPolyOfBilin bV Φ` is homogeneous of degree `2`. -/
theorem quadPolyOfBilin_mem_homogeneousSubmodule {V κ : Type*} [AddCommGroup V] [Module K V] [Fintype κ]
    (bV : Module.Basis κ K V) (Φ : LinearMap.BilinForm K V) :
    quadPolyOfBilin bV Φ ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K V) 2 :=
  Submodule.sum_mem _ fun r _ ↦ Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ <|
    show _ ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K V) (1 + 1) from
      SetLike.mul_mem_graded (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K _ (bV.coord r))
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K _ (bV.coord s))

/-- Expansion of any linear form `ψ : Module.Dual K U` in the dual coordinates of a finite basis `bU`. -/
private theorem dual_eq_sum_coord {U μ : Type*} [AddCommGroup U] [Module K U] [Fintype μ]
    (bU : Module.Basis μ K U) (ψ : Module.Dual K U) :
    ψ = ∑ m : μ, ψ (bU m) • bU.coord m := by
  apply LinearMap.ext
  intro u
  conv_lhs => rw [← bU.sum_repr u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul,
    mul_comm]

/-- Functoriality (and basis-independence) of `quadPolyOfBilin` under `restrictPoly`: pulling back along `f : U →ₗ[K] V`
corresponds to pulling back the bilinear form via `Φ.compl₁₂ f f`. -/
theorem restrictPoly_quadPolyOfBilin {U V μ κ : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [Fintype μ] [Fintype κ] (bU : Module.Basis μ K U) (bV : Module.Basis κ K V) (f : U →ₗ[K] V)
    (Φ : LinearMap.BilinForm K V) :
    restrictPoly f (quadPolyOfBilin bV Φ) = quadPolyOfBilin bU (Φ.compl₁₂ f f) := by
  simp only [quadPolyOfBilin, map_sum, map_smul, map_mul, restrictPoly_ι]
  have hι (r : κ) :
      SymmetricAlgebra.ι K (Module.Dual K U) (bV.coord r ∘ₗ f) =
        ∑ m : μ, bV.coord r (f (bU m)) • SymmetricAlgebra.ι K (Module.Dual K U) (bU.coord m) := by
    conv_lhs => rw [dual_eq_sum_coord bU (bV.coord r ∘ₗ f)]
    simp [map_sum, map_smul]
  simp only [hι, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext s
    rw [Finset.sum_comm]
    arg 2; ext n
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext n
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [← Finset.sum_smul]
  congr 1
  have hsum : ∑ s : κ, ∑ r : κ, Φ (bV r) (bV s) * (bV.coord r (f (bU m)) * bV.coord s (f (bU n))) =
      Φ (∑ r : κ, bV.repr (f (bU m)) r • bV r) (∑ s : κ, bV.repr (f (bU n)) s • bV s) := by
    conv_rhs =>
      rw [map_sum Φ]
      simp only [LinearMap.sum_apply, map_smul Φ, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Module.Basis.coord_apply]
    ring
  rw [hsum, bV.sum_repr, bV.sum_repr, LinearMap.compl₁₂_apply]

/-- If `f : V →ₗ[K] V` is `Φ`-orthogonal (`Φ.IsOrthogonal f`), then `quadPolyOfBilin bV Φ` is `f`-invariant. -/
theorem restrictPoly_quadPolyOfBilin_of_isOrthogonal {V κ : Type*} [AddCommGroup V] [Module K V] [Fintype κ]
    (bV : Module.Basis κ K V) {Φ : LinearMap.BilinForm K V} {f : Module.End K V} (hf : Φ.IsOrthogonal f) :
    restrictPoly f (quadPolyOfBilin bV Φ) = quadPolyOfBilin bV Φ := by
  rw [restrictPoly_quadPolyOfBilin bV bV f Φ]
  congr 1
  exact LinearMap.ext₂ hf

/-- Every `B : InvariantLieForm K P` yields a homogeneous degree-`2` polynomial in `groupInvariants K c` whose
Chevalley restriction is `quadPolyOfBilin bT B.torusForm`. -/
theorem quadPolyOfBilin_toBilinForm_mem_groupInvariants {κ : Type*} [Fintype κ]
    (bG : Module.Basis κ K (K ⊗[ℤ] ChevalleyLieAlgebra c)) (hW : (Nat.card P.weylGroup : K) ≠ 0)
    (B : InvariantLieForm K P) :
    quadPolyOfBilin bG (B.toBilinForm c) ∈ groupInvariants K c :=
  ⟨fun τ ↦ restrictPoly_quadPolyOfBilin_of_isOrthogonal bG
      (B.toBilinForm_isOrthogonal_torus c τ (torusEnd_tmul_cartan c τ) fun i ↦ torusEnd_tmul_root c τ 1 i),
   fun i s ↦ restrictPoly_quadPolyOfBilin_of_isOrthogonal bG
      (isOrthogonal_exp_ad_root c (two_ne_zero_of_card_weylGroup hW i) (B.toBilinForm_lieInvariant c) i s)⟩

/-- Chevalley restriction of `quadPolyOfBilin bG (B.toBilinForm c)` equals `quadPolyOfBilin bT B.torusForm`. -/
theorem chevalleyRestrict_quadPolyOfBilin_toBilinForm {μ κ : Type*} [Fintype μ] [Fintype κ]
    (bT : Module.Basis μ K (K ⊗[ℤ] Y)) (bG : Module.Basis κ K (K ⊗[ℤ] ChevalleyLieAlgebra c))
    (B : InvariantLieForm K P) :
    chevalleyRestrict K c (quadPolyOfBilin bG (B.toBilinForm c)) = quadPolyOfBilin bT B.torusForm := by
  rw [chevalleyRestrict, restrictPoly_quadPolyOfBilin bT bG (cartanInclusion K c) (B.toBilinForm c)]
  congr 1
  exact B.restrictTorus_toBilinForm c

/-- Polarization of any homogeneous degree-`2` polynomial function `q : PolyFun K V` when `(2 : K) ≠ 0`: `q` is
represented by the unique symmetric bilinear form `(x, y) ↦ 2⁻¹ * (q(x + y) - q(x) - q(y))`. -/
private theorem exists_symm_bilinForm_of_mem_homogeneousSubmodule_two {V κ : Type*} [AddCommGroup V] [Module K V]
    [Fintype κ] (bV : Module.Basis κ K V) (h2 : (2 : K) ≠ 0)
    {q : PolyFun K V} (hq : q ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K V) 2) :
    ∃ Φ : LinearMap.BilinForm K V, Φ.IsSymm ∧ quadPolyOfBilin bV Φ = q ∧
      ∀ x y : V, Φ x y = (2 : K)⁻¹ * (evalPoly (x + y) q - evalPoly x q - evalPoly y q) := by
  rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_two] at hq
  refine Submodule.mul_induction_on hq (fun u hu v hv ↦ ?_) ?_
  · obtain ⟨ψ, rfl⟩ := hu
    obtain ⟨φ, rfl⟩ := hv
    let Φ : LinearMap.BilinForm K V := (2 : K)⁻¹ • (ψ.smulRight φ + φ.smulRight ψ)
    have hval (x y : V) :
        Φ x y = (2 : K)⁻¹ * (evalPoly (x + y) (SymmetricAlgebra.ι K _ ψ * SymmetricAlgebra.ι K _ φ) -
          evalPoly x (SymmetricAlgebra.ι K _ ψ * SymmetricAlgebra.ι K _ φ) -
          evalPoly y (SymmetricAlgebra.ι K _ ψ * SymmetricAlgebra.ι K _ φ)) := by
      simp only [Φ, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smulRight_apply, map_mul, evalPoly_ι, map_add,
        smul_eq_mul]
      ring
    have hsymm : Φ.IsSymm := ⟨fun x y ↦ by
      simp only [Φ, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smulRight_apply, smul_eq_mul]
      ring⟩
    refine ⟨Φ, hsymm, ?_, hval⟩
    have hquad : quadPolyOfBilin bV Φ =
        (2 : K)⁻¹ • ((∑ r : κ, ψ (bV r) • SymmetricAlgebra.ι K (Module.Dual K V) (bV.coord r)) *
            (∑ s : κ, φ (bV s) • SymmetricAlgebra.ι K (Module.Dual K V) (bV.coord s)) +
          (∑ r : κ, φ (bV r) • SymmetricAlgebra.ι K (Module.Dual K V) (bV.coord r)) *
            (∑ s : κ, ψ (bV s) • SymmetricAlgebra.ι K (Module.Dual K V) (bV.coord s))) := by
      simp only [quadPolyOfBilin, Φ, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
        smul_eq_mul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Finset.smul_sum, ← Finset.sum_add_distrib,
        ← add_smul, smul_smul]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_comm (SymmetricAlgebra.ι K (Module.Dual K V) (bV.coord s))]
      congr 1
      ring
    have hsumψ : ∑ r : κ, ψ (bV r) • SymmetricAlgebra.ι K (Module.Dual K V) (bV.coord r) =
        SymmetricAlgebra.ι K (Module.Dual K V) ψ := by
      conv_rhs => rw [dual_eq_sum_coord bV ψ]
      rw [map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ (map_smul _ _ _).symm
    have hsumφ : ∑ r : κ, φ (bV r) • SymmetricAlgebra.ι K (Module.Dual K V) (bV.coord r) =
        SymmetricAlgebra.ι K (Module.Dual K V) φ := by
      conv_rhs => rw [dual_eq_sum_coord bV φ]
      rw [map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ (map_smul _ _ _).symm
    rw [hquad, hsumψ, hsumφ, mul_comm (SymmetricAlgebra.ι K (Module.Dual K V) φ), ← two_smul K, smul_smul,
      inv_mul_cancel₀ h2, one_smul]
  · rintro q₁ q₂ ⟨Φ₁, hS₁, hQ₁, hV₁⟩ ⟨Φ₂, hS₂, hQ₂, hV₂⟩
    refine ⟨Φ₁ + Φ₂, ⟨fun x y ↦ by simp [hS₁.eq x y, hS₂.eq x y]⟩, ?_, fun x y ↦ ?_⟩
    · rw [← hQ₁, ← hQ₂]
      simp only [quadPolyOfBilin, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
    · simp only [LinearMap.add_apply, hV₁, hV₂, map_add]
      ring

/-- **Degree-`2` (quadratic) surjectivity of Chevalley restriction (Theorem 4.8 Piece `4.8b`, part (c)).** Over every
field `K` with `(Nat.card P.weylGroup : K) ≠ 0`, every homogeneous degree-`2` Weyl-invariant polynomial function on
`K ⊗[ℤ] Y` lifts to a homogeneous degree-`2` `G`-invariant polynomial function on `K ⊗[ℤ] ChevalleyLieAlgebra c`. -/
theorem exists_mem_groupInvariants_degree_two [Module.Finite ℤ Y] (hW : (Nat.card P.weylGroup : K) ≠ 0)
    {q : PolyFun K (K ⊗[ℤ] Y)} (hqW : q ∈ weylInvariants K P)
    (hq2 : q ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (K ⊗[ℤ] Y)) 2) :
    ∃ p ∈ groupInvariants K c,
      p ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (K ⊗[ℤ] ChevalleyLieAlgebra c)) 2 ∧
        chevalleyRestrict K c p = q := by
  classical
  by_cases hempty : IsEmpty ι
  · refine ⟨restrictPoly (toralProj c) q, ⟨fun τ ↦ ?_, fun i _ ↦ hempty.elim i⟩,
      restrictPoly_mem_homogeneousSubmodule (toralProj c) hq2, ?_⟩
    · rw [restrictPoly_restrictPoly, toralProj_comp_torusEnd]
    · rw [chevalleyRestrict, restrictPoly_restrictPoly, toralProj_comp_cartanInclusion, restrictPoly_id,
        AlgHom.id_apply]
  · obtain ⟨i₀⟩ := not_isEmpty_iff.1 hempty
    have h2 : (2 : K) ≠ 0 := two_ne_zero_of_card_weylGroup hW i₀
    have := Fintype.ofFinite ι
    have : Module.Finite K (K ⊗[ℤ] Y) := inferInstance
    have : Module.Finite K ((K ⊗[ℤ] Y) × (ι →₀ K)) := inferInstance
    have : Module.Finite K (K ⊗[ℤ] ChevalleyLieAlgebra c) := Module.Finite.equiv (baseChangeEquiv c K).symm
    let bT := Module.finBasis K (K ⊗[ℤ] Y)
    let bG := Module.finBasis K (K ⊗[ℤ] ChevalleyLieAlgebra c)
    obtain ⟨Φ, hSymm, hQuad, hVal⟩ := exists_symm_bilinForm_of_mem_homogeneousSubmodule_two bT h2 hq2
    have hrefl (i : ι) (x y : K ⊗[ℤ] Y) :
        Φ ((P.coreflection i).toLinearMap.baseChange K x) ((P.coreflection i).toLinearMap.baseChange K y) = Φ x y := by
      have hw := hqW (RootPairing.weylGroup.ofIdx P i)
      have hev (z : K ⊗[ℤ] Y) : evalPoly ((P.coreflection i).toLinearMap.baseChange K z) q = evalPoly z q := by
        rw [← weylTorusRep_ofIdx_apply (K := K) (P := P), ← evalPoly_restrictPoly, hw]
      rw [hVal, hVal, ← map_add, hev (x + y), hev x, hev y]
    let B : InvariantLieForm K P := InvariantLieForm.ofReflectionInvariant h2 Φ hSymm hrefl
    refine ⟨quadPolyOfBilin bG (B.toBilinForm c),
      quadPolyOfBilin_toBilinForm_mem_groupInvariants c bG hW B,
      quadPolyOfBilin_mem_homogeneousSubmodule bG (B.toBilinForm c), ?_⟩
    rw [chevalleyRestrict_quadPolyOfBilin_toBilinForm c bT bG B]
    exact hQuad

/-- **Filtered degree-`≤ 2` surjectivity of Chevalley restriction.** Over every field `K` with
`(Nat.card P.weylGroup : K) ≠ 0`, every Weyl-invariant polynomial function `q = q₀ + q₁ + q₂` of degree at most `2` on
`K ⊗[ℤ] Y` lifts to `groupInvariants K c`. -/
theorem exists_mem_groupInvariants_degree_le_two [Module.Finite ℤ Y] (hW : (Nat.card P.weylGroup : K) ≠ 0)
    {q q₀ q₁ q₂ : PolyFun K (K ⊗[ℤ] Y)} (hqW : q ∈ weylInvariants K P)
    (hq₀ : q₀ ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (K ⊗[ℤ] Y)) 0)
    (hq₁ : q₁ ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (K ⊗[ℤ] Y)) 1)
    (hq₂ : q₂ ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (K ⊗[ℤ] Y)) 2)
    (hsum : q = q₀ + q₁ + q₂) : ∃ p ∈ groupInvariants K c, chevalleyRestrict K c p = q := by
  let H := TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (K ⊗[ℤ] Y))
  have hdecomp (n : ℕ) {r : PolyFun K (K ⊗[ℤ] Y)} (hr : r ∈ H n) :
      (DirectSum.decompose H r n : PolyFun K (K ⊗[ℤ] Y)) = r := by
    rw [DirectSum.decompose_of_mem_same H hr]
  have hdiff (m n : ℕ) (hmn : m ≠ n) {r : PolyFun K (K ⊗[ℤ] Y)} (hr : r ∈ H m) :
      (DirectSum.decompose H r n : PolyFun K (K ⊗[ℤ] Y)) = 0 := by
    rw [DirectSum.decompose_of_mem_ne H hr hmn]
  have hq₁_eq : q₁ = (DirectSum.decompose H q 1 : PolyFun K (K ⊗[ℤ] Y)) := by
    rw [hsum, DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply, DirectSum.add_apply,
      Submodule.coe_add, Submodule.coe_add, hdiff 0 1 (by decide) hq₀, hdecomp 1 hq₁, hdiff 2 1 (by decide) hq₂,
      zero_add, add_zero]
  have hq₂_eq : q₂ = (DirectSum.decompose H q 2 : PolyFun K (K ⊗[ℤ] Y)) := by
    rw [hsum, DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply, DirectSum.add_apply,
      Submodule.coe_add, Submodule.coe_add, hdiff 0 2 (by decide) hq₀, hdiff 1 2 (by decide) hq₁, hdecomp 2 hq₂,
      zero_add, zero_add]
  obtain ⟨p₀, hp₀, -, h₀⟩ := exists_mem_groupInvariants_degree_zero c hq₀
  obtain ⟨p₁, hp₁, -, h₁⟩ := exists_mem_groupInvariants_degree_one c hW
    (hq₁_eq ▸ decompose_mem_weylInvariants hqW 1) hq₁
  obtain ⟨p₂, hp₂, -, h₂⟩ := exists_mem_groupInvariants_degree_two c hW
    (hq₂_eq ▸ decompose_mem_weylInvariants hqW 2) hq₂
  refine ⟨p₀ + p₁ + p₂, (groupInvariants K c).add_mem ((groupInvariants K c).add_mem hp₀ hp₁) hp₂, ?_⟩
  rw [map_add, map_add, h₀, h₁, h₂, hsum]

end LowDegree

/-! ### Part (d): All-degree full `K`-algebra isomorphisms (`AlgEquiv`) -/

section AllDegreeEquiv

/-- When `[IsEmpty ι]`, `cartanInclusion K c` and `toralProj c` are mutually inverse, so Chevalley restriction is a
full `K`-algebra isomorphism `groupInvariants K c ≃ₐ[K] weylInvariants K P` in all degrees over every field `K`. -/
noncomputable def chevalleyRestrictEquivOfIsEmpty [IsEmpty ι] (hW : (Nat.card P.weylGroup : K) ≠ 0) :
    groupInvariants K c ≃ₐ[K] weylInvariants K P :=
  AlgEquiv.ofBijective (chevalleyRestrictHom c hW) <| by
    have hcartan_toral : cartanInclusion K c ∘ₗ toralProj c = LinearMap.id := by
      apply LinearMap.ext
      intro x
      apply (baseChangeEquiv c K).injective
      refine Prod.ext (by simp [toralProj]) (Finsupp.ext fun i ↦ IsEmpty.elim ‹IsEmpty ι› i)
    refine ⟨fun p q h ↦ Subtype.ext ?_, fun q ↦ ?_⟩
    · have hval : chevalleyRestrict K c p.1 = chevalleyRestrict K c q.1 := congrArg Subtype.val h
      have hlhs : restrictPoly (toralProj c) (chevalleyRestrict K c p.1) = p.1 := by
        rw [chevalleyRestrict, restrictPoly_restrictPoly, hcartan_toral, restrictPoly_id, AlgHom.id_apply]
      have hrhs : restrictPoly (toralProj c) (chevalleyRestrict K c q.1) = q.1 := by
        rw [chevalleyRestrict, restrictPoly_restrictPoly, hcartan_toral, restrictPoly_id, AlgHom.id_apply]
      rw [← hlhs, hval, hrhs]
    · refine ⟨⟨restrictPoly (toralProj c) q.1, ⟨fun τ ↦ ?_, fun i _ ↦ IsEmpty.elim ‹IsEmpty ι› i⟩⟩, Subtype.ext ?_⟩
      · rw [restrictPoly_restrictPoly, toralProj_comp_torusEnd]
      · change chevalleyRestrict K c (restrictPoly (toralProj c) q.1) = q.1
        rw [chevalleyRestrict, restrictPoly_restrictPoly, toralProj_comp_cartanInclusion, restrictPoly_id,
          AlgHom.id_apply]

omit [Finite ι] in
/-- The Levi root set of `J = ∅` is empty, because no root vector in a `RootPairing` is zero. -/
@[simp]
theorem leviRoots_empty (b : P.Base) : TauCeti.leviRoots P b (∅ : Set b.support) = ∅ := by
  ext i
  simp only [TauCeti.mem_leviRoots, Set.image_empty, Submodule.span_empty, Submodule.mem_bot, Set.mem_empty_iff_false,
    iff_false]
  intro h0
  have hpair : (P.root' i) (P.coroot i) = 0 := by
    change P.toLinearMap (P.root i) (P.coroot i) = 0
    rw [h0, map_zero, LinearMap.zero_apply]
  rw [P.root'_coroot_eq_pairing, P.pairing_same] at hpair
  omega

/-- **All-degree `K`-algebra isomorphism for the maximal-torus Levi subalgebra (`J = ∅`).** Over every field `K` with
`(Nat.card P.weylGroup : K) ≠ 0`, `leviChevalleyRestrictHom c hW b ∅` is an isomorphism in all degrees. -/
noncomputable def leviChevalleyRestrictEquivEmpty (hW : (Nat.card P.weylGroup : K) ≠ 0) (b : P.Base) :
    haveI := c.isReduced
    leviGroupInvariants K c b ∅ ≃ₐ[K] leviWeylInvariants K P b ∅ :=
  letI := c.isReduced
  AlgEquiv.ofBijective (leviChevalleyRestrictHom c hW b ∅) <| by
    let πL : leviSubalgebra K c b ∅ →ₗ[K] (K ⊗[ℤ] Y) := toralProj c ∘ₗ leviInclusion K c b ∅
    have hπ_comp : πL ∘ₗ leviCartanInclusion K c b ∅ = LinearMap.id := by
      apply LinearMap.ext
      intro h
      change toralProj c (cartanInclusion K c h) = h
      exact toralProj_cartanInclusion c h
    have hcomp_π : leviCartanInclusion K c b ∅ ∘ₗ πL = LinearMap.id := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      apply (baseChangeEquiv c K).injective
      refine Prod.ext (by simp [πL, toralProj, leviInclusion]; rfl) (Finsupp.ext fun i ↦ ?_)
      have hi : i ∉ TauCeti.leviRoots P b (∅ : Set b.support) := by simp
      simpa using (x.2 i hi).symm
    refine ⟨fun p q h ↦ Subtype.ext ?_, fun q ↦ ?_⟩
    · have hval : leviChevalleyRestrict K c b ∅ p.1 = leviChevalleyRestrict K c b ∅ q.1 := congrArg Subtype.val h
      have hlhs : restrictPoly πL (leviChevalleyRestrict K c b ∅ p.1) = p.1 := by
        rw [leviChevalleyRestrict, restrictPoly_restrictPoly, hcomp_π, restrictPoly_id, AlgHom.id_apply]
      have hrhs : restrictPoly πL (leviChevalleyRestrict K c b ∅ q.1) = q.1 := by
        rw [leviChevalleyRestrict, restrictPoly_restrictPoly, hcomp_π, restrictPoly_id, AlgHom.id_apply]
      rw [← hlhs, hval, hrhs]
    · refine ⟨⟨restrictPoly πL q.1, ⟨fun τ ↦ ?_, fun i hi _ ↦ ?_⟩⟩, Subtype.ext ?_⟩
      · rw [restrictPoly_restrictPoly]
        congr 2
        apply LinearMap.ext
        intro x
        change toralProj c (torusEnd c τ x.1) = toralProj c x.1
        exact LinearMap.congr_fun (toralProj_comp_torusEnd c τ) x.1
      · rw [leviRoots_empty] at hi
        exact hi.elim
      · change leviChevalleyRestrict K c b ∅ (restrictPoly πL q.1) = q.1
        rw [leviChevalleyRestrict, restrictPoly_restrictPoly, hπ_comp, restrictPoly_id, AlgHom.id_apply]

/-- **All-degree surjectivity of Chevalley restriction for every rank-one `sl₂` Levi subalgebra (`J = {j}`).**
Over every field `K` with `(Nat.card P.weylGroup : K) ≠ 0`, `leviChevalleyRestrictHom c hW b {j}` is surjective in all
degrees for every simple root `j : b.support`. -/
theorem leviChevalleyRestrictHom_surjective_singleton [Module.Finite ℤ Y] (hW : (Nat.card P.weylGroup : K) ≠ 0)
    (b : P.Base) (j : b.support) :
    haveI := c.isReduced
    Function.Surjective (leviChevalleyRestrictHom c hW b {j}) := by
  classical
  let _ := c.isReduced
  let i₀ : ι := (j : ι)
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_card_weylGroup hW i₀
  let α : Module.Dual K (K ⊗[ℤ] Y) := (P.root' i₀).baseChange K
  let v₀ : K ⊗[ℤ] Y := (1 : K) ⊗ₜ[ℤ] P.coroot i₀
  have hαv₀ : α v₀ = 2 := by simp [α, v₀, i₀]
  let R : Subalgebra K (PolyFun K (K ⊗[ℤ] Y)) :=
    ((leviChevalleyRestrict K c b {j}).comp (leviGroupInvariants K c b {j}).val).range
  -- Step 1: every parabolic Weyl group element of `{j}` lies in `{1, ofIdx P i₀}`.
  have hpar : (TauCeti.weylCoxeterSystem P b).parabolic {j} ≤
      ({ carrier := {w | w = 1 ∨ w = RootPairing.weylGroup.ofIdx P i₀}
         one_mem' := Or.inl rfl
         mul_mem' := by
           rintro u v (rfl | rfl) (rfl | rfl)
           · exact Or.inl (mul_one 1)
           · exact Or.inr (one_mul _)
           · exact Or.inr (mul_one _)
           · exact Or.inl (RootPairing.weylGroup.ofIdx_mul_self P i₀)
         inv_mem' := by
           rintro u (rfl | rfl)
           · exact Or.inl inv_one
           · refine Or.inr (inv_eq_of_mul_eq_one_right (RootPairing.weylGroup.ofIdx_mul_self P i₀)) } :
        Subgroup P.weylGroup) :=
    (TauCeti.weylCoxeterSystem P b).parabolic_le_iff.2 fun k hk ↦ by
      rw [Set.mem_singleton_iff.1 hk]
      exact Or.inr (TauCeti.weylCoxeterSystem_simple P b j)
  -- Step 2: every degree-1 linear form `ψ` vanishing at `v₀` lies in `R`.
  have hdeg1 {ψ : Module.Dual K (K ⊗[ℤ] Y)} (hψ : ψ v₀ = 0) :
      SymmetricAlgebra.ι K (Module.Dual K (K ⊗[ℤ] Y)) ψ ∈ R := by
    have hψ_levi (i : ι) (hi : i ∈ TauCeti.leviRoots P b {j}) : ψ ((1 : K) ⊗ₜ[ℤ] P.coroot i) = 0 := by
      have hmem : RootPairing.weylGroup.ofIdx P i ∈ (TauCeti.weylCoxeterSystem P b).parabolic {j} := by
        rw [← closure_ofIdx_leviRoots_eq_parabolic b {j}]
        exact Subgroup.subset_closure ⟨i, hi, rfl⟩
      have hofIdx : RootPairing.weylGroup.ofIdx P i = RootPairing.weylGroup.ofIdx P i₀ :=
        (hpar hmem).resolve_left (RootPairing.weylGroup.ofIdx_ne_one P i)
      have hs_eq : (P.coreflection i).toLinearMap.baseChange K ((1 : K) ⊗ₜ[ℤ] P.coroot i) =
          (P.coreflection i₀).toLinearMap.baseChange K ((1 : K) ⊗ₜ[ℤ] P.coroot i) := by
        rw [← weylTorusRep_ofIdx_apply (K := K) (P := P), ← weylTorusRep_ofIdx_apply (K := K) (P := P), hofIdx]
      have hneg : (P.coreflection i).toLinearMap.baseChange K ((1 : K) ⊗ₜ[ℤ] P.coroot i) =
          -((1 : K) ⊗ₜ[ℤ] P.coroot i) := by simp [TensorProduct.tmul_neg]
      have hfix : ψ ((P.coreflection i₀).toLinearMap.baseChange K ((1 : K) ⊗ₜ[ℤ] P.coroot i)) =
          ψ ((1 : K) ⊗ₜ[ℤ] P.coroot i) := by
        rw [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap, RootPairing.coreflection_apply,
          TensorProduct.tmul_sub, TensorProduct.tmul_smul, map_sub, map_zsmul,
          show (1 : K) ⊗ₜ[ℤ] P.coroot i₀ = v₀ from rfl, hψ, smul_zero, sub_zero]
      have heq : -ψ ((1 : K) ⊗ₜ[ℤ] P.coroot i) = ψ ((1 : K) ⊗ₜ[ℤ] P.coroot i) := by
        rw [← map_neg, ← hneg, hs_eq, hfix]
      exact (mul_eq_zero.1 (show (2 : K) * ψ ((1 : K) ⊗ₜ[ℤ] P.coroot i) = 0 by linear_combination -heq)).resolve_left h2
    refine ⟨⟨SymmetricAlgebra.ι K _ (ψ ∘ₗ toralProj c ∘ₗ leviInclusion K c b {j}),
      ι_comp_toralProj_mem_leviGroupInvariants c b {j} hψ_levi⟩, ?_⟩
    change leviChevalleyRestrict K c b {j}
      (SymmetricAlgebra.ι K _ (ψ ∘ₗ toralProj c ∘ₗ leviInclusion K c b {j})) = _
    rw [leviChevalleyRestrict, restrictPoly_ι]
    congr 1
    apply LinearMap.ext
    intro h
    change ψ (toralProj c (cartanInclusion K c h)) = ψ h
    exact congrArg ψ (toralProj_cartanInclusion c h)
  -- Step 3: `(ι α)^2` lies in `R`, isolated from `B₀ : InvariantLieForm K P`.
  have hα2 : SymmetricAlgebra.ι K (Module.Dual K (K ⊗[ℤ] Y)) α ^ 2 ∈ R := by
    have := Fintype.ofFinite ι
    have : Module.Finite K (K ⊗[ℤ] Y) := inferInstance
    have : Module.Finite K ((K ⊗[ℤ] Y) × (ι →₀ K)) := inferInstance
    have : Module.Finite K (K ⊗[ℤ] ChevalleyLieAlgebra c) := Module.Finite.equiv (baseChangeEquiv c K).symm
    let bT := Module.finBasis K (K ⊗[ℤ] Y)
    let bG := Module.finBasis K (K ⊗[ℤ] ChevalleyLieAlgebra c)
    obtain ⟨B₀, hB₀, -⟩ := exists_invariantLieForm (K := K) (P := P) hW
    have hQ₀ : quadPolyOfBilin bT B₀.torusForm ∈ R := by
      refine ⟨⟨leviAmbientRestrict K c b {j} (quadPolyOfBilin bG (B₀.toBilinForm c)),
        leviAmbientRestrict_mem_leviGroupInvariants c b {j}
          (quadPolyOfBilin_toBilinForm_mem_groupInvariants c bG hW B₀)⟩, ?_⟩
      change leviChevalleyRestrict K c b {j}
        (leviAmbientRestrict K c b {j} (quadPolyOfBilin bG (B₀.toBilinForm c))) = _
      rw [← AlgHom.comp_apply, leviChevalleyRestrict_comp_leviAmbientRestrict,
        chevalleyRestrict_quadPolyOfBilin_toBilinForm c bT bG B₀]
    let π₀ : (K ⊗[ℤ] Y) →ₗ[K] (K ⊗[ℤ] Y) := LinearMap.id - ((2 : K)⁻¹ • α).smulRight v₀
    have hπ₀_v₀ : π₀ v₀ = 0 := by
      simp [π₀, LinearMap.smulRight_apply, hαv₀, inv_mul_cancel₀ h2]
    have hα_π₀ (x : K ⊗[ℤ] Y) : α (π₀ x) = 0 := by
      simp only [π₀, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
        map_sub, map_smul, hαv₀, smul_eq_mul]
      rw [mul_comm ((2 : K)⁻¹), mul_assoc, inv_mul_cancel₀ h2, mul_one, sub_self]
    have hQz : quadPolyOfBilin bT (B₀.torusForm.compl₁₂ π₀ π₀) ∈ R := by
      rw [← restrictPoly_quadPolyOfBilin bT bT π₀ B₀.torusForm]
      simp only [quadPolyOfBilin, map_sum, map_smul, map_mul, restrictPoly_ι]
      exact R.sum_mem fun r _ ↦ R.sum_mem fun s _ ↦ Subalgebra.smul_mem R
        (R.mul_mem (hdeg1 (by simp [hπ₀_v₀])) (hdeg1 (by simp [hπ₀_v₀]))) _
    have hdiff_form : B₀.torusForm - B₀.torusForm.compl₁₂ π₀ π₀ =
        ((2 : K)⁻¹ * B₀.rootValue i₀) • α.smulRight α := by
      refine LinearMap.ext₂ fun x y ↦ ?_
      have hx : x = π₀ x + ((2 : K)⁻¹ * α x) • v₀ := by
        simp [π₀, LinearMap.smulRight_apply]
      have hy : y = π₀ y + ((2 : K)⁻¹ * α y) • v₀ := by
        simp [π₀, LinearMap.smulRight_apply]
      have hBv₀ (z : K ⊗[ℤ] Y) : B₀.torusForm z v₀ = B₀.rootValue i₀ * α z := B₀.torusForm_coroot z i₀
      have hv₀B (z : K ⊗[ℤ] Y) : B₀.torusForm v₀ z = B₀.rootValue i₀ * α z :=
        (B₀.isSymm.eq v₀ z).trans (hBv₀ z)
      rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.compl₁₂_apply]
      conv_lhs => arg 1; rw [hx, hy]
      simp only [LinearMap.smul_apply, LinearMap.smulRight_apply,
        map_add, map_smul, LinearMap.add_apply, hBv₀, hv₀B, hα_π₀, hαv₀, smul_eq_mul]
      have h2inv : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
      linear_combination ((2 : K)⁻¹ * B₀.rootValue i₀ * α x * α y) * h2inv
    let c₀ : K := (2 : K)⁻¹ * B₀.rootValue i₀
    have hdiff_poly : quadPolyOfBilin bT B₀.torusForm - quadPolyOfBilin bT (B₀.torusForm.compl₁₂ π₀ π₀) =
        c₀ • (SymmetricAlgebra.ι K (Module.Dual K (K ⊗[ℤ] Y)) α ^ 2) := by
      have hsub : quadPolyOfBilin bT B₀.torusForm - quadPolyOfBilin bT (B₀.torusForm.compl₁₂ π₀ π₀) =
          quadPolyOfBilin bT (B₀.torusForm - B₀.torusForm.compl₁₂ π₀ π₀) := by
        simp only [quadPolyOfBilin, LinearMap.sub_apply, sub_smul, Finset.sum_sub_distrib]
      have hα_sum : ∑ r, α (bT r) • SymmetricAlgebra.ι K (Module.Dual K (K ⊗[ℤ] Y)) (bT.coord r) =
          SymmetricAlgebra.ι K (Module.Dual K (K ⊗[ℤ] Y)) α := by
        conv_rhs => rw [dual_eq_sum_coord bT α]
        rw [map_sum]
        exact Finset.sum_congr rfl fun r _ ↦ (map_smul _ _ _).symm
      rw [hsub, hdiff_form]
      simp only [c₀, quadPolyOfBilin, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul, pow_two,
        ← hα_sum, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_comm (SymmetricAlgebra.ι K (Module.Dual K (K ⊗[ℤ] Y)) (bT.coord s))]
      congr 1
      ring
    have hmem_scaled : c₀ • (SymmetricAlgebra.ι K (Module.Dual K (K ⊗[ℤ] Y)) α ^ 2) ∈ R := by
      rw [← hdiff_poly]
      exact R.sub_mem hQ₀ hQz
    have hc₀ : c₀ ≠ 0 := mul_ne_zero (inv_ne_zero h2) (hB₀.2 i₀)
    have hmem_inv := Subalgebra.smul_mem R hmem_scaled c₀⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hc₀, one_smul] at hmem_inv
  -- Step 4: every polynomial on `K ⊗[ℤ] Y` decomposes as `a + d * ι α` with `a, d ∈ R`.
  let M : Subalgebra K (PolyFun K (K ⊗[ℤ] Y)) :=
    { carrier := {u | ∃ a ∈ R, ∃ d ∈ R, u = a + d * SymmetricAlgebra.ι K _ α}
      one_mem' := ⟨1, R.one_mem, 0, R.zero_mem, by simp⟩
      zero_mem' := ⟨0, R.zero_mem, 0, R.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁, d₁, hd₁, rfl⟩ ⟨a₂, ha₂, d₂, hd₂, rfl⟩
        exact ⟨a₁ + a₂, R.add_mem ha₁ ha₂, d₁ + d₂, R.add_mem hd₁ hd₂, by ring⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, d₁, hd₁, rfl⟩ ⟨a₂, ha₂, d₂, hd₂, rfl⟩
        exact ⟨a₁ * a₂ + d₁ * d₂ * (SymmetricAlgebra.ι K _ α ^ 2),
          R.add_mem (R.mul_mem ha₁ ha₂) (R.mul_mem (R.mul_mem hd₁ hd₂) hα2),
          a₁ * d₂ + d₁ * a₂, R.add_mem (R.mul_mem ha₁ hd₂) (R.mul_mem hd₁ ha₂), by ring⟩
      algebraMap_mem' r := ⟨algebraMap K _ r, R.algebraMap_mem r, 0, R.zero_mem, by simp⟩ }
  have hM_top : M = ⊤ := by
    rw [eq_top_iff]
    have hadj : Algebra.adjoin K (Set.range (SymmetricAlgebra.ι K (Module.Dual K (K ⊗[ℤ] Y)))) ≤ M :=
      Algebra.adjoin_le <| by
        rintro _ ⟨ψ, rfl⟩
        let ψ₀ : Module.Dual K (K ⊗[ℤ] Y) := ψ - ((2 : K)⁻¹ * ψ v₀) • α
        have hψ₀ : ψ₀ v₀ = 0 := by
          simp only [ψ₀, LinearMap.sub_apply, LinearMap.smul_apply, hαv₀, smul_eq_mul]
          rw [mul_comm ((2 : K)⁻¹) (ψ v₀), mul_assoc, inv_mul_cancel₀ h2, mul_one, sub_self]
        refine ⟨SymmetricAlgebra.ι K _ ψ₀, hdeg1 hψ₀, algebraMap K _ ((2 : K)⁻¹ * ψ v₀), R.algebraMap_mem _, ?_⟩
        simp only [ψ₀, map_sub, map_smul, ← Algebra.smul_def, sub_add_cancel]
    rwa [SymmetricAlgebra.adjoin_range_ι] at hadj
  -- Step 5: average under `s_{i₀}` to conclude `q = a ∈ R` for every `q ∈ leviWeylInvariants K P b {j}`.
  intro q
  have hqM : q.1 ∈ M := by rw [hM_top]; trivial
  obtain ⟨a, ha, d, hd, hq_eq⟩ := hqM
  let s₀ := weylTorusRep K P (RootPairing.weylGroup.ofIdx P i₀)
  have hs₀_mem : RootPairing.weylGroup.ofIdx P i₀ ∈ (TauCeti.weylCoxeterSystem P b).parabolic {j} := by
    rw [← TauCeti.weylCoxeterSystem_simple P b j]
    exact (TauCeti.weylCoxeterSystem P b).simple_mem_parabolic (Set.mem_singleton j)
  have hR_fix {u : PolyFun K (K ⊗[ℤ] Y)} (hu : u ∈ R) : restrictPoly s₀ u = u := by
    obtain ⟨p, rfl⟩ := hu
    exact leviChevalleyRestrict_mem_leviWeylInvariants c hW b {j} p.2 _ hs₀_mem
  have hα_neg : restrictPoly s₀ (SymmetricAlgebra.ι K _ α) = -SymmetricAlgebra.ι K _ α := by
    rw [restrictPoly_ι, ← map_neg]
    congr 1
    apply LinearMap.ext
    intro h
    simp only [s₀, LinearMap.comp_apply, weylTorusRep_ofIdx_apply, LinearMap.neg_apply]
    have hcoref : (P.coreflection i₀).toLinearMap.baseChange K h = h - α h • v₀ := by
      induction h using TensorProduct.inductionOn with
      | tmul r y => simp [α, v₀, i₀, RootPairing.coreflection_apply, TensorProduct.tmul_sub, TensorProduct.smul_tmul']
      | add x y hx hy =>
        simp only [α, map_add, add_smul] at hx hy ⊢
        rw [hx, hy]
        abel
    rw [hcoref, map_sub, map_smul, hαv₀, smul_eq_mul]
    ring
  have hsq : restrictPoly s₀ q.1 = q.1 := q.2 _ hs₀_mem
  rw [hq_eq, map_add, map_mul, hR_fix ha, hR_fix hd, hα_neg, mul_neg] at hsq
  have hqa : q.1 = a := by
    have hnt : -(d * SymmetricAlgebra.ι K _ α) = d * SymmetricAlgebra.ι K _ α := add_left_cancel hsq
    have h2t : (2 : K) • (d * SymmetricAlgebra.ι K _ α) = 0 := by
      rw [two_smul]
      nth_rw 1 [← hnt]
      exact neg_add_cancel _
    have ht0 : d * SymmetricAlgebra.ι K _ α = 0 := by
      simpa [smul_smul, inv_mul_cancel₀ h2] using congrArg ((2 : K)⁻¹ • ·) h2t
    rw [hq_eq, ht0, add_zero]
  rw [← hqa] at ha
  obtain ⟨p, hp⟩ := ha
  exact ⟨p, Subtype.ext hp⟩

/-- **All-degree `K`-algebra isomorphism for every rank-one `sl₂` Levi subalgebra (`J = {j}`).**
Over an infinite field `K` with `(Nat.card P.weylGroup : K) ≠ 0`, `leviChevalleyRestrictHom c hW b {j}` is an
isomorphism `leviGroupInvariants K c b {j} ≃ₐ[K] leviWeylInvariants K P b {j}` in all degrees. -/
noncomputable def leviChevalleyRestrictEquivSingleton [Module.Finite ℤ Y] [Infinite K]
    (hW : (Nat.card P.weylGroup : K) ≠ 0) (b : P.Base) (j : b.support) :
    haveI := c.isReduced
    leviGroupInvariants K c b {j} ≃ₐ[K] leviWeylInvariants K P b {j} :=
  letI := c.isReduced
  AlgEquiv.ofBijective (leviChevalleyRestrictHom c hW b {j})
    ⟨leviChevalleyRestrictHom_injective c hW b {j}, leviChevalleyRestrictHom_surjective_singleton c hW b j⟩

/-- **All-degree surjectivity of Chevalley restriction for root data of semisimple rank at most `1`**
(`[Subsingleton b.support]`, covering tori and rank-one reductive groups such as `SL₂`, `PGL₂`, and `GL₂`). -/
theorem chevalleyRestrictHom_surjective_of_subsingleton_support [Module.Finite ℤ Y]
    (hW : (Nat.card P.weylGroup : K) ≠ 0) (b : P.Base) [Subsingleton b.support] :
    Function.Surjective (chevalleyRestrictHom c hW) := by
  classical
  let _ := c.isReduced
  by_cases hempty : IsEmpty ι
  · exact (chevalleyRestrictEquivOfIsEmpty c hW).surjective
  · obtain ⟨i₁⟩ := not_isEmpty_iff.1 hempty
    have hsupp_nonempty : Nonempty b.support := by
      by_contra hns
      rw [not_nonempty_iff] at hns
      have hspan : P.rootSpan ℤ = ⊥ := by
        rw [← b.span_root_support]
        have hemp : (b.support : Set ι) = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ hns.elim ⟨x, hx⟩
        simp [hemp]
      have hmem : P.root i₁ ∈ P.rootSpan ℤ := Submodule.subset_span (Set.mem_range_self i₁)
      rw [hspan] at hmem
      have h0 : P.root i₁ = 0 := (Submodule.mem_bot (R := ℤ)).1 hmem
      have hpair : (P.root' i₁) (P.coroot i₁) = 0 := by
        change P.toLinearMap (P.root i₁) (P.coroot i₁) = 0
        rw [h0, map_zero, LinearMap.zero_apply]
      rw [P.root'_coroot_eq_pairing, P.pairing_same] at hpair
      omega
    obtain ⟨j₀⟩ := hsupp_nonempty
    have huniv : ({j₀} : Set b.support) = Set.univ := Set.eq_univ_of_forall fun k ↦ Subsingleton.elim k j₀
    have hlevi_univ : TauCeti.leviRoots P b ({j₀} : Set b.support) = Set.univ := by
      rw [huniv, TauCeti.leviRoots_univ]
    let eL : (K ⊗[ℤ] ChevalleyLieAlgebra c) →ₗ[K] leviSubalgebra K c b {j₀} :=
      LinearMap.id.codRestrict (leviSubalgebra K c b {j₀}).toSubmodule fun x i hi ↦ by
        rw [hlevi_univ] at hi
        exact (hi (Set.mem_univ i)).elim
    intro q
    obtain ⟨pL, hpL⟩ := leviChevalleyRestrictHom_surjective_singleton c hW b j₀
      (weylToLeviInvariantsHom b {j₀} q)
    refine ⟨⟨restrictPoly eL pL.1, ⟨fun τ ↦ ?_, fun i s ↦ ?_⟩⟩, Subtype.ext ?_⟩
    · have hcomp : eL ∘ₗ torusEnd c τ = leviTorusEnd c b {j₀} τ ∘ₗ eL := rfl
      rw [restrictPoly_restrictPoly, hcomp, ← restrictPoly_restrictPoly, pL.2.1 τ]
    · have hi : i ∈ TauCeti.leviRoots P b {j₀} := hlevi_univ.symm ▸ Set.mem_univ i
      have hcomp : eL ∘ₗ rootExp K c i s = leviRootExp K c b {j₀} hi s ∘ₗ eL := rfl
      rw [restrictPoly_restrictPoly, hcomp, ← restrictPoly_restrictPoly, pL.2.2 i hi s]
    · change chevalleyRestrict K c (restrictPoly eL pL.1) = q.1
      have hcomp : eL ∘ₗ cartanInclusion K c = leviCartanInclusion K c b {j₀} := rfl
      rw [chevalleyRestrict, restrictPoly_restrictPoly, hcomp]
      exact congrArg Subtype.val hpL

/-- **All-degree `K`-algebra isomorphism for root data of semisimple rank at most `1`**
(`[Subsingleton b.support]`, over an infinite field `K` with `(Nat.card P.weylGroup : K) ≠ 0`). -/
noncomputable def chevalleyRestrictEquivOfSubsingletonSupport [Module.Finite ℤ Y] [Infinite K]
    (hW : (Nat.card P.weylGroup : K) ≠ 0) (b : P.Base) [Subsingleton b.support] :
    groupInvariants K c ≃ₐ[K] weylInvariants K P :=
  AlgEquiv.ofBijective (chevalleyRestrictHom c hW)
    ⟨chevalleyRestrictHom_injective c hW, chevalleyRestrictHom_surjective_of_subsingleton_support c hW b⟩

end AllDegreeEquiv

end Setup

end Functoriality
