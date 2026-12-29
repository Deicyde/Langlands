/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Weil.Global
public import TauCeti.FieldTheory.FunctionField.GeometricDegree
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.FieldTheory.Galois.Restriction
import Functoriality.Weil.Density
import Functoriality.Weil.Frobenius
import Functoriality.Weil.Topology
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The Weil group of a finite extension

Let `F' / F` be a finite separable extension of global function fields with fields of constants `k'` and `k`, and let
`ι` be an embedding of `F'` in the separable closure of `F`. The Weil group of `F'` is an open subgroup of the Weil
group of `F`.

* `WeilGroup.extend k k' ι`: the homomorphism from the Weil group of `F'` to the one of `F`. On the absolute Galois
  groups it is `absoluteGaloisGroupExtend F F' ι` (`WeilGroup.toGalois_extend`), and it multiplies the degree by
  `[k' : k]` (`WeilGroup.degree_extend`).
* `WeilGroup.isOpenEmbedding_extend`: it is an open embedding. Its image consists of the elements whose image in the
  absolute Galois group of `F` lies in the one of `F'` (`WeilGroup.mem_range_extend_iff_toGalois`), and it has the index
  `[F' : F]` (`WeilGroup.index_range_extend`).
* `WeilGroup.mem_range_extend_iff_dvd_degree`: for `F' = F k'` the image consists of the elements whose degree is a
  multiple of `[k' : k]`.
* `WeilGroup.restrictNormalHom k ι`: if `F' / F` is a Galois extension, then the Weil group of `F` acts on `F'`. Every
  element of `Gal(F'/F)` comes from this action (`WeilGroup.surjective_restrictNormalHom`), and the elements that act
  trivially form the Weil group of `F'` (`WeilGroup.ker_restrictNormalHom`). So for an abelian extension the Weil group
  of `F'` contains all commutators (`WeilGroup.commutator_le_range_extend`).
* `WeilGroup.comp_extend_eq_comp_extend`: the restriction of characters to the Weil group of `F'` does not depend
  on `ι`. It is the identity for `F' = F` (`WeilGroup.comp_extend_self`), and it is transitive in towers
  (`WeilGroup.comp_extend_comp_extend`).

*The degree.* The homomorphism `absoluteGaloisGroupExtend F F' ι` is the conjugation by an isomorphism `e` of the
algebraic closures of `F'` and `F` (`exists_algEquiv_absoluteGaloisGroupExtend_smul`), and `e` maps the algebraic
closure of `k'` onto the one of `k`. The Frobenius `x ↦ x ^ |k'|` of `k'` is the power `[k' : k]` of the Frobenius
`x ↦ x ^ |k|` of `k`. So an element of the absolute Galois group of `F'` acts on the constants as the power `n` of the
Frobenius of `k'` if and only if its image acts on them as the power `[k' : k] * n` of the Frobenius of `k`.

*The image.* The Frobenius of `k` has the order `[k' : k]` on `k'`. So an element of the Weil group of `F` fixes `ι(k')`
if and only if its degree is a multiple of `[k' : k]` (`WeilGroup.forall_toGalois_smul_eq_iff_dvd`). This holds for the
elements that come from the absolute Galois group of `F'`, so they come from the Weil group of `F'`.

*The choice of `ι`.* For another embedding the homomorphism changes by the conjugation by an element of the absolute
Galois group of `F` (`WeilGroup.exists_toGalois_extend_eq_conj`). We do not get an element of the Weil group, because
`absoluteGaloisGroupExtend` depends also on the choice of an isomorphism of the separable closures. But continuous
homomorphisms from the Weil group to a commutative Hausdorff group do not see such a conjugation
(`WeilGroup.map_eq_of_toGalois_eq_conj` in `Functoriality/Weil/Topology.lean`).
-/

@[expose] public section

open TauCeti

namespace Functoriality

section AbsoluteGaloisGroup

/-- An isomorphism of fields extends to the algebraic closures. -/
private theorem exists_ringEquiv_apply_algebraMap {A B A' B' : Type*} [Field A] [Field B] [Field A'] [Field B']
    [Algebra A A'] [Algebra B B'] [IsAlgClosed A'] [IsAlgClosed B'] [Algebra.IsAlgebraic A A']
    [Algebra.IsAlgebraic B B'] (s : A ≃+* B) :
    ∃ e : A' ≃+* B', ∀ a, e (algebraMap A A' a) = algebraMap B B' (s a) :=
  have : IsAlgClosure A A' := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure B B' := ⟨inferInstance, inferInstance⟩
  ⟨IsAlgClosure.equivOfEquiv A' B' s, IsAlgClosure.equivOfEquiv_algebraMap A' B' s⟩

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Let `ι` be an embedding of a finite extension `L` of `K` in the separable closure of `K`. The homomorphism
`absoluteGaloisGroupExtend K L ι` is the conjugation by an isomorphism of the algebraic closures that extends `ι`. -/
theorem exists_algEquiv_absoluteGaloisGroupExtend_smul (ι : L →ₐ[K] SeparableClosure K) :
    ∃ e : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure K,
      (∀ x : L, e (algebraMap L (AlgebraicClosure L) x) = ι x) ∧
        ∀ (τ : Field.absoluteGaloisGroup L) (y : AlgebraicClosure L),
          absoluteGaloisGroupExtend K L ι τ • e y = e (τ • y) := by
  obtain ⟨e, he⟩ := exists_ringEquiv_apply_algebraMap (A' := AlgebraicClosure L) (B' := AlgebraicClosure K)
    (separableClosureRingEquiv K L ι)
  have hL (x : L) : e (algebraMap L (AlgebraicClosure L) x) = ι x :=
    (he (algebraMap L (SeparableClosure L) x)).trans
      (congrArg Subtype.val (separableClosureRingEquiv_algebraMap K L ι x))
  have hK (c : K) : e (algebraMap K (AlgebraicClosure L) c) = algebraMap K (AlgebraicClosure K) c := by
    rw [IsScalarTower.algebraMap_apply K L (AlgebraicClosure L), hL, ι.commutes]
    rfl
  refine ⟨AlgEquiv.ofCommutes (e := e) hK, hL, fun τ y ↦ ?_⟩
  -- both sides are ring homomorphisms in `y` that agree on the separable closure
  let i : AlgebraicClosure L →+* AlgebraicClosure K := e
  have h : (MulSemiringAction.toRingHom _ _ (absoluteGaloisGroupExtend K L ι τ)).comp i =
      i.comp (MulSemiringAction.toRingHom _ _ τ) := by
    refine IsPurelyInseparable.injective_comp_algebraMap (SeparableClosure L) (AlgebraicClosure L)
      (AlgebraicClosure K) (RingHom.ext fun z ↦ ?_)
    exact (congrArg (absoluteGaloisGroupExtend K L ι τ • ·) (he z)).trans <|
      (absoluteGaloisGroupExtend_apply_coe_separableClosureRingEquiv K L ι τ z).trans <|
        (he _).symm.trans (congrArg e (coe_absoluteGaloisGroupRestrictEquiv_apply L τ z))
  exact DFunLike.congr_fun h y

/-- An element of the absolute Galois group of `K` lies in the image of the one of `L` if and only if it fixes the image
of `L` in the separable closure. -/
theorem mem_range_absoluteGaloisGroupExtend_iff_forall_smul_eq (ι : L →ₐ[K] SeparableClosure K)
    {g : Field.absoluteGaloisGroup K} : g ∈ (absoluteGaloisGroupExtend K L ι).range ↔
      ∀ x : L, g • (ι x : AlgebraicClosure K) = ι x :=
  (mem_range_absoluteGaloisGroupExtend_iff K L ι).trans <| (mem_galoisSubgroup_iff K L ι).trans <|
    forall_congr' fun x ↦ Subtype.ext_iff.trans (Eq.congr_left (coe_absoluteGaloisGroupRestrictEquiv_apply K g (ι x)))

end AbsoluteGaloisGroup

variable {k k' F F' : Type} [Field k] [Field k'] [Field F] [Field F'] [Algebra k F] [Algebra k k'] [Algebra k' F']
  [Algebra k F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional F F']
  [IsGlobalFunctionField k F] [IsGlobalFunctionField k' F']

/-- An element of the absolute Galois group of `F'` acts on the constants as the power `n` of the Frobenius of `k'` if
and only if its image in the absolute Galois group of `F` acts on them as the power `[k' : k] * n` of the Frobenius
of `k`. -/
private theorem constantAction_absoluteGaloisGroupExtend_eq_zpow_iff (ι : F' →ₐ[F] SeparableClosure F)
    {τ : Field.absoluteGaloisGroup F'} {n : ℤ} :
    constantAction k F (absoluteGaloisGroupExtend F F' ι τ) = constantFrobenius k F ^ (Module.finrank k k' * n : ℤ) ↔
      constantAction k' F' τ = constantFrobenius k' F' ^ n := by
  have : Finite k := IsGlobalFunctionField.finite F
  have : Finite k' := IsGlobalFunctionField.finite F'
  obtain ⟨e, -, he⟩ := exists_algEquiv_absoluteGaloisGroupExtend_smul F F' ι
  -- the isomorphism `e` of the algebraic closures gives a bijection `f` of the constants
  have hmem (y : AlgebraicClosure F') : e y ∈ algebraicClosure k (AlgebraicClosure F) ↔
      y ∈ algebraicClosure k' (AlgebraicClosure F') := by
    rw [mem_algebraicClosure_iff, mem_algebraicClosure_iff]
    exact (isAlgebraic_algHom_iff (e.restrictScalars k).toAlgHom e.injective).trans
      ⟨fun h ↦ h.tower_top k', fun h ↦ h.restrictScalars k⟩
  let f : algebraicClosure k' (AlgebraicClosure F') →+* algebraicClosure k (AlgebraicClosure F) :=
    ((e : AlgebraicClosure F' →+* AlgebraicClosure F).comp (algebraMap _ _)).codRestrict _ fun y ↦ (hmem y).2 y.2
  have hf : Function.Bijective f := ⟨f.injective, fun x ↦
    ⟨⟨e.symm x, (hmem _).1 (by rw [e.apply_symm_apply]; exact x.2)⟩, Subtype.ext (e.apply_symm_apply _)⟩⟩
  -- it is compatible with the Galois groups, and with the power maps `x ↦ x ^ |k'|`
  have hact (y) : constantAction k F (absoluteGaloisGroupExtend F F' ι τ) (f y) = f (constantAction k' F' τ y) :=
    Subtype.ext <| (coe_constantAction_apply _ _).trans <|
      (he τ y).trans (congrArg e (coe_constantAction_apply τ y).symm)
  have hfrob (y) : (constantFrobenius k F ^ (Module.finrank k k' * n : ℤ)) (f y) =
      f ((constantFrobenius k' F' ^ n) y) := by
    rw [zpow_mul, zpow_natCast]
    refine (FiniteField.map_zpow_apply_of_forall_apply_eq_pow constantFrobenius_apply (fun x ↦ ?_) f n y).symm
    rw [constantFrobenius_pow_apply, Module.natCard_eq_pow_finrank (K := k) (V := k')]
  refine ⟨fun h ↦ AlgEquiv.ext fun y ↦ hf.1 ?_, fun h ↦ AlgEquiv.ext fun x ↦ ?_⟩
  · rw [← hact, h, hfrob]
  · obtain ⟨y, rfl⟩ := hf.2 x
    rw [hact, h, hfrob]

namespace WeilGroup

omit [FiniteDimensional F F'] in
/-- An element of the Weil group of `F` fixes the image of the field `k'` of constants of `F'` if and only if its degree
is a multiple of `[k' : k]`. -/
theorem forall_toGalois_smul_eq_iff_dvd (ι : F' →ₐ[F] SeparableClosure F) {w : WeilGroup k F} :
    (∀ c : k', toGalois k F w • (ι (algebraMap k' F' c) : AlgebraicClosure F) = ι (algebraMap k' F' c)) ↔
      (Module.finrank k k' : ℤ) ∣ (degree k F w).toAdd := by
  have : Finite k := IsGlobalFunctionField.finite F
  have : Finite k' := IsGlobalFunctionField.finite F'
  let _ : Fintype k := Fintype.ofFinite k
  -- the embedding of `k'` in the algebraic closure of `k`
  let i : k' →ₐ[k] AlgebraicClosure F := ((IsScalarTower.toAlgHom F (SeparableClosure F) (AlgebraicClosure F)).comp
    ι |>.restrictScalars k).comp (IsScalarTower.toAlgHom k k' F')
  let j : k' →ₐ[k] algebraicClosure k (AlgebraicClosure F) := i.codRestrict _ fun c ↦
    mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic c).algHom i)
  -- it is compatible with the Frobenius, which has the order `[k' : k]` on `k'`
  have h (c : k') : toGalois k F w • (j c : AlgebraicClosure F) =
      j ((FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ (degree k F w).toAdd) c) := by
    rw [← coe_constantAction_apply, constantAction_toGalois, FiniteField.map_zpow_apply_of_forall_apply_eq_pow
      (q := Nat.card k) (fun x ↦ ?_) constantFrobenius_apply]
    rw [Nat.card_eq_fintype_card, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k k', orderOf_dvd_iff_zpow_eq_one, DFunLike.ext_iff]
  refine forall_congr' fun c ↦ ?_
  change toGalois k F w • (j c : AlgebraicClosure F) = j c ↔ _ = c
  rw [h, Subtype.coe_inj]
  exact j.injective.eq_iff

/-- An element of the Weil group of `F'` of the degree `n` acts on the constants of the algebraic closure of `F` as the
power `[k' : k] * n` of the Frobenius of `k`. -/
theorem constantAction_absoluteGaloisGroupExtend_toGalois (ι : F' →ₐ[F] SeparableClosure F)
    (w : WeilGroup k' F') : constantAction k F (absoluteGaloisGroupExtend F F' ι (toGalois k' F' w)) =
      constantFrobenius k F ^ (degree k' F' w ^ Module.finrank k k').toAdd := by
  rw [toAdd_pow, nsmul_eq_mul]
  exact (constantAction_absoluteGaloisGroupExtend_eq_zpow_iff ι).2 (constantAction_toGalois w)

variable (k k') in
/-- **The Weil group of `F'` in the one of `F`**, for a finite separable extension `F' / F` that is embedded in the
separable closure of `F`. The pair of an element `τ` of the absolute Galois group of `F'` and an integer `n` goes to the
pair of the image of `τ` in the absolute Galois group of `F` and `[k' : k] * n`. -/
noncomputable def extend (ι : F' →ₐ[F] SeparableClosure F) : WeilGroup k' F' →ₜ* WeilGroup k F where
  toFun w := ⟨(absoluteGaloisGroupExtend F F' ι (toGalois k' F' w), degree k' F' w ^ Module.finrank k k'),
    constantAction_absoluteGaloisGroupExtend_toGalois ι w⟩
  map_one' := Subtype.ext (by simp; rfl)
  map_mul' _ _ := Subtype.ext (by simp [mul_pow]; rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (continuous_absoluteGaloisGroupExtend F F' ι).comp (continuous_toGalois k' F')
    · exact (continuous_degree k' F').pow _

variable (ι : F' →ₐ[F] SeparableClosure F)

/-- On the absolute Galois groups the homomorphism is `absoluteGaloisGroupExtend F F' ι`. -/
@[simp]
theorem toGalois_extend (w : WeilGroup k' F') :
    toGalois k F (extend k k' ι w) = absoluteGaloisGroupExtend F F' ι (toGalois k' F' w) := rfl

/-- The degree is multiplied by the degree of the extension of the constants. -/
@[simp]
theorem degree_extend (w : WeilGroup k' F') :
    degree k F (extend k k' ι w) = degree k' F' w ^ Module.finrank k k' := rfl

/-- The homomorphism from the Weil group of `F'` to the one of `F` is injective. -/
theorem extend_injective : Function.Injective (extend k k' ι : WeilGroup k' F' → WeilGroup k F) := fun _ _ h ↦
  toGalois_injective (injective_absoluteGaloisGroupExtend F F' ι (congrArg (toGalois k F) h))

/-- An element of the Weil group of `F` lies in the one of `F'` if and only if its image in the absolute Galois group
of `F` lies in the one of `F'`. -/
theorem mem_range_extend_iff_toGalois {w : WeilGroup k F} :
    (∃ u, extend k k' ι u = w) ↔ toGalois k F w ∈ (absoluteGaloisGroupExtend F F' ι).range := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨toGalois k' F' u, hu ▸ rfl⟩, fun hw ↦ ?_⟩
  -- the element fixes the image of `k'`, so its degree is a multiple of `[k' : k]`
  obtain ⟨n, hn⟩ : (Module.finrank k k' : ℤ) ∣ (degree k F w).toAdd := (forall_toGalois_smul_eq_iff_dvd ι).1
    fun c ↦ (mem_range_absoluteGaloisGroupExtend_iff_forall_smul_eq F F' ι).1 hw _
  obtain ⟨τ, hτ⟩ := hw
  have h : constantAction k' F' τ = constantFrobenius k' F' ^ n :=
    (constantAction_absoluteGaloisGroupExtend_eq_zpow_iff (k := k) ι).1 (by rw [hτ, constantAction_toGalois, hn])
  exact ⟨⟨(τ, .ofAdd n), h⟩, toGalois_injective hτ⟩

/-- For an extension of the constants, that is for `F' = F k'`, the Weil group of `F'` consists of the elements of the
Weil group of `F` whose degree is a multiple of `[k' : k]`. -/
theorem mem_range_extend_iff_dvd_degree (h : constantCompositum F k' F' = ⊤) {w : WeilGroup k F} :
    (∃ u, extend k k' ι u = w) ↔ (Module.finrank k k' : ℤ) ∣ (degree k F w).toAdd := by
  rw [mem_range_extend_iff_toGalois, ← forall_toGalois_smul_eq_iff_dvd ι,
    mem_range_absoluteGaloisGroupExtend_iff_forall_smul_eq]
  refine ⟨fun H c ↦ H _, fun H x ↦ ?_⟩
  -- an automorphism that fixes the image of `k'` fixes the image of `F'`, because `k'` generates `F'` over `F`
  let σ : Gal(AlgebraicClosure F/F) := toGalois k F w
  let i : F' →ₐ[F] AlgebraicClosure F := (IsScalarTower.toAlgHom F (SeparableClosure F) (AlgebraicClosure F)).comp ι
  have hi : (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp i = i :=
    IntermediateField.algHom_ext_of_adjoin_eq_top ((constantCompositum_def F k' F').symm.trans h)
      (Set.forall_mem_range.2 H)
  exact DFunLike.congr_fun hi x

/-- The homomorphism from the Weil group of `F'` to the one of `F` is an open embedding. -/
theorem isOpenEmbedding_extend :
    Topology.IsOpenEmbedding (extend k k' ι : WeilGroup k' F' → WeilGroup k F) := by
  refine ⟨.of_comp (g := fun w ↦ (toGalois k F w, degree k F w)) (map_continuous _)
    ((continuous_toGalois k F).prodMk (continuous_degree k F)) ?_, ?_⟩
  · -- on the pairs of an automorphism and a degree, the homomorphism is a product of two embeddings
    have h₁ : Topology.IsEmbedding (absoluteGaloisGroupExtend F F' ι) :=
      have : T2Space (Field.absoluteGaloisGroup F) := krullTopology_t2
      ((continuous_absoluteGaloisGroupExtend F F' ι).isClosedEmbedding
        (injective_absoluteGaloisGroupExtend F F' ι)).isEmbedding
    have h₂ : Topology.IsEmbedding fun n : Multiplicative ℤ ↦ n ^ Module.finrank k k' :=
      have : Finite k' := IsGlobalFunctionField.finite F'
      (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology
        (pow_left_injective Module.finrank_pos.ne') fun _ _ ↦ isOpen_discrete _).isEmbedding
    exact (h₁.prodMap h₂).comp .subtypeVal
  · have h : Set.range (extend k k' ι : WeilGroup k' F' → WeilGroup k F) =
        toGalois k F ⁻¹' (absoluteGaloisGroupExtend F F' ι).range := Set.ext fun _ ↦ mem_range_extend_iff_toGalois ι
    rw [h]
    exact (isOpen_range_absoluteGaloisGroupExtend F F' ι).preimage (continuous_toGalois k F)

/-- The image of the Weil group of `F'` is the inverse image of the image of the absolute Galois group of `F'`. -/
theorem range_extend : (extend k k' ι).toMonoidHom.range =
    (absoluteGaloisGroupExtend F F' ι).range.comap (toGalois k F) :=
  Subgroup.ext fun _ ↦ mem_range_extend_iff_toGalois ι

/-- The Weil group of `F'` has the index `[F' : F]` in the one of `F`. -/
theorem index_range_extend : (extend k k' ι).toMonoidHom.range.index = Module.finrank F F' := by
  rw [range_extend, Subgroup.index_comap_of_denseRange denseRange_toGalois
    (isOpen_range_absoluteGaloisGroupExtend F F' ι), index_range_absoluteGaloisGroupExtend]

/-! ### The action on a finite Galois extension -/

section Normal

variable [Normal F F']

variable (k) in
/-- **The action of the Weil group on a finite Galois extension** `F'` of `F`, along an embedding `ι` of `F'` in the
separable closure of `F`. It is enough to assume that `F'` is normal over `F`, because the embedding shows that `F'` is
separable. -/
noncomputable def restrictNormalHom : WeilGroup k F →* Gal(F'/F) :=
  ι.restrictNormalHom.comp ((absoluteGaloisGroupRestrictEquiv F).toMulEquiv.toMonoidHom.comp (toGalois k F))

omit [Algebra k F'] [IsScalarTower k F F'] [FiniteDimensional F F'] in
/-- Under the embedding `ι`, the action on `F'` is the action on the algebraic closure. -/
@[simp]
theorem coe_restrictNormalHom_apply (w : WeilGroup k F) (x : F') :
    (ι (restrictNormalHom k ι w x) : AlgebraicClosure F) = toGalois k F w • (ι x : AlgebraicClosure F) :=
  (congrArg Subtype.val (ι.restrictNormalHom_commutes _ x)).trans (coe_absoluteGaloisGroupRestrictEquiv_apply _ _ _)

/-- The elements of the Weil group of `F` that act trivially on `F'` form the Weil group of `F'`. -/
theorem ker_restrictNormalHom : (restrictNormalHom k ι).ker = (extend k k' ι).toMonoidHom.range := by
  rw [restrictNormalHom, ← MonoidHom.comap_ker, ι.ker_restrictNormalHom, ← galoisSubgroup_toSubgroup, range_extend]
  exact Subgroup.ext fun w ↦ (mem_range_absoluteGaloisGroupExtend_iff F F' ι).symm

omit [Algebra k F'] [IsScalarTower k F F'] in
/-- Every automorphism of `F'` over `F` comes from the action of the Weil group of `F`. -/
theorem surjective_restrictNormalHom : Function.Surjective (restrictNormalHom k ι) := fun σ ↦ by
  -- the elements of the absolute Galois group that act on `F'` like `σ` form an open set that is not empty
  let f : Field.absoluteGaloisGroup F →* Gal(F'/F) :=
    ι.restrictNormalHom.comp (absoluteGaloisGroupRestrictEquiv F).toMulEquiv.toMonoidHom
  have hf : Continuous f := f.continuous_of_isOpen_ker <| by
    have : FiniteDimensional F ι.fieldRange := (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finiteDimensional
    rw [← MonoidHom.comap_ker, ι.ker_restrictNormalHom]
    exact ι.fieldRange.fixingSubgroup_isOpen.preimage (absoluteGaloisGroupRestrictEquiv F).continuous
  obtain ⟨γ, hγ⟩ := ι.restrictNormalHom_surjective.comp (absoluteGaloisGroupRestrictEquiv F).surjective σ
  exact denseRange_toGalois.exists_mem_open ((isOpen_discrete {σ}).preimage hf) ⟨γ, hγ⟩

end Normal

/-- If `F' / F` is an abelian extension, then the Weil group of `F'` contains all commutators of the Weil group
of `F`. -/
theorem commutator_le_range_extend [IsAbelianGalois F F'] :
    commutator (WeilGroup k F) ≤ (extend k k' ι).toMonoidHom.range :=
  (Group.Abelianization.commutator_le_ker (restrictNormalHom k ι)).trans_eq (ker_restrictNormalHom ι)

/-! ### Independence of the embedding, and towers -/

/-- Let `G` act on a field `Ω`, and let `f` and `f'` be the transports of this action to the algebraic closure of `F`
along two isomorphisms over `F`. Then `f` and `f'` differ by a conjugation. -/
private theorem exists_eq_conj_of_forall_smul_eq {G Ω : Type*} [Field Ω] [Algebra F Ω] [SMul G Ω]
    {f f' : G → Field.absoluteGaloisGroup F} {e e' : Ω ≃ₐ[F] AlgebraicClosure F}
    (h : ∀ g y, f g • e y = e (g • y)) (h' : ∀ g y, f' g • e' y = e' (g • y)) :
    ∃ γ : Field.absoluteGaloisGroup F, ∀ g, f' g = γ * f g * γ⁻¹ := by
  let γ : Gal(AlgebraicClosure F/F) := e.symm.trans e'
  refine ⟨γ, fun g ↦ eq_mul_inv_of_mul_eq (AlgEquiv.ext fun x ↦ ?_)⟩
  obtain ⟨y, rfl⟩ := e.surjective x
  change f' g • e' (e.symm (e y)) = e' (e.symm (f g • e y))
  rw [h, e.symm_apply_apply, e.symm_apply_apply, h']

/-- For another embedding `ι'` of `F'` in the separable closure of `F`, the homomorphism changes by the conjugation by
an element of the absolute Galois group of `F`. -/
theorem exists_toGalois_extend_eq_conj (ι' : F' →ₐ[F] SeparableClosure F) :
    ∃ γ : Field.absoluteGaloisGroup F, ∀ w : WeilGroup k' F',
      toGalois k F (extend k k' ι' w) = γ * toGalois k F (extend k k' ι w) * γ⁻¹ :=
  have ⟨_, _, h⟩ := exists_algEquiv_absoluteGaloisGroupExtend_smul F F' ι
  have ⟨_, _, h'⟩ := exists_algEquiv_absoluteGaloisGroupExtend_smul F F' ι'
  have ⟨γ, hγ⟩ := exists_eq_conj_of_forall_smul_eq h h'
  ⟨γ, fun w ↦ hγ (toGalois k' F' w)⟩

/-- The restriction of characters to the Weil group of `F'` does not depend on the embedding of `F'`. -/
theorem comp_extend_eq_comp_extend (ι' : F' →ₐ[F] SeparableClosure F) {A : Type*} [CommMonoid A] [TopologicalSpace A]
    [T2Space A] (c : WeilGroup k F →ₜ* A) : c.comp (extend k k' ι) = c.comp (extend k k' ι') :=
  have ⟨_, h⟩ := exists_toGalois_extend_eq_conj ι' ι
  ContinuousMonoidHom.ext fun w ↦ map_eq_of_toGalois_eq_conj c (h w)

/-- For `F' = F` the restriction of characters is the identity, for every embedding of `F` in its separable closure. -/
theorem comp_extend_self (ι : F →ₐ[F] SeparableClosure F) {A : Type*} [CommMonoid A] [TopologicalSpace A] [T2Space A]
    (c : WeilGroup k F →ₜ* A) : c.comp (extend k k ι) = c :=
  have ⟨e, _, he⟩ := exists_algEquiv_absoluteGaloisGroupExtend_smul F F ι
  ContinuousMonoidHom.ext fun w ↦ map_eq_of_toGalois_eq_conj c (γ := e) <|
    eq_mul_inv_of_mul_eq (AlgEquiv.ext (he (toGalois k F w)))

section Tower

variable {k'' F'' : Type} [Field k''] [Field F''] [Algebra k k''] [Algebra k' k''] [Algebra k'' F''] [Algebra k F'']
  [Algebra k' F''] [Algebra F F''] [Algebra F' F''] [IsScalarTower k k'' F''] [IsScalarTower k F F'']
  [IsScalarTower k' k'' F''] [IsScalarTower k' F' F''] [IsScalarTower F F' F''] [FiniteDimensional F F'']
  [FiniteDimensional F' F''] [IsGlobalFunctionField k'' F'']

/-- For a tower `F'' / F' / F` of finite separable extensions, the composition of the homomorphisms for `F'' / F'` and
`F' / F` is the homomorphism for `F'' / F`, up to the conjugation by an element of the absolute Galois group of `F`. The
three embeddings are arbitrary. -/
theorem exists_toGalois_extend_extend_eq_conj (ι' : F'' →ₐ[F'] SeparableClosure F')
    (ι'' : F'' →ₐ[F] SeparableClosure F) :
    ∃ γ : Field.absoluteGaloisGroup F, ∀ w : WeilGroup k'' F'',
      toGalois k F (extend k k'' ι'' w) = γ * toGalois k F (extend k k' ι (extend k' k'' ι' w)) * γ⁻¹ := by
  obtain ⟨e, -, he⟩ := exists_algEquiv_absoluteGaloisGroupExtend_smul F F' ι
  obtain ⟨e', -, he'⟩ := exists_algEquiv_absoluteGaloisGroupExtend_smul F' F'' ι'
  obtain ⟨e'', -, he''⟩ := exists_algEquiv_absoluteGaloisGroupExtend_smul F F'' ι''
  obtain ⟨γ, hγ⟩ := exists_eq_conj_of_forall_smul_eq (e := (e'.restrictScalars F).trans e) (e' := e'')
    (fun τ y ↦ (he _ _).trans (congrArg e (he' τ y))) he''
  exact ⟨γ, fun w ↦ hγ (toGalois k'' F'' w)⟩

/-- In a tower of finite separable extensions, the restriction of characters of the Weil groups is transitive. -/
theorem comp_extend_comp_extend (ι' : F'' →ₐ[F'] SeparableClosure F') (ι'' : F'' →ₐ[F] SeparableClosure F) {A : Type*}
    [CommMonoid A] [TopologicalSpace A] [T2Space A] (c : WeilGroup k F →ₜ* A) :
    (c.comp (extend k k' ι)).comp (extend k' k'' ι') = c.comp (extend k k'' ι'') :=
  have ⟨_, h⟩ := exists_toGalois_extend_extend_eq_conj ι ι' ι''
  ContinuousMonoidHom.ext fun w ↦ (map_eq_of_toGalois_eq_conj c (h w)).symm

end Tower

end WeilGroup

end Functoriality
