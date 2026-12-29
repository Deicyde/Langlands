/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Parameter.AlgebraicRepresentation
public import Functoriality.Dual.Parameter.Twist
public import Functoriality.Weil.FiniteCharacter
import Functoriality.Dual.Parameter.GeometricMonodromy
import Functoriality.Lemmas.ReductivePoints

/-!
# Normalization of parameters

Let `φ` be a parameter of a topological group `Γ` with values in `D ⋊ Δ`, over an algebraically closed topological field
`K` of characteristic zero, and let `deg : Γ → ℤ` be a surjective continuous homomorphism with the kernel `P`. In the
main example `Γ` is the Weil group of an open curve over a finite field, and `deg` is the degree. Let `J` be the Zariski
closure of the image of `φ`, let `J°` be reductive, and let `A_φ` be the connected centre of `J°`. Suppose that
characters are finite on `P` (`FiniteGeometricCharacters K P`).

A normalization of `φ` (`IsNormalization φ deg s φ'`) is a point `s` of `A_φ` and a parameter `φ'` with
`φ γ = s ^ deg γ * φ' γ`, such that the Zariski closures of `φ'(Γ)` and of `φ(P)` have the same identity component. This
file proves:

* `exists_isNormalization`: there is a normalization.
* `IsNormalization.isOfFinOrder_inv_mul`: the element `s` is unique up to elements of finite order, and every multiple
  of `s` by an element of finite order in `A_φ(K)` occurs (`IsNormalization.exists_isNormalization_mul`). So `s` is
  well-defined exactly up to the torsion of `A_φ(K)`.
* `IsNormalization.semisimple_connectedMonodromyGroup`: the Zariski closure of the image of `φ'` has a semisimple
  identity component.
* `IsNormalization.smul_eq_self`: the points of `A_φ` centralize the image of `φ'` too.
* `IsNormalization.toGL_mulVec`: in an algebraic representation of `D ⋊ Δ`, the representations given by `φ` and `φ'`
  differ on the weight space of `A_φ` for a character `χ` by the factor `χ(s) ^ deg γ`.
* `IsNormalization.smul`: normalizations are compatible with conjugation.

*Proof of the existence.* Choose `γ₀` of degree one. Some power `(φ γ₀, η γ₀) ^ m` with `m ≥ 1` lies in `J°(K)`, so it
is `z y` with `z ∈ A_φ(K)` and `y ∈ (J°)_der(K)`. The group `A_φ(K)` is divisible, so `z = s ^ m` with `s ∈ A_φ(K)`. The
group `A_φ` centralizes `J`, so `φ' γ = s ^ (-deg γ) * φ γ` defines a parameter. It agrees with `φ` on `P`, and it maps
`γ₀ ^ m` to `y`, which lies in the identity component of the Zariski closure of `φ(P)`. The elements of a degree
divisible by `m` form a subgroup of finite index, and `φ'` maps it into the Zariski closure of `φ(P)`. So the Zariski
closures of `φ'(Γ)` and `φ(P)` have the same identity component.

*Proof of the uniqueness.* For two normalizations with `s` and `t`, a power of `s⁻¹ t` lies in `A_φ(K) ∩ (J°)_der(K)`,
which is a finite group.

## References

* Jihao Liu, preprint 2612.0205, Theorem 3.4 (page 18).
-/

@[expose] public section

open TauCeti CategoryTheory BialgHom SemidirectProduct TauCeti.Cocharacter TauCeti.CommHopfAlgCat
open TauCeti.ConstantGroup (action semidirectPoint)
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

namespace Functoriality.LParameter

universe u

/-! ### Lemmas on groups and matrices -/

section General

variable {G Γ : Type*} [Group G] [Group Γ]

/-- In a semidirect product, `(s d, q)` is the product of `(s, 1)` and `(d, q)`. -/
private theorem mk_mul {N Q : Type*} [Group N] [Group Q] {θ : Q →* MulAut N} (s d : N) (q : Q) :
    (⟨s * d, q⟩ : N ⋊[θ] Q) = inl s * ⟨d, q⟩ := by
  rw [mk_eq_inl_mul_inr, mk_eq_inl_mul_inr, map_mul, mul_assoc]

/-- If `a`, `b`, `x` commute, and `a⁻¹ * x` and `b⁻¹ * x` have powers in a subgroup, then so does `a⁻¹ * b`. -/
private theorem inv_mul_pow_mem {D : Subgroup G} {a b x : G} (hab : Commute a b) (ha : Commute a x) (hb : Commute b x)
    {m n : ℕ} (hm : (a⁻¹ * x) ^ m ∈ D) (hn : (b⁻¹ * x) ^ n ∈ D) : (a⁻¹ * b) ^ (m * n) ∈ D := by
  have h := mul_mem (pow_mem hm n) (inv_mem (pow_mem hn m))
  rw [← pow_mul, ← pow_mul, mul_comm n m, ha.inv_left.mul_pow, hb.inv_left.mul_pow] at h
  rw [hab.inv_left.mul_pow]
  convert h using 1
  group

/-- If a power of an element lies in a finite subgroup, then the element has finite order. -/
private theorem isOfFinOrder_of_pow_mem {F : Subgroup G} (hF : Finite F) {a : G} {k : ℕ} (hk : 0 < k)
    (ha : a ^ k ∈ F) : IsOfFinOrder a :=
  (F.subtype.isOfFinOrder (isOfFinOrder_of_finite ⟨a ^ k, ha⟩)).of_pow hk.ne'

/-- If `f` maps the elements of degree zero and `γ₀ ^ m` into `N`, where `γ₀` has degree one, then it maps all elements
of a degree divisible by `m` into `N`. -/
private theorem map_mem_of_dvd {deg : Γ →* Multiplicative ℤ} {γ₀ : Γ} (hγ₀ : deg γ₀ = .ofAdd 1) {f : Γ →* G}
    {N : Subgroup G} (h : ∀ γ ∈ deg.ker, f γ ∈ N) {m : ℕ} (hm : f γ₀ ^ m ∈ N) {γ : Γ}
    (hγ : (m : ℤ) ∣ (deg γ).toAdd) : f γ ∈ N := by
  obtain ⟨k, hk⟩ := hγ
  have h₁ : γ * ((γ₀ ^ m) ^ k)⁻¹ ∈ deg.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, map_pow, hγ₀, mul_inv_eq_one]
    refine Multiplicative.toAdd.injective ?_
    rw [hk, toAdd_zpow, toAdd_pow, toAdd_ofAdd]
    simp [mul_comm]
  have h₂ := mul_mem (h _ h₁) (zpow_mem hm k)
  rwa [← map_pow, ← map_zpow, ← map_mul, inv_mul_cancel_right] at h₂

/-- The elements of a degree divisible by `m` contain a subgroup of finite index. -/
private theorem exists_finiteIndex (deg : Γ →* Multiplicative ℤ) {m : ℕ} (hm : 0 < m) :
    ∃ Γ' : Subgroup Γ, Γ'.FiniteIndex ∧ ∀ γ ∈ Γ', (m : ℤ) ∣ (deg γ).toAdd := by
  have : NeZero m := ⟨hm.ne'⟩
  let f : Γ →* Multiplicative (ZMod m) := (Int.castAddHom (ZMod m)).toMultiplicative.comp deg
  refine ⟨f.ker, inferInstance, fun γ hγ ↦ ?_⟩
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 hγ))

/-- If `A w = a w` for an invertible matrix `A`, then `A ^ k w = a ^ k w` for all integers `k`. -/
private theorem zpow_mulVec {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {A : GL n K} {w : n → K} {a : K}
    (h : A.val.mulVec w = a • w) (k : ℤ) : (A ^ k).val.mulVec w = a ^ k • w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have h₁ : A⁻¹.val.mulVec (a • w) = w := by
    rw [← h, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have ha : a ≠ 0 := by
    rintro rfl
    exact hw (by simpa using h₁.symm)
  have h₂ : A⁻¹.val.mulVec w = a⁻¹ • w := by
    rwa [Matrix.mulVec_smul, ← eq_inv_smul_iff₀ ha] at h₁
  induction k with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, zpow_add_one₀ ha,
      mul_comm]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ← Matrix.mulVec_mulVec, h₂, Matrix.mulVec_smul, ih, smul_smul, zpow_sub_one₀ ha,
      mul_comm]

end General

variable {K : Type u} [Field K] [TopologicalSpace K] [IsAlgClosed K] [CharZero K]
  {H : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type u} [Group Q] [Finite Q] [TopologicalSpace Q] {ρ : Q →* Aut H.obj}
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {η : Γ →ₜ* Q} {φ φ' φ'' : LParameter ρ η K}
  {deg : Γ →* Multiplicative ℤ} {s t : WithConv (H →ₐ[K] K)}

/-! ### Lemmas on the Zariski closure of the image -/

omit [IsAlgClosed K] [CharZero K] in
/-- If `φ γ = a * φ' γ` in `D(K)`, then `(φ γ, η γ)` is the product of `a` and `(φ' γ, η γ)` in the group of the points
of `D ⋊ Δ`. -/
private theorem semidirectPointHom_eq_mul {γ : Γ} {a : WithConv (H →ₐ[K] K)} (h : φ γ = a * φ' γ) :
    semidirectPointHom φ γ = semidirectPoint ρ K (inl a) * semidirectPointHom φ' γ := by
  rw [semidirectPointHom_apply, semidirectPointHom_apply, h, mk_mul, map_mul]

omit [IsAlgClosed K] [CharZero K] in
/-- Let `φ'` agree with `φ` in degree zero, and let it map a power of an element of degree one into the Zariski closure
`N` for the elements of degree zero. Then `N` and the Zariski closure for `φ'` have the same identity component. -/
private theorem identityComponent_zariskiClosure_eq {γ₀ : Γ} (hγ₀ : deg γ₀ = .ofAdd 1)
    (h : ∀ γ ∈ deg.ker, φ' γ = φ γ) {m : ℕ} (hm : 0 < m)
    (hx : semidirectPointHom φ' γ₀ ^ m ∈ subgroupPoints (zariskiClosureOn φ deg.ker)) :
    (zariskiClosure φ').identityComponent = (zariskiClosureOn φ deg.ker).identityComponent := by
  rw [← zariskiClosureOn_congr h] at hx ⊢
  refine le_antisymm (identityComponent_mono (zariskiClosure_le_zariskiClosureOn φ' deg.ker)) ?_
  obtain ⟨Γ', hΓ', hdvd⟩ := exists_finiteIndex deg hm
  rw [← identityComponent_zariskiClosureOn_eq_of_finiteIndex φ' Γ']
  refine identityComponent_mono fun c hc ↦ mem_zariskiClosureOn_iff.2 fun γ hγ ↦ mem_subgroupPoints_iff.1 ?_ c hc
  exact map_mem_of_dvd hγ₀ (fun γ hγ ↦ semidirectPointHom_mem_subgroupPoints_zariskiClosureOn φ' hγ) hx (hdvd γ hγ)

variable [IsTopologicalRing K] [DiscreteTopology Q]

/-! ### Conjugation -/

omit [IsAlgClosed K] [CharZero K] in
/-- The conjugate of a normalization by a point `g` of `D` is a normalization of the conjugate parameter. -/
theorem IsNormalization.smul [PerfectField K] (g : WithConv (H →ₐ[K] K)) (h : IsNormalization φ deg s φ') :
    IsNormalization (g • φ) deg (g * s * g⁻¹) (g • φ') where
  mem_connectedCenter := by
    rw [connectedCenter_smul]
    exact (mul_mul_inv_mem_conjugate_iff _ g s).2 h.mem_connectedCenter
  apply_eq γ := by
    rw [LParameter.smul_apply, LParameter.smul_apply, h.apply_eq, conj_zpow]
    group
  identityComponent_eq := by
    rw [zariskiClosure_smul, zariskiClosureOn_smul, HopfIdeal.identityComponent_conjugate,
      HopfIdeal.identityComponent_conjugate, h.identityComponent_eq]

variable [T1Space K] [IsTopologicalGroup Γ] [WeaklyLocallyCompactSpace Γ]

/-! ### Existence and uniqueness -/

/-- **Existence of a normalization.** Let the identity component of the Zariski closure of the image of `φ` be
reductive. Let `deg : Γ → ℤ` be a continuous surjective homomorphism, and let characters be finite on its kernel. Then
`φ` has a normalization with respect to `deg`. -/
theorem exists_isNormalization (hφ : reductiveCommHopfAlgProperty K (connectedMonodromyGroup φ)) (hdeg : Continuous deg)
    (hsurj : Function.Surjective deg) (hfin : FiniteGeometricCharacters K deg.ker) :
    ∃ s φ', IsNormalization φ deg s φ' := by
  have hP := Group.Abelianization.commutator_le_ker deg
  obtain ⟨γ₀, hγ₀⟩ := hsurj (.ofAdd 1)
  have hx := semidirectPointHom_mem_subgroupPoints_zariskiClosure φ γ₀
  -- some power of `(φ γ₀, η γ₀)` is `z * y` with `z ∈ A_φ(K)` and `y ∈ (J°)_der(K)`
  obtain ⟨m, hm, h₁⟩ := exists_pow_mem_subgroupPoints_identityComponent (zariskiClosure φ)
  obtain ⟨z, hz, y, hy, hzy⟩ := exists_eq_mul_of_reductive hφ (h₁ _ hx)
  -- the group `A_φ(K)` is divisible, so `z` is a power of a point `s`
  obtain ⟨w, hw, hwz⟩ := exists_pow_eq_of_mem_reducedConnectedCenter hφ hm.ne' hz
  obtain ⟨s, hs, rfl⟩ := (map_subgroupPoints_inlPreimage (normalFactorIdeal_le_reducedConnectedCenter φ)).ge hw
  replace hwz : semidirectPoint ρ K (inl s) ^ m = z := hwz
  -- the points of `A_φ` centralize the image of `φ`, so the twist by `s⁻¹` is defined
  have hsφ := smul_eq_self_of_mem_connectedCenter hφ hP hfin hs
  refine ⟨s, twist φ deg hdeg s⁻¹ (inv_smul_eq_iff.2 hsφ.symm), hs, fun γ ↦ ?_, ?_⟩
  · rw [twist_apply, inv_zpow, mul_inv_cancel_left]
  · refine identityComponent_zariskiClosure_eq hγ₀ (fun γ hγ ↦ ?_) hm ?_
    · rw [twist_apply, MonoidHom.mem_ker.1 hγ, toAdd_one, zpow_zero, one_mul]
    · refine subgroupPoints_antitone (HopfIdeal.le_identityComponent _) ?_
      rw [identityComponent_zariskiClosureOn hφ hP hfin, semidirectPointHom_eq_mul (φ := twist _ _ _ _ _)
        (twist_apply φ deg hdeg _ _ γ₀), hγ₀, toAdd_ofAdd, zpow_one, map_inv, map_inv,
        (commute_of_mem_connectedCenter hφ hP hfin hs hx).inv_left.mul_pow, hzy, inv_pow, hwz, inv_mul_cancel_left]
      exact hy

namespace IsNormalization

/-- **Uniqueness of the normalization.** The elements `s` and `t` of two normalizations of `φ` differ by an element of
finite order. -/
theorem isOfFinOrder_inv_mul (hφ : reductiveCommHopfAlgProperty K (connectedMonodromyGroup φ))
    (hsurj : Function.Surjective deg) (hfin : FiniteGeometricCharacters K deg.ker)
    (h : IsNormalization φ deg s φ') (h' : IsNormalization φ deg t φ'') : IsOfFinOrder (s⁻¹ * t) := by
  have hP := Group.Abelianization.commutator_le_ker deg
  obtain ⟨γ₀, hγ₀⟩ := hsurj (.ofAdd 1)
  have hx := semidirectPointHom_mem_subgroupPoints_zariskiClosure φ γ₀
  -- the product of `u⁻¹` and `(φ γ₀, η γ₀)` has a power in `(J°)_der(K)`, for `u = s` and for `u = t`
  have key {u : WithConv (H →ₐ[K] K)} {ψ : LParameter ρ η K} (h : IsNormalization φ deg u ψ) :
      ∃ m, 0 < m ∧ ((semidirectPoint ρ K (inl u))⁻¹ * semidirectPointHom φ γ₀) ^ m ∈
        subgroupPoints (derivedIdeal (zariskiClosure φ).identityComponent) := by
    obtain ⟨m, hm, h₁⟩ := exists_pow_mem_subgroupPoints_identityComponent (zariskiClosure ψ)
    rw [h.identityComponent_eq, identityComponent_zariskiClosureOn hφ hP hfin] at h₁
    refine ⟨m, hm, ?_⟩
    rw [semidirectPointHom_eq_mul (h.apply_eq γ₀), hγ₀, toAdd_ofAdd, zpow_one, inv_mul_cancel_left]
    exact h₁ _ (semidirectPointHom_mem_subgroupPoints_zariskiClosure ψ γ₀)
  obtain ⟨m, hm, h₁⟩ := key h
  obtain ⟨n, hn, h₂⟩ := key h'
  -- so a power of `s⁻¹ * t` lies in the finite group `A_φ(K) ∩ (J°)_der(K)`
  have hs := mem_subgroupPoints_connectedCenter_iff.1 h.mem_connectedCenter
  have ht := mem_subgroupPoints_connectedCenter_iff.1 h'.mem_connectedCenter
  have h₃ := inv_mul_pow_mem (commute_of_mem_subgroupPoints_reducedConnectedCenter hs ht)
    (commute_of_mem_connectedCenter hφ hP hfin h.mem_connectedCenter hx)
    (commute_of_mem_connectedCenter hφ hP hfin h'.mem_connectedCenter hx) h₁ h₂
  have h₄ := isOfFinOrder_of_pow_mem (finite_subgroupPoints_inf hφ) (Nat.mul_pos hm hn)
    ⟨pow_mem (mul_mem (inv_mem hs) ht) (m * n), h₃⟩
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul] at h₄
  exact SemidirectProduct.inl_injective.isOfFinOrder_iff.1
    ((ConstantGroup.semidirectPoint_injective ρ).isOfFinOrder_iff.1 h₄)

/-- **Every multiple of `s` by an element of finite order of the connected centre belongs to a normalization.** -/
theorem exists_isNormalization_mul (hφ : reductiveCommHopfAlgProperty K (connectedMonodromyGroup φ))
    (hdeg : Continuous deg) (hfin : FiniteGeometricCharacters K deg.ker) (h : IsNormalization φ deg s φ')
    (ht : t ∈ subgroupPoints (connectedCenter φ)) (ht' : IsOfFinOrder t) :
    ∃ φ'', IsNormalization φ deg (s * t) φ'' := by
  have hst := mul_mem h.mem_connectedCenter ht
  have hstφ := smul_eq_self_of_mem_connectedCenter hφ (Group.Abelianization.commutator_le_ker deg) hfin hst
  refine ⟨twist φ deg hdeg (s * t)⁻¹ (inv_smul_eq_iff.2 hstφ.symm), hst, fun γ ↦ ?_, ?_⟩
  · rw [twist_apply, inv_zpow, mul_inv_cancel_left]
  · -- the new parameter agrees with `φ'` at the elements of a degree divisible by the order of `t`
    obtain ⟨Γ', hΓ', hdvd⟩ := exists_finiteIndex deg ht'.orderOf_pos
    rw [← h.identityComponent_eq, ← identityComponent_zariskiClosureOn_eq_of_finiteIndex _ Γ',
      ← identityComponent_zariskiClosureOn_eq_of_finiteIndex φ' Γ']
    refine congrArg _ (zariskiClosureOn_congr fun γ hγ ↦ ?_)
    have hst' := commute_of_mem_subgroupPoints_connectedCenter h.mem_connectedCenter ht
    rw [twist_apply, h.apply_eq γ, inv_zpow, hst'.mul_zpow, orderOf_dvd_iff_zpow_eq_one.1 (hdvd γ hγ), mul_one,
      inv_mul_cancel_left]

/-! ### Properties of the normalized parameter -/

/-- The Zariski closure of the image of a normalized parameter has a semisimple identity component. -/
theorem semisimple_connectedMonodromyGroup (hφ : reductiveCommHopfAlgProperty K (connectedMonodromyGroup φ))
    (hfin : FiniteGeometricCharacters K deg.ker) (h : IsNormalization φ deg s φ') :
    semisimpleCommHopfAlgProperty K (connectedMonodromyGroup φ') := by
  rw [connectedMonodromyGroup, h.identityComponent_eq]
  exact semisimple_quotient_identityComponent_zariskiClosureOn hφ (Group.Abelianization.commutator_le_ker deg) hfin

/-- Conjugation by the points of the connected centre of `φ` fixes the normalized parameter `φ'`. -/
theorem smul_eq_self (hφ : reductiveCommHopfAlgProperty K (connectedMonodromyGroup φ))
    (hfin : FiniteGeometricCharacters K deg.ker) (h : IsNormalization φ deg s φ')
    (ht : t ∈ subgroupPoints (connectedCenter φ)) : t • φ' = φ' := by
  refine smul_eq_self_iff.2 fun γ ↦ ?_
  have h₁ := smul_eq_self_iff.1
    (smul_eq_self_of_mem_connectedCenter hφ (Group.Abelianization.commutator_le_ker deg) hfin ht) γ
  have h₂ := (commute_of_mem_subgroupPoints_connectedCenter ht h.mem_connectedCenter).zpow_right (deg γ).toAdd
  rwa [h.apply_eq, ← mul_assoc, h₂.eq, mul_assoc, mul_assoc, mul_right_inj] at h₁

/-! ### Weight spaces of the connected centre -/

/-- The weight spaces of the connected centre in an algebraic representation are stable under the image of the
normalized parameter `φ'`. -/
theorem toGL_mulVec_mem {n : ℕ} (hφ : reductiveCommHopfAlgProperty K (connectedMonodromyGroup φ))
    (hfin : FiniteGeometricCharacters K deg.ker) (h : IsNormalization φ deg s φ')
    (r : coordinateHopfAlgebra K n →ₐc[K] (action ρ).coordinateHopfAlgebra) {c : H} {v : Fin n → K}
    (hv : v ∈ centerWeightSpace φ r c) (γ : Γ) : (toGL φ' r γ).val.mulVec v ∈ centerWeightSpace φ r c := by
  refine mem_centerWeightSpace_iff.2 fun t ht ↦ ?_
  -- the points of `A_φ` commute with `(φ' γ, η γ)`
  have h₁ := Subgroup.mem_centralizer_iff.1 (inl_mem_centralizer_image_iff.2 (h.smul_eq_self hφ hfin ht))
    ⟨φ' γ, η γ⟩ (mem_image_iff.2 ⟨γ, rfl, rfl⟩)
  rw [Matrix.mulVec_mulVec, toGL_apply, ← Units.val_mul, ← map_mul, ← h₁, map_mul, Units.val_mul,
    ← Matrix.mulVec_mulVec, mem_centerWeightSpace_iff.1 hv t ht, Matrix.mulVec_smul]

/-- **The parameter and its normalization on a weight space of the connected centre.** On the weight space for the
character `χ` that is the restriction of `c`, the matrix of `φ γ` is `χ(s) ^ deg γ` times the matrix of `φ' γ`. -/
theorem toGL_mulVec {n : ℕ} (hφ : reductiveCommHopfAlgProperty K (connectedMonodromyGroup φ))
    (hfin : FiniteGeometricCharacters K deg.ker) (h : IsNormalization φ deg s φ')
    (r : coordinateHopfAlgebra K n →ₐc[K] (action ρ).coordinateHopfAlgebra) {c : H} {v : Fin n → K}
    (hv : v ∈ centerWeightSpace φ r c) (γ : Γ) :
    (toGL φ r γ).val.mulVec v = s.ofConv c ^ (deg γ).toAdd • (toGL φ' r γ).val.mulVec v := by
  rw [toGL_apply, h.apply_eq, mk_mul, map_zpow, map_mul, map_zpow, Units.val_mul, ← Matrix.mulVec_mulVec, ← toGL_apply]
  exact zpow_mulVec (mem_centerWeightSpace_iff.1 (h.toGL_mulVec_mem hφ hfin r hv γ) s h.mem_connectedCenter) _

end IsNormalization

end Functoriality.LParameter
