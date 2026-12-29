/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.Twist
public import Functoriality.FunctionField.IdeleAbsoluteValue
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Analysis.SpecialFunctions.Complex.CpowCharacter
import Functoriality.Group.Character
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.Topology.Instances.NNReal

/-!
# Norm characters

Let `G` be an algebraic group over the global function field `F`, for example a Levi subgroup of a reductive group. A
character `χ` of `G` over `F` has a value `χ(g)` in the ideles for every `g ∈ G(𝔸)`, and this idele has a degree and an
absolute value `|χ(g)|`. This file defines the characters of `G(𝔸)` that arise in this way, and it treats the twists of
automorphic and cuspidal representations by them.

* `Points.degree k G` is the homomorphism `G(𝔸) → Hom(X^*(G)_F, ℤ)`, `g ↦ (χ ↦ deg χ(g))`. Up to the factor `- log q` it
  is the height map `H_G` of the theory of automorphic forms. It is trivial on `G(F)` by the product formula, on all
  compact subgroups, and on `N(𝔸)` for every parabolic subgroup `P = M N`. Its kernel is the subgroup `G(𝔸)¹` of all `g`
  with `|χ(g)| = 1` for all `χ`, and it is open.
* `normCharacter k χ s` is the character `g ↦ |χ(g)| ^ s` for `s ∈ ℂ`.
* `normCharacters k G` is the group that they generate. Its elements are the products `∏ⱼ |χⱼ| ^ sⱼ`. In other words,
  they are the values `ν_λ` of a homomorphism `λ ↦ ν_λ` on the complex vector space `ℂ ⊗ X^*(G)_F` (`normCharacterHom`,
  `mem_normCharacters_iff_exists_normCharacterHom`), and they are the characters of `G(𝔸)` that are trivial on `G(𝔸)¹`
  (`mem_normCharacters_iff_ker_degree_le`). This is the group of characters `X_G` in the references.
* The twist `charTwist ν π` by a norm character `ν` is automorphic or cuspidal exactly when `π` is
  (`isAutomorphic_charTwist_iff_of_mem_normCharacters`, `isCuspidal_charTwist_iff_of_mem_normCharacters`).

For `GL_n` the norm characters are the characters `g ↦ |det g| ^ s`; see `mem_normCharacters_generalLinear_iff` in
`Functoriality.Automorphic.CuspFormGL`.

The description of the norm characters by their kernels uses that the group of characters of `G` over `F` is finitely
generated, and that `ℂˣ` is divisible.

## Twists of cuspidal representations in [Liu]

Let `P` be a parabolic subgroup of `G` with the Levi quotient `M = P.levi`, so that `Points P.levi (Adele k F)` is
`M(𝔸)`.

* Theorem 3.2 starts from a cuspidal representation of `M(𝔸)` up to a twist by a norm character. Such a twist is itself
  cuspidal, by `isCuspidal_charTwist_iff_of_mem_normCharacters`. So the condition on the representation `τ` of `M(𝔸)` is
  `IsCuspidal τ`. This includes no condition on the central character; in particular it does not have to be unitary.
* In Theorem 3.3 the twists are `σ ⊗ ν_λ` for `λ ∈ ℂ ⊗ X^*(M)_F`, that is, `charTwist ν σ` for
  `ν = (normCharacterHom k P.levi λ).toMul`. There the central character of the cuspidal representation `σ` has finite
  order. This is a condition on `IsAutomorphic.centralCharacter`.
* In Theorem 4.1 a cuspidal representation of `G(𝔸)` is twisted by a character that depends only on the degrees of the
  characters of `G`, that is, by a norm character. The twist is chosen in such a way that a lattice in the centre acts
  trivially; see `IsAutomorphic.exists_mem_normCharacters_charTwist_apply_eq_one`. Norm characters are trivial on every
  compact subgroup, so they are unramified at all places (`apply_eq_one_of_mem_normCharacters_of_isCompact`).

## References

* [Liu] J. Liu, preprint 2612.0205, Theorem 3.2 (page 12), Theorem 3.3 (pages 13, 14) and Theorem 4.1 (page 20).
* C. Mœglin, J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge University Press, 1995,
  §I.1.4.
* J. Bernstein, E. Lapid, *On the meromorphic continuation of Eisenstein series*, arXiv:1911.02342v3, Sections 2.1–2.3.
-/

@[expose] public section

open Representation TauCeti Topology
open scoped NNReal RestrictedProduct TensorProduct PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-! ### The degree map of an algebraic group -/

namespace Points

variable (k G) in
/-- The **degree map** `G(𝔸) → Hom(X^*(G)_F, ℤ)` of an algebraic group `G` over `F`. It takes `g` to the homomorphism
`χ ↦ deg χ(g)` on the group of characters of `G` over `F`. -/
noncomputable def degree : Points G (Adele k F) →* GroupLike F G.obj →* Multiplicative ℤ :=
  MonoidHom.flip
    { toFun χ := Idele.degree.comp (χ.characterValue (Adele k F))
      map_one' := by ext; simp
      map_mul' χ ψ := by ext; simp }

/-- The value of the degree map at `g` and `χ` is the degree of the idele `χ(g)`. -/
@[simp]
theorem degree_apply_apply (g : Points G (Adele k F)) (χ : GroupLike F G.obj) :
    degree k G g χ = Idele.degree (χ.characterValue (Adele k F) g) := rfl

/-- The degree of a point `g` is zero if and only if `|χ(g)| = 1` for all characters `χ`. -/
theorem degree_eq_one_iff {g : Points G (Adele k F)} :
    degree k G g = 1 ↔ ∀ χ : GroupLike F G.obj, Idele.absoluteValue (χ.characterValue (Adele k F) g) = 1 := by
  simp [Idele.absoluteValue_eq_one_iff, DFunLike.ext_iff]

/-- **Rational points have degree zero**, by the product formula. -/
@[simp]
theorem degree_rational (γ : Points G F) : degree k G (rational k G γ) = 1 := by
  ext χ : 1
  rw [degree_apply_apply]
  exact (congrArg _ (χ.characterValue_mapValue _ γ)).trans (Idele.degree_rational _)

/-- **The elements of compact subgroups have degree zero.** -/
theorem degree_eq_one_of_mem_of_isCompact {U : Subgroup (Points G (Adele k F))}
    (hU : IsCompact (U : Set (Points G (Adele k F)))) {g : Points G (Adele k F)} (hg : g ∈ U) : degree k G g = 1 :=
  degree_eq_one_iff.2 fun χ ↦ Units.ext <|
    ((Units.coeHom ℝ≥0).comp (Idele.absoluteValue.comp (χ.characterValue (Adele k F)))).eq_one_of_mem_of_isCompact
      (Units.continuous_val.comp (Idele.continuous_absoluteValue.comp χ.continuous_characterValue)) hU hg

/-- **The elements of the unipotent radicals of parabolic subgroups have degree zero.** -/
theorem degree_eq_one_of_mem_unipotentPoints (P : ParabolicSubgroup G) {n : Points G (Adele k F)}
    (hn : n ∈ P.unipotentPoints (Adele k F)) : degree k G n = 1 :=
  degree_eq_one_iff.2 fun χ ↦ by rw [P.characterValue_eq_one_of_mem_unipotentPoints χ hn, map_one]

variable (k G) in
/-- **The degree map is locally constant**: its kernel is an open subgroup. -/
theorem isOpen_ker_degree : IsOpen ((degree k G).ker : Set (Points G (Adele k F))) := by
  -- the group of characters is finitely generated, and near `1` the degree of every generator is zero
  obtain ⟨s, hs, hfin⟩ := (Group.fg_iff (G := GroupLike F G.obj)).1 inferInstance
  have h : ∀ᶠ g in 𝓝 (1 : Points G (Adele k F)), ∀ χ ∈ s, degree k G g χ = 1 := hfin.eventually_all.2 fun χ _ ↦
    ((isOpen_discrete {1}).preimage (Idele.continuous_degree.comp χ.continuous_characterValue)).mem_nhds (by simp)
  exact Subgroup.isOpen_of_mem_nhds _ (h.mono fun g hg ↦ MonoidHom.eq_of_eqOn_dense hs hg)

end Points

/-! ### Complex powers of the absolute value of a character -/

variable (k) in
/-- The **norm character** `g ↦ |χ(g)| ^ s` of `G(𝔸)` for a character `χ` of `G` over `F` and a complex number `s`. -/
noncomputable def normCharacter (χ : GroupLike F G.obj) (s : ℂ) : Points G (Adele k F) →* ℂˣ :=
  (MonoidHom.cpowCharacter Idele.absoluteValue Idele.continuous_absoluteValue s).toMonoidHom.comp
    (χ.characterValue (Adele k F))

/-- The value of a norm character. -/
theorem coe_normCharacter_apply (χ : GroupLike F G.obj) (s : ℂ) (g : Points G (Adele k F)) :
    (normCharacter k χ s g : ℂ) = (((Idele.absoluteValue (χ.characterValue (Adele k F) g) : ℝ≥0) : ℝ) : ℂ) ^ s :=
  MonoidHom.coe_cpowCharacter_apply _ _ _ _

/-- The value of a norm character in terms of the degree: `|χ(g)| ^ s = (q ^ (-s)) ^ deg χ(g)`. -/
theorem coe_normCharacter_apply_eq_zpow (χ : GroupLike F G.obj) (s : ℂ) (g : Points G (Adele k F)) :
    (normCharacter k χ s g : ℂ) = ((Nat.card k : ℂ) ^ (-s)) ^ (Points.degree k G g χ).toAdd := by
  have := IsGlobalFunctionField.finite (k := k) F
  have hq : (Nat.card k : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  -- both sides are `exp (- deg χ(g) * s * log q)`
  have h : (((Idele.absoluteValue (χ.characterValue (Adele k F) g) : ℝ≥0) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Idele.absoluteValue _).ne_zero
  rw [coe_normCharacter_apply, Complex.cpow_def_of_ne_zero h, Complex.cpow_def_of_ne_zero hq, ← Complex.exp_intCast_mul,
    ← Complex.ofReal_log (NNReal.coe_nonneg _), Idele.coe_absoluteValue, NNReal.coe_zpow, Real.log_zpow,
    NNReal.coe_natCast, ← Complex.natCast_log, Points.degree_apply_apply]
  push_cast
  ring_nf

/-- The absolute value of a norm character: `‖|χ(g)| ^ s‖ = |χ(g)| ^ re s`. -/
theorem norm_coe_normCharacter_apply (χ : GroupLike F G.obj) (s : ℂ) (g : Points G (Adele k F)) :
    ‖(normCharacter k χ s g : ℂ)‖ = ((Idele.absoluteValue (χ.characterValue (Adele k F) g) : ℝ≥0) : ℝ) ^ s.re :=
  MonoidHom.norm_coe_cpowCharacter_apply _ _ _ _

/-- `|χ| ^ 0 = 1`. -/
@[simp]
theorem normCharacter_zero (χ : GroupLike F G.obj) : normCharacter k χ 0 = 1 := by
  ext; simp [coe_normCharacter_apply]

/-- `|χ| ^ (s + t) = |χ| ^ s * |χ| ^ t`. -/
theorem normCharacter_add (χ : GroupLike F G.obj) (s t : ℂ) :
    normCharacter k χ (s + t) = normCharacter k χ s * normCharacter k χ t :=
  MonoidHom.ext fun _ ↦
    DFunLike.congr_fun (MonoidHom.cpowCharacter_add Idele.absoluteValue Idele.continuous_absoluteValue s t) _

/-- The norm characters of the trivial character are trivial. -/
@[simp]
theorem normCharacter_one (s : ℂ) : normCharacter k (1 : GroupLike F G.obj) s = 1 := by
  ext; simp [coe_normCharacter_apply]

/-- `|χ ψ| ^ s = |χ| ^ s * |ψ| ^ s`. -/
theorem normCharacter_mul (χ ψ : GroupLike F G.obj) (s : ℂ) :
    normCharacter k (χ * ψ) s = normCharacter k χ s * normCharacter k ψ s := by
  ext g
  simp only [normCharacter, MonoidHom.comp_apply, GroupLike.characterValue_mul, map_mul, mul_apply]

/-- `|χ ^ n| ^ s = |χ| ^ (n s)` for integers `n`. -/
theorem normCharacter_zpow (χ : GroupLike F G.obj) (n : ℤ) (s : ℂ) :
    normCharacter k (χ ^ n) s = normCharacter k χ (n * s) := by
  have := IsGlobalFunctionField.finite (k := k) F
  have hq : (Nat.card k : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  ext g
  rw [coe_normCharacter_apply_eq_zpow, coe_normCharacter_apply_eq_zpow, map_zpow, toAdd_zpow, smul_eq_mul, zpow_mul,
    ← mul_neg, Complex.cpow_int_mul]

/-- `|χ| ^ (-s)` is the inverse of `|χ| ^ s`. -/
theorem normCharacter_neg (χ : GroupLike F G.obj) (s : ℂ) : normCharacter k χ (-s) = (normCharacter k χ s)⁻¹ := by
  ext; simp [coe_normCharacter_apply, Complex.cpow_neg]

/-- `|χ⁻¹| ^ s` is the inverse of `|χ| ^ s`. -/
theorem normCharacter_inv (χ : GroupLike F G.obj) (s : ℂ) : normCharacter k χ⁻¹ s = (normCharacter k χ s)⁻¹ := by
  rw [← normCharacter_neg, ← zpow_neg_one, normCharacter_zpow, Int.cast_neg, Int.cast_one, neg_one_mul]

variable (k) in
/-- Homomorphisms that factor through the degree of a character are norm characters: every homomorphism `θ : ℤ → ℂˣ` has
the form `n ↦ q ^ (- s n)` for some `s`. -/
theorem exists_normCharacter_eq_comp (χ : GroupLike F G.obj) (θ : Multiplicative ℤ →* ℂˣ) :
    ∃ s : ℂ, normCharacter k χ s = θ.comp (Idele.degree.comp (χ.characterValue (Adele k F))) := by
  have := IsGlobalFunctionField.finite (k := k) F
  have hq : (Nat.card k : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hlog : Complex.log (Nat.card k) ≠ 0 := by
    rw [← Complex.natCast_log]
    exact_mod_cast (Real.log_pos (by exact_mod_cast Finite.one_lt_card (α := k))).ne'
  refine ⟨-(Complex.log (θ (.ofAdd 1)) / Complex.log (Nat.card k)), MonoidHom.ext fun g ↦ Units.ext ?_⟩
  rw [coe_normCharacter_apply_eq_zpow, neg_neg, Complex.cpow_def_of_ne_zero hq, mul_div_cancel₀ _ hlog,
    Complex.exp_log (Units.ne_zero _), ← Units.val_zpow_eq_zpow_val, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rfl

/-! ### The group of norm characters -/

variable (k G) in
/-- The group of **norm characters** of `G(𝔸)`: the products `∏ⱼ |χⱼ| ^ sⱼ` for characters `χⱼ` of `G` over `F` and
complex numbers `sⱼ`. -/
noncomputable def normCharacters : Subgroup (Points G (Adele k F) →* ℂˣ) :=
  Subgroup.closure (Set.range fun p : GroupLike F G.obj × ℂ ↦ normCharacter k p.1 p.2)

/-- The characters `|χ| ^ s` are norm characters. -/
theorem normCharacter_mem_normCharacters (χ : GroupLike F G.obj) (s : ℂ) : normCharacter k χ s ∈ normCharacters k G :=
  Subgroup.subset_closure ⟨(χ, s), rfl⟩

variable {ν : Points G (Adele k F) →* ℂˣ}

/-- **The norm characters are the characters of `G(𝔸)` that factor through the degree map.** In other words, they are
the characters that are trivial on the subgroup `G(𝔸)¹` of all `g` with `|χ(g)| = 1` for all characters `χ` of `G` over
`F`. -/
theorem mem_normCharacters_iff_ker_degree_le : ν ∈ normCharacters k G ↔ (Points.degree k G).ker ≤ ν.ker := by
  refine ⟨fun hν g hg ↦ ?_, fun h ↦ ?_⟩
  · -- the characters that are trivial at `g` are a subgroup, and it contains the generators
    refine (Subgroup.closure_le (MonoidHom.eval g).ker).2 ?_ hν
    rintro _ ⟨⟨χ, s⟩, rfl⟩
    refine Units.ext ?_
    simp [coe_normCharacter_apply_eq_zpow, MonoidHom.mem_ker.1 hg]
  · -- `ν` factors through the degrees of finitely many characters that generate the group of characters
    obtain ⟨s, hs, hfin⟩ := (Group.fg_iff (G := GroupLike F G.obj)).1 inferInstance
    have := hfin.fintype
    classical
    let D : Points G (Adele k F) →* s → Multiplicative ℤ :=
      MonoidHom.pi fun χ ↦ Idele.degree.comp (χ.1.characterValue (Adele k F))
    obtain ⟨θ, rfl⟩ := (D.exists_comp_eq_iff_ker_le_ker_of_isRootableBy ν).2 fun g hg ↦
      h (MonoidHom.eq_of_eqOn_dense hs fun χ hχ ↦ congrFun hg ⟨χ, hχ⟩)
    -- and homomorphisms `ℤ ^ s → ℂˣ` are products of homomorphisms on the factors
    let e (χ : s) : Multiplicative ℤ →* s → Multiplicative ℤ := MonoidHom.mulSingle (fun _ ↦ Multiplicative ℤ) χ
    have hθ : θ.comp D = ∏ χ : s, (θ.comp (e χ)).comp (Idele.degree.comp (χ.1.characterValue (Adele k F))) := by
      ext g : 1
      rw [_root_.prod_apply, MonoidHom.comp_apply, ← Finset.univ_prod_mulSingle (D g), map_prod]
      rfl
    rw [hθ]
    refine Subgroup.prod_mem _ fun χ _ ↦ ?_
    obtain ⟨t, ht⟩ := exists_normCharacter_eq_comp k χ.1 (θ.comp (e χ))
    exact ht ▸ normCharacter_mem_normCharacters χ.1 t

/-- **Extension to norm characters**: let `ω` be a character of a subgroup `H` of `G(𝔸)` that is trivial on the elements
of `H` of degree zero. Then `ω` is the restriction of a norm character. -/
theorem exists_mem_normCharacters_forall_eq {H : Subgroup (Points G (Adele k F))} {ω : H →* ℂˣ}
    (hω : ∀ h : H, Points.degree k G h = 1 → ω h = 1) : ∃ ν ∈ normCharacters k G, ∀ h : H, ν h = ω h := by
  obtain ⟨θ, rfl⟩ := (((Points.degree k G).comp H.subtype).exists_comp_eq_iff_ker_le_ker_of_isRootableBy ω).2 hω
  exact ⟨θ.comp (Points.degree k G), mem_normCharacters_iff_ker_degree_le.2 fun g hg ↦ by simp [MonoidHom.mem_ker.1 hg],
    fun _ ↦ rfl⟩

variable (k G) in
/-- The homomorphism `λ ↦ ν_λ` from `ℂ ⊗ X^*(G)_F` to the characters of `G(𝔸)`: for `λ = ∑ⱼ sⱼ ⊗ χⱼ` the character `ν_λ`
is `g ↦ ∏ⱼ |χⱼ(g)| ^ sⱼ`. The domain is a complex vector space of finite dimension. -/
noncomputable def normCharacterHom :
    ℂ ⊗[ℤ] Additive (GroupLike F G.obj) →+ Additive (Points G (Adele k F) →* ℂˣ) :=
  TensorProduct.liftAddHom (N := Additive (GroupLike F G.obj)) (P := Additive (Points G (Adele k F) →* ℂˣ))
    { toFun s :=
        { toFun χ := .ofMul (normCharacter k χ.toMul s)
          map_zero' := by simp
          map_add' := by simp [normCharacter_mul] }
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [normCharacter_add] }
    fun n s χ ↦ congrArg Additive.ofMul (by simpa using (normCharacter_zpow χ.toMul n s).symm)

/-- For `λ = s ⊗ χ` the character `ν_λ` is `|χ| ^ s`. -/
@[simp]
theorem normCharacterHom_tmul (s : ℂ) (χ : Additive (GroupLike F G.obj)) :
    normCharacterHom k G (s ⊗ₜ χ) = .ofMul (normCharacter k χ.toMul s) := rfl

/-- The norm characters are the characters `ν_λ` for `λ ∈ ℂ ⊗ X^*(G)_F`. -/
theorem mem_normCharacters_iff_exists_normCharacterHom :
    ν ∈ normCharacters k G ↔ ∃ l, normCharacterHom k G l = .ofMul ν := by
  refine ⟨fun hν ↦ ?_, ?_⟩
  · -- the characters `ν_λ` are a subgroup that contains the characters `|χ| ^ s`
    refine (Subgroup.closure_le (AddSubgroup.toSubgroup' (normCharacterHom k G).range)).2 ?_ hν
    rintro _ ⟨⟨χ, s⟩, rfl⟩
    exact ⟨s ⊗ₜ .ofMul χ, rfl⟩
  · rintro ⟨l, hl⟩
    rw [← toMul_ofMul ν, ← hl]
    clear hl
    induction l using TensorProduct.inductionOn with
    | tmul s χ => exact normCharacter_mem_normCharacters _ _
    | add l l' h h' => rw [map_add, toMul_add]; exact mul_mem h h'

/-- If all characters of `G` over `F` are powers of one character `χ`, then the norm characters are the characters
`|χ| ^ s`. For `GL_n` and `χ = det` see `mem_normCharacters_generalLinear_iff`. -/
theorem mem_normCharacters_iff_exists_normCharacter_eq {χ : GroupLike F G.obj} (h : ∀ ψ, ∃ n : ℤ, ψ = χ ^ n) :
    ν ∈ normCharacters k G ↔ ∃ s, normCharacter k χ s = ν := by
  refine ⟨fun hν ↦ ?_, fun ⟨s, hs⟩ ↦ hs ▸ normCharacter_mem_normCharacters χ s⟩
  induction hν using Subgroup.closure_induction with
  | mem ν hν =>
    obtain ⟨⟨ψ, s⟩, rfl⟩ := hν
    obtain ⟨n, rfl⟩ := h ψ
    exact ⟨n * s, (normCharacter_zpow χ n s).symm⟩
  | one => exact ⟨0, normCharacter_zero χ⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨s, rfl⟩ := h
    obtain ⟨t, rfl⟩ := h'
    exact ⟨s + t, normCharacter_add χ s t⟩
  | inv _ _ h =>
    obtain ⟨s, rfl⟩ := h
    exact ⟨-s, normCharacter_neg χ s⟩

variable (k G) in
/-- If `G` has no nontrivial characters over `F`, for example if it is semisimple, then there are no nontrivial norm
characters. -/
theorem normCharacters_eq_bot [Subsingleton (GroupLike F G.obj)] : normCharacters k G = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun ν hν ↦ ?_
  obtain ⟨s, rfl⟩ := (mem_normCharacters_iff_exists_normCharacter_eq (χ := 1) fun _ ↦ ⟨0, Subsingleton.elim _ _⟩).1 hν
  exact normCharacter_one s

/-- **Norm characters are smooth**: their kernels are open. -/
theorem isSmoothCharacter_of_mem_normCharacters (hν : ν ∈ normCharacters k G) : IsSmoothCharacter ν :=
  isSmoothCharacter_iff.2 <|
    Subgroup.isOpen_mono (mem_normCharacters_iff_ker_degree_le.1 hν) (Points.isOpen_ker_degree k G)

/-- **Norm characters are trivial on the rational points**, by the product formula. -/
theorem apply_rational_eq_one_of_mem_normCharacters (hν : ν ∈ normCharacters k G) (γ : Points G F) :
    ν (Points.rational k G γ) = 1 :=
  mem_normCharacters_iff_ker_degree_le.1 hν (Points.degree_rational γ)

/-- **Norm characters are trivial on compact subgroups.** -/
theorem apply_eq_one_of_mem_normCharacters_of_isCompact (hν : ν ∈ normCharacters k G)
    {U : Subgroup (Points G (Adele k F))} (hU : IsCompact (U : Set (Points G (Adele k F)))) {g : Points G (Adele k F)}
    (hg : g ∈ U) : ν g = 1 :=
  mem_normCharacters_iff_ker_degree_le.1 hν (Points.degree_eq_one_of_mem_of_isCompact hU hg)

/-- **Norm characters are trivial on `N(𝔸)`**, for every parabolic subgroup `P = M N`. -/
theorem apply_eq_one_of_mem_normCharacters_of_mem_unipotentPoints (hν : ν ∈ normCharacters k G)
    (P : ParabolicSubgroup G) {n : Points G (Adele k F)} (hn : n ∈ P.unipotentPoints (Adele k F)) : ν n = 1 :=
  mem_normCharacters_iff_ker_degree_le.1 hν (Points.degree_eq_one_of_mem_unipotentPoints P hn)

/-! ### Twists by norm characters -/

variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Points G (Adele k F)) V}

/-- Twisting by a norm character does not change the action of compact subgroups. -/
theorem charTwist_apply_of_mem_of_isCompact (hν : ν ∈ normCharacters k G) {U : Subgroup (Points G (Adele k F))}
    (hU : IsCompact (U : Set (Points G (Adele k F)))) {u : Points G (Adele k F)} (hu : u ∈ U) :
    charTwist ν π u = π u := by
  ext v
  rw [charTwist_apply_apply, apply_eq_one_of_mem_normCharacters_of_isCompact hν hU hu, Units.val_one, one_smul]

/-- **Twisting by a norm character does not change whether a representation is automorphic.** -/
theorem isAutomorphic_charTwist_iff_of_mem_normCharacters (hν : ν ∈ normCharacters k G) :
    IsAutomorphic (charTwist ν π) ↔ IsAutomorphic π :=
  isAutomorphic_charTwist_iff (isSmoothCharacter_of_mem_normCharacters hν)
    (apply_rational_eq_one_of_mem_normCharacters hν)

/-- **Twisting by a norm character does not change whether a representation is cuspidal.** -/
theorem isCuspidal_charTwist_iff_of_mem_normCharacters (hν : ν ∈ normCharacters k G) :
    IsCuspidal (charTwist ν π) ↔ IsCuspidal π :=
  isCuspidal_charTwist_iff (isSmoothCharacter_of_mem_normCharacters hν)
    (apply_rational_eq_one_of_mem_normCharacters hν)

/-- **Twists on which a central lattice acts trivially.** Let `Ξ` be a subgroup of the centre of `G(𝔸)` on which the
degree map is injective, for example a lattice for the degree map in the sense of `Subgroup.IsLatticeFor`, and let `π`
be an automorphic representation. Then `Ξ` acts trivially on the twist of `π` by some norm character. -/
theorem IsAutomorphic.exists_mem_normCharacters_charTwist_apply_eq_one (hπ : IsAutomorphic π)
    {Ξ : Subgroup (Points G (Adele k F))} (hΞ : Ξ ≤ Subgroup.center (Points G (Adele k F)))
    (hdeg : Disjoint Ξ (Points.degree k G).ker) :
    ∃ ν ∈ normCharacters k G, ∀ ξ ∈ Ξ, Representation.charTwist ν π ξ = 1 := by
  -- the inverse of the central character extends from `Ξ` to a norm character
  obtain ⟨ν, hν, h⟩ := exists_mem_normCharacters_forall_eq (H := Ξ)
    (ω := (hπ.centralCharacter.comp (Subgroup.inclusion hΞ))⁻¹) fun ξ hξ ↦ by
      rw [show ξ = 1 from Subtype.ext (hdeg.le_bot ⟨ξ.2, hξ⟩), map_one]
  refine ⟨ν, hν, fun ξ hξ ↦ LinearMap.ext fun v ↦ ?_⟩
  have hv : π ξ v = _ := hπ.apply_eq_centralCharacter_smul (Subgroup.inclusion hΞ ⟨ξ, hξ⟩) v
  simp [hv, h ⟨ξ, hξ⟩]

end Functoriality
