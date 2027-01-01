/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.Smooth.Res
public import TauCeti.RepresentationTheory.Smooth.Twist
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Topology.Algebra.ValuativeRel.Nonarchimedean

/-!
# Bernstein–Zelevinsky derivatives and balanced Jacquet modules of `GL_n`

Let `K` be a nonarchimedean local field and `ψ : AddChar K ℂˣ` a nontrivial smooth additive character.
This file defines the Bernstein–Zelevinsky mirabolic functors `Φ⁻`, `Ψ⁻` and the `k`-th derivative
`π^{(k)}` for smooth complex representations of `GL_n(K)` (following [BZ77, §§3.1–3.5]), together with
the mixed unipotent subgroups `R_j` and balanced twisted Jacquet modules `M_j(π)` appearing in
Theorem 6.12 of Jihao Liu, *Global Langlands Reciprocity and Functoriality over Function Fields*
(v1, page 148; cf. v3, Section 9.1, Set-up 9.1 and Lemma 9.2, pages 112–114).

## Main definitions

* `Functoriality.absPowChar`, `Functoriality.detAbsPowChar`: the smooth characters `x ↦ |x|_K ^ r`
  of `Kˣ` and `g ↦ |det g|_K ^ r` of `GL_n(K)` for any real exponent `r`.
* `Functoriality.twistedCoinvariantsFunctor`: for a subgroup `H ≤ G`, a character `χ : H →* ℂˣ`,
  and a continuous homomorphism `φ : M →ₜ* G` normalizing `H` and fixing `χ`, the functor
  `SmoothRep ℂ G ⥤ SmoothRep ℂ M` sending `V` to the largest quotient `V_{H, χ}` on which `H` acts
  by `χ`.
* `Functoriality.mirabolicSubgroup`, `Functoriality.mirabolicUnipotent`: the mirabolic subgroup
  `P_n ≤ GL_n(K)` (last row `(0, …, 0, 1)`) and its unipotent radical `V_n`.
* `Functoriality.bzPsiMinus`, `Functoriality.bzPhiMinus`, `Functoriality.bzDerivativeAdd`,
  `Functoriality.bzDerivative`: the normalized Bernstein–Zelevinsky functors `Ψ⁻`, `Φ⁻`, and the
  `k`-th derivative `π ↦ π^{(k)}` on `SmoothRep ℂ (GL (Fin n) K)`.
* `Functoriality.balancedUnipotent`, `Functoriality.balancedChar`, `Functoriality.balancedJacquet`:
  for `m, N : ℕ`, `j : Fin N`, and nonzero coefficients `c : Fin (N - 1) → Kˣ`, the mixed unipotent
  subgroup `R_j ≤ GL_{m+N}(K)`, its generic character `ψ_j`, and the unnormalized twisted Jacquet
  functor `M_j : SmoothRep ℂ (GL (Fin (m + N)) K) ⥤ SmoothRep ℂ (GL (Fin m) K)`.
* `Functoriality.firstColumnUnipotent`: for `0 < N` (`j = 0`), the abelian group of entries in
  column `0`, rows `1, …, m`, normalizing `R_0` and fixing `ψ_0`.

## Main results

* `Functoriality.balancedJacquet_iso_bzDerivative` and
  `Functoriality.balancedJacquet_zero_trivial_firstColumn` (**Theorem 6.12**, v1 p. 148):
  if all derivatives `π^{(s)}` of a smooth complex representation `π` of `GL_{m+N}(K)` vanish for
  `N < s ≤ m + N`, then for every `j : Fin N` and every choice of nonzero coefficients `c`,
  `M_j(π) ≅ |det|_K^{N/2 - j} ⊗ π^{(N)}` as smooth representations of `GL_m(K)`, and for `j = 0`
  the abelian group `firstColumnUnipotent` acts trivially on `M_0(π)`.

## Design notes

* We work directly with `TauCeti.SmoothRep.{w} ℂ (GL (Fin n) K)` in an arbitrary universe `w`,
  avoiding unnecessary universe bumps.
* The twisted coinvariants `V_{H, χ}` are built as `V ⧸ Coinvariants.ker (charTwist χ⁻¹ (ρ|_H))`,
  reusing `Representation.Coinvariants.ker` and `Representation.charTwist` from Mathlib/TauCeti.
* Indexing the additive derivative `bzDerivativeAdd K ψ m k : SmoothRep ℂ (GL (Fin (m + k)) K) ⥤
  SmoothRep ℂ (GL (Fin m) K)` avoids `Nat.sub` casts in Theorem 6.12, while `bzDerivative` wraps it
  for arbitrary `k ≤ n`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive `p`-adic groups. I*,
  Ann. Sci. Éc. Norm. Supér. (4) **10** (1977), no. 4, 441–472, §§3.1–3.5.
* Jihao Liu, *Global Langlands Reciprocity and Functoriality over Function Fields*,
  Theorem 6.12 (v1, p. 148; cf. v3, Set-up 9.1 and Lemma 9.2, pp. 112–114).
-/

@[expose] public section

open CategoryTheory Matrix Representation TauCeti
open scoped ValuativeRel

namespace Functoriality

universe w u

/-! ### Norm-power characters on `Kˣ` and `GL_n(K)` -/

section NormPowerChar

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The real-power absolute value character `x ↦ |x|_K ^ r` of `Kˣ` with values in `ℂˣ`. -/
noncomputable def absPowChar (r : ℝ) : Kˣ →* ℂˣ where
  toFun x := Units.mk0 (((normalizedAbsoluteValue K (x : K) : ℝ) ^ r : ℝ) : ℂ) <|
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (coe_normalizedAbsoluteValue_pos x) r).ne'
  map_one' := Units.ext <| by simp
  map_mul' x y := Units.ext <| by
    simp only [Units.val_mk0, Units.val_mul, map_mul, NNRat.cast_mul, ← Complex.ofReal_mul]
    congr 1
    exact Real.mul_rpow (NNRat.cast_nonneg _) (NNRat.cast_nonneg _)

@[simp]
theorem absPowChar_apply_val (r : ℝ) (x : Kˣ) :
    (absPowChar K r x : ℂ) = ((normalizedAbsoluteValue K (x : K) : ℝ) ^ r : ℝ) :=
  rfl

@[simp]
theorem absPowChar_zero : absPowChar K 0 = 1 := by
  ext x
  simp

theorem absPowChar_add (r s : ℝ) : absPowChar K (r + s) = absPowChar K r * absPowChar K s := by
  ext x
  simp only [absPowChar_apply_val, mul_apply, Units.val_mul, ← Complex.ofReal_mul]
  congr 1
  exact Real.rpow_add (coe_normalizedAbsoluteValue_pos x) r s

/-- The character `x ↦ |x|_K ^ r` is smooth: its kernel contains the open ball
`{x ∈ Kˣ | v(x - 1) < 1}`. -/
theorem isSmoothCharacter_absPowChar (r : ℝ) : IsSmoothCharacter (absPowChar K r) := by
  rw [isSmoothCharacter_iff]
  have hball0 : IsOpen {x : K | ValuativeRel.valuation K x < 1} := by
    simpa [Valuation.restrict_lt_iff] using (ValuativeRel.valuation K).isOpen_ball (1 : _)
  have hball : IsOpen {x : K | ValuativeRel.valuation K (x - 1) < 1} :=
    hball0.preimage (continuous_id.sub continuous_const)
  have hopen : IsOpen {x : Kˣ | ValuativeRel.valuation K ((x : K) - 1) < 1} :=
    hball.preimage Units.continuous_val
  have h1mem : (1 : Kˣ) ∈ {x : Kˣ | ValuativeRel.valuation K ((x : K) - 1) < 1} := by
    simp
  refine Subgroup.isOpen_of_mem_nhds (absPowChar K r).ker
    (Filter.mem_of_superset (hopen.mem_nhds h1mem) ?_)
  intro x hx
  change ValuativeRel.valuation K ((x : K) - 1) < 1 at hx
  change absPowChar K r x = 1
  apply Units.ext
  have hv : ValuativeRel.valuation K (x : K) = 1 := by
    have h1 : (x : K) = ((x : K) - 1) + 1 := by ring
    rw [h1, Valuation.map_add_of_distinct_val]
    · simp [le_of_lt hx]
    · rw [map_one]
      exact ne_of_lt hx
  have hval : normalizedAbsoluteValue K (x : K) = 1 :=
    (normalizedAbsoluteValue_eq_one_iff _).mpr hv
  simp [hval]

/-- The determinant norm-power character `g ↦ |det g|_K ^ r` on `GL (Fin n) K`. -/
noncomputable def detAbsPowChar (n : ℕ) (r : ℝ) : GL (Fin n) K →* ℂˣ :=
  (absPowChar K r).comp Matrix.GeneralLinearGroup.det

@[simp]
theorem detAbsPowChar_apply (n : ℕ) (r : ℝ) (g : GL (Fin n) K) :
    detAbsPowChar K n r g = absPowChar K r (Matrix.GeneralLinearGroup.det g) :=
  rfl

@[simp]
theorem detAbsPowChar_zero (n : ℕ) : detAbsPowChar K n 0 = 1 := by
  ext g
  simp

theorem detAbsPowChar_add (n : ℕ) (r s : ℝ) :
    detAbsPowChar K n (r + s) = detAbsPowChar K n r * detAbsPowChar K n s := by
  ext g
  simp [detAbsPowChar, absPowChar_add]

/-- The determinant homomorphism `GL (Fin n) K →* Kˣ` is continuous. -/
theorem continuous_detGL (n : ℕ) : Continuous (Matrix.GeneralLinearGroup.det : GL (Fin n) K → Kˣ) := by
  rw [Units.continuous_iff]
  refine ⟨Units.continuous_val.matrix_det, ?_⟩
  have h : (fun g : GL (Fin n) K ↦ (((Matrix.GeneralLinearGroup.det g)⁻¹ : Kˣ) : K)) =
      fun g ↦ ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det := by
    ext g
    rw [← map_inv]
    rfl
  rw [h]
  exact Units.continuous_coe_inv.matrix_det

/-- The character `g ↦ |det g|_K ^ r` on `GL_n(K)` is smooth. -/
theorem isSmoothCharacter_detAbsPowChar (n : ℕ) (r : ℝ) :
    IsSmoothCharacter (detAbsPowChar K n r) :=
  (isSmoothCharacter_absPowChar K r).comp (continuous_detGL K n)

end NormPowerChar

/-! ### Twisted coinvariants for smooth representations -/

section TwistedCoinvariants

variable {G M : Type*} [Group G] [TopologicalSpace G]
  [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M]

/-- The submodule `V(H, χ)` spanned by `ρ(h) v - χ(h) • v` for `h ∈ H`, realized as the
coinvariant kernel of the `χ⁻¹`-twist of `ρ|_H`. -/
noncomputable def twistedCoinvariantsKer {V : Type w} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) (χ : H →* ℂˣ) : Submodule ℂ V :=
  Coinvariants.ker (charTwist χ⁻¹ (ρ.comp H.subtype))

/-- If `φ : M → G` normalizes `H` and fixes `χ`, then `V(H, χ)` is stable under `M`. -/
noncomputable def twistedCoinvariantsSubrep {V : Type w} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) (χ : H →* ℂˣ) (φ : M →* G)
    (hnorm : ∀ m : M, ∀ h ∈ H, φ m * h * (φ m)⁻¹ ∈ H)
    (hfix : ∀ m : M, ∀ h : H, χ ⟨φ m * h * (φ m)⁻¹, hnorm m h h.2⟩ = χ h) :
    Subrepresentation (ρ.comp φ) where
  toSubmodule := twistedCoinvariantsKer ρ H χ
  apply_mem_toSubmodule m v hv := by
    refine coinvariantsKer_map_le (charTwist χ⁻¹ (ρ.comp H.subtype))
      (ρ' := charTwist χ⁻¹ (ρ.comp H.subtype))
      (fun h ↦ ⟨φ m * (h : G) * (φ m)⁻¹, hnorm m h h.2⟩) (ρ (φ m)) ?_ ⟨v, hv, rfl⟩
    intro h x
    simp only [charTwist_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
      LinearMap.smul_apply, inv_apply, hfix m h]
    rw [LinearMap.map_smul]
    congr 1
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right]

/-- The `(H, χ)`-twisted coinvariants `V_{H, χ}` of a smooth representation `V` of `G`, as a smooth
representation of `M` acting through a continuous homomorphism `φ : M →ₜ* G` that normalizes `H`
and fixes `χ`. -/
noncomputable abbrev twistedCoinvariantsFunctor (H : Subgroup G) (χ : H →* ℂˣ) (φ : M →ₜ* G)
    (hnorm : ∀ m : M, ∀ h ∈ H, φ m * h * (φ m)⁻¹ ∈ H)
    (hfix : ∀ m : M, ∀ h : H, χ ⟨φ m * h * (φ m)⁻¹, hnorm m h h.2⟩ = χ h) :
    SmoothRep.{w} ℂ G ⥤ SmoothRep.{w} ℂ M where
  obj V :=
    letI : IsSmooth (V.obj.ρ.comp (φ : M →* G)) := IsSmooth.comp φ.continuous
    let S := twistedCoinvariantsSubrep V.obj.ρ H χ (φ : M →* G) hnorm hfix
    haveI : IsSmooth S.quotient :=
      IsSmooth.of_surjective S.mkQ (Subrepresentation.mkQ_surjective S)
    SmoothRep.of S.quotient
  map {V W} f :=
    let SV := twistedCoinvariantsSubrep V.obj.ρ H χ (φ : M →* G) hnorm hfix
    let SW := twistedCoinvariantsSubrep W.obj.ρ H χ (φ : M →* G) hnorm hfix
    have hcomm : ∀ (g : G) (v : V.obj),
        f.hom.hom (V.obj.ρ g v) = W.obj.ρ g (f.hom.hom v) := fun g v ↦
      congr_fun (congr_arg DFunLike.coe (f.hom.hom.isIntertwining' g)) v
    have hle : SV.toSubmodule ≤ SW.toSubmodule.comap f.hom.hom.toLinearMap := by
      rw [← Submodule.map_le_iff_le_comap]
      refine coinvariantsKer_map_le (charTwist χ⁻¹ (V.obj.ρ.comp H.subtype))
        (ρ' := charTwist χ⁻¹ (W.obj.ρ.comp H.subtype)) id f.hom.hom.toLinearMap fun h x ↦ ?_
      simp only [charTwist_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
        LinearMap.smul_apply, id_eq]
      rw [LinearMap.map_smul]
      congr 1
      exact hcomm h x
    ObjectProperty.homMk <| Rep.ofHom
      { toLinearMap := Submodule.mapQ SV.toSubmodule SW.toSubmodule f.hom.hom.toLinearMap hle
        isIntertwining' := fun m ↦ by
          ext v
          change Submodule.Quotient.mk (f.hom.hom (V.obj.ρ (φ m) v)) =
            Submodule.Quotient.mk (W.obj.ρ (φ m) (f.hom.hom v))
          rw [hcomm (φ m) v] }
  map_id V := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective
      (twistedCoinvariantsSubrep V.obj.ρ H χ (φ : M →* G) hnorm hfix).toSubmodule x
    rfl
  map_comp {X Y Z} f g := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective
      (twistedCoinvariantsSubrep X.obj.ρ H χ (φ : M →* G) hnorm hfix).toSubmodule x
    rfl

/-- The quotient projection `V ⟶ V_{H, χ}` as a morphism in `SmoothRep ℂ M`. -/
noncomputable def twistedCoinvariantsMk (H : Subgroup G) (χ : H →* ℂˣ) (φ : M →ₜ* G)
    (hnorm : ∀ m : M, ∀ h ∈ H, φ m * h * (φ m)⁻¹ ∈ H)
    (hfix : ∀ m : M, ∀ h : H, χ ⟨φ m * h * (φ m)⁻¹, hnorm m h h.2⟩ = χ h)
    (V : SmoothRep.{w} ℂ G) :
    (SmoothRep.resFunctor ℂ φ).obj V ⟶
      (twistedCoinvariantsFunctor H χ φ hnorm hfix).obj V :=
  ObjectProperty.homMk <| Rep.ofHom <|
    (twistedCoinvariantsSubrep V.obj.ρ H χ (φ : M →* G) hnorm hfix).mkQ

/-- In `V_{H, χ}`, every `h ∈ H` acts by the scalar `χ h`. -/
theorem twistedCoinvariantsMk_apply_smul (H : Subgroup G) (χ : H →* ℂˣ) (φ : M →ₜ* G)
    (hnorm : ∀ m : M, ∀ h ∈ H, φ m * h * (φ m)⁻¹ ∈ H)
    (hfix : ∀ m : M, ∀ h : H, χ ⟨φ m * h * (φ m)⁻¹, hnorm m h h.2⟩ = χ h)
    (V : SmoothRep.{w} ℂ G) (h : H) (v : V.obj) :
    (twistedCoinvariantsMk H χ φ hnorm hfix V).hom.hom (V.obj.ρ (h : G) v) =
      (χ h : ℂ) • (twistedCoinvariantsMk H χ φ hnorm hfix V).hom.hom v := by
  have hmem : (charTwist χ⁻¹ (V.obj.ρ.comp H.subtype)) h v - v ∈ twistedCoinvariantsKer V.obj.ρ H χ :=
    Coinvariants.sub_mem_ker h v
  rw [charTwist_apply] at hmem
  have hmem' : V.obj.ρ (h : G) v - (χ h : ℂ) • v ∈ twistedCoinvariantsKer V.obj.ρ H χ := by
    have := Submodule.smul_mem _ (χ h : ℂ) hmem
    simpa [smul_sub, smul_smul, ← Units.val_mul] using this
  let S := twistedCoinvariantsSubrep V.obj.ρ H χ (φ : M →* G) hnorm hfix
  change S.mkQ (V.obj.ρ (h : G) v) = (χ h : ℂ) • S.mkQ v
  rw [Subrepresentation.coe_mkQ]
  have hzero : S.toSubmodule.mkQ (V.obj.ρ (h : G) v - (χ h : ℂ) • v) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hmem'
  rw [map_sub, map_smul, sub_eq_zero] at hzero
  exact hzero

end TwistedCoinvariants

/-! ### The mirabolic subgroup and Bernstein–Zelevinsky functors `Φ⁻`, `Ψ⁻`, `π^{(k)}` -/

section BernsteinZelevinsky

variable (K : Type u) [Field K]

/-- The **mirabolic subgroup** `P_{n+1} ≤ GL_{n+1}(K)` consisting of matrices whose last row is
`(0, …, 0, 1)`. -/
def mirabolicSubgroup (n : ℕ) : Subgroup (GL (Fin (n + 1)) K) where
  carrier := {g | ∀ j : Fin (n + 1), g.val (Fin.last n) j = if j = Fin.last n then 1 else 0}
  mul_mem' {a b} ha hb j := by
    simp only [Units.val_mul, Matrix.mul_apply]
    rw [Finset.sum_eq_single (Fin.last n)]
    · rw [ha (Fin.last n), ite_eq_left rfl, one_mul, hb j]
    · intro k _ hk
      rw [ha k, ite_eq_right hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  one_mem' j := by
    simp [Matrix.one_apply, eq_comm]
  inv_mem' {a} ha j := by
    have hmul : (a * a⁻¹ : GL (Fin (n + 1)) K).val (Fin.last n) j =
        if j = Fin.last n then 1 else 0 := by
      simp [Matrix.one_apply, eq_comm]
    rw [Units.val_mul, Matrix.mul_apply] at hmul
    rw [Finset.sum_eq_single (Fin.last n)] at hmul
    · rwa [ha (Fin.last n), ite_eq_left rfl, one_mul] at hmul
    · intro k _ hk
      rw [ha k, ite_eq_right hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- The **unipotent radical** `V_{n+1} ≤ P_{n+1}` of the mirabolic subgroup: matrices of the form
`[[I_n, v], [0, 1]]`. -/
def mirabolicUnipotent (n : ℕ) : Subgroup (mirabolicSubgroup K n) where
  carrier := {g | ∀ (i : Fin (n + 1)) (j : Fin n),
    g.val.val i j.castSucc = if i = j.castSucc then 1 else 0}
  mul_mem' {a b} ha hb i j := by
    change (a.val * b.val : GL (Fin (n + 1)) K).val i j.castSucc = _
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single j.castSucc]
    · rw [hb j.castSucc j, ite_eq_left rfl, mul_one, ha i j]
    · intro k _ hk
      rw [hb k j, ite_eq_right hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  one_mem' i j := by
    change (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j.castSucc = _
    simp [Matrix.one_apply]
  inv_mem' {a} ha i j := by
    have hmul : (a.val * a⁻¹.val : GL (Fin (n + 1)) K).val i j.castSucc =
        if i = j.castSucc then 1 else 0 := by
      have : a.val * a⁻¹.val = 1 := mul_inv_cancel a.val
      rw [this]
      simp [Matrix.one_apply]
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc] at hmul
    have hlast : a⁻¹.val.val (Fin.last n) j.castSucc = 0 := by
      simpa [Fin.castSucc_ne_last] using a⁻¹.property j.castSucc
    rw [hlast, mul_zero, add_zero] at hmul
    by_cases hi : i = Fin.last n
    · subst hi
      rw [hlast, ite_eq_right (Fin.castSucc_ne_last j).symm]
    · obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      rw [Finset.sum_eq_single i₀] at hmul
      · rwa [ha i₀.castSucc i₀, ite_eq_left rfl, one_mul] at hmul
      · intro l _ hl
        rw [ha i₀.castSucc l, ite_eq_right (by simpa [Fin.castSucc_inj] using hl.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Underlying matrix of the block-diagonal embedding `GL_n(K) → P_{n+1}`, sending `A` to
`diag(A, 1)`. -/
def glToMirabolicMatrix (n : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j ↦
    if hi : i = Fin.last n then if j = Fin.last n then 1 else 0
    else if hj : j = Fin.last n then 0
    else A (i.castPred hi) (j.castPred hj)

/-- The block-diagonal embedding `GL_n(K) →ₜ* P_{n+1}`, sending `g` to `diag(g, 1)`. -/
def glToMirabolic [TopologicalSpace K] (n : ℕ) : GL (Fin n) K →ₜ* mirabolicSubgroup K n where
  toFun g :=
    ⟨{ val := glToMirabolicMatrix K n g.val
       inv := glToMirabolicMatrix K n g⁻¹.val
       val_inv := by
          ext i j
          simp only [glToMirabolicMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
          rw [Fin.sum_univ_castSucc]
          by_cases hi : i = Fin.last n
          · subst hi
            by_cases hj : j = Fin.last n
            · subst hj; simp [Fin.castSucc_ne_last]
            · simp [hj, Ne.symm hj, Fin.castSucc_ne_last]
          · by_cases hj : j = Fin.last n
            · subst hj; simp [hi, Fin.castSucc_ne_last]
            · simp only [hi, hj, ↓reduceDIte, Fin.castSucc_ne_last]
              have h := congr_fun (congr_fun g.val_inv (i.castPred hi)) (j.castPred hj)
              simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castPred_inj] using h
       inv_val := by
          ext i j
          simp only [glToMirabolicMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
          rw [Fin.sum_univ_castSucc]
          by_cases hi : i = Fin.last n
          · subst hi
            by_cases hj : j = Fin.last n
            · subst hj; simp [Fin.castSucc_ne_last]
            · simp [hj, Ne.symm hj, Fin.castSucc_ne_last]
          · by_cases hj : j = Fin.last n
            · subst hj; simp [hi, Fin.castSucc_ne_last]
            · simp only [hi, hj, ↓reduceDIte, Fin.castSucc_ne_last]
              have h := congr_fun (congr_fun g.inv_val (i.castPred hi)) (j.castPred hj)
              simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castPred_inj] using h },
     fun j ↦ by simp [glToMirabolicMatrix]⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext; ext i j
    change glToMirabolicMatrix K n 1 i j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j
    simp only [glToMirabolicMatrix, Matrix.of_apply, Matrix.one_apply]
    by_cases hi : i = Fin.last n
    · subst hi; simp [eq_comm]
    · by_cases hj : j = Fin.last n
      · subst hj; simp [hi]
      · simp [hi, hj, Fin.castPred_inj]
  map_mul' a b := by
    apply Subtype.ext; apply Units.ext; ext i j
    change glToMirabolicMatrix K n (a * b).val i j =
      (glToMirabolicMatrix K n a.val * glToMirabolicMatrix K n b.val) i j
    simp only [glToMirabolicMatrix, Units.val_mul, Matrix.mul_apply, Matrix.of_apply]
    rw [Fin.sum_univ_castSucc]
    by_cases hi : i = Fin.last n
    · subst hi
      by_cases hj : j = Fin.last n
      · subst hj; simp [Fin.castSucc_ne_last]
      · simp [hj, Fin.castSucc_ne_last]
    · by_cases hj : j = Fin.last n
      · subst hj; simp [hi, Fin.castSucc_ne_last]
      · simp [hi, hj, Fin.castSucc_ne_last]
  continuous_toFun := by
    rw [continuous_induced_rng, Units.continuous_iff]
    constructor
    · refine continuous_matrix fun i j ↦ ?_
      change Continuous fun g : GL (Fin n) K ↦ glToMirabolicMatrix K n g.val i j
      simp only [glToMirabolicMatrix, Matrix.of_apply]
      by_cases hi : i = Fin.last n
      · simp only [hi, ↓reduceDIte]; exact continuous_const
      · by_cases hj : j = Fin.last n
        · simp only [hi, hj, ↓reduceDIte]; exact continuous_const
        · simp only [hi, hj, ↓reduceDIte]
          exact Units.continuous_val.matrix_elem (i.castPred hi) (j.castPred hj)
    · refine continuous_matrix fun i j ↦ ?_
      change Continuous fun g : GL (Fin n) K ↦ glToMirabolicMatrix K n g⁻¹.val i j
      simp only [glToMirabolicMatrix, Matrix.of_apply]
      by_cases hi : i = Fin.last n
      · simp only [hi, ↓reduceDIte]; exact continuous_const
      · by_cases hj : j = Fin.last n
        · simp only [hi, hj, ↓reduceDIte]; exact continuous_const
        · simp only [hi, hj, ↓reduceDIte]
          exact Units.continuous_coe_inv.matrix_elem (i.castPred hi) (j.castPred hj)

@[simp]
theorem glToMirabolic_val_val [TopologicalSpace K] (n : ℕ) (g : GL (Fin n) K) :
    (glToMirabolic K n g).val.val = glToMirabolicMatrix K n g.val :=
  rfl

@[simp]
theorem glToMirabolic_inv_val_val [TopologicalSpace K] (n : ℕ) (g : GL (Fin n) K) :
    (glToMirabolic K n g)⁻¹.val.val = glToMirabolicMatrix K n g⁻¹.val :=
  rfl

/-- `glToMirabolic` normalizes `mirabolicUnipotent`. -/
theorem glToMirabolic_normalizes_unipotent [TopologicalSpace K] (n : ℕ) (g : GL (Fin n) K)
    (u : mirabolicSubgroup K n) (hu : u ∈ mirabolicUnipotent K n) :
    glToMirabolic K n g * u * (glToMirabolic K n g)⁻¹ ∈ mirabolicUnipotent K n := by
  change ∀ (i : Fin (n + 1)) (j : Fin n),
    ((glToMirabolic K n g).val * u.val * (glToMirabolic K n g)⁻¹.val).val i j.castSucc =
      if i = j.castSucc then 1 else 0
  intro i j
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have h0 : (glToMirabolic K n g)⁻¹.val.val (Fin.last n) j.castSucc = 0 := by
    simpa [Fin.castSucc_ne_last] using (glToMirabolic K n g)⁻¹.property j.castSucc
  rw [h0, mul_zero, add_zero]
  have h2 : ∀ l : Fin n,
      ((glToMirabolic K n g).val.val * u.val.val) i l.castSucc =
      (glToMirabolic K n g).val.val i l.castSucc := by
    intro l
    rw [Matrix.mul_apply, Finset.sum_eq_single l.castSucc]
    · rw [hu l.castSucc l, ite_eq_left rfl, mul_one]
    · intro r _ hr
      rw [hu r l, ite_eq_right hr, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h2]
  have hmul : ((glToMirabolic K n g).val * (glToMirabolic K n g)⁻¹.val).val i j.castSucc =
      if i = j.castSucc then 1 else 0 := by
    have : (glToMirabolic K n g).val * (glToMirabolic K n g)⁻¹.val = 1 :=
      mul_inv_cancel (glToMirabolic K n g).val
    rw [this]
    simp [Matrix.one_apply]
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, h0, mul_zero, add_zero] at hmul
  exact hmul

/-- The embedding `P_{n+1} →ₜ* P_{n+2}` via `p ↦ diag(p, 1)`. -/
def mirabolicToMirabolic [TopologicalSpace K] (n : ℕ) :
    mirabolicSubgroup K n →ₜ* mirabolicSubgroup K (n + 1) :=
  (glToMirabolic K (n + 1)).comp
    ⟨(mirabolicSubgroup K n).subtype, continuous_subtypeVal⟩

/-- `mirabolicToMirabolic` normalizes `mirabolicUnipotent`. -/
theorem mirabolicToMirabolic_normalizes_unipotent [TopologicalSpace K] (n : ℕ)
    (p : mirabolicSubgroup K n) (u : mirabolicSubgroup K (n + 1))
    (hu : u ∈ mirabolicUnipotent K (n + 1)) :
    mirabolicToMirabolic K n p * u * (mirabolicToMirabolic K n p)⁻¹ ∈
      mirabolicUnipotent K (n + 1) :=
  glToMirabolic_normalizes_unipotent K (n + 1) p.1 u hu

/-- The standard generic character `θ_{n+2}` of `V_{n+2}` attached to `ψ : AddChar K ℂˣ`, sending
`u ∈ V_{n+2}` to `ψ(u_{n, n+1})`. -/
def mirabolicChar (ψ : AddChar K ℂˣ) (n : ℕ) : mirabolicUnipotent K (n + 1) →* ℂˣ where
  toFun u := ψ (u.val.val.val (Fin.last n).castSucc (Fin.last (n + 1)))
  map_one' := by
    change ψ ((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (Fin.last n).castSucc (Fin.last (n + 1))) = 1
    rw [Matrix.one_apply_ne (Fin.castSucc_ne_last _), AddChar.map_zero_eq_one]
  map_mul' a b := by
    change ψ ((a.val.val.val * b.val.val.val) (Fin.last n).castSucc (Fin.last (n + 1))) = _
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hsum : ∑ l : Fin (n + 1), a.val.val.val (Fin.last n).castSucc l.castSucc *
        b.val.val.val l.castSucc (Fin.last (n + 1)) =
        b.val.val.val (Fin.last n).castSucc (Fin.last (n + 1)) := by
      rw [Finset.sum_eq_single (Fin.last n)]
      · rw [a.2 (Fin.last n).castSucc (Fin.last n), ite_eq_left rfl, one_mul]
      · intro l _ hl
        rw [a.2 (Fin.last n).castSucc l,
          ite_eq_right (by simpa [Fin.castSucc_inj] using hl.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlast : b.val.val.val (Fin.last (n + 1)) (Fin.last (n + 1)) = 1 := by
      simpa using b.1.2 (Fin.last (n + 1))
    rw [hsum, hlast, mul_one, add_comm, AddChar.map_add_eq_mul]

/-- `mirabolicToMirabolic K n` fixes the generic character `mirabolicChar K ψ n`. -/
theorem mirabolicToMirabolic_fixes_char [TopologicalSpace K] (ψ : AddChar K ℂˣ) (n : ℕ)
    (p : mirabolicSubgroup K n) (u : mirabolicUnipotent K (n + 1)) :
    mirabolicChar K ψ n
      ⟨mirabolicToMirabolic K n p * u.1 * (mirabolicToMirabolic K n p)⁻¹,
        mirabolicToMirabolic_normalizes_unipotent K n p u.1 u.2⟩ =
      mirabolicChar K ψ n u := by
  change ψ (((mirabolicToMirabolic K n p).val * u.val.val *
    (mirabolicToMirabolic K n p)⁻¹.val).val (Fin.last n).castSucc (Fin.last (n + 1))) =
    ψ (u.val.val.val (Fin.last n).castSucc (Fin.last (n + 1)))
  congr 1
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hcol : ∀ l : Fin (n + 1),
      (mirabolicToMirabolic K n p)⁻¹.val.val l.castSucc (Fin.last (n + 1)) = 0 := by
    intro l
    change (glToMirabolic K (n + 1) p.1)⁻¹.val.val l.castSucc (Fin.last (n + 1)) = 0
    rw [glToMirabolic_inv_val_val]
    simp [glToMirabolicMatrix, Fin.castSucc_ne_last]
  have hlast_inv :
      (mirabolicToMirabolic K n p)⁻¹.val.val (Fin.last (n + 1)) (Fin.last (n + 1)) = 1 := by
    simpa using (mirabolicToMirabolic K n p)⁻¹.property (Fin.last (n + 1))
  simp_rw [hcol, mul_zero, Finset.sum_const_zero, zero_add, hlast_inv, mul_one]
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hlast_p : (mirabolicToMirabolic K n p).val.val
      (Fin.last n).castSucc (Fin.last (n + 1)) = 0 := by
    change (glToMirabolic K (n + 1) p.1).val.val (Fin.last n).castSucc (Fin.last (n + 1)) = 0
    rw [glToMirabolic_val_val]
    simp [glToMirabolicMatrix, Fin.castSucc_ne_last]
  rw [hlast_p, zero_mul, add_zero]
  rw [Finset.sum_eq_single (Fin.last n)]
  · have h1 : (mirabolicToMirabolic K n p).val.val
        (Fin.last n).castSucc (Fin.last n).castSucc = 1 := by
      change (glToMirabolic K (n + 1) p.1).val.val
        (Fin.last n).castSucc (Fin.last n).castSucc = 1
      rw [glToMirabolic_val_val]
      simp only [glToMirabolicMatrix, Matrix.of_apply, Fin.castSucc_ne_last, ↓reduceDIte,
        Fin.castPred_castSucc]
      simpa using p.2 (Fin.last n)
    rw [h1, one_mul]
  · intro l _ hl
    have h0 : (mirabolicToMirabolic K n p).val.val
        (Fin.last n).castSucc l.castSucc = 0 := by
      change (glToMirabolic K (n + 1) p.1).val.val (Fin.last n).castSucc l.castSucc = 0
      rw [glToMirabolic_val_val]
      simp only [glToMirabolicMatrix, Matrix.of_apply, Fin.castSucc_ne_last, ↓reduceDIte,
        Fin.castPred_castSucc]
      simpa [hl] using p.2 l
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

section Functors

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The **Bernstein–Zelevinsky functor `Ψ⁻`**:
`SmoothRep ℂ P_{n+1} ⥤ SmoothRep ℂ GL_n(K)`, taking `V_{n+1}`-coinvariants twisted by
`|det|_K^{-1/2}` ([BZ77, §3.2]). -/
noncomputable def bzPsiMinus (n : ℕ) :
    SmoothRep.{w} ℂ (mirabolicSubgroup K n) ⥤ SmoothRep.{w} ℂ (GL (Fin n) K) :=
  twistedCoinvariantsFunctor (mirabolicUnipotent K n) 1 (glToMirabolic K n)
    (glToMirabolic_normalizes_unipotent K n) (fun _ _ ↦ rfl) ⋙
  SmoothRep.twist (detAbsPowChar K n (-1 / 2 : ℝ)) (isSmoothCharacter_detAbsPowChar K n _)

/-- The **Bernstein–Zelevinsky functor `Φ⁻`**:
`SmoothRep ℂ P_{n+2} ⥤ SmoothRep ℂ P_{n+1}`, taking `(V_{n+2}, θ_{n+2})`-twisted coinvariants
twisted by `|det|_K^{-1/2}` ([BZ77, §3.2]). -/
noncomputable def bzPhiMinus (ψ : AddChar K ℂˣ) (n : ℕ) :
    SmoothRep.{w} ℂ (mirabolicSubgroup K (n + 1)) ⥤ SmoothRep.{w} ℂ (mirabolicSubgroup K n) :=
  twistedCoinvariantsFunctor (mirabolicUnipotent K (n + 1)) (mirabolicChar K ψ n)
    (mirabolicToMirabolic K n)
    (mirabolicToMirabolic_normalizes_unipotent K n)
    (mirabolicToMirabolic_fixes_char K ψ n) ⋙
  SmoothRep.twist
    ((detAbsPowChar K (n + 1) (-1 / 2 : ℝ)).comp (mirabolicSubgroup K n).subtype)
    ((isSmoothCharacter_detAbsPowChar K (n + 1) _).comp continuous_subtypeVal)

/-- The `k`-fold iterate `(Φ⁻)^k : SmoothRep ℂ P_{n+k+1} ⥤ SmoothRep ℂ P_{n+1}`. -/
noncomputable def bzPhiMinusIter (ψ : AddChar K ℂˣ) (n : ℕ) :
    ∀ k : ℕ, SmoothRep.{w} ℂ (mirabolicSubgroup K (n + k)) ⥤ SmoothRep.{w} ℂ (mirabolicSubgroup K n)
  | 0 => 𝟭 _
  | k + 1 => bzPhiMinus K ψ (n + k) ⋙ bzPhiMinusIter ψ n k

@[simp]
theorem bzPhiMinusIter_zero (ψ : AddChar K ℂˣ) (n : ℕ) :
    bzPhiMinusIter.{w} K ψ n 0 = 𝟭 _ :=
  rfl

@[simp]
theorem bzPhiMinusIter_succ (ψ : AddChar K ℂˣ) (n k : ℕ) :
    bzPhiMinusIter.{w} K ψ n (k + 1) =
      bzPhiMinus K ψ (n + k) ⋙ bzPhiMinusIter K ψ n k :=
  rfl

/-- The **`k`-th Bernstein–Zelevinsky derivative** `π ↦ π^{(k)}` from `GL_{m+k}(K)` to `GL_m(K)`
([BZ77, §3.5]): for `k = 0` it is the identity functor, and for `k = r + 1` it restricts to
`P_{m+r+1}`, applies `(Φ⁻)^r`, and then applies `Ψ⁻`. -/
noncomputable def bzDerivativeAdd (ψ : AddChar K ℂˣ) (m : ℕ) :
    ∀ k : ℕ, SmoothRep.{w} ℂ (GL (Fin (m + k)) K) ⥤ SmoothRep.{w} ℂ (GL (Fin m) K)
  | 0 => 𝟭 _
  | k + 1 =>
      SmoothRep.resFunctor ℂ ⟨(mirabolicSubgroup K (m + k)).subtype, continuous_subtypeVal⟩ ⋙
      bzPhiMinusIter K ψ m k ⋙
      bzPsiMinus K m

@[simp]
theorem bzDerivativeAdd_zero (ψ : AddChar K ℂˣ) (m : ℕ) :
    bzDerivativeAdd.{w} K ψ m 0 = 𝟭 _ :=
  rfl

@[simp]
theorem bzDerivativeAdd_succ (ψ : AddChar K ℂˣ) (m k : ℕ) :
    bzDerivativeAdd.{w} K ψ m (k + 1) =
      SmoothRep.resFunctor ℂ ⟨(mirabolicSubgroup K (m + k)).subtype, continuous_subtypeVal⟩ ⋙
      bzPhiMinusIter K ψ m k ⋙
      bzPsiMinus K m :=
  rfl

/-- The **`k`-th Bernstein–Zelevinsky derivative** `π ↦ π^{(k)}` from `GL_n(K)` to `GL_{n-k}(K)`
for any `k ≤ n`. -/
noncomputable def bzDerivative (ψ : AddChar K ℂˣ) (n k : ℕ) (hk : k ≤ n) :
    SmoothRep.{w} ℂ (GL (Fin n) K) ⥤ SmoothRep.{w} ℂ (GL (Fin (n - k)) K) :=
  SmoothRep.resFunctor ℂ
    (Matrix.GeneralLinearGroup.reindexContinuousMulEquiv (A := K)
      (finCongr (Nat.sub_add_cancel hk))).toContinuousMonoidHom ⋙
  bzDerivativeAdd K ψ (n - k) k

end Functors

end BernsteinZelevinsky

/-! ### Balanced unipotent subgroups and twisted Jacquet modules -/

section BalancedJacquet

variable (K : Type u) [Field K]

/-- Predicate picking out the `m` middle coordinates `{j + 1, …, j + m}` corresponding to `GL_m`
inside `Fin (m + N)` for `j : Fin N`. -/
def isMiddleIdx (m N : ℕ) (j : Fin N) (i : Fin (m + N)) : Prop :=
  j.val + 1 ≤ i.val ∧ i.val < j.val + 1 + m

instance (m N : ℕ) (j : Fin N) (i : Fin (m + N)) : Decidable (isMiddleIdx m N j i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The `N` outer coordinates `{0, …, j, j + m + 1, …, m + N - 1}` outside the `GL_m` block,
listed in increasing order. -/
def outerIdx (m N : ℕ) (j : Fin N) (r : Fin N) : Fin (m + N) :=
  if h : r.val ≤ j.val then ⟨r.val, by omega⟩ else ⟨r.val + m, by omega⟩

theorem outerIdx_strictMono (m N : ℕ) (j : Fin N) : StrictMono (outerIdx m N j) := by
  intro a b hab
  simp only [outerIdx, Fin.lt_def] at hab ⊢
  split_ifs <;> dsimp <;> omega

/-- The **balanced unipotent subgroup** `R_j ≤ GL_{m+N}(K)` for `j : Fin N`: upper-unitriangular
matrices whose `GL_m`-block is the identity and whose `(j, c)`-entries vanish for all middle
indices `c` (so `(u - 1) D` has no component along `p_j`). -/
def balancedUnipotent (m N : ℕ) (j : Fin N) : Subgroup (GL (Fin (m + N)) K) where
  carrier := {u |
    (∀ r c : Fin (m + N), c < r → u.val r c = 0) ∧
    (∀ r : Fin (m + N), u.val r r = 1) ∧
    (∀ r c : Fin (m + N), isMiddleIdx m N j r → isMiddleIdx m N j c → r ≠ c →
      u.val r c = 0) ∧
    (∀ c : Fin (m + N), isMiddleIdx m N j c →
      u.val ⟨j.val, by omega⟩ c = 0)}
  mul_mem' {u v} hu hv := by
    rcases hu with ⟨hu_lt, hu_diag, hu_mid, hu_row⟩
    rcases hv with ⟨hv_lt, hv_diag, hv_mid, hv_row⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r c hcr
      rw [Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkr : k < r
      · rw [hu_lt r k hkr, zero_mul]
      · rw [hv_lt k c (lt_of_lt_of_le hcr (le_of_not_gt hkr)), mul_zero]
    · intro r
      rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single r]
      · rw [hu_diag, hv_diag, mul_one]
      · intro k _ hkr
        rcases lt_or_gt_of_ne hkr with h | h
        · rw [hu_lt r k h, zero_mul]
        · rw [hv_lt k r h, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r c hr hc hrc
      rw [Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkr : k < r
      · rw [hu_lt r k hkr, zero_mul]
      · by_cases hck : c < k
        · rw [hv_lt k c hck, mul_zero]
        · have hk : isMiddleIdx m N j k := by
            simp only [isMiddleIdx, Fin.lt_def, not_lt] at hr hc hkr hck ⊢
            omega
          by_cases h1 : r = k
          · subst h1; rw [hv_mid r c hr hc hrc, mul_zero]
          · rw [hu_mid r k hr hk h1, zero_mul]
    · intro c hc
      rw [Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkj : k < ⟨j.val, by omega⟩
      · rw [hu_lt _ k hkj, zero_mul]
      · by_cases hck : c < k
        · rw [hv_lt k c hck, mul_zero]
        · by_cases heq : k = ⟨j.val, by omega⟩
          · rw [heq, hv_row c hc, mul_zero]
          · have hk : isMiddleIdx m N j k := by
              simp only [isMiddleIdx, Fin.lt_def, not_lt, Fin.ext_iff] at hc hkj hck heq ⊢
              omega
            rw [hu_row k hk, zero_mul]
  one_mem' := by
    refine ⟨fun r c h ↦ Matrix.one_apply_ne (ne_of_gt h), fun r ↦ Matrix.one_apply_eq r,
      fun r c _ _ h ↦ Matrix.one_apply_ne h, fun c hc ↦ Matrix.one_apply_ne ?_⟩
    intro h
    simp only [isMiddleIdx, Fin.ext_iff] at hc h
    omega
  inv_mem' {u} hu := by
    rcases hu with ⟨hu_lt, hu_diag, hu_mid, hu_row⟩
    have hmul : ∀ r c : Fin (m + N),
        ∑ k : Fin (m + N), u.val r k * (u⁻¹ : GL (Fin (m + N)) K).val k c =
          if r = c then 1 else 0 := fun r c ↦ by
      have h := congr_fun (congr_fun u.val_inv r) c
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hinv_lt : ∀ r c : Fin (m + N), c < r → (u⁻¹ : GL (Fin (m + N)) K).val r c = 0 := by
      intro r c hcr
      induction hdiff : (m + N) - r.val using Nat.strong_induction_on generalizing r with
      | _ d ih =>
        have h := hmul r c
        rw [ite_eq_right (ne_of_gt hcr)] at h
        rw [Finset.sum_eq_single r] at h
        · rwa [hu_diag r, one_mul] at h
        · intro k _ hkr
          rcases lt_or_gt_of_ne hkr with hlt | hgt
          · rw [hu_lt r k hlt, zero_mul]
          · have hk_lt : c < k := lt_trans hcr hgt
            have hd : (m + N) - k.val < d := by omega
            rw [ih _ hd k hk_lt rfl, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ _) h'
    have hinv_diag : ∀ r : Fin (m + N), (u⁻¹ : GL (Fin (m + N)) K).val r r = 1 := by
      intro r
      have h := hmul r r
      rw [ite_eq_left rfl, Finset.sum_eq_single r] at h
      · rwa [hu_diag r, one_mul] at h
      · intro k _ hkr
        rcases lt_or_gt_of_ne hkr with hlt | hgt
        · rw [hu_lt r k hlt, zero_mul]
        · rw [hinv_lt k r hgt, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hinv_mid : ∀ r c : Fin (m + N), isMiddleIdx m N j r → isMiddleIdx m N j c → r ≠ c →
        (u⁻¹ : GL (Fin (m + N)) K).val r c = 0 := by
      intro r c hr hc hrc
      rcases lt_or_gt_of_ne hrc with hlt | hgt
      · have h := hmul r c
        rw [ite_eq_right hrc, Finset.sum_eq_single r] at h
        · rwa [hu_diag r, one_mul] at h
        · intro k _ hkr
          rcases lt_or_gt_of_ne hkr with h1 | h1
          · rw [hu_lt r k h1, zero_mul]
          · by_cases hck : c < k
            · rw [hinv_lt k c hck, mul_zero]
            · have hk : isMiddleIdx m N j k := by
                simp only [isMiddleIdx, Fin.lt_def, not_lt] at hr hc h1 hck ⊢
                omega
              rw [hu_mid r k hr hk (ne_of_lt h1), zero_mul]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · exact hinv_lt r c hgt
    have hinv_row : ∀ c : Fin (m + N), isMiddleIdx m N j c →
        (u⁻¹ : GL (Fin (m + N)) K).val ⟨j.val, by omega⟩ c = 0 := by
      intro c hc
      have hne : (⟨j.val, by omega⟩ : Fin (m + N)) ≠ c := by
        intro h; simp only [isMiddleIdx, Fin.ext_iff] at hc h; omega
      have h := hmul ⟨j.val, by omega⟩ c
      rw [ite_eq_right hne, Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin (m + N))] at h
      · rwa [hu_diag _, one_mul] at h
      · intro k _ hkj
        rcases lt_or_gt_of_ne hkj with h1 | h1
        · rw [hu_lt _ k h1, zero_mul]
        · by_cases hck : c < k
          · rw [hinv_lt k c hck, mul_zero]
          · have hk : isMiddleIdx m N j k := by
              simp only [isMiddleIdx, Fin.lt_def, not_lt] at hc h1 hck ⊢
              omega
            rw [hu_row k hk, zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    exact ⟨hinv_lt, hinv_diag, hinv_mid, hinv_row⟩

/-- Every consecutive outer entry `(outerIdx t, outerIdx (t + 1))` is additive on
`balancedUnipotent K m N j`. -/
theorem balancedUnipotent_outer_mul (m N : ℕ) (j : Fin N) (t : Fin (N - 1))
    (u v : balancedUnipotent K m N j) :
    (u * v).val.val
      (outerIdx m N j ⟨t.val, by omega⟩) (outerIdx m N j ⟨t.val + 1, by omega⟩) =
    u.val.val
      (outerIdx m N j ⟨t.val, by omega⟩) (outerIdx m N j ⟨t.val + 1, by omega⟩) +
    v.val.val
      (outerIdx m N j ⟨t.val, by omega⟩) (outerIdx m N j ⟨t.val + 1, by omega⟩) := by
  set a := outerIdx m N j ⟨t.val, by omega⟩
  set b := outerIdx m N j ⟨t.val + 1, by omega⟩
  have hab : a < b := outerIdx_strictMono m N j (by simp [Fin.lt_def])
  change (u.val.val * v.val.val) a b = _
  rw [Matrix.mul_apply]
  have hzero : ∀ k ∈ Finset.univ, k ∉ ({a, b} : Finset (Fin (m + N))) →
      u.val.val a k * v.val.val k b = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    by_cases hka : k < a
    · rw [u.2.1 a k hka, zero_mul]
    · by_cases hbk : b < k
      · rw [v.2.1 k b hbk, mul_zero]
      · have hak : a < k := lt_of_le_of_ne (le_of_not_gt hka) (Ne.symm hk.1)
        have hkb : k < b := lt_of_le_of_ne (le_of_not_gt hbk) hk.2
        have htj : t.val = j.val := by
          simp only [a, b, outerIdx, Fin.lt_def] at hak hkb
          split_ifs at hak hkb <;> dsimp at hak hkb <;> omega
        have ha_eq : a = ⟨j.val, by omega⟩ := by
          ext; simp [a, outerIdx, htj]
        have hk_mid : isMiddleIdx m N j k := by
          simp only [a, b, outerIdx, Fin.lt_def, htj, le_refl, ↓reduceDIte,
            show ¬ (j.val + 1 ≤ j.val) by omega] at hak hkb
          exact ⟨by omega, by omega⟩
        rw [ha_eq, u.2.2.2.2 k hk_mid, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset _)) hzero]
  rw [Finset.sum_pair (ne_of_lt hab), u.2.2.1 a, one_mul, v.2.2.1 b, mul_one, add_comm]

/-- The **generic character** `ψ_j` of `balancedUnipotent K m N j` with arbitrary nonzero
coefficients `c : Fin (N - 1) → Kˣ`. -/
def balancedChar (ψ : AddChar K ℂˣ) (m N : ℕ) (j : Fin N) (c : Fin (N - 1) → Kˣ) :
    balancedUnipotent K m N j →* ℂˣ where
  toFun u := ψ <| ∑ t : Fin (N - 1),
    (c t : K) * u.val.val
      (outerIdx m N j ⟨t.val, by omega⟩) (outerIdx m N j ⟨t.val + 1, by omega⟩)
  map_one' := by
    have h0 : ∀ t : Fin (N - 1),
        (1 : Matrix (Fin (m + N)) (Fin (m + N)) K)
          (outerIdx m N j ⟨t.val, by omega⟩) (outerIdx m N j ⟨t.val + 1, by omega⟩) = 0 :=
      fun t ↦ Matrix.one_apply_ne (ne_of_lt (outerIdx_strictMono m N j (by simp [Fin.lt_def])))
    simp [h0]
  map_mul' u v := by
    simp only [balancedUnipotent_outer_mul, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

/-- Underlying matrix of the block-diagonal embedding `GL_m(K) → GL_{m+N}(K)` placing `A` on the
middle block `{j + 1, …, j + m}`. -/
def glBlockEmbMatrix (m N : ℕ) (j : Fin N) (A : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin (m + N)) (Fin (m + N)) K :=
  Matrix.of fun r c ↦
    if hr : isMiddleIdx m N j r then
      if hc : isMiddleIdx m N j c then
        A ⟨r.val - (j.val + 1), by simp only [isMiddleIdx] at hr; omega⟩
          ⟨c.val - (j.val + 1), by simp only [isMiddleIdx] at hc; omega⟩
      else 0
    else if r = c then 1 else 0

theorem sum_middle_dite {m N : ℕ} {j : Fin N} (f : Fin m → K) :
    (∑ k : Fin (m + N),
      if hk : isMiddleIdx m N j k then
        f ⟨k.val - (j.val + 1), by simp only [isMiddleIdx] at hk; omega⟩
      else 0) =
    ∑ l : Fin m, f l := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : ¬ isMiddleIdx 0 N j k := by simp [isMiddleIdx]
    exact dite_eq_right hk
  · have hfilter : (∑ k : Fin (m + N),
        if hk : isMiddleIdx m N j k then
          f ⟨k.val - (j.val + 1), by simp only [isMiddleIdx] at hk; omega⟩
        else 0) =
        ∑ k ∈ Finset.univ.filter (isMiddleIdx m N j),
          if hk : isMiddleIdx m N j k then
            f ⟨k.val - (j.val + 1), by simp only [isMiddleIdx] at hk; omega⟩
          else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact dite_eq_right hk
    rw [hfilter]
    refine Finset.sum_nbij'
      (fun k ↦ if hk : isMiddleIdx m N j k then
        ⟨k.val - (j.val + 1), by simp only [isMiddleIdx] at hk; omega⟩
      else ⟨0, hm⟩)
      (fun l ↦ ⟨j.val + 1 + l.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro l _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isMiddleIdx]
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [hk, ↓reduceDIte]
      simp only [isMiddleIdx] at hk
      ext; dsimp; omega
    · intro l _
      have hl : isMiddleIdx m N j ⟨j.val + 1 + l.val, by omega⟩ := by
        simp only [isMiddleIdx]; omega
      simp only [hl, ↓reduceDIte]
      ext; simp
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [hk, ↓reduceDIte]

/-- `glBlockEmbMatrix` sends the identity matrix to the identity matrix. -/
theorem glBlockEmbMatrix_one (m N : ℕ) (j : Fin N) :
    glBlockEmbMatrix K m N j 1 = 1 := by
  ext r c
  simp only [glBlockEmbMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hr : isMiddleIdx m N j r
  · by_cases hc : isMiddleIdx m N j c
    · simp only [hr, hc, ↓reduceDIte, Fin.ext_iff]
      have heq : r.val - (j.val + 1) = c.val - (j.val + 1) ↔ r.val = c.val := by
        simp only [isMiddleIdx] at hr hc; omega
      simp [heq]
    · have hne : r ≠ c := fun h ↦ hc (h ▸ hr)
      simp [hr, hc, hne]
  · simp [hr]

/-- `glBlockEmbMatrix` preserves matrix multiplication. -/
theorem glBlockEmbMatrix_mul (m N : ℕ) (j : Fin N) (A B : Matrix (Fin m) (Fin m) K) :
    glBlockEmbMatrix K m N j A * glBlockEmbMatrix K m N j B =
      glBlockEmbMatrix K m N j (A * B) := by
  ext r c
  simp only [glBlockEmbMatrix, Matrix.mul_apply, Matrix.of_apply]
  by_cases hr : isMiddleIdx m N j r
  · by_cases hc : isMiddleIdx m N j c
    · simp only [hr, hc, ↓reduceDIte]
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (sum_middle_dite K (j := j) fun l ↦
        A ⟨r.val - (j.val + 1), by simp only [isMiddleIdx] at hr; omega⟩ l *
        B l ⟨c.val - (j.val + 1), by simp only [isMiddleIdx] at hc; omega⟩)
      by_cases hk : isMiddleIdx m N j k
      · simp only [hk, ↓reduceDIte]
      · simp only [hk, ↓reduceDIte, zero_mul]
    · simp only [hr, hc, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : isMiddleIdx m N j k
      · simp only [hk, ↓reduceDIte, mul_zero]
      · simp only [hk, ↓reduceDIte, zero_mul]
  · simp only [hr, ↓reduceDIte]
    rw [Finset.sum_eq_single r]
    · simp [hr]
    · intro k _ hkr; simp [Ne.symm hkr]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- The block-diagonal embedding `GL_m(K) →ₜ* GL_{m+N}(K)` placing `g` on the middle block
`{j + 1, …, j + m}`. -/
def glBlockEmb [TopologicalSpace K] (m N : ℕ) (j : Fin N) :
    GL (Fin m) K →ₜ* GL (Fin (m + N)) K where
  toFun g :=
    { val := glBlockEmbMatrix K m N j g.val
      inv := glBlockEmbMatrix K m N j g⁻¹.val
      val_inv := by
        rw [glBlockEmbMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          glBlockEmbMatrix_one]
      inv_val := by
        rw [glBlockEmbMatrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          glBlockEmbMatrix_one] }
  map_one' := Units.ext (glBlockEmbMatrix_one K m N j)
  map_mul' a b := Units.ext (glBlockEmbMatrix_mul K m N j a.val b.val).symm
  continuous_toFun := by
    rw [Units.continuous_iff]
    constructor
    · refine continuous_matrix fun r c ↦ ?_
      change Continuous fun g : GL (Fin m) K ↦ glBlockEmbMatrix K m N j g.val r c
      simp only [glBlockEmbMatrix, Matrix.of_apply]
      by_cases hr : isMiddleIdx m N j r
      · by_cases hc : isMiddleIdx m N j c
        · simp only [hr, hc, ↓reduceDIte]
          exact Units.continuous_val.matrix_elem _ _
        · simp only [hr, hc, ↓reduceDIte]; exact continuous_const
      · simp only [hr, ↓reduceDIte]; exact continuous_const
    · refine continuous_matrix fun r c ↦ ?_
      change Continuous fun g : GL (Fin m) K ↦ glBlockEmbMatrix K m N j g⁻¹.val r c
      simp only [glBlockEmbMatrix, Matrix.of_apply]
      by_cases hr : isMiddleIdx m N j r
      · by_cases hc : isMiddleIdx m N j c
        · simp only [hr, hc, ↓reduceDIte]
          exact Units.continuous_coe_inv.matrix_elem _ _
        · simp only [hr, hc, ↓reduceDIte]; exact continuous_const
      · simp only [hr, ↓reduceDIte]; exact continuous_const

@[simp]
theorem glBlockEmb_val [TopologicalSpace K] (m N : ℕ) (j : Fin N) (g : GL (Fin m) K) :
    (glBlockEmb K m N j g).val = glBlockEmbMatrix K m N j g.val :=
  rfl

@[simp]
theorem glBlockEmb_inv_val [TopologicalSpace K] (m N : ℕ) (j : Fin N) (g : GL (Fin m) K) :
    ((glBlockEmb K m N j g)⁻¹ : GL (Fin (m + N)) K).val = glBlockEmbMatrix K m N j g⁻¹.val :=
  rfl

/-- `glBlockEmb K m N j` normalizes `balancedUnipotent K m N j`. -/
theorem glBlockEmb_normalizes_balancedUnipotent [TopologicalSpace K] (m N : ℕ) (j : Fin N)
    (g : GL (Fin m) K) (u : GL (Fin (m + N)) K) (hu : u ∈ balancedUnipotent K m N j) :
    glBlockEmb K m N j g * u * (glBlockEmb K m N j g)⁻¹ ∈ balancedUnipotent K m N j := by
  change (∀ r c : Fin (m + N), c < r → u.val r c = 0) ∧
    (∀ r : Fin (m + N), u.val r r = 1) ∧
    (∀ r c : Fin (m + N), isMiddleIdx m N j r → isMiddleIdx m N j c → r ≠ c → u.val r c = 0) ∧
    (∀ c : Fin (m + N), isMiddleIdx m N j c → u.val ⟨j.val, by omega⟩ c = 0) at hu
  rcases hu with ⟨hu_lt, hu_diag, hu_mid, hu_row⟩
  set h := glBlockEmb K m N j g
  have h_out_row : ∀ r k : Fin (m + N), ¬ isMiddleIdx m N j r →
      h.val r k = if r = k then 1 else 0 := fun r k hr ↦ by
    simp [h, glBlockEmbMatrix, hr]
  have hinv_out_col : ∀ k c : Fin (m + N), ¬ isMiddleIdx m N j c →
      (h⁻¹ : GL (Fin (m + N)) K).val k c = if k = c then 1 else 0 := fun k c hc ↦ by
    rw [glBlockEmb_inv_val]
    by_cases hk : isMiddleIdx m N j k
    · have hne : k ≠ c := fun heq ↦ hc (heq ▸ hk)
      simp [glBlockEmbMatrix, hk, hc, hne]
    · simp [glBlockEmbMatrix, hk]
  have h_mid_out : ∀ r k : Fin (m + N), isMiddleIdx m N j r → ¬ isMiddleIdx m N j k →
      h.val r k = 0 := fun r k hr hk ↦ by simp [h, glBlockEmbMatrix, hr, hk]
  have hinv_mid_out : ∀ k c : Fin (m + N), ¬ isMiddleIdx m N j k → isMiddleIdx m N j c →
      (h⁻¹ : GL (Fin (m + N)) K).val k c = 0 := fun k c hk hc ↦ by
    rw [glBlockEmb_inv_val]
    have hne : k ≠ c := fun heq ↦ hk (heq ▸ hc)
    simp [glBlockEmbMatrix, hk, hne]
  have h_eq_out_out : ∀ r c : Fin (m + N), ¬ isMiddleIdx m N j r → ¬ isMiddleIdx m N j c →
      (h * u * h⁻¹ : GL (Fin (m + N)) K).val r c = u.val r c := by
    intro r c hr hc
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single c]
    · rw [hinv_out_col c c hc, ite_eq_left rfl, mul_one, Matrix.mul_apply, Finset.sum_eq_single r]
      · rw [h_out_row r r hr, ite_eq_left rfl, one_mul]
      · intro k _ hkr; rw [h_out_row r k hr, ite_eq_right (Ne.symm hkr), zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro k _ hkc; rw [hinv_out_col k c hc, ite_eq_right hkc, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have h_eq_mid_mid : ∀ r c : Fin (m + N), isMiddleIdx m N j r → isMiddleIdx m N j c →
      (h * u * h⁻¹ : GL (Fin (m + N)) K).val r c = if r = c then 1 else 0 := by
    intro r c hr hc
    have hstep : ∀ k : Fin (m + N), isMiddleIdx m N j k →
        (h.val * u.val) r k = h.val r k := by
      intro k hk
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · rw [hu_diag k, mul_one]
      · intro l _ hlk
        by_cases hl : isMiddleIdx m N j l
        · rw [hu_mid l k hl hk hlk, mul_zero]
        · rw [h_mid_out r l hr hl, zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply]
    have hsum : ∑ k : Fin (m + N), (h.val * u.val) r k * (h⁻¹ : GL (Fin (m + N)) K).val k c =
        ∑ k : Fin (m + N), h.val r k * (h⁻¹ : GL (Fin (m + N)) K).val k c := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : isMiddleIdx m N j k
      · rw [hstep k hk]
      · rw [hinv_mid_out k c hk hc, mul_zero, mul_zero]
    rw [hsum]
    have h1 := congr_fun (congr_fun h.val_inv r) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r c hcr
    by_cases hr : isMiddleIdx m N j r
    · by_cases hc : isMiddleIdx m N j c
      · rw [h_eq_mid_mid r c hr hc, ite_eq_right (ne_of_gt hcr)]
      · rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single c]
        · rw [hinv_out_col c c hc, ite_eq_left rfl, mul_one, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk : isMiddleIdx m N j k
          · have hck : c < k := by
              simp only [isMiddleIdx, Fin.lt_def] at hr hc hk hcr ⊢; omega
            rw [hu_lt k c hck, mul_zero]
          · rw [h_mid_out r k hr hk, zero_mul]
        · intro k _ hkc; rw [hinv_out_col k c hc, ite_eq_right hkc, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ _) h'
    · by_cases hc : isMiddleIdx m N j c
      · rw [Units.val_mul, Units.val_mul, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : isMiddleIdx m N j k
        · rw [Matrix.mul_apply, Finset.sum_eq_single r]
          · have hkr : k < r := by
              simp only [isMiddleIdx, Fin.lt_def] at hr hc hk hcr ⊢; omega
            rw [h_out_row r r hr, ite_eq_left rfl, one_mul, hu_lt r k hkr, zero_mul]
          · intro l _ hlr; rw [h_out_row r l hr, ite_eq_right (Ne.symm hlr), zero_mul]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · rw [hinv_mid_out k c hk hc, mul_zero]
      · rw [h_eq_out_out r c hr hc, hu_lt r c hcr]
  · intro r
    by_cases hr : isMiddleIdx m N j r
    · rw [h_eq_mid_mid r r hr hr, ite_eq_left rfl]
    · rw [h_eq_out_out r r hr hr, hu_diag r]
  · intro r c hr hc hrc
    rw [h_eq_mid_mid r c hr hc, ite_eq_right hrc]
  · intro c hc
    have hj_not : ¬ isMiddleIdx m N j ⟨j.val, by omega⟩ := by simp [isMiddleIdx]
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : isMiddleIdx m N j k
    · rw [Matrix.mul_apply, Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin (m + N))]
      · rw [h_out_row _ _ hj_not, ite_eq_left rfl, one_mul, hu_row k hk, zero_mul]
      · intro l _ hlj; rw [h_out_row _ l hj_not, ite_eq_right (Ne.symm hlj), zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [hinv_mid_out k c hk hc, mul_zero]

/-- `glBlockEmb K m N j` fixes the generic character `balancedChar K ψ m N j c`. -/
theorem glBlockEmb_fixes_balancedChar [TopologicalSpace K] (ψ : AddChar K ℂˣ) (m N : ℕ) (j : Fin N)
    (c : Fin (N - 1) → Kˣ) (g : GL (Fin m) K) (u : balancedUnipotent K m N j) :
    balancedChar K ψ m N j c
      ⟨glBlockEmb K m N j g * u.1 * (glBlockEmb K m N j g)⁻¹,
        glBlockEmb_normalizes_balancedUnipotent K m N j g u.1 u.2⟩ =
      balancedChar K ψ m N j c u := by
  change ψ (∑ t : Fin (N - 1), (c t : K) *
      (glBlockEmb K m N j g * u.val * (glBlockEmb K m N j g)⁻¹).val
        (outerIdx m N j ⟨t.val, by omega⟩) (outerIdx m N j ⟨t.val + 1, by omega⟩)) =
    ψ (∑ t : Fin (N - 1), (c t : K) *
      u.val.val (outerIdx m N j ⟨t.val, by omega⟩) (outerIdx m N j ⟨t.val + 1, by omega⟩))
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  set h := glBlockEmb K m N j g
  set a := outerIdx m N j ⟨t.val, by omega⟩
  set b := outerIdx m N j ⟨t.val + 1, by omega⟩
  have ha : ¬ isMiddleIdx m N j a := by
    simp only [a, outerIdx, isMiddleIdx]; split_ifs <;> dsimp <;> omega
  have hb : ¬ isMiddleIdx m N j b := by
    simp only [b, outerIdx, isMiddleIdx]; split_ifs <;> dsimp <;> omega
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single b]
  · have hinv_bb : (h⁻¹ : GL (Fin (m + N)) K).val b b = 1 := by
      rw [glBlockEmb_inv_val]; simp [glBlockEmbMatrix, hb]
    rw [hinv_bb, mul_one, Matrix.mul_apply, Finset.sum_eq_single a]
    · have h_aa : h.val a a = 1 := by rw [glBlockEmb_val]; simp [glBlockEmbMatrix, ha]
      rw [h_aa, one_mul]
    · intro k _ hka
      have h_ak : h.val a k = 0 := by rw [glBlockEmb_val]; simp [glBlockEmbMatrix, ha, Ne.symm hka]
      rw [h_ak, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro k _ hkb
    have hinv_kb : (h⁻¹ : GL (Fin (m + N)) K).val k b = 0 := by
      rw [glBlockEmb_inv_val]
      by_cases hk : isMiddleIdx m N j k
      · simp [glBlockEmbMatrix, hk, hb]
      · simp [glBlockEmbMatrix, hk, hkb]
    rw [hinv_kb, mul_zero]
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- The **balanced twisted Jacquet functor** `M_j : SmoothRep ℂ GL_{m+N}(K) ⥤ SmoothRep ℂ GL_m(K)`,
taking `(R_j, ψ_j)`-twisted coinvariants with `GL_m(K)` acting via `glBlockEmb K m N j`, without
any modulus normalization. -/
noncomputable def balancedJacquet [TopologicalSpace K] [IsTopologicalRing K]
    (ψ : AddChar K ℂˣ) (m N : ℕ) (j : Fin N) (c : Fin (N - 1) → Kˣ) :
    SmoothRep.{w} ℂ (GL (Fin (m + N)) K) ⥤ SmoothRep.{w} ℂ (GL (Fin m) K) :=
  twistedCoinvariantsFunctor (balancedUnipotent K m N j) (balancedChar K ψ m N j c)
    (glBlockEmb K m N j)
    (glBlockEmb_normalizes_balancedUnipotent K m N j)
    (glBlockEmb_fixes_balancedChar K ψ m N j c)

/-- For `j = 0` (`0 < N`), the abelian unipotent subgroup of `GL_{m+N}(K)` consisting of matrices
that differ from the identity only in column `0`, rows `1, …, m` (the entries between `GL_m` and
the first basis vector `p_0` of `GL_N`). -/
def firstColumnUnipotent (m N : ℕ) (hN : 0 < N) : Subgroup (GL (Fin (m + N)) K) where
  carrier := {x | ∀ r c : Fin (m + N),
    ¬ (isMiddleIdx m N ⟨0, hN⟩ r ∧ c = ⟨0, by omega⟩) →
      x.val r c = if r = c then 1 else 0}
  mul_mem' {x y} hx hy r c hrc := by
    rw [Units.val_mul, Matrix.mul_apply]
    by_cases hc0 : c = ⟨0, by omega⟩
    · subst hc0
      have hr : ¬ isMiddleIdx m N ⟨0, hN⟩ r := fun h ↦ hrc ⟨h, rfl⟩
      rw [Finset.sum_eq_single r]
      · rw [hx r r (fun h ↦ hr h.1), ite_eq_left rfl, one_mul, hy r _ (fun h ↦ hr h.1)]
      · intro k _ hkr
        rw [hx r k (fun h ↦ hr h.1), ite_eq_right (Ne.symm hkr), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single c]
      · rw [hy c c (fun h ↦ hc0 h.2), ite_eq_left rfl, mul_one, hx r c (fun h ↦ hc0 h.2)]
      · intro k _ hkc
        rw [hy k c (fun h ↦ hc0 h.2), ite_eq_right hkc, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  one_mem' r c _ := Matrix.one_apply
  inv_mem' {x} hx r c hrc := by
    have hmul : ∑ k : Fin (m + N),
        x.val r k * (x⁻¹ : GL (Fin (m + N)) K).val k c = if r = c then 1 else 0 := by
      have h := congr_fun (congr_fun x.val_inv r) c
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    by_cases hr : isMiddleIdx m N ⟨0, hN⟩ r
    · have hc0 : c ≠ ⟨0, by omega⟩ := fun h ↦ hrc ⟨hr, h⟩
      have hcol0 : (x⁻¹ : GL (Fin (m + N)) K).val ⟨0, by omega⟩ c = 0 := by
        have h0 := congr_fun (congr_fun x.val_inv ⟨0, by omega⟩) c
        simp only [Matrix.mul_apply, Matrix.one_apply, ite_eq_right hc0.symm] at h0
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (m + N))] at h0
        · have hx00 : x.val ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
            simpa using hx ⟨0, by omega⟩ ⟨0, by omega⟩ (by simp [isMiddleIdx])
          rwa [hx00, one_mul] at h0
        · intro k _ hk0
          have hx0k : x.val ⟨0, by omega⟩ k = 0 := by
            simpa [Ne.symm hk0] using hx ⟨0, by omega⟩ k (by simp [isMiddleIdx])
          rw [hx0k, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_eq_single r] at hmul
      · have hxrr : x.val r r = 1 := by
          have hr0 : r ≠ ⟨0, by omega⟩ := by
            intro h; simp only [isMiddleIdx, Fin.ext_iff] at hr h; omega
          simpa using hx r r (fun h ↦ hr0 h.2)
        rwa [hxrr, one_mul] at hmul
      · intro k _ hkr
        by_cases hk0 : k = ⟨0, by omega⟩
        · subst hk0; rw [hcol0, mul_zero]
        · rw [hx r k (fun h ↦ hk0 h.2), ite_eq_right (Ne.symm hkr), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single r] at hmul
      · rw [hx r r (fun h ↦ hr h.1), ite_eq_left rfl, one_mul] at hmul
        exact hmul
      · intro k _ hkr
        rw [hx r k (fun h ↦ hr h.1), ite_eq_right (Ne.symm hkr), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- For `j = 0`, `firstColumnUnipotent K m N hN` normalizes `balancedUnipotent K m N ⟨0, hN⟩`. -/
theorem firstColumnUnipotent_normalizes_balancedUnipotent (m N : ℕ) (hN : 0 < N)
    (x : firstColumnUnipotent K m N hN) (u : GL (Fin (m + N)) K)
    (hu : u ∈ balancedUnipotent K m N ⟨0, hN⟩) :
    x.val * u * x.val⁻¹ ∈ balancedUnipotent K m N ⟨0, hN⟩ := by
  change (∀ r c : Fin (m + N), c < r → u.val r c = 0) ∧
    (∀ r : Fin (m + N), u.val r r = 1) ∧
    (∀ r c : Fin (m + N), isMiddleIdx m N ⟨0, hN⟩ r → isMiddleIdx m N ⟨0, hN⟩ c → r ≠ c →
      u.val r c = 0) ∧
    (∀ c : Fin (m + N), isMiddleIdx m N ⟨0, hN⟩ c → u.val ⟨0, by omega⟩ c = 0) at hu
  rcases hu with ⟨hu_lt, hu_diag, hu_mid, hu_row⟩
  have hx := x.2
  have hxinv : ∀ r c : Fin (m + N),
      ¬ (isMiddleIdx m N ⟨0, hN⟩ r ∧ c = ⟨0, by omega⟩) →
        (x.val⁻¹ : GL (Fin (m + N)) K).val r c = if r = c then 1 else 0 := (x⁻¹).2
  have hxu_col : ∀ r c : Fin (m + N), c.val ≤ m →
      (x.val * u * x.val⁻¹ : GL (Fin (m + N)) K).val r c = if r = c then 1 else 0 := by
    intro r c hc
    have hstep : ∀ k : Fin (m + N), k.val ≤ m →
        (x.val.val * u.val) r k = x.val.val r k := by
      intro k hk
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · rw [hu_diag k, mul_one]
      · intro l _ hlk
        by_cases hl0 : l = ⟨0, by omega⟩
        · subst hl0
          have hk_ne : k.val ≠ 0 := fun h ↦ hlk (Fin.ext h.symm)
          have hk_mid : isMiddleIdx m N ⟨0, hN⟩ k := by
            simp only [isMiddleIdx]; omega
          rw [hu_row k hk_mid, mul_zero]
        · by_cases hkl : k < l
          · rw [hu_lt l k hkl, mul_zero]
          · have hl_mid : isMiddleIdx m N ⟨0, hN⟩ l := by
              simp only [isMiddleIdx, Fin.lt_def, not_lt, Fin.ext_iff] at hl0 hkl ⊢; omega
            have hk_mid : isMiddleIdx m N ⟨0, hN⟩ k := by
              simp only [isMiddleIdx, Fin.lt_def, not_lt] at hl_mid hkl ⊢; omega
            rw [hu_mid l k hl_mid hk_mid hlk, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply]
    have hsum : ∑ k : Fin (m + N), (x.val.val * u.val) r k * (x.val⁻¹ : GL (Fin (m + N)) K).val k c =
        ∑ k : Fin (m + N), x.val.val r k * (x.val⁻¹ : GL (Fin (m + N)) K).val k c := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.val ≤ m
      · rw [hstep k hk]
      · have hk_not : ¬ isMiddleIdx m N ⟨0, hN⟩ k := by simp [isMiddleIdx]; omega
        have hkc : k ≠ c := by intro h; subst h; omega
        rw [hxinv k c (fun h ↦ hk_not h.1), ite_eq_right hkc, mul_zero, mul_zero]
    rw [hsum]
    have h1 := congr_fun (congr_fun x.val.val_inv r) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  have hxu_gt : ∀ r c : Fin (m + N), m < c.val →
      (x.val * u * x.val⁻¹ : GL (Fin (m + N)) K).val r c = (x.val.val * u.val) r c := by
    intro r c hc
    have hc0 : c ≠ ⟨0, by omega⟩ := by intro h; simp only [Fin.ext_iff] at h; omega
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single c]
    · rw [hxinv c c (fun h ↦ hc0 h.2), ite_eq_left rfl, mul_one]
    · intro k _ hkc
      rw [hxinv k c (fun h ↦ hc0 h.2), ite_eq_right hkc, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r c hcr
    by_cases hc : c.val ≤ m
    · rw [hxu_col r c hc, ite_eq_right (ne_of_gt hcr)]
    · rw [hxu_gt r c (by omega), Matrix.mul_apply]
      have hr_not : ¬ isMiddleIdx m N ⟨0, hN⟩ r := by
        simp only [isMiddleIdx, Fin.lt_def] at hcr ⊢; omega
      rw [Finset.sum_eq_single r]
      · rw [hx r r (fun h ↦ hr_not h.1), ite_eq_left rfl, one_mul, hu_lt r c hcr]
      · intro k _ hkr; rw [hx r k (fun h ↦ hr_not h.1), ite_eq_right (Ne.symm hkr), zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro r
    by_cases hr : r.val ≤ m
    · rw [hxu_col r r hr, ite_eq_left rfl]
    · rw [hxu_gt r r (by omega), Matrix.mul_apply]
      have hr_not : ¬ isMiddleIdx m N ⟨0, hN⟩ r := by simp [isMiddleIdx]; omega
      rw [Finset.sum_eq_single r]
      · rw [hx r r (fun h ↦ hr_not h.1), ite_eq_left rfl, one_mul, hu_diag r]
      · intro k _ hkr; rw [hx r k (fun h ↦ hr_not h.1), ite_eq_right (Ne.symm hkr), zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro r c _ hc hrc
    have hc' : c.val ≤ m := by simp only [isMiddleIdx] at hc; omega
    rw [hxu_col r c hc', ite_eq_right hrc]
  · intro c hc
    have hc' : c.val ≤ m := by simp only [isMiddleIdx] at hc; omega
    have hne : (⟨0, by omega⟩ : Fin (m + N)) ≠ c := by
      intro h; simp only [isMiddleIdx, Fin.ext_iff] at hc h; omega
    rw [hxu_col _ c hc', ite_eq_right hne]

/-- For `j = 0`, `firstColumnUnipotent K m N hN` fixes `balancedChar K ψ m N ⟨0, hN⟩ c`. -/
theorem firstColumnUnipotent_fixes_balancedChar (ψ : AddChar K ℂˣ) (m N : ℕ) (hN : 0 < N)
    (c : Fin (N - 1) → Kˣ) (x : firstColumnUnipotent K m N hN)
    (u : balancedUnipotent K m N ⟨0, hN⟩) :
    balancedChar K ψ m N ⟨0, hN⟩ c
      ⟨x.val * u.1 * x.val⁻¹,
        firstColumnUnipotent_normalizes_balancedUnipotent K m N hN x u.1 u.2⟩ =
      balancedChar K ψ m N ⟨0, hN⟩ c u := by
  change ψ (∑ t : Fin (N - 1), (c t : K) *
      (x.val * u.val * x.val⁻¹).val
        (outerIdx m N ⟨0, hN⟩ ⟨t.val, by omega⟩) (outerIdx m N ⟨0, hN⟩ ⟨t.val + 1, by omega⟩)) =
    ψ (∑ t : Fin (N - 1), (c t : K) *
      u.val.val
        (outerIdx m N ⟨0, hN⟩ ⟨t.val, by omega⟩) (outerIdx m N ⟨0, hN⟩ ⟨t.val + 1, by omega⟩))
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  set a := outerIdx m N ⟨0, hN⟩ ⟨t.val, by omega⟩
  set b := outerIdx m N ⟨0, hN⟩ ⟨t.val + 1, by omega⟩
  have ha : ¬ isMiddleIdx m N ⟨0, hN⟩ a := by
    simp only [a, outerIdx, isMiddleIdx]; split_ifs <;> dsimp <;> omega
  have hb0 : b ≠ ⟨0, by omega⟩ := by
    intro h
    have hv := congr_arg Fin.val h
    simp only [b, outerIdx] at hv
    split_ifs at hv
    · dsimp at hv; omega
  have hxinv : ∀ r c : Fin (m + N),
      ¬ (isMiddleIdx m N ⟨0, hN⟩ r ∧ c = ⟨0, by omega⟩) →
        (x.val⁻¹ : GL (Fin (m + N)) K).val r c = if r = c then 1 else 0 := (x⁻¹).2
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [hxinv b b (fun h ↦ hb0 h.2), ite_eq_left rfl, mul_one, Matrix.mul_apply,
      Finset.sum_eq_single a]
    · rw [x.2 a a (fun h ↦ ha h.1), ite_eq_left rfl, one_mul]
    · intro k _ hka; rw [x.2 a k (fun h ↦ ha h.1), ite_eq_right (Ne.symm hka), zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro k _ hkb; rw [hxinv k b (fun h ↦ hb0 h.2), ite_eq_right hkb, mul_zero]
  · intro h'; exact absurd (Finset.mem_univ _) h'

end BalancedJacquet

/-! ### Theorem 6.12: Balanced Jacquet modules equal twists of the highest derivative -/

section Theorem6_12

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **Theorem 6.12 (balanced Jacquet modules equal twists of the highest derivative).**
Let `π` be a smooth complex representation of `GL_{m+N}(K)` over a nonarchimedean local field `K`,
and let `ψ : AddChar K ℂˣ` be a nontrivial smooth additive character. Assume that the `s`-th
Bernstein–Zelevinsky derivative `π^{(s)}` vanishes for all `N < s ≤ m + N`. Then for every
`j : Fin N` and every generic character `ψ_j` of the balanced unipotent subgroup `R_j` (with
arbitrary nonzero coefficients `c : Fin (N - 1) → Kˣ`), the twisted coinvariants `M_j(π)` are
isomorphic as smooth representations of `GL_m(K)` to `|det|_K^{N/2 - j} ⊗ π^{(N)}`.

*Proof idea* (Jihao Liu, Theorem 6.12, v1 p. 148; cf. v3, Lemma 9.2, pp. 112–114; [BZ77]):
The diagonal torus acting trivially on `GL_m` acts transitively on the generic characters `ψ_j`, so
`M_j(π)` is independent of `c` up to isomorphism. For `j = 0`, `M_0(π)` is obtained by applying
`Φ⁻` `(N - 1)` times up to the modulus factor `|det|^{(N-1)/2}`; since `π^{(s)} = 0` for `s > N`,
we have `Φ⁻(π^{[N-1]}) = π^{[N]} = 0`, hence the unipotent radical of the mirabolic subgroup acts
trivially on `π^{[N-1]}` and `π^{(N)} = Ψ⁻(π^{[N-1]}) ≅ |det|^{-1/2} ⊗ π^{[N-1]}`, giving
`M_0(π) ≅ |det|^{N/2} ⊗ π^{(N)}`. For `j → j + 1`, the root exchange `R_j = R' ⋊ X`,
`R_{j+1} = R' ⋊ Y` with `X ≅ K^m`, `Y ≅ (K^m)∨` yields `M_j(π) ≅ |det|_K ⊗ M_{j+1}(π)` by
Fourier transform on `Y` and integration over `X` ([BZ77, Prop. 5.10, 5.14]).

*Deviations*: None; matches piece `6.12a` (v1, p. 148) for arbitrary `m, N : ℕ` and nonzero
coefficients `c : Fin (N - 1) → Kˣ`. The `j = 0` triviality of the abelian group
`firstColumnUnipotent` is stated separately in
`Functoriality.balancedJacquet_zero_trivial_firstColumn`. -/
theorem balancedJacquet_iso_bzDerivative (ψ : AddChar K ℂˣ)
    (hψ_smooth : IsOpen ({x : K | ψ x = 1} : Set K)) (hψ_ne : ψ ≠ 1)
    (m N : ℕ) (π : SmoothRep.{w} ℂ (GL (Fin (m + N)) K))
    (hvanish : ∀ (s : ℕ) (hs : s ≤ m + N), N < s →
      Subsingleton ((bzDerivative K ψ (m + N) s hs).obj π).obj)
    (j : Fin N) (c : Fin (N - 1) → Kˣ) :
    Nonempty ((balancedJacquet K ψ m N j c).obj π ≅
      (SmoothRep.twist (detAbsPowChar K m ((N : ℝ) / 2 - (j : ℝ)))
        (isSmoothCharacter_detAbsPowChar K m _)).obj
        ((bzDerivativeAdd K ψ m N).obj π)) := by
  sorry

/-- **Theorem 6.12 (trivial action of the first-column unipotent group for `j = 0`).**
Under the hypotheses of `balancedJacquet_iso_bzDerivative`, when `0 < N` (`j = 0`), the abelian
group `firstColumnUnipotent K m N hN` of entries between `GL_m` and the first basis vector of
`GL_N` acts trivially on the balanced twisted coinvariants `M_0(π)`.

*Source*: Jihao Liu, Theorem 6.12 (v1, p. 148, piece `6.12a`; cf. v3, Lemma 9.2 Step 1, p. 113;
[BZ77, Remark 3.3(b)]). -/
theorem balancedJacquet_zero_trivial_firstColumn (ψ : AddChar K ℂˣ)
    (hψ_smooth : IsOpen ({x : K | ψ x = 1} : Set K)) (hψ_ne : ψ ≠ 1)
    (m N : ℕ) (hN : 0 < N) (π : SmoothRep.{w} ℂ (GL (Fin (m + N)) K))
    (hvanish : ∀ (s : ℕ) (hs : s ≤ m + N), N < s →
      Subsingleton ((bzDerivative K ψ (m + N) s hs).obj π).obj)
    (c : Fin (N - 1) → Kˣ)
    (x : firstColumnUnipotent K m N hN)
    (v : ((twistedCoinvariantsFunctor
      (balancedUnipotent K m N ⟨0, hN⟩) (balancedChar K ψ m N ⟨0, hN⟩ c)
      ⟨(firstColumnUnipotent K m N hN).subtype, continuous_subtypeVal⟩
      (firstColumnUnipotent_normalizes_balancedUnipotent K m N hN)
      (firstColumnUnipotent_fixes_balancedChar K ψ m N hN c)).obj π).obj) :
    ((twistedCoinvariantsFunctor
      (balancedUnipotent K m N ⟨0, hN⟩) (balancedChar K ψ m N ⟨0, hN⟩ c)
      ⟨(firstColumnUnipotent K m N hN).subtype, continuous_subtypeVal⟩
      (firstColumnUnipotent_normalizes_balancedUnipotent K m N hN)
      (firstColumnUnipotent_fixes_balancedChar K ψ m N hN c)).obj π).obj.ρ x v = v := by
  sorry

end Theorem6_12

end Functoriality
