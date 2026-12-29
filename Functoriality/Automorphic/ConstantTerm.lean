/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.CompactOpenMean
public import Functoriality.Automorphic.Space
public import Functoriality.Group.ParabolicAdele
import Functoriality.FunctionField.AdeleTopology
import Functoriality.Group.ParabolicOrder
import Functoriality.Group.UnipotentCompact
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Constant terms

Let `G` be an algebraic group over the global function field `F`, and let `P` be a parabolic subgroup of `G` over `F`
with the group `N`, as in `Functoriality.Group.Parabolic`. The **constant term** of a function `φ` on `G(𝔸)` along `P`
is the function

`φ_P(g) = ∫ φ(n g) dn`

on `G(𝔸)`, where the integral is over `N(F) \ N(𝔸)` with the invariant measure of total mass one.

## The definition

Every compact subset of `N(𝔸)` lies in a compact open subgroup, so the compact open subgroups `C` of `N(𝔸)` are directed
by inclusion. `P.constantTerm φ g` is the limit of the averages of `n ↦ φ(n g)` over these subgroups, that is, the mean
value `compactOpenMean` of this function on `N(𝔸)`. Nothing is chosen here, neither a subgroup `C` nor a Haar measure
nor a fundamental domain, and `N(F)` does not occur. The definition makes sense for every function `φ`, but the value
has a meaning only if the averages converge.

They do if `φ` is invariant under left translation by `N(F)`. Then the averages over all sufficiently large `C` are
equal, because there is a `C` with `N(𝔸) = N(F) * C` (`exists_compactOpenSubgroup_forall_exists_mul_mem`), and the
constant term agrees with all usual expressions for it:

* the average of `c ↦ φ(c g)` over any compact open subgroup `C` with `N(𝔸) = N(F) * C`, for a Haar measure of `N(𝔸)`
  (`constantTerm_eq_setAverage`) or for the Haar probability measure of `C` (`constantTerm_eq_integral`);
* the finite average `[C : C']⁻¹ ∑ φ(c g)` over `c ∈ C / C'`, if `C'` is a compact open subgroup of `C` such that
  `c ↦ φ(c g)` is invariant under right translation by `C'` on `C` (`constantTerm_eq_inv_mul_finsum`); for smooth `φ`
  there is such a `C'` (`exists_compactOpenSubgroup_le_forall_apply_mul_mul`);
* the integral over the quotient of `N(𝔸)` by `N(F)` for the invariant probability measure, which exists and is unique
  (`constantTerm_eq_integral_quotient`, `existsUnique_isProbabilityMeasure_quotient`), if `φ` is continuous.

## Main results

* The constant term commutes with right translation by `G(𝔸)` and with left translation by `P(𝔸)`
  (`constantTerm_rightTranslation`, `constantTerm_comp_mul_left`). It is invariant under left translation by `N(𝔸)`, and
  by `P(F)` if `φ` is (`constantTerm_unipotentPoints_mul`, `constantTerm_rational_mul`).
* The constant term along `G` itself is `φ` (`constantTerm_top`). For `γ ∈ G(F)` the constant term along `γ P γ⁻¹` at
  `γ g` is `φ_P(g)`, if `φ` is invariant under `γ` (`constantTerm_smul_apply`).
* The constant term depends only on the group `N`, and not on the cocharacter that defines `P` (`constantTerm_congr`,
  `constantTerm_eq_of_unipotentIdeal_eq`, `constantTerm_eq_of_ideal_eq`).
* It is linear on the continuous functions that are invariant under `N(F)` (`constantTerm_add`, `constantTerm_smul`).
* **Transitivity**: if `N_P ⊆ N_Q`, then `(φ_P)_Q = φ_Q` (`constantTerm_constantTerm`). So `φ_P = 0` implies `φ_Q = 0`
  (`constantTerm_eq_zero_of_le`).
* On smooth functions the constant term is an intertwining map `C^∞(P(F) \ G(𝔸)) → C^∞(P(F) N(𝔸) \ G(𝔸))`
  (`constantTermHom`). Here `C^∞(Γ \ G(𝔸))` is `smoothFunctions Γ`, the space of the functions on `G(𝔸)` that are
  invariant under left translation by `Γ` and under right translation by some open subgroup. It contains the automorphic
  forms if `Γ = G(F)` (`automorphicForms_le_smoothFunctions`).

## References

* A. Borel, H. Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure Math. 33 (1979),
  Part 1, §§4–5.
* C. Mœglin, J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge University Press, 1995, §I.2.
-/

@[expose] public section

open MeasureTheory Representation TauCeti Topology
open scoped RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

/-! ### Smooth functions -/

section SmoothFunctions

variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] {φ : A → ℂ}

/-- A function on `A` is a smooth vector for right translation exactly when it is invariant under right translation by
some open subgroup. -/
theorem mem_smoothVectors_rightTranslation_iff : φ ∈ (rightTranslation A).smoothVectors ↔
    ∃ U : OpenSubgroup A, ∀ u ∈ U, ∀ x, φ (x * u) = φ x :=
  mem_smoothVectors_iff_exists_openSubgroup.trans <| exists_congr fun _ ↦
    ⟨fun h _ hu ↦ congrFun (mem_stabilizer.1 (h hu)), fun h u hu ↦ mem_stabilizer.2 (funext (h u hu))⟩

/-- Smooth functions are locally constant. -/
theorem isLocallyConstant_of_mem_smoothVectors (hφ : φ ∈ (rightTranslation A).smoothVectors) :
    IsLocallyConstant φ :=
  let ⟨U, hU⟩ := mem_smoothVectors_rightTranslation_iff.1 hφ
  isLocallyConstant_of_le_rightTranslationStabilizer U.isOpen fun u hu ↦ mem_rightTranslationStabilizer.2 (hU u hu)

variable (Γ : Subgroup A)

/-- The space `C^∞(Γ \ A)` of the functions on `A` that are invariant under left translation by the subgroup `Γ` and
under right translation by some open subgroup, as a representation of `A` by right translation. -/
def smoothFunctions : Subrepresentation (rightTranslation A) where
  toSubmodule :=
    { carrier := {φ | φ ∈ (rightTranslation A).smoothVectors ∧ ∀ γ ∈ Γ, ∀ x, φ (γ * x) = φ x}
      zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ ↦ rfl⟩
      add_mem' := fun h h' ↦ ⟨Submodule.add_mem _ h.1 h'.1, fun γ hγ x ↦ congrArg₂ (· + ·) (h.2 γ hγ x) (h'.2 γ hγ x)⟩
      smul_mem' := fun c _ h ↦ ⟨Submodule.smul_mem _ c h.1, fun γ hγ x ↦ congrArg (c * ·) (h.2 γ hγ x)⟩ }
  apply_mem_toSubmodule g φ h :=
    ⟨Subrepresentation.apply_mem_toSubmodule _ g h.1, fun γ hγ x ↦ by simpa [mul_assoc] using h.2 γ hγ (x * g)⟩

variable {Γ}

/-- The elements of `C^∞(Γ \ A)`. -/
theorem mem_smoothFunctions :
    φ ∈ smoothFunctions Γ ↔ φ ∈ (rightTranslation A).smoothVectors ∧ ∀ γ ∈ Γ, ∀ x, φ (γ * x) = φ x :=
  .rfl

/-- A function that is invariant under a subgroup is invariant under every smaller subgroup. -/
theorem smoothFunctions_anti {Γ' : Subgroup A} (h : Γ' ≤ Γ) : smoothFunctions Γ ≤ smoothFunctions Γ' :=
  fun _ hφ ↦ ⟨hφ.1, fun γ hγ ↦ hφ.2 γ (h hγ)⟩

/-- The functions that are invariant under two subgroups are those that are invariant under the subgroup generated by
them. -/
theorem smoothFunctions_sup (Γ Γ' : Subgroup A) :
    smoothFunctions (Γ ⊔ Γ') = smoothFunctions Γ ⊓ smoothFunctions Γ' := by
  refine le_antisymm (le_inf (smoothFunctions_anti le_sup_left) (smoothFunctions_anti le_sup_right)) ?_
  rintro φ ⟨hφ, hφ'⟩
  -- the elements that leave `φ` invariant are a subgroup
  let S : Subgroup A :=
    { carrier := {a | ∀ x, φ (a * x) = φ x}
      one_mem' := fun x ↦ by rw [one_mul]
      mul_mem' := fun {a b} ha hb x ↦ by rw [mul_assoc, ha, hb]
      inv_mem' := fun {a} ha x ↦ by rw [← ha, mul_inv_cancel_left] }
  exact ⟨hφ.1, fun γ hγ ↦ (sup_le hφ.2 hφ'.2 : Γ ⊔ Γ' ≤ S) hγ⟩

end SmoothFunctions

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-- Automorphic forms are smooth. -/
theorem IsAutomorphicForm.mem_smoothVectors {φ : Points G (Adele k F) → ℂ} (hφ : IsAutomorphicForm φ) :
    φ ∈ (rightTranslation (Points G (Adele k F))).smoothVectors :=
  let ⟨U, _, h⟩ := hφ.exists_isCompact_openSubgroup
  mem_smoothVectors_rightTranslation_iff.2 ⟨U, h⟩

variable (k G) in
/-- Automorphic forms are smooth functions on `G(F) \ G(𝔸)`. -/
theorem automorphicForms_le_smoothFunctions :
    automorphicForms k G ≤ smoothFunctions (Points.rational k G).range := by
  rintro φ (hφ : IsAutomorphicForm φ)
  refine ⟨hφ.mem_smoothVectors, ?_⟩
  rintro _ ⟨γ, rfl⟩
  exact hφ.left_invariant γ

namespace ParabolicSubgroup

variable (P Q : ParabolicSubgroup G)

/-! ### The definition -/

/-- Every compact subset of `N(𝔸)` lies in a compact open subgroup. -/
instance isLocallyElliptic_unipotentPoints_adele : IsLocallyElliptic (P.unipotentPoints (Adele k F)) :=
  ⟨fun _ hS ↦ let ⟨C, hC, hCo, h⟩ := P.exists_isCompact_isOpen_subgroup_adele hS; ⟨⟨⟨C, hCo⟩, hC⟩, h⟩⟩

/-- The **constant term** `φ_P` of a function `φ` on `G(𝔸)` along the parabolic subgroup `P`: the mean value
`φ_P(g) = ∫ φ(n g) dn` of `φ` over `N(𝔸) g`, defined as the limit of the averages of `n ↦ φ(n g)` over the compact open
subgroups of `N(𝔸)`. If `φ` is invariant under left translation by `N(F)`, it is the average over every compact open
subgroup `C` with `N(𝔸) = N(F) * C` (`constantTerm_eq_setAverage`), and for continuous `φ` it is the integral over
`N(F) \ N(𝔸)` for the invariant probability measure (`constantTerm_eq_integral_quotient`). -/
noncomputable def constantTerm (φ : Points G (Adele k F) → ℂ) (g : Points G (Adele k F)) : ℂ :=
  compactOpenMean fun n : P.unipotentPoints (Adele k F) ↦ φ (n * g)

/-- The constant term at `g` is the mean value of the function `n ↦ φ(n g)` on `N(𝔸)`. -/
theorem constantTerm_apply (φ : Points G (Adele k F) → ℂ) (g : Points G (Adele k F)) :
    P.constantTerm φ g = compactOpenMean fun n : P.unipotentPoints (Adele k F) ↦ φ (n * g) :=
  rfl

/-- The mean values over equal subgroups are equal. -/
private theorem compactOpenMean_subgroup_congr {𝒢 : Type*} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢]
    {H K : Subgroup 𝒢} [LocallyCompactSpace H] [LocallyCompactSpace K] (h : H = K) (f : 𝒢 → ℂ) :
    compactOpenMean (fun x : H ↦ f x) = compactOpenMean fun x : K ↦ f x := by
  subst h
  rfl

/-- The constant term depends only on the group `N(𝔸)`, and not on the cocharacter that defines `P`. -/
theorem constantTerm_congr (h : P.unipotentPoints (Adele k F) = Q.unipotentPoints (Adele k F))
    (φ : Points G (Adele k F) → ℂ) : P.constantTerm φ = Q.constantTerm φ :=
  funext fun g ↦ compactOpenMean_subgroup_congr h fun x ↦ φ (x * g)

variable {P Q} {φ : Points G (Adele k F) → ℂ}

/-- The constant terms along `P` and `Q` agree if the algebraic groups `N_P` and `N_Q` are the same subgroup of `G`. -/
theorem constantTerm_eq_of_unipotentIdeal_eq (h : P.unipotentIdeal = Q.unipotentIdeal) (φ : Points G (Adele k F) → ℂ) :
    P.constantTerm φ = Q.constantTerm φ :=
  P.constantTerm_congr Q (le_antisymm (unipotentPoints_le_unipotentPoints h.ge _)
    (unipotentPoints_le_unipotentPoints h.le _)) φ

/-- **The constant term depends only on the subgroup `P` of `G`**: if `P` and `Q` are the same subgroup of the smooth
group `G`, then the constant terms along `P` and `Q` agree. The hypothesis on the unipotent radicals of the Levi
quotients is the one of `unipotentIdeal_eq_of_ideal_eq`; it holds if the Levi quotients are reductive. -/
theorem constantTerm_eq_of_ideal_eq [Algebra.Smooth F G.obj]
    (hP : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal P.levi = HopfIdeal.augmentation F P.levi.obj)
    (hQ : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal Q.levi = HopfIdeal.augmentation F Q.levi.obj)
    (h : P.ideal = Q.ideal) (φ : Points G (Adele k F) → ℂ) : P.constantTerm φ = Q.constantTerm φ :=
  constantTerm_eq_of_unipotentIdeal_eq (unipotentIdeal_eq_of_ideal_eq hP hQ h) φ

/-! ### Translations -/

/-- The mean values over two subgroups that are conjugate by `a` agree up to conjugation. -/
private theorem compactOpenMean_conj {𝒢 : Type*} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢]
    {H K : Subgroup 𝒢} [LocallyCompactSpace H] [LocallyCompactSpace K] {a : 𝒢} (h : ∀ x, x ∈ H ↔ a * x * a⁻¹ ∈ K)
    (f : 𝒢 → ℂ) : compactOpenMean (fun x : H ↦ f (a * x * a⁻¹)) = compactOpenMean fun x : K ↦ f x :=
  compactOpenMean_comp_continuousMulEquiv (N := H) (N' := K)
    { toFun := fun x ↦ ⟨a * x * a⁻¹, (h x).1 x.2⟩
      invFun := fun x ↦ ⟨a⁻¹ * x * a, (h _).2 (by simp [mul_assoc])⟩
      left_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
      map_mul' := fun x y ↦ Subtype.ext (by simp [mul_assoc])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } fun x ↦ f x

variable (P φ)

/-- **The constant term commutes with right translation.** -/
theorem constantTerm_rightTranslation (h : Points G (Adele k F)) :
    P.constantTerm (rightTranslation _ h φ) = rightTranslation _ h (P.constantTerm φ) :=
  funext fun g ↦ congrArg compactOpenMean (funext fun _ ↦ congrArg φ (mul_assoc _ g h))

/-- **The constant term commutes with left translation by elements of `P(𝔸)`.** -/
theorem constantTerm_comp_mul_left {p : Points G (Adele k F)} (hp : p ∈ P.points (Adele k F))
    (g : Points G (Adele k F)) : P.constantTerm (fun x ↦ φ (p * x)) g = P.constantTerm φ (p * g) := by
  have h (x : Points G (Adele k F)) : x ∈ P.unipotentPoints (Adele k F) ↔ p * x * p⁻¹ ∈ P.unipotentPoints (Adele k F) :=
    ⟨P.conj_mem_unipotentPoints hp, fun hx ↦ by
      simpa [mul_assoc] using P.conj_mem_unipotentPoints (inv_mem hp) hx⟩
  rw [constantTerm_apply, constantTerm_apply, ← compactOpenMean_conj h fun x ↦ φ (x * (p * g))]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- **The constant term is invariant under left translation by `N(𝔸)`.** -/
theorem constantTerm_unipotentPoints_mul {n : Points G (Adele k F)} (hn : n ∈ P.unipotentPoints (Adele k F))
    (g : Points G (Adele k F)) : P.constantTerm φ (n * g) = P.constantTerm φ g :=
  (congrArg compactOpenMean (funext fun x : P.unipotentPoints (Adele k F) ↦
    congrArg φ (mul_assoc (x : Points G (Adele k F)) n g).symm)).trans
      (compactOpenMean_mul_right (fun x : P.unipotentPoints (Adele k F) ↦ φ (x * g)) ⟨n, hn⟩)

/-- The constant term along `γ P γ⁻¹` for `γ ∈ G(F)` is the constant term along `P`, up to left translation by `γ`. -/
theorem constantTerm_smul_apply_rational_mul (γ : Points G F) (g : Points G (Adele k F)) :
    (γ • P).constantTerm φ (Points.rational k G γ * g) =
      P.constantTerm (fun x ↦ φ (Points.rational k G γ * x)) g := by
  have h (x : Points G (Adele k F)) : x ∈ P.unipotentPoints (Adele k F) ↔
      Points.rational k G γ * x * (Points.rational k G γ)⁻¹ ∈ (γ • P).unipotentPoints (Adele k F) := by
    refine ((P.mem_unipotentPoints_smul_iff γ).trans (iff_of_eq (congrArg (· ∈ P.unipotentPoints (Adele k F)) ?_))).symm
    exact (by group : (Points.rational k G γ)⁻¹ * (Points.rational k G γ * x * (Points.rational k G γ)⁻¹) *
      Points.rational k G γ = x)
  rw [constantTerm_apply, constantTerm_apply, ← compactOpenMean_conj h fun x ↦ φ (x * (Points.rational k G γ * g))]
  simp only [mul_assoc, inv_mul_cancel_left]

variable {P φ}

/-- **The constant term is invariant under left translation by `P(F)`** if the function is. -/
theorem constantTerm_rational_mul (hφ : ∀ γ ∈ P.points F, ∀ x, φ (Points.rational k G γ * x) = φ x) {γ : Points G F}
    (hγ : γ ∈ P.points F) (g : Points G (Adele k F)) :
    P.constantTerm φ (Points.rational k G γ * g) = P.constantTerm φ g := by
  rw [← P.constantTerm_comp_mul_left φ (P.rational_mem_points_iff.2 hγ), funext (hφ γ hγ)]

/-- **Constant terms along conjugate parabolic subgroups**: if `φ` is invariant under left translation by `γ ∈ G(F)`,
then its constant term along `γ P γ⁻¹` at `γ g` is its constant term along `P` at `g`. -/
theorem constantTerm_smul_apply (γ : Points G F) (hφ : ∀ x, φ (Points.rational k G γ * x) = φ x)
    (g : Points G (Adele k F)) : (γ • P).constantTerm φ (Points.rational k G γ * g) = P.constantTerm φ g := by
  rw [constantTerm_smul_apply_rational_mul, funext hφ]

/-- A function that is invariant under left translation by `N(𝔸)` is its own constant term. -/
theorem constantTerm_eq_self (hφ : ∀ n ∈ P.unipotentPoints (Adele k F), ∀ x, φ (n * x) = φ x) :
    P.constantTerm φ = φ :=
  funext fun g ↦ (congrArg compactOpenMean (funext fun n : P.unipotentPoints (Adele k F) ↦ hφ n n.2 g)).trans
    (compactOpenMean_const _)

variable (φ) in
/-- **The constant term along `G` itself is the function.** -/
@[simp]
theorem constantTerm_top : (⊤ : ParabolicSubgroup G).constantTerm φ = φ := by
  refine constantTerm_eq_self fun n hn x ↦ ?_
  rw [unipotentPoints_top, Subgroup.mem_bot] at hn
  rw [hn, one_mul]

variable (P) in
/-- The constant term of a constant function. -/
@[simp]
theorem constantTerm_const (a : ℂ) : P.constantTerm (fun _ : Points G (Adele k F) ↦ a) = fun _ ↦ a :=
  constantTerm_eq_self fun _ _ _ ↦ rfl

variable (P) in
/-- The constant term of the zero function. -/
@[simp]
theorem constantTerm_zero : P.constantTerm (0 : Points G (Adele k F) → ℂ) = 0 :=
  P.constantTerm_const 0

/-- The constant term of a smooth function is smooth. -/
theorem constantTerm_mem_smoothVectors (hφ : φ ∈ (rightTranslation (Points G (Adele k F))).smoothVectors) :
    P.constantTerm φ ∈ (rightTranslation (Points G (Adele k F))).smoothVectors := by
  rw [mem_smoothVectors_iff_exists_openSubgroup] at hφ ⊢
  refine hφ.imp fun U hU u hu ↦ mem_stabilizer.2 ?_
  rw [← constantTerm_rightTranslation, mem_stabilizer.1 (hU hu)]

/-! ### The integral over `N(F) \ N(𝔸)` -/

section Integral

variable (k P) in
/-- There is a compact open subgroup `C` of `N(𝔸)` with `N(𝔸) = N(F) * C`. -/
theorem exists_compactOpenSubgroup_forall_exists_mul_mem : ∃ C : CompactOpenSubgroup (P.unipotentPoints (Adele k F)),
    ∀ n, ∃ γ : P.unipotentPoints F, P.mapUnipotentPoints (Algebra.ofId F (Adele k F)) γ * n ∈ C :=
  let ⟨C, hC, hCo, h⟩ := P.exists_isCompact_isOpen_subgroup_forall_exists_mul_mem k
  ⟨⟨⟨C, hCo⟩, hC⟩, h⟩

variable {C : CompactOpenSubgroup (P.unipotentPoints (Adele k F))}

/-- The condition `N(𝔸) = N(F) * C` in terms of the image of `N(F)` in `N(𝔸)`. -/
private theorem forall_exists_mem_range
    (hC : ∀ n, ∃ γ : P.unipotentPoints F, P.mapUnipotentPoints (Algebra.ofId F (Adele k F)) γ * n ∈ C)
    (n : P.unipotentPoints (Adele k F)) :
    ∃ γ ∈ (P.mapUnipotentPoints (Algebra.ofId F (Adele k F))).range, γ * n ∈ C :=
  let ⟨γ, hγ⟩ := hC n
  ⟨_, ⟨γ, rfl⟩, hγ⟩

/-- If `φ` is invariant under `N(F)`, then so is the function `n ↦ φ(n g)` on `N(𝔸)`. -/
private theorem forall_mem_range_apply_mul (hφ : ∀ γ ∈ P.unipotentPoints F, ∀ x, φ (Points.rational k G γ * x) = φ x)
    (g : Points G (Adele k F)) (γ : P.unipotentPoints (Adele k F))
    (hγ : γ ∈ (P.mapUnipotentPoints (Algebra.ofId F (Adele k F))).range) (n : P.unipotentPoints (Adele k F)) :
    φ ((γ * n : P.unipotentPoints (Adele k F)) * g) = φ (n * g) := by
  obtain ⟨γ, rfl⟩ := hγ
  rw [Subgroup.coe_mul, mul_assoc]
  exact hφ γ γ.2 _

variable [MeasurableSpace (P.unipotentPoints (Adele k F))] [BorelSpace (P.unipotentPoints (Adele k F))]

/-- **The constant term as an average over a compact open subgroup**: if `N(𝔸) = N(F) * C` and `φ` is invariant under
left translation by `N(F)`, then `φ_P(g) = vol(C)⁻¹ ∫_C φ(c g) dc` for every Haar measure of `N(𝔸)`. -/
theorem constantTerm_eq_setAverage (hφ : ∀ γ ∈ P.unipotentPoints F, ∀ x, φ (Points.rational k G γ * x) = φ x)
    (hC : ∀ n, ∃ γ : P.unipotentPoints F, P.mapUnipotentPoints (Algebra.ofId F (Adele k F)) γ * n ∈ C)
    (μ : Measure (P.unipotentPoints (Adele k F))) [μ.IsHaarMeasure] (g : Points G (Adele k F)) :
    P.constantTerm φ g = ⨍ c in (C : Set (P.unipotentPoints (Adele k F))), φ (c * g) ∂μ :=
  compactOpenMean_eq_setAverage μ (forall_exists_mem_range hC) (forall_mem_range_apply_mul hφ g)

/-- **The constant term as an integral over a compact open subgroup**: if `N(𝔸) = N(F) * C` and `φ` is invariant under
left translation by `N(F)`, then `φ_P(g) = ∫_C φ(c g) dc` for the Haar probability measure of `C`. -/
theorem constantTerm_eq_integral (hφ : ∀ γ ∈ P.unipotentPoints F, ∀ x, φ (Points.rational k G γ * x) = φ x)
    (hC : ∀ n, ∃ γ : P.unipotentPoints F, P.mapUnipotentPoints (Algebra.ofId F (Adele k F)) γ * n ∈ C)
    (κ : Measure C.toSubgroup) [κ.IsHaarMeasure] [IsProbabilityMeasure κ] (g : Points G (Adele k F)) :
    P.constantTerm φ g = ∫ c : C.toSubgroup, φ ((c : P.unipotentPoints (Adele k F)) * g) ∂κ :=
  compactOpenMean_eq_integral κ (forall_exists_mem_range hC) (forall_mem_range_apply_mul hφ g)

omit [MeasurableSpace (P.unipotentPoints (Adele k F))] [BorelSpace (P.unipotentPoints (Adele k F))] in
/-- **The constant term as a finite average**: let `N(𝔸) = N(F) * C`, let `φ` be invariant under left translation by
`N(F)`, and let `C'` be a compact open subgroup of `C` with `φ(x c g) = φ(x g)` for `x ∈ C` and `c ∈ C'`. Then
`φ_P(g) = [C : C']⁻¹ ∑ φ(c g)`, where `c` runs over representatives of `C / C'`. -/
theorem constantTerm_eq_inv_mul_finsum
    (hφ : ∀ γ ∈ P.unipotentPoints F, ∀ x, φ (Points.rational k G γ * x) = φ x)
    (hC : ∀ n, ∃ γ : P.unipotentPoints F, P.mapUnipotentPoints (Algebra.ofId F (Adele k F)) γ * n ∈ C)
    {C' : CompactOpenSubgroup (P.unipotentPoints (Adele k F))} (h : C' ≤ C) (g : Points G (Adele k F))
    (hC' : ∀ x ∈ C, ∀ c ∈ C', φ (x * c * g) = φ (x * g)) : P.constantTerm φ g =
      (C'.toSubgroup.relIndex C.toSubgroup : ℂ)⁻¹ *
        ∑ᶠ c : C.toSubgroup ⧸ C'.toSubgroup.subgroupOf C.toSubgroup,
          φ ((c.out : P.unipotentPoints (Adele k F)) * g) := by
  refine (compactOpenMean_eq_smul_finsum (forall_exists_mem_range hC) (forall_mem_range_apply_mul hφ g) h hC').trans ?_
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

omit [MeasurableSpace (P.unipotentPoints (Adele k F))] [BorelSpace (P.unipotentPoints (Adele k F))] in
/-- If `φ` is smooth, then there is a subgroup `C'` as in `constantTerm_eq_inv_mul_finsum`, for every `C` and `g`. -/
theorem exists_compactOpenSubgroup_le_forall_apply_mul_mul
    (hφ : φ ∈ (rightTranslation (Points G (Adele k F))).smoothVectors)
    (C : CompactOpenSubgroup (P.unipotentPoints (Adele k F))) (g : Points G (Adele k F)) :
    ∃ C' ≤ C, ∀ x : P.unipotentPoints (Adele k F), ∀ c ∈ C', φ (x * c * g) = φ (x * g) := by
  obtain ⟨U, hU⟩ := mem_smoothVectors_rightTranslation_iff.1 hφ
  -- `C'` consists of the elements `c` of `C` for which `g⁻¹ c g` lies in `U`
  let f : C.toSubgroup →* Points G (Adele k F) :=
    (MulAut.conj g⁻¹).toMonoidHom.comp ((P.unipotentPoints (Adele k F)).subtype.comp C.toSubgroup.subtype)
  have hf : Continuous f := by
    change Continuous fun c : C.toSubgroup ↦ g⁻¹ * ((c : P.unipotentPoints (Adele k F)) : Points G (Adele k F)) * g⁻¹⁻¹
    fun_prop
  refine ⟨C.mapOpenSubgroup (U.comap f hf), C.mapOpenSubgroup_le _, fun x c hc ↦ ?_⟩
  obtain ⟨hcC, hc⟩ := C.mem_mapOpenSubgroup_iff.1 hc
  have hc' : g⁻¹ * c * g ∈ U := by simpa [f] using hc
  simpa [mul_assoc] using hU _ hc' (x * g)

variable [MeasurableSpace (P.unipotentPoints (Adele k F) ⧸ (P.mapUnipotentPoints (Algebra.ofId F (Adele k F))).range)]
  [BorelSpace (P.unipotentPoints (Adele k F) ⧸ (P.mapUnipotentPoints (Algebra.ofId F (Adele k F))).range)]

omit [MeasurableSpace (P.unipotentPoints (Adele k F))] [BorelSpace (P.unipotentPoints (Adele k F))] in
variable (k P) in
/-- **The invariant probability measure on `N(F) \ N(𝔸)`** exists and is unique. As in Mathlib, the quotient is the
space of the cosets `n N(F)` with the left action of `N(𝔸)`. -/
theorem existsUnique_isProbabilityMeasure_quotient : ∃! ν : Measure (P.unipotentPoints (Adele k F) ⧸
    (P.mapUnipotentPoints (Algebra.ofId F (Adele k F))).range),
      IsProbabilityMeasure ν ∧ SMulInvariantMeasure (P.unipotentPoints (Adele k F)) _ ν :=
  let ⟨_, hC⟩ := P.exists_compactOpenSubgroup_forall_exists_mul_mem k
  existsUnique_isProbabilityMeasure_smulInvariantMeasure (forall_exists_mem_range hC)

omit [MeasurableSpace (P.unipotentPoints (Adele k F))] [BorelSpace (P.unipotentPoints (Adele k F))] in
/-- **The constant term is the integral over `N(F) \ N(𝔸)`** for the invariant probability measure: if `φ` is continuous
and invariant under left translation by `N(F)`, then `φ_P(g) = ∫ φ(n g) dn`. As in Mathlib, the quotient is the space of
the cosets `n N(F)`; the coset of `n` corresponds to the point `N(F) n⁻¹` of `N(F) \ N(𝔸)`. -/
theorem constantTerm_eq_integral_quotient (hφ : ∀ γ ∈ P.unipotentPoints F, ∀ x, φ (Points.rational k G γ * x) = φ x)
    (hφc : Continuous φ) (ν : Measure (P.unipotentPoints (Adele k F) ⧸
      (P.mapUnipotentPoints (Algebra.ofId F (Adele k F))).range)) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure (P.unipotentPoints (Adele k F)) _ ν] (g : Points G (Adele k F)) :
    P.constantTerm φ g = ∫ n, φ ((n.out⁻¹ : P.unipotentPoints (Adele k F)) * g) ∂ν :=
  let ⟨_, hC⟩ := P.exists_compactOpenSubgroup_forall_exists_mul_mem k
  compactOpenMean_eq_integral_quotient (forall_exists_mem_range hC) ν
    (f := fun n : P.unipotentPoints (Adele k F) ↦ φ (n * g)) (by fun_prop) (forall_mem_range_apply_mul hφ g)

end Integral

/-! ### Linearity -/

/-- The constant term is additive on continuous functions that are invariant under `N(F)`. -/
theorem constantTerm_add {ψ : Points G (Adele k F) → ℂ}
    (hφ : ∀ γ ∈ P.unipotentPoints F, ∀ x, φ (Points.rational k G γ * x) = φ x)
    (hψ : ∀ γ ∈ P.unipotentPoints F, ∀ x, ψ (Points.rational k G γ * x) = ψ x) (hφc : Continuous φ)
    (hψc : Continuous ψ) : P.constantTerm (φ + ψ) = P.constantTerm φ + P.constantTerm ψ :=
  let ⟨_, hC⟩ := P.exists_compactOpenSubgroup_forall_exists_mul_mem k
  funext fun g ↦ compactOpenMean_add (forall_exists_mem_range hC) (forall_mem_range_apply_mul hφ g)
    (forall_mem_range_apply_mul hψ g) (by fun_prop) (by fun_prop)

/-- The constant term is compatible with scalars. -/
theorem constantTerm_smul (hφ : ∀ γ ∈ P.unipotentPoints F, ∀ x, φ (Points.rational k G γ * x) = φ x) (a : ℂ) :
    P.constantTerm (a • φ) = a • P.constantTerm φ :=
  let ⟨_, hC⟩ := P.exists_compactOpenSubgroup_forall_exists_mul_mem k
  funext fun g ↦ compactOpenMean_smul (forall_exists_mem_range hC) (forall_mem_range_apply_mul hφ g) a

/-! ### Transitivity -/

/-- **Transitivity of constant terms**: if `N_P(𝔸)` is contained in `N_Q(𝔸)`, then the constant term along `Q` of the
constant term along `P` is the constant term along `Q`. -/
theorem constantTerm_constantTerm (h : P.unipotentPoints (Adele k F) ≤ Q.unipotentPoints (Adele k F))
    (hφ : ∀ γ ∈ P.unipotentPoints F, ∀ x, φ (Points.rational k G γ * x) = φ x) (hφc : Continuous φ) :
    Q.constantTerm (P.constantTerm φ) = Q.constantTerm φ := by
  obtain ⟨C, hC⟩ := P.exists_compactOpenSubgroup_forall_exists_mul_mem k
  funext g
  refine Eq.trans ?_ (compactOpenMean_compactOpenMean (ι := Subgroup.inclusion h) (continuous_inclusion h)
    (forall_exists_mem_range hC) (f := fun n : Q.unipotentPoints (Adele k F) ↦ φ (n * g)) (by fun_prop) ?_)
  · exact congrArg compactOpenMean (funext fun x ↦ congrArg compactOpenMean (funext fun y ↦
      congrArg φ (mul_assoc (y : Points G (Adele k F)) x g).symm))
  · rintro _ ⟨γ, rfl⟩ n
    exact (congrArg φ (mul_assoc (Points.rational k G γ) n g)).trans (hφ γ γ.2 _)

/-- If `N_P(𝔸)` is contained in `N_Q(𝔸)`, then the constant term along `P` does not change the constant term along
`Q`. -/
theorem constantTerm_constantTerm_of_ge (h : P.unipotentPoints (Adele k F) ≤ Q.unipotentPoints (Adele k F)) :
    P.constantTerm (Q.constantTerm φ) = Q.constantTerm φ :=
  constantTerm_eq_self fun _ hn ↦ Q.constantTerm_unipotentPoints_mul φ (h hn)

/-- If `N_P(𝔸)` is contained in `N_Q(𝔸)` and the constant term along `P` vanishes, then so does the constant term along
`Q`. This is the reason why cusp forms can be tested on a smaller set of parabolic subgroups, see
`isCuspForm_iff_forall_mem`. -/
theorem constantTerm_eq_zero_of_le (h : P.unipotentPoints (Adele k F) ≤ Q.unipotentPoints (Adele k F))
    (hφ : ∀ γ ∈ P.unipotentPoints F, ∀ x, φ (Points.rational k G γ * x) = φ x) (hφc : Continuous φ)
    (h0 : P.constantTerm φ = 0) : Q.constantTerm φ = 0 := by
  rw [← constantTerm_constantTerm h hφ hφc, h0, constantTerm_zero]

/-! ### The constant term as an intertwining map -/

/-- The constant term of a smooth function on `P(F) \ G(𝔸)` is a smooth function on `P(F) N(𝔸) \ G(𝔸)`. -/
theorem constantTerm_mem_smoothFunctions (hφ : φ ∈ smoothFunctions ((P.points F).map (Points.rational k G))) :
    P.constantTerm φ ∈
      smoothFunctions ((P.points F).map (Points.rational k G) ⊔ P.unipotentPoints (Adele k F)) := by
  rw [smoothFunctions_sup]
  refine ⟨⟨constantTerm_mem_smoothVectors hφ.1, ?_⟩,
    ⟨constantTerm_mem_smoothVectors hφ.1, fun n hn ↦ P.constantTerm_unipotentPoints_mul φ hn⟩⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact constantTerm_rational_mul (fun γ hγ ↦ hφ.2 _ ⟨γ, hγ, rfl⟩) hγ

variable (k P) in
/-- **The constant term as an intertwining map** `C^∞(P(F) \ G(𝔸)) → C^∞(P(F) N(𝔸) \ G(𝔸))` of representations of
`G(𝔸)` by right translation. -/
noncomputable def constantTermHom :
    (smoothFunctions ((P.points F).map (Points.rational k G))).toRepresentation.IntertwiningMap
      (smoothFunctions ((P.points F).map (Points.rational k G) ⊔ P.unipotentPoints (Adele k F))).toRepresentation where
  toFun φ := ⟨P.constantTerm φ, constantTerm_mem_smoothFunctions φ.2⟩
  map_add' φ ψ := Subtype.ext <| constantTerm_add
    (fun γ hγ ↦ φ.2.2 _ ⟨γ, P.unipotentPoints_le_points F hγ, rfl⟩)
    (fun γ hγ ↦ ψ.2.2 _ ⟨γ, P.unipotentPoints_le_points F hγ, rfl⟩)
    (isLocallyConstant_of_mem_smoothVectors φ.2.1).continuous (isLocallyConstant_of_mem_smoothVectors ψ.2.1).continuous
  map_smul' a φ := Subtype.ext <| constantTerm_smul (fun γ hγ ↦ φ.2.2 _ ⟨γ, P.unipotentPoints_le_points F hγ, rfl⟩) a
  isIntertwining' g := LinearMap.ext fun φ ↦ Subtype.ext (P.constantTerm_rightTranslation φ.1 g)

/-- The values of the intertwining map are the constant terms. -/
@[simp]
theorem coe_constantTermHom_apply (φ : (smoothFunctions ((P.points F).map (Points.rational k G))).toSubmodule) :
    (P.constantTermHom k φ : Points G (Adele k F) → ℂ) = P.constantTerm φ :=
  rfl

end ParabolicSubgroup

end Functoriality
