/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Idele
public import Functoriality.Weil.FiniteCharacter
public import Functoriality.Weil.Unramified
public import Mathlib.NumberTheory.Padics.Complex
import Functoriality.ClassField.ReciprocityMap
import Functoriality.Weil.OpenSubgroup
import TauCeti.Analysis.Normed.Field.RootsOfUnity
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField
import TauCeti.NumberTheory.LocalField.UnitFiltration.ProP
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.NumberTheory.Padics.SmallHom
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Characters of Weil groups are finite on the geometric part

Let `U` be an open curve over a finite field `k`, with the function field `F` and the closed points outside `S`, and let
`ℓ` be a prime number that is invertible in `k`. This file proves (`finiteGeometricCharacters_weilGroupOutside`): a
continuous character with values in `ℚ̄_ℓˣ` of an open subgroup of finite index of the Weil group of `U` has only
finitely many values on the elements of degree zero. This is the input from class field theory for the results on the
monodromy groups of parameters, for example in `Functoriality.Dual.Parameter.GeometricMonodromy`.

* `Idele.isOpen_ker_of_padicAlgCl`, `WeilGroup.isOpen_ker_of_padicAlgCl`: a continuous character with values in `ℚ̄_ℓˣ`
  of the group of ideles of `F`, or of the Weil group of `F`, has an open kernel.
* `finiteGeometricCharacters_weilGroup`: the main result for the Weil group of `F` instead of the one of `U`.

*Proof.* The Weil group of `U` is a quotient of the Weil group of `F`, and an open subgroup of finite index of the
latter is the Weil group of a finite extension of `F` (`WeilGroup.exists_range_extend_eq`). So it is enough to treat a
continuous character of the Weil group of a function field. The elements of degree zero form a compact group, so it is
enough to show that the kernel of the character is open. By class field theory the abelianized Weil group is a quotient
of the group of ideles, and the reciprocity map is open. So it is enough to show that a continuous character `χ` of the
ideles has an open kernel.

Let `p` be the characteristic of `k`. Since `ℓ ≠ p`, the group `ℚ̄_ℓˣ` has an open subgroup `V` that contains no element
of finite order except `1`, and no `y ≠ 1` such that `y ^ p ^ n` tends to `1`. Let `x` be a unit of the ring of integers
`𝒪_v` of the completion at a place `v`. Some power `x ^ m` with `m ≠ 0` is a principal unit, so `(x ^ m) ^ p ^ n` tends
to `1`. If `χ x` lies in `V`, then it follows that `χ x ^ m = 1`, and therefore `χ x = 1`. The preimage of `V` is open,
so it contains `𝒪_vˣ` for almost all `v`. Hence the kernel of `χ` contains `𝒪_vˣ` for almost all `v`, and an open
subgroup of `𝒪_vˣ` for the other `v`. It is closed, so it contains the product of these groups, which is open in the
ideles.

*The set `S`* is arbitrary, also infinite or empty. For `S = Set.univ` the group `WeilGroupOutside S` is the Weil group
of `F` itself.

*The hypothesis on `ℓ`.* For `ℓ = p` the statement is false in general: at a place `v ∈ S` the group `𝒪_vˣ` has
infinitely many independent continuous homomorphisms to `ℤ_p`.

## References

* J. Tate, *Number theoretic background*, Proc. Symp. Pure Math. 33.2 (1979), 3–26.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.3.
* Jihao Liu, preprint 2612.0205, Theorem 3.4 (page 18).
-/

@[expose] public section

open Filter TauCeti Topology ValuativeRel

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {ℓ : ℕ} [Fact ℓ.Prime]

/-! ### Characters with values in `ℚ̄_ℓˣ` have an open kernel -/

variable (ℓ) in
/-- The group `ℚ̄_ℓˣ` has an open subgroup `V` with two properties: the only element of finite order in `V` is `1`, and
if `p` is prime to `ℓ`, then the only `y ∈ V` such that `y ^ p ^ n` tends to `1` is `1`. -/
private theorem exists_isOpen_subgroup_units : ∃ V : Subgroup (PadicAlgCl ℓ)ˣ,
    IsOpen (V : Set (PadicAlgCl ℓ)ˣ) ∧ (∀ y ∈ V, IsOfFinOrder y → y = 1) ∧
      ∀ p : ℕ, p.Coprime ℓ → ∀ y ∈ V, Tendsto (fun n ↦ y ^ p ^ n) atTop (𝓝 1) → y = 1 := by
  have hℓ := (Fact.out : ℓ.Prime)
  have hℓ₁ : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.one_lt
  have hnorm : ‖(ℓ : PadicAlgCl ℓ)‖ = (ℓ : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), norm_algebraMap', Padic.norm_p]
  have h₁ : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hℓ₁
  have h₂ : 1 / (4 * ℓ) < (ℓ : ℝ)⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ (by linarith) (by linarith)
  -- the elements whose distance from `1` is less than `1 / (4 ℓ)`
  let V := unitsBallSubgroup (PadicAlgCl ℓ) (r := 1 / (4 * ℓ)) (by positivity) (h₂.trans h₁).le
  have hV {y : (PadicAlgCl ℓ)ˣ} : y ∈ V ↔ ‖(y : PadicAlgCl ℓ) - 1‖ < 1 / (4 * ℓ) := mem_unitsBallSubgroup
  have hVo : IsOpen (V : Set (PadicAlgCl ℓ)ˣ) := by
    rw [show (V : Set (PadicAlgCl ℓ)ˣ) = {y : (PadicAlgCl ℓ)ˣ | ‖(y : PadicAlgCl ℓ) - 1‖ < 1 / (4 * ℓ)} from
      Set.ext fun _ ↦ hV]
    exact isOpen_lt (Units.continuous_val.sub continuous_const).norm continuous_const
  refine ⟨V, hVo, fun y hy h ↦ Units.ext ?_, fun p hp y hy h ↦ Units.ext ?_⟩
  · refine (Units.isOfFinOrder_val.2 h).eq_one_of_norm_sub_one_pow_lt hℓ (hnorm ▸ h₁) ?_
    rw [hnorm]
    exact (pow_le_of_le_one (norm_nonneg _) ((hV.1 hy).trans (h₂.trans h₁)).le
      (Nat.sub_pos_of_lt hℓ.one_lt).ne').trans_lt ((hV.1 hy).trans h₂)
  · exact ((Units.coeHom _).comp V.subtype).apply_eq_one_of_tendsto_pow_pow (x := ⟨y, hy⟩)
      (Units.continuous_val.comp continuous_subtypeVal) le_rfl (fun g ↦ (hV.1 g.2).le) hp
      (IsInducing.subtypeVal.tendsto_nhds_iff.2 h)

/-- Let `p` be the residue characteristic of a local field. For every unit `x` of the ring of integers there is a number
`m ≠ 0` such that `(x ^ m) ^ p ^ n` tends to `1`, because some power of `x` is a principal unit. -/
private theorem exists_tendsto_pow_pow {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {x : Lˣ} (hx : x ∈ unitFiltration L 0) :
    ∃ m : ℕ, 0 < m ∧ Tendsto (fun n ↦ (x ^ m) ^ ringChar 𝓀[L] ^ n) atTop (𝓝 1) := by
  have hind : (unitFiltration L 1).relIndex (unitFiltration L 0) ≠ 0 := by
    rw [relIndex_unitFiltration_one_zero]
    exact Nat.sub_ne_zero_of_lt Finite.one_lt_card
  obtain ⟨m, hm, -, hxm, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hind hx
  exact ⟨m, hm, IsInducing.subtypeVal.tendsto_nhds_iff.1
    ((unitFiltration_one_isProP (K := L) _ rfl).tendsto_pow_pow ⟨x ^ m, hxm⟩)⟩

/-- **Characters of the ideles with values in `ℚ̄_ℓˣ`**: if `ℓ` is invertible in the finite field `k`, then every
continuous character of the group of ideles of `F` with values in `ℚ̄_ℓˣ` has an open kernel. -/
theorem Idele.isOpen_ker_of_padicAlgCl (hℓ : (ℓ : k) ≠ 0) (χ : Idele k F →ₜ* (PadicAlgCl ℓ)ˣ) :
    IsOpen (χ.ker : Set (Idele k F)) := by
  obtain ⟨V, hV, hfin, hlim⟩ := exists_isOpen_subgroup_units ℓ
  let U : Subgroup (Idele k F) := V.comap (χ : Idele k F →* (PadicAlgCl ℓ)ˣ)
  have hU : IsOpen (U : Set (Idele k F)) := hV.preimage (map_continuous χ)
  have hord (v : Place k F) (x : v.Completionˣ) :
      x ∈ unitFiltration v.Completion 0 ↔ v.completionPlace.ord (x : v.Completion) = 0 := by
    rw [← ker_normalizedValuation, MonoidHom.mem_ker, Place.normalizedValuation_completion, ofAdd_eq_one]
  -- if `χ` maps a unit `x` of the ring of integers of `F_v` to `V`, then it maps `x` to `1`
  have key (v : Place k F) {x : v.Completionˣ} (hx : v.completionPlace.ord (x : v.Completion) = 0)
      (hxU : ofLocal v x ∈ U) : ofLocal v x ∈ χ.ker := by
    obtain ⟨m, hm, h⟩ := exists_tendsto_pow_pow ((hord v x).2 hx)
    have hv : (ℓ : 𝓀[v.Completion]) ≠ 0 := fun h ↦ hℓ <| (algebraMap k v.ResidueField).injective <| by
      rw [map_natCast, map_zero, ← map_natCast v.valuativeResidueFieldEquiv, h, map_zero]
    have hp : (ringChar 𝓀[v.Completion]).Coprime ℓ :=
      (CharP.char_is_prime 𝓀[v.Completion] _).coprime_iff_not_dvd.2 fun hd ↦ hv ((ringChar.spec _ ℓ).2 hd)
    refine hfin _ hxU (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hlim _ hp _ (V.pow_mem hxU m) ?_⟩)
    simpa [Function.comp_def] using ((map_continuous (χ.comp (ofLocal v))).tendsto 1).comp h
  -- so the kernel contains these units for almost all `v`, and an open subgroup of `F_vˣ` for the other `v`
  have hT := eventually_cofinite.1 (eventually_forall_ofLocal_mem hU)
  refine Subgroup.isOpen_mono (box_le (S := hT.toFinset)
    (E := fun v ↦ unitFiltration v.Completion 0 ⊓ U.comap (ofLocal v : v.Completionˣ →* Idele k F))
    χ.isClosed_ker (fun v _ x hx ↦ key v ((hord v x).1 hx.1) hx.2) fun v hv x hx ↦ key v hx ?_)
    (isOpen_box fun v _ ↦ (isOpen_unitFiltration 0).inter (hU.preimage (map_continuous (ofLocal v))))
  by_contra h
  exact hv (hT.mem_toFinset.2 fun h' ↦ h (h' x hx))

/-- **Characters of the Weil group with values in `ℚ̄_ℓˣ`**: if `ℓ` is invertible in the finite field `k`, then every
continuous character of the Weil group of `F` with values in `ℚ̄_ℓˣ` has an open kernel. -/
theorem WeilGroup.isOpen_ker_of_padicAlgCl (hℓ : (ℓ : k) ≠ 0) (c : WeilGroup k F →ₜ* (PadicAlgCl ℓ)ˣ) :
    IsOpen (c.ker : Set (WeilGroup k F)) := by
  -- the character `χ` of the ideles that corresponds to `c`
  let χ : Idele k F →ₜ* (PadicAlgCl ℓ)ˣ := (TopologicalAbelianization.lift c).comp (reciprocityMap k F)
  -- the reciprocity map is open, and `c` is trivial on the image `N` of the kernel of `χ`
  let N : Subgroup (TopologicalAbelianization (WeilGroup k F)) :=
    χ.ker.map (reciprocityMap k F : Idele k F →* TopologicalAbelianization (WeilGroup k F))
  have hN : IsOpen (N : Set (TopologicalAbelianization (WeilGroup k F))) :=
    isOpenMap_reciprocityMap _ (Idele.isOpen_ker_of_padicAlgCl hℓ χ)
  refine Subgroup.isOpen_mono (H₁ := N.comap (QuotientGroup.mk' _)) ?_ (hN.preimage QuotientGroup.continuous_mk)
  rintro w ⟨x, hx, h⟩
  exact ((TopologicalAbelianization.lift_mk c w).symm.trans (congrArg _ h.symm)).trans hx

/-! ### The geometric part of the Weil group -/

variable (k F) in
/-- **Characters of the Weil group of a function field are finite on the geometric part.** Let `ℓ` be a prime number
that is invertible in the finite field `k`. A continuous character with values in `ℚ̄_ℓˣ` of an open subgroup of finite
index of the Weil group of `F` has finitely many values on the elements of degree zero. -/
theorem finiteGeometricCharacters_weilGroup (hℓ : (ℓ : k) ≠ 0) :
    FiniteGeometricCharacters (PadicAlgCl ℓ) (WeilGroup.degree k F).ker := by
  intro Γ hΓ _ χ
  -- `Γ` is the Weil group of a finite extension `E` of `F`, and `c` is the character `χ` of this group
  obtain ⟨E, _, rfl⟩ := WeilGroup.exists_range_extend_eq hΓ
  let ι := WeilGroup.extend k (algebraicClosure k E) E.val
  let c : WeilGroup (algebraicClosure k E) E →ₜ* (PadicAlgCl ℓ)ˣ :=
    χ.comp ⟨ι.toMonoidHom.rangeRestrict, (map_continuous ι).subtype_mk _⟩
  have hℓ' : (ℓ : algebraicClosure k E) ≠ 0 := by
    rw [← map_natCast (algebraMap k (algebraicClosure k E))]
    exact (map_ne_zero _).2 hℓ
  -- the kernel of `c` is open, and the elements of degree zero form a compact group
  have hc : (c '' (WeilGroup.degree (algebraicClosure k E) E).ker).Finite :=
    (c : WeilGroup (algebraicClosure k E) E →* (PadicAlgCl ℓ)ˣ).finite_image_of_isOpen_preimage_ker
      WeilGroup.isCompact_ker_degree ((WeilGroup.isOpen_ker_of_padicAlgCl hℓ' c).preimage continuous_subtypeVal)
  refine (hc.subset ?_).to_subtype
  rintro _ ⟨⟨_, u, rfl⟩, hu, rfl⟩
  -- the degree over `k` is a multiple of the degree over the constants of `E`, so both are zero
  have : Finite k := IsGlobalFunctionField.finite F
  have : Finite (algebraicClosure k E) := IsGlobalFunctionField.finite E
  exact ⟨u, pow_left_injective (Module.finrank_pos (R := k) (M := algebraicClosure k E)).ne'
    ((WeilGroup.degree_extend E.val u).symm.trans (hu.trans (one_pow _).symm)), rfl⟩

/-- **Characters of the Weil group of an open curve are finite on the geometric part.** Let `ℓ` be a prime number that
is invertible in the finite field `k`. A continuous character with values in `ℚ̄_ℓˣ` of an open subgroup of finite index
of the Weil group of an open curve over `k` has finitely many values on the elements of degree zero. -/
theorem finiteGeometricCharacters_weilGroupOutside (hℓ : (ℓ : k) ≠ 0) (S : Set (Place k F)) :
    FiniteGeometricCharacters (PadicAlgCl ℓ) (WeilGroupOutside.degree S).ker :=
  (finiteGeometricCharacters_weilGroup k F hℓ).of_le_map (WeilGroup.restrictOutside S) fun w hw ↦ by
    obtain ⟨w, rfl⟩ := WeilGroup.restrictOutside_surjective w
    exact ⟨w, hw, rfl⟩

end Functoriality
