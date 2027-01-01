/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.CuspForm
public import Functoriality.Automorphic.NormCharacter
public import Functoriality.Automorphic.ParabolicInduction
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.RepresentationTheory.Smooth.Hecke.Corner
import Functoriality.Automorphic.Admissible
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.Core
import TauCeti.RepresentationTheory.Subrepresentation.Quotient
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Automorphy of constituents of induced cuspidal representations (Theorem 3.2)

Let `G` be a connected reductive group over a global function field `F`, let `P` be a parabolic subgroup of `G` over `F`
with Levi quotient `M`, and let `τ` be an irreducible cuspidal automorphic representation of `M(𝔸)` (possibly twisted by
a norm character, which remains cuspidal by `isCuspidal_charTwist_iff_of_mem_normCharacters`).

This file states **Theorem 3.2** of Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1
(page 12):

* `exists_hecke_surjective_invariants_normalizedInduction`: at every compact open subgroup `K` of `G(𝔸)`, the
  `K`-invariants of the normalized parabolic induction `P.normalizedInduction τ` form a subquotient, as a right module
  over the Hecke algebra `H(G(𝔸), K; ℂ)`, of finitely many copies of the `K`-invariants of the space of automorphic
  forms `automorphicForms k G`. This holds even at parameters where the Eisenstein series have poles.
* `isAutomorphic_of_subquotient_normalizedInduction`: every irreducible subquotient of `P.normalizedInduction τ` is
  automorphic. This is proved here directly from `exists_hecke_surjective_invariants_normalizedInduction` via the
  correspondence between irreducible smooth representations with nonzero `K`-invariants and simple right
  `H(G(𝔸), K; ℂ)`-modules (`TauCeti.HeckeAlgebraLevel.nonempty_equiv_iff_nonempty_invariants_equiv`).
* `isAutomorphic_of_subquotient_normalizedInduction_charTwist`: the same statement with an explicit twist by a norm
  character `ν ∈ normCharacters k P.levi`.

## Proof idea and status

The level-`K` Hecke module statement `exists_hecke_surjective_invariants_normalizedInduction` is currently left as
`sorry`. Over global function fields its proof follows Langlands (1979) and Bernstein–Lapid using the meromorphic
continuation of Eisenstein series and their Laurent expansions at poles.

## Deviations from the paper

* In the paper, Theorem 3.2 is stated for a cuspidal representation `τ` twisted by a norm character. Because twisting by
  a norm character preserves cuspidality (`isCuspidal_charTwist_iff_of_mem_normCharacters`), the main theorems take
  `IsCuspidal τ` directly, and `isAutomorphic_of_subquotient_normalizedInduction_charTwist` records the explicitly
  twisted form.

## References

* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1, Theorem 3.2 (page 12).
* R. P. Langlands, *On the notion of an automorphic representation. A supplement to the preceding paper*, Proc. Sympos.
  Pure Math. 33 (1979), Part 1, 203–207.
* J. Bernstein, E. Lapid, *On the meromorphic continuation of Eisenstein series*, arXiv:1911.02342v3.
-/

@[expose] public section

open TauCeti Representation MulOpposite
open scoped RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology MonoidAlgebra

namespace Functoriality

/-! ### Simple subquotients of finite products of modules -/

section SimpleSubquotient

/-- A simple module that is a subquotient of a finite product `Fin n → M` is a subquotient of `M`. -/
private theorem exists_surjective_of_subquotient_pi {R M Q : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q] [IsSimpleModule R Q] :
    ∀ {n : ℕ} (N : Submodule R (Fin n → M)) (φ : N →ₗ[R] Q), Function.Surjective φ →
      ∃ (N' : Submodule R M) (ψ : N' →ₗ[R] Q), Function.Surjective ψ
  | 0, N, φ, hφ => by
    have : Nontrivial Q := IsSimpleModule.nontrivial R Q
    obtain ⟨q, hq⟩ := exists_ne (0 : Q)
    obtain ⟨x, rfl⟩ := hφ q
    have hx : x = 0 := Subsingleton.elim x 0
    exact (hq (hx ▸ map_zero φ)).elim
  | n + 1, N, φ, hφ => by
    let p : (Fin (n + 1) → M) →ₗ[R] (Fin n → M) :=
      { toFun := Fin.tail
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let i : M →ₗ[R] (Fin (n + 1) → M) := LinearMap.single R (fun _ : Fin (n + 1) ↦ M) 0
    let K : Submodule R N := (LinearMap.ker p).comap N.subtype
    by_cases hK : K.map φ = ⊥
    · -- `φ` vanishes on `N ⊓ ker p`, so it factors through `N.map p ≤ (Fin n → M)`
      let pN : N →ₗ[R] N.map p := p.restrict (p := N) (q := N.map p) fun _ hx ↦ ⟨_, hx, rfl⟩
      have hpN_surj : Function.Surjective pN := fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩
      have hker : LinearMap.ker pN ≤ LinearMap.ker φ := fun x hx ↦ by
        have hxK : x ∈ K := by
          change p x.val = 0
          exact congrArg Subtype.val hx
        have hmem : φ x ∈ K.map φ := Submodule.mem_map_of_mem hxK
        rwa [hK, Submodule.mem_bot] at hmem
      let e : (N ⧸ LinearMap.ker pN) ≃ₗ[R] N.map p := pN.quotKerEquivOfSurjective hpN_surj
      let φ' : N.map p →ₗ[R] Q := (Submodule.liftQ (LinearMap.ker pN) φ hker).comp e.symm.toLinearMap
      have hφ' : Function.Surjective φ' := fun q ↦ by
        obtain ⟨x, rfl⟩ := hφ q
        refine ⟨pN x, ?_⟩
        change Submodule.liftQ (LinearMap.ker pN) φ hker (e.symm (pN x)) = φ x
        have : e.symm (pN x) = Submodule.Quotient.mk x := e.injective (by simp [e])
        rw [this, Submodule.liftQ_apply]
      exact exists_surjective_of_subquotient_pi (N.map p) φ' hφ'
    · -- `φ` maps `N ⊓ ker p` onto the simple module `Q`
      have htop : K.map φ = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hK
      refine ⟨N.comap i, φ.comp (i.restrict (p := N.comap i) (q := N) fun _ hx ↦ hx), fun q ↦ ?_⟩
      have hq : q ∈ K.map φ := htop.symm ▸ Submodule.mem_top
      obtain ⟨x, hxK, rfl⟩ := Submodule.mem_map.1 hq
      have hx0 : i (x.val 0) = x.val := by
        ext j
        refine Fin.cases ?_ ?_ j
        · simp [i]
        · intro j'
          have htail : Fin.tail x.val = 0 := hxK
          have := congrFun htail j'
          simpa [i, Fin.tail] using this.symm
      refine ⟨⟨x.val 0, ?_⟩, ?_⟩
      · change i (x.val 0) ∈ N
        exact hx0.symm ▸ x.2
      · exact congrArg φ (Subtype.ext hx0)

end SimpleSubquotient

/-! ### Passing from simple Hecke-module subquotients to irreducible subquotients -/

section HeckeSubquotient

variable {𝒢 V W : Type*} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ 𝒢 V} {π : Representation ℂ 𝒢 W} [IsSmooth ρ] [IsSmooth π] [π.IsIrreducible]
  {U : Subgroup 𝒢} [FiniteStabilizerOrbits 𝒢 (𝒢 ⧸ U)] [CompactSpace U]

/-- The `U`-average of a translate of a `U`-invariant vector in a Hecke submodule `N` lies back in `N`. -/
private theorem smoothAverage_apply_mem_of_mem_heckeSubmodule (hUo : IsOpen (U : Set 𝒢)) (hU : HasUnitProOrder ℂ U)
    {N : Submodule (HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ (invariants (ρ.comp U.subtype))}
    {w : invariants (ρ.comp U.subtype)} (hw : w ∈ N) (g : 𝒢) :
    smoothAverage (ρ.comp U.subtype) hU (ρ g w) ∈
      (N.restrictScalars ℂ).map (invariants (ρ.comp U.subtype)).subtype := by
  have h := HeckeAlgebraLevel.coe_rightAction_averageCoeff (ρ := ρ) hUo hU w
    (MonoidAlgebra.single (g : 𝒢 ⧸ U) 1)
  rw [ofMulActionQuotientMapEquiv_symm_apply_single, one_smul, ← HeckeAlgebraLevel.smul_def] at h
  exact h ▸ ⟨_, N.smul_mem _ hw, rfl⟩

/-- If the `U`-invariants of an irreducible smooth representation `π` are nonzero and form a subquotient of `ρ^U` as a
right `H(𝒢, U; ℂ)`-module, then `π` is a quotient of a subrepresentation of `ρ`. -/
private theorem exists_surjective_of_hecke_subquotient (hUo : IsOpen (U : Set 𝒢)) (hU : HasUnitProOrder ℂ U)
    [Nontrivial (invariants (π.comp U.subtype))]
    {N : Submodule (HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ (invariants (ρ.comp U.subtype))}
    (ψ : N →ₗ[(HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ] invariants (π.comp U.subtype))
    (hψ : Function.Surjective ψ) :
    ∃ (S : Subrepresentation ρ) (f : S.toRepresentation.IntertwiningMap π), Function.Surjective f := by
  have : IsSimpleModule (HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ (invariants (π.comp U.subtype)) :=
    HeckeAlgebraLevel.isSimpleModule_invariants hUo hU
  -- Let `S` be the subrepresentation of `ρ` generated by `N`
  let N_ℂ : Submodule ℂ V := (N.restrictScalars ℂ).map (invariants (ρ.comp U.subtype)).subtype
  let S : Subrepresentation ρ := .ofSubmodule' (Submodule.span ℂ[𝒢] (M := ρ.asModule) (N_ℂ : Set V))
  have hS_le {W' : Subrepresentation ρ} : S ≤ W' ↔ N_ℂ ≤ W'.toSubmodule :=
    ⟨fun h _ hv ↦ h (Submodule.subset_span (M := ρ.asModule) hv), fun h ↦
      (Submodule.span_le (M := ρ.asModule) (p := W'.asSubmodule)).2 h⟩
  have hN_le_S : N_ℂ ≤ S.toSubmodule := hS_le.1 le_rfl
  -- The `U`-invariants of `S` are exactly `N`
  have hS_le_core : S ≤ Subrepresentation.core ρ (N_ℂ.comap (smoothAverage (ρ.comp U.subtype) hU)) :=
    hS_le.2 fun _ ⟨w, hw, hwv⟩ ↦ hwv ▸ (Subrepresentation.mem_core).2 fun g ↦
      smoothAverage_apply_mem_of_mem_heckeSubmodule hUo hU hw g
  have hS_inv_mem_N (v : invariants (S.toRepresentation.comp U.subtype)) :
      HeckeAlgebraLevel.invariantsMap U S.subtype v ∈ N := by
    have hv := (Subrepresentation.mem_core.1 (hS_le_core v.1.2)) 1
    rw [Submodule.mem_comap, map_one, one_apply_eq_self,
      smoothAverage_apply_of_mem_invariants (ρ.comp U.subtype) hU (v := (v.1 : V))
        (mem_invariants_comp_subtype_iff.2 fun _ hu ↦
          congrArg Subtype.val (mem_invariants_comp_subtype_iff.1 v.2 hu))] at hv
    obtain ⟨w, hw, hwv⟩ := hv
    have heq : HeckeAlgebraLevel.invariantsMap U S.subtype v = w :=
      Subtype.ext (by rw [HeckeAlgebraLevel.coe_invariantsMap_apply, Subrepresentation.coe_subtype]; exact hwv.symm)
    exact heq ▸ hw
  -- The `H`-linear equivalence `S^U ≃ₗ[H] N`
  let ιS : invariants (S.toRepresentation.comp U.subtype) →ₗ[(HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ] N :=
    (HeckeAlgebraLevel.invariantsMap U S.subtype).codRestrict N fun v ↦ hS_inv_mem_N v
  have hιS_bij : Function.Bijective ιS := by
    refine ⟨fun v₁ v₂ h ↦ Subtype.ext (Subtype.ext ?_), fun w ↦ ?_⟩
    · have := congrArg (fun x : N ↦ (x.1 : V)) h
      simpa [ιS, HeckeAlgebraLevel.coe_invariantsMap_apply] using this
    · refine ⟨⟨⟨w.1.1, hN_le_S ⟨w.1, w.2, rfl⟩⟩, mem_invariants_comp_subtype_iff.2 fun _ hu ↦
        Subtype.ext (mem_invariants_comp_subtype_iff.1 w.1.2 hu)⟩, Subtype.ext (Subtype.ext ?_)⟩
      simp [ιS, HeckeAlgebraLevel.coe_invariantsMap_apply]
  let eN : invariants (S.toRepresentation.comp U.subtype) ≃ₗ[(HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ] N :=
    LinearEquiv.ofBijective ιS hιS_bij
  -- Let `T` be the largest subrepresentation of `S` whose `U`-averages lie in `ker ψ`
  let K₀ : Submodule (HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ (invariants (ρ.comp U.subtype)) :=
    (LinearMap.ker ψ).map N.subtype
  let K₀_ℂ : Submodule ℂ V := (K₀.restrictScalars ℂ).map (invariants (ρ.comp U.subtype)).subtype
  let T : Subrepresentation S.toRepresentation :=
    Subrepresentation.core S.toRepresentation
      ((K₀_ℂ.comap S.toSubmodule.subtype).comap (smoothAverage (S.toRepresentation.comp U.subtype) hU))
  -- `U`-invariants of `S` lie in `T` iff they lie in `ker (ψ ∘ eN)`
  have hmem_T_iff (v : invariants (S.toRepresentation.comp U.subtype)) :
      v.1 ∈ T ↔ ψ (eN v) = 0 := by
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have hv1 := (Subrepresentation.mem_core.1 hv) 1
      rw [Submodule.mem_comap, Submodule.mem_comap, map_one, one_apply_eq_self,
        smoothAverage_apply_of_mem_invariants _ hU v.2] at hv1
      obtain ⟨w, ⟨z, hz, rfl⟩, hwv⟩ := hv1
      have : eN v = z := Subtype.ext (Subtype.ext (by
        simpa [eN, ιS, HeckeAlgebraLevel.coe_invariantsMap_apply] using hwv.symm))
      exact this ▸ hz
    · refine Subrepresentation.mem_core.2 fun g ↦ ?_
      rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply]
      have havg : ((smoothAverage (S.toRepresentation.comp U.subtype) hU (S.toRepresentation g v.1) :
          S.toSubmodule) : V) = smoothAverage (ρ.comp U.subtype) hU (ρ g (eN v).1.1) := by
        simpa [eN, ιS, HeckeAlgebraLevel.coe_invariantsMap_apply, IntertwiningMap.coe_res] using
          (S.subtype.res U.subtype).map_smoothAverage _ hU (S.toRepresentation g v.1)
      rw [havg]
      have hmem : (eN v).1 ∈ K₀ := Submodule.mem_map.2 ⟨eN v, hv, rfl⟩
      exact smoothAverage_apply_mem_of_mem_heckeSubmodule hUo hU hmem g
  -- The quotient `Q = S / T` has `U`-invariants isomorphic to `π^U`
  set Q := T.quotient
  set q := T.mkQ
  have hq_inv_surj : Function.Surjective (HeckeAlgebraLevel.invariantsMap U q) := fun y ↦ by
    obtain ⟨x, hx⟩ := (q.res U.subtype).invariantsMap_surjective hU
      (by simpa [q, IntertwiningMap.coe_res] using T.mkQ_surjective) y
    exact ⟨x, Subtype.ext (by simpa using congrArg Subtype.val hx)⟩
  have hker_eq : LinearMap.ker (HeckeAlgebraLevel.invariantsMap U q) = LinearMap.ker (ψ.comp eN.toLinearMap) := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [← Subtype.coe_inj, HeckeAlgebraLevel.coe_invariantsMap_apply, ZeroMemClass.coe_zero,
      Subrepresentation.coe_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Subrepresentation.mem_toSubmodule]
    exact hmem_T_iff v
  let eQ : invariants (Q.comp U.subtype) ≃ₗ[(HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ] invariants (π.comp U.subtype) :=
    LinearMap.equivOfSurjectiveOfKerEq (HeckeAlgebraLevel.invariantsMap U q) (ψ.comp eN.toLinearMap)
      hq_inv_surj (hψ.comp eN.surjective) hker_eq
  have heQ_apply (v : invariants (S.toRepresentation.comp U.subtype)) :
      eQ (HeckeAlgebraLevel.invariantsMap U q v) = ψ (eN v) :=
    LinearMap.equivOfSurjectiveOfKerEq_apply ..
  have : Nontrivial (invariants (Q.comp U.subtype)) := eQ.symm.injective.nontrivial
  have hQ_vec_nontriv : Nontrivial (S.toSubmodule ⧸ T.toSubmodule) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : invariants (Q.comp U.subtype))
    exact ⟨x.1, 0, fun h ↦ hx (Subtype.ext h)⟩
  -- `Q` is irreducible
  have hQ_irr : Q.IsIrreducible := by
    refine ⟨fun W' ↦ ?_⟩
    by_cases hW' : W'.comap q ≤ T
    · left
      refine eq_bot_iff.2 fun y hy ↦ ?_
      obtain ⟨x, rfl⟩ := T.mkQ_surjective y
      have hx : x ∈ T := hW' (Subrepresentation.mem_comap.2 hy)
      change T.mkQ x = 0
      simpa [Submodule.Quotient.mk_eq_zero] using hx
    · right
      -- Pick `x ∈ W'.comap q` and `g` with `smoothAverage (S g x) ∉ K₀_ℂ`
      have ⟨x, hxW, hxT⟩ : ∃ x ∈ W'.comap q, x ∉ T := not_le_iff_exists_mem_notMem.1 hW'
      have ⟨g, hg⟩ : ∃ g : 𝒢, (smoothAverage (S.toRepresentation.comp U.subtype) hU
          (S.toRepresentation g x) : V) ∉ K₀_ℂ := by
        by_contra h
        push Not at h
        exact hxT (Subrepresentation.mem_core.2 h)
      let y : invariants (S.toRepresentation.comp U.subtype) :=
        ⟨smoothAverage (S.toRepresentation.comp U.subtype) hU (S.toRepresentation g x),
          smoothAverage_apply_mem_invariants _ hU _⟩
      have hyW : y.1 ∈ W'.comap q :=
        smoothAverage_apply_mem _ hU ((W'.comap q).res U.subtype) ((W'.comap q).apply_mem_toSubmodule g hxW)
      have hy_ne : ψ (eN y) ≠ 0 := fun h0 ↦ hg <| by
        have := (Subrepresentation.mem_core.1 ((hmem_T_iff y).2 h0)) 1
        rw [Submodule.mem_comap, Submodule.mem_comap, map_one, one_apply_eq_self,
          smoothAverage_apply_of_mem_invariants _ hU y.2] at this
        exact this
      -- The image of `W'^U` under `eQ` is a nonzero `H`-submodule of the simple module `π^U`
      let M_W : Submodule (HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ (invariants (Q.comp U.subtype)) :=
        { carrier := {z | z.1 ∈ W'}
          add_mem' := fun ha hb ↦ W'.toSubmodule.add_mem ha hb
          zero_mem' := W'.toSubmodule.zero_mem
          smul_mem' := fun h z hz ↦ by
            induction h using MulOpposite.rec' with | h h => ?_
            simp only [Set.mem_ofPred_eq, HeckeAlgebraLevel.smul_def, HeckeAlgebraLevel.coe_rightAction_apply]
            exact Submodule.finsuppSum_mem _ _ _ _ fun t _ ↦
              W'.toSubmodule.smul_mem _ (W'.apply_mem_toSubmodule _ hz) }
      have hMW_ne : M_W.map eQ.toLinearMap ≠ ⊥ := fun hbot ↦ hy_ne <| by
        have hmem : eQ (HeckeAlgebraLevel.invariantsMap U q y) ∈ M_W.map eQ.toLinearMap :=
          Submodule.mem_map_of_mem (show (HeckeAlgebraLevel.invariantsMap U q y).1 ∈ W' by
            rw [HeckeAlgebraLevel.coe_invariantsMap_apply]
            exact Subrepresentation.mem_comap.1 hyW)
        rw [hbot, Submodule.mem_bot, heQ_apply] at hmem
        exact hmem
      have hMW_top : M_W.map eQ.toLinearMap = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hMW_ne
      -- Hence every `w ∈ N` lies in `W'.comap q`, so `W'.comap q = ⊤` and `W' = ⊤`
      have hS_le_W : S ≤ (S.subtype.comp (W'.comap q).subtype).range := hS_le.2 fun _ ⟨w, hw, hwv⟩ ↦ by
        subst hwv
        have hmem : ψ ⟨w, hw⟩ ∈ M_W.map eQ.toLinearMap := hMW_top.symm ▸ Submodule.mem_top
        obtain ⟨z, hzW, hz_eq⟩ := Submodule.mem_map.1 hmem
        obtain ⟨v, rfl⟩ := hq_inv_surj z
        have hvW : v.1 ∈ W'.comap q := Subrepresentation.mem_comap.2 <| by
          have hzW' : (HeckeAlgebraLevel.invariantsMap U q v).1 ∈ W' := hzW
          rwa [HeckeAlgebraLevel.coe_invariantsMap_apply] at hzW'
        have hdiff : ψ (eN (eN.symm ⟨w, hw⟩ - v)) = 0 := by
          rw [map_sub, map_sub, LinearEquiv.apply_symm_apply, sub_eq_zero, ← heQ_apply]
          exact hz_eq.symm
        have hdiff_T : (eN.symm ⟨w, hw⟩ - v).1 ∈ T := (hmem_T_iff _).2 hdiff
        have hT_le_W : T ≤ W'.comap q := fun u hu ↦ Subrepresentation.mem_comap.2 <| by
          have : q u = 0 := by
            change T.mkQ u = 0
            simpa [Submodule.Quotient.mk_eq_zero] using hu
          rw [this]
          exact W'.toSubmodule.zero_mem
        have hw_mem : (eN.symm ⟨w, hw⟩).1 ∈ W'.comap q := by
          have := (W'.comap q).toSubmodule.add_mem (hT_le_W hdiff_T) hvW
          simpa using this
        exact ⟨⟨(eN.symm ⟨w, hw⟩).1, hw_mem⟩, by
          have h1 : ((eN (eN.symm ⟨w, hw⟩)).1 : V) = w.1 :=
            congrArg (fun x : N ↦ (x.1 : V)) (eN.apply_symm_apply ⟨w, hw⟩)
          simpa only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.comp_apply,
            Subrepresentation.coe_subtype, Submodule.subtype_apply, eN, ιS,
            LinearEquiv.ofBijective_apply, LinearMap.codRestrict_apply,
            HeckeAlgebraLevel.coe_invariantsMap_apply] using h1⟩
      refine eq_top_iff.2 fun y _ ↦ ?_
      obtain ⟨x, rfl⟩ := T.mkQ_surjective y
      obtain ⟨⟨x', hx'⟩, hxx'⟩ := hS_le_W x.2
      have hxeq : x' = x := Subtype.ext (by simpa [IntertwiningMap.comp_apply] using hxx')
      exact hxeq ▸ Subrepresentation.mem_comap.1 hx'
  -- Since `Q` and `π` are irreducible smooth with isomorphic `U`-invariants, `Q ≃ π`
  obtain ⟨e⟩ := (HeckeAlgebraLevel.nonempty_equiv_iff_nonempty_invariants_equiv (ρ := Q) (σ := π) hUo hU).2 ⟨eQ⟩
  exact ⟨S, e.toIntertwiningMap.comp q, e.surjective.comp T.mkQ_surjective⟩

/-- If an irreducible smooth representation `π` with nonzero `U`-invariants is a subquotient of `ρ'`, and `(ρ')^U` is a
subquotient of `Fin n → ρ^U` as a right `H(𝒢, U; ℂ)`-module, then `π` is a quotient of a subrepresentation of `ρ`. -/
private theorem exists_surjective_of_subquotient_hecke_pi (hUo : IsOpen (U : Set 𝒢)) (hU : HasUnitProOrder ℂ U)
    [Nontrivial (invariants (π.comp U.subtype))]
    {V' : Type*} [AddCommGroup V'] [Module ℂ V'] {ρ' : Representation ℂ 𝒢 V'} [IsSmooth ρ']
    {S : Subrepresentation ρ'} {f : S.toRepresentation.IntertwiningMap π} (hf : Function.Surjective f)
    {n : ℕ} {M₀ : Submodule (HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ (Fin n → invariants (ρ.comp U.subtype))}
    (g : M₀ →ₗ[(HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ] invariants (ρ'.comp U.subtype)) (hg : Function.Surjective g) :
    ∃ (S' : Subrepresentation ρ) (f' : S'.toRepresentation.IntertwiningMap π), Function.Surjective f' := by
  have : IsSimpleModule (HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ (invariants (π.comp U.subtype)) :=
    HeckeAlgebraLevel.isSimpleModule_invariants hUo hU
  let ιS := HeckeAlgebraLevel.invariantsMap U S.subtype
  have hιS_inj : Function.Injective ιS := fun x y hxy ↦
    Subtype.ext (Subtype.ext (by
      have := congrArg (fun z ↦ (z.1 : V')) hxy
      simpa [ιS, HeckeAlgebraLevel.coe_invariantsMap_apply] using this))
  let fK := HeckeAlgebraLevel.invariantsMap U f
  have hfK_surj : Function.Surjective fK := fun y ↦ by
    obtain ⟨x, hx⟩ := (f.res U.subtype).invariantsMap_surjective hU
      (by simpa [IntertwiningMap.coe_res] using hf) y
    exact ⟨x, Subtype.ext (by
      rw [HeckeAlgebraLevel.coe_invariantsMap_apply]
      simpa using congrArg Subtype.val hx)⟩
  let M₁_sub : Submodule (HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ M₀ := (LinearMap.range ιS).comap g
  let M₁ : Submodule (HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ (Fin n → invariants (ρ.comp U.subtype)) :=
    M₁_sub.map M₀.subtype
  let eM₁ : M₁_sub ≃ₗ[(HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ] M₁ :=
    Submodule.equivMapOfInjective M₀.subtype M₀.injective_subtype M₁_sub
  let g_res : M₁_sub →ₗ[(HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ] LinearMap.range ιS :=
    g.restrict (p := M₁_sub) (q := LinearMap.range ιS) fun _ hx ↦ hx
  let eιS := LinearEquiv.ofInjective ιS hιS_inj
  let g₁ : M₁ →ₗ[(HeckeAlgebraLevel 𝒢 U ℂ)ᵐᵒᵖ] invariants (π.comp U.subtype) :=
    fK.comp (eιS.symm.toLinearMap.comp (g_res.comp eM₁.symm.toLinearMap))
  have hg₁_surj : Function.Surjective g₁ := fun z ↦ by
    obtain ⟨y, rfl⟩ := hfK_surj z
    obtain ⟨m, hm⟩ := hg (ιS y)
    have hm_mem : m ∈ M₁_sub := ⟨y, hm.symm⟩
    refine ⟨eM₁ ⟨m, hm_mem⟩, ?_⟩
    change fK (eιS.symm (g_res (eM₁.symm (eM₁ ⟨m, hm_mem⟩)))) = fK y
    rw [LinearEquiv.symm_apply_apply]
    congr 1
    apply eιS.injective
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext hm
  obtain ⟨N, ψ, hψ⟩ := exists_surjective_of_subquotient_pi M₁ g₁ hg₁_surj
  exact exists_surjective_of_hecke_subquotient hUo hU ψ hψ

end HeckeSubquotient

/-! ### Theorem 3.2 -/

section Theorem3_2

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-- **Theorem 3.2 (level-`K` Hecke module statement).** Let `G` be a connected reductive group over a global function
field `F`, `P` a parabolic subgroup of `G` with Levi quotient `M`, and `τ` an irreducible cuspidal automorphic
representation of `M(𝔸)` (possibly twisted by a norm character, which remains cuspidal by
`isCuspidal_charTwist_iff_of_mem_normCharacters`). For every compact open subgroup `K` of `G(𝔸)`, the `K`-invariants of
the normalized parabolic induction `P.normalizedInduction τ` are a subquotient, as a right `H(G(𝔸), K; ℂ)`-module, of
finitely many copies of the `K`-invariants of the space of automorphic forms `automorphicForms k G`.

In [Liu], Theorem 3.2 (page 12), this is proved over global function fields following Langlands (1979) and
Bernstein–Lapid via the meromorphic continuation of Eisenstein series, including at poles. -/
theorem exists_hecke_surjective_invariants_normalizedInduction
    (hG : reductiveCommHopfAlgProperty F G) (P : ParabolicSubgroup G)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ (Points P.levi (Adele k F)) V} (hτ : IsCuspidal τ)
    (K : OpenSubgroup (Points G (Adele k F))) (hK : IsCompact (K : Set (Points G (Adele k F))))
    [FiniteStabilizerOrbits (Points G (Adele k F)) (Points G (Adele k F) ⧸ K.toSubgroup)] :
    ∃ (n : ℕ)
      (S : Submodule (HeckeAlgebraLevel (Points G (Adele k F)) K.toSubgroup ℂ)ᵐᵒᵖ
        (Fin n → invariants ((automorphicForms k G).toRepresentation.comp K.toSubgroup.subtype)))
      (f : S →ₗ[(HeckeAlgebraLevel (Points G (Adele k F)) K.toSubgroup ℂ)ᵐᵒᵖ]
        invariants ((P.normalizedInduction τ).toRepresentation.comp K.toSubgroup.subtype)),
      Function.Surjective f := by
  sorry

/-- **Theorem 3.2 (automorphy of constituents of induced cuspidal representations).** Let `G` be a connected reductive
group over a global function field `F`, `P` a parabolic subgroup of `G` with Levi quotient `M`, and `τ` an irreducible
cuspidal automorphic representation of `M(𝔸)` (which may include any twist by a norm character, by
`isCuspidal_charTwist_iff_of_mem_normCharacters`). Every irreducible subquotient `π` of the normalized parabolic
induction `P.normalizedInduction τ` is automorphic, including where the Eisenstein series have poles.

This follows from `exists_hecke_surjective_invariants_normalizedInduction` via the correspondence between irreducible
smooth representations with nonzero `K`-invariants and simple right `H(G(𝔸), K; ℂ)`-modules. -/
theorem isAutomorphic_of_subquotient_normalizedInduction
    (hG : reductiveCommHopfAlgProperty F G) (P : ParabolicSubgroup G)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ (Points P.levi (Adele k F)) V} (hτ : IsCuspidal τ)
    {π : Representation ℂ (Points G (Adele k F)) W} (hπ : π.IsIrreducible)
    {S : Subrepresentation (P.normalizedInduction τ).toRepresentation}
    {f : S.toRepresentation.IntertwiningMap π} (hf : Function.Surjective f) :
    IsAutomorphic π := by
  -- `π` is smooth as a quotient of a subrepresentation of the smooth representation `P.normalizedInduction τ`
  have hπ_smooth : π.IsSmooth := IsSmooth.of_surjective f hf
  -- Pick a nonzero vector of `π` and a compact open subgroup `K` fixing it
  have := hπ.nontrivial
  obtain ⟨w, hw0⟩ := exists_ne (0 : W)
  have : NonarchimedeanGroup (Points G (Adele k F)) :=
    IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace
  obtain ⟨K, hKc, hwK⟩ := mem_smoothVectors_iff_exists_isCompact_openSubgroup.1
    (IsSmooth.mem_smoothVectors (ρ := π) w)
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hKc
  have hK_unit : HasUnitProOrder ℂ K.toSubgroup := hasUnitProOrder_complex K.toSubgroup
  have := IsHeckeTriple.top_of_isCompact_of_isOpen hKc K.isOpen
  have : Nontrivial (invariants (π.comp K.toSubgroup.subtype)) :=
    ⟨⟨w, mem_invariants_comp_subtype_iff.2 fun _ hu ↦ mem_stabilizer.1 (hwK hu)⟩, 0,
      fun h ↦ hw0 (congrArg Subtype.val h)⟩
  -- Apply the level-`K` Hecke module statement and lift back to `automorphicForms k G`
  obtain ⟨n, M₀, g, hg⟩ := exists_hecke_surjective_invariants_normalizedInduction hG P hτ K hKc
  obtain ⟨S', f', hf'⟩ := exists_surjective_of_subquotient_hecke_pi K.isOpen hK_unit hf g hg
  refine isAutomorphic_iff.2 ⟨hπ, ((automorphicForms k G).subtype.comp S'.subtype).range, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    simp
  · let eS' := ((automorphicForms k G).subtype.comp S'.subtype).equivOfRange
      ((automorphicForms k G).subtype_injective.comp S'.subtype_injective)
      (P := ((automorphicForms k G).subtype.comp S'.subtype).range) rfl
    exact ⟨f'.comp eS'.symm.toIntertwiningMap, hf'.comp eS'.symm.surjective⟩

/-- **Theorem 3.2 with an explicit norm-character twist.** Let `G` be a connected reductive group over a global function
field `F`, `P` a parabolic subgroup of `G` with Levi quotient `M`, `τ` an irreducible cuspidal automorphic
representation of `M(𝔸)`, and `ν ∈ normCharacters k P.levi` a norm character of `M(𝔸)`. Every irreducible subquotient
of `P.normalizedInduction (charTwist ν τ)` is automorphic. -/
theorem isAutomorphic_of_subquotient_normalizedInduction_charTwist
    (hG : reductiveCommHopfAlgProperty F G) (P : ParabolicSubgroup G)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ (Points P.levi (Adele k F)) V} (hτ : IsCuspidal τ)
    {ν : Points P.levi (Adele k F) →* ℂˣ} (hν : ν ∈ normCharacters k P.levi)
    {π : Representation ℂ (Points G (Adele k F)) W} (hπ : π.IsIrreducible)
    {S : Subrepresentation (P.normalizedInduction (charTwist ν τ)).toRepresentation}
    {f : S.toRepresentation.IntertwiningMap π} (hf : Function.Surjective f) :
    IsAutomorphic π :=
  isAutomorphic_of_subquotient_normalizedInduction hG P
    ((isCuspidal_charTwist_iff_of_mem_normCharacters hν).2 hτ) hπ hf

end Theorem3_2

end Functoriality
