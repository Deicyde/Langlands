/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.LGroup
import Functoriality.Dual.OrbitReflection
import Functoriality.Lemmas.OrbitReflections
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# Conjugacy in a coset of the dual torus

Let `Ĝ` be the dual group of a reductive group over a global function field `F`, with the root datum `D` and the lattice
`Y` of cocharacters, which are the characters of the dual torus. A homomorphism `τ : Y → ℂˣ` gives a point `t_τ` of the
dual torus. An element `w` of the Weil group acts on `Ĝ` by an automorphism that fixes the pinning, and on `Y` by an
automorphism `φ` of finite order that preserves the positive coroots.

The theorem `DualGroup.exists_conj_of_forall_weylGroup` says when two elements `t_τ ⋊ w` and `t_τ' ⋊ w` of the L-group
are conjugate under `Ĝ`: it is sufficient that `τ' = τ ∘ s` on the group `Y^φ` of the elements of `Y` that are fixed by
`φ`, for an element `s` of the Weyl group of `D` that maps `Y^φ` to itself. The values of `τ` and `τ'` at other elements
of `Y` do not matter.

## The proof

**Elements of the torus** (`DualGroup.exists_conj_of_forall_smul_eq`). The conjugation with `t_σ` multiplies `τ` by the
homomorphism `y ↦ σ y / σ (φ⁻¹ y)`. Every homomorphism `Y → ℂˣ` that is trivial on `Y^φ` is of this form, because `ℂˣ`
is divisible. So only the restriction of `τ` to `Y^φ` is important. Moreover, `τ` can be replaced by a homomorphism with
the same restriction that is invariant under `φ`, because `Y` has no torsion and `φ` has finite order.

**Reflections for the orbits of simple roots** (`DualGroup.exists_conj_of_orbitSum`). Let `O` be an orbit of `φ` on the
simple roots, let `α ∈ O`, and let `c = 2 / s` with the sum `s` of `⟨α, β^∨⟩` over `β ∈ O`. This sum is `1` or `2`. The
coroots `β^∨` are simple roots of `Ĝ`, and the roots `β` are the corresponding coroots. The Lie algebra of `Ĝ` has an
`sl₂`-triple whose first two elements are `c * ∑ β ∈ O, β` and the sum of the root vectors of the pinning for the
elements of `O`. It is fixed by the action of `w`, so the corresponding homomorphism from `SL₂` to `Ĝ` has values in the
fixed points. Let `n` be the image of the standard representative of the Weyl group of `SL₂`. If `τ` is invariant under
`φ`, then the conjugation with `n` maps `t_τ ⋊ w` to `t_τ' ⋊ w` with `τ' y = τ y * τ (α^∨) ^ (-c * ∑ β ∈ O, ⟨β, y⟩)`. On
`Y^φ` this is `τ ∘ s_O` for `s_O y = y - c ⟨α, y⟩ ∑ β ∈ O, β^∨`.

**Generation** (`weylGroup_induction_of_mem_basedAut`). The restriction of `s` to `Y^φ` is a product of the maps `s_O`.
This follows by induction from the action on the sum of the positive coroots. It is an element of `Y^φ`, and only the
identity of the Weyl group fixes it.

The elements of the dual group that represent the maps `s_O` are fixed by the action of `w`. This is important: a
representative of an element of the Weyl group in the dual group need not have this property, even if the element
commutes with `φ`.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33 (1979), Part 2, §6.
-/

@[expose] public section

open CategoryTheory SemidirectProduct TauCeti

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData G ι X Y}

/-- **Conjugacy of `t_τ ⋊ w` and `t_τ' ⋊ w` under the dual group.** Let `w` be an element of the Weil group, and let `s`
be an element of the Weyl group of the root datum that maps the elements of the lattice `Y` that are fixed by `w` to
elements that are fixed by `w`. If `τ' = τ ∘ s` on these elements, then the elements `t_τ ⋊ w` and `t_τ' ⋊ w` of the
L-group are conjugate by an element of the dual group. -/
theorem DualGroup.exists_conj_of_forall_weylGroup (Gd : DualGroup D) (w : WeilGroup k F) {s : D.rootDatum.Aut}
    (hs : s ∈ D.rootDatum.weylGroup)
    (hsw : ∀ y : Y, RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F w) • y = y →
      RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F w) •
        (RootPairing.Equiv.autFlip D.rootDatum s • y) = RootPairing.Equiv.autFlip D.rootDatum s • y)
    {τ τ' : Multiplicative Y →* ℂˣ}
    (h : ∀ y : Y, RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F w) • y = y →
      τ' (.ofAdd y) = τ (.ofAdd (RootPairing.Equiv.autFlip D.rootDatum s • y))) :
    ∃ g : Gd.Points, (inl (Gd.torusPoint τ') * inr w : Gd.LGroup k) =
      inl g * (inl (Gd.torusPoint τ) * inr w) * (inl g)⁻¹ := by
  have := D.finite_index
  have := D.rootDatum.flip_isReduced
  let φ := RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F w)
  have hφ : φ ∈ D.base.flip.basedAut := RootPairing.dualGaloisAction_preserves_dualBase D.galoisAction_mem_basedAut _
  -- the claim for an element `u` of the Weyl group, which we prove by induction
  let p (u : D.rootDatum.flip.weylGroup) : Prop := ∀ τ τ' : Multiplicative Y →* ℂˣ,
    (∀ y : Y, φ • y = y → τ' (.ofAdd y) = τ (.ofAdd (u • y))) →
      ∃ g : Gd.Points, (inl (Gd.torusPoint τ') * inr w : Gd.LGroup k) =
        inl g * (inl (Gd.torusPoint τ) * inr w) * (inl g)⁻¹
  have hp : p ⟨_, RootPairing.Equiv.autFlip_mem_weylGroup hs⟩ := by
    refine weylGroup_induction_of_mem_basedAut hφ (fun τ τ' h ↦ ?_) (fun i hi c r u hc hr _ ih τ τ' h ↦ ?_) hsw
    · exact Gd.exists_conj_of_forall_smul_eq w fun y hy ↦ by rw [h y hy, one_smul]
    · -- compare both elements with the one for `τ ∘ r`, where `r` is the reflection for an orbit
      let τ₁ := τ.comp (AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv Y r)).toMonoidHom
      obtain ⟨g₁, h₁⟩ := Gd.exists_conj_of_orbitSum w hi hc (τ := τ) (τ' := τ₁) fun y hy ↦
        congrArg (fun y ↦ τ (.ofAdd y)) (hr y hy)
      obtain ⟨g₂, h₂⟩ := ih τ₁ τ' fun y hy ↦ (h y hy).trans (congrArg (fun y ↦ τ (.ofAdd y)) (mul_smul r u y))
      refine ⟨g₂ * g₁, ?_⟩
      rw [h₂, h₁, map_mul]
      group
  exact hp τ τ' h

end Functoriality
