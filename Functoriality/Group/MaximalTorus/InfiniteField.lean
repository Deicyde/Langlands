/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import Functoriality.Group.MaximalTorus.BaseChange
import Functoriality.Group.MaximalTorus.CenterQuotient
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# A maximal torus over an infinite field

Let `G` be a connected reductive group over an infinite field `F`, which need not be perfect. We construct a closed
subgroup of `G` over `F` that is a maximal torus over the algebraic closure of `F`
(`exists_isMaximalTorus_baseChange_of_infinite`).

## The proof

Let `K` be the algebraic closure of `F`, and let `Q` be the quotient of `G` by its center. By
`Functoriality.Group.MaximalTorus.CenterQuotient` there is a nonzero polynomial function on the Lie algebra of `Q` over
`K` such that for every `x` at which it does not vanish, the preimage in `G` of the identity component of the
centralizer of `x` in `Q` is a maximal torus of `G` over `K`. As `F` is infinite, there is such an `x` in the Lie
algebra of `Q` over `F`. The quotient by the center, centralizers, identity components and preimages commute with the
extension of the field from `F` to `K` (`Functoriality.Group.MaximalTorus.BaseChange`). So the same construction over
`F` gives the closed subgroup.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Appendix A.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XIV.
-/

@[expose] public section

open TauCeti CategoryTheory
open scoped TensorProduct

namespace Functoriality

universe u

/-- **A maximal torus over an infinite field.** A connected reductive group over an infinite field `F` has a closed
subgroup over `F` that is a maximal torus over the algebraic closure of `F`. -/
theorem exists_isMaximalTorus_baseChange_of_infinite {F : Type u} [Field F] [Infinite F]
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} (hG : reductiveCommHopfAlgProperty F G) :
    ∃ I : HopfIdeal F G.obj, HopfIdeal.IsMaximalTorus (AlgebraicClosure F)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) I) := by
  let K := AlgebraicClosure F
  let B := G.centerQuotient
  let GK := FiniteTypeCommHopfAlgCat.baseChange (K := K) G
  have hGK : reductiveCommHopfAlgProperty K GK := hG.baseChange (K := K)
  obtain ⟨r, ⟨T⟩⟩ := SplitMaximalTorus.exists_nonempty_of_isAlgClosed (k := K) (H := GK.obj)
  -- The quotient by the center commutes with the extension of the field.
  let f := CommHopfAlgCat.baseChangeMap (K := K) G.centerQuotientι
  have hf : Function.Injective f.hom :=
    CommHopfAlgCat.baseChangeMap_injective _ G.faithfullyFlat_centerQuotientι.injective
  have hker : CommHopfAlgCat.kernelHopfIdeal f = CommHopfAlgCat.centerDefiningIdeal GK.obj := by
    rw [← CommHopfAlgCat.baseChangeHopfIdeal_kernelHopfIdeal, G.kernelHopfIdeal_centerQuotientι_eq,
      CommHopfAlgCat.baseChangeHopfIdeal_centerDefiningIdeal]
  let b := Module.finBasis F (Module.Dual F (Bialgebra.CotangentSpace F B))
  let e := Derivation.cotangentDualBaseChangeEquiv F K B
  obtain ⟨p, hp, h⟩ := exists_ne_zero_forall_map_identityComponent_centralizerHopfIdeal_eq_conjugate hGK T hf hker
    ((b.baseChange K).map e)
  -- An element of the Lie algebra over the infinite field `F` at which the polynomial does not vanish.
  obtain ⟨c, hc⟩ : ∃ c : Fin _ → F, MvPolynomial.eval (fun i ↦ algebraMap F K (c i)) p ≠ 0 := by
    by_contra! h0
    refine hp (MvPolynomial.funext_set (fun _ ↦ Set.range (algebraMap F K))
      (fun _ ↦ Set.infinite_range_of_injective (algebraMap F K).injective) fun x hx ↦ ?_)
    choose c hc using fun i ↦ hx i (Set.mem_univ i)
    rw [map_zero, ← h0 c]
    exact congrArg (fun y ↦ MvPolynomial.eval y p) (funext fun i ↦ (hc i).symm)
  have hv : ⇑(((b.baseChange K).map e).repr (e (1 ⊗ₜ b.equivFun.symm c))) = fun i ↦ algebraMap F K (c i) := by
    ext i
    rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      Module.Basis.baseChange_repr_tmul, ← b.equivFun_apply, LinearEquiv.apply_symm_apply,
      Algebra.algebraMap_eq_smul_one]
  obtain ⟨g, hg⟩ := h (e (1 ⊗ₜ b.equivFun.symm c)) (by rwa [hv])
  refine ⟨(HopfIdeal.identityComponent (H := B) (centralizerHopfIdeal B (b.equivFun.symm c))).map
    G.centerQuotientι.hom, ?_⟩
  rw [CommHopfAlgCat.baseChangeHopfIdeal_map, baseChangeHopfIdeal_identityComponent,
    baseChangeHopfIdeal_centralizerHopfIdeal]
  exact hg ▸ T.isMaximalTorus_definingIdeal.conjugate g

end Functoriality
