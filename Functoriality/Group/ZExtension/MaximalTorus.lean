/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
import Functoriality.Group.ZExtension.Characters
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import TauCeti.Algebra.AlgebraicGroup.Connected.Extension
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.GroupLike.Exact
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.Reductive.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Reductive.Solvable
import TauCeti.Algebra.AlgebraicGroup.Solvable.Extension
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Quotient
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Diagonalizable.Basic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Image

/-!
# Maximal tori along central extensions by tori

Let `1 → N → E → M → 1` be an exact sequence of affine groups over a field `k`, where `N` is a torus.

Over an algebraically closed field, an extension of a torus by a torus is a torus
(`torusCommHopfAlgProperty_of_kernel`). So the inverse image in `E` of a maximal torus of `M` is a maximal torus of `E`
(`isMaximalTorus_map`), and the image in `M` of a maximal torus of `E` is a maximal torus of `M`
(`isMaximalTorus_comap`).

Now let `k` be arbitrary with algebraic closure `K`, let `N` be central, and let `S ⊆ M` and `T ⊆ E` be tori over `k`
that are maximal over `K`. All maximal tori of `E_K` are conjugate, so there is a point `g` of `E(K)` such that
`g T g⁻¹` is the inverse image of `S`. The homomorphism `T → S` that maps `t` to the image of `g t g⁻¹` is surjective
with kernel `N`. So the characters of `S` can be pulled back to characters of `T`. The point `g` cannot be chosen over
`k` in general, so this map need not be equivariant for the Galois group, and it depends on `g`.

## Main definitions and results

* `IsCharacterPullback p S T e`: the homomorphism `e : X^*(S) → X^*(T)` between the characters over `K` is the pull-back
  of characters along `E → M` for some choice of `g`. Such homomorphisms can be composed (`IsCharacterPullback.comp`).
* `IsCharacterPullback.exists_mem_absoluteWeylGroup`: the pull-back of characters is unique up to elements of the Weyl
  group of `T`.
* `exists_characterMap_of_isShortExact`: the pull-back of characters exists, and it belongs to an exact sequence
  `0 → X^*(S) → X^*(T) → X^*(N) → 0`. The roots and the Weyl groups of `S` and `T` correspond to each other, and the
  pull-back is equivariant for the Galois group up to elements of the Weyl group of `T`.
* `baseChangeHopfIdeal_comap`: images of closed subgroups commute with extension of scalars.

As everywhere in the project, groups are given by their coordinate algebras, so all arrows are reversed: `E → M` is
`p : M ⟶ E`, and `N → E` is `i : E ⟶ N`. A closed subgroup is given by the Hopf ideal of the functions that vanish on
it, and for `S` and `T` the ideals have the same names as the subgroups.
-/

@[expose] public section

open CategoryTheory TauCeti
open HopfAlgebra TensorProduct WithConv

namespace Functoriality

universe u

section

variable {K : Type u} [Field K] [IsAlgClosed K] {Q G : FiniteTypeCommHopfAlgCat.{u, u} K}

/-- **An extension of a torus by a torus is a torus**, over an algebraically closed field. -/
theorem torusCommHopfAlgProperty_of_kernel (p : Q.obj ⟶ G.obj) (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hQ : torusCommHopfAlgProperty K Q)
    (hN : torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient G (CommHopfAlgCat.kernelHopfIdeal p))) :
    torusCommHopfAlgProperty K G := by
  have hQr := (reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation K Q).1 hQ.reductive
  have hNr := (reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation K _).1 hN.reductive
  have := hQr.1
  -- the extension is reductive
  have hG : reductiveCommHopfAlgProperty K G := by
    refine (reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation K G).2 ⟨?_, ?_, ?_⟩
    · exact CommHopfAlgCat.algebraSmooth_of_algebraSmooth_quotient_kernelHopfIdeal p hp hNr.1
    · exact hQr.2.1.of_kernel p hp hNr.2.1
    · have hle := FiniteTypeCommHopfAlgCat.kernelHopfIdeal_le_unipotentRadicalDefiningIdeal_of_eq_augmentation G Q
        hQr.2.2 p hp.injective
      rw [← FiniteTypeCommHopfAlgCat.sup_unipotentRadicalDefiningIdeal_eq_augmentation_of_torus G hN]
      exact (sup_eq_right.2 hle).symm
  -- it is solvable
  have := hQ.isCocomm K Q
  have := hN.isCocomm K _
  exact hG.torus_of_geometricallySolvable (geometricallySolvablePointsCommHopfAlgProperty_of_kernel K p
    (geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm K _)
    (geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm K _))

/-- **The inverse image of a maximal torus** under a surjective homomorphism whose kernel is a torus is a maximal
torus, over an algebraically closed field. -/
theorem isMaximalTorus_map (p : Q.obj ⟶ G.obj) (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hN : torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient G (CommHopfAlgCat.kernelHopfIdeal p)))
    {J : HopfIdeal K Q.obj} (hJ : HopfIdeal.IsMaximalTorus K Q.obj J) :
    HopfIdeal.IsMaximalTorus K G.obj (J.map p.hom) := by
  rw [HopfIdeal.isMaximalTorus_iff] at hJ ⊢
  refine ⟨?_, fun I hI hIJ ↦ ?_⟩
  · -- the inverse image is an extension of the torus by the kernel
    have h := CommHopfAlgCat.isShortExact_quotientMap p hp J
    refine torusCommHopfAlgProperty_of_kernel (Q := FiniteTypeCommHopfAlgCat.quotient Q J)
      (G := FiniteTypeCommHopfAlgCat.quotient G (J.map p.hom)) _ h.faithfullyFlat hJ.1 ?_
    exact (torusCommHopfAlgProperty K).prop_of_iso (ObjectProperty.isoMk _ h.kernelIso.symm) hN
  · -- the image of a larger torus is a torus that contains the given one
    have hle : (I.comap p.hom).map p.hom ≤ I := HopfIdeal.map_le_iff.2 fun _ ↦ HopfIdeal.mem_comap.1
    have hinj : Function.Injective (CommHopfAlgCat.quotientMap (I.comap p.hom) I p hle).hom :=
      CommHopfAlgCat.quotientMap_injective_of_comap_le _ _ _ _ (HopfIdeal.comap_toIdeal I p.hom).ge
    have h := hJ.2 (I.comap p.hom) (hI.of_injective (H := FiniteTypeCommHopfAlgCat.quotient Q (I.comap p.hom))
      (ObjectProperty.homMk (CommHopfAlgCat.quotientMap (I.comap p.hom) I p hle)) hinj) fun x hx ↦
        (HopfIdeal.mem_map_iff_of_faithfullyFlat p.hom hp).1 (hIJ (HopfIdeal.mem_comap.1 hx))
    exact HopfIdeal.map_le_iff.2 fun x hx ↦ HopfIdeal.mem_comap.1 (h hx)

/-- **The image of a maximal torus** under a surjective homomorphism whose kernel is a torus is a maximal torus, over an
algebraically closed field. -/
theorem isMaximalTorus_comap (p : Q.obj ⟶ G.obj) (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hN : torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient G (CommHopfAlgCat.kernelHopfIdeal p)))
    {I : HopfIdeal K G.obj} (hI : HopfIdeal.IsMaximalTorus K G.obj I) :
    HopfIdeal.IsMaximalTorus K Q.obj (I.comap p.hom) := by
  rw [HopfIdeal.isMaximalTorus_iff] at hI ⊢
  refine ⟨?_, fun J hJ hJI x hx ↦ ?_⟩
  · -- the image of a torus is a torus
    have hle : (I.comap p.hom).map p.hom ≤ I := HopfIdeal.map_le_iff.2 fun _ ↦ HopfIdeal.mem_comap.1
    have hinj : Function.Injective (CommHopfAlgCat.quotientMap (I.comap p.hom) I p hle).hom :=
      CommHopfAlgCat.quotientMap_injective_of_comap_le _ _ _ _ (HopfIdeal.comap_toIdeal I p.hom).ge
    exact hI.1.of_injective (H := FiniteTypeCommHopfAlgCat.quotient Q (I.comap p.hom))
      (ObjectProperty.homMk (CommHopfAlgCat.quotientMap (I.comap p.hom) I p hle)) hinj
  · -- the inverse image of a larger torus is a torus that contains the given one
    have h := CommHopfAlgCat.isShortExact_quotientMap p hp J
    have hJ' : torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient G (J.map p.hom)) :=
      torusCommHopfAlgProperty_of_kernel (Q := FiniteTypeCommHopfAlgCat.quotient Q J)
        (G := FiniteTypeCommHopfAlgCat.quotient G (J.map p.hom)) _ h.faithfullyFlat hJ
        ((torusCommHopfAlgProperty K).prop_of_iso (ObjectProperty.isoMk _ h.kernelIso.symm) hN)
    have hle := hI.2 (J.map p.hom) hJ' (HopfIdeal.map_le_iff.2 fun y hy ↦ HopfIdeal.mem_comap.1 (hJI hy))
    exact (HopfIdeal.mem_map_iff_of_faithfullyFlat p.hom hp).1 (hle (HopfIdeal.mem_comap.1 hx))

end

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {M E N : FiniteTypeCommHopfAlgCat.{u, u} k} {p : M ⟶ E}
  {i : E ⟶ N}

/-- The image of a closed subgroup commutes with extension of scalars. -/
theorem baseChangeHopfIdeal_comap (p : M.obj ⟶ E.obj) (I : HopfIdeal k E.obj) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (I.comap p.hom) =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I).comap (CommHopfAlgCat.baseChangeMap (K := K) p).hom := by
  have hle : (I.comap p.hom).map p.hom ≤ I := HopfIdeal.map_le_iff.2 fun _ ↦ HopfIdeal.mem_comap.1
  have hinj := CommHopfAlgCat.baseChangeMap_injective (K := K) (CommHopfAlgCat.quotientMap (I.comap p.hom) I p hle)
    (CommHopfAlgCat.quotientMap_injective_of_comap_le _ _ _ _ (HopfIdeal.comap_toIdeal I p.hom).ge)
  have h := congrArg (CommHopfAlgCat.baseChangeFunctor (K := K)).map
    (CommHopfAlgCat.mkQuotient_comp_quotientMap (I.comap p.hom) I p hle)
  rw [Functor.map_comp, Functor.map_comp] at h
  ext y
  rw [HopfIdeal.mem_comap, CommHopfAlgCat.mem_baseChangeHopfIdeal_iff, CommHopfAlgCat.mem_baseChangeHopfIdeal_iff,
    ← map_eq_zero_iff _ hinj]
  exact Eq.congr (congrArg (fun f ↦ f.hom y) h) rfl

/-- The kernel is a torus after extension of scalars. -/
private theorem torusCommHopfAlgProperty_kernel_baseChange (h : CommHopfAlgCat.IsShortExact p.hom i.hom)
    (hN : torusCommHopfAlgProperty k N) :
    torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := K) E)
      (CommHopfAlgCat.kernelHopfIdeal (CommHopfAlgCat.baseChangeMap (K := K) p.hom))) :=
  (torusCommHopfAlgProperty K).prop_of_iso (ObjectProperty.isoMk _ (h.baseChange K).kernelIso.symm) (hN.baseChange K)

/-- Let `E → M` be a surjective homomorphism with a torus as kernel, and let `S ⊆ M` and `T ⊆ E` be closed subgroups
that are maximal tori over an algebraically closed field `K`. Then `E → M` maps `g T g⁻¹` to `S` for some point `g` of
`E` over `K`. In terms of functions: the pullback to `E` of a function on `M` that vanishes on `S` vanishes on
`g T g⁻¹`. -/
private theorem exists_point_forall_eq_zero [IsAlgClosed K] (h : CommHopfAlgCat.IsShortExact p.hom i.hom)
    (hN : torusCommHopfAlgProperty k N) {S : HopfIdeal k M.obj} {T : HopfIdeal k E.obj}
    (hS : HopfIdeal.IsMaximalTorus K (FiniteTypeCommHopfAlgCat.baseChange (K := K) M).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) S))
    (hT : HopfIdeal.IsMaximalTorus K (FiniteTypeCommHopfAlgCat.baseChange (K := K) E).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T)) :
    ∃ g : WithConv (K ⊗[k] E.obj →ₐ[K] K), ∀ x,
      Bialgebra.TensorProduct.map (.id K K) (CommHopfAlgCat.mkQuotient M.obj S).hom x = 0 →
        Bialgebra.TensorProduct.map (.id K K) (CommHopfAlgCat.mkQuotient E.obj T).hom
          (pointConjugationAlgHom g (Bialgebra.TensorProduct.map (.id K K) p.hom.hom x)) = 0 := by
  have hK := h.baseChange K
  -- the inverse image of `S` is a maximal torus, and maximal tori are conjugate
  obtain ⟨g, hg⟩ := hT.exists_conjugate_eq (isMaximalTorus_map (Q := FiniteTypeCommHopfAlgCat.baseChange (K := K) M)
    (G := FiniteTypeCommHopfAlgCat.baseChange (K := K) E) (CommHopfAlgCat.baseChangeMap (K := K) p.hom)
    hK.faithfullyFlat (torusCommHopfAlgProperty_kernel_baseChange h hN) hS)
  refine ⟨g, fun x hx ↦ ?_⟩
  rw [← CommHopfAlgCat.hom_baseChangeMap, ← CommHopfAlgCat.mem_baseChangeHopfIdeal_iff] at hx
  rw [← CommHopfAlgCat.hom_baseChangeMap, ← CommHopfAlgCat.mem_baseChangeHopfIdeal_iff, ← HopfIdeal.mem_conjugate, hg]
  exact (HopfIdeal.mem_map_iff_of_faithfullyFlat _ hK.faithfullyFlat).2 hx

/-- **The inverse image of a maximal torus up to conjugation.** In the situation of `exists_point_forall_eq_zero`, let
`g` be any point such that `E → M` maps `g T g⁻¹` to `S`. Then `g T g⁻¹` is the inverse image of `S`. In terms of
functions: the pullback to `E` of a function `x` on `M` vanishes on `g T g⁻¹` exactly when `x` vanishes on `S`, and the
functions that vanish on `g T g⁻¹` lie in the ideal that is generated by such pullbacks. -/
private theorem eq_zero_iff_of_forall_eq_zero [IsAlgClosed K] (h : CommHopfAlgCat.IsShortExact p.hom i.hom)
    (hN : torusCommHopfAlgProperty k N) {S : HopfIdeal k M.obj} {T : HopfIdeal k E.obj}
    (hS : HopfIdeal.IsMaximalTorus K (FiniteTypeCommHopfAlgCat.baseChange (K := K) M).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) S))
    (hT : HopfIdeal.IsMaximalTorus K (FiniteTypeCommHopfAlgCat.baseChange (K := K) E).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T)) {g : WithConv (K ⊗[k] E.obj →ₐ[K] K)}
    (hg : ∀ x, Bialgebra.TensorProduct.map (.id K K) (CommHopfAlgCat.mkQuotient M.obj S).hom x = 0 →
      Bialgebra.TensorProduct.map (.id K K) (CommHopfAlgCat.mkQuotient E.obj T).hom
        (pointConjugationAlgHom g (Bialgebra.TensorProduct.map (.id K K) p.hom.hom x)) = 0) :
    (∀ x, Bialgebra.TensorProduct.map (.id K K) (CommHopfAlgCat.mkQuotient E.obj T).hom
      (pointConjugationAlgHom g (Bialgebra.TensorProduct.map (.id K K) p.hom.hom x)) = 0 ↔
        Bialgebra.TensorProduct.map (.id K K) (CommHopfAlgCat.mkQuotient M.obj S).hom x = 0) ∧
    ∀ y : K ⊗[k] E.obj,
      Bialgebra.TensorProduct.map (.id K K) (CommHopfAlgCat.mkQuotient E.obj T).hom (pointConjugationAlgHom g y) = 0 →
        y ∈ Ideal.span (Bialgebra.TensorProduct.map (.id K K) p.hom.hom ''
          {x | Bialgebra.TensorProduct.map (.id K K) (CommHopfAlgCat.mkQuotient M.obj S).hom x = 0}) := by
  have hK := h.baseChange K
  have h₁ (y : K ⊗[k] E.obj) : Bialgebra.TensorProduct.map (.id K K) (CommHopfAlgCat.mkQuotient E.obj T).hom
      (pointConjugationAlgHom g y) = 0 ↔ y ∈ (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T).conjugate g := by
    rw [HopfIdeal.mem_conjugate, CommHopfAlgCat.mem_baseChangeHopfIdeal_iff, CommHopfAlgCat.hom_baseChangeMap]
  have h₂ (x : K ⊗[k] M.obj) : Bialgebra.TensorProduct.map (.id K K) (CommHopfAlgCat.mkQuotient M.obj S).hom x = 0 ↔
      x ∈ CommHopfAlgCat.baseChangeHopfIdeal (K := K) S := by
    rw [CommHopfAlgCat.mem_baseChangeHopfIdeal_iff, CommHopfAlgCat.hom_baseChangeMap]
  -- the inverse image of `S` is a torus that contains the maximal torus `g T g⁻¹`
  have hle : (CommHopfAlgCat.baseChangeHopfIdeal (K := K) S).map (CommHopfAlgCat.baseChangeMap (K := K) p.hom).hom ≤
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T).conjugate g := HopfIdeal.map_le_iff.2 fun x hx ↦ by
    rw [CommHopfAlgCat.hom_baseChangeMap]
    exact (h₁ _).1 (hg x ((h₂ x).2 hx))
  have hmap := isMaximalTorus_map (Q := FiniteTypeCommHopfAlgCat.baseChange (K := K) M)
    (G := FiniteTypeCommHopfAlgCat.baseChange (K := K) E) (CommHopfAlgCat.baseChangeMap (K := K) p.hom)
    hK.faithfullyFlat (torusCommHopfAlgProperty_kernel_baseChange h hN) hS
  have heq := le_antisymm (((HopfIdeal.isMaximalTorus_iff _ _ _).1 (hT.conjugate g)).2 _ hmap.torus hle) hle
  refine ⟨fun x ↦ ?_, fun y hy ↦ ?_⟩
  · rw [h₁, h₂, heq, ← CommHopfAlgCat.hom_baseChangeMap]
    exact HopfIdeal.mem_map_iff_of_faithfullyFlat _ hK.faithfullyFlat
  · rw [h₁, heq, ← HopfIdeal.mem_toIdeal, HopfIdeal.map_toIdeal, CommHopfAlgCat.hom_baseChangeMap] at hy
    have h₃ : {x : K ⊗[k] M.obj | Bialgebra.TensorProduct.map (.id K K) (CommHopfAlgCat.mkQuotient M.obj S).hom x = 0} =
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) S).toIdeal := Set.ext h₂
    rw [h₃]
    exact hy

/-- **Pull-backs of characters.** Let `E → M` be a homomorphism of affine groups over a field `k`, given by `p : M ⟶ E`,
let `S ⊆ M` and `T ⊆ E` be closed subgroups, and write `X^*` for the characters over the algebraic closure of `k`. A
homomorphism `e : X^*(S) → X^*(T)` is a *pull-back of characters along* `E → M` if there is a point `g` of `E` over the
algebraic closure such that `E → M` maps `g T g⁻¹` to `S`, and such that `e χ` is the character of `T` that maps `t` to
the value of `χ` at the image of `g t g⁻¹`.

The homomorphism `ψ` in the definition is the map between the coordinate rings that belongs to this homomorphism
`T → S`. The point `g` is there because `S` and `T` are given independently of each other. For maximal tori and a
surjective homomorphism with a torus as kernel such pull-backs exist (`exists_characterMap_of_isShortExact`), and they
are unique up to the Weyl group (`IsCharacterPullback.exists_mem_absoluteWeylGroup`). -/
def IsCharacterPullback (p : M ⟶ E) (S : HopfIdeal k M.obj) (T : HopfIdeal k E.obj)
    (e : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient M.obj S) →*
      CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient E.obj T)) : Prop :=
  ∃ (g : WithConv (AlgebraicClosure k ⊗[k] E.obj →ₐ[AlgebraicClosure k] AlgebraicClosure k))
    (ψ : AlgebraicClosure k ⊗[k] CommHopfAlgCat.quotient M.obj S →ₐc[AlgebraicClosure k]
      AlgebraicClosure k ⊗[k] CommHopfAlgCat.quotient E.obj T),
    (∀ x,
      ψ (Bialgebra.TensorProduct.map (.id (AlgebraicClosure k) (AlgebraicClosure k))
        (CommHopfAlgCat.mkQuotient M.obj S).hom x) =
      Bialgebra.TensorProduct.map (.id (AlgebraicClosure k) (AlgebraicClosure k))
        (CommHopfAlgCat.mkQuotient E.obj T).hom (pointConjugationAlgHom g
          (Bialgebra.TensorProduct.map (.id (AlgebraicClosure k) (AlgebraicClosure k)) p.hom.hom x))) ∧
    ψ.mapGroupLike = e

omit K N p i [Field K] [Algebra k K] E in
/-- The identity is a pull-back of characters along the identity homomorphism. -/
theorem isCharacterPullback_id (T : HopfIdeal k M.obj) : IsCharacterPullback (𝟙 M) T T (.id _) := by
  refine ⟨1, .id _ _, fun x ↦ ?_, BialgHom.mapGroupLike_id⟩
  have h : Bialgebra.TensorProduct.map (.id (AlgebraicClosure k) (AlgebraicClosure k)) (𝟙 M : M ⟶ M).hom.hom x = x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, hx, hy]
  rw [BialgHom.id_apply, pointConjugationAlgHom_one, AlgHom.id_apply, h]

omit K N i [Field K] [Algebra k K] in
/-- **Pull-backs of characters can be composed.** Let `E' → E → M` be homomorphisms of affine groups, where `E' → E` is
surjective. The composition of a pull-back of characters along `E → M` and one along `E' → E` is a pull-back of
characters along `E' → M`. -/
theorem IsCharacterPullback.comp {E' : FiniteTypeCommHopfAlgCat.{u, u} k} {p' : E ⟶ E'}
    (hp' : Function.Injective p'.hom.hom) {S : HopfIdeal k M.obj} {T : HopfIdeal k E.obj} {T' : HopfIdeal k E'.obj}
    {e : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient M.obj S) →*
      CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient E.obj T)}
    {e' : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient E.obj T) →*
      CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient E'.obj T')}
    (he : IsCharacterPullback p S T e) (he' : IsCharacterPullback p' T T' e') :
    IsCharacterPullback (p ≫ p') S T' (e'.comp e) := by
  obtain ⟨g, ψ, hψ, rfl⟩ := he
  obtain ⟨g', ψ', hψ', rfl⟩ := he'
  -- the point `g` of `E` is the image of a point of `E'`
  obtain ⟨g₁, rfl⟩ := CommHopfAlgCat.mapDomain_surjective_of_injective (AlgebraicClosure k)
    (CommHopfAlgCat.baseChangeMap (K := AlgebraicClosure k) p'.hom) (CommHopfAlgCat.baseChangeMap_injective _ hp') g
  rw [CommHopfAlgCat.hom_baseChangeMap] at hψ
  refine ⟨g₁ * g', ψ'.comp ψ, fun x ↦ ?_, BialgHom.mapGroupLike_comp _ _⟩
  have hc : Bialgebra.TensorProduct.map (.id (AlgebraicClosure k) (AlgebraicClosure k)) (p ≫ p').hom.hom x =
      Bialgebra.TensorProduct.map (.id (AlgebraicClosure k) (AlgebraicClosure k)) p'.hom.hom
        (Bialgebra.TensorProduct.map (.id (AlgebraicClosure k) (AlgebraicClosure k)) p.hom.hom x) := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  rw [BialgHom.comp_apply, hψ, hψ', hc, pointConjugationAlgHom_mul, AlgHom.comp_apply]
  exact congrArg _ (congrArg _ (AlgHom.congr_fun (BialgHom.comp_pointConjugationAlgHom_mapDomain
    (Bialgebra.TensorProduct.map (.id (AlgebraicClosure k) (AlgebraicClosure k)) p'.hom.hom) g₁) _))

/-- **Pull-backs of characters are unique up to the Weyl group.** Let `1 → N → E → M → 1` be an exact sequence of affine
groups over `k`, where `N` is a torus, and let `S ⊆ M` and `T ⊆ E` be tori over `k` that are maximal over the algebraic
closure. Then two pull-backs of characters `X^*(S) → X^*(T)` along `E → M` differ by an element of the absolute Weyl
group of `T`. -/
theorem IsCharacterPullback.exists_mem_absoluteWeylGroup (h : CommHopfAlgCat.IsShortExact p.hom i.hom)
    (hN : torusCommHopfAlgProperty k N) {S : HopfIdeal k M.obj} {T : HopfIdeal k E.obj}
    (hSm : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) M).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) S))
    (hTm : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) E).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T))
    (hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient E T))
    {e e' : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient M.obj S) →*
      CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient E.obj T)}
    (he : IsCharacterPullback p S T e) (he' : IsCharacterPullback p S T e') :
    ∃ w ∈ T.absoluteWeylGroup hT, ∀ χ, e' χ = w (e χ) := by
  obtain ⟨g, ψ, hψ, rfl⟩ := he
  obtain ⟨g', ψ', hψ', rfl⟩ := he'
  rw [HopfIdeal.absoluteWeylGroup_def]
  exact exists_mem_weylGroup_mapGroupLike_eq_apply hψ _ (CommHopfAlgCat.mkQuotient_surjective M.obj S)
    (CommHopfAlgCat.mkQuotient_surjective E.obj T) (eq_zero_iff_of_forall_eq_zero h hN hSm hTm fun x hx ↦
      (hψ x).symm.trans (by rw [hx, map_zero])).2 hψ'

omit N i in
/-- The composition of a pull-back of characters with an element of the absolute Weyl group is a pull-back of
characters. -/
theorem IsCharacterPullback.comp_of_mem_absoluteWeylGroup {S : HopfIdeal k M.obj} {T : HopfIdeal k E.obj}
    (hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient E T))
    {e : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient M.obj S) →*
      CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient E.obj T)}
    (he : IsCharacterPullback p S T e)
    {w : MulAut (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient E.obj T))}
    (hw : w ∈ T.absoluteWeylGroup hT) : IsCharacterPullback p S T (w.toMonoidHom.comp e) := by
  obtain ⟨g, ψ, hψ, rfl⟩ := he
  rw [HopfIdeal.absoluteWeylGroup_def] at hw
  obtain ⟨g', ψ', hψ', h⟩ := exists_mapGroupLike_eq_of_mem_weylGroup hψ _
    (CommHopfAlgCat.mkQuotient_surjective E.obj T) hw
  exact ⟨g', ψ', hψ', MonoidHom.ext h⟩

/-- **Characters of maximal tori along a central extension by a torus.** Let `1 → N → E → M → 1` be an exact sequence of
affine groups over `k`, where `N` is a torus and central in `E`. Let `S ⊆ M` and `T ⊆ E` be tori over `k` that are
maximal over the algebraic closure of `k`, and write `X^*` for the characters over the algebraic closure. Then `N` is
contained in `T`, and there is a pull-back `e : X^*(S) → X^*(T)` of characters along `E → M` with the following
properties.

* The sequence `0 → X^*(S) → X^*(T) → X^*(N) → 0` of `e` and the restriction of characters is exact.
* The absolute roots of `T` are the images of the absolute roots of `S`.
* Every element of the absolute Weyl group of `T` preserves the image of `e` and acts on it as an element of the
  absolute Weyl group of `S`.
* The map `e` is equivariant for the Galois group up to elements of the absolute Weyl group of `T`. -/
theorem exists_characterMap_of_isShortExact (h : CommHopfAlgCat.IsShortExact p.hom i.hom)
    (hc : (CommHopfAlgCat.kernelHopfIdeal p.hom).IsCentral) (hN : torusCommHopfAlgProperty k N)
    {S : HopfIdeal k M.obj} {T : HopfIdeal k E.obj}
    (hSm : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) M).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) S))
    (hTm : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) E).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T))
    (hS : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient M S))
    (hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient E T)) :
    ∃ (e : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient M.obj S) →*
        CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient E.obj T))
      (r : CommHopfAlgCat.quotient E.obj T ⟶ N.obj),
      IsCharacterPullback p S T e ∧ CommHopfAlgCat.mkQuotient E.obj T ≫ r = i.hom ∧
      Function.Injective e ∧ Function.Surjective (CommHopfAlgCat.geometricCharacterMap r) ∧
      e.range = (CommHopfAlgCat.geometricCharacterMap r).ker ∧
      (∀ χ, Additive.ofMul χ ∈ T.absoluteRoots hT ↔ ∃ χ₀, Additive.ofMul χ₀ ∈ S.absoluteRoots hS ∧ e χ₀ = χ) ∧
      (∀ w ∈ T.absoluteWeylGroup hT, ∃ w₀ ∈ S.absoluteWeylGroup hS, ∀ χ, e (w₀ χ) = w (e χ)) ∧
      ∀ σ : Field.absoluteGaloisGroup k, ∃ w ∈ T.absoluteWeylGroup hT, ∀ χ, σ • e χ = w (e (σ • χ)) := by
  -- the inverse image of `S` is conjugate to `T`, and the homomorphism `ψ` belongs to `T → S`
  obtain ⟨g, hg₀⟩ := exists_point_forall_eq_zero h hN hSm hTm
  obtain ⟨hg, hker⟩ := eq_zero_iff_of_forall_eq_zero h hN hSm hTm hg₀
  have hq₀ := CommHopfAlgCat.mkQuotient_surjective M.obj S
  have hq := CommHopfAlgCat.mkQuotient_surjective E.obj T
  obtain ⟨ψ, hψ, hψq⟩ := exists_injective_bialgHom
    (φ := Bialgebra.TensorProduct.map (.id (AlgebraicClosure k) (AlgebraicClosure k)) p.hom.hom)
    (q₀ := Bialgebra.TensorProduct.map (.id (AlgebraicClosure k) (AlgebraicClosure k))
      (CommHopfAlgCat.mkQuotient M.obj S).hom)
    (q := Bialgebra.TensorProduct.map (.id (AlgebraicClosure k) (AlgebraicClosure k))
      (CommHopfAlgCat.mkQuotient E.obj T).hom)
    (Algebra.TensorProduct.map_surjective (AlgHom.id _ _) (CommHopfAlgCat.mkQuotient M.obj S).hom.toAlgHom
      Function.surjective_id hq₀) hg
  -- the coordinate rings of the three tori are spanned by characters
  have hspanS := (hS.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top
  have hspanT := (hT.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top
  have hspanN := (hN.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top
  -- the exact sequence over the algebraic closure, with a central and smooth kernel
  have hK := h.baseChange (AlgebraicClosure k)
  have hcK : (CommHopfAlgCat.kernelHopfIdeal
      (CommHopfAlgCat.baseChangeMap (K := AlgebraicClosure k) p.hom)).IsCentral := by
    rw [← CommHopfAlgCat.baseChangeHopfIdeal_kernelHopfIdeal]
    exact CommHopfAlgCat.isCentral_baseChangeHopfIdeal hc
  have hsK : Algebra.Smooth (AlgebraicClosure k) (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange E.obj)
      (CommHopfAlgCat.kernelHopfIdeal (CommHopfAlgCat.baseChangeMap (K := AlgebraicClosure k) p.hom))) :=
    reductiveCommHopfAlgProperty.smooth (torusCommHopfAlgProperty_kernel_baseChange h hN).reductive
  have hpK : CommHopfAlgCat.baseChangeMap (K := AlgebraicClosure k) p.hom = _root_.CommHopfAlgCat.ofHom
      (Bialgebra.TensorProduct.map (.id (AlgebraicClosure k) (AlgebraicClosure k)) p.hom.hom) := by
    rw [← CommHopfAlgCat.hom_baseChangeMap, _root_.CommHopfAlgCat.ofHom_hom]
  have hiK : CommHopfAlgCat.baseChangeMap (K := AlgebraicClosure k) i.hom = _root_.CommHopfAlgCat.ofHom
      (Bialgebra.TensorProduct.map (.id (AlgebraicClosure k) (AlgebraicClosure k)) i.hom.hom) := by
    rw [← CommHopfAlgCat.hom_baseChangeMap, _root_.CommHopfAlgCat.ofHom_hom]
  rw [hpK] at hcK hsK hK
  rw [hiK] at hK
  obtain ⟨r, hr, hexact⟩ := exists_isShortExact_bialgHom hψq hq₀ hq h.surjective hK hcK hψ hker
  refine ⟨ψ.mapGroupLike, _root_.CommHopfAlgCat.ofHom r, ⟨g, ψ, hψq, rfl⟩,
    _root_.CommHopfAlgCat.hom_ext (BialgHom.ext hr), BialgHom.mapGroupLike_injective hψ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [CommHopfAlgCat.geometricCharacterMap_eq_mapGroupLike, CommHopfAlgCat.hom_baseChangeMap]
    exact ((DiagonalizableGroup.isShortExact_iff_mapGroupLike hspanS hspanT hspanN _ _).1 hexact).2.1
  · rw [CommHopfAlgCat.geometricCharacterMap_eq_mapGroupLike, CommHopfAlgCat.hom_baseChangeMap]
    exact ((DiagonalizableGroup.isShortExact_iff_mapGroupLike hspanS hspanT hspanN _ _).1 hexact).2.2
  · intro χ
    rw [HopfIdeal.mem_absoluteRoots_iff, toMul_ofMul,
      nontrivialAdjointWeights_eq_image_mapGroupLike hψq hspanS hspanT hψ hK.faithfullyFlat hcK hsK]
    exact exists_congr fun χ₀ ↦ and_congr_left fun _ ↦ (S.mem_absoluteRoots_iff hS).symm
  · intro w hw
    rw [HopfIdeal.absoluteWeylGroup_def] at hw ⊢
    exact exists_mem_weylGroup_mapGroupLike_eq hψq hspanS hspanT hq₀ hq hψ hw
  · intro σ
    rw [HopfIdeal.absoluteWeylGroup_def]
    obtain ⟨w, hw, h₁⟩ := exists_mem_weylGroup_smul_mapGroupLike_eq hψq hspanT hq₀ hq hker
      (Field.absoluteGaloisGroup.toAlgEquiv σ)
    refine ⟨w, hw, fun χ ↦ ?_⟩
    -- the action of `Field.absoluteGaloisGroup k` is the one of the automorphisms of the algebraic closure
    have hσ {A : Type u} [CommRing A] [HopfAlgebra k A]
        (χ : GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)) :
        σ • χ = Field.absoluteGaloisGroup.toAlgEquiv σ • χ := by
      rw [← AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike, MulEquiv.symm_apply_apply]
    rw [hσ, hσ]
    exact h₁ χ

end

end Functoriality
