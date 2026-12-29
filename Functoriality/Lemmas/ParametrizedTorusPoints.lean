/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ParametrizedTorus

/-!
# Points of parametrized diagonalizable subgroups

Let `G` be an affine group over a field `F`, and let `π : K ⊗ A → K[M]` be a parametrization of a diagonalizable
subgroup of `G` over an extension `K` of `F`, as in `Functoriality/Lemmas/ParametrizedTorus.lean`. For a further
extension `Ω`, the points of the subgroup over `Ω` are the homomorphisms `M → Ωˣ`.

* `exists_comp_eq_and_forall_eq_iff`: for a subgroup that is defined over `F`, the point `p` of `G` over `Ω` belongs to
  the subgroup and corresponds to `φ` if and only if the evaluation of functions at `p` is `φ ∘ π`.
* `exists_forall_liftEquiv_conj_eq`: if two parametrizations differ by conjugation by a point and a renaming of the
  characters, then conjugation by a point over `Ω` carries the points of the one subgroup to the points of the other.
-/

@[expose] public section

open TauCeti WithConv
open scoped TensorProduct

namespace Functoriality

universe u

section TorusPoints

variable {F K Ω A B X : Type u} [Field F] [Field K] [Algebra F K] [CommRing Ω] [Algebra F Ω] [Algebra K Ω]
  [IsScalarTower F K Ω] [CommRing A] [HopfAlgebra F A] [CommRing B] [HopfAlgebra F B] [AddCommGroup X]
  {f : A →ₐc[F] B} {hK : Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[F] B))) = ⊤}
  {c : GroupLike K (K ⊗[F] B) ≃* Multiplicative X}

/-- **The points of a diagonalizable subgroup and the characters of its character group.** The point `p` of the group
over the extension `Ω` belongs to the subgroup and is given there by the character `φ` if and only if the evaluation at
`p` is the restriction of functions to the subgroup, followed by the evaluation of characters by `φ`. -/
theorem exists_comp_eq_and_forall_eq_iff (hf : Function.Surjective f) (φ : Multiplicative X →* Ω) (p : A →ₐ[F] Ω) :
    (∃ t : B →ₐ[F] Ω, t.comp (f : A →ₐ[F] B) = p ∧
      ∀ χ : GroupLike K (K ⊗[F] B), AlgHom.liftEquiv F K B Ω t χ.val = φ (c χ)) ↔
    ∀ x, AlgHom.liftEquiv F K A Ω p x = MonoidAlgebra.lift K Ω (Multiplicative X) φ (characterCoordinate f hK c x) := by
  -- the evaluation at a point of the subgroup
  have hcomp (t : B →ₐ[F] Ω) (x : K ⊗[F] A) : AlgHom.liftEquiv F K A Ω (t.comp (f : A →ₐ[F] B)) x =
      AlgHom.liftEquiv F K B Ω t (Bialgebra.TensorProduct.map (BialgHom.id K K) f x) := by
    induction x using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul a b => simp
  have hval (t : B →ₐ[F] Ω) (h : ∀ χ : GroupLike K (K ⊗[F] B), AlgHom.liftEquiv F K B Ω t χ.val = φ (c χ))
      (y : MonoidAlgebra K (GroupLike K (K ⊗[F] B))) :
      AlgHom.liftEquiv F K B Ω t (MonoidAlgebra.liftGroupLikeBialgHom y) =
        MonoidAlgebra.lift K Ω (Multiplicative X) φ (MonoidAlgebra.domCongr K K c y) := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | single χ a => simp [h]
  constructor
  · rintro ⟨t, rfl, ht⟩ x
    rw [hcomp, ← BialgHom.liftGroupLikeBialgHom_characterRestriction f hK, hval t ht]
    rfl
  · intro h
    have hker : RingHom.ker (f : A →ₐ[F] B).toRingHom ≤ RingHom.ker p.toRingHom := fun a ha ↦ by
      have h₀ : characterCoordinate f hK c (1 ⊗ₜ a) = 0 := by
        rw [characterCoordinate_eq_zero_iff]
        have ha' : f a = 0 := ha
        simp [ha']
      have h₁ := h (1 ⊗ₜ a)
      rw [h₀, map_zero] at h₁
      simpa using h₁
    obtain ⟨t, ht⟩ : ∃ t : B →ₐ[F] Ω, t.comp (f : A →ₐ[F] B) = p :=
      ⟨AlgHom.liftOfSurjective (f : A →ₐ[F] B) hf p hker, AlgHom.liftOfSurjective_comp ..⟩
    refine ⟨t, ht, fun χ ↦ ?_⟩
    obtain ⟨z, hz⟩ := BialgHom.characterRestriction_surjective hK hf (MonoidAlgebra.single χ 1)
    have h₁ := hcomp t z
    rw [ht, h, (BialgHom.characterRestriction_eq_iff f hK).mp hz] at h₁
    have h₂ : characterCoordinate f hK c z = MonoidAlgebra.single (c χ) 1 := by
      rw [characterCoordinate, reindexTorus_apply, hz, MonoidAlgebra.domCongr_single]
    rw [h₂] at h₁
    simpa using h₁.symm

end TorusPoints

section ConjPoints

variable {F K Ω A X₁ X₂ : Type u} [Field F] [Field K] [Algebra F K] [CommRing Ω] [Algebra F Ω] [Algebra K Ω]
  [IsScalarTower F K Ω] [CommRing A] [HopfAlgebra F A] [CommGroup X₁] [CommGroup X₂]
  {π₁ : K ⊗[F] A →ₐc[K] MonoidAlgebra K X₁} {π₂ : K ⊗[F] A →ₐc[K] MonoidAlgebra K X₂}

/-- **Conjugation carries the points of one parametrized subgroup to the points of the other.** Let `π₂` be the
parametrization `π₁` conjugated by a point, with characters renamed along `j`. Then there is a point `q` of the group
over the extension `Ω` such that conjugation by `q` carries the point of the first subgroup that is given by the
character `φ ∘ j` to the point of the second subgroup that is given by `φ`. -/
theorem exists_forall_liftEquiv_conj_eq {g : WithConv (K ⊗[F] A →ₐ[K] K)} {j : X₁ ≃* X₂}
    (hj : ∀ x, reindexTorus π₁ j (HopfAlgebra.pointConjugationAlgHom g x) = π₂ x) :
    ∃ q : WithConv (A →ₐ[F] Ω), ∀ (φ : X₂ →* Ω) (p : WithConv (A →ₐ[F] Ω)),
      (∀ x, AlgHom.liftEquiv F K A Ω p.ofConv x = MonoidAlgebra.lift K Ω X₁ (φ.comp j.toMonoidHom) (π₁ x)) →
        ∀ x, AlgHom.liftEquiv F K A Ω (q * p * q⁻¹).ofConv x = MonoidAlgebra.lift K Ω X₂ φ (π₂ x) := by
  let e := AlgHom.baseChangePointsMulEquiv (k := F) (K := K) (A := A) (R := Ω)
  refine ⟨e.symm (AlgHom.mapValue (Algebra.ofId K Ω) g), fun φ p hp x ↦ ?_⟩
  have h := HopfAlgebra.comp_pointConjugationAlgHom g (e p)
  have h' : AlgHom.liftEquiv F K A Ω (e.symm (AlgHom.mapValue (Algebra.ofId K Ω) g) * p *
      (e.symm (AlgHom.mapValue (Algebra.ofId K Ω) g))⁻¹).ofConv x =
        (e p).ofConv (HopfAlgebra.pointConjugationAlgHom g x) := by
    rw [← AlgHom.baseChangePointsMulEquiv_apply_ofConv, map_mul, map_mul, map_inv]
    refine Eq.trans ?_ (congrArg (fun q ↦ q.ofConv x) h).symm
    simp only [e, MulEquiv.apply_symm_apply]
  rw [h', ← hj, reindexTorus_apply]
  refine (hp _).trans ?_
  generalize π₁ (HopfAlgebra.pointConjugationAlgHom g x) = y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | single m a => simp

end ConjPoints

end Functoriality
