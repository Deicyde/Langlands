/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Transport
public import Functoriality.Statement
import Functoriality.Dual.PinnedIsoExistence

/-!
# The main theorem does not depend on the choice of the dual groups

The main theorem takes dual groups of `G` and `H` as data. Here they are replaced by other dual groups of the same root
data, along pinned isomorphisms `e : PinnedIso Gd Gd'` and `e' : PinnedIso Hd Hd'`. An L-homomorphism `r` becomes
`LHom.congr e e' r`.

## Main results

* `IsSatakeParameter.toLHom`: Satake parameters correspond to each other under a pinned isomorphism.
* `goodPlaces_congr`: the good places stay the same.
* `isFunctorialLift_congr_iff`: a representation is a functorial lift along `LHom.congr e e' r` exactly when it is one
  along `r`.
* `exists_lHom_equiv_isFunctorialLift_iff`: for any two choices of the dual groups, the L-homomorphisms correspond to
  each other, and corresponding L-homomorphisms have the same functorial lifts. This uses that pinned isomorphisms
  exist.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology SemidirectProduct

namespace Functoriality

open DualGroup

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {Gd Gd' : DualGroup D} {Hd Hd' : DualGroup D'}
  {v : Place k F}

/-- The value of a function `a` on the dual group at the point of the maximal torus given by `τ` is the value of `τ` at
the restriction of `a` to the maximal torus. -/
theorem DualGroup.torusPoint_apply (Gd : DualGroup D) (τ : Multiplicative Y →* ℂˣ) (a : Gd.coord) :
    (Gd.torusPoint τ).ofConv a = DiagonalizableGroup.point (R := ℂ) τ (Gd.torusRestriction a) := by
  have h : DiagonalizableGroup.point (R := ℂ) (τ.comp (AddEquiv.toMultiplicative Gd.charEquiv.symm).toMonoidHom) =
      (DiagonalizableGroup.point (R := ℂ) τ).comp (MonoidAlgebra.mapDomainBialgHom ℂ
        (AddEquiv.toMultiplicative Gd.charEquiv.symm).toMonoidHom : _ →ₐ[ℂ] _) :=
    MonoidAlgebra.algHom_ext (fun x ↦ by simp) (Subsingleton.elim _ _)
  have h' : Gd.torusPoint τ = BialgHom.mapDomain Gd.pinning.torus.coordinateMap.hom
      (toConv (DiagonalizableGroup.point (τ.comp (AddEquiv.toMultiplicative Gd.charEquiv.symm).toMonoidHom))) :=
    rfl
  rw [h', BialgHom.mapDomain_apply]
  exact DFunLike.congr_fun h (Gd.pinning.torus.coordinateMap.hom a)

/-- A pinned isomorphism maps a point of the maximal torus to the point with the same values on the characters `Y`. -/
theorem DualGroup.PinnedIso.mapDomain_torusPoint (e : PinnedIso Gd Gd') (τ : Multiplicative Y →* ℂˣ) :
    BialgHom.mapDomain e.coordIso.hom.hom (Gd.torusPoint τ) = Gd'.torusPoint τ := by
  refine WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)
  rw [Gd'.torusPoint_apply, ← e.torusRestriction_coordIso, ← Gd.torusPoint_apply, BialgHom.mapDomain_apply]
  rfl

variable [IsGlobalFunctionField k F]

/-- **Satake parameters** correspond to each other under a pinned isomorphism. -/
theorem IsSatakeParameter.toLHom {Φ : GeometricFrobenius v} {W : Type} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (Points G v.Completion) W} {x : Gd.LGroup k} (hx : IsSatakeParameter Gd Φ σ x)
    (e : PinnedIso Gd Gd') : IsSatakeParameter Gd' Φ σ ((e.toLHom k).toMonoidHom x) := by
  obtain ⟨B, χ, τ, hB, hχ, hS, ⟨g, rfl⟩, hτ⟩ := hx.exists_principalSeries
  refine ⟨hx.exists_fixed, B, χ, τ, hB, hχ, hS, ⟨BialgHom.mapDomain e.coordIso.hom.hom g, ?_⟩, hτ⟩
  simp only [map_mul, map_inv, PinnedIso.toLHom_inl, PinnedIso.toLHom_inr, e.mapDomain_torusPoint]

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ (Points G (Adele k F)) V} {π' : Representation ℂ (Points H (Adele k F)) V'}

/-- The Satake parameters of the local components of `π` correspond to each other under a pinned isomorphism. -/
theorem IsSatakeParameterAt.toLHom {Φ : GeometricFrobenius v} {x : Gd.LGroup k} (hx : IsSatakeParameterAt Gd π Φ x)
    (e : PinnedIso Gd Gd') : IsSatakeParameterAt Gd' π Φ ((e.toLHom k).toMonoidHom x) := by
  obtain ⟨W, _, _, σ, hσ, h⟩ := hx
  exact ⟨W, _, _, σ, hσ, h.toLHom e⟩

/-- The good places do not depend on the choice of the dual groups. -/
theorem goodPlaces_congr (e : PinnedIso Gd Gd') (e' : PinnedIso Hd Hd') (r : LHom k Gd Hd) :
    goodPlaces (LHom.congr e e' r) π = goodPlaces r π := by
  have h {Gd Gd' : DualGroup D} {Hd Hd' : DualGroup D'} (e : PinnedIso Gd Gd') (e' : PinnedIso Hd Hd')
      (r : LHom k Gd Hd) : goodPlaces r π ⊆ goodPlaces (LHom.congr e e' r) π := fun v hv ↦
    { source := hv.source
      target := hv.target
      lHom w hw := by simp [hv.lHom w hw]
      exists_fixed := hv.exists_fixed }
  refine (Set.Subset.antisymm (h e e' r) ?_).symm
  simpa [← LHom.congr_symm] using h e.symm e'.symm (LHom.congr e e' r)

/-- A functorial lift stays a functorial lift when the dual groups are replaced along pinned isomorphisms. -/
theorem IsFunctorialLift.congr {P : PinnedForm k H} {r : LHom k Gd Hd} (h : IsFunctorialLift P r π π')
    (e : PinnedIso Gd Gd') (e' : PinnedIso Hd Hd') : IsFunctorialLift P (LHom.congr e e' r) π π' where
  isAutomorphic := h.isAutomorphic
  isAdmissible := h.isAdmissible
  exists_fixed := by
    rw [goodPlaces_congr]
    exact h.exists_fixed
  exists_parameter v hv Φ := by
    rw [goodPlaces_congr] at hv
    obtain ⟨x, hx⟩ := h.exists_parameter v hv Φ
    exact ⟨_, hx.toLHom e⟩
  map_parameter v hv Φ x hx := by
    rw [goodPlaces_congr] at hv
    exact (h.map_parameter v hv Φ _ (hx.toLHom e.symm)).toLHom e'

/-- **The conclusion of the main theorem does not depend on the choice of the dual groups.** -/
theorem isFunctorialLift_congr_iff {P : PinnedForm k H} {r : LHom k Gd Hd} (e : PinnedIso Gd Gd')
    (e' : PinnedIso Hd Hd') : IsFunctorialLift P (LHom.congr e e' r) π π' ↔ IsFunctorialLift P r π π' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.congr e e'⟩
  simpa [← LHom.congr_symm] using h.congr e.symm e'.symm

/-- **The main theorem does not depend on the choice of the dual groups.** For any two choices the L-homomorphisms
correspond to each other, and corresponding L-homomorphisms have the same functorial lifts. -/
theorem exists_lHom_equiv_isFunctorialLift_iff (P : PinnedForm k H) (Gd Gd' : DualGroup D) (Hd Hd' : DualGroup D') :
    ∃ Θ : LHom k Gd Hd ≃ LHom k Gd' Hd', ∀ (r : LHom k Gd Hd) {V V' : Type} [AddCommGroup V] [Module ℂ V]
      [AddCommGroup V'] [Module ℂ V'] (π : Representation ℂ (Points G (Adele k F)) V)
      (π' : Representation ℂ (Points H (Adele k F)) V'),
      IsFunctorialLift P (Θ r) π π' ↔ IsFunctorialLift P r π π' :=
  ⟨LHom.congr (pinnedIso Gd Gd') (pinnedIso Hd Hd'), by intros; exact isFunctorialLift_congr_iff _ _⟩

end Functoriality
