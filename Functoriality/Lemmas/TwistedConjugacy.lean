/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Divisible
public import Mathlib.GroupTheory.FixedPointFree
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.ComponentGroup
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.Algebra.Group.TypeTags.IntDual
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.GroupTheory.Divisible.Basic

/-!
# Twisted conjugacy in a group whose identity component is a torus

Let `J` be an affine algebraic group over an algebraically closed field `k` whose identity component is a torus, and let
`θ` be an endomorphism of `J`. If `θ` fixes only finitely many points of `J(k)` and only the identity of the component
group `π₀(J)`, then every point of `J(k)` has the form `x⁻¹ * θ x` (`exists_inv_mul_mapDomain_eq`). In other words,
`J(k)` is a single class for the twisted conjugation `g ↦ x⁻¹ * g * θ x`. The characteristic of `k` is arbitrary, and
`θ` need not be bijective.

The same holds for a closed subgroup `J` of an affine algebraic group `G` and an endomorphism of `G` that maps `J` into
itself (`exists_mem_inv_mul_mapDomain_eq`). If `J(k)` is a subgroup of an abstract group and `θ` is the conjugation by
an element `s` of this group, then the result says that every element of the coset `J(k) * s` is conjugate to `s` under
`J(k)` (`exists_mem_conj_eq_mul`). This is used for Theorem 16.10, where `J` is a centralizer in the dual group and `s`
is an element of the L-group that normalizes `J`.

*Proof.* The points of a torus are the homomorphisms `χ : X → kˣ`, where `X` is a free abelian group of finite rank, and
`θ` is the composition with an endomorphism `φ` of `X`. Suppose that `φ - 1` is not injective. Then the transpose of
`φ - 1` is not injective either, so there is a homomorphism `l ≠ 0` from `X` to `ℤ` with `l ∘ φ = l`, and the points
`x ↦ u ^ l x` with `u ∈ kˣ` are infinitely many fixed points of `θ`. So `φ - 1` is injective. Since the group `kˣ` is
divisible, every homomorphism `χ : X → kˣ` extends along `φ - 1`, which means that it has the form `ψ⁻¹ * (ψ ∘ φ)`. This
is the result for tori (`exists_inv_mul_mapDomain_eq_of_torus`). In general, the map `q ↦ q⁻¹ * θ q` is injective on the
finite group `π₀(J)`, so it is surjective. Therefore every point of `J` is twisted conjugate to a point of the identity
component, for which the result is known (`exists_inv_mul_map_eq_of_ker`).
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FiniteTypeCommHopfAlgCat WithConv
open MonoidHom (FixedPointFree)

namespace Functoriality

/-! ### Abstract groups -/

/-- Let `θ` be an endomorphism of a group `G`, and let `π` be a homomorphism from `G` onto a finite group `Q` such that
`θ` induces an endomorphism `θ'` of `Q` that fixes only `1`. If every element of the kernel of `π` has the form
`x⁻¹ * θ x` with `x` in `G`, then every element of `G` has this form. -/
theorem exists_inv_mul_map_eq_of_ker {G Q : Type*} [Group G] [Group Q] [Finite Q] {π : G →* Q}
    (hπ : Function.Surjective π) {θ : G →* G} {θ' : Q →* Q} (h : ∀ g, π (θ g) = θ' (π g)) (hθ' : FixedPointFree θ')
    (hker : ∀ n ∈ π.ker, ∃ x, x⁻¹ * θ x = n) (g : G) : ∃ x, x⁻¹ * θ x = g := by
  -- a twisted conjugation by `x` moves `g` into the kernel
  obtain ⟨q, hq⟩ := hθ'.commutatorMap_surjective (π g)
  obtain ⟨x, hx⟩ := hπ q⁻¹
  obtain ⟨y, hy⟩ := hker (x * g * (θ x)⁻¹) (by simp [MonoidHom.mem_ker, h, hx, ← hq, div_eq_mul_inv])
  refine ⟨y * x, ?_⟩
  rw [map_mul, mul_inv_rev, mul_assoc, ← mul_assoc y⁻¹, hy]
  group

/-- **An endomorphism of a torus with finitely many fixed points**, in terms of characters. Let `X` be a free abelian
group of finite rank, `φ` an endomorphism of `X`, and `D` an infinite divisible abelian group. If only finitely many
homomorphisms `χ : X → D` satisfy `χ ∘ φ = χ`, then every homomorphism from `X` to `D` has the form `ψ⁻¹ * (ψ ∘ φ)`. -/
theorem exists_inv_mul_comp_eq {X D : Type*} [CommGroup X] [Module.Free ℤ (Additive X)] [Module.Finite ℤ (Additive X)]
    [CommGroup D] [Infinite D] [IsRootableBy D ℕ] {φ : X →* X} (hφ : {χ : X →* D | χ.comp φ = χ}.Finite) (χ : X →* D) :
    ∃ ψ : X →* D, ψ⁻¹ * ψ.comp φ = χ := by
  set f : Additive X →ₗ[ℤ] Additive X := φ.toAdditive.toIntLinearMap - LinearMap.id with hf
  -- if `φ - 1` is not injective, then some `l ≠ 0` satisfies `l ∘ φ = l`, and the `x ↦ u ^ l x` are fixed by `φ`
  have hker : LinearMap.ker f = ⊥ := by
    by_contra hker
    obtain ⟨l, hl, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.det_eq_zero_iff_ker_ne_bot.mp
      ((LinearMap.det_dualMap f).trans (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker)))
    obtain ⟨x, hx⟩ : ∃ x, l x ≠ 0 := by
      by_contra! h
      exact hl0 (LinearMap.ext h)
    have hlφ : φ.toAdditive.toIntLinearMap.dualMap l = l := by
      ext y
      simpa [hf, sub_eq_zero] using congr($hl y)
    refine Set.infinite_univ (α := D) ((hφ.image fun χ ↦ χ x.toMul).subset fun u _ ↦ ?_)
    obtain ⟨v, hv⟩ := IsRootableBy.exists_root u hx
    exact ⟨.ofIntDual v (.ofAdd l), by rw [Set.mem_ofPred_eq, MonoidHom.ofIntDual_comp, hlφ], by simpa using hv⟩
  -- so `χ` extends along `φ - 1`, because `D` is divisible
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_isDivisibleBy (Additive D)).extension_property_addMonoidHom
    f.toAddMonoidHom (LinearMap.ker_eq_bot.mp hker) χ.toAdditive
  refine ⟨MonoidHom.toAdditive.symm ψ, MonoidHom.ext fun x ↦ ?_⟩
  simpa [hf, ← div_eq_inv_mul] using congr(($hψ (.ofMul x)).toMul)

/-! ### Algebraic groups -/

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **An endomorphism of a torus with finitely many fixed points.** Let `θ` be an endomorphism of a torus `T` over an
algebraically closed field `k` that fixes only finitely many points of `T(k)`. Then every point of `T(k)` has the form
`x⁻¹ * θ x`. -/
theorem exists_inv_mul_mapDomain_eq_of_torus {T : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hT : torusCommHopfAlgProperty k T) {θ : T ⟶ T}
    (hfix : {x : WithConv (T →ₐ[k] k) | BialgHom.mapDomain (toBialgHom θ) x = x}.Finite) (g : WithConv (T →ₐ[k] k)) :
    ∃ x, x⁻¹ * BialgHom.mapDomain (toBialgHom θ) x = g := by
  obtain ⟨n, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff k T).mp hT.split
  let X := Multiplicative (ULift.{u} (Fin n) →₀ ℤ)
  -- the points of `T` are the homomorphisms from `X` to `kˣ`, and `θ` is given by an endomorphism `φ` of `X`
  let e : WithConv (T →ₐ[k] k) ≃* (X →* kˣ) :=
    (BialgEquiv.mapDomainMulEquiv (_root_.CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso i))).trans
      DiagonalizableGroup.pointsMulEquiv
  have he (x : WithConv (T →ₐ[k] k)) :
      e x = DiagonalizableGroup.pointsMulEquiv (BialgHom.mapDomain (toBialgHom i.hom) x) := by
    rw [MulEquiv.trans_apply, BialgEquiv.mapDomainMulEquiv_apply, toBialgHom_ofIso_ι_mapIso]
  obtain ⟨φ, hφ⟩ := TauCeti.MonoidAlgebra.mapDomainBialgHom_surjective k (toBialgHom (i.hom ≫ θ ≫ i.inv))
  have hθ (x : WithConv (T →ₐ[k] k)) : e (BialgHom.mapDomain (toBialgHom θ) x) = (e x).comp φ := by
    have h : (toBialgHom i.hom).comp (MonoidAlgebra.mapDomainBialgHom k φ) =
        (toBialgHom θ).comp (toBialgHom i.hom) := by
      rw [hφ, ← toBialgHom_comp, ← toBialgHom_comp]
      simp
    rw [he, he, ← DiagonalizableGroup.pointsMulEquiv_pointsMap, DiagonalizableGroup.pointsMap, ← MonoidHom.comp_apply,
      ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← BialgHom.mapDomain_comp, h]
  let eX : (ULift.{u} (Fin n) →₀ ℤ) ≃ₗ[ℤ] Additive X := (AddEquiv.additiveMultiplicative _).symm.toIntLinearEquiv
  have : Module.Free ℤ (Additive X) := .of_equiv eX
  have : Module.Finite ℤ (Additive X) := .equiv eX
  have : Infinite {a : k // a ≠ 0} := (Set.finite_singleton (0 : k)).infinite_compl.to_subtype
  have : Infinite kˣ := .of_injective _ unitsEquivNeZero.symm.injective
  obtain ⟨ψ, hψ⟩ := exists_inv_mul_comp_eq (φ := φ) ((hfix.image e).subset fun χ hχ ↦
    ⟨e.symm χ, e.injective (by rw [hθ, e.apply_symm_apply]; exact hχ), e.apply_symm_apply χ⟩) (e g)
  exact ⟨e.symm ψ, e.injective (by rw [map_mul, map_inv, hθ, e.apply_symm_apply, hψ])⟩

variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **An endomorphism that preserves a torus and has finitely many fixed points there.** Let `G = Spec H` be an affine
algebraic group over an algebraically closed field `k`, and let the closed subgroup `T` cut out by `I` be a torus. Let
`θ` be an endomorphism of `G` that maps `T` into itself and fixes only finitely many points of `T(k)`. Then every point
of `T(k)` has the form `x⁻¹ * θ x` with `x` in `T(k)`. -/
theorem exists_mem_inv_mul_mapDomain_eq_of_torus {I : HopfIdeal k H} (hI : torusCommHopfAlgProperty k (quotient H I))
    {θ : H ⟶ H} (h : I.map (toBialgHom θ) ≤ I)
    (hfix : {x ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (.of k k) |
      BialgHom.mapDomain (A := k) (toBialgHom θ) x = x}.Finite)
    {g : WithConv (H →ₐ[k] k)} (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (.of k k)) :
    ∃ x ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (.of k k), x⁻¹ * BialgHom.mapDomain (toBialgHom θ) x = g := by
  -- the inclusion `j` of the points of `T` commutes with `θ` and the induced endomorphism of `T`
  let j : WithConv (quotient H I →ₐ[k] k) →* WithConv (H →ₐ[k] k) := BialgHom.mapDomain (toBialgHom (mkQuotient H I))
  have hj (x : WithConv (quotient H I →ₐ[k] k)) : BialgHom.mapDomain (toBialgHom θ) (j x) =
      j (BialgHom.mapDomain (toBialgHom (quotientMap I I θ h)) x) := by
    rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← BialgHom.mapDomain_comp,
      ← toBialgHom_comp, ← toBialgHom_comp, mkQuotient_comp_quotientMap]
  have hinj : Function.Injective j :=
    BialgHom.mapDomain_injective_of_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _)
  have hmem (x : WithConv (quotient H I →ₐ[k] k)) : j x ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (.of k k) :=
    (CommHopfAlgCat.range_mapDomain_mkQuotient H.obj I).le ⟨x, rfl⟩
  obtain ⟨g, rfl⟩ : g ∈ Set.range j := (CommHopfAlgCat.range_mapDomain_mkQuotient H.obj I).ge hg
  obtain ⟨x, rfl⟩ := exists_inv_mul_mapDomain_eq_of_torus hI ((hfix.preimage hinj.injOn).subset fun x hx ↦
    ⟨hmem x, (hj x).trans (congrArg j hx)⟩) g
  exact ⟨j x, hmem x, by rw [hj, map_mul, map_inv]⟩

/-- **Twisted conjugacy in a group whose identity component is a torus.** Let `J = Spec H` be an affine algebraic group
over an algebraically closed field `k` whose identity component is a torus. Let `θ` be an endomorphism of `J` that fixes
only finitely many points of `J(k)` and only the identity of the component group `π₀(J)`. Then every point of `J(k)` has
the form `x⁻¹ * θ x`. -/
theorem exists_inv_mul_mapDomain_eq (hH : torusCommHopfAlgProperty k (identityComponent H)) {θ : H ⟶ H}
    (hfix : {x : WithConv (H →ₐ[k] k) | BialgHom.mapDomain (toBialgHom θ) x = x}.Finite)
    (hπ : FixedPointFree (mapComponentGroup θ)) (g : WithConv (H →ₐ[k] k)) :
    ∃ x, x⁻¹ * BialgHom.mapDomain (toBialgHom θ) x = g := by
  refine exists_inv_mul_map_eq_of_ker (rationalComponentMap_surjective H)
    (fun g ↦ (mapComponentGroup_rationalComponentMap θ g).symm) hπ (fun n hn ↦ ?_) g
  obtain ⟨x, -, hx⟩ := exists_mem_inv_mul_mapDomain_eq_of_torus hH
    (HopfAlgebra.map_identityComponentHopfIdeal_le (toBialgHom θ)) (hfix.subset fun x hx ↦ hx.2)
    ((rationalComponentMap_eq_one_iff H n).mp hn)
  exact ⟨x, hx⟩

/-- **Twisted conjugacy in a closed subgroup whose identity component is a torus.** Let `G = Spec H` be an affine
algebraic group over an algebraically closed field `k`, and let `J` be the closed subgroup cut out by `I`. Suppose that
the identity component of `J` is a torus. Let `θ` be an endomorphism of `G` that maps `J` into itself and fixes only
finitely many points of `J(k)` and only the identity of the component group `π₀(J)`. Then every point of `J(k)` has the
form `x⁻¹ * θ x` with `x` in `J(k)`. -/
theorem exists_mem_inv_mul_mapDomain_eq {I : HopfIdeal k H}
    (hI : torusCommHopfAlgProperty k (quotient H I.identityComponent)) {θ : H ⟶ H} (h : I.map (toBialgHom θ) ≤ I)
    (hfix : {x ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (.of k k) |
      BialgHom.mapDomain (A := k) (toBialgHom θ) x = x}.Finite)
    (hπ : FixedPointFree (I.componentGroupMap I θ h))
    {g : WithConv (H →ₐ[k] k)} (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (.of k k)) :
    ∃ x ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (.of k k), x⁻¹ * BialgHom.mapDomain (toBialgHom θ) x = g := by
  -- the endomorphism `θ` maps the identity component of `J` into itself
  have h₀ : I.identityComponent.map (toBialgHom θ) ≤ I.identityComponent := HopfIdeal.map_le_iff.mpr fun x hx ↦
    (HopfIdeal.mem_identityComponent I _).mpr <| (quotientMap_mk I I θ h x) ▸
      HopfAlgebra.apply_mem_identityComponentHopfIdeal (toBialgHom (quotientMap I I θ h))
        ((HopfIdeal.mem_identityComponent I x).mp hx)
  have hle {x : WithConv (H →ₐ[k] k)}
      (hx : x ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I.identityComponent (.of k k)) :
      x ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (.of k k) :=
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun y hy ↦
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hx y (I.le_identityComponent hy)
  let θJ : CommHopfAlgCat.quotientPointsSubgroup H.obj I (.of k k) →*
      CommHopfAlgCat.quotientPointsSubgroup H.obj I (.of k k) :=
    ((BialgHom.mapDomain (toBialgHom θ)).comp (Subgroup.subtype _)).codRestrict _ fun x ↦
      CommHopfAlgCat.mapDomain_mem_quotientPointsSubgroup_of_map_le θ.hom h _ x.2
  have hker : ∀ n ∈ I.rationalComponentMap.ker, ∃ x, x⁻¹ * θJ x = n := fun n hn ↦ by
    obtain ⟨x, hx, hxn⟩ := exists_mem_inv_mul_mapDomain_eq_of_torus hI h₀
      (hfix.subset fun x hx ↦ ⟨hle hx.1, hx.2⟩) ((I.rationalComponentMap_eq_one_iff n).mp hn)
    exact ⟨⟨x, hle hx⟩, Subtype.ext hxn⟩
  obtain ⟨x, hx⟩ := exists_inv_mul_map_eq_of_ker I.rationalComponentMap_surjective
    (fun x ↦ (HopfIdeal.componentGroupMap_rationalComponentMap I I θ h x).symm) hπ hker ⟨g, hg⟩
  exact ⟨x, x.2, congrArg Subtype.val hx⟩

/-- **The orbit of an element that normalizes a group whose identity component is a torus.** Let `G = Spec H` be an
affine algebraic group over an algebraically closed field `k`, and let `J` be the closed subgroup cut out by `I`.
Suppose that the identity component of `J` is a torus. Let `ι` be a homomorphism from `G(k)` to a group `L`, and let `s`
be an element of `L` whose conjugation is given on `J(k)` by an endomorphism `θ` of `G` that maps `J` into itself. If
only finitely many points of `J(k)` commute with `s` and `θ` fixes only the identity of the component group `π₀(J)`,
then every element `g * s` of the coset `J(k) * s` has the form `x * s * x⁻¹` with `x` in `J(k)`. -/
theorem exists_mem_conj_eq_mul {I : HopfIdeal k H}
    (hI : torusCommHopfAlgProperty k (quotient H I.identityComponent)) {θ : H ⟶ H} (h : I.map (toBialgHom θ) ≤ I)
    {L : Type*} [Group L] (ι : WithConv (H →ₐ[k] k) →* L) {s : L}
    (hs : ∀ x ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (.of k k),
      s * ι x * s⁻¹ = ι (BialgHom.mapDomain (toBialgHom θ) x))
    (hfix : {x ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (.of k k) | Commute s (ι x)}.Finite)
    (hπ : FixedPointFree (I.componentGroupMap I θ h))
    {g : WithConv (H →ₐ[k] k)} (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (.of k k)) :
    ∃ x ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (.of k k), ι x * s * (ι x)⁻¹ = ι g * s := by
  obtain ⟨x, hx, rfl⟩ := exists_mem_inv_mul_mapDomain_eq hI h (hfix.subset fun x hx ↦
    ⟨hx.1, mul_inv_eq_iff_eq_mul.mp ((hs x hx.1).trans (congrArg ι hx.2))⟩) hπ hg
  refine ⟨x⁻¹, inv_mem hx, ?_⟩
  rw [map_mul, ← hs x hx, map_inv]
  group

end Functoriality
