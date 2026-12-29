/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Equalizer
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.Algebra.AlgebraicGroup.Borel.CompleteQuotient
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Equalizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.Representation.ExteriorStabilizer.Character
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Solvable.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Solvable.UnipotentRadical.Basic

/-!
# Functions that are invariant under a Borel subgroup

Let `G` be a connected reduced affine group of finite type over an algebraically closed field `K` of any
characteristic, and `B ⊆ G` a Borel subgroup. The quotient `G/B` is complete, so all functions on it are constant: a
function on `G` that is invariant under right translation by `B` is a constant
(`coinvariants_eq_bot_of_isBorelOverAlgClosed`). This file deduces two rigidity statements.

* A homomorphism from `G` to an affine group is determined by its restriction to `B`
  (`eq_of_equalizerHopfIdeal_le_isBorelOverAlgClosed`): for two homomorphisms `f` and `g` that agree on `B`, the
  function `x ↦ f(x) g(x)⁻¹` is invariant under `B`.
* If a maximal torus `T` of `G` is central, then `G` is solvable (`isBorelOverAlgClosed_bot_of_isCentral`). Let `B` be
  a Borel subgroup that contains `T`. By Chevalley's theorem it is the stabilizer of a line in a representation, and it
  acts on this line by a character `χ`. A power of the restriction of `χ` to `T` extends to a character `δ` of `G`,
  because `T` is central, and `δ = χ ^ d` on `B`, because a character of a connected solvable group is determined by its
  restriction to a maximal torus (`groupLike_eq_one_of_isMaximalTorus`). So the `d`-th power of a coordinate of the
  orbit of the line, divided by `δ`, is a constant. If the coordinate vanishes on the line, the constant is `0`. So `G`
  preserves the line, and `G = B`.

As everywhere in TauCeti, closed subgroups are given by Hopf ideals of the coordinate algebra, with the reversed order;
the ideal `⊥` is the whole group.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 17.
-/

@[expose] public section

open TauCeti CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct

universe u

namespace Functoriality

attribute [local instance] Comodule.exteriorPower

/-- A function on an affine scheme over a field that factors through a universally closed scheme is integral over the
field. -/
private theorem isIntegral_of_factors_universallyClosed {K H C : Type u} [Field K] [CommRing H] [Algebra K H]
    [CommRing C] {X : Scheme.{u}} (s : X ⟶ Spec (.of K)) [UniversallyClosed s] (p : Spec (.of H) ⟶ X)
    (hp : p ≫ s = Spec.map (CommRingCat.ofHom (algebraMap K H))) (f : X ⟶ Spec (.of C)) (φ : C →+* H)
    (hf : p ≫ f = Spec.map (CommRingCat.ofHom φ)) (c : C) : IsIntegral K (φ c) := by
  obtain ⟨P, hP, hPc⟩ := isIntegral_appTop_of_universallyClosed s (f.appTop ((Scheme.ΓSpecIso (.of C)).inv c))
  -- pull back to the affine scheme
  let ρ := p.appTop ≫ (Scheme.ΓSpecIso (.of H)).hom
  have hf' : (Scheme.ΓSpecIso (.of C)).inv ≫ f.appTop ≫ ρ = CommRingCat.ofHom φ := by
    rw [← Category.assoc f.appTop, ← Scheme.Hom.comp_appTop, hf, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have hs' : s.appTop ≫ ρ = (Scheme.ΓSpecIso (.of K)).hom ≫ CommRingCat.ofHom (algebraMap K H) := by
    rw [← Category.assoc, ← Scheme.Hom.comp_appTop, hp, Scheme.ΓSpecIso_naturality]
  refine ⟨P.map (Scheme.ΓSpecIso (.of K)).hom.hom, hP.map _, ?_⟩
  have h := congrArg ρ.hom hPc
  rw [Polynomial.hom_eval₂, map_zero] at h
  rw [Polynomial.eval₂_map]
  have h1 := congrArg CommRingCat.Hom.hom hs'
  have h2 := congrArg (fun g ↦ CommRingCat.Hom.hom g c) hf'
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at h1 h2
  rw [← h1, ← h]
  exact congrArg (fun y ↦ Polynomial.eval₂ _ y P) h2.symm

section Invariants

variable {K : Type u} [Field K] {G : FiniteTypeCommHopfAlgCat.{u, u} K} [_root_.IsReduced G]
  [ConnectedSpace (PrimeSpectrum G)]

/-- **Functions that are invariant under a Borel subgroup are constant.** -/
theorem coinvariants_eq_bot_of_isBorelOverAlgClosed {B : HopfIdeal K G.obj}
    (hB : HopfIdeal.IsBorelOverAlgClosed K G B) : B.coinvariants = ⊥ := by
  have : IsAlgClosed K := ((HopfIdeal.isBorelOverAlgClosed_iff K G B).mp hB).1
  have : IsDomain G := _root_.CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace K G.obj
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  suffices h : IsIntegral K x by
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)
      (K := integralClosure K G.obj)).2 ⟨x, h⟩
    exact Algebra.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩
  -- the quotient is proper, and the inclusion of the invariant functions descends to it
  obtain ⟨V, _, _, _, _, v, hv, ⟨e⟩⟩ := B.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints
  have hX := hB.isProper_hom (X := Over.mk (Comodule.projectiveOrbitToSpec (H := G) v hv)) e
  have hf := congrArg Over.Hom.left (CommHopfAlgCat.representedQuotientProjection_comp_desc G.obj B e _
    fun A g n ↦ B.mapMulEquiv_mul_comp_specMap_coinvariants g n)
  exact isIntegral_of_factors_universallyClosed _ (CommHopfAlgCat.representedQuotientProjection G.obj B e).left
    (Over.w (CommHopfAlgCat.representedQuotientProjection G.obj B e)) _ B.coinvariants.val.toRingHom hf ⟨x, hx⟩

/-- **Homomorphisms that agree on a Borel subgroup agree**: a homomorphism from a connected reduced group to an
affine group is determined by its restriction to a Borel subgroup. -/
theorem eq_of_equalizerHopfIdeal_le_isBorelOverAlgClosed {B : HopfIdeal K G.obj}
    (hB : HopfIdeal.IsBorelOverAlgClosed K G B) {A : _root_.CommHopfAlgCat.{u} K} {f g : A ⟶ G.obj}
    (h : CommHopfAlgCat.equalizerHopfIdeal f g ≤ B) : f = g := by
  -- the function `x ↦ f x * (g x)⁻¹` is invariant under the Borel subgroup
  let q : HopfAlgebra.points (R := K) (H := A) (CommAlgCat.of K G.obj) :=
    toConv f.hom.toAlgHom * (toConv g.hom.toAlgHom)⁻¹
  have key {C : CommAlgCat.{u} K} (y : HopfAlgebra.points (R := K) (H := G.obj) C) :
      AlgHom.mapValue y.ofConv q = BialgHom.mapDomain f.hom y * (BialgHom.mapDomain g.hom y)⁻¹ := by
    rw [map_mul, map_inv, AlgHom.mapValue_apply, AlgHom.mapValue_apply, BialgHom.mapDomain_apply,
      BialgHom.mapDomain_apply, ofConv_toConv, ofConv_toConv]
  have hq (a : A) : q.ofConv a ∈ B.coinvariants := by
    refine HopfIdeal.mem_coinvariants_iff_forall_mul.mpr fun C x n hn ↦ ?_
    have hn' : BialgHom.mapDomain f.hom n = BialgHom.mapDomain g.hom n :=
      (CommHopfAlgCat.mem_quotientPointsSubgroup_equalizerHopfIdeal_iff f g C n).mp
        (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj h C hn)
    have := (key (x * n)).trans (by rw [map_mul, map_mul, hn', mul_inv_rev, mul_assoc, mul_inv_cancel_left, ← key x])
    rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply] at this
    exact DFunLike.congr_fun (toConv_injective this) a
  -- so it is constant, with the value at the identity
  have hq1 : q = 1 := by
    refine ofConv_injective (AlgHom.ext fun a ↦ ?_)
    have ha := hq a
    rw [coinvariants_eq_bot_of_isBorelOverAlgClosed hB] at ha
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp ha
    have h1 := key (C := CommAlgCat.of K K) 1
    rw [map_one, map_one, inv_one, mul_one] at h1
    have h2 : Coalgebra.counit (R := K) (q.ofConv a) = Coalgebra.counit (R := K) a := by
      simpa using congrArg (fun p ↦ p.ofConv a) h1
    rw [AlgHom.convOne_apply, ← h2, ← hc]
    simp
  exact _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun a ↦
    congrArg (fun p : HopfAlgebra.points (R := K) (H := A) (CommAlgCat.of K G.obj) ↦ p.ofConv a)
      (mul_inv_eq_one.mp hq1))

end Invariants

/-- **A character of a connected solvable group that is trivial on a maximal torus is trivial.** -/
theorem groupLike_eq_one_of_isMaximalTorus {K : Type u} [Field K] [IsAlgClosed K]
    {B : FiniteTypeCommHopfAlgCat.{u, u} K} [_root_.IsReduced B] [ConnectedSpace (PrimeSpectrum B)]
    [Group.IsSolvable (WithConv (B →ₐ[K] K))] {J : HopfIdeal K B.obj} (hJ : HopfIdeal.IsMaximalTorus K B.obj J)
    (x : GroupLike K B) (hx : (x : B) - 1 ∈ J) : x = 1 := by
  -- characters come from the quotient by the unipotent radical, which is isomorphic to the maximal torus
  let hR := FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal B
  have hiso := HopfIdeal.isMaximalTorus_iff_isIso.mp hJ
  have hmem : (x : B) ∈ (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal B).coinvariants := by
    rw [x.isGroupLikeElem_val.mem_coinvariants_iff,
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_characterKernelIdeal]
    exact _root_.CommHopfAlgCat.sub_one_mem_characterKernelIdeal B.obj x
  have hinj := (ConcreteCategory.bijective_of_isIso
    (CommHopfAlgCat.coinvariantsι hR ≫ CommHopfAlgCat.mkQuotient B.obj J)).1
  have h : (⟨x, hmem⟩ : CommHopfAlgCat.coinvariants hR) = 1 := hinj <| by
    rw [map_one]
    exact sub_eq_zero.mp (((map_sub (CommHopfAlgCat.mkQuotient B.obj J).hom (x : B) 1).trans
      (congrArg _ (map_one _))).symm.trans ((CommHopfAlgCat.mkQuotient_eq_zero_iff B.obj J _).mpr hx))
  exact GroupLike.val_injective (congrArg Subtype.val h)

/-- If a Borel subgroup acts on a line by a character a positive power of which extends to a character of the
whole group, then the whole group preserves the line. -/
private theorem stabilizerHopfIdeal_eq_bot_of_le_weightSpace {K : Type u} [Field K]
    {G : FiniteTypeCommHopfAlgCat.{u, u} K} [_root_.IsReduced G] [ConnectedSpace (PrimeSpectrum G)]
    {B : HopfIdeal K G.obj}
    (hB : HopfIdeal.IsBorelOverAlgClosed K G B) {M : Type u} [AddCommGroup M] [Module K M] [Comodule K G M]
    {L : Submodule K M} {χ : GroupLike K (G ⧸ B.toIdeal)} (hχ : L ≤ B.weightSpace M χ) {d : ℕ} (hd : 0 < d)
    {δ : GroupLike K G} (hδ : (Bialgebra.Quotient.mkBialgHom B.toIdeal).mapGroupLike δ = χ ^ d) :
    L.stabilizerHopfIdeal G = ⊥ := by
  refine le_bot_iff.mp ((L.stabilizerHopfIdeal_le_iff ⊥).mpr fun ψ w hw ↦ HopfIdeal.mem_bot.mpr ?_)
  -- a matrix coefficient `f` that vanishes at the identity has `f ^ d * δ⁻¹` invariant under the Borel subgroup
  set f := Comodule.matrixCoefficient (R := K) (C := G) (ψ ∘ₗ L.mkQ) w with hf
  have hf1 := HopfIdeal.map_comul_matrixCoefficient_of_mem_weightSpace B χ (hχ hw) (ψ ∘ₗ L.mkQ)
  have hu : f ^ d * (δ⁻¹ : GroupLike K G) ∈ B.coinvariants := by
    have hf2 : Algebra.TensorProduct.map (AlgHom.id K G) (Ideal.Quotient.mkₐ K B.toIdeal) (Coalgebra.comul f) =
        f ⊗ₜ[K] χ.val := hf1
    have hδ1 : Ideal.Quotient.mkₐ K B.toIdeal ((δ⁻¹ : GroupLike K G) : G) =
        ((χ ^ d)⁻¹ : GroupLike K (G ⧸ B.toIdeal)) := by
      rw [← hδ, ← map_inv, BialgHom.val_mapGroupLike]
      rfl
    rw [HopfIdeal.mem_coinvariants_iff, Bialgebra.comul_mul, Bialgebra.comul_pow, map_mul, map_pow, hf2,
      (δ⁻¹).isGroupLikeElem_val.comul_eq_tmul_self, Algebra.TensorProduct.map_tmul, hδ1]
    simp only [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, AlgHom.id_apply]
    congr 1
    exact congrArg GroupLike.val (mul_inv_cancel (χ ^ d))
  rw [coinvariants_eq_bot_of_isBorelOverAlgClosed hB] at hu
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hu
  have hc0 : c = 0 := by
    have h := congrArg (Coalgebra.counit (R := K)) hc
    rw [Bialgebra.counit_algebraMap, Bialgebra.counit_mul, Bialgebra.counit_pow, hf, Comodule.counit_matrixCoefficient,
      LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hw, map_zero,
      zero_pow hd.ne', zero_mul] at h
    exact h
  rw [hc0, map_zero] at hc
  have h0 : f ^ d = 0 := by
    have h := congrArg (· * (δ : G)) hc
    have h1 : ((δ⁻¹ : GroupLike K G) : G) * δ = 1 := congrArg GroupLike.val (inv_mul_cancel δ)
    simpa [mul_assoc, h1] using h.symm
  exact eq_zero_of_pow_eq_zero h0

/-- **A connected group with a central maximal torus is solvable**, over an algebraically closed field of any
characteristic. -/
theorem isBorelOverAlgClosed_bot_of_isCentral {K : Type u} [Field K] [IsAlgClosed K]
    {G : FiniteTypeCommHopfAlgCat.{u, u} K} [_root_.IsReduced G] [ConnectedSpace (PrimeSpectrum G)]
    {T : HopfIdeal K G.obj}
    (hT : HopfIdeal.IsMaximalTorus K G.obj T) (hc : T.IsCentral) : HopfIdeal.IsBorelOverAlgClosed K G ⊥ := by
  classical
  -- it suffices that a Borel subgroup `B` that contains the torus is the whole group
  obtain ⟨B, hBT, hB⟩ := hT.exists_isBorelOverAlgClosed_le
  suffices h : B = ⊥ by rwa [← h]
  have hBc := ((HopfIdeal.isBorelOverAlgClosed_iff K G B).mp hB).2.prop
  let Q := FiniteTypeCommHopfAlgCat.quotient G B
  have : Algebra.Smooth K Q := (smoothCommHopfAlgProperty_iff _).mp hBc.smooth
  have : _root_.IsReduced Q := isReduced_of_smooth K Q
  have : ConnectedSpace (PrimeSpectrum Q) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K Q.obj).mp hBc.geometricallyConnected
  have : Group.IsSolvable (WithConv (Q →ₐ[K] K)) := hBc.geometricallySolvable.isSolvable
  have hTB := hT.map_of_le hBT
  let p : G.obj →ₐc[K] Q.obj := Bialgebra.Quotient.mkBialgHom B.toIdeal
  let r : Q.obj →ₐc[K] _ := Bialgebra.Quotient.mkBialgHom (T.map p).toIdeal
  -- `B` is the stabilizer of a line `L`, on which it acts by a character `χ`
  have : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing K G
  obtain ⟨V, n, hV, L, hL, ⟨χ, hχ, -⟩, hstab⟩ :=
    B.exists_finite_subcomodule_exteriorPower_line_stabilizer.{u, u, u} (IsNoetherian.noetherian _)
  -- a power of `χ` extends to a character `δ` of the group
  obtain ⟨d, hd, δ, hδ⟩ : ∃ d, 0 < d ∧ ∃ δ : GroupLike K G, p.mapGroupLike δ = χ ^ d := by
    have hr : Function.Surjective r := Ideal.Quotient.mk_surjective
    have hrp : Function.Surjective (r.comp p) := hr.comp Ideal.Quotient.mk_surjective
    have hr0 (y : Q) : r y = 0 ↔ y ∈ T.map p := Ideal.Quotient.eq_zero_iff_mem
    have hker : HopfIdeal.kerOfSurjective (r.comp p) hrp = T := by
      refine Eq.trans ?_ (HopfIdeal.comapOfSurjective_map_mkBialgHom hBT)
      ext x
      rw [HopfIdeal.mem_kerOfSurjective, HopfIdeal.mem_comapOfSurjective]
      exact hr0 (p x)
    have hspan := Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp
      ((DiagonalizableGroup.groupLikeSpannedProperty_iff K _).mp
        ((torusCommHopfAlgProperty.split K _ hTB.torus).groupLikeSpanned K _))
    obtain ⟨d, hd, δ, hδ⟩ := BialgHom.exists_mapGroupLike_eq_pow hrp (hker.symm ▸ hc) hspan (r.mapGroupLike χ)
    refine ⟨d, hd, δ, ?_⟩
    rw [← mul_inv_eq_one]
    refine groupLike_eq_one_of_isMaximalTorus hTB _ ((hr0 _).mp ?_)
    have h : r.mapGroupLike (p.mapGroupLike δ * (χ ^ d)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_pow, mul_inv_eq_one, ← hδ]
      refine GroupLike.val_injective ?_
      rw [BialgHom.val_mapGroupLike, BialgHom.val_mapGroupLike, BialgHom.val_mapGroupLike, BialgHom.comp_apply]
    rw [map_sub, map_one, sub_eq_zero, ← BialgHom.val_mapGroupLike, h, GroupLike.val_one]
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup K
  have hbot := stabilizerHopfIdeal_eq_bot_of_le_weightSpace hB hχ hd hδ
  refine le_bot_iff.mp ((HopfIdeal.le_iff_forall_quotientPointsSubgroup_le (H := G.obj) B ⊥).mpr fun A g _ ↦ ?_)
  rw [hstab, ← L.stabilizerHopfIdeal_le_ker_iff, hbot]
  simp

end Functoriality
