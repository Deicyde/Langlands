/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Weil.Global
public import Mathlib.Topology.Algebra.OpenSubgroup
import Functoriality.Ramification
import Functoriality.Weil.Decomposition
import TauCeti.FieldTheory.Finite.Galois.ZHat
import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# The Weil group is dense in the Galois group

The Weil group `W_F` of a global function field consists of the elements of the absolute Galois group `Γ_F` that act on
the algebraic closure of the constants as an integral power of the Frobenius. It has more open subgroups than those
induced from `Γ_F`: the geometric Galois group is open in `W_F`. This file compares the two groups.

* `WeilGroup.toGalois_injective`: the homomorphism `W_F → Γ_F` is injective.
* `WeilGroup.denseRange_toGalois`: its image is dense.
* `WeilGroup.exists_openSubgroup_comap_toGalois_le`: an open subgroup of finite index in `W_F` contains the preimage of
  an open subgroup of `Γ_F`. `GaloisLHom.mem_range_toLHom_iff` uses this and the density to extend continuous cocycles
  with finitely many values from `W_F` to `Γ_F`.
-/

@[expose] public section

open TauCeti Filter
open scoped PlaceCompletionExtension Topology

namespace Functoriality.WeilGroup

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- An element of the Weil group is determined by its image in the Galois group, because the powers of the Frobenius of
the constants are distinct. -/
theorem toGalois_injective : Function.Injective (toGalois k F) := by
  refine (injective_iff_map_eq_one _).2 fun w hw ↦ ?_
  have h := constantAction_toGalois w
  rw [hw, map_one, eq_comm, constantFrobenius_zpow_eq_one_iff] at h
  exact Subtype.ext (Prod.ext hw (toAdd_eq_zero.1 h))

/-- Some element of the Weil group has positive degree. -/
private theorem exists_degree_eq_ofAdd : ∃ (d : ℕ) (w : WeilGroup k F), d ≠ 0 ∧ degree k F w = .ofAdd (d : ℤ) := by
  obtain ⟨v⟩ := Place.nonempty (IsGlobalFunctionField.isFunctionField k F)
  obtain ⟨d, g, hd, hg⟩ := exists_constantAction_decompositionHom_eq_pow (IsAlgClosed.lift : PlaceEmbedding v)
  exact ⟨d, ⟨(_, .ofAdd d), hg.trans (zpow_natCast _ _).symm⟩, hd, rfl⟩

/-- **The Weil group is dense in the absolute Galois group.**

*Proof.* Let `C` be the closure of the image. It is compact, so it has a closed image in the Galois group of the
constants. This image contains a positive power of the Frobenius, so its translates by powers of the Frobenius cover the
group. So every `γ` in the Galois group of `F` is the product of an element of `C` and an element that acts on the
constants as a power of the Frobenius, and the latter belongs to the Weil group. -/
theorem denseRange_toGalois : DenseRange (toGalois k F) := by
  obtain ⟨d, w, hd, hw⟩ := exists_degree_eq_ofAdd (k := k) (F := F)
  let C := (toGalois k F).range.topologicalClosure
  have hC : IsClosed (C.map (constantAction k F) : Set Gal(algebraicClosure k (AlgebraicClosure F)/k)) := by
    have : T2Space Gal(algebraicClosure k (AlgebraicClosure F)/k) := krullTopology_t2
    exact (isClosed_closure.isCompact.image continuous_constantAction).isClosed
  intro γ
  obtain ⟨_, ⟨σ, hσ, rfl⟩, n, h⟩ := exists_mul_zpow_mem_of_denseRange denseRange_zpow_constantFrobenius hC hd
    ⟨_, subset_closure ⟨w, rfl⟩, by rw [constantAction_toGalois, hw, toAdd_ofAdd, zpow_natCast]⟩ (constantAction k F γ)
  have hγ : constantAction k F (σ⁻¹ * γ) = constantFrobenius k F ^ n := by
    rw [map_mul, map_inv, h, inv_mul_cancel_left]
  have : σ * (σ⁻¹ * γ) ∈ C := mul_mem hσ (subset_closure ⟨⟨(σ⁻¹ * γ, .ofAdd n), hγ⟩, rfl⟩)
  rwa [mul_inv_cancel_left] at this

/-- Some open subgroup of the Galois group of the constants contains a power of the Frobenius only if the exponent is a
multiple of `m`. -/
private theorem exists_openSubgroup_dvd_of_constantFrobenius_zpow_mem (m : ℕ+) :
    ∃ U : OpenSubgroup Gal(algebraicClosure k (AlgebraicClosure F)/k),
      ∀ n : ℤ, constantFrobenius k F ^ n ∈ U → (m : ℤ) ∣ n := by
  have : Finite k := IsGlobalFunctionField.finite F
  let _ : Fintype k := Fintype.ofFinite k
  have : IsAlgClosed (algebraicClosure k (AlgebraicClosure F)) := IsAlgClosure.isAlgClosed k
  let e := TauCeti.FiniteField.galoisGroupEquivZHat k (algebraicClosure k (AlgebraicClosure F))
  have he : e (constantFrobenius k F) = zHat.gen := TauCeti.FiniteField.galoisGroupEquivZHat_apply_frobenius k _
  refine ⟨(zHat.modSubgroup m).toOpenSubgroup.comap (e : _ →* _) e.continuous, fun n hn ↦ ?_⟩
  have h : e (constantFrobenius k F ^ n) ∈ zHat.modSubgroup m := hn
  rw [zHat.mem_modSubgroup, map_zpow, he] at h
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h

/-- An open subgroup `K` of finite index in the Weil group contains the preimage of an open subgroup of the absolute
Galois group.

*Proof.* The elements of degree zero over some open subgroup `V` of the Galois group lie in `K`. Choose an element `t`
of `K` over `V` of degree `m ≠ 0`. The elements over `V` whose degree is a multiple of `m` lie in `K`, because they
differ from a power of `t` by an element of degree zero over `V`. The degree is a multiple of `m` on the preimage of an
open subgroup of the Galois group, because `m ℤ̂` is open in `ℤ̂`, the Galois group of the constants. -/
theorem exists_openSubgroup_comap_toGalois_le {K : Subgroup (WeilGroup k F)} [K.FiniteIndex]
    (hK : IsOpen (K : Set (WeilGroup k F))) :
    ∃ V : OpenSubgroup (Field.absoluteGaloisGroup F), V.toSubgroup.comap (toGalois k F) ≤ K := by
  obtain ⟨V, hV⟩ : ∃ V : OpenSubgroup (Field.absoluteGaloisGroup F),
      ∀ w, toGalois k F w ∈ V → degree k F w = 1 → w ∈ K := by
    have hind : Topology.IsInducing fun w : WeilGroup k F ↦ (toGalois k F w, degree k F w) :=
      Topology.IsInducing.subtypeVal
    obtain ⟨T, hT, hTK⟩ := mem_comap.1 (hind.nhds_eq_comap 1 ▸ hK.mem_nhds (one_mem K))
    obtain ⟨U, hU, Z, hZ, hUZ⟩ := mem_nhds_prod_iff.1 hT
    obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean U hU
    exact ⟨V, fun w hw hd ↦ hTK (hUZ ⟨hV hw, by simpa [hd] using mem_of_mem_nhds hZ⟩)⟩
  obtain ⟨t, htK, htV, ht⟩ : ∃ t ∈ K, toGalois k F t ∈ V ∧ (degree k F t).toAdd ≠ 0 := by
    obtain ⟨d, w, hd, hw⟩ := exists_degree_eq_ofAdd (k := k) (F := F)
    have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
    obtain ⟨n, hn, -, h⟩ := (K ⊓ V.toSubgroup.comap (toGalois k F)).exists_pow_mem_of_index_ne_zero
      Subgroup.index_ne_zero w
    exact ⟨w ^ n, h.1, h.2, by simp [hw, hd, hn.ne']⟩
  obtain ⟨U, hU⟩ := exists_openSubgroup_dvd_of_constantFrobenius_zpow_mem (k := k) (F := F) ⟨_, Int.natAbs_pos.2 ht⟩
  refine ⟨V ⊓ U.comap (constantAction k F) continuous_constantAction, fun w hw ↦ ?_⟩
  have hw' : constantAction k F (toGalois k F w) ∈ U := hw.2
  rw [constantAction_toGalois] at hw'
  obtain ⟨j, hj⟩ := Int.natAbs_dvd.1 (hU _ hw')
  have h : w * t ^ (-j) ∈ K := by
    refine hV _ ?_ (Multiplicative.toAdd.injective (by simp [hj, mul_comm]))
    rw [map_mul, map_zpow]
    exact mul_mem hw.1 (zpow_mem htV _)
  simpa using mul_mem h (zpow_mem htK j)

end Functoriality.WeilGroup
