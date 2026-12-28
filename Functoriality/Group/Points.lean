/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Adele
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Rational, local and adelic points of an algebraic group

An affine algebraic group `G` over the function field `F` is given by its coordinate ring, a commutative Hopf algebra
of finite type (`TauCeti.FiniteTypeCommHopfAlgCat F`). For an `F`-algebra `R` the group `G(R)` is `Points G R`:
the algebra homomorphisms from the coordinate ring to `R`, with the convolution product. When `R` is a topological
ring, `Points G R` carries the topology of pointwise convergence, which for a closed embedding `G ⊆ 𝔸ⁿ` is the
topology induced from `Rⁿ`.

* `Points.rational : G(F) →* G(𝔸)` is the diagonal embedding,
* `Points.toLocal v : G(𝔸) →* G(F_v)` is the component at `v`,
* `Points.ofLocal v : G(F_v) →* G(𝔸)` puts a local point at `v` and `1` at every other place.
-/

@[expose] public section

open TauCeti WithConv
open scoped RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The group `G(R)` of points of an affine algebraic group `G` over `F` with values in an `F`-algebra `R`. -/
abbrev Points (G : FiniteTypeCommHopfAlgCat.{0, 0} F) (R : Type) [CommRing R] [Algebra F R] : Type :=
  WithConv (G.obj →ₐ[F] R)

namespace Points

variable (G : FiniteTypeCommHopfAlgCat.{0, 0} F)

/-- The group of points in a topological `F`-algebra is a topological group. -/
example (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] :
    IsTopologicalGroup (Points G R) := inferInstance

variable [IsGlobalFunctionField k F]

variable (k) in
/-- The diagonal embedding `G(F) → G(𝔸)`. -/
noncomputable def rational : Points G F →* Points G (Adele k F) :=
  AlgHom.mapValue (Algebra.ofId F (Adele k F))

/-- The component `G(𝔸) → G(F_v)` at the place `v`. -/
noncomputable def toLocal (v : Place k F) : Points G (Adele k F) →* Points G v.Completion :=
  AlgHom.mapValue (Adele.eval v)

variable {G}

@[simp]
theorem toLocal_ofConv_apply (v : Place k F) (x : Points G (Adele k F)) (h : G.obj) :
    (toLocal G v x).ofConv h = x.ofConv h v := by
  simp [toLocal, AlgHom.mapValue_apply]

/-- An adelic point is determined by its local components. -/
theorem ext_toLocal {x y : Points G (Adele k F)} (h : ∀ v, toLocal G v x = toLocal G v y) : x = y := by
  refine WithConv.ofConv_injective (AlgHom.ext fun a ↦ RestrictedProduct.ext _ _ fun v ↦ ?_)
  rw [← toLocal_ofConv_apply, h, toLocal_ofConv_apply]

/-- The adelic point with prescribed local components, when each coordinate is integral at almost all places. -/
noncomputable def ofFamily (x : ∀ v : Place k F, Points G v.Completion)
    (hx : ∀ a : G.obj, ∀ᶠ v in Filter.cofinite, (x v).ofConv a ∈ v.completionPlace.integers) :
    Points G (Adele k F) :=
  toConv
    { toFun a := ⟨fun v ↦ (x v).ofConv a, hx a⟩
      map_one' := RestrictedProduct.ext _ _ fun v ↦ map_one (x v).ofConv
      map_mul' a b := RestrictedProduct.ext _ _ fun v ↦ map_mul (x v).ofConv a b
      map_zero' := RestrictedProduct.ext _ _ fun v ↦ map_zero (x v).ofConv
      map_add' a b := RestrictedProduct.ext _ _ fun v ↦ map_add (x v).ofConv a b
      commutes' c := RestrictedProduct.ext _ _ fun v ↦
        ((x v).ofConv.commutes c).trans (Adele.algebraMap_apply c v).symm }

@[simp]
theorem toLocal_ofFamily (x : ∀ v : Place k F, Points G v.Completion)
    (hx : ∀ a : G.obj, ∀ᶠ v in Filter.cofinite, (x v).ofConv a ∈ v.completionPlace.integers) (v : Place k F) :
    toLocal G v (ofFamily x hx) = x v :=
  WithConv.ofConv_injective (AlgHom.ext fun a ↦ toLocal_ofConv_apply v _ a)

variable (G)

open Classical in
/-- The embedding `G(F_v) → G(𝔸)` at the place `v`: the local point at `v`, and `1` at every other place. -/
noncomputable def ofLocal (v : Place k F) : Points G v.Completion →* Points G (Adele k F) where
  toFun x := ofFamily (Pi.mulSingle v x) fun a ↦ by
    refine Filter.mem_of_superset (Filter.inter_mem (Set.finite_singleton v).compl_mem_cofinite
      (Adele.eventually_mem_integers k F (Coalgebra.counit (R := F) a))) fun w hw ↦ ?_
    have hwv : w ≠ v := hw.1
    simpa [Pi.mulSingle_eq_of_ne hwv, AlgHom.convOne_apply] using hw.2
  map_one' := ext_toLocal fun w ↦ by simp
  map_mul' x y := ext_toLocal fun w ↦ by simp [Pi.mulSingle_mul]

open Classical in
@[simp]
theorem toLocal_ofLocal (v w : Place k F) (x : Points G v.Completion) :
    toLocal G w (ofLocal G v x) = Pi.mulSingle (M := fun w ↦ Points G w.Completion) v x w := by
  simp [ofLocal]

/-- The component at `v` of the point supported at `v` is the given point. -/
theorem toLocal_ofLocal_same (v : Place k F) (x : Points G v.Completion) :
    toLocal G v (ofLocal G v x) = x := by
  classical simp

/-- Away from `v`, the point supported at `v` is trivial. -/
theorem toLocal_ofLocal_of_ne {v w : Place k F} (h : w ≠ v) (x : Points G v.Completion) :
    toLocal G w (ofLocal G v x) = 1 := by
  classical simp [Pi.mulSingle_eq_of_ne h]

/-- The point supported at `v` commutes with every adelic point that is trivial at `v`. -/
theorem commute_ofLocal {v : Place k F} {y : Points G (Adele k F)} (hy : toLocal G v y = 1)
    (x : Points G v.Completion) : Commute (ofLocal G v x) y := by
  refine ext_toLocal fun w ↦ ?_
  rcases eq_or_ne w v with rfl | hw
  · simp [hy]
  · rw [map_mul, map_mul, toLocal_ofLocal_of_ne G hw, one_mul, mul_one]

/-- The component at `v` depends continuously on the adelic point. -/
theorem continuous_toLocal (v : Place k F) : Continuous (toLocal G v) :=
  AlgHom.continuous_mapValue (Adele.continuous_eval v)

open Classical in
/-- The coordinate `a` of the point supported at `v` is the constant `ε(a)`, changed by `a(x) - ε(a)` at the place
`v`. -/
theorem ofLocal_ofConv_apply (v : Place k F) (x : Points G v.Completion) (a : G.obj) :
    (ofLocal G v x).ofConv a =
      algebraMap F (Adele k F) (Coalgebra.counit (R := F) a) + RestrictedProduct.single _ v
        (x.ofConv a - algebraMap F v.Completion (Coalgebra.counit (R := F) a)) := by
  refine RestrictedProduct.ext _ _ fun w ↦ ?_
  rw [← toLocal_ofConv_apply, toLocal_ofLocal]
  rcases eq_or_ne w v with rfl | hw
  · simp
  · simp [Pi.mulSingle_eq_of_ne hw, Pi.single_eq_of_ne hw, AlgHom.convOne_apply]

/-- The embedding `G(F_v) → G(𝔸)` at the place `v` is continuous. -/
theorem continuous_ofLocal (v : Place k F) : Continuous (ofLocal G v) := by
  classical
  refine PointTopology.continuous_withConv_iff.2 fun a ↦ ?_
  simp_rw [ofLocal_ofConv_apply]
  exact continuous_const.add ((continuous_restrictedProduct_single _ v).comp
    ((PointTopology.continuous_eval_ofConv a).sub continuous_const))

/-- Choose a point `x v` of `G(F_v)` for every place `v`. If every regular function on `G` takes integral values on
almost all of them, then the adelic point supported at `v` with component `x v` tends to `1` when `v` leaves every
finite set of places. -/
theorem tendsto_ofLocal_cofinite {x : ∀ v : Place k F, Points G v.Completion}
    (hx : ∀ a : G.obj, ∀ᶠ v in Filter.cofinite, (x v).ofConv a ∈ v.completionPlace.integers) :
    Filter.Tendsto (fun v ↦ ofLocal G v (x v)) Filter.cofinite (nhds 1) := by
  classical
  refine (PointTopology.isEmbedding_coeFn.comp PointTopology.isHomeomorph_ofConv.isEmbedding).tendsto_nhds_iff.2
    (tendsto_pi_nhds.2 fun a ↦ ?_)
  -- the coordinate `a` is the constant `ε(a)`, changed at the place `v` by an element `y v` that is integral
  have h : ∀ᶠ v in Filter.cofinite, ∃ y : v.completionPlace.integers,
      (y : v.Completion) = (x v).ofConv a - algebraMap F v.Completion (Coalgebra.counit (R := F) a) := by
    filter_upwards [hx a, Adele.eventually_mem_integers k F (Coalgebra.counit (R := F) a)] with v hv hε
    exact ⟨⟨_, sub_mem hv (by rwa [v.algebraMap_completion])⟩, rfl⟩
  obtain ⟨y, hy⟩ := Filter.skolem.1 h
  have hlim := (tendsto_restrictedProduct_single_cofinite (fun v : Place k F ↦ v.completionPlace.integers)
    fun v ↦ (y v).2).const_add (algebraMap F (Adele k F) (Coalgebra.counit (R := F) a))
  simpa [AlgHom.convOne_apply] using hlim.congr' (hy.mono fun v hv ↦ by rw [hv, ← ofLocal_ofConv_apply])

end Points

end Functoriality
