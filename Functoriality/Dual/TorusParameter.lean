/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.CentralTwist
import Functoriality.ChoiceOfDualGroups
import Functoriality.Local.ChangeOfFrobenius

/-!
# Parameters with values in the dual torus

Let `H` be a connected reductive group over a global function field `F` with an absolute root datum `D`, which has the
lattices `X` and `Y`. The maximal torus of a dual group of `H` has the group of points `Hom(Y, ℂˣ)`, on which the Weil
group acts by its action on `Y`. A **parameter with values in the dual torus** is a continuous 1-cocycle `t` of the Weil
group with values in this group (`torusParameters`). Then `w ↦ t(w) ⋊ w` is a homomorphism from the Weil group to the
L-group of `H`, and for every group `G` the map `x ↦ t(w) ⋊ w`, where `w` is the image of `x` in the Weil group, is an
admissible L-homomorphism from the L-group of `G` to the L-group of `H` that is trivial on the dual group of `G`
(`LHom.ofTorus`). The central parameters of `H` (`centralParameters`) are the parameters with values in the dual torus
that are trivial on the coroots. A twist of `LHom.ofTorus` by a central parameter is again of this form
(`LHom.ofTorus_twist`).

The elements `χ ∈ X` are the cocharacters of the dual torus: `χ(z)` is the homomorphism `y ↦ z ^ ⟨χ, y⟩`
(`torusCocharacter`). If `χ` is fixed by the Galois group, then a continuous character `c` of the Weil group with values
in `ℂˣ` gives the parameter `w ↦ χ(c(w))` (`cocharacterParameter`).

The main example is the sum `2ρ` of the positive roots (`sumPositiveRoots`). It is fixed by the Galois group
(`galoisAction_smul_sumPositiveRoots`), because the Galois group permutes the positive roots. So every character `c` of
the Weil group gives the L-homomorphism `x ↦ 2ρ(c(w)) ⋊ w` (`LHom.ofSumPositiveRoots`). The L-homomorphisms for `c` and
for `c⁻¹` are conjugate, see `Functoriality.Dual.SumPositiveRoots`. If `c` is the positive square root of the norm or
its inverse, then the trivial representation of `H(𝔸)` is a functorial lift along this L-homomorphism, see
`Functoriality.Examples.TrivialRepresentation`. We use `2ρ` and a square root of the norm, because the half sum `ρ` of
the positive roots is in general not an element of `X`. For the group `PGL₂`, for example, it is not.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv SemidirectProduct
open scoped TauCeti.PointTopology

namespace Functoriality

/-! ### Cocharacters of the dual torus -/

section Cocharacter

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  (D : AbsoluteRootData G ι X Y)

/-- The **cocharacter `χ` of the dual torus**, on points. The group `Hom(Y, ℂˣ)` is the group of points of the maximal
torus of every dual group, and the elements `χ ∈ X` are the cocharacters of this torus. The value of `χ` at `z` is the
homomorphism `y ↦ z ^ ⟨χ, y⟩`. -/
noncomputable def torusCocharacter (χ : X) : ℂˣ →* Multiplicative Y →* ℂˣ :=
  (MonoidHom.compHom' (AddMonoidHom.toMultiplicative (D.rootDatum.toLinearMap χ).toAddMonoidHom)).comp
    (zpowersMulHom ℂˣ).toMonoidHom

/-- The values of the cocharacter `χ` of the dual torus. -/
@[simp]
theorem torusCocharacter_apply (χ : X) (z : ℂˣ) (y : Multiplicative Y) :
    torusCocharacter D χ z y = z ^ D.rootDatum.toLinearMap χ y.toAdd :=
  rfl

/-- The cocharacter of the dual torus that belongs to a character `χ` of `G` over `F` is the restriction of `χ` to the
maximal torus of `G`. -/
theorem dualCocharacter_eq_torusCocharacter (χ : Additive (GroupLike F G.obj)) :
    dualCocharacter D χ = torusCocharacter D (restrictedCharacter D χ) :=
  rfl

variable {D} in
/-- If the Galois group fixes the cocharacter `χ` of the dual torus, then it fixes the values of `χ`. -/
theorem torusCocharacter_dualGaloisAction_smul {χ : X} {s : Field.absoluteGaloisGroup F} (hχ : D.galoisAction s • χ = χ)
    (z : ℂˣ) (y : Y) : torusCocharacter D χ z (.ofAdd (RootPairing.dualGaloisAction D.galoisAction s • y)) =
      torusCocharacter D χ z (.ofAdd y) := by
  rw [torusCocharacter_apply, torusCocharacter_apply, toAdd_ofAdd, toAdd_ofAdd, RootPairing.dualGaloisAction_apply]
  nth_rewrite 1 [← hχ]
  rw [toLinearMap_smul_autFlip_smul]

/-- The **sum of the positive roots** of `D`, usually called `2ρ`. It is an element of `X`, so it is a character of the
maximal torus of `G` over the algebraic closure of `F` and a cocharacter of the maximal torus of the dual group. -/
noncomputable def sumPositiveRoots : X :=
  have := D.finite_index
  twoWeylVector D.rootDatum D.base

/-- **The Galois group fixes the sum of the positive roots**, because its action on the based root datum permutes the
positive roots. -/
theorem galoisAction_smul_sumPositiveRoots (s : Field.absoluteGaloisGroup F) :
    D.galoisAction s • sumPositiveRoots D = sumPositiveRoots D :=
  have := D.finite_index
  RootPairing.Base.smul_twoWeylVector_of_mem_basedAut (D.galoisAction_mem_basedAut s)

variable {D} in
/-- **The dual torus is a subgroup of the dual group**: a point of the maximal torus of a dual group is determined by
its values on `Y`. -/
theorem DualGroup.torusPoint_injective (Gd : DualGroup D) : Function.Injective Gd.torusPoint := by
  refine fun τ τ' h ↦ MonoidHom.ext fun y ↦ Units.ext ?_
  -- a function on the dual group whose restriction to the torus is the character `y`
  obtain ⟨b, hb⟩ : ∃ b, MonoidAlgebra.mapDomainBialgHom ℂ (AddEquiv.toMultiplicative Gd.charEquiv.symm).toMonoidHom b =
      MonoidAlgebra.single y (1 : ℂ) :=
    ⟨MonoidAlgebra.single (AddEquiv.toMultiplicative Gd.charEquiv y) 1, by simp⟩
  obtain ⟨a, rfl⟩ := Gd.pinning.torus.surjective b
  have ha : Gd.torusRestriction a = MonoidAlgebra.single y 1 := hb
  have h' := congrArg (fun p : Gd.Points ↦ p.ofConv a) h
  simpa [Gd.torusPoint_apply, ha] using h'

end Cocharacter

/-! ### Parameters with values in the dual torus -/

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'}

variable (k D) in
/-- The group of **parameters with values in the dual torus** for `D`: the continuous 1-cocycles of the Weil group with
values in `Hom(Y, ℂˣ)`, which is the group of points of the maximal torus of every dual group. They are the functions
`t` from the Weil group to `Hom(Y, ℂˣ)` such that

* the values `t(w)(y)` are continuous in `w`;
* `t(w w') = t(w) * w(t(w'))`, where the Weil group acts on `Hom(Y, ℂˣ)` by its action on `Y`. -/
def torusParameters : Subgroup (WeilGroup k F → Multiplicative Y →* ℂˣ) where
  carrier := {t | (∀ y, Continuous fun w ↦ t w y) ∧ ∀ w w' (y : Y), t (w * w') (.ofAdd y) = t w (.ofAdd y) *
    t w' (.ofAdd (RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F w)⁻¹ • y))}
  one_mem' := ⟨fun _ ↦ continuous_const, fun _ _ _ ↦ (one_mul 1).symm⟩
  mul_mem' h h' := ⟨fun y ↦ (h.1 y).mul (h'.1 y),
    fun w w' y ↦ (congrArg₂ (· * ·) (h.2 w w' y) (h'.2 w w' y)).trans (mul_mul_mul_comm ..)⟩
  inv_mem' h := ⟨fun y ↦ (h.1 y).inv, fun w w' y ↦ (congrArg Inv.inv (h.2 w w' y)).trans (mul_inv _ _)⟩

/-- The central parameters are the parameters with values in the dual torus that are trivial on the coroots. -/
theorem mem_centralParameters_iff {t : WeilGroup k F → Multiplicative Y →* ℂˣ} : t ∈ centralParameters k D ↔
    t ∈ torusParameters k D ∧ ∀ w i, t w (.ofAdd (D.rootDatum.coroot i)) = 1 :=
  ⟨fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h ↦ ⟨h.1.1, h.2, h.1.2⟩⟩

variable (k D) in
/-- Central parameters are parameters with values in the dual torus. -/
theorem centralParameters_le_torusParameters : centralParameters k D ≤ torusParameters k D :=
  fun _ h ↦ (mem_centralParameters_iff.1 h).1

namespace torusParameters

variable (t : torusParameters k D)

/-- The values of a parameter with values in the dual torus are continuous. -/
theorem continuous_apply (y : Multiplicative Y) : Continuous fun w ↦ t.1 w y :=
  t.2.1 y

/-- **The cocycle condition** `t(w w') = t(w) * w(t(w'))` for a parameter with values in the dual torus. -/
theorem apply_mul (w w' : WeilGroup k F) (y : Y) : t.1 (w * w') (.ofAdd y) = t.1 w (.ofAdd y) *
    t.1 w' (.ofAdd (RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F w)⁻¹ • y)) :=
  t.2.2 w w' y

/-- A parameter with values in the dual torus is trivial at `1`. -/
@[simp]
theorem apply_one : t.1 1 = 1 :=
  MonoidHom.ext fun y ↦ by simpa using apply_mul t 1 1 y.toAdd

/-- The homomorphism `w ↦ t(w) ⋊ w` from the Weil group to the L-group that is given by a parameter `t` with values in
the dual torus. -/
noncomputable def toLGroup (Gd : DualGroup D) : WeilGroup k F →* Gd.LGroup k where
  toFun w := inl (Gd.torusPoint (t.1 w)) * inr w
  map_one' := by simp
  map_mul' w w' := by
    -- the cocycle condition is `t(w w') = t(w) * (w * t(w') * w⁻¹)` in the L-group
    have h : (inl (Gd.torusPoint (t.1 (w * w'))) : Gd.LGroup k) =
        inl (Gd.torusPoint (t.1 w)) * (inr w * inl (Gd.torusPoint (t.1 w')) * (inr w)⁻¹) := by
      rw [Gd.inr_mul_inl_torusPoint_mul_inv, ← map_mul, ← map_mul]
      exact congrArg (fun τ ↦ inl (Gd.torusPoint τ)) (MonoidHom.ext fun y ↦ apply_mul t w w' y.toAdd)
    rw [h, map_mul]
    group

/-- The values of the homomorphism `w ↦ t(w) ⋊ w`. -/
theorem toLGroup_apply (Gd : DualGroup D) (w : WeilGroup k F) :
    toLGroup t Gd w = inl (Gd.torusPoint (t.1 w)) * inr w :=
  rfl

/-- The component of `t(w) ⋊ w` in the dual group is the point `t(w)` of the dual torus. -/
@[simp]
theorem left_toLGroup (Gd : DualGroup D) (w : WeilGroup k F) : (toLGroup t Gd w).left = Gd.torusPoint (t.1 w) := by
  simp [toLGroup_apply]

/-- The component of `t(w) ⋊ w` in the Weil group is `w`. -/
@[simp]
theorem right_toLGroup (Gd : DualGroup D) (w : WeilGroup k F) : (toLGroup t Gd w).right = w := by
  simp [toLGroup_apply]

/-- The elements `t(w) ⋊ w` of the L-group are semisimple. -/
theorem isSemisimple_toLGroup (Gd : DualGroup D) (w : WeilGroup k F) :
    Langlands.LGroup.IsSemisimple (toLGroup t Gd w) := by
  -- a power `w ^ n` acts trivially on the dual group, so `t(w ^ n) ⋊ w ^ n` is semisimple if `t(w ^ n)` is
  let n := Nat.card (Gd.weilAction k).range
  have hw : Gd.weilAction k (w ^ n) = 1 := (map_pow _ w n).trans
    (congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, w, rfl⟩ : (Gd.weilAction k).range))))
  rw [← Langlands.LGroup.isSemisimple_pow_iff (NeZero.ne (n : ℂ)), ← map_pow,
    Langlands.LGroup.isSemisimple_iff_of_map_right_eq_one (by rwa [right_toLGroup]), left_toLGroup]
  exact Gd.isSemisimplePoint_torusPoint _

end torusParameters

variable (D) in
/-- The parameter `w ↦ χ(c(w))` with values in the dual torus, for a cocharacter `χ ∈ X` of the dual torus that is fixed
by the Galois group and a continuous character `c` of the Weil group. -/
noncomputable def cocharacterParameter (χ : X) (hχ : ∀ s, D.galoisAction s • χ = χ) :
    (WeilGroup k F →ₜ* ℂˣ) →* torusParameters k D where
  toFun c := ⟨fun w ↦ torusCocharacter D χ (c w), fun _ ↦ (map_continuous c).zpow _, fun w w' y ↦ by
    beta_reduce
    rw [map_mul, map_mul, mul_apply, torusCocharacter_dualGaloisAction_smul (hχ _)]⟩
  map_one' := Subtype.ext (funext fun w ↦ by simp)
  map_mul' c c' := Subtype.ext (funext fun w ↦ by simp)

/-- The values of the parameter `w ↦ χ(c(w))`. -/
@[simp]
theorem coe_cocharacterParameter_apply (χ : X) (hχ : ∀ s, D.galoisAction s • χ = χ) (c : WeilGroup k F →ₜ* ℂˣ)
    (w : WeilGroup k F) : (cocharacterParameter D χ hχ c).1 w = torusCocharacter D χ (c w) :=
  rfl

/-! ### L-homomorphisms that are trivial on the dual group -/

namespace LHom

variable (Gd : DualGroup D) (Hd : DualGroup D')

/-- **L-homomorphisms that are trivial on the dual group and have values in the dual torus.** A parameter `t` of `H`
with values in the dual torus gives the admissible L-homomorphism `x ↦ t(w) ⋊ w` from the L-group of every group `G` to
the L-group of `H`. Here `w` is the image of `x` in the Weil group. -/
noncomputable def ofTorus (t : torusParameters k D') : LHom k Gd Hd where
  toMonoidHom := (torusParameters.toLGroup t Hd).comp rightHom
  continuous_toFun := (SemidirectProduct.continuous_inl.comp (Hd.continuous_torusPoint_comp fun y ↦
    (torusParameters.continuous_apply t y).comp SemidirectProduct.continuous_right)).mul
      (SemidirectProduct.continuous_inr.comp SemidirectProduct.continuous_right)
  right_apply x := torusParameters.right_toLGroup t Hd x.right
  exists_bialgHom := ⟨(Bialgebra.unitBialgHom ℂ Gd.coord).comp (Bialgebra.counitBialgHom ℂ Hd.coord), fun g ↦ by
    rw [BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom, map_one]
    exact (congrArg (torusParameters.toLGroup t Hd) (rightHom_inl g)).trans (map_one _)⟩
  isSemisimple w := torusParameters.isSemisimple_toLGroup t Hd w

variable {Gd Hd}

/-- The values of the L-homomorphism `LHom.ofTorus`. -/
theorem ofTorus_apply (t : torusParameters k D') (x : Gd.LGroup k) :
    (ofTorus Gd Hd t).toMonoidHom x = inl (Hd.torusPoint (t.1 x.right)) * inr x.right :=
  rfl

/-- The L-homomorphism `x ↦ t(w) ⋊ w` maps `w` to `w` exactly if `t(w) = 1`. If this holds for the elements of inertia
at a place, then the L-homomorphism is unramified there. -/
theorem ofTorus_apply_inr_eq_inr_iff (t : torusParameters k D') (w : WeilGroup k F) :
    (ofTorus Gd Hd t).toMonoidHom (inr w) = inr w ↔ t.1 w = 1 := by
  rw [ofTorus_apply, right_inr, mul_eq_right, map_eq_one_iff _ inl_injective,
    map_eq_one_iff _ Hd.torusPoint_injective]

/-- **Twists by central parameters**: the twist of `LHom.ofTorus` by a central parameter belongs to the product of the
two parameters. -/
theorem ofTorus_twist (t : torusParameters k D') (s : centralParameters k D') : (ofTorus Gd Hd t).twist s =
    ofTorus Gd Hd (t * Subgroup.inclusion (centralParameters_le_torusParameters k D') s) :=
  LHom.ext fun x ↦ by
    rw [twist_apply, ofTorus_apply, ofTorus_apply, ← mul_assoc, ← map_mul, ← map_mul, mul_comm (s.1 _)]
    rfl

variable (Gd Hd) in
/-- The L-homomorphism `x ↦ 2ρ(c(w)) ⋊ w` for a continuous character `c` of the Weil group. Here `2ρ` is the sum of the
positive roots of `H`, a cocharacter of the dual torus, and `w` is the image of `x` in the Weil group. -/
noncomputable def ofSumPositiveRoots (c : WeilGroup k F →ₜ* ℂˣ) : LHom k Gd Hd :=
  ofTorus Gd Hd (cocharacterParameter D' (sumPositiveRoots D') (galoisAction_smul_sumPositiveRoots D') c)

/-- The values of the L-homomorphism `LHom.ofSumPositiveRoots`. -/
theorem ofSumPositiveRoots_apply (c : WeilGroup k F →ₜ* ℂˣ) (x : Gd.LGroup k) :
    (ofSumPositiveRoots Gd Hd c).toMonoidHom x =
      inl (Hd.torusPoint (torusCocharacter D' (sumPositiveRoots D') (c x.right))) * inr x.right :=
  rfl

end LHom

end Functoriality
