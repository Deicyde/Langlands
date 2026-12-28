/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.Satake

/-!
# Conjugacy of cocharacters along two embeddings of algebraic closures

`LocalCocharacter.IsConjugateTo D l i y` says that the cocharacter `l` over the completion `F_v` is conjugate to the
cocharacter `y` of the torus of `D` over the algebraic closure of `F_v`. It depends on an embedding `i` of the algebraic
closure of `F`. The theorem `LocalCocharacter.isConjugateTo_iff` compares two embeddings: if they differ by an element
`s` of the absolute Galois group of `F` and an element of the one of `F_v`, then `y` is replaced by `s • y`, for the
action of the Galois group on the based root datum.

*Proof.* The cocharacter `l` is defined over `F_v`, so the Galois group of `F_v` can be applied to all points. The
element `s` acts on the characters of the torus. This action agrees with the one on the based root datum up to the Weyl
group, and every element of the Weyl group comes from a point that normalizes the torus.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv TensorProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] {v : Place k F}

/-- An element of the absolute Galois group of `F_v`, as a homomorphism over `F`. -/
noncomputable def galoisAlgHom (g : Field.absoluteGaloisGroup v.Completion) :
    AlgebraicClosure v.Completion →ₐ[F] AlgebraicClosure v.Completion :=
  (Field.absoluteGaloisGroup.toAlgEquiv g).toAlgHom.restrictScalars F

/-- The homomorphism `galoisAlgHom g` is the action of `g`. -/
theorem galoisAlgHom_apply (g : Field.absoluteGaloisGroup v.Completion) (x : AlgebraicClosure v.Completion) :
    galoisAlgHom g x = g • x :=
  rfl

/-- The values of a cocharacter over `F_v` are compatible with the Galois group of `F_v`. -/
theorem LocalCocharacter.mapValue_eval (l : LocalCocharacter G v) (g : Field.absoluteGaloisGroup v.Completion)
    (c : (AlgebraicClosure v.Completion)ˣ) :
    AlgHom.mapValue (H := G.obj) (galoisAlgHom g) (l.eval (AlgebraicClosure v.Completion) c) =
      l.eval (AlgebraicClosure v.Completion) (Units.map (galoisAlgHom g).toMonoidHom c) := by
  have h := Cocharacter.mapValue_pointsHom (l := l) (φ := (Field.absoluteGaloisGroup.toAlgEquiv g).toAlgHom) c
  refine Eq.trans ?_ (congrArg (AlgHom.baseChangePointsMulEquiv (k := F) (K := v.Completion) (A := G.obj)
    (R := AlgebraicClosure v.Completion)).symm h)
  exact WithConv.ofConv_injective (AlgHom.ext fun a ↦ by
    simp [LocalCocharacter.eval, AlgHom.mapValue_apply, galoisAlgHom])

variable (D : AbsoluteRootData G ι X Y)

/-- The values of characters at the image of a point under an element of the Galois group of `F_v`. -/
theorem torusCharacterValue_mapValue {i i' : PlaceEmbedding v} {g : Field.absoluteGaloisGroup v.Completion}
    (h : ∀ x : AlgebraicClosure F, i' x = g • i x) (χ : X)
    (t : WithConv (CommHopfAlgCat.quotient G.obj D.torus →ₐ[F] AlgebraicClosure v.Completion)) :
    torusCharacterValue D i' χ (AlgHom.mapValue (H := CommHopfAlgCat.quotient G.obj D.torus) (galoisAlgHom g) t) =
      g • torusCharacterValue D i χ t := by
  have hz : Algebra.TensorProduct.lift i' (AlgHom.mapValue (H := CommHopfAlgCat.quotient G.obj D.torus)
      (galoisAlgHom g) t).ofConv (fun _ _ ↦ Commute.all _ _) =
        (galoisAlgHom g).comp (Algebra.TensorProduct.lift i t.ofConv (fun _ _ ↦ Commute.all _ _)) :=
    Algebra.TensorProduct.ext' fun a b ↦ by
      simp [AlgHom.mapValue_apply, h, galoisAlgHom_apply]
  exact DFunLike.congr_fun hz _

/-- An element of the Galois group of `F` in the embedding acts on the characters. -/
theorem torusCharacterValue_smul {i i' : PlaceEmbedding v} {s : Field.absoluteGaloisGroup F}
    (h : ∀ x : AlgebraicClosure F, i' x = i (s • x)) (χ : X)
    (t : WithConv (CommHopfAlgCat.quotient G.obj D.torus →ₐ[F] AlgebraicClosure v.Completion)) :
    torusCharacterValue D i' χ t = torusCharacterValue D i (D.weightAction s χ) t := by
  have hz (z : AlgebraicClosure F ⊗[F] CommHopfAlgCat.quotient G.obj D.torus) :
      Algebra.TensorProduct.lift i' t.ofConv (fun _ _ ↦ Commute.all _ _) z =
        Algebra.TensorProduct.lift i t.ofConv (fun _ _ ↦ Commute.all _ _) (s • z) := by
    induction z using TensorProduct.inductionOn with
    | add y z hy hz =>
      rw [map_add, hy, hz, ← map_add]
      exact congrArg _ (smul_add s y z).symm
    | tmul a b => rw [Field.absoluteGaloisGroup.smul_tmul]; simp [h]
  rw [torusCharacterValue, torusCharacterValue, hz, D.characterEquiv_weightAction, CommHopfAlgCat.toMul_smul,
    CommHopfAlgCat.val_smul]
  rfl

/-- The values of the cocharacter `y` along an embedding, after an element `g` of the Galois group of `F_v`. -/
theorem IsTorusCocharacterValue.map {i i' : PlaceEmbedding v} {g : Field.absoluteGaloisGroup v.Completion}
    (h : ∀ x : AlgebraicClosure F, i' x = g • i x) {y : Y} {c : (AlgebraicClosure v.Completion)ˣ}
    {p : Points G (AlgebraicClosure v.Completion)} (hp : IsTorusCocharacterValue D i y c p) :
    IsTorusCocharacterValue D i' y (Units.map (galoisAlgHom g).toMonoidHom c)
      (AlgHom.mapValue (H := G.obj) (galoisAlgHom g) p) := by
  obtain ⟨t, rfl, ht⟩ := hp
  refine ⟨AlgHom.mapValue (H := CommHopfAlgCat.quotient G.obj D.torus) (galoisAlgHom g) t, ?_, fun χ ↦ ?_⟩
  · exact WithConv.ofConv_injective (AlgHom.ext fun a ↦ by simp [AlgHom.mapValue_apply])
  · rw [torusCharacterValue_mapValue D h, ht, ← map_zpow]
    rfl

/-- The values of a cocharacter along an embedding, after an element `s` of the Galois group of `F`. -/
theorem IsTorusCocharacterValue.of_smul {i i' : PlaceEmbedding v} {s : Field.absoluteGaloisGroup F}
    (h : ∀ x : AlgebraicClosure F, i' x = i (s • x)) {y y' : Y}
    (hy : ∀ χ, D.rootDatum.toLinearMap (D.weightAction s χ) y' = D.rootDatum.toLinearMap χ y)
    {c : (AlgebraicClosure v.Completion)ˣ} {p : Points G (AlgebraicClosure v.Completion)} :
    IsTorusCocharacterValue D i' y c p ↔ IsTorusCocharacterValue D i y' c p := by
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  refine Iff.trans (forall_congr' fun χ ↦ ?_) (D.weightAction s).surjective.forall.symm
  rw [torusCharacterValue_smul D h, hy]

/-- Conjugation by a point that normalizes the torus moves the values of the cocharacter `y` to the ones of its
translate under the Weyl group. -/
theorem exists_isTorusCocharacterValue_conj (i : PlaceEmbedding v)
    {w : MulAut (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj D.torus))}
    (hw : w ∈ D.torus.absoluteWeylGroup D.isTorus) {y y' : Y}
    (hy : ∀ χ χ' : X, (D.characterEquiv χ').toMul = w (D.characterEquiv χ).toMul →
      D.rootDatum.toLinearMap χ' y = D.rootDatum.toLinearMap χ y') :
    ∃ n : Points G (AlgebraicClosure v.Completion), ∀ c p, IsTorusCocharacterValue D i y c p →
      IsTorusCocharacterValue D i y' c (n * p * n⁻¹) := by
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure v.Completion) := i.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure v.Completion) :=
    .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  rw [HopfIdeal.absoluteWeylGroup_def] at hw
  obtain ⟨g, u, hu, hg⟩ := (BialgHom.mem_weylGroup_characterRestriction_iff _
    (CommHopfAlgCat.mkQuotient_surjective _ _)).1 hw
  let e := AlgHom.baseChangePointsMulEquiv (k := F) (K := AlgebraicClosure F) (A := G.obj)
    (R := AlgebraicClosure v.Completion)
  refine ⟨e.symm (AlgHom.mapValue (Algebra.ofId (AlgebraicClosure F) (AlgebraicClosure v.Completion)) g⁻¹), ?_⟩
  rintro c _ ⟨t, rfl, ht⟩
  let l : AlgebraicClosure F ⊗[F] CommHopfAlgCat.quotient G.obj D.torus →ₐ[AlgebraicClosure F]
      AlgebraicClosure v.Completion :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) t.ofConv (fun _ _ ↦ Commute.all _ _)
  have hl (z) : Algebra.TensorProduct.lift i t.ofConv (fun _ _ ↦ Commute.all _ _) z = l z := rfl
  -- the conjugate point of the torus
  let t' : WithConv (CommHopfAlgCat.quotient G.obj D.torus →ₐ[F] AlgebraicClosure v.Completion) :=
    toConv (((l.comp u.toAlgHom).restrictScalars F).comp Algebra.TensorProduct.includeRight)
  have ht' : Algebra.TensorProduct.lift i t'.ofConv (fun _ _ ↦ Commute.all _ _) =
      (l.comp u.toAlgHom).restrictScalars F :=
    Algebra.TensorProduct.ext' fun a b ↦ by
      have hab : a ⊗ₜ[F] b = a • (1 : AlgebraicClosure F) ⊗ₜ[F] b := by rw [smul_tmul', smul_eq_mul, mul_one]
      have h₁ : (l.comp u.toAlgHom) (a ⊗ₜ[F] b) = a • (l.comp u.toAlgHom) (1 ⊗ₜ[F] b) := by rw [hab, map_smul]
      rw [Algebra.TensorProduct.lift_tmul]
      exact (Algebra.smul_def a _).symm.trans h₁.symm
  have hx : (e (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient G.obj D.torus).hom t)).ofConv =
      l.comp (Bialgebra.TensorProduct.map (BialgHom.id (AlgebraicClosure F) (AlgebraicClosure F))
        (CommHopfAlgCat.mkQuotient G.obj D.torus).hom).toAlgHom := by
    refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun a ↦ ?_)
    simp [e, l]
  refine ⟨t', ?_, fun χ ↦ ?_⟩
  · have h := HopfAlgebra.comp_pointConjugationAlgHom g⁻¹
      (e (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient G.obj D.torus).hom t))
    have h' := congrArg e.symm h
    rw [map_mul e.symm, map_mul e.symm, map_inv e.symm, MulEquiv.symm_apply_apply] at h'
    refine Eq.trans ?_ h'
    refine WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)
    rw [hx]
    have h₁ := congrArg l (hg (1 ⊗ₜ[F] a))
    simp [e, t'] at h₁ ⊢
    exact h₁.symm
  · obtain ⟨χ', hχ'⟩ := D.characterEquiv.surjective (Additive.ofMul (w (D.characterEquiv χ).toMul))
    have h₁ : (D.characterEquiv χ').toMul = w (D.characterEquiv χ).toMul := congrArg Additive.toMul hχ'
    rw [← hy χ χ' h₁, ← ht χ', torusCharacterValue, torusCharacterValue, ht', h₁, ← hu]
    rfl

/-- Every element of the Weyl group of the root datum is induced by a point that normalizes the torus. -/
theorem exists_mem_absoluteWeylGroup {u : D.rootDatum.Aut} (hu : u ∈ D.rootDatum.weylGroup) :
    ∃ w ∈ D.torus.absoluteWeylGroup D.isTorus,
      ∀ χ, (D.characterEquiv (u • χ)).toMul = w (D.characterEquiv χ).toMul := by
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨j, rfl⟩ := hu
    exact D.exists_reflection j
  | one => exact ⟨1, one_mem _, fun χ ↦ by rw [one_smul, MulAut.one_apply]⟩
  | mul u u' _ _ h h' =>
    obtain ⟨w, hw, h⟩ := h
    obtain ⟨w', hw', h'⟩ := h'
    exact ⟨w * w', mul_mem hw hw', fun χ ↦ by rw [mul_smul, h, h', MulAut.mul_apply]⟩
  | inv u _ h =>
    obtain ⟨w, hw, h⟩ := h
    exact ⟨w⁻¹, inv_mem hw, fun χ ↦ w.injective (by rw [← h, smul_inv_smul, MulAut.apply_inv_self])⟩

/-- An automorphism of the root datum preserves the pairing of weights and coweights. -/
theorem toLinearMap_smul_autFlip_smul (u : D.rootDatum.Aut) (χ : X) (y : Y) :
    D.rootDatum.toLinearMap (u • χ) (RootPairing.Equiv.autFlip D.rootDatum u • y) = D.rootDatum.toLinearMap χ y := by
  have hs : u • χ = u.weightEquiv χ := rfl
  rw [hs, RootPairing.Equiv.autFlip_smul_coweight, RootPairing.Equiv.toLinearMap_weightEquiv,
    LinearEquiv.apply_symm_apply]

variable {D}

/-- A conjugacy between a cocharacter over `F_v` and a cocharacter `y` of the torus can be moved by the Galois group
of `F_v`. -/
theorem LocalCocharacter.IsConjugateTo.map {l : LocalCocharacter G v} {i i' : PlaceEmbedding v}
    {g : Field.absoluteGaloisGroup v.Completion} (h : ∀ x : AlgebraicClosure F, i' x = g • i x) {y : Y}
    (hl : l.IsConjugateTo D i y) : l.IsConjugateTo D i' y := by
  obtain ⟨p, hp⟩ := hl
  refine ⟨AlgHom.mapValue (H := G.obj) (galoisAlgHom g) p, fun c ↦ ?_⟩
  obtain ⟨c', rfl⟩ : ∃ c', Units.map (galoisAlgHom (F := F) g).toMonoidHom c' = c :=
    ⟨Units.map (galoisAlgHom (F := F) g⁻¹).toMonoidHom c, Units.ext (smul_inv_smul g _)⟩
  have := IsTorusCocharacterValue.map D h (hp c')
  rwa [map_mul, map_mul, map_inv, l.mapValue_eval] at this

/-- The conjugacy class does not change under the Weyl group. -/
theorem LocalCocharacter.IsConjugateTo.weylGroup_smul {l : LocalCocharacter G v} {i : PlaceEmbedding v} {y : Y}
    (hl : l.IsConjugateTo D i y) {u : D.rootDatum.Aut} (hu : u ∈ D.rootDatum.weylGroup) :
    l.IsConjugateTo D i (RootPairing.Equiv.autFlip D.rootDatum u • y) := by
  obtain ⟨p, hp⟩ := hl
  obtain ⟨w, hw, h⟩ := exists_mem_absoluteWeylGroup D (inv_mem hu)
  obtain ⟨n, hn⟩ := exists_isTorusCocharacterValue_conj D i hw (y := y)
    (y' := RootPairing.Equiv.autFlip D.rootDatum u • y) fun χ χ' hχ ↦ by
      have : χ' = u⁻¹ • χ := D.characterEquiv.injective (Additive.toMul.injective (hχ.trans (h χ).symm))
      rw [this, ← toLinearMap_smul_autFlip_smul D u, smul_inv_smul]
  exact ⟨n * p, fun c ↦ by simpa only [mul_assoc, mul_inv_rev] using hn c _ (hp c)⟩

/-- **Change of the embedding.** Let two embeddings of the algebraic closure of `F` in the one of `F_v` differ by an
element `s` of the absolute Galois group of `F` and an element `g` of the one of `F_v`. Then a cocharacter over `F_v`
is conjugate to `y` along the one if and only if it is conjugate to `s • y` along the other, for the action of the
Galois group on the based root datum. -/
theorem LocalCocharacter.isConjugateTo_iff (l : LocalCocharacter G v) {i i' : PlaceEmbedding v}
    {g : Field.absoluteGaloisGroup v.Completion} {s : Field.absoluteGaloisGroup F}
    (h : ∀ x : AlgebraicClosure F, i' x = g • i (s • x)) (y : Y) :
    l.IsConjugateTo D i' y ↔ l.IsConjugateTo D i (RootPairing.dualGaloisAction D.galoisAction s • y) := by
  let j : PlaceEmbedding v := i.comp (Field.absoluteGaloisGroup.toAlgEquiv s).toAlgHom
  have hj (x : AlgebraicClosure F) : j x = i (s • x) := rfl
  obtain ⟨u, hu, hs⟩ := D.exists_weylGroup_mul_eq_galoisAction s
  have h₁ : l.IsConjugateTo D i' y ↔ l.IsConjugateTo D j y :=
    ⟨fun hl ↦ hl.map (g := g⁻¹) fun x ↦ by rw [h, inv_smul_smul, hj], fun hl ↦ hl.map (g := g) h⟩
  have h₂ : l.IsConjugateTo D j y ↔
      l.IsConjugateTo D i (RootPairing.Equiv.autFlip D.rootDatum (D.torusGaloisAction s) • y) :=
    exists_congr fun p ↦ forall_congr' fun c ↦ IsTorusCocharacterValue.of_smul D hj fun χ ↦ by
      have : D.weightAction s χ = D.torusGaloisAction s • χ :=
        D.characterEquiv.injective (by rw [D.characterEquiv_weightAction, D.characterEquiv_torusGaloisAction_smul])
      rw [this, toLinearMap_smul_autFlip_smul]
  rw [h₁, h₂, RootPairing.dualGaloisAction_apply, ← hs, map_mul, mul_smul]
  refine ⟨fun hl ↦ hl.weylGroup_smul hu, fun hl ↦ ?_⟩
  have := hl.weylGroup_smul (inv_mem hu)
  rwa [map_inv, inv_smul_smul] at this

end Functoriality
