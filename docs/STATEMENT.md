# The statement of the main theorem

This page explains how [`Functoriality.langlands_functoriality`](../Functoriality/Main.lean) relates to Theorem 2.1 of the paper (which is Theorem 1.1 with all details). It is meant for readers who want to check that the Lean statement is the right one. Please do: [how to take part](../roadmap/tasks/audit-main-statement.md).

## In words

The data are:

* a function field `F` in one variable over a finite field `k`, where `k` is algebraically closed in `F`;
* two connected reductive groups over `F`: the source `G`, and the target `H`, which must be quasi-split;
* a continuous homomorphism `r : Ĝ(ℂ) ⋊ W_F → Ĥ(ℂ) ⋊ W_F` over the Weil group `W_F` that is algebraic on `Ĝ(ℂ)` and sends elements of `W_F` to semisimple elements;
* an automorphic representation `π` of `G(𝔸)`, that is, an irreducible subquotient of the automorphic forms.

Call a place `v` of `F` *good* if both groups are unramified at `v`, `r` is trivial on inertia at `v`, and `π` has a nonzero vector fixed by a hyperspecial subgroup of `G(F_v)`.

The theorem gives a single automorphic representation `Π` of `H(𝔸)`, irreducible and admissible, such that

1. `Π` has a nonzero vector fixed by `∏ H(𝒪_v)`, the product over all good places;
2. at every good place `v`, the Satake parameter of `Π_v` is the image under `r` of the Satake parameter of `π_v`.

No condition is imposed on `r` or `π` at the other places: wild ramification is allowed there.

## From the paper to Lean

| In the paper | In Lean | Remarks |
|---|---|---|
| Function field `F`, constants `𝔽_q` | [`IsGlobalFunctionField k F`](../Functoriality/FunctionField/Basic.lean) | The constants are exact. |
| Closed points of the curve | `TauCeti.Place k F` | Completions are local fields. |
| Adeles | [`Adele k F`](../Functoriality/FunctionField/Adele.lean) | Restricted product over all places. |
| `G(F)`, `G(F_v)`, `G(𝔸)` | [`Points G R`](../Functoriality/Group/Points.lean) | A group is given by its Hopf algebra; points have the topology of pointwise convergence. |
| Connected reductive group `G` | [`AbsoluteRootData G ι X Y`](https://github.com/TauCetiProject/TauCeti) (TauCeti) | A maximal torus over `F̄`, a base, and the Galois action on the based root datum. That it exists for every `G` is the goal `exists_absoluteRootData`. |
| `H` quasi-split, by pinned descent | [`PinnedForm k H`](../Functoriality/Group/PinnedForm.lean) | A constant split group over `k` with a pinning, a Galois action by pinned automorphisms, and an isomorphism with `H` over the separable closure. |
| `W_F` | [`WeilGroup k F`](../Functoriality/Weil/Global.lean) | Fibre product of `Γ_F` and `ℤ` over `ℤ̂`. The geometric Galois group is open. |
| `^LG = Ĝ(ℂ) ⋊ W_F` | [`DualGroup D`](../Functoriality/Dual/Basic.lean), [`DualGroup.LGroup`](../Functoriality/Dual/LGroup.lean) | The dual group is a variable: any pinned complex group with the dual based root datum and the dual action. |
| Admissible `r` | [`LHom k Gd Hd`](../Functoriality/Dual/LGroup.lean) | The paper writes `r(g, w) = (f(g) a(w), w)`; Lean has the homomorphism itself. |
| Automorphic representation | [`IsAutomorphic π`](../Functoriality/Automorphic/Basic.lean) | Irreducible quotient of a subrepresentation of the space of automorphic forms. |
| `π_v` | [`IsLocalComponent π v σ`](../Functoriality/Automorphic/Basic.lean) | `σ` is irreducible and smooth and maps nontrivially to the restriction of `π`. |
| Hyperspecial subgroup | [`IsHyperspecial G v K`](../Functoriality/Local/PrincipalSeries.lean) | Integral points of a reductive model. |
| `H(𝒪_v)`, `K_H(U)` | [`PinnedForm.standardSubgroup`, `PinnedForm.level`](../Functoriality/Group/PinnedForm.lean) | Integral points of the split group over the valuation ring of `F̄_v`. Trivial components outside the good places. |
| Satake parameter | [`IsSatakeParameter Gd Φ σ x`](../Functoriality/Local/Satake.lean) | A relation: `x` belongs to the class of `σ` over the geometric Frobenius `Φ`. |
| Closed points of the open set `U` | [`goodPlaces r π`](../Functoriality/Statement.lean) | That only finitely many places are missing is `finite_compl_goodPlaces`. |
| The conclusion | [`IsFunctorialLift P r π π'`](../Functoriality/Statement.lean) | |

## Choices that matter

**Satake parameters are a relation, not a function.** Lean has no Satake isomorphism yet. We say instead that `σ` is a constituent of the normalized unramified principal series of a character `χ`, and that `χ` corresponds to a point `τ` of the dual torus: `χ(λ(ϖ)) = τ(λ)` for dominant cocharacters `λ`. This is the classical description of the parameter. That each unramified representation has a parameter, and only one up to conjugation, are the goals `exists_isSatakeParameter` and `IsSatakeParameter.exists_conj`. Until they are proved, the conclusion of the theorem is worded so that it is not empty: `IsFunctorialLift.exists_parameter` claims that `π` has a parameter at each good place.

**The data are variables.** The theorem holds for every choice of absolute root datum, dual group and pinned form. If one of these types were empty, the theorem would say nothing. The goals `exists_absoluteRootData`, `DualGroup.nonempty` and `nonempty_pinnedForm_iff` say that this doesn't happen: the last one says that `PinnedForm k H` is nonempty exactly when `H` has a Borel subgroup over `F`. The choice of the dual groups does not matter: they are unique up to a unique pinned isomorphism, and [`exists_lHom_equiv_isFunctorialLift_iff`](../Functoriality/ChoiceOfDualGroups.lean) compares the lifts for two choices.

**The separable closure in `PinnedForm`.** `F` is not perfect, and an automorphism of its algebraic closure fixes the perfect closure. A first version of `PinnedForm` had an isomorphism over the algebraic closure only. That does not force `H` to be quasi-split, and the main theorem was false: for example, the multiplicative group of a quaternion algebra in characteristic 2 passed as a form of `GL₂`. The field `equiv_mem_range` repairs this.

**Any hyperspecial subgroup of `G`.** The paper allows one to fix a hyperspecial subgroup of `G(F_v)` at each place and then calls `v` good if `π_v` has a vector fixed by that one. Lean accepts any hyperspecial subgroup. This gives the largest set of good places, and so the strongest statement. The version with fixed subgroups is the task [`specified-source`](../roadmap/tasks/specified-source.md).

**Admissible instead of growth conditions.** An automorphic form is a function on `G(F)\G(𝔸)` whose right translates span an admissible representation. The paper follows Bernstein and Lapid. That both notions have the same irreducible subquotients is known to experts, but we have not written down a proof: task [`audit-automorphic-definition`](../roadmap/tasks/audit-automorphic-definition.md).

**The Weil form of the L-group.** The paper's theorem also covers L-groups formed with the full Galois group, by restriction to the Weil group. In Lean this is the corollary [`langlands_functoriality_galoisForm`](../Functoriality/GaloisForm.lean).

## Normalizations

- `Φ` is a **geometric** Frobenius: it acts on the residue field as the inverse of `x ↦ x ^ |κ(v)|`. TauCeti's local degree counts arithmetic Frobenius elements, so `Φ` has degree `-1`.
- `Φ` corresponds to a uniformizer. For `G = 𝔾ₘ` the parameter of an unramified character `χ` is `χ(ϖ) ⋊ Φ`.
- Principal series are normalized with the **positive** square root of the modulus character `δ_B`, and functions satisfy `f(bg) = δ_B(b)^(1/2) χ(b) f(g)`. Mathlib's `modularCharacter` of `B(F_v)` is `δ_B`, not its inverse; the module docstring of [`Local/PrincipalSeries.lean`](../Functoriality/Local/PrincipalSeries.lean) has the computation.
- Groups act on functions by right translation.
- Everything lives in `Type`: fields, groups and representations are not universe polymorphic.

## What has been checked, and by whom

So far only AI agents have compared the statement with the paper: the one that wrote it, and a second one that read it without the first one's reasoning. The second found the error in `PinnedForm` described above. After the repair it judged the statement equivalent to Theorem 2.1. It checked by hand, not in Lean:

- `LHom` is the same as the paper's description by a cocycle with semisimple values, with the correct finite group;
- `IsAutomorphic` is the convention of irreducible subquotients;
- the variance in `DualGroup`: characters of the dual torus are cocharacters of `G`, simple roots are simple coroots, and the Galois action is the dual one;
- the topology of the Weil group and the sign of the degree;
- the modulus character, and the meaning of "dominant" in `IsSatakeParameter`;
- the Satake relation determines the class of `x` over `Φ`, and a parameter always exists.

It took for granted: the existence and isomorphism theorems for reductive groups, Flath's theorem, uniqueness of cuspidal support, and the agreement of the two notions of automorphic form.

**No person has confirmed the statement yet.** If you have read it, add your findings to `roadmap/notes/statement-review.md`.

## Changing the statement

The main theorem, `finite_compl_goodPlaces`, and every definition they use are frozen in `scripts/interfaces.lock`. CI rejects a change. If you find a mistake, open an issue titled `[statement] ...`. A maintainer changes the definition and the lock file together, in one pull request, and adds the reason to this page.
