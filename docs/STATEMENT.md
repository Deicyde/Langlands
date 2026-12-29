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
| Connected reductive group `G` | [`AbsoluteRootData G ι X Y`](https://github.com/TauCetiProject/TauCeti) (TauCeti) | A torus of `G` over `F` that is maximal over the algebraic closure, the root datum of its characters over the algebraic closure with a base, and a finite Galois extension that splits the torus. The Galois action on the based root datum is constructed from these data. They exist for every `G`: [`exists_absoluteRootData`](../Functoriality/Dual/Existence.lean). |
| `H` quasi-split, by pinned descent | [`PinnedForm k H`](../Functoriality/Group/PinnedForm.lean) | A constant split group over `k` with a pinning, a Galois action by pinned automorphisms, and an isomorphism with `H` over the separable closure. |
| `W_F` | [`WeilGroup k F`](../Functoriality/Weil/Global.lean) | Fibre product of `Γ_F` and `ℤ` over `ℤ̂`. The geometric Galois group is open. |
| `^LG = Ĝ(ℂ) ⋊ W_F` | [`DualGroup D`](../Functoriality/Dual/Basic.lean), [`DualGroup.LGroup`](../Functoriality/Dual/LGroup.lean) | The dual group is a variable: any pinned complex group with the dual based root datum and the dual action. |
| Admissible `r` | [`LHom k Gd Hd`](../Functoriality/Dual/LGroup.lean) | The paper writes `r(g, w) = (f(g) a(w), w)`; Lean has the homomorphism itself. |
| Automorphic representation | [`IsAutomorphic π`](../Functoriality/Automorphic/Basic.lean) | Irreducible quotient of a subrepresentation of the space of automorphic forms. |
| `π_v` | [`IsLocalComponent π v σ`](../Functoriality/Automorphic/Basic.lean) | `σ` is irreducible and smooth and maps nontrivially to the restriction of `π`. |
| Hyperspecial subgroup | [`IsHyperspecial G v K`](../Functoriality/Local/PrincipalSeries.lean) | Integral points of a reductive model. |
| `H(𝒪_v)`, `K_H(U)` | [`PinnedForm.standardSubgroup`, `PinnedForm.level`](../Functoriality/Group/PinnedForm.lean) | Integral points of the split group over the valuation ring of `F̄_v`. Trivial components outside the good places. |
| Satake parameter | [`IsSatakeParameter Gd Φ σ x`](../Functoriality/Local/Satake.lean) | A relation: `x` belongs to the class of `σ` over the geometric Frobenius `Φ`. |
| Closed points of the open set `U` | [`goodPlaces r π`](../Functoriality/Statement.lean) | Only finitely many places are missing ([`finite_compl_goodPlaces`](../Functoriality/GoodPlaces.lean)), and the set is infinite (`infinite_goodPlaces`). Both are proved. |
| The conclusion | [`IsFunctorialLift P r π π'`](../Functoriality/Statement.lean) | |

## Choices that matter

**Satake parameters are a relation, not a function.** We say that `σ` is a constituent of the normalized unramified principal series of a character `χ`, and that `χ` corresponds to a point `τ` of the dual torus: `χ(λ(ϖ)) = τ(λ)` for dominant cocharacters `λ`. This is the classical description of the parameter. Each unramified representation has a parameter, and only one up to conjugation under the dual group. Both facts are proved for every reductive group (`exists_isSatakeParameter` and `IsSatakeParameter.exists_conj` in [`SatakeClass.lean`](../Functoriality/Local/SatakeClass.lean)), the second one with the Satake isomorphism ([`SatakeIsomorphism.lean`](../Functoriality/Local/SatakeIsomorphism.lean)). The conclusion of the theorem is worded so that it is not empty without these facts: `IsFunctorialLift.exists_parameter` claims that `π` has a parameter at each good place.

**The data are variables.** The theorem holds for every choice of absolute root datum, dual group and pinned form. If one of these types were empty, the theorem would say nothing. This doesn't happen: `exists_absoluteRootData` and `DualGroup.nonempty` are proved, and `nonempty_pinnedForm_iff` says that `PinnedForm k H` is nonempty exactly when `H` has a Borel subgroup over `F`. Its proof still uses an open goal, `PinnedForm.nonempty_of_isBorelOver`. The choice of these data does not matter, and this is proved: for any two choices of all of them the L-homomorphisms correspond to each other, and `π` has a functorial lift for the one choice exactly if it has one for the other ([`exists_lHom_equiv_hasFunctorialLift_iff`](../Functoriality/ChoiceOfPinnedForm.lean)).

**The separable closure in `PinnedForm`.** `F` is not perfect, and an automorphism of its algebraic closure fixes the perfect closure. A first version of `PinnedForm` had an isomorphism over the algebraic closure only. That does not force `H` to be quasi-split, and the main theorem was false: for example, the multiplicative group of a quaternion algebra in characteristic 2 passed as a form of `GL₂`. The field `equiv_mem_range` repairs this.

**Any hyperspecial subgroup of `G`, the standard ones of `H`.** The paper covers two versions: a hyperspecial subgroup of `G(F_v)` is fixed at each place, or any one is accepted. Lean states the second. It has the largest set of good places and implies the first; deriving it is the task [`specified-source`](../roadmap/tasks/specified-source.md). On the side of `H` there is no such freedom. The subgroups are the standard ones of one pinned form over `F`, at all good places together. With an arbitrary hyperspecial subgroup at each place the theorem would be false, for example for `SL₂` over the curve `y² = x³ - x` over `𝔽₃`. For the same reason the lift for `G = H` and `r` the identity can be another member of the L-packet than `π`.

**Admissible instead of growth conditions.** An automorphic form is a function on `G(F)\G(𝔸)` whose right translates span an admissible representation. The paper follows Bernstein and Lapid. Both notions give the same functions, hence the same irreducible subquotients, and moderate growth is automatic. The proof is in [`automorphic-forms.md`](../roadmap/notes/automorphic-forms.md); so far only AI agents have checked it.

**The Weil form of the L-group.** The paper's theorem also covers L-groups formed with the full Galois group, by restriction to the Weil group. In Lean this is the corollary [`langlands_functoriality_galoisForm`](../Functoriality/GaloisForm.lean).

## Normalizations

- `Φ` is a **geometric** Frobenius: it acts on the residue field as the inverse of `x ↦ x ^ |κ(v)|`. TauCeti's local degree counts arithmetic Frobenius elements, so `Φ` has degree `-1`. The global `WeilGroup.degree` counts them too, so `Φ` at the place `v` has degree `-deg v`. The degree in the paper has the opposite sign. The main theorem does not depend on the sign, but a twist by a character of the degree does.
- Other texts use **arithmetic** Frobenius elements. For a given `r` this changes the lift, but for all `r` together the theorem is equivalent, because the change replaces `r` by its conjugate with the Chevalley involutions.
- `Φ` corresponds to a uniformizer. For `G = 𝔾ₘ` the parameter of an unramified character `χ` is `χ(ϖ) ⋊ Φ`.
- Principal series are normalized with the **positive** square root of the modulus character `δ_B`, and functions satisfy `f(bg) = δ_B(b)^(1/2) χ(b) f(g)`. Mathlib's `modularCharacter` of `B(F_v)` is `δ_B`, not its inverse; the module docstring of [`Local/PrincipalSeries.lean`](../Functoriality/Local/PrincipalSeries.lean) has the computation.
- Groups act on functions by right translation.
- Everything lives in `Type`: fields, groups and representations are not universe polymorphic.

## What has been checked, and by whom

So far only AI agents have compared the statement with the paper. The first two were the one that wrote it and one that read it without the first one's reasoning. The second found the error in `PinnedForm` described above. After the repair it judged the statement equivalent to Theorem 2.1. It checked by hand, not in Lean:

- `LHom` is the same as the paper's description by a cocycle with semisimple values, with the correct finite group;
- `IsAutomorphic` is the convention of irreducible subquotients;
- the variance in `DualGroup`: characters of the dual torus are cocharacters of `G`, simple roots are simple coroots, and the Galois action is the dual one;
- the topology of the Weil group and the sign of the degree;
- the modulus character, and the meaning of "dominant" in `IsSatakeParameter`;
- the Satake relation determines the class of `x` over `Φ`, and a parameter always exists.

It took for granted: the existence and isomorphism theorems for reductive groups, Flath's theorem, uniqueness of cuspidal support, and the agreement of the two notions of automorphic form. The last point has a proof now, see above.

Then five more agents read the statement independently of each other, and a sixth checked their findings. They found nothing in the Lean statement that has to change. The findings, what was checked in Lean and what by hand, and what is still open are in [`statement-review.md`](../roadmap/notes/statement-review.md).

**No person has confirmed the statement yet.** If you have read it, add your findings to the section for human readers in [`statement-review.md`](../roadmap/notes/statement-review.md).

## Changing the statement

The main theorem, `finite_compl_goodPlaces`, and every definition they use are frozen in `scripts/interfaces.lock`. CI rejects a change. If you find a mistake, open an issue titled `[statement] ...`. A maintainer changes the definition and the lock file together, in one pull request, and adds the reason to this page.
