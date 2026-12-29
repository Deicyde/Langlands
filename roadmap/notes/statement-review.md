# The statement of the main theorem: what was checked

Written by AI agents (Claude) working for Deicyde, 28 December 2026. Read: [`Functoriality.langlands_functoriality`](../../Functoriality/Main.lean) and all definitions behind it, in this project and in TauCeti, at commit `116b1d3`. Five agents read the statement independently of each other: against the paper, the dual side, the local side, the global side, and in search of counterexamples. A sixth agent tried to refute every finding and repeated the most important arguments. **No human reader has confirmed any of this yet.** The definitions are the same at commit `1b2a914`, the latest one when this note was written.

**Result.** We found no mathematical difference between the Lean statement and Theorem 2.1 of the paper (p. 4), no hypothesis that can never be satisfied, and no conclusion that holds for a trivial reason. The readers reported 19 findings, twelve of them different. All are confirmed, and none needs a change of a Lean statement: eight concern the documentation or a missing lemma, and four name a condition that follows from the others. The search for counterexamples found none. For one non-trivial `r`, from the L-group of `𝔾ₘ` to the L-group of `GL₂`, the theorem itself is proved in Lean: over every global function field, every automorphic representation of `𝔾ₘ` has a functorial lift. What is left to check is listed under [What stays open](#what-stays-open). We did not examine whether the paper's proof is correct.

**How to read the tables.** *Lean* means that the claim was stated and proved in a test file that compiles with the definitions of commit `116b1d3`, without `sorry` and with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The sixth agent compiled all these files again. They are not in the repository. *Project* means that the claim is a theorem of this repository or of TauCeti that rests on no open goal. *By hand* means a written argument of one reader, and *by hand, twice* means that at least two agents made the argument. *Literature* means that a known theorem is used; the section [What stays open](#what-stays-open) says which texts nobody opened.

## Findings

### Documentation and missing lemmas

**1. The degree on the Weil group has the opposite sign in the paper.** The paper gives a geometric Frobenius element at `v` the degree `deg v` (Theorem 2.1, p. 4; Theorem 6.3, p. 109). `WeilGroup.degree` counts arithmetic Frobenius elements, so the same element has the degree `-deg v` there (Lean, two readers). The main theorem uses only the kernel of the degree and the topology, so it does not depend on the sign. Later statements do, because parameters are twisted there by powers of the degree. Example, with `q` the number of constants: the idele norm on `𝔾ₘ` has the Satake parameter `q ^ (-deg v)` at `v`. The character of the Weil group with this value at `Φ_v` is `q ^ (-d(w))` for the paper's degree `d`, and `q ^ (degree w)` for ours. The page on the statement and the tasks [`theorem-3-3`](../tasks/theorem-3-3.md), [`cusp-forms`](../tasks/cusp-forms.md) and [`curve-weil-group`](../tasks/curve-weil-group.md) should say this.

**2. The two notions of automorphic form are the same.** It was open whether `IsAutomorphicForm` and the definition of Bernstein and Lapid, which the paper follows, have the same irreducible subquotients. More is true: the same functions satisfy both. Two readers found a proof independently; it is in [`automorphic-forms.md`](automorphic-forms.md). The Lean definition is Definition 6.7 in the book of Getz and Hahn (GTM 300, p. 147). Its docstring names Borel and Jacquet instead. They ask for admissibility under `G(F_v)` at one place `v`, which looks different and is equivalent.

**3. What `AbsoluteRootData` contains.** The table in [`docs/STATEMENT.md`](../../docs/STATEMENT.md) describes a torus over the algebraic closure and a Galois action that is part of the data. In fact the torus is a subgroup of `G` over `F` that becomes maximal over the algebraic closure, and the Galois action on the based root datum is constructed from the torus. So nobody can put in a wrong action, and the goal `exists_absoluteRootData` contains Grothendieck's theorem that `G` has a maximal torus over `F` (SGA 3, XIV, 1.1). (It has been proved since.) Example: for the multiplicative group of a quaternion division algebra, the diagonal torus over the algebraic closure is not defined over `F` and cannot be used. Three readers found this.

**4. The action on the dual torus.** The docstring of `DualGroup.comapOfIso_action` says that the Galois group acts on the characters of `T̂` by its action on the cocharacters of `G`. The definition uses the action on the based root datum, that is, the natural action corrected by the Weyl group so that it preserves the base. Example: take the norm-one group of a quaternion division algebra and in it the norm-one torus of a separable quadratic field. The natural action on the cocharacters is by `-1`, the corrected one is trivial, and no pinned automorphism of `PGL₂` induces `-1`. The definition is right and the sentence is not.

**5. Algebraic or separable closure.** The docstring of `exists_absoluteRootData` speaks of characters over the separable closure, while the structure uses the algebraic closure. The characters are the same, because every torus splits over a finite separable extension. The wording should be corrected all the same, because the error that was found earlier in `PinnedForm` was about these two closures. (Corrected since.)

**6. Hyperspecial subgroups of `G` and of `H`.** Theorem 2.1 covers two versions: with prescribed hyperspecial subgroups of `G`, and with any. Lean states the second version, and it implies the first (Lean). For `H` there is no such freedom. Lean asks for a vector fixed by the standard subgroups that one pinned form over `F` gives at all good places together, and with an arbitrary hyperspecial subgroup at each place the theorem would be false. Example: `G` trivial, `H = SL₂`, and the curve `y² = x³ - x` over `𝔽₃`. There are seven elliptic, everywhere unramified parameters. Their lifts are cuspidal and have different Hecke eigenvalues, so seven independent cusp forms are needed. For the standard subgroups the space of cusp forms has dimension seven. If one takes the other class of hyperspecial subgroups at one rational point, it has dimension one. For the same reason the lift for `G = H` and `r` the identity can be another member of the L-packet than `π` itself.

**7. The set of good places is not empty, but no theorem says it, and an open goal is behind it.** `finite_compl_goodPlaces` uses the open goal `finite_setOf_not_isUnramifiedAt`. (At the commit that was read it also used `finite_setOf_not_exists_fixed`, which has been proved since.) The page on the statement should say so. Theorem 2.1 also says that the open set is not empty. This follows because `F` has infinitely many places (`TauCeti.Place.infinite`), but no theorem of the project says it. A corollary `infinite_goodPlaces` in [`GoodPlaces.lean`](../../Functoriality/GoodPlaces.lean) would, and it would show that the conclusion about Satake parameters is never empty. (Since then the goal has been proved, and the corollary has been added.)

**8. Two facts about the level have no lemma.** The docstrings of `PinnedForm.standardSubgroup` and `PinnedForm.level` say that integrality is the same condition for every embedding of the algebraic closures, and that `level S` is the full product of the standard subgroups at the places in `S`. If one of the two failed, the level group would be too small and the Lean theorem would be weaker than Theorem 2.1. Both are true (Lean). Four lemmas should be added to [`Group/QuasiSplit.lean`](../../Functoriality/Group/QuasiSplit.lean): one embedding is enough; each coordinate function of `H` is integral on the standard subgroups at almost all places; every family of elements of the standard subgroups at the places of `S` comes from an element of `level S`; an element of `H(F_v)` with `v ∈ S` lies in `level S` exactly when it lies in the standard subgroup.

### Conditions that follow from others

These four are harmless, and nothing has to change. A remark in the docstrings would save other readers the search for a hidden difference.

**9.** `DualGroup.isOpen_ker_action` follows from `DualGroup.comapOfIso_action`, and so does the multiplicativity of the action (Lean).

**10.** `IsFunctorialLift.isAdmissible` follows from `IsFunctorialLift.isAutomorphic` (project: `IsAutomorphic.isAdmissible`).

**11.** `IsGoodPlace.source` follows from `IsGoodPlace.exists_fixed`, because a group with a hyperspecial subgroup is unramified: the special fibre of the model has a Borel subgroup by Lang's theorem, this one lifts because the scheme of Borel subgroups is smooth, and the model splits over the integers of the maximal unramified extension (by hand, twice). One half of `IsGoodPlace.target`, the existence of a Borel subgroup of `H` over `F_v`, follows from the pinned form (project: `PinnedForm.exists_isBorelOver`). The other half is a real condition.

**12.** `LocalCocharacter.IsDominant.apply_eq_zero` follows from `LocalCocharacter.IsDominant.parabolic_le` if `B` is a Borel subgroup (by hand, twice).

### Two corrections to the reports

Two side remarks of the readers were wrong. No finding depends on them. In this project `k` has to be the full field of constants, because `IsGlobalFunctionField` requires that `k` is algebraically closed in `F`; one report says that this is not needed. And the trivial parameter of `PGL₂` does not show that the inverse of the modulus character would make the theorem false. For this one needs an irreducible parameter; see "Conventions" below.

## What was checked

### Against Theorem 2.1 of the paper

| Point | What we found | How |
|---|---|---|
| Field, places, adeles | `F` is a function field in one variable over the finite field `k`, and `k` is algebraically closed in `F`. A place is a normalized discrete valuation that is trivial on `k`, so every closed point of the curve occurs exactly once. | By hand, twice; `𝔽_p(x)` as an instance in Lean |
| The group `G` | It can be any connected reductive group. Being quasi-split is not assumed. | By hand, twice |
| The group `H` | A pinned form gives a Borel subgroup over `F`, so `H` is quasi-split. This excludes the counterexample in characteristic 2 to the first version of the definition. That every quasi-split group has a pinned form is an open goal. | Project |
| Choice of the pinned form | Two pinned forms of `H` differ by a pinned isomorphism of the split groups and an element of `H_ad(F)`. Conjugation by this element moves one level group to the other and keeps automorphic representations and Satake parameters. So the theorem for one pinned form gives it for every other one. | By hand, four readers |
| Admissible `r` | Every `LHom` has the form `(g, w) ↦ (f(g) a(w), w)`, where `f` is an algebraic homomorphism, `a` is continuous and every `(a(w), w)` is semisimple. Conversely, every homomorphism of this form is an `LHom`. | Lean |
| No condition of relevance | The paper has none and Lean has none. None is needed, because all parabolic subgroups of the L-group are relevant if `H` is quasi-split. | Literature (Borel, *Automorphic L-functions*, §§3.3, 8.2) |
| Good places | The four conditions are those of the paper. To be trivial on inertia for one embedding of the algebraic closures is the same as for all. A vector of `π` fixed by a hyperspecial subgroup at `v` is the same as such a vector of `π_v`. | Lean for inertia; the rest by hand, twice |
| Prescribed subgroups of `G` | This version follows from the main theorem: there are fewer good places, so the level group is smaller and there are fewer conditions. | Lean, from the main theorem |
| Galois form of the L-group | This version follows by restriction to the Weil group. It is now a corollary in [`GaloisForm.lean`](../../Functoriality/GaloisForm.lean). | Lean, from the main theorem |
| Level of the lift | One vector is fixed by the whole product over all good places, and the group is trivial at the other places. | Lean |
| One lift for all places | `π'` is chosen before the place, and the set of good places may be the whole curve. | Read off the statement |
| Satake parameters | `map_parameter` is written as an implication, but it gives equality of conjugacy classes, and `exists_parameter` makes sure that it says something. | Lean, if `IsSatakeParameter.exists_conj` is assumed |
| Does Lean claim more than the paper? | No. The root data, dual groups and pinned form are arbitrary in Lean, but the statement does not depend on their choice. | By hand; the choice of dual groups in the project |

### Dual side

| Point | What we found | How |
|---|---|---|
| Direction of the action | For a character `χ` of the torus of `G` and `z ∈ ℂˣ` let `χ ⊗ z` be the point of the dual torus with value `z ^ ⟨χ, y⟩` at the cocharacter `y`. In the L-group `w (χ ⊗ z) w⁻¹ = (wχ) ⊗ z`. This is the standard action and not its inverse. | Lean, two readers |
| Galois groups that are not commutative | With the opposite direction there would be no dual group if two Galois elements do not commute on the cocharacters, for example for a torus that is split by an `S₃`-extension. With the direction of the definition every torus has a dual group. | Lean |
| Coroots | `DualGroup.reflection_mem_weylGroup` determines the coroots, also when 2 divides a root or a coroot. Without this field a dual group of `GL₂` could not be told from one of `PGL₂ × 𝔾ₘ`. | Lean; the pairs `SL₂`/`PGL₂` and `Sp₄`/`SO₅` by hand |
| `GL_n` | An absolute root datum of `GL_n` exists over every field, and `GL_n(ℂ)` with the trivial action is a dual group. | Lean |
| Quasi-split unitary groups | `g ↦ J g⁻ᵀ J⁻¹` with alternating signs in `J` preserves the standard pinning of `SL_n`. With this action `SL_n(ℂ)` is a dual group for the root datum of a quasi-split form of `PGL_n`. Without the signs the pinning is not preserved. | Lean; the root datum of an actual unitary group is a hypothesis |
| Uniqueness | Two dual groups of the same root datum are isomorphic by exactly one pinned isomorphism, and lifts correspond to each other. | Project (existence of the isomorphism since #98) |
| Semisimple elements | They are tested in the extension of `Ĝ(ℂ)` by the image of the Weil group in the automorphisms of the based root datum. If `w` acts trivially, `(g, w)` is semisimple exactly when `g` is. So `w ↦ (u ^ deg w, w)` with `u ≠ 1` unipotent is excluded. | Lean |
| Continuity of `r` | It is equivalent to continuity of the cocycle `a`. The topology of `Ĝ(ℂ)` is the usual one. | Lean |
| Weil group | It is a subgroup of the Galois group. The elements of degree 0 are open and compact in it and carry the topology of the Galois group. | Lean, two readers |
| Characteristic `p` | We looked for other places where the algebraic closure could hide something inseparable. There are none: characters, cocharacters and the splitting field are defined over the separable closure. | By hand, twice |

### Local side

| Point | What we found | How |
|---|---|---|
| Modulus character | `modularCharacter` of `B(F_v)` is `δ_B`, the factor by which conjugation changes the measure of `B(F_v)`, and not its inverse. At `diag(ϖ, 1)` in `GL₂` it is `1/q_v`. | Lean, for every group, and explicitly for `GL₂` |
| Principal series | The induction is normalized with the positive square root. The Hecke operator of `diag(ϖ, 1)` on `GL₂` has the eigenvalue `√q (χ₁ + χ₂)`, which is symmetric, as it must be. | Lean |
| "Dominant" | It means that all roots of `B` have a nonnegative pairing with the cocharacter. For the upper triangular `B`, `diag(t, 1)` is dominant and `diag(1, t)` is not. | Project; the example in Lean |
| Number of equations in `IsSatakeParameter` | There are enough: `λ(ϖ)` lies in `B(F_v)` for every dominant `λ`, the dominant `λ` over `F_v` generate the cocharacters fixed by `Φ`, and the values at these determine the class. There are not too many: `λ ↦ χ(λ(ϖ))` is the restriction of one homomorphism on the cocharacters, so the equations do not contradict each other. | In Lean for all groups: `λ(ϖ)` lies in `B(F_v)`, and the values determine the class. The rest in Lean for split tori, otherwise by hand, twice |
| Independence of the choices | The relation does not depend on the uniformizer, the embedding, the Frobenius element, the Borel subgroup, the maximal torus or the hyperspecial subgroup. | Uniformizer in Lean; embedding and Frobenius in the project; the rest by hand |
| Tori | Every representation with a parameter is an unramified character, and its value at `λ(ϖ)` is the value of the parameter at `λ`. If `T(F_v)` has a hyperspecial subgroup, every unramified character has a parameter. Two parameters that agree on the cocharacters fixed by `Φ` are conjugate, so the parameter is unique. | Lean, for split and non-split tori; split tori also in the project ([`Examples/SplitTorusSatake.lean`](../../Functoriality/Examples/SplitTorusSatake.lean)); that all cocharacters fixed by `Φ` are defined over `F_v` by hand |
| Hyperspecial subgroups | The definition is the characterization of Tits (*Reductive groups over local fields*, 3.8.1). These subgroups are compact, and every connected reductive group has them at almost all places. | Literature; compactness and existence in the project |
| Unramified groups | The two conditions together mean: quasi-split over `F_v` and split over an unramified extension. The condition on the Borel subgroup is needed, because the action on the based root datum is trivial for a quaternion division algebra. | By hand, twice |
| Standard subgroup of `H(F_v)` | For every pinned form it is the group of Galois equivariant points of the split group with integral coordinates. At a good place these are the integral points of the reductive model that descent gives. | First sentence in Lean; second in the project ([`PinnedForm.isHyperspecial_standardSubgroup`](../../Functoriality/Group/QuasiSplit.lean)) |
| Frobenius and inertia | `Φ` acts on the residue field as the inverse of `x ↦ x ^ q_v`. The matching at good places does not depend on the choice of `Φ`. | Project |

### Global side

| Point | What we found | How |
|---|---|---|
| `G(𝔸)` | The group law and the topology are the usual ones (Conrad, *Weil and Grothendieck approaches to adelic points*, 2.1 and 3.6). Compact open subgroups exist, so "admissible" is a real condition. | Literature; the last sentence in Lean |
| Automorphic representations | They are the irreducible subquotients of one representation, the space of all automorphic forms. | Lean; now in the project ([`Automorphic/Space.lean`](../../Functoriality/Automorphic/Space.lean)) |
| Centre | Automorphic forms are finite under the centre of `G(𝔸)`; this follows from the definition. No central character and no unitarity is required, as in the paper. | Lean |
| Characters | Every homomorphism `G(𝔸) → ℂˣ` with open kernel that is trivial on `G(F)` is an automorphic representation. | Lean; now in the project ([`Automorphic/Character.lean`](../../Functoriality/Automorphic/Character.lean)) |
| Local components | By Flath's theorem the definition gives the component `π_v`. It exists and is unique up to isomorphism, so `map_parameter` cannot be satisfied by a convenient choice. | Project |
| Everything in `Type` | Nothing is lost: all fields, coordinate rings and irreducible smooth representations that occur have an isomorphic copy there. | By hand |
| Open goals inside definitions | A program followed all constants that the definitions use. None of them uses `sorry`. | Lean |

## Special cases

| Case | What we found | How |
|---|---|---|
| `H` trivial | The lift is the trivial representation, for every automorphic `π`. | Project ([`Examples/MainTheoremToTori.lean`](../../Functoriality/Examples/MainTheoremToTori.lean)) |
| `H` a split torus, `G` arbitrary | Every automorphic `π` has a lift along every `r`. It is an automorphic character of `H(𝔸)`. | Project ([`Examples/MainTheoremToTori.lean`](../../Functoriality/Examples/MainTheoremToTori.lean)) |
| Split tori of any rank | Let `r` be dual to a homomorphism `f : T₂ → T₁`, twisted by `t ^ (deg w)` for a point `t` of the dual torus. For every automorphic character `ω` of `T₁(𝔸)`, ramified or not, the lift is `ω ∘ f` times the unramified character that belongs to `t`. This holds for every pinned form, and no hypothesis is left. | Lean, with a copy of one newer project file; a criterion for lifts between split tori in the project ([`Examples/SplitTorusLift.lean`](../../Functoriality/Examples/SplitTorusLift.lean)) |
| Other tori | The lift comes from Langlands' theorem on the parameters of tori. | Literature; the local part in Lean |
| `G = H = GL₂`, `r` the identity, `π` trivial | All conclusions hold with `π' = π`. The Satake parameter is `diag(√q_v, 1/√q_v) ⋊ Φ`, and all dominant cocharacters are covered. All places are good. | Lean |
| `G = 𝔾ₘ`, `H = GL₂`, `r(z ⋊ w) = z · diag(\|w\| ^ (-1/2), \|w\| ^ (1/2)) ⋊ w` | Here `\|w\| = q ^ (degree w)`, so `\|Φ_v\| = 1/q_v`. For every automorphic character `ω`, ramified or not, the lift is `ω ∘ det`, for every pinned form of `GL₂`. No hypothesis is left. The good places are those where `ω` is unramified. | Lean, with copies of four newer project files |
| `H = GL_n`, `PGL_n`, `SL_n` | The Lean statement follows from the theorems of L. Lafforgue and V. Lafforgue, also if `p` divides `n`. So there is no counterexample among these groups. | By hand |
| `SL₂` in genus 0 and 1, everything unramified | The number of elliptic parameters is equal to the dimension of the space of cusp forms of standard level, for odd and for even `q`. | By hand; the curve in finding 6 twice |
| Dihedral parameters of `SL₂` | The member of the L-packet with standard vectors at all good places satisfies the multiplicity formula of Labesse and Langlands. The reason is that the canonical class of the curve is a square in the divisor class group. | By hand, twice |
| Other quasi-split `H` | The standard level at all good places at once fits the expected multiplicity formula: the vectors belong to one global Whittaker datum, because the canonical class is a square and `2ρ^∨` is defined over `F`. | By hand, twice; the formula is a conjecture |
| `PGL₂ × PGL₂ → SO₅`, `π = σ ⊠ 1` with `σ` cuspidal, `ε(1/2, σ) = -1`, no local component of `σ` in the discrete series | By the expected multiplicity formula no representation in the discrete spectrum has the required parameters. A constituent of an induced representation has them, and it is automorphic as a subquotient. So a definition by cusp forms or square-integrable forms would be too narrow. | By hand, twice |
| Trivial representations of `U(2)` and `U(3)` at an unramified place | Take the Hecke operator that sums over the hyperspecial vertices at distance 2 in the tree. For the trivial representation the parameter gives the number of these vertices, `q² + q` for `U(2)` and `q⁴ + q` for `U(3)`. In general the eigenvalue is a symmetric function of the parameter, as it must be; with the inverse modulus it would not be symmetric. | By hand, twice |
| Restriction of scalars of `GL₂` from an unramified extension | The parameter agrees with the parameter of `GL₂` over the extension. | By hand |
| Unbounded parameters, central twists, characteristics 2 and 3, centres that are not smooth | We found nothing that breaks the statement. | By hand |

**Conventions.** We asked what would happen with other choices. With negative square roots at all places the theorem would be false: the trivial parameter of `PGL₂` would ask for an automorphic representation with the class of `-1` at every place. By the known theorems for `GL₂` it would have a semisimple Galois parameter with trace `-2` at almost all Frobenius elements, hence everywhere by Chebotarev's theorem, but the trace at `1` is `2`. With the inverse of the modulus character the Satake parameter would no longer be unique: the trivial representation of `GL₂(F_v)` would have the two parameters `diag(√q, 1/√q)` and `diag(√q³, 1/√q³)`. The theorem would be false as well, for every irreducible parameter of `PGL₂` with finite image: the lift would have the classes `diag(α_v q_v, 1/(α_v q_v))` with an eigenvalue `α_v` of the Frobenius element, which is too large for a cuspidal representation, and in a principal series the `α_v` would come from one global character, so that the parameter would be reducible. Exchanging geometric and arithmetic Frobenius elements everywhere would only replace `r` by its conjugate with the Chevalley involutions, and the theorem for all `r` would be equivalent. The example `𝔾ₘ → GL₂` in the table is therefore a test of the square root, and not of the kind of Frobenius element.

## What stays open

* **No human reader has confirmed the statement.** A reader who has little time should look at the points that are only checked by hand: the choice of the pinned form, the standard subgroup at a good place, the equations in `IsSatakeParameter` for groups that are not commutative, and the comparison in [`automorphic-forms.md`](automorphic-forms.md).
* **Open goals.** The comparison uses two standard facts that have no proof in the project yet: `PinnedForm.nonempty_of_isBorelOver` and `IsSatakeParameter.exists_conj`. They were checked by hand and against references, and they seem to be true as stated. If one of them turned out to be false, a definition would have to be changed. Since commit `116b1d3` these have been proved: the existence of the root datum and of the dual group, `finite_setOf_not_isUnramifiedAt`, `finite_setOf_not_exists_fixed`, `PinnedForm.isHyperspecial_standardSubgroup` and `exists_isSatakeParameter`.
* **Lean tests.** For groups that are not commutative they cover only one-dimensional representations of `GL₂`. There is no test in Lean of the global statement with an infinite-dimensional `π'`, with a target that is not split, or with an `r` that is ramified somewhere.
* **Independent evidence for the conclusion.** For a quasi-split `H` other than tori, `GL_n`, `PGL_n` and `SL_n` we can only say that the full standard level agrees with a conjecture.
* **Texts that nobody opened.** Borel and Jacquet, *Automorphic forms and automorphic representations*, §5: what we say about it rests on K. Buzzard's notes *Automorphic forms over function fields* (p. 2). Moeglin and Waldspurger, *Spectral decomposition and Eisenstein series*, I.2–I.3: we used it only through Bernstein and Lapid. Cartier's survey: the reference to its §3.6 in the docstring of `IsSatakeParameter.exists_conj` is not confirmed. From Borel's article *Automorphic L-functions* one reader read the places on the Satake parameter (§§6, 7, 9.5 and 10.4); for §§3.3, 8 and 15 on admissible homomorphisms no reader says so. The same holds for SGA 3, for Labesse and Langlands, and for Weil's theorem on the canonical class (*Basic Number Theory*, XIII.12): they are cited, but no reader says that they looked at the text.
* **The paper's proof** was not part of this review.

It would help to add to the project: the corollary `infinite_goodPlaces`, the four lemmas of finding 8, a lemma that the degree of a geometric Frobenius element at `v` is `-deg v`, and the test files for `GL₂` as examples. The present examples have a torus or the trivial group as target, so they do not test the modulus character and its square root.

## Findings of human readers

None yet. If you have read the statement, add a paragraph here with your name, the commit, the definitions that you read and what you found. For each problem, open an issue with the title `[statement] ...` as well.
