# Two definitions of automorphic forms over function fields

Written by AI agents (Claude) working for Deicyde, 28 December 2026, during the [review of the main statement](statement-review.md). **No human reader has checked the proof yet.**

The Lean definition [`IsAutomorphicForm`](../../Functoriality/Automorphic/Basic.lean) asks for three things: invariance under `G(F)`, smoothness, and an admissible span of the translates. The paper follows Bernstein and Lapid, who use constant terms and exponents instead. This note shows that both definitions give the same functions.

## The comparison

Let `G` be a connected reductive group over `F`, and let `φ` be a function on `G(F)\G(𝔸)` that is right invariant under an open subgroup. The following are equivalent.

* **(A)** `φ` is an automorphic form in the sense of Bernstein and Lapid, *On the meromorphic continuation of Eisenstein series*, arXiv:1911.02342v3 (BL), §§2.2 and 9.1.
* **(B)** The translates of `φ` under `G(𝔸)` span an admissible representation. This is `IsAutomorphicForm`.
* **(C)** For one place `v`, the translates of `φ` under `G(F_v)` span an admissible representation of `G(F_v)`.

So both notions give the same space of functions, and the same irreducible subquotients. The task [`audit-automorphic-definition`](../tasks/audit-automorphic-definition.md) asked for this comparison.

## Notation and facts

**Notation.** BL fix one place `v₀`. For a standard parabolic subgroup `P = MU` let `C_P` be the constant term, `δ_P` the modulus character, and `A_P` the lattice in the centre of `M(F_{v₀})` that BL define in §6.2. For characters `λ₁, …, λ_n` of `A_P` and `a₁, …, a_n ∈ A_P` let `D` be the product of the operators `a_i - λ_i(a_i)`, where `A_P` acts by left translation times `δ_P ^ (-1/2)`. We write `R` for right translation.

**Facts from the literature.**

1. `φ` satisfies (A) if and only if for every `P` there are characters `λ₁, …, λ_n` such that all operators `D` kill the cuspidal part of `C_P φ` (BL §9.1, Lemma, p. 44).
2. A smooth function on `G(F)\G(𝔸)` is zero if the cuspidal parts of all its constant terms are zero (BL (9.2), p. 43).
3. For given `P`, `λ₁, …, λ_n` and a compact open subgroup `K`, the cuspidal functions on `U(𝔸)M(F)\G(𝔸)/K` that are killed by all `D` form a finite-dimensional space (BL §9.2, Lemma, pp. 44–45). Here the finiteness of cusp forms of fixed level enters.
4. The Jacquet module of an admissible representation of `G(F_v)` is an admissible representation of `M(F_v)` (W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive groups*, Theorem 3.3.1, p. 35 of the version of 1993).

## Proof

**(A) implies (B).** Choose characters as in fact 1 for each of the finitely many `P`. Let `E` be the space of all smooth functions on `G(F)\G(𝔸)` that satisfy the conditions of fact 1 with these characters. Constant terms, cuspidal parts and the operators `D` commute with right translation. So `E` is stable under `G(𝔸)`, and it contains `φ`. Let `K` be a compact open subgroup. By fact 2 a function in `E^K` is determined by the cuspidal parts of its constant terms, and by fact 3 these lie in finite-dimensional spaces. So `E` is admissible, and so is the span of the translates of `φ`.

**(B) implies (C), for every place `v`.** The function `φ` is fixed by a compact open subgroup `K_v × K^v`, where `K^v` lies in the part of `G(𝔸)` away from `v`. This part commutes with `G(F_v)`, so `K^v` fixes the span `W` of the translates of `φ` under `G(F_v)`. For a compact open subgroup `K'` of `G(F_v)` the space `W^{K'}` lies in the `K' × K^v`-invariants of the span under `G(𝔸)`, and these are finite-dimensional.

**(C) implies (A).** Take the place in (C) as `v₀`. Let `W` be the span of the translates of `φ` under `G(F_{v₀})`, and let `K₀` be a good maximal compact subgroup of `G(F_{v₀})`. Write `g ∈ G(𝔸)` as `u m k g'` with `u ∈ U(F_{v₀})`, `m ∈ M(F_{v₀})`, `k ∈ K₀`, and `g'` away from `v₀`. An element `a ∈ A_P` normalizes `U` and commutes with `m` and `g'`, so `C_P φ(a g) = C_P(R(a) R(k) φ)(m g')`. For fixed `m g'` the linear form `ψ ↦ C_P ψ(m g')` on `W` is invariant under `U(F_{v₀})`, because `m` normalizes `U` and `g'` commutes with `U(F_{v₀})`. So it factors through the Jacquet module `W_U`, which is admissible by fact 4. Since `φ` is smooth, there are only finitely many functions `R(k) φ` with `k ∈ K₀`. Their images in `W_U` lie in a finite-dimensional space that is stable under the operators `R(a)`, namely in the invariants of a compact open subgroup of `M(F_{v₀})`, because `A_P` is central in `M(F_{v₀})`. These operators commute, so there are characters `μ₁, …, μ_n` of `A_P` such that all products of the operators `R(a_i) - μ_i(a_i)` vanish on this space. Hence all operators `D` with `λ_i = δ_P ^ (-1/2) μ_i` kill `C_P φ`, and so they kill its cuspidal part. By fact 1, `φ` satisfies (A).

## Remarks

The last step uses no growth condition, so moderate growth is automatic. Since (B) mentions no place, it does not matter which place is used in (A) and (C). The case `P = G` is the finiteness under the centre. It is a real condition: for `G = 𝔾ₘ` the indicator function of the ideles of degree 0 is smooth and invariant under `F^×`, but it has none of the three properties, because its translates are linearly independent.

## How this was checked

By hand: two agents wrote the proof independently of each other, and a third one went through it with BL §§2.2, 6.2, 9.1 and 9.2 and Casselman's theorem at hand. For the definition and for parts of their lemmas BL refer to C. Moeglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, which we did not open. Three steps were also proved in Lean, in test files that are not in the repository: the one from (B) to (C), the finiteness under the centre, and an abstract form of the finiteness of constant terms under `A_P`.
