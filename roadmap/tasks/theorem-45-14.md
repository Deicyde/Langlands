---
title: State Theorem 45.14, common denominators
kind: statement
area: automorphic-forms
milestone: M1
level: large
theorems: 45.14
sources: 64
needs: eisenstein-continuation
---
Put Theorem 45.14 into Lean. It is in the last section of the paper, but it is a general fact about automorphic forms, cites no other theorem, and the main argument needs it: a system of conditions on constant terms gives a finitely generated module over the ring of functions on a complex torus, so solutions have a common denominator.

Its algebraic core is the goal `existsUnique_linearMap_of_specializations`.

**Done when** the statement is in Lean and the roadmap row points to it.
