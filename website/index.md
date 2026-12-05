---
layout: default
title: Home
---

# Algebraic Independence of the Carlitz Exponential and the Carlitz Period

Over the function field `k = F_q(θ)`, the **Carlitz exponential value**
`e_C(1) = ∑_{h ≥ 0} 1/D_h` and the **Carlitz period** `π̃` are the analogues of the
numbers `e` and `2πi`. Whether `e` and `π` are algebraically independent is a famous
open problem. In the function field setting, Denis proved in 1995 that `e_C(1)` and
`π̃` are algebraically independent whenever `q ≥ 3`; in 1997 he noted that his method
does not reach `q = 2`. Our literature search (see the README) found no later proof of
that case.

This project contains a complete, machine-checked proof in
[Lean 4](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4)
that the two values are algebraically independent over `F_q(θ)` for **every** finite
field `F_q`, including `q = 2`:

```lean
theorem Carlitz.algebraicIndependent_expOne_H :
    AlgebraicIndependent (k F) ![expOne, H]
```

Here `H = ∏_{h ≥ 1} (1 - θ^{1-q^h})`, and `π̃ = θ(-θ)^{1/(q-1)} / H`. The proof contains
no `sorry` and uses only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).

* [Source code, theorem statements and reproduction instructions](https://github.com/atodorov284/carlitz-independence)
* Archived on Zenodo: [doi:10.5281/zenodo.24851895](https://doi.org/10.5281/zenodo.24851895)

*Author: Aleksandar Todorov*
