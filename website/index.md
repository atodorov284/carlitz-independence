---
layout: default
title: Home
---

# Algebraic Independence of the Carlitz Exponential and the Carlitz Period

Over the function field `k = F_q(θ)`, the **Carlitz exponential value**
`e_C(1) = ∑_{h ≥ 0} 1/D_h` and the **Carlitz period** `π̃` are the analogues of the
numbers `e` and `2πi`. Whether `e` and `π` are algebraically independent is a famous
open problem. In the function field setting, Denis proved in 1995 that `e_C(1)` and
`π̃` are algebraically independent whenever `q ≥ 3`. To our knowledge, the case `q = 2`
has remained open since then.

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
`Quot.sound`). It has not yet been independently reviewed.

* [Source code, theorem statements and reproduction instructions](https://github.com/atodorov284/carlitz-independence)
* [Upstreaming dashboard]({{ "/dashboard.html" | relative_url }})

*Author: Aleksandar Todorov ([ORCID](https://orcid.org/0009-0004-3669-7521)). The Lean code was written under his direction by AI
agents: Claude Code (Claude Opus 5.5), OpenAI Codex (GPT-6.2) and Seaglass (opencode).*
