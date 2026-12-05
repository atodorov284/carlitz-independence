# Algebraic Independence of Carlitz Factorial Series and the Carlitz Period

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24851895.svg)](https://doi.org/10.5281/zenodo.24851895)

A Lean 4 / Mathlib formalization of the algebraic independence of the Carlitz
exponential value `e_C(1)` and the Carlitz period `π̃` over `F_q(θ)`, for **every**
finite field `F_q`, including the case `q = 2`, which has been open for about 30 years.

> **Status: pre-release.** The proof is complete and kernel-checked, with no `sorry`
> and only the standard axioms (see [Verification](#verification)).

## Background and motivation

The numbers `e` and `π` are both transcendental, but it is unknown whether they are
algebraically independent over `ℚ`. There is a well-developed analogue over function fields of positive characteristic. There, `ℤ`, `ℚ` and `ℂ` are replaced by `A = F_q[θ]`, `k = F_q(θ)` and `ℂ_∞`, the completion of an algebraic closure of `k_∞ = F_q((1/θ))`.

In this setting the role of the exponential function is played by the **Carlitz
exponential** (Carlitz, 1935)

```
e_C(z) = ∑_{h ≥ 0} z^{q^h} / D_h,      D_0 = 1,   D_h = (θ^{q^h} - θ) D_{h-1}^q,
```

whose coefficients involve the **Carlitz factorials** `D_h`. The kernel of `e_C` is a
free `A`-module of rank one. Its generator `π̃`, the **Carlitz period**, is
determined up to `F_q^×`, and is the analogue of `2πi`. The values `e_C(1)` and `π̃`
are thus the function field analogues of `e` and `2πi`.

Their individual transcendence over `k` goes back to Wade (1941). Denis proved in
1995 that `e_C(1)` and `π̃` are algebraically independent over `k` whenever `q ≥ 3`
(Acta Arith. 69, Corollaire 2(a)). His argument needs two distinct nonzero constants
in `F_q`, so it does not cover `q = 2`. In 1997 Denis established the *linear*
independence of `1`, `e_C(1)` and a normalized period over `F_2(θ)`, which left
polynomial relations of higher degree unresolved. To our knowledge, the algebraic
independence over `F_2(θ)` has remained open since then, for about thirty years.
Pellarin's 2017 survey of the Carlitz analogue of Schanuel's conjecture still
records the result only for `q ≥ 3`. The pair `(1, π̃)` lies outside the two known cases of the Denis–Schanuel
conjecture. Those are Thiery's Lindemann–Weierstrass theorem for algebraic
arguments, and Papanikolas's theorem, building on Anderson–Brownawell–Papanikolas,
for arguments with algebraic exponential values.

This repository formalizes a proof of the algebraic independence of `e_C(1)` and
`π̃` that works **uniformly for all `q`**, including `q = 2`.

## Main results

Let `F` be a finite field with `q` elements, `k = F(θ)`, and `k_∞ = F((1/θ))`, with
`v(θ) = -1`. Put

* `e_C(1) = ∑_{h ≥ 0} 1/D_h ∈ k_∞`,
* `H = ∏_{h ≥ 1} (1 - θ^{1-q^h}) ∈ k_∞` (the normalized reciprocal period),
* `π̃ = θ (-θ)^{1/(q-1)} / H`, the Carlitz period in its classical product form
  (Goss 1996; Pellarin 2017).

**Theorem.** `e_C(1)` and `H` are algebraically independent over `k`. Consequently
`e_C(1)` and `π̃` are algebraically independent over `k`, that is,
`trdeg_k k(e_C(1), π̃) = 2`.

```lean
theorem Carlitz.algebraicIndependent_expOne_H {F : Type*} [Field F] [Fintype F] :
    AlgebraicIndependent (k F) ![expOne, H]

theorem Carlitz.algebraicIndependent_expOne_fundamentalPeriod
    {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E] [Algebra (k F) E]
    (j : KInf F →ₐ[k F] E) (ρ : E)
    (hρ : ρ ^ (q F - 1) = -algebraMap (k F) E RatFunc.X) :
    AlgebraicIndependent (k F) ![j expOne, fundamentalPeriod j ρ]
```

Along the way the development also proves the individual transcendence of both values:

```lean
theorem Carlitz.transcendental_expOne : Transcendental (k F) expOne
theorem Carlitz.transcendental_H : Transcendental (k F) H
```

## Method

Suppose that `e_C(1)` and `H` satisfy a polynomial relation.

1. **Linearization.** The relation can be reduced to a relation `∑_b S_b(e_C(1)) H^b = 0`
   in which every `S_b` is affine `q`-linear. Choosing one of minimal degree in `H`
   makes the positive-degree terms linearly independent.
2. **A common denominator for many Frobenius powers.** The factorial identity
   `D_h = D_{h-r}^{q^r} K_r(θ^{q^h})` lets the partial sums of several Frobenius powers of
   the relation share the single factorial denominator `D_n`. It also makes their
   errors start at the same index.
3. **Cancellation.** A cancellation matrix with weighted blocks removes the first
   factorial error terms, all mixed exponential-period cross terms, and the low
   coefficients of the product expansion of `H`. After normalization its determinant
   tends to a product of Moore determinants, which are nonzero because of the linear
   independence in step 1.
4. **Contradiction.** The resulting rational auxiliary number is nonzero, and its
   valuation grows like `ν M`, where the surviving index `ν` is exponential in a cutoff
   `L`. Its denominator has degree only `O(L²) · M`. Choosing `L` large gives a
   contradiction.

The same argument with constant coefficients proves the transcendence of the period.

## Scope and fidelity

* **Ambient field.** `k F` is `RatFunc F`. `KInf F` is `LaurentSeries F`, with
  local parameter `u = 1/θ` and `θ = u⁻¹`. The `k`-algebra structure on `KInf F`
  (`fractionAlgebra`) is induced by `θ ↦ θ`, which is the completion at infinity. It
  is **not** Mathlib's coercion `RatFunc F → LaurentSeries F`, which expands at
  `θ = 0`. The statements use this structure through named local instances.
* **Definitions.** `expOne` and `H` are the limits, in the complete field `KInf F`,
  of the partial sums `∑_{h<n} 1/D_h` and of the partial products
  `∏_{i<n} (1 - θ^{1-q^{i+1}})`.
* **The period.** `fundamentalPeriod j ρ = -ρ^q / j(H)`, which equals
  `θ ρ / j(H)` for `ρ^{q-1} = -θ`. It is stated in any field `E` with a `k`-algebra
  map `j : KInf F → E` and such a root `ρ`, for example `ℂ_∞`. The roots `ρ` differ
  by elements of `F^×`, which matches the ambiguity of `π̃`. That this product
  generates the kernel of `e_C` is the classical product formula, which is cited,
  **not** formalized.
* **No hidden hypotheses.** The theorems assume only `[Field F] [Fintype F]`, plus,
  for the period, the defining equation of `ρ`.

## Verification

| Check | Result |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Build | `lake build` from a clean build directory, 35 project modules, `warningAsError = true`: succeeds |
| `sorry` | none |
| Axioms of the four theorems above | `propext`, `Classical.choice`, `Quot.sound` |
| Lean module system | every source file is a `module` |

The development was first checked in the authors' research environment, including
a full replay of every declaration from an empty kernel, Mathlib included.

## Statement file

[`Challenge.lean`](Challenge.lean) is a self-contained statement of the main theorems.
It imports only Mathlib and restates every definition the theorems use. Lean's
`lake comparator` checks that the development, imported through
[`Solution.lean`](Solution.lean), proves exactly these statements with the permitted
axioms ([`comparator.json`](comparator.json)). The *Palomar checks* workflow runs this
on GitHub Actions; locally it needs Linux with `bwrap` (`scripts/verify-comparator.sh`).
On any system, `scripts/check-challenge.sh` performs the same comparison of
definitions and statements in a few seconds.

## Reproducing

```bash
git clone https://github.com/atodorov284/carlitz-independence && cd carlitz-independence
lake exe cache get                       # Mathlib build cache for the pinned revision
lake build
lake env lean scripts/PrintAxioms.lean   # prints the axioms of the main theorems
```

## Structure

| Directory | Content |
|---|---|
| `Foundations/` | Carlitz factorials, the Laurent model of `k_∞`, the exponential and its aligned tails, transcendence of `e_C(1)` |
| `Period/` | the period product, stable coefficients, aligned tails, prefix denominators, normalization, `π̃` |
| `LinearAlgebra/` | Moore determinants, dominant block allocation, weighted determinant limits, cofactors |
| `Polynomial/`, `Cancellation/` | minimal relations, period-row independence, valuation dominance, determinant denominators |
| `Assembly/` | the complete argument: cancellation matrix, auxiliary value, cross terms, common denominator, the cancellation engine, transcendence of `H`, linearization and the main theorems |

## Authorship and use of AI

* **Aleksandar Todorov** ([ORCID 0009-0004-3669-7521](https://orcid.org/0009-0004-3669-7521)), together with ChatGPT (GPT-6.2), developed the mathematical proof and designed the formalization programme and directed its execution.
* The Lean code was written by AI agents under his direction:
  * **Claude Code** (Anthropic, Claude Opus 5.5) integrated the component lemmas
    and wrote the complete assembly of the proof (`Assembly/`): the cancellation
    engine, the transcendence of `H`, the linearization, the main theorems, and
    this repository's packaging.
  * **OpenAI Codex** (GPT-6.2) wrote most of the foundation and component modules.
  * **Seaglass**, an agent run through opencode, contributed component lemmas.
* The Lean kernel checks every proof.

## References

* G. W. Anderson, W. D. Brownawell, M. A. Papanikolas, *Determination of the algebraic relations among special Γ-values in positive characteristic*, Ann. of Math. 160 (2004), 237–313.
* L. Carlitz, *On certain functions connected with polynomials in a Galois field*, Duke Math. J. 1 (1935), 137–168.
* L. Denis, *Indépendance algébrique et exponentielle de Carlitz*, Acta Arith. 69 (1995), 75–89.
* L. Denis, *Irrationalité de valeurs associées à l'exponentielle de Carlitz*, Monatsh. Math. 123 (1997), 43–51.
* D. Goss, *Basic Structures of Function Field Arithmetic*, Springer, 1996.
* M. A. Papanikolas, *Tannakian duality for Anderson–Drinfeld motives and algebraic independence of Carlitz logarithms*, Invent. Math. 171 (2008), 123–174.
* F. Pellarin, *On a variant of Schanuel conjecture for the Carlitz exponential*, J. Théor. Nombres Bordeaux 29 (2017), 845–873.
* A. Thiery, *Théorème de Lindemann–Weierstrass pour les modules de Drinfeld*, Compos. Math. 95 (1995), 1–42.
* L. I. Wade, *Certain quantities transcendental over GF(pⁿ, x)*, Duke Math. J. 8 (1941), 701–720.

## Infrastructure

Based on the Lean community [LeanProject](https://github.com/leanprover-community/LeanProject)
template (CI, GitHub Pages, Blueprint support). The template's own instructions
are kept in [`docs/TEMPLATE_README.md`](docs/TEMPLATE_README.md).

## Citation

See [`CITATION.cff`](CITATION.cff). Archived on Zenodo: [doi:10.5281/zenodo.24851895](https://doi.org/10.5281/zenodo.24851895)
(all versions; v0.1.0 is [doi:10.5281/zenodo.24851896](https://doi.org/10.5281/zenodo.24851896)).

## License

Apache-2.0, see [`LICENSE`](LICENSE).
