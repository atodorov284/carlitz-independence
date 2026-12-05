# Algebraic Independence of Carlitz Factorial Series and the Carlitz Period

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24851895.svg)](https://doi.org/10.5281/zenodo.24851895)

A Lean 4 / Mathlib formalization of the algebraic independence of the Carlitz
exponential value `e_C(1)` and the Carlitz period `π̃` over `F_q(θ)`, for **every**
finite field `F_q`, including the case `q = 2`. Denis proved the case `q ≥ 3` in 1995 and
noted in 1997 that his method does not reach `q = 2`; our literature search (see
[Prior work](#prior-work-and-literature-search)) found no later proof of that case.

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
in `F_q`, so it does not cover `q = 2`; in 1997 he wrote that `e` and `π` are
algebraically independent over `k` "sauf peut-être si q = 2", because "le corps des
constantes n'a pas assez d'éléments" (J. Number Theory 66, p. 185). Also in 1997 he
established the *linear* independence of `1`, `e_C(1)` and a normalized period over
`F_2(θ)` (Monatsh. Math. 123), which left polynomial relations of higher degree
unresolved. The pair `(1, π̃)` lies outside the two known cases of the Denis–Schanuel
conjecture. Those are Thiery's Lindemann–Weierstrass theorem for algebraic
arguments, and Papanikolas's theorem, building on Anderson–Brownawell–Papanikolas,
for arguments with algebraic exponential values.

This repository formalizes a proof of the algebraic independence of `e_C(1)` and
`π̃` that works **uniformly for all `q`**, including `q = 2`. For `q ≥ 3` it is a new,
independent proof of Denis's theorem.

### Prior work and literature search

We looked for any proof of the case `q = 2` after Denis's 1997 papers.

| Source | What it contains about `e_C(1)` and `π̃` |
|---|---|
| Denis, J. Number Theory 66 (1997), read in full | `q = 2` explicitly excluded (p. 185); its results for `p = 2` concern logarithms and the hypertranscendence of `π̃` |
| Denis, Monatsh. Math. 123 (1997) | linear independence of `1`, `e_C(1)` and a normalized period over `F_2(θ)` |
| Dion, Ann. Fac. Sci. Toulouse 9 (2000) | Brownawell–Waldschmidt analogue; cites Denis 1997 among the transcendence-degree results; nothing on this pair for `q = 2` |
| Pellarin, J. Théor. Nombres Bordeaux 29 (2017), survey of the Denis–Schanuel conjecture | records the algebraic independence of `e_C(1)` and `π̃` only for `q ≥ 3` |
| Fernandes (2021 survey); Maurischat, J. Number Theory (2022) (hypertranscendence of `π̃`) | no result on `e_C(1)` with `π̃` for `q = 2` |
| Papanikolas, Invent. Math. 171 (2008), and its Mahler-method reproof (Estienne, arXiv:2603.18832, 2026) | algebraic independence of `π̃` and Carlitz *logarithms* of algebraic points; `e_C(1)` is not of that form |
| Web and arXiv searches, 29 November and 5 December 2026 | no further result |

We found no proof of the case `q = 2`. A search of this kind cannot exclude
results we did not find, so priority for `q = 2` is not established beyond it.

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
   makes the positive-degree terms `S_b(e_C(1)) H^b` linearly independent over `k`
   (Lemma 1).
2. **A common denominator for many Frobenius powers.** The factorial identity
   `D_h = D_{h-r}^{q^r} K_r(θ^{q^h})` lets the partial sums of several Frobenius powers of
   the relation share the single factorial denominator `D_n`. It also makes their
   errors start at the same index.
3. **Cancellation.** The Frobenius coordinates `r` are the columns of a square matrix
   whose rows are a target row, period rows and exponential rows. The auxiliary value
   pairs the relation's approximants with the cofactors of the target row, which
   annihilate every other row. Split each factorial error at index `n + g` (*early*
   and *late* errors) and the period tail at the first surviving index `ν`. The
   pairing removes exactly:
   * the low coefficients of the product expansion of `H` (period rows), and
   * the early factorial errors multiplied by the low part of the period tail
     (exponential rows).

   Two kinds of mixed term remain: early errors times the high part of the period
   tail, and late errors times the whole period tail. Lean shows that both are
   smaller than the first surviving period term `θ^{-νM}` by a factor tending to zero
   in the multiplicative valuation (`Assembly/CrossTerms`). Hence the auxiliary value
   has exactly the valuation of that term, `w(x_n) = |λ| · θ^{-νM}` for all large `n`
   (`Assembly/Auxiliary`).
4. **Nonvanishing.** After normalization the cofactor pairing tends to a signed product
   of Moore determinants, one per block of rows, and a Moore determinant is nonzero
   when the block's limiting entries are linearly independent over `F_q`. The blocks
   need two different inputs:
   * the *period block* (target and period rows) is independent by Lemma 1 together
     with the first surviving coefficient, a coefficient of the period expansion whose
     degree exceeds the cutoff `L` (`linearIndependent_periodBlock`);
   * the *exponential blocks* have limits `H^b · η` with `η` polynomials in `θ`, and are
     independent because `H` is transcendental (`linearIndependent_expBlock`).

   The order matters. The transcendence of `H` is proved first, by the same argument
   applied to a relation `∑_b c_b H^b = 0` with constant coefficients in the
   exponential variable: there are no exponential errors, so the matrix has no
   exponential rows and only the period block is needed (`transcendental_H`). The
   joint theorem then uses that transcendence for its exponential blocks.
5. **Contradiction.** The auxiliary value is a nonzero element of `k`, and its
   valuation grows like `ν M`, where the surviving index `ν` is exponential in the
   cutoff `L`. Its denominator has degree only `O(L²) · M`. Choosing `L` large gives a
   contradiction.

The transcendence of `e_C(1)` is proved separately, by the factorial-denominator
argument with the period omitted (`Foundations/ExponentialTranscendence`).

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
