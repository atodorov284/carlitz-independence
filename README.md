# Algebraic Independence of Carlitz Factorial Series and the Carlitz Period

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)

A Lean 4 / Mathlib formalization of the algebraic independence of the Carlitz
exponential value `e_C(1)` and the Carlitz period `π̃` over `F_q(θ)`, for
**every** finite field `F_q`, including characteristic two.

> **Status: pre-release, not yet independently reviewed.** The proofs are complete
> and kernel-checked, with no `sorry` and only the standard axioms (see
> [Verification](#verification)). The formal statements have not yet been
> reviewed by anyone independent of the development. Please read
> [Scope and fidelity](#scope-and-fidelity) before citing.

## Main results

Let `F` be a finite field with `q` elements, `A = F[θ]`, `k = F(θ)` and
`k_∞ = F((1/θ))` the completion of `k` at infinity, normalized by `v(θ) = -1`.

* The **Carlitz factorial**: `D_0 = 1`, `D_h = [h] D_{h-1}^q` with `[h] = θ^{q^h} - θ`.
* The **Carlitz exponential at 1**: `e_C(1) = ∑_{h ≥ 0} 1 / D_h ∈ k_∞`.
* The **normalized reciprocal period**: `H = ∏_{h ≥ 1} (1 - θ^{1 - q^h}) ∈ k_∞`.
* The **Carlitz period** in its product normalization: for a root `ρ` of
  `ρ^{q-1} = -θ`, `π̃ = -ρ^q / H = θ ρ / H`.

**Theorem.** `e_C(1)` and `H` are algebraically independent over `k`.
Consequently, `e_C(1)` and `π̃` are algebraically independent over `k`.

```lean
theorem Carlitz.algebraicIndependent_expOne_H {F : Type*} [Field F] [Fintype F] :
    AlgebraicIndependent (k F) ![expOne, H]

theorem Carlitz.algebraicIndependent_expOne_fundamentalPeriod
    {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E] [Algebra (k F) E]
    (j : KInf F →ₐ[k F] E) (ρ : E)
    (hρ : ρ ^ (q F - 1) = -algebraMap (k F) E RatFunc.X) :
    AlgebraicIndependent (k F) ![j expOne, fundamentalPeriod j ρ]
```

Two intermediate results are of independent interest:

```lean
theorem Carlitz.transcendental_expOne : Transcendental (k F) expOne
theorem Carlitz.transcendental_H : Transcendental (k F) H
```

For `q ≥ 3` the independence of `e_C(1)` and `π̃` follows from work of Denis.
Pellarin (2017) records the case `q = 2` as open.

## Scope and fidelity

* **Ambient field.** `k F` is `RatFunc F`. `KInf F` is `LaurentSeries F`, with
  local parameter `u = 1/θ` (`HahnSeries.single 1 1`) and `θ = u⁻¹`. The
  `k`-algebra structure on `KInf F` is `fractionAlgebra`, induced by `θ ↦ θ`, which
  is the completion at infinity. It is **not** Mathlib's coercion
  `RatFunc F → LaurentSeries F`, which expands at `θ = 0`. The statements use this
  structure through named local instances.
* **Definitions as limits.** `expOne` and `H` are the limits, in the complete field
  `KInf F`, of the partial sums `∑_{h<n} 1/D_h` and of the partial products
  `∏_{i<n} (1 - θ^{1-q^{i+1}})`.
* **The period.** `fundamentalPeriod j ρ` is defined by the product formula above,
  in any field `E` with a `k`-algebra map `j : KInf F → E` and a root `ρ` of
  `ρ^{q-1} = -θ`. As `ρ` runs over the roots, these values run over the
  `F^×`-multiples of `π̃`. This matches the normalization of Anderson–Brownawell–Papanikolas,
  `π̃ = (-θ)^{q/(q-1)} ∏_{h ≥ 1}(1 - θ^{1-q^h})^{-1}`, up to the choice of root. The
  identification of this product with a generator of the kernel of the Carlitz
  exponential is cited (Khaochim–Papanikolas, eq. (1.1)), **not** formalized.
* **No further hypotheses.** The theorems carry no hypotheses beyond `[Field F]` and
  `[Fintype F]`, plus, for the period, the defining equation of `ρ`.

## Verification

| Check | Result |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (exact `lake-manifest.json` of the verified environment) |
| Clean build | `lake build`: 35 project modules, `warningAsError = true`, succeeds |
| `sorry` | none |
| Axioms of the four theorems above | `propext`, `Classical.choice`, `Quot.sound` |
| Lean module system | every source file is a `module` |

The development was first verified in its source research repository. There a
full replay of every declaration from an empty kernel, Mathlib included, also
passed. The files here are byte-identical to the verified ones, except for the
import prefix and the module-system headers.

## Reproducing

```bash
git clone <this repository> && cd carlitz-independence
lake exe cache get                       # Mathlib build cache for the pinned revision
lake build                               # builds the formalization
lake env lean scripts/PrintAxioms.lean   # prints the axioms of the main theorems
```

## Structure

| Directory | Content |
|---|---|
| `Foundations/` | Carlitz factorial, Laurent model of `k_∞`, the exponential and its aligned tails, transcendence of `e_C(1)` |
| `Period/` | the period product, stable coefficients, aligned tails, prefix denominators, normalization, `π̃` |
| `LinearAlgebra/` | Moore determinants, dominant block allocation, weighted determinant limits, cofactors |
| `Polynomial/`, `Cancellation/` | minimal relations, period-row independence, valuation dominance, determinant denominators |
| `Assembly/` | the argument from §3 to §10 of the source proof: cancellation matrix, auxiliary value, cross terms, common denominator, the cancellation engine, the transcendence of `H`, and the main theorems |

## Mathematical source

The formalization follows an informal proof, called "Note 15" below, of
`trdeg_k k(e_C(1), π̃) = 2` by simultaneous cancellation of factorial tails and
period coefficients. It also uses an internal verification note.
**TODO (maintainer): state the origin and authorship of these notes.**

Background literature: L. Denis on algebraic independence in positive
characteristic; F. Pellarin, *Remarks on Schanuel's conjecture for the Carlitz
module* (J. Théor. Nombres Bordeaux, 2017); C. Khaochim and M. Papanikolas,
*Effective rigid analytic trivializations for Drinfeld modules*; G. Anderson,
W. D. Brownawell and M. Papanikolas, *Determination of the algebraic relations among
special Γ-values in positive characteristic* (Ann. of Math., 2004).
**TODO: complete and verify the bibliographic details before release.**

## Contributions and use of AI

This formalization was produced inside a research workflow in which AI agents
wrote the Lean code under human direction. Nothing has yet been reviewed by a
human independent of the development.

* **Human direction (maintainer).** **TODO: name.** Set up the research programme,
  supplied the source notes, defined the task breakdown, and directed and
  integrated the agents.
* **Claude Code (Anthropic, Claude Opus 5.5).** Integrated the component lemmas,
  completed two component statements, and wrote the full assembly of the proof
  (`Assembly/`, 12 modules). That includes the transcendence of `H`, the
  linearization, the main theorems, and this repository's import and module-system port.
* **OpenAI Codex agents.** Most foundation and component modules (`Foundations/`,
  `LinearAlgebra/`, `Period/`, `Cancellation/`). Their commits are recorded under
  the maintainer's Git identity. **TODO: confirm.**
* **"seaglass" agent.** Component lemmas in `CofactorIsolation`, `StableCoefficient`,
  `Unit`, `Normalization` and `MinimalPeriodDegree`. **TODO: name the system and model.**

Per-file provenance is recorded in the Git history of the source research repository.

## Roadmap

Later releases will add the generalizations of the follow-up notes. These cover
several rational-kernel factorial series together with the period ("Note 18"), an
Ore-module independence criterion, and the algebraic independence of the
hyperderivatives of `e_C(1)` with `π̃`.

## Infrastructure

This repository is based on the Lean community
[LeanProject](https://github.com/leanprover-community/LeanProject) template (CI,
GitHub Pages, Blueprint support). The template's own instructions are kept in
[`docs/TEMPLATE_README.md`](docs/TEMPLATE_README.md).

## Citation

See [`CITATION.cff`](CITATION.cff).

## License

Apache-2.0, see [`LICENSE`](LICENSE).
