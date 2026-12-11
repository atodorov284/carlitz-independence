# Algebraic Independence of Carlitz Factorial Series and the Carlitz Period

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24851895.svg)](https://doi.org/10.5281/zenodo.24851895)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-05-000044.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000044&version=2)

A Lean 4 / Mathlib formalization of a general theory of algebraic independence for
**Carlitz factorial series**, and of its consequences for the Carlitz exponential and the
Carlitz period. In particular, the Carlitz exponential value $e_C(1)$ and the Carlitz period
$\widetilde{\pi}$ are algebraically independent over $\mathbb{F}_q(\theta)$ for **every** finite
field $\mathbb{F}_q$, including the case $q = 2$ left open by Denis.

The paper describing these results is available as a preprint:
A. Todorov, *Algebraic Independence of Carlitz Factorial Series and the Carlitz Period*,
Hexagon preprint [hexagon:2612.00927v1](https://hexagonmath.org/2612.00927v1) (2026).
A PDF copy is included in this repository as
[`paper/carlitz-independence-preprint.pdf`](paper/carlitz-independence-preprint.pdf).

> **Status: registered.** The formalization is registered in the
> [Palomar registry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000044&version=2) as entry `PALOMAR-2026-12-05-000044`, version 2, checked at commit
> `a0cae76`. The proofs are complete and kernel-checked, with no `sorry` and only the standard
> axioms (see [Verification](#verification)).

## Background and motivation

Two of the most familiar transcendental numbers are $e$ and $\pi$, whose transcendence was
established by Hermite in 1873 and Lindemann in 1882. Despite these classical results, it
remains unknown whether $e + \pi$ or $e\pi$ is transcendental, although at least one of them
must be: if both were algebraic, $e$ and $\pi$ would be roots of a quadratic polynomial with
algebraic coefficients, and would therefore be algebraic themselves.

A more general open problem is whether $e$ and $\pi$ are algebraically independent over
$\mathbb{Q}$, that is, whether $P(e, \pi) \neq 0$ for every nonzero polynomial
$P \in \mathbb{Q}[X, Y]$. This is a special case of Schanuel's conjecture, which predicts that
for all $\mathbb{Q}$-linearly independent complex numbers $z_1, \ldots, z_n$,

$$
\mathrm{trdeg}_{\mathbb{Q}} \mathbb{Q}\bigl(z_1, \ldots, z_n, \exp(z_1), \ldots, \exp(z_n)\bigr) \geq n.
$$

There is an analogous theory over function fields of positive characteristic, in which the
exponential function is replaced by the **Carlitz exponential**. Let $\mathbb{F}_q$ be the finite
field with $q$ elements, and let $A = \mathbb{F}_q[\theta]$ and $k = \mathbb{F}_q(\theta)$. The
completion of $k$ at infinity is $k_\infty = \mathbb{F}_q((1/\theta))$. Let $\mathbb{C}_\infty$ be the
completion of an algebraic closure of $k_\infty$, and $\overline{k}$ the algebraic closure of $k$ in
$\mathbb{C}_\infty$. The Carlitz exponential is

$$
e_C(z) = \sum_{h \geq 0} \frac{z^{q^h}}{D_h}, \qquad D_0 = 1, \qquad
D_h = \prod_{j=0}^{h-1} \bigl(\theta^{q^h} - \theta^{q^j}\bigr) \quad (h \geq 1),
$$

with the **Carlitz factorials** $D_h \in A$. The kernel of $e_C$ is a free $A$-module of rank
one, while a generator $\widetilde{\pi}$ is called a **Carlitz period**, and is determined up to a
nonzero element of $\mathbb{F}_q$. Fixing a $(q-1)$-st root $\rho$ of $-\theta$, one may take

$$
\widetilde{\pi} = \theta \rho \prod_{h \geq 1} \bigl(1 - \theta^{1-q^h}\bigr)^{-1}.
$$

The elements $e_C(1)$ and $\widetilde{\pi}$ are the function field analogues of $e$ and $2\pi i$.

In 1995 Denis proposed a positive-characteristic analogue of Schanuel's conjecture. For the
Carlitz exponential it asserts that for all $k$-linearly independent
$u_1, \ldots, u_t \in \mathbb{C}_\infty$,

$$
\mathrm{trdeg}_k k\bigl(u_1, \ldots, u_t, e_C(u_1), \ldots, e_C(u_t)\bigr) \geq t.
$$

When the $u_i$ are algebraic over $k$, this **Denis–Schanuel conjecture** follows from Thiery's
analogue of the Lindemann–Weierstrass theorem. When the values $e_C(u_i)$ are algebraic, it
follows from Papanikolas's work on the Galois theory of Anderson–Drinfeld motives. Taking
$u_1 = 1$ and $u_2 = \widetilde{\pi}$, which belongs to neither case, gives the motivating
problem:

> **Are $e_C(1)$ and $\widetilde{\pi}$ algebraically independent over $k$ for every prime power $q$?**

Their individual transcendence goes back to Wade (1941). In 1995 Denis proved their algebraic
independence for $q \geq 3$ (Acta Arith. 69, Corollaire 2(a)). His argument needs two distinct
nonzero constants in $\mathbb{F}_q$, so it does not cover $q = 2$. In 1997 he stated the
independence of $e_C(1)$ and $\widetilde{\pi}$ again with the exception of $q = 2$, noting that in
that case the field of constants has too few elements (J. Number Theory 66, p. 185). Also in 1997
he established the *linear* independence of $1$, $e_C(1)$ and a normalized period over
$\mathbb{F}_2(\theta)$ (Monatsh. Math. 123), leaving polynomial relations of higher degree
unresolved.

This repository answers the motivating problem for every $q$. To this end it develops a
general theory of algebraic independence for a class of series containing the values of the
Carlitz exponential and of its coefficient hyperderivatives: a necessary and sufficient
criterion for algebraic independence, and the relation of these values to the Carlitz period.
For $q \geq 3$ this gives a new, independent proof of Denis's theorem.

### Prior work and literature search

We looked for any proof of the case $q = 2$ after Denis's 1997 papers.

| Source | What it contains about $e_C(1)$ and $\widetilde{\pi}$ |
|---|---|
| Denis, J. Number Theory 66 (1997), read in full | $q = 2$ explicitly excluded (p. 185), and its results for $p = 2$ concern logarithms and the hypertranscendence of $\widetilde{\pi}$ |
| Denis, Monatsh. Math. 123 (1997) | linear independence of $1$, $e_C(1)$ and a normalized period over $\mathbb{F}_2(\theta)$ |
| Dion, Ann. Fac. Sci. Toulouse 9 (2000) | Brownawell–Waldschmidt analogue. It cites Denis 1997 among the transcendence-degree results, but has nothing on this pair for $q = 2$ |
| Pellarin, J. Théor. Nombres Bordeaux 29 (2017), survey of the Denis–Schanuel conjecture | records the algebraic independence of $e_C(1)$ and $\widetilde{\pi}$ only for $q \geq 3$ |
| Fernandes (2021 survey) and Maurischat, J. Number Theory (2022) (hypertranscendence of $\widetilde{\pi}$) | no result on $e_C(1)$ with $\widetilde{\pi}$ for $q = 2$ |
| Papanikolas, Invent. Math. 171 (2008), and its Mahler-method reproof (Estienne, arXiv:2603.18832, 2026) | algebraic independence of $\widetilde{\pi}$ and Carlitz *logarithms* of algebraic points, and $e_C(1)$ is not of that form |
| Web and arXiv searches, 29 November and 5 December 2026 | no further result |

We found no proof of the case $q = 2$.

## Main results

For $h \geq 0$ put $T_h = \theta^{q^h} \in A$, and let $T$ be an indeterminate. For
$\alpha \in \overline{k}$ and a rational function $R \in \overline{k}(T)$, the **Carlitz factorial
series** is

$$
\mathcal{S}_\alpha(R) = \sum_{h \geq h_0} \frac{\alpha^{q^h} R(T_h)}{D_h},
$$

where $h_0$ is large enough that every summand is defined. The series converges in
$\mathbb{C}_\infty$, and changing $h_0$ changes its value by an element of $\overline{k}$. Taking
$R = 1$ and $h_0 = 0$ gives $\mathcal{S}_\alpha(1) = e_C(\alpha)$, and nonconstant kernels arise from
the coefficient hyperderivatives of $e_C$ and from specializations of Anderson generating
functions. For $r \geq 0$ let

$$
K_r(T) = \prod_{j=0}^{r-1} \bigl(T - \theta^{q^j}\bigr) \in A[T],
$$

and let $R^{(r)}$ be $R$ with its coefficients raised to the power $q^r$.

**Theorem 1 (independence criterion).** Let $\alpha_i \in \overline{k}$,
$R_i \in \overline{k}(T)$ and $x_i = \mathcal{S}_{\alpha_i}(R_i)$ for $1 \leq i \leq t$. Then
$x_1, \ldots, x_t$ are algebraically independent over $\overline{k}$ if and only if the sequences

$$
F_{i,r}(h) = \alpha_i^{q^h} K_r(T_h) R_i^{(r)}(T_h) \qquad (1 \leq i \leq t,\ r \geq 0)
$$

are linearly independent over $\overline{k}$ modulo eventual equality: no nontrivial finite linear
combination of them vanishes for all large $h$.

**Theorem 2.** For every prime power $q$, $\widetilde{\pi}$ is transcendental over the field
generated by all Carlitz factorial series values. In particular, adjoining $\widetilde{\pi}$
raises the transcendence degree of any finite family of such values by one.

As applications:

**Theorem 3.** For every prime power $q$, $\mathrm{trdeg}_k k\bigl(e_C(1), \widetilde{\pi}\bigr) = 2$.

**Theorem 4.** If $\alpha_1, \ldots, \alpha_t \in \overline{k}$ are linearly independent over $k$,
then

$$
\mathrm{trdeg}_k k\bigl(\widetilde{\pi}, e_C(\alpha_1), \ldots, e_C(\alpha_t)\bigr) = t + 1.
$$

Consequently the Denis–Schanuel conjecture holds on the whole $k$-vector space
$\overline{k} + k\widetilde{\pi}$.

The **coefficient hyperderivatives**

$$
e_C^{[s]}(z) = \sum_{h \geq 0} \partial_\theta^{[s]}\bigl(D_h^{-1}\bigr) z^{q^h}
$$

differentiate the coefficients of the exponential series with the Hasse derivatives
$\partial_\theta^{[s]}$.

**Theorem 5.** If $\alpha_1, \ldots, \alpha_t \in \overline{k}$ are linearly independent over $k$
and $N \geq 0$, then

$$
\mathrm{trdeg}_k k\bigl(\widetilde{\pi}, \{ e_C^{[s]}(\alpha_i) : 1 \leq i \leq t,\ 0 \leq s \leq N \}\bigr) = 1 + t(N + 1).
$$

**Corollary 6.** For every prime power $q$ and every $N \geq 0$,

$$
\mathrm{trdeg}_k k\bigl(\widetilde{\pi}, e_C(1), \partial_\theta^{[1]} e_C(1), \ldots, \partial_\theta^{[N]} e_C(1)\bigr) = N + 2.
$$

The development also proves the following.

* **Corollary 7 (transcendence degrees).** For values $x_1, \ldots, x_t$ as in Theorem 1,
  $\mathrm{trdeg}_k k(x_1, \ldots, x_t) = d$ and
  $\mathrm{trdeg}_k k(\widetilde{\pi}, x_1, \ldots, x_t) = d + 1$, where $d$ is the largest
  size of a subfamily satisfying the criterion of Theorem 1. A dependent family satisfies a
  nontrivial affine $q$-linear relation over $\overline{k}$.
* **Corollary 8 (Denis–Schanuel on $\overline{k} + k\widetilde{\pi}$).** For
  $u_i = \alpha_i + c_i \widetilde{\pi}$ with $\alpha_i \in \overline{k}$ and $c_i \in k$,
  $\mathrm{trdeg}_k k\bigl(u_1, \ldots, u_t, e_C(u_1), \ldots, e_C(u_t)\bigr)$ equals $r$ if
  all $c_i = 0$ and $r + 1$ otherwise, where $r$ is the dimension of the $k$-span of the
  $\alpha_i$.
* **Corollary 9 (total derivatives).** For $\alpha$ separable over $k$, the Hasse derivative
  extends uniquely to $k_\infty(\alpha)$, and the total hyperderivatives of $e_C(\alpha)$ differ
  from the coefficient hyperderivatives by elements of $\overline{k}$. Hence Theorem 5 also holds
  for total hyperderivatives.
* $\ker e_C = A\widetilde{\pi}$ for the product-formula period.

Theorem 3 has three independent proofs in the development: a direct simultaneous-cancellation
argument (see [Method](#method)), the route through Theorem 4, and a short derivation from
Theorems 1 and 2 alone. In the last, Theorem 1 with $\alpha = 1$ and $R = 1$ gives the sequences
$K_r(T_h)$. A vanishing combination $\sum_r c_r K_r(T_h)$ would be a polynomial with infinitely
many roots, and the $K_r$ are monic of distinct degrees, so $e_C(1)$ is transcendental over
$\overline{k}$, and Theorem 2 then adjoins $\widetilde{\pi}$.

### Lean statements

The theorems are stated in $\Omega$, an algebraic closure of $k_\infty$ with the spectral norm, in
place of $\mathbb{C}_\infty$, with
$\widetilde{\pi} = \theta\rho/H$ where $H = \prod_{h \geq 1} (1 - \theta^{1-q^h})$. Values of
factorial series are given by the series themselves (`HasSum`). A ✓ marks the declarations that
Comparator checks against [`Challenge.lean`](Challenge.lean).

| Result | Lean declaration | |
|---|---|---|
| Theorem 1 | `Carlitz.theorem_1_1_general` | ✓ |
| Theorem 2 | `Carlitz.theorem_1_2` | ✓ |
| Theorem 2 (transcendence degree form) | `Carlitz.trdeg_period_eq_succ` | |
| Theorem 3 | `Carlitz.algebraicIndependent_expOne_H`, `Carlitz.algebraicIndependent_expOne_fundamentalPeriod` | ✓ |
| Theorem 3 (other proofs) | `Carlitz.corollary_1_4`, `Carlitz.corollary_1_4_of_main_theorems` | |
| Theorem 4 | `Carlitz.trdeg_period_exp` | ✓ |
| Theorem 5 | `Carlitz.trdeg_period_hyperderivatives` | ✓ |
| Corollary 6 | `Carlitz.corollary16_fundamentalPeriod` | ✓ |
| Corollary 7 | `Carlitz.trdeg_eq_of_maximal_kIndepBarΩ`, `Carlitz.corollary_6_1_period`, `Carlitz.exists_affine_relationΩ` | |
| Corollary 8 | `Carlitz.corollary64_carlitzPeriod` | |
| Corollary 9 | `Carlitz.remark67`, `Carlitz.hasseExt_unique`, `Carlitz.algebraicIndependent_totalHypExp_H` | |
| $\ker e_C = A\widetilde{\pi}$ | `Carlitz.carlitzPeriodΩ_ker` | |

The statements are collected in
[`CarlitzIndependence/Algebraic/MainTheorems.lean`](CarlitzIndependence/Algebraic/MainTheorems.lean)
and [`CarlitzIndependence/Main.lean`](CarlitzIndependence/Main.lean). The individual
transcendence of both values is also proved directly (`Carlitz.transcendental_expOne`,
`Carlitz.transcendental_H`).

## Method

The proofs exploit the compatibility of the Carlitz factorials with the Frobenius
endomorphism: for $h \geq r \geq 0$,

$$
D_h = D_{h-r}^{q^r} K_r(T_h).
$$

This expresses the Frobenius powers of factorial series values with a common sequence of
denominators. One implication of Theorem 1 follows directly from this identity. The converse,
and Theorem 2, combine arithmetic estimates for finite partial sums and series tails with
cancellation arguments involving Frobenius powers and Moore determinants, the period entering
through its product expansion.

The direct proof of Theorem 3 shows the argument in its simplest form. Suppose that $e_C(1)$
and $H$ satisfy a polynomial relation.

1. **Linearization.** The relation can be reduced to a relation $\sum_b S_b(e_C(1)) H^b = 0$
   in which every $S_b$ is affine $q$-linear. Choosing one of minimal degree in $H$
   makes the positive-degree terms $S_b(e_C(1)) H^b$ linearly independent over $k$
   (Lemma 1).
2. **A common denominator for many Frobenius powers.** The factorial identity
   $D_h = D_{h-r}^{q^r} K_r(\theta^{q^h})$ lets the partial sums of several Frobenius powers of
   the relation share the single factorial denominator $D_n$. It also makes their
   errors start at the same index.
3. **Cancellation.** The Frobenius coordinates $r$ are the columns of a square matrix
   whose rows are a target row, period rows and exponential rows. The auxiliary value
   pairs the relation's approximants with the cofactors of the target row, which
   annihilate every other row. Split each factorial error at index $n + g$ (*early*
   and *late* errors) and the period tail at the first surviving index $\nu$. The
   pairing removes exactly:
   * the low coefficients of the product expansion of $H$ (period rows), and
   * the early factorial errors multiplied by the low part of the period tail
     (exponential rows).

   Two kinds of mixed term remain: early errors times the high part of the period
   tail, and late errors times the whole period tail. Lean shows that both are
   smaller than the first surviving period term $\theta^{-\nu M}$ by a factor tending to zero
   in the multiplicative valuation (`Assembly/CrossTerms`). Hence the auxiliary value
   has exactly the valuation of that term, $w(x_n) = |\lambda| \cdot \theta^{-\nu M}$ for all
   large $n$ (`Assembly/Auxiliary`).
4. **Nonvanishing.** After normalization the cofactor pairing tends to a signed product
   of Moore determinants, one per block of rows, and a Moore determinant is nonzero
   when the block's limiting entries are linearly independent over $\mathbb{F}_q$. The blocks
   need two different inputs:
   * the *period block* (target and period rows) is independent by Lemma 1 together
     with the first surviving coefficient, a coefficient of the period expansion whose
     degree exceeds the cutoff $L$ (`linearIndependent_periodBlock`), and
   * the *exponential blocks* have limits $H^b \cdot \eta$ with $\eta$ polynomials in $\theta$,
     and are independent because $H$ is transcendental (`linearIndependent_expBlock`).

   The order matters. The transcendence of $H$ is proved first, by the same argument
   applied to a relation $\sum_b c_b H^b = 0$ with constant coefficients in the
   exponential variable: there are no exponential errors, so the matrix has no
   exponential rows and only the period block is needed (`transcendental_H`). The
   joint theorem then uses that transcendence for its exponential blocks.
5. **Contradiction.** The auxiliary value is a nonzero element of $k$, and its
   valuation grows like $\nu M$, where the surviving index $\nu$ is exponential in the
   cutoff $L$. Its denominator has degree only $O(L^2) \cdot M$. Choosing $L$ large gives a
   contradiction.

The transcendence of $e_C(1)$ is proved separately, by the factorial-denominator
argument with the period omitted (`Foundations/ExponentialTranscendence`).

## Verification

| Check | Result |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Build | `lake build` from a clean build directory, 179 project modules, `warningAsError = true`: succeeds |
| `sorry` | none |
| Axioms of the main theorems (`scripts/PrintAxioms.lean`) | `propext`, `Classical.choice`, `Quot.sound` |
| Lean module system | every source file is a `module` |

The development was first checked in the authors' research environment, including
a full replay of every declaration from an empty kernel, Mathlib included.

## Statement file

[`Challenge.lean`](Challenge.lean) is a self-contained statement of the main theorems.
It imports only Mathlib and restates every definition the theorems use. Lean's
`lake comparator` checks that the development, imported through
[`Solution.lean`](Solution.lean), proves exactly these statements with the permitted
axioms ([`comparator.json`](comparator.json)).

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
| `Foundations/` | Carlitz factorials, the Laurent model of $k_\infty$, the exponential and its aligned tails, transcendence of $e_C(1)$ |
| `Period/` | the period product, stable coefficients, aligned tails, prefix denominators, normalization, $\widetilde{\pi}$ |
| `LinearAlgebra/` | Moore determinants, dominant block allocation, weighted determinant limits, cofactors |
| `Polynomial/`, `Cancellation/` | minimal relations, period-row independence, valuation dominance, determinant denominators |
| `Assembly/` | the complete argument for $e_C(1)$ and $\widetilde{\pi}$: cancellation matrix, auxiliary value, cross terms, common denominator, the cancellation engine, transcendence of $H$, linearization |
| `Kernels/` | factorial series with rational kernels over $k$ at $\alpha \in k$: expansions, the criterion and the period engine, kernel sequences, hyperderivative kernels |
| `Ore/` | the Ore-module form of the criterion for $\alpha = 1$ |
| `Hyper/` | Hasse derivatives on $k_\infty$ and Corollary 6 |
| `Algebraic/` | the ambient field $\Omega$, algebraic arguments, kernels over $\overline{k}$ (η-bases of orders), Theorems 1 and 2, Theorems 3–5 and Corollaries 7–9, $\ker e_C = A\widetilde{\pi}$. `MainTheorems.lean` collects the statements |
| `Main.lean` | the statements checked against `Challenge.lean` |

## Authorship and use of AI

* **Aleksandar Todorov** ([ORCID 0009-0004-3669-7521](https://orcid.org/0009-0004-3669-7521)), together with ChatGPT (GPT-6.2), developed the mathematical proof and designed the formalization programme and directed its execution.
* The Lean code was written by AI agents under human direction:
  * **Claude Code** (Anthropic, Claude Opus 5.5) integrated the component lemmas
    and wrote the assembly of the proof (`Assembly/`).
  * **OpenAI Codex** (GPT-6.2) wrote most of the foundation and component modules.
  * **Seaglass**, an agent run through opencode, contributed component lemmas.
* The Lean kernel checks every proof.

## References

* C. Hermite, *Sur la fonction exponentielle*, C. R. Acad. Sci. Paris 77 (1873), 18–24, 74–79, 226–233, 285–293.
* S. Lang, *Introduction to Transcendental Numbers*, Addison-Wesley, 1966 (Schanuel's conjecture).
* F. Lindemann, *Über die Zahl π*, Math. Ann. 20 (1882), 213–225.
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
template (CI and GitHub Pages).

## Citation

See [`CITATION.cff`](CITATION.cff). Archived on Zenodo: [doi:10.5281/zenodo.24851895](https://doi.org/10.5281/zenodo.24851895)
(all versions).

The formalization is registered in the Palomar registry as
[`PALOMAR-2026-12-05-000044`, version 2](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000044&version=2). The accompanying paper can be cited as follows.

```bibtex
@misc{todorov2026hexagon,
  author       = {Todorov, Aleksandar},
  title        = {Algebraic Independence of {Carlitz} Factorial Series and the {Carlitz} Period},
  howpublished = {Hexagon preprint hexagon:2612.00927v1},
  year         = {2026},
  url          = {https://hexagonmath.org/2612.00927v1}
}
```

## License

Apache-2.0, see [`LICENSE`](LICENSE).
