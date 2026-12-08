module

public import CarlitzIndependence.Algebraic.MainTheorems
public import CarlitzIndependence.Hyper.Corollary16Period

@[expose] public section

/-! # The main theorems, stated for series values

These are the statements checked against `Challenge.lean`. Values of Carlitz factorial series,
of the Carlitz exponential and of its coefficient hyperderivatives are given directly by the
series defining them (`HasSum`), so that the statements involve as few auxiliary definitions as
possible. All proofs are in `CarlitzIndependence.Algebraic.MainTheorems`.

* `theorem_1_1_general` (Theorem 1): the independence criterion for factorial series values.
* `theorem_1_2` (Theorem 2): `π̃` is transcendental over all factorial series values.
* `trdeg_period_exp` (Theorem 4): `trdeg_k k(π̃, e_C(α_1), …, e_C(α_t)) = t + 1`.
* `algebraicIndependent_expOne_fundamentalPeriod` (Theorem 3).
* `trdeg_period_hyperderivatives` (Theorem 5): `trdeg_k k(π̃, e_C^{[s]}(α_i)) = 1 + t(N+1)`.
* `corollary16_fundamentalPeriod` (Corollary 6).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- **Theorem 4.** For `α_1, …, α_t ∈ k̄` linearly independent over `k`, with
`x_i = e_C(α_i) = ∑_h α_i^{q^h}/D_h`, `trdeg_k k(π̃, x_1, …, x_t) = t + 1`. -/
theorem trdeg_period_exp {t : ℕ} (α : Fin t → Ω F) (hα : ∀ i, IsAlgebraic (k F) (α i))
    (hind : LinearIndependent (k F) α) {ρ : Ω F} (hρ : ρ ^ (q F - 1) = -thetaΩ)
    (x : Fin t → Ω F)
    (hx : ∀ i, HasSum (fun h => α i ^ (q F ^ h) / algebraMap (A F) (Ω F) (D (Fq := F) h)) (x i)) :
    Algebra.trdeg (k F) (IntermediateField.adjoin (k F)
      (Set.range fun o : Option (Fin t) => o.elim (carlitzPeriodΩ ρ) x)) = t + 1 := by
  have hxe : x = fun i => expΩ (α i) := funext fun i =>
    (hx i).unique ((hasSum_expΩ (α i)).congr_fun fun h => by rw [expTermΩ, div_eq_mul_inv])
  subst hxe
  exact corollary_1_3 α (fun i => (hα i).isIntegral) hind hρ

/-- **Theorem 5.** For `α_1, …, α_t ∈ k̄` linearly independent over `k` and `N ≥ 0`, with
`x_{i,s} = e_C^{[s]}(α_i) = ∑_h α_i^{q^h} ∂_θ^{[s]}(1/D_h)` (the coefficient hyperderivatives),
`trdeg_k k(π̃, x_{i,s} : i ≤ t, s ≤ N) = 1 + t(N + 1)`. -/
theorem trdeg_period_hyperderivatives {t : ℕ} (α : Fin t → Ω F)
    (hα : ∀ i, IsAlgebraic (k F) (α i)) (hind : LinearIndependent (k F) α) (N : ℕ) {ρ : Ω F}
    (hρ : ρ ^ (q F - 1) = -thetaΩ) (x : Fin t × Fin (N + 1) → Ω F)
    (hx : ∀ y : Fin t × Fin (N + 1), HasSum (fun h => α y.1 ^ (q F ^ h) *
      algebraMap (KInf F) (Ω F) (hasseTheta (y.2 : ℕ) (polynomialMap (D (Fq := F) h))⁻¹)) (x y)) :
    Algebra.trdeg (k F) (IntermediateField.adjoin (k F)
      (Set.range fun o : Option (Fin t × Fin (N + 1)) => o.elim (carlitzPeriodΩ ρ) x)) =
      1 + t * (N + 1) := by
  have hxe : x = fun y => hypExpΩ (α y.1) y.2 := funext fun y =>
    (hx y).unique (hasSum_hypTerm (α y.1) one_ne_zero (le_refl (y.2 : ℕ))).summable.hasSum
  subst hxe
  exact corollary_1_5 α (fun i => (hα i).isIntegral) hind N hρ

end

end Carlitz
