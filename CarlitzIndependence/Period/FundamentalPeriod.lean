module

public import CarlitzIndependence.Foundations.ExponentialTranscendence
public import CarlitzIndependence.Period.Normalization
public import CarlitzIndependence.Period.Unit

@[expose] public section

/-! # The standard product normalization of the Carlitz period

The value here is specified by the product formula (1.1) of Khaochim and
Papanikolas, *Effective rigid analytic trivializations for Drinfeld modules*,
doi:10.4153/S0008414X22000153. For a chosen root `ρ ^ (q - 1) = -θ`,
the formula is `-ρ ^ q / H = θ * ρ / H`.
-/

namespace Carlitz

noncomputable section

variable {F : Type*} [Field F] [Fintype F]
variable {E : Type*} [Field E] [Algebra (k F) E]

local instance fundamentalPeriodFractionAlgebra : Algebra (k F) (KInf F) := fractionAlgebra

/-- The Carlitz period in its standard product normalization, for the chosen
`(q-1)`st root of `-θ` in the coefficient field. -/
def fundamentalPeriod (j : KInf F →ₐ[k F] E) (ρ : E) : E :=
  -(ρ ^ q F) / j H

theorem fundamentalPeriod_normalization (j : KInf F →ₐ[k F] E) (ρ : E)
    (hρ : ρ ^ (q F - 1) = -algebraMap (k F) E RatFunc.X) :
    j H * fundamentalPeriod j ρ = algebraMap (k F) E RatFunc.X * ρ := by
  have hq : 1 < q F := Fintype.one_lt_card
  have hH : j H ≠ 0 := (map_ne_zero_iff j j.injective).mpr H_ne_zero
  have hpow : ρ ^ q F = (-algebraMap (k F) E RatFunc.X) * ρ := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ q F by omega), pow_succ, hρ]
  unfold fundamentalPeriod
  rw [mul_comm, div_mul_cancel₀ _ hH, hpow, neg_mul, neg_neg]

/-- Passing between `H` and the standard period preserves independence
with the actual factorial-sum value in any extension with the chosen root. -/
theorem algebraicIndependent_fundamentalPeriod_iff (j : KInf F →ₐ[k F] E) (ρ : E)
    (hρ : ρ ^ (q F - 1) = -algebraMap (k F) E RatFunc.X) :
    AlgebraicIndependent (k F) ![expOne (F := F), H (F := F)] ↔
      AlgebraicIndependent (k F) ![j expOne, fundamentalPeriod j ρ] := by
  have hq : 1 < q F := Fintype.one_lt_card
  have hθ : algebraMap (k F) E (RatFunc.X : k F) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (k F) E).injective).mpr RatFunc.X_ne_zero
  have hρ' : ρ ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : q F - 1 ≠ 0)] at hρ
    exact hθ (neg_eq_zero.mp hρ.symm)
  have halg : IsAlgebraic (k F) ρ := by
    apply IsAlgebraic.of_pow (n := q F - 1) (by omega)
    rw [hρ, ← map_neg]
    exact isAlgebraic_algebraMap (-RatFunc.X : k F)
  have hc : IsAlgebraic (k F) (algebraMap (k F) E RatFunc.X * ρ) :=
    (isIntegral_algebraMap.mul halg.isIntegral).isAlgebraic
  have h := algebraicIndependent_period_normalization (j expOne)
    (fundamentalPeriod_normalization j ρ hρ) (mul_ne_zero hθ hρ') hc
  have hj : j ∘ ![(expOne : KInf F), H] = ![j expOne, j H] := by
    funext i
    fin_cases i <;> rfl
  exact ((AlgHom.algebraicIndependent_iff j j.injective).symm.trans
    (by rw [hj])).trans h

end
end Carlitz
