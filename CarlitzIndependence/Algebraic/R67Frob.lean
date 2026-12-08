module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

/-! # Rem 6.7 (3) · Frobenius on power series

In characteristic `p`, `y^{p^m} = C(y_0^{p^m}) + t^{p^m}(…)`: the coefficients of `t^a`,
`0 < a < p^m`, of `y^{p^m}` vanish (`coeff_pow_expChar_pow`).
-/

namespace Carlitz

open PowerSeries

theorem coeff_pow_expChar_pow {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p] (y : PowerSeries R)
    (m a : ℕ) (ha : a < p ^ m) :
    coeff a (y ^ (p ^ m)) = if a = 0 then constantCoeff y ^ (p ^ m) else 0 := by
  have hinj : Function.Injective (algebraMap R (PowerSeries R)) := fun a b h => by
    have := congrArg (coeff 0) h
    simpa using this
  have hp : ExpChar (PowerSeries R) p := expChar_of_injective_algebraMap hinj p
  set z := mk fun n => coeff (n + 1) y
  have hy : y = z * X + C (constantCoeff y) := eq_shift_mul_X_add_const y
  rw [hy, add_pow_expChar_pow, mul_pow, ← map_pow, map_add, coeff_C]
  have h0 : coeff a (z ^ p ^ m * X ^ p ^ m) = 0 := by
    rw [coeff_mul_X_pow']
    simp [Nat.not_le.mpr ha]
  rw [h0, zero_add]
  have hcc : constantCoeff (z * X + C (constantCoeff y)) = constantCoeff y := by simp
  rw [hcc]

end Carlitz
