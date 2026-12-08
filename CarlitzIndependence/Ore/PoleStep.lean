module

public import CarlitzIndependence.Foundations.Factorial
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

/-! # The single-pole Ore action

The twist acts on coefficients of rational functions and
fixes the rational-function variable. Multiplication by `T - θ`
then splits a shifted simple pole factor into the two stated orders.
-/

namespace Carlitz

open scoped nonZeroDivisors

noncomputable section

variable (F : Type*) [Field F] [Fintype F]
variable {L : Type*} [Field L] [Algebra F L]

def frobeniusPolynomial : Polynomial L →ₐ[F] Polynomial L :=
  Polynomial.mapAlgHom (FiniteField.frobeniusAlgHom F L)

theorem frobeniusPolynomial_nonZeroDivisors :
    (Polynomial L)⁰ ≤ (Polynomial L)⁰.comap (frobeniusPolynomial F (L := L)) := by
  apply nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
  exact Polynomial.map_injective _ (FiniteField.frobeniusAlgHom F L).injective

/-- Coefficientwise `q`-Frobenius on the rational-function field in `T`. -/
def oreTwist : RatFunc L →ₐ[F] RatFunc L :=
  RatFunc.mapAlgHom (frobeniusPolynomial F) (frobeniusPolynomial_nonZeroDivisors F)

private theorem oreTwist_polynomial (P : Polynomial L) :
    oreTwist F (algebraMap (Polynomial L) (RatFunc L) P) =
      algebraMap (Polynomial L) (RatFunc L) (frobeniusPolynomial F P) := by
  unfold oreTwist
  rw [RatFunc.coe_mapAlgHom_eq_coe_map]
  simpa only [map_one, div_one] using
    (RatFunc.map_apply_div (frobeniusPolynomial F)
      (frobeniusPolynomial_nonZeroDivisors F) P 1)

@[simp] theorem oreTwist_X : oreTwist F (RatFunc.X : RatFunc L) = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, oreTwist_polynomial]
  simp [frobeniusPolynomial, RatFunc.algebraMap_X]

@[simp] theorem oreTwist_C (a : L) : oreTwist F (RatFunc.C a) = RatFunc.C (a ^ q F) := by
  rw [← RatFunc.algebraMap_C, oreTwist_polynomial]
  simp [frobeniusPolynomial, FiniteField.frobeniusAlgHom_apply, q, RatFunc.algebraMap_C]

/-- The semilinear operation `R ↦ (T - θ) R⁽¹⁾`. -/
def oreTau (θ : L) (R : RatFunc L) : RatFunc L :=
  (RatFunc.X - RatFunc.C θ) * oreTwist F R

/-- The pole term `1 / (T - β)^s`, with order zero equal to one. -/
def poleTerm (β : L) (s : ℕ) : RatFunc L :=
  ((RatFunc.X - RatFunc.C β) ^ s)⁻¹

/-- The Ore action moves the pole from `β` to `β^q`, exactly decreasing
its order by one when `β^q = θ`. -/
theorem oreTau_poleTerm (θ β : L) (s : ℕ) (hs : 1 ≤ s) :
    oreTau F θ (poleTerm β s) =
      poleTerm (β ^ q F) (s - 1) + RatFunc.C (β ^ q F - θ) * poleTerm (β ^ q F) s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm 1 t, Nat.add_sub_cancel]
  simp only [oreTau, poleTerm, map_inv₀ (oreTwist F), map_pow (oreTwist F),
    map_sub (oreTwist F), oreTwist_X, oreTwist_C]
  let a := (RatFunc.X : RatFunc L) - RatFunc.C (β ^ q F)
  have ha : a ≠ 0 := by
    dsimp only [a]
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr
      (Polynomial.X_sub_C_ne_zero _)
  have hsplit : (RatFunc.X : RatFunc L) - RatFunc.C θ =
      a + (RatFunc.C (β ^ q F) - RatFunc.C θ) := by
    dsimp only [a]
    ring
  rw [map_sub RatFunc.C]
  change _ * (a ^ (t + 1))⁻¹ =
    (a ^ t)⁻¹ + (RatFunc.C (β ^ q F) - RatFunc.C θ) * (a ^ (t + 1))⁻¹
  rw [hsplit, add_mul, pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

end
end Carlitz
