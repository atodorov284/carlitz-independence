module

public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Algebraic period normalization

the informal proof, §2.  If `Ha = c ≠ 0` with `c` algebraic over the base field `k`, then
`a = c·H⁻¹`, `H = c·a⁻¹`, and `a ≠ 0`, `H ≠ 0`.  Over `k(c)` the two values generate the same field.
Algebraic independence of `(x,H)` over `k` is equivalent to that of `(x,a)`.
Treat `a` as a field element; the identification of `a` with the standard
Carlitz period is made in `Period.FundamentalPeriod`.
-/

namespace Carlitz

open IntermediateField

noncomputable section

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- From `H * a = c`, `c ≠ 0`, `H ≠ 0`, in a field. -/
theorem H_ne_zero_of_mul {H a c : E} (hHa : H * a = c) (hc : c ≠ 0) : H ≠ 0 :=
  fun h => hc (by rw [← hHa, h, zero_mul])

/-- `a = c·H⁻¹`. -/
theorem a_eq_c_mul_inv {H a c : E} (hHa : H * a = c) (hc : c ≠ 0) : a = c * H⁻¹ := by
  have hH := H_ne_zero_of_mul hHa hc
  calc a = (H * a) * H⁻¹ := by field_simp
    _ = c * H⁻¹ := by rw [hHa]

/-- `a ≠ 0`. -/
theorem a_ne_zero_of_mul {H a c : E} (hHa : H * a = c) (hc : c ≠ 0) : a ≠ 0 :=
  fun h => hc (by rw [← hHa, h, mul_zero])

/-- `H = c·a⁻¹`. -/
theorem H_eq_c_mul_inv {H a c : E} (hHa : H * a = c) (hc : c ≠ 0) : H = c * a⁻¹ := by
  have ha := a_ne_zero_of_mul hHa hc
  calc H = H * a * a⁻¹ := by field_simp
    _ = c * a⁻¹ := by rw [hHa]

/-- Appending either factor of a nonzero algebraic product preserves the same
algebraic-independence condition. -/
theorem algebraicIndependent_option_period_normalization {ι : Type*} (x : ι → E)
    {H a c : E} (hHa : H * a = c) (hc : c ≠ 0) (hc_alg : IsAlgebraic k c) :
    AlgebraicIndependent k (fun o : Option ι => o.elim H x) ↔
      AlgebraicIndependent k (fun o : Option ι => o.elim a x) := by
  let S := IntermediateField.adjoin k (Set.range x)
  have hcS : IsAlgebraic S c := hc_alg.tower_top S
  have haH : IsAlgebraic S H ↔ IsAlgebraic S a := by
    constructor
    · intro h
      rw [a_eq_c_mul_inv hHa hc]
      exact (hcS.isIntegral.mul h.inv.isIntegral).isAlgebraic
    · intro h
      rw [H_eq_c_mul_inv hHa hc]
      exact (hcS.isIntegral.mul h.inv.isIntegral).isAlgebraic
  have htrans : Transcendental (Algebra.adjoin k (Set.range x)) H ↔
      Transcendental (Algebra.adjoin k (Set.range x)) a := by
    rw [← IntermediateField.transcendental_adjoin_iff,
      ← IntermediateField.transcendental_adjoin_iff]
    exact not_congr haH
  rw [AlgebraicIndependent.option_iff, AlgebraicIndependent.option_iff, htrans]

/-- The informal proof, §2 in the pair convention `![x, H]` and `![x, a]`. -/
theorem algebraicIndependent_period_normalization (x : E)
    {H a c : E} (hHa : H * a = c) (hc : c ≠ 0) (hc_alg : IsAlgebraic k c) :
    AlgebraicIndependent k ![x, H] ↔ AlgebraicIndependent k ![x, a] := by
  let e := finSuccEquiv' (1 : Fin 2)
  have he (y : E) :
      (fun o : Option (Fin 1) => o.elim y (fun _ => x)) ∘ e = ![x, y] := by
    funext j
    fin_cases j <;> rfl
  rw [algebraicIndependent_equiv' (R := k) e (he H),
    algebraicIndependent_equiv' (R := k) e (he a)]
  exact algebraicIndependent_option_period_normalization (fun _ : Fin 1 => x) hHa hc hc_alg

end

end Carlitz
