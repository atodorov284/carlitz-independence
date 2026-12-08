module

public import CarlitzIndependence.Algebraic.NormBound

@[expose] public section

/-! # Clearing denominators over `O_K`

Every element of `Ω` algebraic over `k` has a nonzero multiple from `A` that is integral over `A`
(`exists_integral_multiple_A`), and finitely many such elements have a common multiplier
(`exists_common_integral_multiple`). Sums and products of `A`-integral elements are integral
(Mathlib's `IsIntegral.add`, `IsIntegral.mul`).
-/

namespace Carlitz

noncomputable section

variable {F : Type*} [Field F] [Fintype F]


omit [Fintype F] in
/-- **A3a.** For `c ∈ Ω` algebraic over `k` there is `a ∈ A \ {0}` with `a c` integral over `A`. -/
theorem exists_integral_multiple_A {c : Ω F} (hc : IsAlgebraic (k F) c) :
    ∃ a : A F, a ≠ 0 ∧ IsIntegral (A F) (algebraMap (A F) (Ω F) a * c) := by
  have : Algebra.IsAlgebraic (A F) (k F) :=
    IsLocalization.isAlgebraic (k F) (nonZeroDivisors (A F))
  obtain ⟨a, ha, hint⟩ := (hc.restrictScalars (A F)).exists_integral_multiple
  exact ⟨a, ha, by rwa [Algebra.smul_def] at hint⟩

omit [Fintype F] in
/-- **A3a.** A common multiplier for finitely many algebraic elements. -/
theorem exists_common_integral_multiple (s : Finset (Ω F))
    (hs : ∀ c ∈ s, IsAlgebraic (k F) c) :
    ∃ a : A F, a ≠ 0 ∧ ∀ c ∈ s, IsIntegral (A F) (algebraMap (A F) (Ω F) a * c) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert c s _ ih =>
    obtain ⟨a, ha, hall⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨b, hb, hc⟩ := exists_integral_multiple_A (hs c (Finset.mem_insert_self _ _))
    refine ⟨a * b, mul_ne_zero ha hb, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · have := (isIntegral_algebraMap (R := A F) (x := a)).mul hc
      rwa [← mul_assoc, ← map_mul] at this
    · have := (isIntegral_algebraMap (R := A F) (x := b)).mul (hall x hx)
      rwa [← mul_assoc, ← map_mul, mul_comm b] at this

end

end Carlitz
