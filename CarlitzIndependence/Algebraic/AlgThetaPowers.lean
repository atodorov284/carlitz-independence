module

public import CarlitzIndependence.Algebraic.AlgT11Engine
public import CarlitzIndependence.Kernels.ThetaPowers
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

@[expose] public section

/-! # `θ^s` are independent over `p^b`-th powers of separable elements of `Ω`

In `K∞`, `∑_{s < m} θ^s Y_s^m = 0` forces `Y = 0` (`eq_zero_of_sum_theta_mul_pow`). Over `Ω`
this fails for inseparable elements (`θ = (θ^{1/p})^p`), but holds for `m = p^b` and `Y_s`
separable over `K∞` (`eq_zero_of_sum_theta_mul_powΩ`): expand the `Y_s` in a `K∞`-basis chosen
among them; the `p^b`-th powers of separable independent elements stay independent
(`LinearIndependent.map_pow_expChar_pow_of_isSeparable'`), and the `K∞` case applies
coordinatewise. This replaces "k is perfect" in at algebraic arguments.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

instance expChar_KInf : ExpChar (KInf F) (ringChar F) := by
  have : CharP F (ringChar F) := ringChar.charP F
  have : ExpChar F (ringChar F) := ExpChar.prime (CharP.char_is_prime F _)
  exact expChar_of_injective_algebraMap (algebraMap F (KInf F)).injective (ringChar F)

instance expChar_Ω : ExpChar (Ω F) (ringChar F) :=
  expChar_of_injective_algebraMap (algebraMap (KInf F) (Ω F)).injective (ringChar F)

/-- **`θ^s`, `s < p^b`, are independent over `p^b`-th powers of separable elements of `Ω`.** -/
theorem eq_zero_of_sum_theta_mul_powΩ (b : ℕ) (Y : Fin (ringChar F ^ b) → Ω F)
    (hsep : ∀ s, IsSeparable (KInf F) (Y s))
    (h : ∑ s : Fin (ringChar F ^ b),
      algebraMap (KInf F) (Ω F) (theta ^ (s : ℕ)) * Y s ^ (ringChar F ^ b) = 0)
    (s : Fin (ringChar F ^ b)) : Y s = 0 := by
  classical
  obtain ⟨B, hBS, hspan, hli⟩ := exists_linearIndependent (KInf F) (Set.range Y)
  have hBfin : B.Finite := (Set.finite_range Y).subset hBS
  have : Fintype B := hBfin.fintype
  -- coordinates
  have hmem : ∀ t, Y t ∈ Submodule.span (KInf F) (Set.range (Subtype.val : B → Ω F)) := by
    intro t
    rw [Subtype.range_coe, hspan]
    exact Submodule.subset_span ⟨t, rfl⟩
  choose c hc using fun t => (Submodule.mem_span_range_iff_exists_fun (KInf F)).mp (hmem t)
  -- Frobenius of a coordinate expansion
  have hpow : ∀ t, Y t ^ (ringChar F ^ b) = ∑ e : B, (c t e) ^ (ringChar F ^ b) • ((e : Ω F) ^ (ringChar F ^ b)) := by
    intro t
    rw [← hc t]
    have := map_sum (iterateFrobenius (Ω F) (ringChar F) b) (fun e : B => c t e • (e : Ω F)) Finset.univ
    simp only [iterateFrobenius_def] at this
    rw [this]
    exact Finset.sum_congr rfl fun e _ => smul_pow _ _ _
  -- regroup
  have hsum : ∑ e : B, (∑ t : Fin (ringChar F ^ b), (theta : KInf F) ^ (t : ℕ) * (c t e) ^ (ringChar F ^ b)) • ((e : Ω F) ^ (ringChar F ^ b)) =
      0 := by
    rw [← h]
    simp_rw [Finset.sum_smul, hpow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => ?_
    simp only [Algebra.smul_def, map_mul]
    ring
  -- independence of the `p^b`-th powers
  have hsepB : ∀ e : B, IsSeparable (KInf F) (e : Ω F) := by
    intro e
    obtain ⟨t, ht⟩ := hBS e.2
    rw [← ht]; exact hsep t
  have hli' : LinearIndependent (KInf F) (fun e : B => (e : Ω F) ^ ringChar F ^ b) :=
    hli.map_pow_expChar_pow_of_isSeparable' (ringChar F) b hsepB
  have hcoef := Fintype.linearIndependent_iff.mp hli' _ hsum
  -- the `K∞` case, coordinatewise
  have hc0 : ∀ e : B, c s e = 0 := fun e =>
    eq_zero_of_sum_theta_mul_pow (F := F) (fun t => c t e) (hcoef e) s
  rw [← hc s]
  simp [hc0]

end

end Carlitz
