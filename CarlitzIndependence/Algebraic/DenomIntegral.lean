module

public import CarlitzIndependence.Algebraic.NormBound
public import CarlitzIndependence.Kernels.Denominator

@[expose] public section

/-! # The common denominator at algebraic `α`

Let `α ∈ Ω` and `0 ≠ a ∈ A` with `a α` integral over `A`. For kernels `N/Q` over `A` and the
twisted approximants `X_r = (∑_{h₀ ≤ h ≤ n - r} α^{q^h} N(T_h)/(Q(T_h) D_h))^{q^r}`, `r ≤ d`, the
element `a^{q^n} G_n` (`G_n = Gden Q h₀ d n`, the `α = 1` denominator) clears all denominators:
`a^{q^n} G_n X_r` is integral over `A` (`isIntegral_Gden_mul_approx`). The degree of `a^{q^n} G_n`
is `n q^n + O(q^n)` by `natDegree_Gden_le`.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] algebraAΩ

/-- `F → Ω` through `K_∞`. -/
local instance algebraFΩ : Algebra F (Ω F) :=
  ((algebraMap (KInf F) (Ω F)).comp (algebraMap F (KInf F))).toAlgebra

/-- The `q^r`-power Frobenius of `Ω`. -/
def omegaFrobenius (r : ℕ) : Ω F →ₐ[F] Ω F :=
  (FiniteField.frobeniusAlgHom F (Ω F)) ^ r

theorem omegaFrobenius_apply (r : ℕ) (x : Ω F) : omegaFrobenius r x = x ^ (q F ^ r) := by
  induction r with
  | zero => simp [omegaFrobenius]
  | succ r ih =>
    rw [omegaFrobenius, pow_succ', AlgHom.mul_apply, ← omegaFrobenius, ih,
      FiniteField.frobeniusAlgHom_apply, ← pow_mul, pow_succ, q, Nat.mul_comm]

omit [Fintype F] in
theorem algebraMap_AΩ_ne_zero {x : A F} (hx : x ≠ 0) : algebraMap (A F) (Ω F) x ≠ 0 := by
  rw [algebraMap_AΩ]
  exact (_root_.map_ne_zero _).mpr (polynomialMap_ne_zero hx)

/-- One term: `a^{q^n} G_n (α^{q^h} N(T_h)/(Q(T_h) D_h))^{q^r}` is integral when `h + r ≤ n`. -/
theorem isIntegral_Gden_mul_term (α : Ω F) {a : A F}
    (hα : IsIntegral (A F) (algebraMap (A F) (Ω F) a * α)) (N Q : Polynomial (A F)) {h₀ : ℕ}
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) {d n r h : ℕ} (hr : r ≤ d) (hh₀ : h₀ ≤ h)
    (hhn : h + r ≤ n) :
    IsIntegral (A F) (algebraMap (A F) (Ω F) (a ^ (q F ^ n) * Gden Q h₀ d n) *
      seriesTerm α N Q h ^ (q F ^ r)) := by
  have hq : 1 < q F := Fintype.one_lt_card
  set b := algebraMap (A F) (Ω F)
  obtain ⟨e, he⟩ := D_pow_dvd (F := F) hhn
  have hprod : Q.eval (Tpow F h) ^ (q F ^ r) ∣ ∏ r ∈ Finset.range (d + 1),
      ∏ h ∈ Finset.Ico h₀ (n - r + 1), Q.eval (Tpow F h) ^ (q F ^ r) :=
    (Finset.dvd_prod_of_mem (fun h => Q.eval (Tpow F h) ^ (q F ^ r))
      (Finset.mem_Ico.mpr ⟨hh₀, by omega⟩)).trans
      (Finset.dvd_prod_of_mem (fun r => ∏ h ∈ Finset.Ico h₀ (n - r + 1),
        Q.eval (Tpow F h) ^ (q F ^ r)) (Finset.mem_range.mpr (by omega)))
  obtain ⟨f, hf⟩ := hprod
  have hpow : q F ^ h * q F ^ r ≤ q F ^ n := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) hhn
  set m := q F ^ n - q F ^ h * q F ^ r
  have hqn : q F ^ n = q F ^ h * q F ^ r + m := by omega
  have hQh : b (Q.eval (Tpow F h)) ≠ 0 := algebraMap_AΩ_ne_zero (hQ h hh₀)
  have hDh : b (D (Fq := F) h) ≠ 0 := algebraMap_AΩ_ne_zero (D_ne_zero hq h)
  have hkey : b (a ^ (q F ^ n) * Gden Q h₀ d n) * seriesTerm α N Q h ^ (q F ^ r) =
      b (a ^ m * e * f * (N.eval (Tpow F h)) ^ (q F ^ r)) *
        (b a * α) ^ (q F ^ h * q F ^ r) := by
    set t := algebraMap (KInf F) (Ω F) (kernelTerm N Q h)
    have ht : t * (b (Q.eval (Tpow F h)) * b (D (Fq := F) h)) = b (N.eval (Tpow F h)) := by
      have : t = b (N.eval (Tpow F h)) / (b (Q.eval (Tpow F h)) * b (D (Fq := F) h)) := by
        simp only [t, kernelTerm, map_div₀, map_mul, b, algebraMap_AΩ]
      rw [this, div_mul_cancel₀ _ (mul_ne_zero hQh hDh)]
    calc b (a ^ (q F ^ n) * Gden Q h₀ d n) * seriesTerm α N Q h ^ (q F ^ r)
        = b a ^ (q F ^ h * q F ^ r) * b a ^ m * b e * b f * α ^ (q F ^ h * q F ^ r) *
            (t * (b (Q.eval (Tpow F h)) * b (D (Fq := F) h))) ^ (q F ^ r) := by
          rw [seriesTerm, Gden, he, hf, hqn]
          simp only [map_mul, map_pow]
          ring
      _ = _ := by
          rw [ht]
          simp only [map_mul, map_pow]
          ring
  rw [hkey]
  exact isIntegral_algebraMap.mul (hα.pow _)

/-- **A3b /.** `a^{q^n} G_n` clears the denominators of the twisted approximants
at algebraic `α`. -/
theorem isIntegral_Gden_mul_approx (α : Ω F) {a : A F}
    (hα : IsIntegral (A F) (algebraMap (A F) (Ω F) a * α)) (N Q : Polynomial (A F)) {h₀ : ℕ}
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) {d n r : ℕ} (hr : r ≤ d) (hrn : r ≤ n) :
    IsIntegral (A F) (algebraMap (A F) (Ω F) (a ^ (q F ^ n) * Gden Q h₀ d n) *
      (∑ h ∈ Finset.Ico h₀ (n - r + 1), seriesTerm α N Q h) ^ (q F ^ r)) := by
  rw [← omegaFrobenius_apply, map_sum]
  erw [Finset.mul_sum]
  refine IsIntegral.sum _ fun h hh => ?_
  obtain ⟨hh₀, hhn⟩ := Finset.mem_Ico.mp hh
  rw [omegaFrobenius_apply]
  exact isIntegral_Gden_mul_term α hα N Q hQ hr hh₀ (by omega)

end

end Carlitz
