module

public import CarlitzIndependence.Hyper.Lemma65
public import CarlitzIndependence.Foundations.ExponentialTail

@[expose] public section

/-! # Hyperderivatives of `e_C(1)`

`∂^{[s]}` is continuous (`w (∂^{[s]} x) ≤ w x`), so it commutes with `e_C(1) = ∑_h 1/D_h`; by
Lemma 6.5 the tail beyond `N` is `S_1(R_s)` (`hasseTheta_expOne_eq`):
`∂^{[s]} e_C(1) = ∑_{h ≤ N} ∂^{[s]}(1/D_h) + S_1(R_s)` for `s ≤ N`.
-/

namespace Carlitz

open Polynomial Filter Topology WithZero

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
theorem w_hasseTheta_le (s : ℕ) (x : KInf F) : w (hasseTheta s x) ≤ w x := by
  by_cases hx : x = 0
  · subst hx
    have : hasseTheta s (0 : KInf F) = 0 := (hasseThetaHom (F := F) s).map_zero
    rw [this]
  have hw : w x ≠ 0 := (_root_.map_ne_zero w).mpr hx
  set D : ℤ := -(w x).log
  have hwD : w x = exp (-D) := by rw [neg_neg, exp_log hw]
  have hcoef := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (K := F) (D := D) (f := x)).mp
    (le_of_eq hwD)
  have h2 : w (hasseTheta s x) ≤ exp (-(D + s)) := by
    apply (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (K := F)).mpr
    intro n hn
    rw [hasseTheta_coeff, hcoef (n - s) (by omega), smul_zero]
  refine h2.trans ?_
  rw [hwD, exp_le_exp]
  omega

omit [Fintype F] in
theorem continuous_hasseTheta (s : ℕ) : Continuous (hasseTheta (F := F) s) := by
  apply continuous_of_continuousAt_zero (hasseThetaHom (F := F) s)
  rw [ContinuousAt, (hasseThetaHom (F := F) s).map_zero]
  refine ((Valued.hasBasis_nhds_zero (KInf F) _).tendsto_iff
    (Valued.hasBasis_nhds_zero (KInf F) _)).mpr fun γ _ => ⟨γ, trivial, fun x hx => ?_⟩
  exact lt_of_le_of_lt ((Valuation.restrict_le_iff (v := w)).mpr (w_hasseTheta_le s x)) hx

/-- `∂^{[s]}` commutes with the series of `e_C(1)`. -/
theorem hasSum_hasseTheta_expOne (s : ℕ) :
    HasSum (fun h => hasseTheta s (expTerm (F := F) h)) (hasseTheta s expOne) :=
  hasSum_expTerm.map (hasseThetaHom (F := F) s) (continuous_hasseTheta s)

/-- **, consequence**: `∂^{[s]} e_C(1) = ∑_{h ≤ N} ∂^{[s]}(1/D_h) + S_1(R_s)`. -/
theorem hasseTheta_expOne_eq (N s : ℕ) (hs : s ≤ N) :
    hasseTheta s (expOne (F := F)) =
      ∑ h ∈ Finset.range (N + 1), hasseTheta s (expTerm (F := F) h) +
        kernelValue (hyperNum (F := F) N s) (hyperDen N) (N + 1) := by
  have h1 := (hasSum_nat_add_iff' (N + 1)).mpr (hasSum_hasseTheta_expOne (F := F) s)
  have htail : (fun i => hasseTheta s (expTerm (F := F) (i + (N + 1)))) =
      fun i => kernelTerm (hyperNum (F := F) N s) (hyperDen N) (N + 1 + i) := by
    funext i
    rw [expTerm, hasseTheta_inv_D N s (i + (N + 1)) hs (by omega), kernelTerm, add_comm i]
  rw [htail] at h1
  rw [kernelValue, h1.tsum_eq]
  ring

omit [Fintype F] in
theorem hasseTheta_zero (x : KInf F) : hasseTheta 0 x = x := by
  ext k
  simp [hasseTheta_coeff]

omit [Fintype F] in
/-- `∂^{[s]}(1/P) = Q/P^{s+1}` with `Q ∈ A`, for `P ∈ A \ {0}`. -/
theorem exists_hasseTheta_inv (P : A F) (hP : P ≠ 0) (s : ℕ) :
    ∃ Q : A F, hasseTheta s (polynomialMap P)⁻¹ = polynomialMap Q / polynomialMap P ^ (s + 1) := by
  have hx : polynomialMap (F := F) P ≠ 0 := (map_ne_zero_iff _ polynomialMap_injective).mpr hP
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact ⟨1, by rw [hasseTheta_zero, map_one, pow_one, one_div]⟩
    · choose Q hQ using ih
      refine ⟨-∑ a ∈ Finset.Ico 1 (s + 1), hasseDeriv a P *
        (if h : s - a < s then Q (s - a) h else 0) * P ^ (a - 1), ?_⟩
      have hL := hasseTheta_mul s (polynomialMap (F := F) P) (polynomialMap P)⁻¹
      have h1 : hasseTheta s (1 : KInf F) = 0 := by rw [hasseTheta_one]; simp [hs.ne']
      rw [mul_inv_cancel₀ hx, h1, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega), hasseTheta_zero, Nat.sub_zero] at hL
      have hsum : ∑ a ∈ Finset.Ico 1 (s + 1), hasseTheta a (polynomialMap (F := F) P) *
          hasseTheta (s - a) (polynomialMap P)⁻¹ =
          polynomialMap (∑ a ∈ Finset.Ico 1 (s + 1), hasseDeriv a P *
            (if h : s - a < s then Q (s - a) h else 0) * P ^ (a - 1)) / polynomialMap P ^ s := by
        rw [map_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨ha1, ha2⟩ := Finset.mem_Ico.mp ha
        have hlt : s - a < s := by omega
        rw [hasseTheta_polynomialMap, hQ (s - a) hlt]
        simp only [hlt, ↓reduceDIte]
        rw [map_mul, map_mul, map_pow]
        have hpow : polynomialMap (F := F) P ^ s =
            polynomialMap P ^ (s - a + 1) * polynomialMap P ^ (a - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        field_simp
      rw [hsum] at hL
      have : hasseTheta s (polynomialMap (F := F) P)⁻¹ =
          -(polynomialMap (∑ a ∈ Finset.Ico 1 (s + 1), hasseDeriv a P *
            (if h : s - a < s then Q (s - a) h else 0) * P ^ (a - 1)) / polynomialMap P ^ s) /
            polynomialMap P := by
        rw [eq_div_iff hx]
        linear_combination -hL
      rw [this, map_neg, pow_succ]
      field_simp

end

end Carlitz
