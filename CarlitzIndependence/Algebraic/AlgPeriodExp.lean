module

public import CarlitzIndependence.Algebraic.AlgPeriodCancel

@[expose] public section

/-! # The exponential part of the auxiliary value at algebraic arguments

Port of `Kernels/PeriodExp` (, last paragraphs): `U_exp = expLow + expRest`
(`auxExp_split`), where `expLow` vanishes by `early_low_eq_zero` and `expRest` (early × high period
tail, late × whole tail) is negligible against `ρ^{-νM}` (`eventually_norm_expRest_lt`); hence
`‖z_n‖ = ‖U_per‖` for large `n` (`eventually_norm_aux`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

namespace AlgKernelRel

variable (R : AlgKernelRel F) (L ν D g : ℕ) (Γ : Finset ℕ) (B T : ℕ)

/-- The early × low piece. -/
def expLow (n : ℕ) : Ω F :=
  ∑ r : Fin (R.dim L D Γ B T + 1), R.cof L ν D g Γ B T n r *
    (R.colMul D g n r.val * ∑ b ∈ R.P.support, R.dEarly g n r.val (R.P.coeff b) *
      ιK (prefixPow (F := F) n r.val) ^ b *
        ∑ l ∈ Finset.range ν, ιK (periodTerm (F := F) b r.val n l))

/-- The early × high and late × whole pieces. -/
def expRest (n : ℕ) : Ω F :=
  ∑ r : Fin (R.dim L D Γ B T + 1), ∑ b ∈ R.P.support,
    (R.cof L ν D g Γ B T n r * (R.colMul D g n r.val * R.dEarly g n r.val (R.P.coeff b) *
        ιK (prefixPow (F := F) n r.val) ^ b * ιK (∑' i, periodTerm (F := F) b r.val n (i + ν))) +
      R.cof L ν D g Γ B T n r * (R.colMul D g n r.val * R.dLate g n r.val (R.P.coeff b) *
        ιK (prefixPow (F := F) n r.val) ^ b * ιK (periodTail (F := F) b r.val n)))

theorem auxExp_split (n : ℕ) (hn : R.dim L D Γ B T ≤ n) :
    R.auxExp L ν D g Γ B T n = R.expLow L ν D g Γ B T n + R.expRest L ν D g Γ B T n := by
  rw [auxExp, expLow, expRest, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have hr : r.val ≤ scaleIndex F n := by
    have := r.isLt
    simp only [scaleIndex]
    omega
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  have hsplit : R.evalTw r.val (fun i => R.x i ^ (q F ^ r.val)) (R.P.coeff b) - R.pvalB r.val n b =
      R.dEarly g n r.val (R.P.coeff b) + R.dLate g n r.val (R.P.coeff b) := by
    simp only [dEarly, dLate, pvalB, pval]
    ring
  have htail := congrArg (ιK (F := F)) (periodTail_split (F := F) b r.val n ν hr)
  rw [map_add, map_sum] at htail
  calc R.cof L ν D g Γ B T n r * (R.colMul D g n r.val *
        (R.evalTw r.val (fun i => R.x i ^ (q F ^ r.val)) (R.P.coeff b) - R.pvalB r.val n b) *
        ιK (prefixPow (F := F) n r.val) ^ b * ιK (periodTail (F := F) b r.val n))
      = R.cof L ν D g Γ B T n r * (R.colMul D g n r.val * R.dEarly g n r.val (R.P.coeff b) *
          ιK (prefixPow (F := F) n r.val) ^ b * ιK (periodTail (F := F) b r.val n)) +
        R.cof L ν D g Γ B T n r * (R.colMul D g n r.val * R.dLate g n r.val (R.P.coeff b) *
          ιK (prefixPow (F := F) n r.val) ^ b * ιK (periodTail (F := F) b r.val n)) := by
        rw [hsplit]; ring
    _ = _ := by rw [htail]; ring

theorem expLow_eq_zero (n : ℕ) {T₃ H : ℕ}
    (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D) (hB : R.P.natDegree ≤ B)
    (hlow : ∀ l < ν, ∀ b ∈ R.P.support, (periodCoeff F b l).natDegree ≤ L)
    (hT : T₃ + L ≤ T)
    (hkt : ∀ (b : ℕ) (a : R.LowMono D), IsKTΩ R.L n (R.dim L D (wts F D g) B T) D T₃ H
      (D * q F ^ g) (Qtot R.Q n g) (fun r => MvPolynomial.eval₂ (twistCoeffΩ r)
        (fun i => errPolyΩ (R.α i) (R.N i) R.Q n g r)
          (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ)))) :
    R.expLow L ν D g (wts F D g) B T n = 0 :=
  R.early_low_eq_zero L ν D g B T n hPdeg hB hlow hT hkt

variable {R L ν D g Γ B T}

set_option maxHeartbeats 1000000 in
/-- The early × high and late pieces are negligible against `ρ^{-νM}`. -/
theorem eventually_norm_expRest_lt (hg : ν + 1 ≤ q F ^ g) {Cc Cm E₀ : ℤ} {c₀ : ℕ}
    (hcof : ∀ᶠ n in atTop, ∀ r, ‖R.cof L ν D g Γ B T n r‖ ≤ rho F ^ Cc)
    (hcol : ∀ᶠ n in atTop, ∀ r : Fin (R.dim L D Γ B T + 1),
      ‖R.colMul D g n r.val‖ ≤ rho F ^ Cm)
    (hdE : ∀ᶠ n in atTop, ∀ r : Fin (R.dim L D Γ B T + 1), ∀ b ∈ R.P.support,
      ‖R.dEarly g n r.val (R.P.coeff b)‖ ≤ rho F ^ (E₀ - ((n + 1 - c₀) * q F ^ (n + 1) : ℕ)))
    (hdL : ∀ᶠ n in atTop, ∀ r : Fin (R.dim L D Γ B T + 1), ∀ b ∈ R.P.support,
      ‖R.dLate g n r.val (R.P.coeff b)‖ ≤
        rho F ^ (E₀ - ((n + g + 1 - c₀) * q F ^ (n + g + 1) : ℕ)))
    (cl : ℤ) :
    ∀ᶠ n in atTop, ‖R.expRest L ν D g Γ B T n‖ < rho F ^ (cl - (scale F n * ν : ℕ)) := by
  classical
  set d := R.dim L D Γ B T
  have hb1 := eventually_early_gap (F := F) c₀ (Cc + Cm + E₀ + ν * q F ^ d - cl).toNat
  have hb2 := eventually_late_gap (F := F) c₀ g ν (Cc + Cm + E₀ - cl).toNat hg
  filter_upwards [hcof, hcol, hdE, hdL, eventually_ge_atTop d, hb1, hb2] with
    n hc hm hE hL hn h1 h2
  have hrn (r : Fin (d + 1)) : r.val ≤ scaleIndex F n := by
    have := r.isLt; simp only [scaleIndex]; omega
  have hpre (r : ℕ) : ‖ιK (prefixPow (F := F) n r)‖ = 1 := by
    have := norm_eq_rho_zpow_of_w_eq (F := F) (C := 0)
      (by rw [w_prefixPow, WithZero.exp_zero] : w (prefixPow (F := F) n r) = WithZero.exp 0)
    rwa [zpow_zero] at this
  set E1 := (n + 1 - c₀) * q F ^ (n + 1)
  set E2 := (n + g + 1 - c₀) * q F ^ (n + g + 1)
  set Bd := max (Cc + Cm + E₀ - E1 - ν * scale F n + ν * q F ^ d) (Cc + Cm + E₀ - E2)
  refine lt_of_le_of_lt (b := rho F ^ Bd) ?_ ?_
  · apply norm_sum_le_rho_zpow
    intro r _
    apply norm_sum_le_rho_zpow
    intro b hb
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine le_trans ?_ (rho_zpow_le_rho_zpow (le_max_left _ _))
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hpre, one_pow, mul_one]
      have hhigh := norm_le_rho_zpow_of_w_le (w_periodTail_high_le (F := F) b r.val n ν (hrn r))
      have hqr : q F ^ r.val ≤ q F ^ d :=
        Nat.pow_le_pow_right Fintype.card_pos (Nat.lt_succ_iff.mp r.isLt)
      calc _ ≤ rho F ^ Cc * (rho F ^ Cm * rho F ^ (E₀ - E1) *
            rho F ^ (-((ν * (scale F n - q F ^ r.val) : ℕ) : ℤ))) :=
            mul_le_mul (hc r) (mul_le_mul (mul_le_mul (hm r) (hE r b hb) (norm_nonneg _)
              (rho_zpow_pos _).le) hhigh (norm_nonneg _)
              (mul_nonneg (rho_zpow_pos _).le (rho_zpow_pos _).le)) (by positivity)
              (rho_zpow_pos _).le
        _ ≤ _ := by
          rw [← zpow_add₀ rho_pos.ne', ← zpow_add₀ rho_pos.ne', ← zpow_add₀ rho_pos.ne']
          apply rho_zpow_le_rho_zpow
          have t := (Nat.cast_le (α := ℤ)).mpr (Nat.mul_le_mul_left ν hqr)
          have hge := scale_ge (F := F) n r.val (hrn r)
          have e : ν * (scale F n - q F ^ r.val) + ν * q F ^ r.val = ν * scale F n := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have e' := congrArg (Nat.cast (R := ℤ)) e
          push_cast at t e' ⊢
          linarith
    · refine le_trans ?_ (rho_zpow_le_rho_zpow (le_max_right _ _))
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hpre, one_pow, mul_one]
      have htail : ‖ιK (periodTail (F := F) b r.val n)‖ ≤ 1 := by
        rw [norm_algebraMap_KInf]
        have := norm_le_rho_zpow_of_w_le (F := F) (C := 0)
          (by rw [WithZero.exp_zero]; exact AffineData.w_periodTail_le_one b r.val n (hrn r))
        rwa [zpow_zero, norm_algebraMap_KInf] at this
      calc _ ≤ rho F ^ Cc * (rho F ^ Cm * rho F ^ (E₀ - E2) * 1) :=
            mul_le_mul (hc r) (mul_le_mul (mul_le_mul (hm r) (hL r b hb) (norm_nonneg _)
              (rho_zpow_pos _).le) htail (norm_nonneg _)
              (mul_nonneg (rho_zpow_pos _).le (rho_zpow_pos _).le)) (by positivity)
              (rho_zpow_pos _).le
        _ = _ := by rw [mul_one, ← zpow_add₀ rho_pos.ne', ← zpow_add₀ rho_pos.ne']; ring_nf
  · apply rho_zpow_lt_rho_zpow
    have k1 := Int.self_le_toNat (Cc + Cm + E₀ + ν * q F ^ d - cl)
    have k2 := Int.self_le_toNat (Cc + Cm + E₀ - cl)
    have h1' := (Nat.cast_lt (α := ℤ)).mpr h1
    have h2' := (Nat.cast_lt (α := ℤ)).mpr h2
    apply max_lt
    · push_cast at h1' k1 ⊢
      linarith
    · push_cast at h2' k2 ⊢
      linarith

/-- **** at algebraic arguments: `‖z_n‖ = ‖U_per‖` for all large `n`. -/
theorem eventually_norm_aux (hrel : R.relValue R.x (ιK (H (F := F))) = 0) {K : ℕ → ℝ}
    (hPer : ∀ᶠ n in atTop, ‖R.auxPer L ν D g Γ B T n‖ = K n)
    (hLow : ∀ᶠ n in atTop, R.expLow L ν D g Γ B T n = 0)
    (hRest : ∀ᶠ n in atTop, ‖R.expRest L ν D g Γ B T n‖ < K n) :
    ∀ᶠ n in atTop, ‖R.aux L ν D g Γ B T n‖ = K n := by
  filter_upwards [hPer, hLow, hRest, eventually_ge_atTop (R.dim L D Γ B T)] with n hP hL hR hn
  rw [R.aux_eq L ν D g Γ B T hrel n hn, R.auxExp_split L ν D g Γ B T n hn, hL, zero_add]
  rw [norm_add_eq_left (lt_of_lt_of_eq hR hP.symm), hP]

end AlgKernelRel

end

end Carlitz
