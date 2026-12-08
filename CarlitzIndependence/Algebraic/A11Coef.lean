module

public import CarlitzIndependence.Algebraic.A11Final
public import CarlitzIndependence.Algebraic.AlgT11Coef

@[expose] public section

/-! # Size of the surviving coefficient with `η`-columns

Port of `AlgT11Coef.norm_t11Coef_le/ge` for `coefη` (rows `(W, a, μ, l)`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

namespace AlgKernelRelη

variable (R : AlgKernelRelη F) {Γ : Finset ℕ} {D T : ℕ}

theorem norm_monoη_le (a : R.kr.LowMono D) {y : Fin R.t → Ω F} {Y : ℤ} (hY : 0 ≤ Y)
    (hy : ∀ i, ‖y i‖ ≤ rho F ^ Y) : ‖R.monoη D a y‖ ≤ rho F ^ ((D : ℤ) * Y) := by
  have hsum : ∑ i, (a.1 i : ℕ) ≤ D := le_of_lt a.2
  refine (AlgKernelRel.norm_prod_pow_le Finset.univ y (fun i => (a.1 i : ℕ)) hY
    fun i _ => hy i).trans ?_
  exact rho_zpow_le_rho_zpow (mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) hY)

/-- **Upper bound on the surviving coefficient.** -/
theorem norm_coefη_le (g n : ℕ) (Φ : R.kr.LowMono D → ℕ → Fin R.E.m → Polynomial (Ω F))
    (bd : R.kr.LowMono D → ℕ → A F) (y : R.Row Γ D T) {H : ℕ}
    (hb : bd y.1.2.1 y.1.1.1 ≠ 0) (hH : ∀ i, Good R.L H ((Φ y.1.2.1 y.1.1.1 y.2).coeff i)) :
    ‖R.coefη g n Φ bd y‖ ≤ rho F ^ ((H : ℤ) - ((y.1.1.1 * (n * q F ^ n) : ℕ) : ℤ)) := by
  have hu : ‖(uΩ : Ω F) ^ R.kr.lam D g n‖ ≤ 1 := by
    rw [norm_pow, norm_uΩ]
    exact pow_le_one₀ (rho_zpow_pos _).le
      (by rw [← zpow_zero (rho F)]; exact rho_zpow_le_rho_zpow (by norm_num))
  have hbd : 1 ≤ ‖algebraMap (A F) (Ω F) (bd y.1.2.1 y.1.1.1)‖ := one_le_norm_algebraMap_A hb
  have hfrac : ‖(Φ y.1.2.1 y.1.1.1 y.2).coeff y.1.2.2 / algebraMap (A F) (Ω F) (bd y.1.2.1 y.1.1.1)‖ ≤
      rho F ^ (H : ℤ) := by
    rw [norm_div]; exact (div_le_self (norm_nonneg _) hbd).trans (hH _).norm_le
  rw [coefη, norm_mul, norm_mul, norm_pow (AlgKernelRel.s0Ω n), norm_s0Ω,
    show (rho F ^ (-((n * q F ^ n : ℕ) : ℤ))) ^ y.1.1.1 =
      rho F ^ (-((n * q F ^ n : ℕ) : ℤ) * (y.1.1.1 : ℤ)) by rw [← zpow_natCast, ← zpow_mul],
    sub_eq_add_neg, zpow_add₀ rho_pos.ne']
  calc ‖(uΩ : Ω F) ^ R.kr.lam D g n‖ * rho F ^ (-((n * q F ^ n : ℕ) : ℤ) * (y.1.1.1 : ℤ)) *
        ‖(Φ y.1.2.1 y.1.1.1 y.2).coeff y.1.2.2 / algebraMap (A F) (Ω F) (bd y.1.2.1 y.1.1.1)‖
      ≤ 1 * rho F ^ (-((n * q F ^ n : ℕ) : ℤ) * (y.1.1.1 : ℤ)) * rho F ^ (H : ℤ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hu (rho_zpow_pos _).le) hfrac (norm_nonneg _)
          (mul_nonneg zero_le_one (rho_zpow_pos _).le)
    _ = _ := by
        rw [one_mul, mul_comm]
        congr 2
        push_cast; ring

/-- **Lower bound on the surviving coefficient**. -/
theorem norm_coefη_ge (g n : ℕ) (Φ : R.kr.LowMono D → ℕ → Fin R.E.m → Polynomial (Ω F))
    (bd : R.kr.LowMono D → ℕ → A F) (y : R.Row Γ D T) {H : ℕ}
    (hb : bd y.1.2.1 y.1.1.1 ≠ 0) (hbd : (bd y.1.2.1 y.1.1.1).natDegree ≤ H)
    (hH : ∀ i, Good R.L H ((Φ y.1.2.1 y.1.1.1 y.2).coeff i)) (hc : (Φ y.1.2.1 y.1.1.1 y.2).coeff y.1.2.2 ≠ 0) :
    rho F ^ (-((R.kr.lam D g n + y.1.1.1 * (n * q F ^ n) + H * Module.finrank (k F) R.L : ℕ) : ℤ)) ≤
      ‖R.coefη g n Φ bd y‖ := by
  have := R.finL
  set κ := Module.finrank (k F) R.L
  have hκ : 1 ≤ κ := Module.finrank_pos
  set z := (Φ y.1.2.1 y.1.1.1 y.2).coeff y.1.2.2
  -- `‖z‖ ≥ ρ^{-H(κ-1)}`
  have hz : rho F ^ (-((H * (κ - 1) : ℕ) : ℤ)) ≤ ‖z‖ := by
    have h1 := (hH y.1.2.2).one_le_pow_mul_norm hc
    have hdeg := (hH y.1.2.2).natDegree_minpoly_le
    have h2 : (rho F ^ (H : ℤ)) ^ ((minpoly (k F) z).natDegree - 1) ≤
        rho F ^ ((H * (κ - 1) : ℕ) : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]
      apply rho_zpow_le_rho_zpow
      push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le_sub_right hdeg 1)
        (by positivity)
    have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    rw [zpow_neg, inv_le_iff_one_le_mul₀ (rho_zpow_pos _), mul_comm]
    exact h3
  have hbn : ‖algebraMap (A F) (Ω F) (bd y.1.2.1 y.1.1.1)‖ ≤ rho F ^ (H : ℤ) :=
    norm_algebraMap_A_le _ hbd
  have hbpos : 0 < ‖algebraMap (A F) (Ω F) (bd y.1.2.1 y.1.1.1)‖ :=
    norm_pos_iff.mpr (algebraMap_AΩ_ne_zero hb)
  have hfrac : rho F ^ (-((H * (κ - 1) : ℕ) : ℤ) - (H : ℤ)) ≤
      ‖z / algebraMap (A F) (Ω F) (bd y.1.2.1 y.1.1.1)‖ := by
    rw [norm_div, le_div_iff₀ hbpos, sub_eq_add_neg, zpow_add₀ rho_pos.ne', zpow_neg (rho F) (H : ℤ)]
    calc rho F ^ (-((H * (κ - 1) : ℕ) : ℤ)) * (rho F ^ (H : ℤ))⁻¹ *
          ‖algebraMap (A F) (Ω F) (bd y.1.2.1 y.1.1.1)‖
        ≤ rho F ^ (-((H * (κ - 1) : ℕ) : ℤ)) * (rho F ^ (H : ℤ))⁻¹ * rho F ^ (H : ℤ) :=
          mul_le_mul_of_nonneg_left hbn (mul_nonneg (rho_zpow_pos _).le (inv_nonneg.mpr (rho_zpow_pos _).le))
      _ = rho F ^ (-((H * (κ - 1) : ℕ) : ℤ)) := by
          rw [mul_assoc, inv_mul_cancel₀ (rho_zpow_pos _).ne', mul_one]
      _ ≤ ‖z‖ := hz
  rw [coefη, norm_mul, norm_mul, norm_pow (AlgKernelRel.s0Ω n), norm_s0Ω, norm_pow, norm_uΩ,
    show (rho F ^ (-((n * q F ^ n : ℕ) : ℤ))) ^ y.1.1.1 =
      rho F ^ (-((n * q F ^ n : ℕ) : ℤ) * (y.1.1.1 : ℤ)) by rw [← zpow_natCast, ← zpow_mul],
    show (rho F ^ (-1 : ℤ)) ^ R.kr.lam D g n = rho F ^ ((-1 : ℤ) * (R.kr.lam D g n : ℤ)) by
      rw [← zpow_natCast, ← zpow_mul],
    ← zpow_add₀ rho_pos.ne']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hfrac (rho_zpow_pos _).le)
  rw [← zpow_add₀ rho_pos.ne']
  apply rho_zpow_le_rho_zpow
  have e : H * (κ - 1) + H = H * κ := by
    obtain ⟨κ', hκ'⟩ : ∃ κ', κ = κ' + 1 := ⟨κ - 1, by omega⟩
    rw [hκ', Nat.add_sub_cancel]; ring
  have e' : ((H * (κ - 1) : ℕ) : ℤ) + (H : ℤ) = ((H * κ : ℕ) : ℤ) := by exact_mod_cast e
  push_cast at e' ⊢
  nlinarith [e']

end AlgKernelRelη

end

end Carlitz
