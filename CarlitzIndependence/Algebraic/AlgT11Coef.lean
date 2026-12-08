module

public import CarlitzIndependence.Algebraic.AlgT11Final

@[expose] public section

/-! # The surviving coefficient at algebraic arguments

The coefficient `κ_y = θ^{-Λ_n} S₀^W Φ_{a,W,μ} / b_{a,W}` of the deleted row: its size is at most
`ρ^{H - W n qⁿ}` (`norm_t11Coef_le`), and, when `Φ_{a,W,μ} ≠ 0`, at least
`ρ^{-(Λ_n + W n qⁿ + κ H)}` with `κ = [L: k]` (`norm_t11Coef_ge`, by A4 for the Good scalar
`Φ_{a,W,μ}`). Also: ultrametric domination (`norm_dominant`), bracketing a positive norm between
consecutive powers of `ρ` (`exists_rho_zpow_bracket`), and the size of the monomials `X_r^a`.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

omit [Fintype F] in
/-- **Ultrametric domination** over `Ω`. -/
theorem norm_dominant {κ p ρ' : Ω F} {lcL lcU A B Rr : ℤ} (hpl : rho F ^ lcL ≤ ‖p‖)
    (hpu : ‖p‖ ≤ rho F ^ lcU) (hκl : rho F ^ (-A) ≤ ‖κ‖) (hκu : ‖κ‖ ≤ rho F ^ B)
    (hρ : ‖ρ'‖ ≤ rho F ^ Rr) (hlt : Rr < lcL - A) :
    κ * p + ρ' ≠ 0 ∧ ‖κ * p + ρ'‖ ≤ rho F ^ (lcU + B) := by
  have hlow : rho F ^ (lcL - A) ≤ ‖κ * p‖ := by
    rw [norm_mul, sub_eq_add_neg, zpow_add₀ rho_pos.ne', mul_comm (rho F ^ lcL)]
    exact mul_le_mul hκl hpl (rho_zpow_pos _).le (norm_nonneg _)
  have hlt' : ‖ρ'‖ < ‖κ * p‖ :=
    lt_of_le_of_lt hρ (lt_of_lt_of_le (rho_zpow_lt_rho_zpow hlt) hlow)
  have heq : ‖κ * p + ρ'‖ = ‖κ * p‖ := norm_add_eq_left hlt'
  refine ⟨fun h0 => ?_, ?_⟩
  · have : ‖κ * p‖ = 0 := by rw [← heq, h0, norm_zero]
    exact absurd this (ne_of_gt (lt_of_lt_of_le (rho_zpow_pos _) hlow))
  · rw [heq, norm_mul, add_comm, zpow_add₀ rho_pos.ne']
    exact mul_le_mul hκu hpu (norm_nonneg _) (rho_zpow_pos _).le

omit [Fintype F] in
theorem exists_rho_zpow_bracket {x : ℝ} (hx : 0 < x) :
    ∃ l : ℤ, rho F ^ l ≤ x ∧ x ≤ rho F ^ (l + 1) := by
  obtain ⟨l, hl1, hl2⟩ := exists_mem_Ico_zpow hx (one_lt_rho (F := F))
  exact ⟨l, hl1, hl2.le⟩

omit [Fintype F] in
/-- A convergent sequence with nonzero limit eventually has the norm of the limit. -/
theorem eventually_norm_eq_of_tendsto {f : ℕ → Ω F} {c : Ω F} (hc : c ≠ 0)
    (h : Tendsto f atTop (𝓝 c)) : ∀ᶠ n in atTop, ‖f n‖ = ‖c‖ := by
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have ht : Tendsto (fun n => ‖f n - c‖) atTop (𝓝 0) := by
    simpa using (h.sub_const c).norm
  refine (ht.eventually (gt_mem_nhds hpos)).mono fun n hn' => ?_
  have := norm_add_eq_left (x := c) (y := f n - c) hn'
  rwa [add_sub_cancel] at this

namespace AlgKernelRel

variable (R : AlgKernelRel F) {Γ : Finset ℕ} {D T : ℕ}

omit [Fintype F] in
theorem norm_prod_pow_le {ι : Type*} (s : Finset ι) (y : ι → Ω F) (m : ι → ℕ) {Y : ℤ}
    (hY : 0 ≤ Y) (hy : ∀ i ∈ s, ‖y i‖ ≤ rho F ^ Y) :
    ‖∏ i ∈ s, y i ^ m i‖ ≤ rho F ^ (((∑ i ∈ s, m i : ℕ) : ℤ) * Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, norm_mul]
    refine (mul_le_mul (norm_pow_le_rho hY (hy a (Finset.mem_insert_self a s)) le_rfl)
      (ih fun i hi => hy i (Finset.mem_insert_of_mem hi)) (norm_nonneg _)
      (rho_zpow_pos _).le).trans (le_of_eq ?_)
    rw [← zpow_add₀ rho_pos.ne']
    push_cast; ring_nf

theorem norm_mono_le (a : R.LowMono D) {y : Fin R.t → Ω F} {Y : ℤ} (hY : 0 ≤ Y)
    (hy : ∀ i, ‖y i‖ ≤ rho F ^ Y) : ‖R.mono D a y‖ ≤ rho F ^ ((D : ℤ) * Y) := by
  have hsum : ∑ i, (a.1 i : ℕ) ≤ D := le_of_lt a.2
  refine (norm_prod_pow_le Finset.univ y (fun i => (a.1 i : ℕ)) hY fun i _ => hy i).trans ?_
  exact rho_zpow_le_rho_zpow (mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) hY)

/-- **Upper bound on the surviving coefficient.** -/
theorem norm_t11Coef_le (g n : ℕ) (Φ : R.LowMono D → ℕ → Polynomial (Ω F))
    (bd : R.LowMono D → ℕ → A F) (y : R.T11Row Γ D T) {H : ℕ}
    (hb : bd y.2.1 y.1.1 ≠ 0) (hH : ∀ i, Good R.L H ((Φ y.2.1 y.1.1).coeff i)) :
    ‖R.t11Coef g n Φ bd y‖ ≤ rho F ^ ((H : ℤ) - ((y.1.1 * (n * q F ^ n) : ℕ) : ℤ)) := by
  have hu : ‖(uΩ : Ω F) ^ R.lam D g n‖ ≤ 1 := by
    rw [norm_pow, norm_uΩ]
    exact pow_le_one₀ (rho_zpow_pos _).le
      (by rw [← zpow_zero (rho F)]; exact rho_zpow_le_rho_zpow (by norm_num))
  have hbd : 1 ≤ ‖algebraMap (A F) (Ω F) (bd y.2.1 y.1.1)‖ := one_le_norm_algebraMap_A hb
  have hfrac : ‖(Φ y.2.1 y.1.1).coeff y.2.2 / algebraMap (A F) (Ω F) (bd y.2.1 y.1.1)‖ ≤
      rho F ^ (H : ℤ) := by
    rw [norm_div]; exact (div_le_self (norm_nonneg _) hbd).trans (hH _).norm_le
  rw [t11Coef, norm_mul, norm_mul, norm_pow (s0Ω n), norm_s0Ω,
    show (rho F ^ (-((n * q F ^ n : ℕ) : ℤ))) ^ y.1.1 =
      rho F ^ (-((n * q F ^ n : ℕ) : ℤ) * (y.1.1 : ℤ)) by rw [← zpow_natCast, ← zpow_mul],
    sub_eq_add_neg, zpow_add₀ rho_pos.ne']
  calc ‖(uΩ : Ω F) ^ R.lam D g n‖ * rho F ^ (-((n * q F ^ n : ℕ) : ℤ) * (y.1.1 : ℤ)) *
        ‖(Φ y.2.1 y.1.1).coeff y.2.2 / algebraMap (A F) (Ω F) (bd y.2.1 y.1.1)‖
      ≤ 1 * rho F ^ (-((n * q F ^ n : ℕ) : ℤ) * (y.1.1 : ℤ)) * rho F ^ (H : ℤ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hu (rho_zpow_pos _).le) hfrac (norm_nonneg _)
          (mul_nonneg zero_le_one (rho_zpow_pos _).le)
    _ = _ := by
        rw [one_mul, mul_comm]
        congr 2
        push_cast; ring

/-- **Lower bound on the surviving coefficient**. -/
theorem norm_t11Coef_ge (g n : ℕ) (Φ : R.LowMono D → ℕ → Polynomial (Ω F))
    (bd : R.LowMono D → ℕ → A F) (y : R.T11Row Γ D T) {H : ℕ}
    (hb : bd y.2.1 y.1.1 ≠ 0) (hbd : (bd y.2.1 y.1.1).natDegree ≤ H)
    (hH : ∀ i, Good R.L H ((Φ y.2.1 y.1.1).coeff i)) (hc : (Φ y.2.1 y.1.1).coeff y.2.2 ≠ 0) :
    rho F ^ (-((R.lam D g n + y.1.1 * (n * q F ^ n) + H * Module.finrank (k F) R.L : ℕ) : ℤ)) ≤
      ‖R.t11Coef g n Φ bd y‖ := by
  have := R.finL
  set κ := Module.finrank (k F) R.L
  have hκ : 1 ≤ κ := Module.finrank_pos
  set z := (Φ y.2.1 y.1.1).coeff y.2.2
  -- `‖z‖ ≥ ρ^{-H(κ-1)}`
  have hz : rho F ^ (-((H * (κ - 1) : ℕ) : ℤ)) ≤ ‖z‖ := by
    have h1 := (hH y.2.2).one_le_pow_mul_norm hc
    have hdeg := (hH y.2.2).natDegree_minpoly_le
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
  have hbn : ‖algebraMap (A F) (Ω F) (bd y.2.1 y.1.1)‖ ≤ rho F ^ (H : ℤ) :=
    norm_algebraMap_A_le _ hbd
  have hbpos : 0 < ‖algebraMap (A F) (Ω F) (bd y.2.1 y.1.1)‖ :=
    norm_pos_iff.mpr (algebraMap_AΩ_ne_zero hb)
  have hfrac : rho F ^ (-((H * (κ - 1) : ℕ) : ℤ) - (H : ℤ)) ≤
      ‖z / algebraMap (A F) (Ω F) (bd y.2.1 y.1.1)‖ := by
    rw [norm_div, le_div_iff₀ hbpos, sub_eq_add_neg, zpow_add₀ rho_pos.ne', zpow_neg (rho F) (H : ℤ)]
    calc rho F ^ (-((H * (κ - 1) : ℕ) : ℤ)) * (rho F ^ (H : ℤ))⁻¹ *
          ‖algebraMap (A F) (Ω F) (bd y.2.1 y.1.1)‖
        ≤ rho F ^ (-((H * (κ - 1) : ℕ) : ℤ)) * (rho F ^ (H : ℤ))⁻¹ * rho F ^ (H : ℤ) :=
          mul_le_mul_of_nonneg_left hbn (mul_nonneg (rho_zpow_pos _).le (inv_nonneg.mpr (rho_zpow_pos _).le))
      _ = rho F ^ (-((H * (κ - 1) : ℕ) : ℤ)) := by
          rw [mul_assoc, inv_mul_cancel₀ (rho_zpow_pos _).ne', mul_one]
      _ ≤ ‖z‖ := hz
  rw [t11Coef, norm_mul, norm_mul, norm_pow (s0Ω n), norm_s0Ω, norm_pow, norm_uΩ,
    show (rho F ^ (-((n * q F ^ n : ℕ) : ℤ))) ^ y.1.1 =
      rho F ^ (-((n * q F ^ n : ℕ) : ℤ) * (y.1.1 : ℤ)) by rw [← zpow_natCast, ← zpow_mul],
    show (rho F ^ (-1 : ℤ)) ^ R.lam D g n = rho F ^ ((-1 : ℤ) * (R.lam D g n : ℤ)) by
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

end AlgKernelRel

end

end Carlitz
