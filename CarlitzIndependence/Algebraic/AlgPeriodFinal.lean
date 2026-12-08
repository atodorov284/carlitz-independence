module

public import CarlitzIndependence.Algebraic.AlgPeriodDenom

@[expose] public section

/-! # The arithmetic contradiction of at algebraic arguments

Under the relation the auxiliary value is `GD (θ^{qⁿ NE} B_n^{d+1})` of height `(d+1) H_row`
(`GD_aux`), with `H_row ≤ D n qⁿ + 2B·scale + O(qⁿ)` and `deg B_n ≤ D n qⁿ + B·scale + O(qⁿ)`.
By A4 a nonzero `z_n` has `‖z_n‖ ≥ ρ^{-(κ (d+1)(D n qⁿ + 2B scale) + O(qⁿ))}`; since
`n qⁿ < scale`, `‖z_n‖ ≤ ρ^{cl - ν scale}` for infinitely many `n` is impossible once
`2κ(d+1)(D+B) < ν` (`false_of_auxΩ`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

/-- The final inequality, in natural numbers. -/
theorem t12Ω_arith (κ d D B s nQ Q NE K1 K2 cA ν H δd : ℕ) (hκ : 1 ≤ κ) (hQ : 1 ≤ Q)
    (hH : H ≤ (d + 1) * (D * nQ + 2 * B * s + K1 * Q))
    (hδ : δd ≤ Q * NE + (d + 1) * (D * nQ + B * s + K2 * Q)) (hns : nQ ≤ s)
    (hν : 2 * κ * (d + 1) * (D + B) + 1 ≤ ν)
    (hn : ((κ - 1) * (d + 1) * K1 + NE + (d + 1) * K2 + cA + 1) * Q ≤ nQ) :
    H * (κ - 1) + δd + cA * Q < ν * s := by
  obtain ⟨κ', rfl⟩ : ∃ κ', κ = κ' + 1 := ⟨κ - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hn ⊢
  set X := κ' * (d + 1) * K1 + NE + (d + 1) * K2 + cA
  have f1 : D * nQ ≤ D * s := Nat.mul_le_mul_left _ hns
  have f2 : H * κ' ≤ (d + 1) * (2 * (D + B) * s + K1 * Q) * κ' := by
    refine (Nat.mul_le_mul_right _ hH).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
    have : D * nQ + 2 * B * s ≤ 2 * (D + B) * s := by nlinarith [f1]
    exact Nat.add_le_add_right this _
  have f3 : δd ≤ Q * NE + (d + 1) * (2 * (D + B) * s + K2 * Q) := by
    refine hδ.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _)) _)
    nlinarith [f1]
  have f4 : X * Q + Q ≤ s := by
    have := hn.trans hns
    rwa [Nat.succ_mul] at this
  calc H * κ' + δd + cA * Q
      ≤ (d + 1) * (2 * (D + B) * s + K1 * Q) * κ' +
          (Q * NE + (d + 1) * (2 * (D + B) * s + K2 * Q)) + cA * Q :=
        Nat.add_le_add_right (Nat.add_le_add f2 f3) _
    _ = 2 * (κ' + 1) * (d + 1) * (D + B) * s + X * Q := by simp only [X]; ring
    _ < 2 * (κ' + 1) * (d + 1) * (D + B) * s + s := by
        apply Nat.add_lt_add_left; omega
    _ = (2 * (κ' + 1) * (d + 1) * (D + B) + 1) * s := by ring
    _ ≤ ν * s := Nat.mul_le_mul_right _ hν

theorem t12Ω_Hr (Kd TQ cdeg D B lam Happ T L qd s nQ Q M d TQc G1 c' G2 : ℕ)
    (hKd : Kd = Q * (M * d)) (hTQ : TQ = TQc * Q) (hHapp : Happ ≤ nQ + (G1 + c') * Q)
    (hΛ : lam ≤ G2 * Q) (hQ : 1 ≤ Q) :
    Kd + D * TQ + cdeg * qd + D * Happ + 2 * B * s + lam + (T + L) * qd ≤
      D * nQ + 2 * B * s + (M * d + D * TQc + cdeg * qd + D * (G1 + c') + G2 + (T + L) * qd) * Q := by
  subst hKd hTQ
  have e1 : D * Happ ≤ D * (nQ + (G1 + c') * Q) := Nat.mul_le_mul_left _ hHapp
  have e2 : cdeg * qd ≤ cdeg * qd * Q := Nat.le_mul_of_pos_right _ hQ
  have e3 : (T + L) * qd ≤ (T + L) * qd * Q := Nat.le_mul_of_pos_right _ hQ
  nlinarith [e1, e2, e3, hΛ]

theorem t12Ω_row (D Gd B s lam nQ Q G1 G2 : ℕ) (hGd : Gd ≤ nQ + G1 * Q) (hΛ : lam ≤ G2 * Q) :
    D * Gd + (B * s + lam) ≤ D * nQ + B * s + (D * G1 + G2) * Q := by
  have := Nat.mul_le_mul_left D hGd
  nlinarith [this, hΛ]

theorem t12Ω_delta (QNE d R0 Y : ℕ) (hR : R0 ≤ Y) :
    QNE + d * R0 + R0 ≤ QNE + (d + 1) * Y := by
  nlinarith [Nat.mul_le_mul_left d hR]

theorem t12Ω_H (d Hr Y : ℕ) (h : Hr ≤ Y) : d * Hr + Hr ≤ (d + 1) * Y := by
  nlinarith [Nat.mul_le_mul_left d h]

namespace AlgKernelRel

variable {R : AlgKernelRel F}

/-- ** at algebraic arguments.** -/
theorem false_of_auxΩ {L ν D g B T cdeg : ℕ} (hB : R.P.natDegree ≤ B)
    (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D)
    (hcdeg : ∀ b m, ((R.P.coeff b).coeff m).natDegree ≤ cdeg)
    (hbig : 2 * Module.finrank (k F) R.L * (R.dim L D (wts F D g) B T + 1) * (D + B) < ν)
    (cl : ℤ)
    (hval : ∀ᶠ n in atTop, R.aux L ν D g (wts F D g) B T n ≠ 0 ∧
      ‖R.aux L ν D g (wts F D g) B T n‖ ≤ rho F ^ (cl - (scale F n * ν : ℕ))) :
    False := by
  classical
  have := R.finL
  set κ := Module.finrank (k F) R.L
  have hκ : 1 ≤ κ := Module.finrank_pos
  set d := R.dim L D (wts F D g) B T
  set M := D * q F ^ g
  set NE := BlockSystem.normExp KernelRel.rowBlock (R.card_row L D (wts F D g) B T) id
  set G1 := (d + 1) * (coeffBound R.Q * q F ^ d + 2 * R.Q.natDegree)
  set G2 := D * R.Q.natDegree * (g * q F ^ g)
  set c' := R.cN * q F ^ d + R.tN + R.cα
  set TQc := g * R.Q.natDegree * q F ^ g + g * coeffBound R.Q * q F ^ d
  set K1 := M * d + D * TQc + cdeg * q F ^ d + D * (G1 + c') + G2 + (T + L) * q F ^ d
  set K2 := D * G1 + G2
  set cA := cl.natAbs
  set K := (κ - 1) * (d + 1) * K1 + NE + (d + 1) * K2 + cA + 1
  have hKev : ∀ᶠ n in atTop, ∀ W : Fin (M + 1), ∀ r : Fin (d + 1),
      (Kcan (F := F) r.val n W.val).natDegree = q F ^ n * (W.val * r.val) :=
    Filter.eventually_all.mpr fun W => Filter.eventually_all.mpr fun r =>
      eventually_natDegree_Kcan W.val r.val
  obtain ⟨n, ⟨hz, hw⟩, hn, hKn⟩ := (hval.and ((eventually_ge_atTop (max (d + 1) K)).and
    hKev)).exists
  have hnd : d ≤ n := by have := le_of_max_le_left hn; omega
  have hnK : K ≤ n := le_of_max_le_right hn
  set Q := q F ^ n
  set s := scale F n
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ Fintype.card_pos
  have hns : n * Q ≤ s := (scale_bounds' (F := F) (n := n) (by omega)).1.le
  -- the kernel and `Q̃` degrees
  have hK : ∀ W ∈ wts F D g, ∀ r ≤ d, (Kcan (F := F) r n W).natDegree ≤ Q * (M * d) := by
    intro W hW r hr
    have hWM : W ≤ M := le_of_mem_wts hW
    rw [hKn ⟨W, Nat.lt_succ_of_le hWM⟩ ⟨r, Nat.lt_succ_of_le hr⟩]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hWM hr)
  have hTQ : ∀ r ≤ d, (twEval r (Qtot R.Q n g)).natDegree ≤ TQc * Q := by
    intro r hr
    refine (natDegree_twEval_le r (natDegree_Qtot_le R.Q n g) (coeffDegLE_Qtot R.Q n g)).trans ?_
    have h1 : g * coeffBound R.Q * q F ^ r ≤ g * coeffBound R.Q * q F ^ d * Q :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos hr)).trans
        (Nat.le_mul_of_pos_right _ hQ1)
    calc g * R.Q.natDegree * q F ^ g * q F ^ n + g * coeffBound R.Q * q F ^ r
        ≤ g * R.Q.natDegree * q F ^ g * Q + g * coeffBound R.Q * q F ^ d * Q :=
          Nat.add_le_add_left h1 _
      _ = TQc * Q := by simp only [TQc]; ring
  -- `z_n` is Good with a denominator
  have hzGD := GD_aux (R := R) (ν := ν) (n := n) (Kd := Q * (M * d)) (TQ := TQc * Q) hnd hB hPdeg
    hcdeg hK hTQ
  set Hr := R.Hrow (Q * (M * d)) (TQc * Q) cdeg D B g n d T L
  set δ := X ^ (Q * NE) * R.rowDen D g B n d ^ d * R.rowDen D g B n d
  have hδ0 : δ ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ (R.rowDen_ne_zero D g B n d))) (R.rowDen_ne_zero D g B n d)
  have hge := hzGD.norm_ge hδ0 hz
  have hle := hge.trans hw
  rw [zpow_le_zpow_iff_right₀ one_lt_rho] at hle
  -- degree bounds
  have hGd : (Gden R.Q R.h₀ d n).natDegree ≤ n * Q + G1 * Q :=
    (natDegree_Gden_le R.Q R.h₀ d n hnd).trans (le_of_eq (by simp only [G1, Q]))
  have hΛ : R.lam D g n ≤ G2 * Q := by
    have hsum : ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j) ≤ g * q F ^ g * q F ^ n := by
      calc ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j) ≤ ∑ _j ∈ Finset.Icc 1 g, q F ^ (n + g) :=
            Finset.sum_le_sum fun j hj => Nat.pow_le_pow_right Fintype.card_pos
              (by have := (Finset.mem_Icc.mp hj).2; omega)
        _ = g * q F ^ g * q F ^ n := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, pow_add, Nat.add_sub_cancel]
            ring
    calc R.lam D g n ≤ D * R.Q.natDegree * (g * q F ^ g * q F ^ n) := by
          unfold KernelRel.lam; exact Nat.mul_le_mul_left _ hsum
      _ = G2 * Q := by simp only [G2, Q]; ring
  have hHapp : R.Happ d n ≤ n * Q + (G1 + c') * Q := by
    calc R.Happ d n = (Gden R.Q R.h₀ d n).natDegree + c' * Q := rfl
      _ ≤ (n * Q + G1 * Q) + c' * Q := Nat.add_le_add_right hGd _
      _ = n * Q + (G1 + c') * Q := by ring
  have hHr : Hr ≤ D * (n * Q) + 2 * B * s + K1 * Q :=
    t12Ω_Hr _ _ cdeg D B _ _ T L (q F ^ d) s (n * Q) Q M d TQc G1 c' G2 rfl rfl hHapp hΛ hQ1
  have hrow : (R.rowDen D g B n d).natDegree ≤ D * (n * Q) + B * s + K2 * Q := by
    rw [rowDen, natDegree_mul (pow_ne_zero _ (Gden_ne_zero R.hQ d n)) (pow_ne_zero _ X_ne_zero),
      natDegree_pow, natDegree_X_pow]
    exact t12Ω_row D _ B s _ (n * Q) Q G1 G2 hGd hΛ
  have hδdeg : δ.natDegree ≤ Q * NE + (d + 1) * (D * (n * Q) + B * s + K2 * Q) := by
    simp only [δ]
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
        (pow_ne_zero _ (R.rowDen_ne_zero D g B n d))) (R.rowDen_ne_zero D g B n d),
      natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (R.rowDen_ne_zero D g B n d)),
      natDegree_X_pow, natDegree_pow]
    exact t12Ω_delta _ d _ _ hrow
  have hH : d * Hr + Hr ≤ (d + 1) * (D * (n * Q) + 2 * B * s + K1 * Q) := t12Ω_H d Hr _ hHr
  have hν : 2 * κ * (d + 1) * (D + B) + 1 ≤ ν := hbig
  have hn' : ((κ - 1) * (d + 1) * K1 + NE + (d + 1) * K2 + cA + 1) * Q ≤ n * Q :=
    Nat.mul_le_mul_right _ hnK
  have hfin := t12Ω_arith κ d D B s (n * Q) Q NE K1 K2 cA ν (d * Hr + Hr) δ.natDegree hκ hQ1
    hH hδdeg hns hν hn'
  have hfin' : (((d * Hr + Hr) * (κ - 1) + δ.natDegree + cA * Q : ℕ) : ℤ) < ((ν * s : ℕ) : ℤ) := by
    exact_mod_cast hfin
  have hcA : cl ≤ (cA : ℤ) := Int.le_natAbs
  have hcAQ : (cA : ℤ) ≤ (cA : ℤ) * Q := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hQ1)
  push_cast at hle hfin' ⊢
  nlinarith [hle, hfin', hcA, hcAQ]

end AlgKernelRel

end

end Carlitz
