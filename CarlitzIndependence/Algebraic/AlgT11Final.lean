module

public import CarlitzIndependence.Algebraic.AlgT11Denom

@[expose] public section

/-! # The arithmetic contradiction at algebraic arguments (, Lemma 2.3)

Under the relation, `z_n = -∑_r c'_r C_r P₀^{(r)}(X_r)` is `GD B_n H_n` with
`B_n = θ^{qⁿ NE} (G_n^D)^d θ^{Λ_n} G_n^D` and both `deg B_n`, `H_n` at most
`D(d+1) n qⁿ + O(qⁿ)`. By A4 (`GD.norm_ge`) a nonzero `z_n` has
`‖z_n‖ ≥ ρ^{-κ D(d+1) n qⁿ - O(qⁿ)}`, `κ = [L: k]`. Hence `z_n` cannot be nonzero with
`‖z_n‖ ≤ ρ^{C qⁿ - W* n qⁿ}` for infinitely many `n` once `κ D (d+1) < W*` (`false_of_t11Ω`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

/-- The final inequality, in natural numbers. -/
theorem t11Ω_arith (κ m0 K1 K2 C Ws H δd nQ Q : ℕ) (hκ : 1 ≤ κ) (hQ : 1 ≤ Q)
    (hH : H ≤ m0 * nQ + K1 * Q) (hδ : δd ≤ m0 * nQ + K2 * Q) (hWs : κ * m0 < Ws)
    (hn : ((κ - 1) * K1 + K2 + C + 1) * Q ≤ nQ) :
    H * (κ - 1) + δd + C * Q < Ws * nQ := by
  obtain ⟨κ', rfl⟩ : ∃ κ', κ = κ' + 1 := ⟨κ - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hn ⊢
  have e1 : H * κ' ≤ (m0 * nQ + K1 * Q) * κ' := Nat.mul_le_mul_right _ hH
  have e2 : ((κ' + 1) * m0 + 1) * nQ ≤ Ws * nQ := Nat.mul_le_mul_right _ hWs
  have e3 : (κ' * K1 + K2 + C) * Q + Q ≤ nQ := by rw [← Nat.succ_mul]; exact hn
  calc H * κ' + δd + C * Q ≤ (m0 * nQ + K1 * Q) * κ' + (m0 * nQ + K2 * Q) + C * Q :=
        Nat.add_le_add_right (Nat.add_le_add e1 hδ) _
    _ = (κ' + 1) * m0 * nQ + (κ' * K1 + K2 + C) * Q := by ring
    _ < (κ' + 1) * m0 * nQ + nQ := by omega
    _ = ((κ' + 1) * m0 + 1) * nQ := by ring
    _ ≤ Ws * nQ := e2

/-- `deg B_n ≤ D(d+1) n qⁿ + K₂ qⁿ`, in natural numbers. -/
theorem t11Ω_deg_δ (Q NE d D Gd Λ nQ G1 G2 : ℕ) (hGd : Gd ≤ nQ + G1 * Q) (hΛ : Λ ≤ G2 * Q) :
    Q * NE + d * (D * Gd) + (Λ + D * Gd) ≤
      D * (d + 1) * nQ + (NE + D * d * G1 + G2 + D * G1) * Q := by
  have e1 : d * (D * Gd) ≤ d * (D * (nQ + G1 * Q)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hGd)
  have e2 : D * Gd ≤ D * (nQ + G1 * Q) := Nat.mul_le_mul_left _ hGd
  calc Q * NE + d * (D * Gd) + (Λ + D * Gd)
      ≤ Q * NE + d * (D * (nQ + G1 * Q)) + (G2 * Q + D * (nQ + G1 * Q)) :=
        Nat.add_le_add (Nat.add_le_add_left e1 _) (Nat.add_le_add hΛ e2)
    _ = _ := by ring

/-- `H_n ≤ D(d+1) n qⁿ + K₁ qⁿ`, in natural numbers. -/
theorem t11Ω_deg_H (Q M d D T qd TQc cdeg Happ nQ G1 c' : ℕ) (hHapp : Happ ≤ nQ + (G1 + c') * Q)
    (hQ : 1 ≤ Q) :
    d * (Q * (M * d) + D * Happ + T * qd) + (D * (TQc * Q) + (cdeg * qd + D * Happ)) ≤
      D * (d + 1) * nQ + (d * (M * d + D * (G1 + c') + T * qd) +
        (D * TQc + cdeg * qd + D * (G1 + c'))) * Q := by
  have e1 : D * Happ ≤ D * (nQ + (G1 + c') * Q) := Nat.mul_le_mul_left _ hHapp
  have e2 : T * qd ≤ T * qd * Q := Nat.le_mul_of_pos_right _ hQ
  have e3 : cdeg * qd ≤ cdeg * qd * Q := Nat.le_mul_of_pos_right _ hQ
  calc d * (Q * (M * d) + D * Happ + T * qd) + (D * (TQc * Q) + (cdeg * qd + D * Happ))
      ≤ d * (Q * (M * d) + D * (nQ + (G1 + c') * Q) + T * qd * Q) +
          (D * (TQc * Q) + (cdeg * qd * Q + D * (nQ + (G1 + c') * Q))) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_left e1 _) e2))
          (Nat.add_le_add_left (Nat.add_le_add e3 e1) _)
    _ = _ := by ring

namespace AlgKernelRel

variable (R : AlgKernelRel F) {D T : ℕ}

/-- The degree of the canonical kernel, eventually. -/
theorem eventually_natDegree_Kcan (W r : ℕ) :
    ∀ᶠ n in atTop, (Kcan (F := F) r n W).natDegree = q F ^ n * (W * r) := by
  filter_upwards [eventually_w_Kcan (F := F) W r] with n hn
  have h0 : Kcan (F := F) r n W ≠ 0 := by
    intro h; rw [h, map_zero, map_zero] at hn; exact WithZero.exp_ne_zero hn.symm
  rw [w_polynomial h0, WithZero.exp_inj] at hn
  exact_mod_cast hn

/-- **The arithmetic contradiction** at algebraic arguments. -/
theorem false_of_t11Ω (P₀ : MvPolynomial (Fin R.t) (A F)) {g Ws cdeg : ℕ}
    (y₀ : R.T11Row (KernelRel.lowWts F D g Ws) D T) (hPdeg : P₀.totalDegree ≤ D)
    (hcdeg : ∀ m, (P₀.coeff m).natDegree ≤ cdeg) (hrel : R.evalTw 0 R.x P₀ = 0)
    (hbig : Module.finrank (k F) R.L * (D * (R.t11Dim (KernelRel.lowWts F D g Ws) D T + 1)) < Ws)
    (C : ℕ)
    (hfreq : ∃ᶠ n in atTop, R.t11Aux P₀ g Ws y₀ n ≠ 0 ∧
      ‖R.t11Aux P₀ g Ws y₀ n‖ ≤ rho F ^ (((C * q F ^ n : ℕ) : ℤ) - ((Ws * (n * q F ^ n) : ℕ) : ℤ))) :
    False := by
  classical
  have := R.finL
  set d := R.t11Dim (KernelRel.lowWts F D g Ws) D T
  set κ := Module.finrank (k F) R.L
  have hκ : 1 ≤ κ := Module.finrank_pos
  set M := D * q F ^ g
  set NE := BlockSystem.normExp (R.t11Block (KernelRel.lowWts F D g Ws) D T) (KernelRel.card_t11Row y₀) id
  set G1 := (d + 1) * (coeffBound R.Q * q F ^ d + 2 * R.Q.natDegree)
  set G2 := D * R.Q.natDegree * (g * q F ^ g)
  set c' := R.cN * q F ^ d + R.tN + R.cα
  set TQc := g * R.Q.natDegree * q F ^ g + g * coeffBound R.Q * q F ^ d
  -- the constants of `H_n ≤ D(d+1) n qⁿ + K1 qⁿ` and `deg B_n ≤ D(d+1) n qⁿ + K2 qⁿ`
  set K1 := d * (M * d + D * (G1 + c') + T * q F ^ d) + (D * TQc + cdeg * q F ^ d + D * (G1 + c'))
  set K2 := NE + D * d * G1 + G2 + D * G1
  set K := (κ - 1) * K1 + K2 + C + 1
  -- eventual degree of the kernels
  have hKev : ∀ᶠ n in atTop, ∀ W : Fin (M + 1), ∀ r : Fin (d + 1),
      (Kcan (F := F) r.val n W.val).natDegree = q F ^ n * (W.val * r.val) :=
    Filter.eventually_all.mpr fun W => Filter.eventually_all.mpr fun r =>
      eventually_natDegree_Kcan W.val r.val
  obtain ⟨n, ⟨hz, hw⟩, hn⟩ := (hfreq.and_eventually
    ((eventually_ge_atTop (max (R.h₀ + d) K)).and hKev)).exists
  obtain ⟨hnK0, hK⟩ := hn
  have hnd : d ≤ n := by have := le_of_max_le_left hnK0; omega
  have hnK : K ≤ n := le_of_max_le_right hnK0
  set Q := q F ^ n
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ Fintype.card_pos
  set G := Gden R.Q R.h₀ d n
  have hG0 : G ≠ 0 := Gden_ne_zero R.hQ d n
  have hGd : G.natDegree ≤ n * Q + G1 * Q := (natDegree_Gden_le R.Q R.h₀ d n hnd).trans
    (le_of_eq (by simp only [G1, Q]))
  set Happ := R.Happ d n
  have hHapp : Happ ≤ n * Q + (G1 + c') * Q := by
    calc Happ = G.natDegree + c' * Q := rfl
      _ ≤ (n * Q + G1 * Q) + c' * Q := Nat.add_le_add_right hGd _
      _ = n * Q + (G1 + c') * Q := by ring
  -- heights of the entries
  set Hent := Q * (M * d) + D * Happ + T * q F ^ d
  have hent : ∀ (y : R.T11Row (KernelRel.lowWts F D g Ws) D T) (r : Fin (d + 1)),
      GD R.L (G ^ D) Hent (R.t11Entry n y r.val) := by
    intro y r
    have hW : y.1.1 ≤ M := le_of_mem_wts (Finset.mem_filter.mp y.1.2).1
    have hr : r.val ≤ d := Nat.lt_succ_iff.mp r.isLt
    have hKd : (Kcan (F := F) r.val n y.1.1).natDegree ≤ Q * (M * d) := by
      rw [hK ⟨y.1.1, Nat.lt_succ_of_le hW⟩ r]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hW hr)
    exact R.GD_t11Entry hr (hr.trans hnd) y hKd
  -- the cofactors
  have hcof : ∀ r : Fin (d + 1), GD R.L (X ^ (Q * NE) * (G ^ D) ^ d) (d * Hent)
      (R.t11Cof y₀ n r) := fun r =>
    BlockSystem.GD_coeffVecΩ (R.t11Block (KernelRel.lowWts F D g Ws) D T) (KernelRel.card_t11Row y₀) id _ y₀ n
      (fun x _ r => hent x r) r
  -- the column pieces
  have hTQ : ∀ r : Fin (d + 1), (twEval r.val (Qtot R.Q n g)).natDegree ≤ TQc * Q := by
    intro r
    have hr : r.val ≤ d := Nat.lt_succ_iff.mp r.isLt
    refine (natDegree_twEval_le r.val (natDegree_Qtot_le R.Q n g) (coeffDegLE_Qtot R.Q n g)).trans ?_
    have h1 : g * coeffBound R.Q * q F ^ r.val ≤ g * coeffBound R.Q * q F ^ d * Q :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos hr)).trans
        (Nat.le_mul_of_pos_right _ hQ1)
    calc g * R.Q.natDegree * q F ^ g * q F ^ n + g * coeffBound R.Q * q F ^ r.val
        ≤ g * R.Q.natDegree * q F ^ g * Q + g * coeffBound R.Q * q F ^ d * Q :=
          Nat.add_le_add_left h1 _
      _ = TQc * Q := by simp only [TQc]; ring
  have hcol : ∀ r : Fin (d + 1), GD R.L (X ^ R.lam D g n) (D * (TQc * Q))
      (R.colMul D g n r.val) := fun r => R.GD_colMul g n r.val (hTQ r)
  have hpv : ∀ r : Fin (d + 1), GD R.L (G ^ D) (cdeg * q F ^ d + D * Happ)
      (R.pval r.val n P₀) := fun r =>
    R.GD_pval (Nat.lt_succ_iff.mp r.isLt) ((Nat.lt_succ_iff.mp r.isLt).trans hnd) P₀ hPdeg hcdeg
  -- `z_n` is `GD B_n H_n`
  set δ := X ^ (Q * NE) * (G ^ D) ^ d * (X ^ R.lam D g n * G ^ D)
  set H := d * Hent + (D * (TQc * Q) + (cdeg * q F ^ d + D * Happ))
  have hzGD : GD R.L δ H (R.t11Aux P₀ g Ws y₀ n) := by
    rw [R.t11Aux_eq_neg P₀ y₀ hrel]
    apply GD.neg
    apply GD.sum
    intro r _
    exact (hcof r).mul ((hcol r).mul (hpv r))
  have hδ0 : δ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (pow_ne_zero _ hG0)))
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hG0))
  have hge := hzGD.norm_ge hδ0 hz
  have hle := hge.trans hw
  rw [zpow_le_zpow_iff_right₀ one_lt_rho] at hle
  -- the degree bounds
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
  have hδdeg : δ.natDegree ≤ D * (d + 1) * (n * Q) + K2 * Q := by
    simp only [δ]
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (pow_ne_zero _ hG0)))
        (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hG0)),
      natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (pow_ne_zero _ hG0)),
      natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hG0),
      natDegree_X_pow, natDegree_X_pow, natDegree_pow, natDegree_pow]
    exact t11Ω_deg_δ Q NE d D G.natDegree (R.lam D g n) (n * Q) G1 G2 hGd hΛ
  have hHdeg : H ≤ D * (d + 1) * (n * Q) + K1 * Q :=
    t11Ω_deg_H Q M d D T (q F ^ d) TQc cdeg Happ (n * Q) G1 c' hHapp hQ1
  -- conclusion
  have hfin := t11Ω_arith κ (D * (d + 1)) K1 K2 C Ws H δ.natDegree (n * Q) Q hκ hQ1 hHdeg hδdeg
    hbig (Nat.mul_le_mul_right _ hnK)
  have hfin' : ((H * (κ - 1) + δ.natDegree + C * Q : ℕ) : ℤ) < ((Ws * (n * Q) : ℕ) : ℤ) := by
    exact_mod_cast hfin
  have : ((H * (κ - 1) + δ.natDegree : ℕ) : ℤ) = ((H * (κ - 1) + δ.natDegree : ℕ) : ℤ) := rfl
  push_cast at hle hfin' ⊢
  rw [mul_comm (H : ℤ)] at hfin'
  linarith

end AlgKernelRel

end

end Carlitz
