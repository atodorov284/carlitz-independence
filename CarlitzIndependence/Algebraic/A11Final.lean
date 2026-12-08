module

public import CarlitzIndependence.Algebraic.A11Denom
public import CarlitzIndependence.Algebraic.AlgT11Final

@[expose] public section

/-! # The arithmetic contradiction with `η`-kernels and relations over `B`

Port of `AlgT11Final.false_of_t11Ω`: under `P₀^{φ_0}(x) = 0`, `z_n` is `GD B_n H_n` with
`deg B_n, H_n ≤ D(d+1) n qⁿ + O(qⁿ)`, so it cannot be nonzero and `≤ ρ^{C qⁿ - W* n qⁿ}`
infinitely often once `κ D (d+1) < W*` (`false_of_auxη`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

namespace AlgKernelRelη

variable (R : AlgKernelRelη F) {Rc : Type*} [CommRing Rc] (ιB : Rc →+* Ω F) {D T : ℕ}

/-- **The arithmetic contradiction** with `η`-kernels and relations over `B`. -/
theorem false_of_auxη (P₀ : MvPolynomial (Fin R.t) Rc) {g Ws Hc : ℕ}
    (y₀ : R.Row (KernelRel.lowWts F D g Ws) D T) (hPdeg : P₀.totalDegree ≤ D)
    (hc : ∀ m, Good R.L Hc (ιB (P₀.coeff m))) (hrel : R.evalTwη ιB 0 R.x P₀ = 0)
    (hbig : Module.finrank (k F) R.L * (D * (R.dim (KernelRel.lowWts F D g Ws) D T + 1)) < Ws)
    (C : ℕ)
    (hfreq : ∃ᶠ n in atTop, R.auxη ιB P₀ g Ws y₀ n ≠ 0 ∧
      ‖R.auxη ιB P₀ g Ws y₀ n‖ ≤ rho F ^ (((C * q F ^ n : ℕ) : ℤ) - ((Ws * (n * q F ^ n) : ℕ) : ℤ))) :
    False := by
  classical
  have := R.finL
  set d := R.dim (KernelRel.lowWts F D g Ws) D T
  set κ := Module.finrank (k F) R.L
  have hκ : 1 ≤ κ := Module.finrank_pos
  set M := D * q F ^ g
  set NE := BlockSystem.normExp (R.block (KernelRel.lowWts F D g Ws) D T) (card_row y₀) id
  set G1 := (d + 1) * (coeffBound R.Q * q F ^ d + 2 * R.Q.natDegree)
  set G2 := D * R.Q.natDegree * (g * q F ^ g)
  set c' := R.aux.cN * q F ^ d + R.aux.tN + R.aux.cα + R.E.Hη * q F ^ d
  set TQc := g * R.Q.natDegree * q F ^ g + g * coeffBound R.Q * q F ^ d
  -- the constants of `H_n ≤ D(d+1) n qⁿ + K1 qⁿ` and `deg B_n ≤ D(d+1) n qⁿ + K2 qⁿ`
  set K1 := d * (M * d + D * (G1 + c') + (T + R.E.Hη) * q F ^ d) + (D * TQc + Hc * q F ^ d + D * (G1 + c'))
  set K2 := NE + D * d * G1 + G2 + D * G1
  set K := (κ - 1) * K1 + K2 + C + 1
  -- eventual degree of the kernels
  have hKev : ∀ᶠ n in atTop, ∀ W : Fin (M + 1), ∀ r : Fin (d + 1),
      (Kcan (F := F) r.val n W.val).natDegree = q F ^ n * (W.val * r.val) :=
    Filter.eventually_all.mpr fun W => Filter.eventually_all.mpr fun r =>
      AlgKernelRel.eventually_natDegree_Kcan W.val r.val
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
  set Happ := R.Happη d n
  have hHapp : Happ ≤ n * Q + (G1 + c') * Q := by
    have hηQ : R.E.Hη * q F ^ d ≤ R.E.Hη * q F ^ d * Q := Nat.le_mul_of_pos_right _ hQ1
    have hAQ : R.aux.Q = R.Q := rfl
    calc Happ = G.natDegree + (R.aux.cN * q F ^ d + R.aux.tN + R.aux.cα) * Q +
          R.E.Hη * q F ^ d := rfl
      _ ≤ (n * Q + G1 * Q) + (R.aux.cN * q F ^ d + R.aux.tN + R.aux.cα) * Q +
          R.E.Hη * q F ^ d * Q := Nat.add_le_add (Nat.add_le_add_right hGd _) hηQ
      _ = n * Q + (G1 + c') * Q := by simp only [c']; ring
  -- heights of the entries
  set Hent := Q * (M * d) + D * Happ + (T + R.E.Hη) * q F ^ d
  have hent : ∀ (y : R.Row (KernelRel.lowWts F D g Ws) D T) (r : Fin (d + 1)),
      GD R.L (G ^ D) Hent (R.tEntry n y r.val) := by
    intro y r
    have hW : y.1.1.1 ≤ M := le_of_mem_wts (Finset.mem_filter.mp y.1.1.2).1
    have hr : r.val ≤ d := Nat.lt_succ_iff.mp r.isLt
    have hKd : (Kcan (F := F) r.val n y.1.1.1).natDegree ≤ Q * (M * d) := by
      rw [hK ⟨y.1.1.1, Nat.lt_succ_of_le hW⟩ r]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hW hr)
    have := R.GD_tEntryη hr (hr.trans hnd) y hKd
    refine this.mono (le_of_eq ?_)
    simp only [Hent]; ring
  -- the cofactors
  have hcof : ∀ r : Fin (d + 1), GD R.L (X ^ (Q * NE) * (G ^ D) ^ d) (d * Hent)
      (R.tCof y₀ n r) := fun r =>
    BlockSystem.GD_coeffVecΩ (R.block (KernelRel.lowWts F D g Ws) D T) (card_row y₀) id _ y₀ n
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
  have hcol : ∀ r : Fin (d + 1), GD R.L (X ^ R.kr.lam D g n) (D * (TQc * Q))
      (R.colMulη D g n r.val) := fun r => R.GD_colMulη g n r.val (hTQ r)
  have hpv : ∀ r : Fin (d + 1), GD R.L (G ^ D) (Hc * q F ^ d + D * Happ)
      (R.pvalη ιB r.val n P₀) := fun r =>
    R.GD_pvalη ιB (Nat.lt_succ_iff.mp r.isLt) ((Nat.lt_succ_iff.mp r.isLt).trans hnd) P₀ hPdeg hc
  -- `z_n` is `GD B_n H_n`
  set δ := X ^ (Q * NE) * (G ^ D) ^ d * (X ^ R.kr.lam D g n * G ^ D)
  set H := d * Hent + (D * (TQc * Q) + (Hc * q F ^ d + D * Happ))
  have hzGD : GD R.L δ H (R.auxη ιB P₀ g Ws y₀ n) := by
    rw [R.auxη_eq_neg ιB P₀ y₀ hrel]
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
  have hΛ : R.kr.lam D g n ≤ G2 * Q := by
    have hsum : ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j) ≤ g * q F ^ g * q F ^ n := by
      calc ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j) ≤ ∑ _j ∈ Finset.Icc 1 g, q F ^ (n + g) :=
            Finset.sum_le_sum fun j hj => Nat.pow_le_pow_right Fintype.card_pos
              (by have := (Finset.mem_Icc.mp hj).2; omega)
        _ = g * q F ^ g * q F ^ n := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, pow_add, Nat.add_sub_cancel]
            ring
    calc R.kr.lam D g n ≤ D * R.Q.natDegree * (g * q F ^ g * q F ^ n) := by
          unfold KernelRel.lam; exact Nat.mul_le_mul_left _ hsum
      _ = G2 * Q := by simp only [G2, Q]; ring
  have hδdeg : δ.natDegree ≤ D * (d + 1) * (n * Q) + K2 * Q := by
    simp only [δ]
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (pow_ne_zero _ hG0)))
        (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hG0)),
      natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (pow_ne_zero _ hG0)),
      natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hG0),
      natDegree_X_pow, natDegree_X_pow, natDegree_pow, natDegree_pow]
    exact t11Ω_deg_δ Q NE d D G.natDegree (R.kr.lam D g n) (n * Q) G1 G2 hGd hΛ
  have hHdeg : H ≤ D * (d + 1) * (n * Q) + K1 * Q :=
    t11Ω_deg_H Q M d D (T + R.E.Hη) (q F ^ d) TQc Hc Happ (n * Q) G1 c' hHapp hQ1
  -- conclusion
  have hfin := t11Ω_arith κ (D * (d + 1)) K1 K2 C Ws H δ.natDegree (n * Q) Q hκ hQ1 hHdeg hδdeg
    hbig (Nat.mul_le_mul_right _ hnK)
  have hfin' : ((H * (κ - 1) + δ.natDegree + C * Q : ℕ) : ℤ) < ((Ws * (n * Q) : ℕ) : ℤ) := by
    exact_mod_cast hfin
  have : ((H * (κ - 1) + δ.natDegree : ℕ) : ℤ) = ((H * (κ - 1) + δ.natDegree : ℕ) : ℤ) := rfl
  push_cast at hle hfin' ⊢
  rw [mul_comm (H : ℤ)] at hfin'
  linarith

end AlgKernelRelη

end

end Carlitz
