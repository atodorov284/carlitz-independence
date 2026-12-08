module

public import CarlitzIndependence.Algebraic.AlgT11Coef

@[expose] public section

/-! # The Theorem 1 engine at algebraic arguments

Port of `Kernels/T11Engine` to arguments `α_i` in a finite extension `L/k` (`κ = [L: k]`). The
hypotheses are those of the `α = 1` engine, with the size condition `κ D (d+1) < W*` (`hbig`);
the analytic inputs (`hXb`, `hEarly`, `hLate`) are supplied by A5.4–A5.5 in the wrapper.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

namespace AlgKernelRel

variable {D T : ℕ}

/-- **The Theorem 1 engine at algebraic arguments.** -/
theorem false_of_engine_T11Ω (R : AlgKernelRel F) (P₀ : MvPolynomial (Fin R.t) (A F))
    {g Ws cdeg cbN : ℕ} {a₀ : R.LowMono D}
    (hrel : R.evalTw 0 R.x P₀ = 0) (hPdeg : P₀.totalDegree ≤ D)
    (hcdeg : ∀ m, (P₀.coeff m).natDegree ≤ cdeg) (hcbN : ∀ i, coeffBound (R.N i) ≤ cbN)
    (hT : expDeg F D g cdeg cbN (coeffBound R.Q) ≤ T)
    (hWs : Ws ∈ wts F D g) (hWsq : Ws < q F ^ (g + 1))
    (hbig : Module.finrank (k F) R.L *
      (D * (R.t11Dim (KernelRel.lowWts F D g Ws) D T + 1)) < Ws)
    (hmon : LinearIndependent F (fun y : R.LowMono D × Fin (T + 1) =>
      R.mono D y.1 R.x * thetaPow (y.2 : ℕ)))
    (hsurv : ∃ᶠ n in atTop, R.t11G P₀ n g 0 a₀ Ws ≠ 0)
    (hQ0 : ∀ᶠ n in atTop, QtwΩ (Qtot R.Q n g) 0 ≠ 0)
    (hCm : ∀ r, ∃ C : ℤ, ∀ᶠ n in atTop, ‖R.colMul D g n r‖ ≤ rho F ^ C)
    {Y : ℤ} (hY : 0 ≤ Y)
    (hXb : ∀ᶠ n in atTop, ∀ r ≤ R.t11Dim (KernelRel.lowWts F D g Ws) D T, ∀ i,
      ‖R.approx r n i‖ ≤ rho F ^ Y ∧ ‖R.x i ^ (q F ^ r)‖ ≤ rho F ^ Y)
    {c₀ : ℕ}
    (hEarly : ∀ᶠ n in atTop, ∀ r ≤ R.t11Dim (KernelRel.lowWts F D g Ws) D T, ∀ i,
      ‖R.early n g r i‖ ≤ rho F ^ (-(((n + 1 - c₀) * q F ^ (n + 1) : ℕ) : ℤ)))
    (hLate : ∀ᶠ n in atTop, ∀ r ≤ R.t11Dim (KernelRel.lowWts F D g Ws) D T, ∀ i,
      ‖R.late n g r i‖ ≤ rho F ^ (-(((n + g + 1 - c₀) * q F ^ (n + g + 1) : ℕ) : ℤ))) :
    False := by
  classical
  have := R.finL
  set κ := Module.finrank (k F) R.L
  set d := R.t11Dim (KernelRel.lowWts F D g Ws) D T with hd
  set M := D * q F ^ g
  -- Lemma 3.2, uniformly, and the expansion data for each `n`
  obtain ⟨cU, hU⟩ := R.exists_uniform_expansionΩ P₀ g d hPdeg hcdeg hcbN
  have hdat : ∀ n, ∃ (Φ : R.LowMono D → ℕ → Polynomial (Ω F)) (bd : R.LowMono D → ℕ → A F),
      R.h₀ + d ≤ n → ∀ a W, W ≤ M → bd a W ≠ 0 ∧ (bd a W).natDegree ≤ cU * q F ^ n ∧
        (Φ a W).natDegree ≤ T ∧ (∀ i, Good R.L (cU * q F ^ n) ((Φ a W).coeff i)) ∧
        ∀ r ≤ d, QtwΩ (Qtot R.Q n g) r ^ D * R.t11G P₀ n g r a W =
          algebraMap (A F) (Ω F) (Kcan r n W) *
            (twEvalΩ r (Φ a W) / algebraMap (A F) (Ω F) (bd a W)) := by
    intro n
    by_cases hn : R.h₀ + d ≤ n
    · obtain ⟨Φ, bd, h⟩ := R.exists_t11Data P₀ (n := n) (g := g) (d := d) (T₃ := T)
        (H := cU * q F ^ n) (M := M) (fun a => (hU n hn a).mono hT le_rfl le_rfl)
      exact ⟨Φ, bd, fun _ => h⟩
    · exact ⟨fun _ _ => 0, fun _ _ => 0, fun h => absurd h hn⟩
  choose Φ bd hΦ using hdat
  have hWsM : Ws ≤ M := le_of_mem_wts hWs
  -- a surviving index `μ₀` along a subsequence
  have hfreqμ : ∃ᶠ n in atTop, ∃ μ : Fin (T + 1), (Φ n a₀ Ws).coeff μ ≠ 0 := by
    refine (hsurv.and_eventually (hQ0.and (eventually_ge_atTop (R.h₀ + d)))).mono ?_
    rintro n ⟨hG, hQ, hn⟩
    obtain ⟨-, -, hdeg, -, hrel'⟩ := hΦ n hn a₀ Ws hWsM
    exact exists_coeff_ne_zero_of_t11G hdeg (hrel' 0 (Nat.zero_le _)) hG hQ
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : Fin (T + 1), ∃ᶠ n in atTop, (Φ n a₀ Ws).coeff μ₀ ≠ 0 := by
    by_contra hcon
    have hall : ∀ᶠ n in atTop, ∀ μ : Fin (T + 1), (Φ n a₀ Ws).coeff μ = 0 :=
      Filter.eventually_all.mpr fun μ => by
        have := not_exists.mp hcon μ
        rw [Filter.not_frequently] at this
        exact this.mono fun n hn => not_not.mp hn
    exact hfreqμ (hall.mono fun n hn ⟨μ, hμ⟩ => hμ (hn μ))
  have hWsΓ : Ws ∈ KernelRel.lowWts F D g Ws := by simp [KernelRel.lowWts, hWs]
  let y₀ : R.T11Row (KernelRel.lowWts F D g Ws) D T := (⟨Ws, hWsΓ⟩, a₀, μ₀)
  -- Lemma 3.1 for the matrix (4.4)
  obtain ⟨⟨c, hc, hlim⟩, hcofb⟩ := R.t11_cancellationΩ y₀ hmon
  obtain ⟨Cc, hCc⟩ := exists_eventually_norm_le_all (F := F) hcofb
  obtain ⟨Cm, hCm'⟩ := exists_eventually_norm_le_all (F := F)
    (f := fun (r : Fin (d + 1)) n => R.colMul D g n r.val) (fun r => hCm r.val)
  obtain ⟨lcL, hlcL, hlcU⟩ := exists_rho_zpow_bracket (F := F) (norm_pos_iff.mpr hc)
  set lcU := lcL + 1
  have hpair := eventually_norm_eq_of_tendsto hc hlim
  have hKs : ∀ᶠ n in atTop, ∀ W : Fin (M + 1), ∀ r : Fin (d + 1),
      ‖algebraMap (A F) (Ω F) (Kcan (F := F) r.val n W.val)‖ =
        rho F ^ ((q F ^ n * (W.val * r.val) : ℕ) : ℤ) :=
    Filter.eventually_all.mpr fun W => Filter.eventually_all.mpr fun r =>
      (eventually_w_Kcan (F := F) W.val r.val).mono fun n hn => by
        rw [algebraMap_AΩ]; exact norm_eq_rho_zpow_of_w_eq hn
  -- the constants
  set G2 : ℕ := D * R.Q.natDegree * (g * q F ^ g)
  set K1 : ℕ := M * d + cU + T * q F ^ d
  set E0 : ℤ := ((cdeg * q F ^ d : ℕ) : ℤ) + ((R.t + 1) * D : ℕ) * Y
  set Kc : ℤ := Cc + |Cm| + E0 + (D : ℤ) * Y + |lcL|
  set N0 : ℕ := Kc.toNat + K1 + c₀ * (Ws + 1) + G2 + cU * κ + 1
  have hmain : ∃ᶠ n in atTop, R.t11Aux P₀ g Ws y₀ n ≠ 0 ∧
      ‖R.t11Aux P₀ g Ws y₀ n‖ ≤
        rho F ^ ((((cU + lcU.toNat + lcU.natAbs) * q F ^ n : ℕ) : ℤ) -
          ((Ws * (n * q F ^ n) : ℕ) : ℤ)) := by
    refine (hμ₀.and_eventually ((eventually_ge_atTop (max (R.h₀ + d) (max c₀ N0))).and
      (hCc.and (hCm'.and (hpair.and (hKs.and (hXb.and (hEarly.and hLate)))))))).mono ?_
    rintro n ⟨hμ, hn, hnCc, hnCm, hnp, hnK, hnX, hnE, hnL⟩
    have hn0 : R.h₀ + d ≤ n := le_of_max_le_left hn
    have hnc : c₀ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
    have hnN : N0 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
    set Qn := q F ^ n
    have hQ1 : 1 ≤ Qn := Nat.one_le_pow _ _ Fintype.card_pos
    obtain ⟨hb0, hbd0, hdeg0, hH0, -⟩ := hΦ n hn0 a₀ Ws hWsM
    -- the decomposition
    have hdec := R.t11Aux_eq P₀ g Ws n y₀ hPdeg (Φ n) (bd n)
      (fun a W hW => (hΦ n hn0 a W ((le_of_mem_wts (Finset.mem_filter.mp hW).1))).2.2.1)
      (fun a W hW r hr => (hΦ n hn0 a W ((le_of_mem_wts (Finset.mem_filter.mp hW).1))).2.2.2.2 r hr)
    -- the surviving coefficient
    have hκl : rho F ^ (-((R.lam D g n + Ws * (n * Qn) + cU * Qn * κ : ℕ) : ℤ)) ≤
        ‖R.t11Coef g n (Φ n) (bd n) y₀‖ :=
      R.norm_t11Coef_ge g n (Φ n) (bd n) y₀ hb0 hbd0 hH0 hμ
    have hκu : ‖R.t11Coef g n (Φ n) (bd n) y₀‖ ≤
        rho F ^ (((cU * Qn : ℕ) : ℤ) - ((Ws * (n * Qn) : ℕ) : ℤ)) :=
      R.norm_t11Coef_le g n (Φ n) (bd n) y₀ hb0 hH0
    -- the remainder
    set Rr : ℤ := Kc - |lcL| + (((K1 + c₀ * (Ws + 1)) * Qn : ℕ) : ℤ) - (((Ws + 1) * (n * Qn) : ℕ) : ℤ)
    have hrest : ‖∑ r : Fin (d + 1), R.t11Cof y₀ n r *
        (R.t11EarlyHigh P₀ D g Ws n r.val + R.colMul D g n r.val * R.dLate g n r.val P₀)‖ ≤
          rho F ^ Rr := by
      apply norm_sum_le_rho_zpow
      intro r _
      have hr : r.val ≤ d := Nat.lt_succ_iff.mp r.isLt
      -- early-high
      have hG : ∀ a : R.LowMono D, ∀ W ∈ (wts F D g).filter (fun W => ¬ W ≤ Ws),
          ‖R.colMul D g n r.val * R.t11G P₀ n g r.val a W‖ ≤ rho F ^ (((K1 * Qn : ℕ) : ℤ)) := by
        intro a W hW
        have hWM : W ≤ M := le_of_mem_wts (Finset.mem_filter.mp hW).1
        obtain ⟨hb, -, hdeg, hH, hexp⟩ := hΦ n hn0 a W hWM
        refine (R.norm_colMul_t11G_le P₀ hb hdeg hH (hexp r.val hr)
          (le_of_eq (hnK ⟨W, Nat.lt_succ_of_le hWM⟩ r))).trans ?_
        apply rho_zpow_le_rho_zpow
        have h1 : Qn * (W * r.val) ≤ M * d * Qn := by
          calc Qn * (W * r.val) ≤ Qn * (M * d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hWM hr)
            _ = M * d * Qn := by ring
        have h2 : T * q F ^ r.val ≤ T * q F ^ d * Qn :=
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos hr)).trans
            (Nat.le_mul_of_pos_right _ hQ1)
        have h3 : (K1 * Qn : ℕ) = M * d * Qn + cU * Qn + T * q F ^ d * Qn := by
          simp only [K1]; ring
        have : Qn * (W * r.val) + (cU * Qn + T * q F ^ r.val) ≤ K1 * Qn := by
          rw [h3]; omega
        exact_mod_cast this
      have hXm : ∀ a : R.LowMono D, ‖R.mono D a (R.approx r.val n)‖ ≤ rho F ^ ((D : ℤ) * Y) :=
        fun a => R.norm_mono_le a hY fun i => (hnX r.val hr i).1
      have hEH := R.norm_t11EarlyHigh_le P₀ hG hXm
      -- late
      have hδ : (-(((n + 1 - c₀) * q F ^ (n + 1) : ℕ) : ℤ)) ≤ Y := by
        have : (0 : ℤ) ≤ (((n + 1 - c₀) * q F ^ (n + 1) : ℕ) : ℤ) := by positivity
        linarith
      have hDL := R.norm_dLate_le (d := d) P₀ hr hPdeg hcdeg hY hδ
        (fun i => (hnX r.val hr i).2) (fun i => (hnX r.val hr i).1) (hnE r.val hr) (hnL r.val hr)
      have hLt : ‖R.colMul D g n r.val * R.dLate g n r.val P₀‖ ≤
          rho F ^ (Cm + (E0 + -(((n + g + 1 - c₀) * q F ^ (n + g + 1) : ℕ) : ℤ))) := by
        rw [norm_mul, zpow_add₀ rho_pos.ne']
        exact mul_le_mul (hnCm r) (by simpa [E0, add_assoc] using hDL) (norm_nonneg _)
          (rho_zpow_pos _).le
      -- both pieces are at most `ρ^{Rr - Cc}`
      have hq1 : (Ws + 1) * Qn ≤ q F ^ (n + g + 1) := by
        rw [show n + g + 1 = (g + 1) + n by ring, pow_add]
        exact Nat.mul_le_mul_right _ hWsq
      have hlate_le : (Ws + 1) * (n * Qn) ≤
          (n + g + 1 - c₀) * q F ^ (n + g + 1) + c₀ * (Ws + 1) * Qn := by
        have e1 : (Ws + 1) * (n * Qn) = (n - c₀) * ((Ws + 1) * Qn) + c₀ * (Ws + 1) * Qn := by
          rw [show (Ws + 1) * (n * Qn) = n * ((Ws + 1) * Qn) by ring]
          rw [show c₀ * (Ws + 1) * Qn = c₀ * ((Ws + 1) * Qn) by ring, ← Nat.add_mul,
            Nat.sub_add_cancel hnc]
        rw [e1]
        exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) hq1) _
      have hE0 : (0 : ℤ) ≤ E0 :=
        add_nonneg (by positivity) (mul_nonneg (by positivity) hY)
      have hlate' := (Nat.cast_le (α := ℤ)).mpr hlate_le
      push_cast at hlate'
      have hsum : ‖R.t11EarlyHigh P₀ D g Ws n r.val + R.colMul D g n r.val * R.dLate g n r.val P₀‖ ≤
          rho F ^ (Rr - Cc) := by
        refine (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (hEH.trans (rho_zpow_le_rho_zpow ?_)) (hLt.trans (rho_zpow_le_rho_zpow ?_)))
        · simp only [Rr, Kc]
          push_cast
          have h0 : (0 : ℤ) ≤ (c₀ : ℤ) * ((Ws : ℤ) + 1) * Qn := by positivity
          have e : ((q F : ℕ) : ℤ) ^ n = ((Qn : ℕ) : ℤ) := by simp [Qn]
          simp only [e]
          linarith [abs_nonneg Cm, hE0]
        · simp only [Rr, Kc]
          push_cast
          have h0 : (0 : ℤ) ≤ (D : ℤ) * Y := mul_nonneg (by positivity) hY
          have h1 : (0 : ℤ) ≤ (K1 : ℤ) * Qn := by positivity
          linarith [le_abs_self Cm]
      rw [norm_mul, show Rr = Cc + (Rr - Cc) by ring, zpow_add₀ rho_pos.ne']
      exact mul_le_mul (hnCc r) hsum (norm_nonneg _) (rho_zpow_pos _).le
    -- domination
    have hlam : R.lam D g n ≤ G2 * Qn := by
      have hsum : ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j) ≤ g * q F ^ g * q F ^ n := by
        calc ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j) ≤ ∑ _j ∈ Finset.Icc 1 g, q F ^ (n + g) :=
              Finset.sum_le_sum fun j hj => Nat.pow_le_pow_right Fintype.card_pos
                (by have := (Finset.mem_Icc.mp hj).2; omega)
          _ = g * q F ^ g * q F ^ n := by
              rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, pow_add, Nat.add_sub_cancel]
              ring
      calc R.lam D g n ≤ D * R.Q.natDegree * (g * q F ^ g * q F ^ n) := by
            unfold KernelRel.lam; exact Nat.mul_le_mul_left _ hsum
        _ = G2 * Qn := by simp only [G2, Qn]; ring
    have hpl : rho F ^ lcL ≤ ‖∑ r : Fin (d + 1), R.t11Entry n y₀ r.val * R.t11Cof y₀ n r‖ := by
      rw [hnp]; exact hlcL
    have hpu : ‖∑ r : Fin (d + 1), R.t11Entry n y₀ r.val * R.t11Cof y₀ n r‖ ≤ rho F ^ lcU := by
      rw [hnp]; exact hlcU
    have hdom := norm_dominant (κ := R.t11Coef g n (Φ n) (bd n) y₀)
      (p := ∑ r : Fin (d + 1), R.t11Entry n y₀ r.val * R.t11Cof y₀ n r)
      (A := ((R.lam D g n + Ws * (n * Qn) + cU * Qn * κ : ℕ) : ℤ)) hpl hpu hκl hκu hrest (by
        have hlam' : ((R.lam D g n : ℕ) : ℤ) ≤ (G2 : ℤ) * Qn := by exact_mod_cast hlam
        have hN' : ((N0 : ℕ) : ℤ) ≤ n := by exact_mod_cast hnN
        have hQ1' : (1 : ℤ) ≤ Qn := by exact_mod_cast hQ1
        simp only [N0] at hN'
        push_cast at hN'
        have := t11_arith_dom Kc lcL (R.lam D g n) K1 c₀ Ws G2 (cU * κ) n Qn hQ1' hlam' hN'
        simp only [Rr]
        push_cast
        linarith)
    rw [hdec]
    refine ⟨hdom.1, hdom.2.trans (rho_zpow_le_rho_zpow ?_)⟩
    have hQ1' : (1 : ℤ) ≤ Qn := by exact_mod_cast hQ1
    have := t11_arith_final lcU cU Ws n Qn hQ1'
    push_cast at this ⊢
    linarith
  exact R.false_of_t11Ω P₀ y₀ hPdeg hcdeg hrel hbig (cU + lcU.toNat + lcU.natAbs) hmain

end AlgKernelRel

end

end Carlitz
