module

public import CarlitzIndependence.Algebraic.A11Coef
public import CarlitzIndependence.Algebraic.AlgT11Engine

@[expose] public section

/-! # The Theorem 1 engine with `η`-kernels and relations over `B`

Port of `AlgT11Engine.false_of_engine_T11Ω`: the cancellation matrix has the `η`-columns
`θ^μ η_l` (independence `hmon`), the expansion comes from `exists_uniform_expansionη`, and the
relation coefficients enter through their `η`-coordinates `co` and their Good height `Hc`.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

namespace AlgKernelRelη

variable {D T : ℕ}

/-- ** ⇒ a surviving index `(μ, l)`.** -/
theorem exists_coeff_ne_zero_of_Gη {m : ℕ} {η : Fin m → Ω F} {Qt : Polynomial (A F)}
    {Φ : Fin m → Polynomial (Ω F)} {bd : A F} {G : Ω F} {n W : ℕ}
    (hT : ∀ l, (Φ l).natDegree ≤ T)
    (h : QtwΩ Qt 0 ^ D * G = algebraMap (A F) (Ω F) (Kcan 0 n W) *
      ((∑ l, twEvalΩ 0 (Φ l) * η l ^ (q F ^ 0)) / algebraMap (A F) (Ω F) bd))
    (hG : G ≠ 0) (hQ : QtwΩ Qt 0 ≠ 0) : ∃ μl : Fin (T + 1) × Fin m, (Φ μl.2).coeff μl.1 ≠ 0 := by
  by_contra hall
  push Not at hall
  have hΦ : ∀ l, Φ l = 0 := fun l => by
    by_contra hne
    exact (leadingCoeff_ne_zero.mpr hne) (hall (⟨(Φ l).natDegree, Nat.lt_succ_of_le (hT l)⟩, l))
  have : QtwΩ Qt 0 ^ D * G = 0 := by
    rw [h]
    simp [hΦ, twEvalΩ]
  exact (mul_ne_zero (pow_ne_zero _ hQ) hG) this

/-- **The Theorem 1 engine with `η`-kernels and relations over `B`.** -/
theorem false_of_engineη (R : AlgKernelRelη F) {Rc : Type*} [CommRing Rc] (ιB : Rc →+* Ω F)
    (P₀ : MvPolynomial (Fin R.t) Rc) {g Ws cdeg cbN Hc : ℕ} {a₀ : R.kr.LowMono D}
    (hrel : R.evalTwη ιB 0 R.x P₀ = 0) (hPdeg : P₀.totalDegree ≤ D)
    (co : Rc → Fin R.E.m → A F)
    (hco : ∀ c r, Polynomial.C (ιB c ^ (q F ^ r)) = twCη R.E (co c) r)
    (hcdeg : ∀ (a : R.kr.LowMono D) s l,
      (co ((TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).coeff s) l).natDegree ≤ cdeg)
    (hHc : ∀ m, Good R.L Hc (ιB (P₀.coeff m)))
    (hcbN : ∀ i l, coeffBound (R.Nη i l) ≤ cbN)
    (hT : expDegη F D g cdeg cbN (coeffBound R.Q) R.E.Tc ≤ T)
    (hWs : Ws ∈ wts F D g) (hWsq : Ws < q F ^ (g + 1))
    (hbig : Module.finrank (k F) R.L *
      (D * (R.dim (KernelRel.lowWts F D g Ws) D T + 1)) < Ws)
    (hmon : LinearIndependent F (fun a : R.kr.LowMono D × Fin (T + 1) × Fin R.E.m =>
      R.monoη D a.1 R.x * R.colGen (a.2.1 : ℕ) a.2.2))
    (hsurv : ∃ᶠ n in atTop, R.Gη ιB P₀ n g 0 a₀ Ws ≠ 0)
    (hQ0 : ∀ᶠ n in atTop, QtwΩ (Qtot R.Q n g) 0 ≠ 0)
    (hCm : ∀ r, ∃ C : ℤ, ∀ᶠ n in atTop, ‖R.colMulη D g n r‖ ≤ rho F ^ C)
    {Y : ℤ} (hY : 0 ≤ Y)
    (hXb : ∀ᶠ n in atTop, ∀ r ≤ R.dim (KernelRel.lowWts F D g Ws) D T, ∀ i,
      ‖R.approx r n i‖ ≤ rho F ^ Y ∧ ‖R.x i ^ (q F ^ r)‖ ≤ rho F ^ Y)
    {c₀ : ℕ}
    (hEarly : ∀ᶠ n in atTop, ∀ r ≤ R.dim (KernelRel.lowWts F D g Ws) D T, ∀ i,
      ‖R.early n g r i‖ ≤ rho F ^ (-(((n + 1 - c₀) * q F ^ (n + 1) : ℕ) : ℤ)))
    (hLate : ∀ᶠ n in atTop, ∀ r ≤ R.dim (KernelRel.lowWts F D g Ws) D T, ∀ i,
      ‖R.late n g r i‖ ≤ rho F ^ (-(((n + g + 1 - c₀) * q F ^ (n + g + 1) : ℕ) : ℤ))) :
    False := by
  classical
  have := R.finL
  set κ := Module.finrank (k F) R.L
  set d := R.dim (KernelRel.lowWts F D g Ws) D T with hd
  set M := D * q F ^ g
  -- Lemma 3.2, uniformly, and the expansion data for each `n`
  obtain ⟨cU, hU⟩ := R.exists_uniform_expansionη ιB P₀ g d hPdeg co hco hcdeg hcbN
  have hdat : ∀ n, ∃ (Φ : R.kr.LowMono D → ℕ → Fin R.E.m → Polynomial (Ω F))
      (bd : R.kr.LowMono D → ℕ → A F),
      R.h₀ + d ≤ n → ∀ a W, W ≤ M → bd a W ≠ 0 ∧ (bd a W).natDegree ≤ cU * q F ^ n ∧
        (∀ l, (Φ a W l).natDegree ≤ T) ∧ (∀ l i, Good R.L (cU * q F ^ n) ((Φ a W l).coeff i)) ∧
        ∀ r ≤ d, QtwΩ (Qtot R.Q n g) r ^ D * R.Gη ιB P₀ n g r a W =
          algebraMap (A F) (Ω F) (Kcan r n W) *
            ((∑ l, twEvalΩ r (Φ a W l) * R.E.η l ^ (q F ^ r)) /
              algebraMap (A F) (Ω F) (bd a W)) := by
    intro n
    by_cases hn : R.h₀ + d ≤ n
    · obtain ⟨Φ, bd, h⟩ := R.exists_dataη ιB P₀ (n := n) (g := g) (d := d) (T₃ := T)
        (H := cU * q F ^ n) (M := M) (fun a => (hU n hn a).mono hT le_rfl le_rfl)
      exact ⟨Φ, bd, fun _ => h⟩
    · exact ⟨fun _ _ _ => 0, fun _ _ => 0, fun h => absurd h hn⟩
  choose Φ bd hΦ using hdat
  have hWsM : Ws ≤ M := le_of_mem_wts hWs
  -- a surviving index `μ₀` along a subsequence
  have hfreqμ : ∃ᶠ n in atTop, ∃ μl : Fin (T + 1) × Fin R.E.m,
      (Φ n a₀ Ws μl.2).coeff μl.1 ≠ 0 := by
    refine (hsurv.and_eventually (hQ0.and (eventually_ge_atTop (R.h₀ + d)))).mono ?_
    rintro n ⟨hG, hQ, hn⟩
    obtain ⟨-, -, hdeg, -, hrel'⟩ := hΦ n hn a₀ Ws hWsM
    exact exists_coeff_ne_zero_of_Gη hdeg (hrel' 0 (Nat.zero_le _)) hG hQ
  obtain ⟨⟨μ₀, l₀⟩, hμ₀⟩ : ∃ μl : Fin (T + 1) × Fin R.E.m,
      ∃ᶠ n in atTop, (Φ n a₀ Ws μl.2).coeff μl.1 ≠ 0 := by
    by_contra hcon
    have hall : ∀ᶠ n in atTop, ∀ μl : Fin (T + 1) × Fin R.E.m,
        (Φ n a₀ Ws μl.2).coeff μl.1 = 0 :=
      Filter.eventually_all.mpr fun μl => by
        have := not_exists.mp hcon μl
        rw [Filter.not_frequently] at this
        exact this.mono fun n hn => not_not.mp hn
    exact hfreqμ (hall.mono fun n hn ⟨μl, hμ⟩ => hμ (hn μl))
  have hWsΓ : Ws ∈ KernelRel.lowWts F D g Ws := by simp [KernelRel.lowWts, hWs]
  let y₀ : R.Row (KernelRel.lowWts F D g Ws) D T := ((⟨Ws, hWsΓ⟩, a₀, μ₀), l₀)
  -- Lemma 3.1 for the matrix with `η`-columns
  obtain ⟨⟨c, hc, hlim⟩, hcofb⟩ := R.cancellationη y₀ hmon
  obtain ⟨Cc, hCc⟩ := exists_eventually_norm_le_all (F := F) hcofb
  obtain ⟨Cm, hCm'⟩ := exists_eventually_norm_le_all (F := F)
    (f := fun (r : Fin (d + 1)) n => R.colMulη D g n r.val) (fun r => hCm r.val)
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
  set K1 : ℕ := M * d + cU + (T + R.E.Hη) * q F ^ d
  set E0 : ℤ := ((Hc * q F ^ d : ℕ) : ℤ) + ((R.t + 1) * D : ℕ) * Y
  set Kc : ℤ := Cc + |Cm| + E0 + (D : ℤ) * Y + |lcL|
  set N0 : ℕ := Kc.toNat + K1 + c₀ * (Ws + 1) + G2 + cU * κ + 1
  have hmain : ∃ᶠ n in atTop, R.auxη ιB P₀ g Ws y₀ n ≠ 0 ∧
      ‖R.auxη ιB P₀ g Ws y₀ n‖ ≤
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
    have hdec := R.auxη_eq ιB P₀ g Ws n y₀ hPdeg (Φ n) (bd n)
      (fun a W hW => (hΦ n hn0 a W ((le_of_mem_wts (Finset.mem_filter.mp hW).1))).2.2.1)
      (fun a W hW r hr => (hΦ n hn0 a W ((le_of_mem_wts (Finset.mem_filter.mp hW).1))).2.2.2.2 r hr)
    -- the surviving coefficient
    have hκl : rho F ^ (-((R.kr.lam D g n + Ws * (n * Qn) + cU * Qn * κ : ℕ) : ℤ)) ≤
        ‖R.coefη g n (Φ n) (bd n) y₀‖ :=
      R.norm_coefη_ge g n (Φ n) (bd n) y₀ hb0 hbd0 (hH0 l₀) hμ
    have hκu : ‖R.coefη g n (Φ n) (bd n) y₀‖ ≤
        rho F ^ (((cU * Qn : ℕ) : ℤ) - ((Ws * (n * Qn) : ℕ) : ℤ)) :=
      R.norm_coefη_le g n (Φ n) (bd n) y₀ hb0 (hH0 l₀)
    -- the remainder
    set Rr : ℤ := Kc - |lcL| + (((K1 + c₀ * (Ws + 1)) * Qn : ℕ) : ℤ) - (((Ws + 1) * (n * Qn) : ℕ) : ℤ)
    have hrest : ‖∑ r : Fin (d + 1), R.tCof y₀ n r *
        (R.earlyHighη ιB P₀ D g Ws n r.val + R.colMulη D g n r.val * R.dLateη ιB g n r.val P₀)‖ ≤
          rho F ^ Rr := by
      apply norm_sum_le_rho_zpow
      intro r _
      have hr : r.val ≤ d := Nat.lt_succ_iff.mp r.isLt
      -- early-high
      have hG : ∀ a : R.kr.LowMono D, ∀ W ∈ (wts F D g).filter (fun W => ¬ W ≤ Ws),
          ‖R.colMulη D g n r.val * R.Gη ιB P₀ n g r.val a W‖ ≤ rho F ^ (((K1 * Qn : ℕ) : ℤ)) := by
        intro a W hW
        have hWM : W ≤ M := le_of_mem_wts (Finset.mem_filter.mp hW).1
        obtain ⟨hb, -, hdeg, hH, hexp⟩ := hΦ n hn0 a W hWM
        refine (R.norm_colMul_Gη_le ιB P₀ hb hdeg hH (hexp r.val hr)
          (le_of_eq (hnK ⟨W, Nat.lt_succ_of_le hWM⟩ r))).trans ?_
        apply rho_zpow_le_rho_zpow
        have h1 : Qn * (W * r.val) ≤ M * d * Qn := by
          calc Qn * (W * r.val) ≤ Qn * (M * d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hWM hr)
            _ = M * d * Qn := by ring
        have h2 : (T + R.E.Hη) * q F ^ r.val ≤ (T + R.E.Hη) * q F ^ d * Qn :=
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos hr)).trans
            (Nat.le_mul_of_pos_right _ hQ1)
        have h3 : (K1 * Qn : ℕ) = M * d * Qn + cU * Qn + (T + R.E.Hη) * q F ^ d * Qn := by
          simp only [K1]; ring
        have h4 : cU * Qn + T * q F ^ r.val + R.E.Hη * q F ^ r.val =
            cU * Qn + (T + R.E.Hη) * q F ^ r.val := by ring
        have : Qn * (W * r.val) + (cU * Qn + T * q F ^ r.val + R.E.Hη * q F ^ r.val) ≤
            K1 * Qn := by
          rw [h3, h4]; omega
        exact_mod_cast this
      have hXm : ∀ a : R.kr.LowMono D, ‖R.monoη D a (R.approx r.val n)‖ ≤ rho F ^ ((D : ℤ) * Y) :=
        fun a => R.norm_monoη_le a hY fun i => (hnX r.val hr i).1
      have hEH := R.norm_earlyHighη_le ιB P₀ hG hXm
      -- late
      have hδ : (-(((n + 1 - c₀) * q F ^ (n + 1) : ℕ) : ℤ)) ≤ Y := by
        have : (0 : ℤ) ≤ (((n + 1 - c₀) * q F ^ (n + 1) : ℕ) : ℤ) := by positivity
        linarith
      have hK : ∀ m ∈ P₀.support, ‖φr ιB r.val (P₀.coeff m)‖ ≤
          rho F ^ (((Hc * q F ^ d : ℕ) : ℤ)) := by
        intro m _
        rw [φr_apply, norm_pow]
        have h := (hHc m).norm_le
        rw [zpow_natCast] at h
        calc ‖ιB (P₀.coeff m)‖ ^ q F ^ r.val ≤ (rho F ^ Hc) ^ q F ^ r.val :=
              pow_le_pow_left₀ (norm_nonneg _) h _
          _ ≤ (rho F ^ Hc) ^ q F ^ d := pow_le_pow_right₀
              (one_le_pow₀ (one_lt_rho (F := F)).le) (Nat.pow_le_pow_right Fintype.card_pos hr)
          _ = _ := by rw [← pow_mul, zpow_natCast]
      have hDL := R.norm_dLateη_le ιB P₀ hPdeg hK hY hδ
        (fun i => (hnX r.val hr i).2) (fun i => (hnX r.val hr i).1) (hnE r.val hr) (hnL r.val hr)
      have hLt : ‖R.colMulη D g n r.val * R.dLateη ιB g n r.val P₀‖ ≤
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
      have hsum : ‖R.earlyHighη ιB P₀ D g Ws n r.val + R.colMulη D g n r.val * R.dLateη ιB g n r.val P₀‖ ≤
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
    have hlam : R.kr.lam D g n ≤ G2 * Qn := by
      have hsum : ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j) ≤ g * q F ^ g * q F ^ n := by
        calc ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j) ≤ ∑ _j ∈ Finset.Icc 1 g, q F ^ (n + g) :=
              Finset.sum_le_sum fun j hj => Nat.pow_le_pow_right Fintype.card_pos
                (by have := (Finset.mem_Icc.mp hj).2; omega)
          _ = g * q F ^ g * q F ^ n := by
              rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, pow_add, Nat.add_sub_cancel]
              ring
      calc R.kr.lam D g n ≤ D * R.Q.natDegree * (g * q F ^ g * q F ^ n) := by
            unfold KernelRel.lam; exact Nat.mul_le_mul_left _ hsum
        _ = G2 * Qn := by simp only [G2, Qn]; ring
    have hpl : rho F ^ lcL ≤ ‖∑ r : Fin (d + 1), R.tEntry n y₀ r.val * R.tCof y₀ n r‖ := by
      rw [hnp]; exact hlcL
    have hpu : ‖∑ r : Fin (d + 1), R.tEntry n y₀ r.val * R.tCof y₀ n r‖ ≤ rho F ^ lcU := by
      rw [hnp]; exact hlcU
    have hdom := norm_dominant (κ := R.coefη g n (Φ n) (bd n) y₀)
      (p := ∑ r : Fin (d + 1), R.tEntry n y₀ r.val * R.tCof y₀ n r)
      (A := ((R.kr.lam D g n + Ws * (n * Qn) + cU * Qn * κ : ℕ) : ℤ)) hpl hpu hκl hκu hrest (by
        have hlam' : ((R.kr.lam D g n : ℕ) : ℤ) ≤ (G2 : ℤ) * Qn := by exact_mod_cast hlam
        have hN' : ((N0 : ℕ) : ℤ) ≤ n := by exact_mod_cast hnN
        have hQ1' : (1 : ℤ) ≤ Qn := by exact_mod_cast hQ1
        simp only [N0] at hN'
        push_cast at hN'
        have := t11_arith_dom Kc lcL (R.kr.lam D g n) K1 c₀ Ws G2 (cU * κ) n Qn hQ1' hlam' hN'
        simp only [Rr]
        push_cast
        linarith)
    rw [hdec]
    refine ⟨hdom.1, hdom.2.trans (rho_zpow_le_rho_zpow ?_)⟩
    have hQ1' : (1 : ℤ) ≤ Qn := by exact_mod_cast hQ1
    have := t11_arith_final lcU cU Ws n Qn hQ1'
    push_cast at this ⊢
    linarith
  exact R.false_of_auxη ιB P₀ y₀ hPdeg hHc hrel hbig (cU + lcU.toNat + lcU.natAbs) hmain

end AlgKernelRelη

end

end Carlitz
