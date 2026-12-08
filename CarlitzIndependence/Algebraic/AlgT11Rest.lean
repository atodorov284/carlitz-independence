module

public import CarlitzIndependence.Algebraic.AlgT11Aux
public import CarlitzIndependence.Kernels.T11Rest

@[expose] public section

/-! # Remainder bounds at algebraic arguments

Ports of `Kernels/Lipschitz`, `Kernels/T11Rest` and the late-piece bound of `Kernels/PeriodExp` to
`Ω` with norms `‖·‖ ≤ ρ^C`:

* ultrametric Lipschitz bounds for products, powers and twisted evaluations
  (`norm_prod_sub_prod_le`, `norm_evalTw_sub_le`), giving the late piece (`norm_dLate_le`);
* the size of `C_r G_{r,a,W}` from Lemma 3.2 (`norm_colMul_t11G_le`) and the early terms of
  weight `> W*` (`norm_t11EarlyHigh_le`);
* the expansion data uniformly in `n` (`exists_uniform_expansionΩ`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

omit [Fintype F] in
theorem norm_uΩ : ‖(uΩ : Ω F)‖ = rho F ^ (-1 : ℤ) := by
  rw [uΩ]; exact norm_eq_rho_zpow_of_w_eq (w_u (F := F))

theorem norm_s0Ω (n : ℕ) :
    ‖AlgKernelRel.s0Ω (F := F) n‖ = rho F ^ (-((n * q F ^ n : ℕ) : ℤ)) := by
  have hD := D_ne_zero (Fq := F) Fintype.one_lt_card n
  rw [AlgKernelRel.s0Ω]
  apply norm_eq_rho_zpow_of_w_eq
  rw [map_inv₀, w_polynomial hD, D_natDegree, WithZero.exp_neg]

omit [Fintype F] in
theorem norm_thetaΩ : ‖(thetaΩ : Ω F)‖ = rho F := by
  rw [thetaΩ, norm_algebraMap_A (X_ne_zero), natDegree_X, Nat.cast_one, zpow_one]

omit [Fintype F] in
/-- Products: `‖∏ a - ∏ b‖ ≤ ρ^{|s| Y + δ}`. -/
theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → Ω F) {Y δ : ℤ} (hY : 0 ≤ Y)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ rho F ^ Y) (hb : ∀ i ∈ s, ‖b i‖ ≤ rho F ^ Y)
    (hab : ∀ i ∈ s, ‖a i - b i‖ ≤ rho F ^ δ) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ rho F ^ (s.card * Y + δ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sub_self, norm_zero]; exact (rho_zpow_pos _).le
  | insert j s hj ih =>
    have ha' := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hab' := fun i hi => hab i (Finset.mem_insert_of_mem hi)
    have hbs : ‖∏ i ∈ s, b i‖ ≤ rho F ^ (s.card * Y) := by
      rw [norm_prod]
      calc ∏ i ∈ s, ‖b i‖ ≤ ∏ _i ∈ s, rho F ^ Y :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => hb' i hi
        _ = rho F ^ (s.card * Y) := by
            rw [Finset.prod_const, ← zpow_natCast, ← zpow_mul, mul_comm]
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hsplit : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      refine (mul_le_mul (ha j (Finset.mem_insert_self j s)) (ih ha' hb' hab') (norm_nonneg _)
        (rho_zpow_pos _).le).trans ?_
      rw [← zpow_add₀ rho_pos.ne']
      exact rho_zpow_le_rho_zpow (by push_cast; linarith)
    · rw [norm_mul]
      refine (mul_le_mul (hab j (Finset.mem_insert_self j s)) hbs (norm_nonneg _)
        (rho_zpow_pos _).le).trans ?_
      rw [← zpow_add₀ rho_pos.ne']
      exact rho_zpow_le_rho_zpow (by push_cast; nlinarith)

omit [Fintype F] in
theorem norm_pow_sub_pow_le (a b : Ω F) (k : ℕ) {Y δ : ℤ} (hY : 0 ≤ Y) (ha : ‖a‖ ≤ rho F ^ Y)
    (hb : ‖b‖ ≤ rho F ^ Y) (hab : ‖a - b‖ ≤ rho F ^ δ) :
    ‖a ^ k - b ^ k‖ ≤ rho F ^ (k * Y + δ) := by
  have h := norm_prod_sub_prod_le (Finset.range k) (fun _ => a) (fun _ => b) hY (fun _ _ => ha)
    (fun _ _ => hb) (fun _ _ => hab)
  simpa [Finset.prod_const, Finset.card_range] using h

omit [Fintype F] in
theorem norm_pow_le_rho {a : Ω F} {Y : ℤ} (hY : 0 ≤ Y) (ha : ‖a‖ ≤ rho F ^ Y) {m N : ℕ}
    (hm : m ≤ N) : ‖a ^ m‖ ≤ rho F ^ ((N : ℤ) * Y) := by
  rw [norm_pow]
  calc ‖a‖ ^ m ≤ (rho F ^ Y) ^ m := pow_le_pow_left₀ (norm_nonneg _) ha _
    _ = rho F ^ ((m : ℤ) * Y) := by rw [← zpow_natCast, ← zpow_mul, mul_comm]
    _ ≤ _ := rho_zpow_le_rho_zpow (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hY)

namespace AlgKernelRel

variable (R : AlgKernelRel F) {D T : ℕ}

/-- Twisted coefficients are bounded in every column `r ≤ d`. -/
theorem norm_twHomΩ_le {d r : ℕ} (hr : r ≤ d) {c : A F} {cdeg : ℕ} (hc : c.natDegree ≤ cdeg) :
    ‖twHomΩ r c‖ ≤ rho F ^ ((cdeg * q F ^ d : ℕ) : ℤ) := by
  rw [twHomΩ, RingHom.comp_apply]
  exact norm_le_rho_zpow_of_w_le (KernelRel.w_twHom_le hr hc)

/-- Lipschitz bound for twisted polynomial evaluation over `Ω`. -/
theorem norm_evalTw_sub_le (r : ℕ) (p : MvPolynomial (Fin R.t) (A F)) {N : ℕ}
    (hN : p.totalDegree ≤ N) {K Y δ : ℤ} (hY : 0 ≤ Y)
    (hK : ∀ m ∈ p.support, ‖twHomΩ r (p.coeff m)‖ ≤ rho F ^ K)
    (y z : Fin R.t → Ω F) (hy : ∀ i, ‖y i‖ ≤ rho F ^ Y) (hz : ∀ i, ‖z i‖ ≤ rho F ^ Y)
    (hyz : ∀ i, ‖y i - z i‖ ≤ rho F ^ δ) :
    ‖R.evalTw r y p - R.evalTw r z p‖ ≤ rho F ^ (K + ((R.t + 1) * N : ℕ) * Y + δ) := by
  classical
  rw [evalTw, evalTw, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, ← Finset.sum_sub_distrib]
  apply norm_sum_le_rho_zpow
  intro m hm
  have hmdeg : ∀ i, m i ≤ N := fun i =>
    (Finsupp.le_degree i m).trans ((MvPolynomial.le_totalDegree hm).trans hN)
  rw [← mul_sub, norm_mul]
  have hdiff (i : Fin R.t) : ‖y i ^ m i - z i ^ m i‖ ≤ rho F ^ ((N : ℤ) * Y + δ) :=
    (norm_pow_sub_pow_le (y i) (z i) (m i) hY (hy i) (hz i) (hyz i)).trans
      (rho_zpow_le_rho_zpow (by
        have := mul_le_mul_of_nonneg_right (show ((m i : ℕ) : ℤ) ≤ N by exact_mod_cast hmdeg i) hY
        linarith))
  have hNY : 0 ≤ (N : ℤ) * Y := mul_nonneg (by positivity) hY
  have hprod := norm_prod_sub_prod_le m.support (fun i => y i ^ m i) (fun i => z i ^ m i) hNY
    (fun i _ => norm_pow_le_rho hY (hy i) (hmdeg i))
    (fun i _ => norm_pow_le_rho hY (hz i) (hmdeg i)) (fun i _ => hdiff i)
  have hcard : (m.support.card : ℤ) ≤ R.t := by
    have := Finset.card_le_univ m.support
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  refine (mul_le_mul (hK m hm) hprod (norm_nonneg _) (rho_zpow_pos _).le).trans ?_
  rw [← zpow_add₀ rho_pos.ne']
  apply rho_zpow_le_rho_zpow
  push_cast
  nlinarith

/-- Size of the late piece. -/
theorem norm_dLate_le {d n r N cdeg g : ℕ} (P₀ : MvPolynomial (Fin R.t) (A F)) (hr : r ≤ d)
    (hN : P₀.totalDegree ≤ N) (hcdeg : ∀ m, (P₀.coeff m).natDegree ≤ cdeg) {Y δ δ' : ℤ}
    (hY : 0 ≤ Y) (hδ : δ ≤ Y) (hx : ∀ i, ‖R.x i ^ (q F ^ r)‖ ≤ rho F ^ Y)
    (hX : ∀ i, ‖R.approx r n i‖ ≤ rho F ^ Y) (he : ∀ i, ‖R.early n g r i‖ ≤ rho F ^ δ)
    (hl : ∀ i, ‖R.late n g r i‖ ≤ rho F ^ δ') :
    ‖R.dLate g n r P₀‖ ≤
      rho F ^ (((cdeg * q F ^ d : ℕ) : ℤ) + ((R.t + 1) * N : ℕ) * Y + δ') := by
  have hXe (i : Fin R.t) : ‖R.approx r n i + R.early n g r i‖ ≤ rho F ^ Y :=
    (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hX i) ((he i).trans (rho_zpow_le_rho_zpow hδ)))
  exact R.norm_evalTw_sub_le r P₀ hN hY (fun m _ => norm_twHomΩ_le hr (hcdeg m)) _ _ hx hXe
    (fun i => by
      have : R.x i ^ (q F ^ r) - (R.approx r n i + R.early n g r i) = R.late n g r i := by
        simp only [late]; ring
      rw [this]; exact hl i)

/-- `‖Φ(θ^{q^r})‖ ≤ ρ^{H + T q^r}` for `deg Φ ≤ T` with Good coefficients of height `H`. -/
theorem norm_twEvalΩ_le (r : ℕ) {Φ : Polynomial (Ω F)} {H : ℕ} (hT : Φ.natDegree ≤ T)
    (hH : ∀ i, Good R.L H (Φ.coeff i)) :
    ‖twEvalΩ r Φ‖ ≤ rho F ^ ((H + T * q F ^ r : ℕ) : ℤ) := by
  rw [twEvalΩ_eq_sum r Φ hT]
  apply norm_sum_le_rho_zpow
  intro μ hμ
  have hμT : μ ≤ T := Nat.le_of_lt_succ (Finset.mem_range.mp hμ)
  rw [norm_mul, thetaPow_eq, ← pow_mul, norm_pow, norm_thetaΩ, ← zpow_natCast]
  refine (mul_le_mul ((hH μ).norm_le) (rho_zpow_le_rho_zpow (C' := ((T * q F ^ r : ℕ) : ℤ)) ?_) (zpow_pos rho_pos _).le
    (rho_zpow_pos _).le).trans ?_
  · exact (show ((μ * q F ^ r : ℕ) : ℤ) ≤ ((T * q F ^ r : ℕ) : ℤ) by
      exact_mod_cast Nat.mul_le_mul_right _ hμT)
  · rw [← zpow_add₀ rho_pos.ne']
    exact rho_zpow_le_rho_zpow (by push_cast; linarith)

/-- **The size of `C_r G_{r,a,W}`** from Lemma 3.2. -/
theorem norm_colMul_t11G_le (P₀ : MvPolynomial (Fin R.t) (A F)) {g n r W H : ℕ}
    {a : R.LowMono D} {Φ : Polynomial (Ω F)} {bd : A F}
    (hb : bd ≠ 0) (hT : Φ.natDegree ≤ T) (hH : ∀ i, Good R.L H (Φ.coeff i))
    (hexp : QtwΩ (Qtot R.Q n g) r ^ D * R.t11G P₀ n g r a W =
      algebraMap (A F) (Ω F) (Kcan r n W) *
        (twEvalΩ r Φ / algebraMap (A F) (Ω F) bd))
    {KW : ℤ} (hK : ‖algebraMap (A F) (Ω F) (Kcan (F := F) r n W)‖ ≤ rho F ^ KW) :
    ‖R.colMul D g n r * R.t11G P₀ n g r a W‖ ≤
      rho F ^ (KW + ((H + T * q F ^ r : ℕ) : ℤ)) := by
  have hcol : R.colMul D g n r * R.t11G P₀ n g r a W =
      (uΩ : Ω F) ^ R.lam D g n * (QtwΩ (Qtot R.Q n g) r ^ D * R.t11G P₀ n g r a W) := by
    simp only [colMul]; ring
  have hu : ‖(uΩ : Ω F) ^ R.lam D g n‖ ≤ 1 := by
    rw [norm_pow, norm_uΩ]
    exact pow_le_one₀ (rho_zpow_pos _).le
      (by rw [← zpow_zero (rho F)]; exact rho_zpow_le_rho_zpow (by norm_num))
  have hbd : 1 ≤ ‖algebraMap (A F) (Ω F) bd‖ := one_le_norm_algebraMap_A hb
  have hfrac : ‖twEvalΩ r Φ / algebraMap (A F) (Ω F) bd‖ ≤
      rho F ^ ((H + T * q F ^ r : ℕ) : ℤ) := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hbd).trans (R.norm_twEvalΩ_le r hT hH)
  rw [hcol, hexp, norm_mul, norm_mul, zpow_add₀ rho_pos.ne']
  calc ‖(uΩ : Ω F) ^ R.lam D g n‖ * (‖algebraMap (A F) (Ω F) (Kcan r n W)‖ *
        ‖twEvalΩ r Φ / algebraMap (A F) (Ω F) bd‖)
      ≤ 1 * (rho F ^ KW * rho F ^ ((H + T * q F ^ r : ℕ) : ℤ)) :=
        mul_le_mul hu (mul_le_mul hK hfrac (norm_nonneg _) (rho_zpow_pos _).le)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = _ := one_mul _

/-- **The early-high remainder.** -/
theorem norm_t11EarlyHigh_le (P₀ : MvPolynomial (Fin R.t) (A F)) {g Ws n r : ℕ} {Cg Cx : ℤ}
    (hG : ∀ a : R.LowMono D, ∀ W ∈ (wts F D g).filter (fun W => ¬ W ≤ Ws),
      ‖R.colMul D g n r * R.t11G P₀ n g r a W‖ ≤ rho F ^ Cg)
    (hX : ∀ a : R.LowMono D, ‖R.mono D a (R.approx r n)‖ ≤ rho F ^ Cx) :
    ‖R.t11EarlyHigh P₀ D g Ws n r‖ ≤
      rho F ^ (Cx + Cg - (((Ws + 1) * (n * q F ^ n) : ℕ) : ℤ)) := by
  rw [t11EarlyHigh, Finset.mul_sum]
  apply norm_sum_le_rho_zpow
  intro a _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply norm_sum_le_rho_zpow
  intro W hW
  have hWs : Ws + 1 ≤ W := by
    have := (Finset.mem_filter.mp hW).2
    omega
  have hterm : R.colMul D g n r * (R.mono D a (R.approx r n) *
      (R.t11G P₀ n g r a W * s0Ω n ^ W)) =
      R.mono D a (R.approx r n) * (R.colMul D g n r * R.t11G P₀ n g r a W) * s0Ω n ^ W := by
    ring
  rw [hterm, norm_mul, norm_mul, norm_pow, norm_s0Ω, ← zpow_natCast, ← zpow_mul]
  refine (mul_le_mul (mul_le_mul (hX a) (hG a W hW) (norm_nonneg _) (rho_zpow_pos _).le)
    le_rfl (zpow_pos rho_pos _).le (mul_pos (rho_zpow_pos _) (rho_zpow_pos _)).le).trans ?_
  rw [← zpow_add₀ rho_pos.ne', ← zpow_add₀ rho_pos.ne']
  apply rho_zpow_le_rho_zpow
  have h1 : ((Ws + 1 : ℕ) : ℤ) ≤ W := by exact_mod_cast hWs
  have h2 : (0 : ℤ) ≤ ((n * q F ^ n : ℕ) : ℤ) := by positivity
  push_cast at h1 h2 ⊢
  nlinarith

/-- **Lemma 3.2 uniformly in `n`**, for one coefficient `P₀` of the relation. -/
theorem exists_uniform_expansionΩ (P₀ : MvPolynomial (Fin R.t) (A F)) (g d : ℕ)
    (hP : P₀.totalDegree ≤ D) {cdeg cbN : ℕ} (hcdeg : ∀ m, (P₀.coeff m).natDegree ≤ cdeg)
    (hcbN : ∀ i, coeffBound (R.N i) ≤ cbN) :
    ∃ c : ℕ, ∀ n ≥ R.h₀ + d, ∀ a : R.LowMono D,
      IsKTΩ R.L n d D (expDeg F D g cdeg cbN (coeffBound R.Q)) (c * q F ^ n) (D * q F ^ g)
        (Qtot R.Q n g) (fun r => MvPolynomial.eval₂ (twistCoeffΩ r)
          (fun i => errPolyΩ (R.α i) (R.N i) R.Q n g r) (R.transCoeff P₀ fun i => (a.1 i : ℕ))) := by
  classical
  have h (a : R.LowMono D) := exists_expansionΩ' (F := F) R.α R.hα R.N R.Q R.h₀ g d D R.hQ
    (R.transCoeff P₀ fun i => (a.1 i : ℕ)) ((R.totalDegree_transCoeff_le _ _).trans hP)
    (R.natDegree_coeff_transCoeff_le _ _ hcdeg) hcbN
  choose c hc using h
  refine ⟨∑ a, c a, fun n hn a => ?_⟩
  have hca : c a ≤ ∑ a, c a :=
    Finset.single_le_sum (f := fun a => c a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  exact (hc a n hn).mono le_rfl (Nat.mul_le_mul_right _ hca) le_rfl

end AlgKernelRel

end

end Carlitz
