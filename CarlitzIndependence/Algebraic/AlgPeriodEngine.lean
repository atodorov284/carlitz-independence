module

public import CarlitzIndependence.Algebraic.AlgPeriodFinal

@[expose] public section

/-! # The Theorem 2 engine at algebraic arguments

Port of `Kernels/PeriodEngine.false_of_engine` to arguments in a finite `L/k`
(`κ = [L: k]`): a relation `P(x, H) = 0` is impossible under the independence hypotheses
`hu`, `hexp`, the period survivor `hsurv`, the low-degree condition `hlow`, and the size
condition `2κ(d+1)(D+B) < ν`. The analytic inputs (`hXb`, `hEarly`, `hLate`) are those of A5.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

theorem IsKTΩ.zero_family {L : IntermediateField (k F) (Ω F)} {n d ℓ T H M : ℕ}
    {Qt : Polynomial (A F)} : IsKTΩ L n d ℓ T H M Qt (fun _ => 0) :=
  ⟨fun _ _ _ _ => by simp, fun _ _ => 0, fun _ _ => ⟨TwFracΩ.zero _ _, fun _ _ => by simp⟩⟩

namespace AlgKernelRel

variable (R : AlgKernelRel F)

/-- Size of the early piece. -/
theorem norm_dEarly_le {d n r N cdeg g : ℕ} (P₀ : MvPolynomial (Fin R.t) (A F)) (hr : r ≤ d)
    (hN : P₀.totalDegree ≤ N) (hcdeg : ∀ m, (P₀.coeff m).natDegree ≤ cdeg) {Y δ : ℤ}
    (hY : 0 ≤ Y) (hδ : δ ≤ Y) (hX : ∀ i, ‖R.approx r n i‖ ≤ rho F ^ Y)
    (he : ∀ i, ‖R.early n g r i‖ ≤ rho F ^ δ) :
    ‖R.dEarly g n r P₀‖ ≤
      rho F ^ (((cdeg * q F ^ d : ℕ) : ℤ) + ((R.t + 1) * N : ℕ) * Y + δ) := by
  have hXe (i : Fin R.t) : ‖R.approx r n i + R.early n g r i‖ ≤ rho F ^ Y :=
    (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hX i) ((he i).trans (rho_zpow_le_rho_zpow hδ)))
  exact R.norm_evalTw_sub_le r P₀ hN hY (fun m _ => norm_twHomΩ_le hr (hcdeg m)) _ _ hXe hX
    (fun i => by rw [add_sub_cancel_left]; exact he i)

/-- Lemma 3.2 uniformly in `n` and in the coefficient `b` of the relation. -/
theorem exists_uniform_expansionΩ_all (D g d : ℕ) (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D)
    {cdeg cbN : ℕ} (hcdeg : ∀ b m, ((R.P.coeff b).coeff m).natDegree ≤ cdeg)
    (hcbN : ∀ i, coeffBound (R.N i) ≤ cbN) :
    ∃ c : ℕ, ∀ n ≥ R.h₀ + d, ∀ (b : ℕ) (a : R.LowMono D),
      IsKTΩ R.L n d D (expDeg F D g cdeg cbN (coeffBound R.Q)) (c * q F ^ n) (D * q F ^ g)
        (Qtot R.Q n g) (fun r => MvPolynomial.eval₂ (twistCoeffΩ r)
          (fun i => errPolyΩ (R.α i) (R.N i) R.Q n g r)
            (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ))) := by
  classical
  have h (b : ℕ) := R.exists_uniform_expansionΩ (R.P.coeff b) g d (hPdeg b) (hcdeg b) hcbN
  choose c hc using h
  refine ⟨∑ b ∈ R.P.support, c b, fun n hn b a => ?_⟩
  by_cases hb : b ∈ R.P.support
  · have hcb : c b ≤ ∑ b ∈ R.P.support, c b :=
      Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hb
    exact (hc b n hn a).mono le_rfl (Nat.mul_le_mul_right _ hcb) le_rfl
  · have h0 : R.P.coeff b = 0 := by simpa using hb
    have hz : (fun r => MvPolynomial.eval₂ (twistCoeffΩ r)
        (fun i => errPolyΩ (R.α i) (R.N i) R.Q n g r)
          (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ))) = fun _ => 0 := by
      funext r
      rw [h0]
      simp [KernelRel.transCoeff, KernelRel.above]
    rw [hz]
    exact IsKTΩ.zero_family

theorem tendsto_colMul (D g : ℕ) :
    ∃ β : Ω F, β ≠ 0 ∧ ∀ r, Tendsto (fun n => R.colMul D g n r) atTop (𝓝 (β ^ (q F ^ r))) := by
  obtain ⟨β, hβ, hC⟩ := colMulLimit_holds R.toKernelRel D g
  refine ⟨ιK β, (_root_.map_ne_zero _).mpr hβ, fun r => ?_⟩
  have := tendsto_ιK (hC r)
  rw [map_pow] at this
  exact this.congr fun n => (R.colMul_eq D g n r).symm

variable {R}

/-- **The Theorem 2 engine at algebraic arguments.** -/
theorem false_of_engineΩ {L ν D g B T cdeg cbN : ℕ}
    (hrel : R.relValue R.x (ιK (H (F := F))) = 0)
    (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D) (hB : R.P.natDegree ≤ B)
    (hcdeg : ∀ b m, ((R.P.coeff b).coeff m).natDegree ≤ cdeg)
    (hcbN : ∀ i, coeffBound (R.N i) ≤ cbN)
    (hT : expDeg F D g cdeg cbN (coeffBound R.Q) + L ≤ T)
    (hν : ν ≠ 0) (hlow : ∀ l < ν, ∀ b ∈ R.P.support, (periodCoeff F b l).natDegree ≤ L)
    (hsurv : ∃ b ∈ R.Iplus, L < (periodCoeff F b ν).natDegree)
    (hg : ν + 1 ≤ q F ^ g)
    (hbig : 2 * Module.finrank (k F) R.L * (R.dim L D (wts F D g) B T + 1) * (D + B) < ν)
    (hu : LinearIndependent (k F) (fun b : {b // b ∈ R.Iplus} => R.relTerm b))
    (hexp : LinearIndependent F (fun y : R.LowMono D × Fin (B + 1) × Fin (T + 1) =>
      R.mono D y.1 R.x * ιK (H (F := F)) ^ (y.2.1 : ℕ) * thetaPow (y.2.2 : ℕ)))
    {Y : ℤ} (hY : 0 ≤ Y)
    (hXb : ∀ᶠ n in atTop, ∀ r ≤ R.dim L D (wts F D g) B T, ∀ i,
      ‖R.approx r n i‖ ≤ rho F ^ Y ∧ ‖R.x i ^ (q F ^ r)‖ ≤ rho F ^ Y)
    {c₀ : ℕ}
    (hEarly : ∀ᶠ n in atTop, ∀ r ≤ R.dim L D (wts F D g) B T, ∀ i,
      ‖R.early n g r i‖ ≤ rho F ^ (-(((n + 1 - c₀) * q F ^ (n + 1) : ℕ) : ℤ)))
    (hLate : ∀ᶠ n in atTop, ∀ r ≤ R.dim L D (wts F D g) B T, ∀ i,
      ‖R.late n g r i‖ ≤ rho F ^ (-(((n + g + 1 - c₀) * q F ^ (n + g + 1) : ℕ) : ℤ))) :
    False := by
  classical
  set Γ := wts F D g
  set dd := R.dim L D Γ B T
  obtain ⟨β, hβ, hC⟩ := R.tendsto_colMul D g
  -- Lemma 3.1 for the matrix
  obtain ⟨⟨c, hc, hlim⟩, hcofr⟩ := R.cancellation (L := L) (ν := ν) (D := D) (g := g)
    (Γ := Γ) (B := B) (T := T) hβ (zero_notMem_wts D g) hu hsurv hexp hC
  obtain ⟨Cc, hCc⟩ := exists_eventually_norm_le_all (F := F) hcofr
  -- the period part
  have happr : ∀ r b, ∃ C : ℤ, ∀ᶠ n in atTop, ‖R.appr D g n r b‖ ≤ rho F ^ C := fun r b =>
    eventually_norm_le_of_tendsto ((hC r).mul (R.tendsto_pvalB r b))
  have hPer := eventually_norm_auxPer (R := R) (L := L) (ν := ν) (D := D) (g := g) (Γ := Γ)
    (B := B) (T := T) hν (fun l hl b hb => hlow l hl b (Finset.mem_filter.mp hb).1) hc hlim
    hcofr happr
  -- the early × low piece vanishes
  obtain ⟨cU, hU⟩ := R.exists_uniform_expansionΩ_all D g dd hPdeg hcdeg hcbN
  have hLow : ∀ᶠ n in atTop, R.expLow L ν D g Γ B T n = 0 := by
    filter_upwards [eventually_ge_atTop (R.h₀ + dd)] with n hn
    exact R.expLow_eq_zero L ν D g B T n hPdeg hB hlow hT (hU n hn)
  -- the remaining pieces
  obtain ⟨Cm, hCm⟩ := exists_eventually_norm_le_all (F := F)
    (f := fun (r : Fin (dd + 1)) n => R.colMul D g n r.val)
    (fun r => eventually_norm_le_of_tendsto (hC r.val))
  set E₀ : ℤ := ((cdeg * q F ^ dd : ℕ) : ℤ) + ((R.t + 1) * D : ℕ) * Y
  have hdE : ∀ᶠ n in atTop, ∀ r : Fin (dd + 1), ∀ b ∈ R.P.support,
      ‖R.dEarly g n r.val (R.P.coeff b)‖ ≤
        rho F ^ (E₀ - ((n + 1 - c₀) * q F ^ (n + 1) : ℕ)) := by
    filter_upwards [hXb, hEarly] with n hX hE r b _
    have hr := Nat.lt_succ_iff.mp r.isLt
    refine (R.norm_dEarly_le (d := dd) (R.P.coeff b) hr (hPdeg b) (hcdeg b) hY ?_
      (fun i => (hX r hr i).1) (hE r hr)).trans (le_of_eq ?_)
    · have : (0 : ℤ) ≤ (((n + 1 - c₀) * q F ^ (n + 1) : ℕ) : ℤ) := by positivity
      linarith
    · congr 1
  have hdL : ∀ᶠ n in atTop, ∀ r : Fin (dd + 1), ∀ b ∈ R.P.support,
      ‖R.dLate g n r.val (R.P.coeff b)‖ ≤
        rho F ^ (E₀ - ((n + g + 1 - c₀) * q F ^ (n + g + 1) : ℕ)) := by
    filter_upwards [hXb, hEarly, hLate] with n hX hE hL r b _
    have hr := Nat.lt_succ_iff.mp r.isLt
    refine (R.norm_dLate_le (d := dd) (R.P.coeff b) hr (hPdeg b) (hcdeg b) hY ?_
      (fun i => (hX r hr i).2) (fun i => (hX r hr i).1) (hE r hr) (hL r hr)).trans (le_of_eq ?_)
    · have : (0 : ℤ) ≤ (((n + 1 - c₀) * q F ^ (n + 1) : ℕ) : ℤ) := by positivity
      linarith
    · congr 1
  obtain ⟨lcL, hlcL, hlcU⟩ := exists_rho_zpow_bracket (F := F) (norm_pos_iff.mpr hc)
  have hRest := eventually_norm_expRest_lt (R := R) (L := L) (ν := ν) (D := D) (g := g) (Γ := Γ)
    (B := B) (T := T) hg hCc hCm hdE hdL lcL
  have hRest' : ∀ᶠ n in atTop, ‖R.expRest L ν D g Γ B T n‖ <
      ‖c‖ * rho F ^ (-((scale F n * ν : ℕ) : ℤ)) := by
    filter_upwards [hRest] with n hn
    refine lt_of_lt_of_le hn ?_
    rw [sub_eq_add_neg, zpow_add₀ rho_pos.ne']
    exact mul_le_mul_of_nonneg_right hlcL (rho_zpow_pos _).le
  have hval := eventually_norm_aux (R := R) (L := L) (ν := ν) (D := D) (g := g) (Γ := Γ)
    (B := B) (T := T) hrel hPer hLow hRest'
  refine false_of_auxΩ (R := R) hB hPdeg hcdeg hbig (lcL + 1) ?_
  filter_upwards [hval] with n hn
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, norm_zero] at hn
    exact absurd hn.symm (mul_ne_zero (norm_ne_zero_iff.mpr hc) (rho_zpow_pos _).ne')
  · rw [hn, sub_eq_add_neg, zpow_add₀ rho_pos.ne']
    exact mul_le_mul_of_nonneg_right hlcU (rho_zpow_pos _).le

end AlgKernelRel

end

end Carlitz
