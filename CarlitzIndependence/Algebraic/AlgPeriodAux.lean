module

public import CarlitzIndependence.Algebraic.AlgPeriodMatrix

@[expose] public section

/-! # The auxiliary value of and its period part at algebraic arguments

Port of `Kernels/PeriodAux` to `Ω`. Under the relation `P(x, H) = 0` (`relValue`),
`z_n = -∑_r c'_r C_r P^{(r)}(X_r, b_r)` splits as `U_per + U_exp` (`aux_eq`). The period part is a
series in `θ^{-lM}` whose low coefficients vanish by the cofactor equations and whose `ν`-th
coefficient converges to the nonzero target limit, so `‖U_per‖ = ‖c‖ ρ^{-νM}` for large `n`
(`eventually_norm_auxPer`, via `eventually_norm_period_series`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

omit [Fintype F] in
theorem norm_uΩ_pow (j : ℕ) : ‖(uΩ : Ω F) ^ j‖ = rho F ^ (-(j : ℤ)) := by
  rw [norm_pow, norm_uΩ, ← zpow_natCast, ← zpow_mul]; ring_nf

omit [Fintype F] in
/-- **Period-series dominance over `Ω`.** -/
theorem eventually_norm_period_series {a : ℕ → ℕ → Ω F} {result : ℕ → Ω F}
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {ν : ℕ} {c : Ω F} (hc : c ≠ 0)
    (hfirst : Tendsto (fun n => a n ν) atTop (𝓝 c))
    (hzero : ∀ᶠ n in atTop, ∀ l < ν, a n l = 0)
    {C D : ℤ} (hbound : ∀ᶠ n in atTop, ∀ l, ‖a n l‖ ≤ rho F ^ (C + D * l))
    (hs : ∀ᶠ n in atTop, HasSum (fun l : ℕ => a n l * (uΩ : Ω F) ^ (M n * l)) (result n)) :
    ∀ᶠ n in atTop, ‖result n‖ = ‖c‖ * rho F ^ (-((M n * ν : ℕ) : ℤ)) := by
  obtain ⟨lc, hlc, -⟩ := exists_rho_zpow_bracket (F := F) (norm_pos_iff.mpr hc)
  have hfirst' := eventually_norm_eq_of_tendsto hc hfirst
  let B := max D (C + D * (ν + 1) - lc + 1)
  have hB : ∀ᶠ n in atTop, B.toNat ≤ M n := (tendsto_atTop.mp hM) B.toNat
  filter_upwards [hzero, hbound, hs, hfirst', hB] with n hnzero hnbound hns hnfirst hnB
  have hBM : B ≤ (M n : ℤ) := by omega
  have hDM : D ≤ (M n : ℤ) := (le_max_left _ _).trans hBM
  have hgap : C + D * (ν + 1) - (M n : ℤ) < lc := by
    have hh := (le_max_right D (C + D * (ν + 1) - lc + 1)).trans hBM
    omega
  let f (l : ℕ) := a n l * (uΩ : Ω F) ^ (M n * l)
  have hfn : HasSum f (result n) := hns
  have hsumzero : ∑ l ∈ Finset.range ν, f l = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    simp [f, hnzero l (Finset.mem_range.mp hl)]
  have hhead : HasSum (fun j : ℕ => f (j + ν)) (result n) := by
    simpa only [hsumzero, sub_zero] using (hasSum_nat_add_iff' ν).mpr hfn
  have htail : HasSum (fun j : ℕ => f (j + (ν + 1))) (result n - f ν) := by
    have h := (hasSum_nat_add_iff' 1).mpr hhead
    simpa only [Finset.sum_range_one, zero_add, Nat.add_assoc, Nat.add_comm 1 ν] using h
  have hsmall : ‖result n - f ν‖ ≤ rho F ^ (C + D * (ν + 1) - (M n : ℤ) * (ν + 1)) := by
    refine norm_le_of_hasSum htail fun j => ?_
    let l := j + (ν + 1)
    change ‖f l‖ ≤ _
    dsimp only [f]
    rw [norm_mul, norm_uΩ_pow]
    refine (mul_le_mul_of_nonneg_right (hnbound l) (rho_zpow_pos _).le).trans ?_
    rw [← zpow_add₀ rho_pos.ne']
    apply rho_zpow_le_rho_zpow
    push_cast
    have hl : (ν : ℤ) + 1 ≤ l := by dsimp [l]; omega
    nlinarith only [mul_nonneg (sub_nonneg.mpr hDM) (sub_nonneg.mpr hl)]
  have hleading : ‖f ν‖ = ‖c‖ * rho F ^ (-((M n * ν : ℕ) : ℤ)) := by
    dsimp only [f]
    rw [norm_mul, hnfirst, norm_uΩ_pow]
  have hstrict : ‖result n - f ν‖ < ‖f ν‖ := by
    rw [hleading]
    refine hsmall.trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hlc (rho_zpow_pos _).le))
    rw [← zpow_add₀ rho_pos.ne']
    apply rho_zpow_lt_rho_zpow
    push_cast
    nlinarith only [hgap]
  calc ‖result n‖ = ‖f ν + (result n - f ν)‖ := by rw [add_sub_cancel]
    _ = ‖f ν‖ := norm_add_eq_left hstrict
    _ = _ := hleading

namespace AlgKernelRel

variable (R : AlgKernelRel F)

/-- `P^{(r)}(y, Y)` over `Ω`. -/
def evalTwRel (r : ℕ) (y : Fin R.t → Ω F) (Y : Ω F) : Ω F :=
  ∑ b ∈ R.P.support, R.evalTw r y (R.P.coeff b) * Y ^ b

/-- The value `P(x, H)`. -/
def relValue (y : Fin R.t → Ω F) (Y : Ω F) : Ω F := R.evalTwRel 0 y Y

theorem evalTwRel_pow (r : ℕ) (y : Fin R.t → Ω F) (Y : Ω F) :
    R.evalTwRel r (fun i => y i ^ (q F ^ r)) (Y ^ (q F ^ r)) = R.relValue y Y ^ (q F ^ r) := by
  rw [relValue, evalTwRel, evalTwRel]
  conv_rhs => rw [← omegaFrobenius_apply, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul, map_pow, omegaFrobenius_apply, omegaFrobenius_apply, R.evalTw_pow]

theorem evalTwRel_eq_zero (hrel : R.relValue R.x (ιK (H (F := F))) = 0) (r : ℕ) :
    R.evalTwRel r (fun i => R.x i ^ (q F ^ r)) (ιK (H (F := F)) ^ (q F ^ r)) = 0 := by
  rw [R.evalTwRel_pow, hrel]
  exact zero_pow (pow_ne_zero _ (by have : 0 < q F := Fintype.card_pos; omega))

variable (L ν D g : ℕ) (Γ : Finset ℕ) (B T : ℕ)

/-- The approximant `C_r P_b^{(r)}(X_r)`. -/
def appr (n r b : ℕ) : Ω F := R.colMul D g n r * R.pvalB r n b

/-- `C_r P^{(r)}(X_r, b_r)`. -/
def alignedSum (n r : ℕ) : Ω F :=
  ∑ b ∈ R.P.support, R.appr D g n r b * ιK (prefixPow (F := F) n r) ^ b

/-- The auxiliary value `z_n`. -/
def aux (n : ℕ) : Ω F :=
  -∑ r : Fin (R.dim L D Γ B T + 1), R.cof L ν D g Γ B T n r * R.alignedSum D g n r.val

/-- The period part `U_per`. -/
def auxPer (n : ℕ) : Ω F :=
  ∑ r : Fin (R.dim L D Γ B T + 1), R.cof L ν D g Γ B T n r *
    ∑ b ∈ R.P.support, R.appr D g n r.val b * ιK (prefixPow (F := F) n r.val) ^ b *
      (ιK (periodTail (F := F) b r.val n) - 1)

/-- The exponential part `U_exp`. -/
def auxExp (n : ℕ) : Ω F :=
  ∑ r : Fin (R.dim L D Γ B T + 1), R.cof L ν D g Γ B T n r *
    ∑ b ∈ R.P.support, R.colMul D g n r.val *
      (R.evalTw r.val (fun i => R.x i ^ (q F ^ r.val)) (R.P.coeff b) - R.pvalB r.val n b) *
        ιK (prefixPow (F := F) n r.val) ^ b * ιK (periodTail (F := F) b r.val n)

/-- Under the relation, `z_n = U_per + U_exp`. -/
theorem aux_eq (hrel : R.relValue R.x (ιK (H (F := F))) = 0) (n : ℕ) (hn : R.dim L D Γ B T ≤ n) :
    R.aux L ν D g Γ B T n = R.auxPer L ν D g Γ B T n + R.auxExp L ν D g Γ B T n := by
  rw [aux, auxPer, auxExp, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have hr : r.val ≤ scaleIndex F n := by
    have := r.isLt
    simp only [scaleIndex]
    omega
  have hzero : ∑ b ∈ R.P.support,
      R.evalTw r.val (fun i => R.x i ^ (q F ^ r.val)) (R.P.coeff b) *
        ιK (prefixPow (F := F) n r.val) ^ b * ιK (periodTail (F := F) b r.val n) = 0 := by
    have h := R.evalTwRel_eq_zero hrel r.val
    rw [evalTwRel] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro b _
    have key : ιK (prefixPow (F := F) n r.val) ^ b * ιK (periodTail (F := F) b r.val n) =
        (ιK (H (F := F)) ^ (q F ^ r.val)) ^ b := by
      have := congrArg (ιK (F := F)) (H_pow_eq_prefix_mul_tail b r.val n hr)
      simpa only [map_pow, map_mul] using this.symm
    rw [mul_assoc, key]
  rw [← mul_neg, ← mul_add, alignedSum, ← Finset.sum_add_distrib]
  congr 1
  have key : ∑ b ∈ R.P.support, (R.appr D g n r.val b * ιK (prefixPow (F := F) n r.val) ^ b *
        (ιK (periodTail (F := F) b r.val n) - 1) +
      R.colMul D g n r.val *
        (R.evalTw r.val (fun i => R.x i ^ (q F ^ r.val)) (R.P.coeff b) - R.pvalB r.val n b) *
          ιK (prefixPow (F := F) n r.val) ^ b * ιK (periodTail (F := F) b r.val n)) =
      R.colMul D g n r.val * ∑ b ∈ R.P.support,
        R.evalTw r.val (fun i => R.x i ^ (q F ^ r.val)) (R.P.coeff b) *
          ιK (prefixPow (F := F) n r.val) ^ b * ιK (periodTail (F := F) b r.val n) -
        ∑ b ∈ R.P.support, R.appr D g n r.val b * ιK (prefixPow (F := F) n r.val) ^ b := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    simp only [appr]
    ring
  rw [key, hzero, mul_zero, zero_sub]

/-- The coefficient of `θ^{-lM}` in `U_per`. -/
def perCoeff (n l : ℕ) : Ω F :=
  if l = 0 then 0 else
    ∑ r : Fin (R.dim L D Γ B T + 1), R.cof L ν D g Γ B T n r *
      ∑ b ∈ R.P.support, R.appr D g n r.val b * ιK (prefixPow (F := F) n r.val) ^ b *
        ιK (periodCoeffMap r.val (periodCoeff F b l))

omit [Fintype F] in
theorem hasSum_ιK {f : ℕ → KInf F} {a : KInf F} (h : HasSum f a) :
    HasSum (fun l => ιK (f l)) (ιK a) :=
  h.map (ιK (F := F)).toAddMonoidHom (continuous_algebraMap_KInf (F := F))

theorem hasSum_auxPer (n : ℕ) (hn : R.dim L D Γ B T ≤ n) :
    HasSum (fun l => R.perCoeff L ν D g Γ B T n l * (uΩ : Ω F) ^ (scale F n * l))
      (R.auxPer L ν D g Γ B T n) := by
  have hone (b r : ℕ) (hr : r ≤ scaleIndex F n) :
      HasSum (fun l => if l = 0 then 0 else ιK (periodTerm (F := F) b r n l))
        (ιK (periodTail (F := F) b r n) - 1) := by
    have h := (hasSum_ιK (hasSum_periodTerm (F := F) b r n hr)).sub (hasSum_ite_eq 0 (1 : Ω F))
    convert h using 1
    funext l
    by_cases hl : l = 0
    · subst hl
      simp [periodTerm]
    · simp [hl]
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin (R.dim L D Γ B T + 1)))) (fun r _ =>
    (hasSum_sum (s := R.P.support) (fun b _ =>
      (hone b r.val (by have := r.isLt; simp only [scaleIndex]; omega)).mul_left
        (R.appr D g n r.val b * ιK (prefixPow (F := F) n r.val) ^ b))).mul_left
      (R.cof L ν D g Γ B T n r))
  rw [auxPer]
  convert hsum using 1
  funext l
  by_cases hl : l = 0
  · simp [perCoeff, hl]
  · simp only [perCoeff, hl, ↓reduceIte, periodTerm, Finset.sum_mul, Finset.mul_sum, map_mul,
      map_pow, uΩ]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro b _
    ring

theorem sum_support_eq_sum_Iplus (n r l : ℕ) (hl : l ≠ 0) :
    ∑ b ∈ R.P.support, R.appr D g n r b * ιK (prefixPow (F := F) n r) ^ b *
        ιK (periodCoeffMap r (periodCoeff F b l)) =
      ∑ b ∈ R.Iplus, R.appr D g n r b * ιK (prefixPow (F := F) n r) ^ b *
        ιK (periodCoeffMap r (periodCoeff F b l)) := by
  rw [KernelRel.Iplus, Finset.sum_filter_of_ne]
  intro b _ hne
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [periodCoeff_zero_power l hl, map_zero, map_zero, mul_zero] at hne
    exact absurd rfl hne
  · exact hb

/-- Low period coefficients are combinations of the period rows. -/
theorem sum_cof_period_eq_zero (n l : ℕ) (hl : l ≠ 0)
    (hdeg : ∀ b ∈ R.Iplus, (periodCoeff F b l).natDegree ≤ L) :
    ∑ r : Fin (R.dim L D Γ B T + 1), R.cof L ν D g Γ B T n r *
      ∑ b ∈ R.Iplus, R.appr D g n r.val b * ιK (prefixPow (F := F) n r.val) ^ b *
        ιK (periodCoeffMap r.val (periodCoeff F b l)) = 0 := by
  classical
  let α : R.PRow L → F := fun x => (periodCoeff F x.1 l).coeff (x.2.val + 1)
  have hcomb (r : ℕ) : ∑ b ∈ R.Iplus, R.appr D g n r b * ιK (prefixPow (F := F) n r) ^ b *
      ιK (periodCoeffMap r (periodCoeff F b l)) =
      ∑ x : R.PRow L, algebraMap F (Ω F) (α x) *
        R.matEntry L ν D g Γ B T n (Sum.inl (some x)) r := by
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort R.Iplus]
    apply Finset.sum_congr rfl
    intro b _
    rw [AffineData.periodCoeffMap_eq_sum r L _ (hdeg b b.2) (periodCoeff_const_eq_zero _ _ hl),
      map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    simp only [matEntry, BlockSystem.entryΩ, KernelRel.rowBlock, id, zero_mul, mul_zero, pow_zero,
      one_mul, normEntry, appr, α, map_mul, periodCoeffMap_eq_pow, map_pow]
    rw [show algebraMap F (Ω F) ((periodCoeff F b l).coeff (p.val + 1)) =
      ιK (algebraMap F (KInf F) ((periodCoeff F b l).coeff (p.val + 1))) from rfl]
    ring
  simp_rw [hcomb, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  have h := R.sum_matEntry_mul_cof L ν D g Γ B T (Sum.inl (some x)) (by simp) n
  calc
    _ = algebraMap F (Ω F) (α x) *
        ∑ r : Fin (R.dim L D Γ B T + 1),
          (R.matEntry L ν D g Γ B T n (Sum.inl (some x)) r.val * R.cof L ν D g Γ B T n r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = 0 := by rw [h, mul_zero]

variable {R L ν D g Γ B T}

/-- ** at algebraic arguments.** -/
theorem eventually_norm_auxPer (hν : ν ≠ 0)
    (hlow : ∀ l < ν, ∀ b ∈ R.Iplus, (periodCoeff F b l).natDegree ≤ L)
    {c : Ω F} (hc : c ≠ 0)
    (hlim : Tendsto (fun n => ∑ r : Fin (R.dim L D Γ B T + 1),
      R.matEntry L ν D g Γ B T n (Sum.inl none) r.val * R.cof L ν D g Γ B T n r) atTop (𝓝 c))
    (hcof : ∀ r, ∃ C : ℤ, ∀ᶠ n in atTop, ‖R.cof L ν D g Γ B T n r‖ ≤ rho F ^ C)
    (happr : ∀ r b, ∃ C : ℤ, ∀ᶠ n in atTop, ‖R.appr D g n r b‖ ≤ rho F ^ C) :
    ∀ᶠ n in atTop, ‖R.auxPer L ν D g Γ B T n‖ =
      ‖c‖ * rho F ^ (-((scale F n * ν : ℕ) : ℤ)) := by
  classical
  obtain ⟨Cc, hCc⟩ := exists_eventually_norm_le_all (F := F) hcof
  obtain ⟨Ca, hCa⟩ := exists_eventually_norm_le_all (F := F)
    (f := fun (x : Fin (R.dim L D Γ B T + 1) × {b // b ∈ R.P.support}) n =>
      R.appr D g n x.1.val x.2) (fun x => happr x.1.val x.2)
  apply eventually_norm_period_series (a := R.perCoeff L ν D g Γ B T) (C := Cc + Ca)
    (D := (q F ^ R.dim L D Γ B T : ℕ)) AffineData.tendsto_scale hc
  · refine hlim.congr (fun n => ?_)
    simp only [perCoeff, hν, ↓reduceIte, R.sum_support_eq_sum_Iplus D g n _ ν hν]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_comm]
    simp only [matEntry, BlockSystem.entryΩ, KernelRel.rowBlock, id, zero_mul, mul_zero, pow_zero,
      one_mul, normEntry, appr, Finset.mul_sum, periodCoeffMap_eq_pow, map_pow]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · refine Eventually.of_forall (fun n l hl => ?_)
    by_cases hl0 : l = 0
    · simp [perCoeff, hl0]
    · simp only [perCoeff, hl0, ↓reduceIte, R.sum_support_eq_sum_Iplus D g n _ l hl0]
      exact R.sum_cof_period_eq_zero L ν D g Γ B T n l hl0 (hlow l hl)
  · filter_upwards [hCc, hCa] with n hn hna l
    by_cases hl0 : l = 0
    · simp only [perCoeff, hl0, ↓reduceIte, norm_zero]; exact (rho_zpow_pos _).le
    simp only [perCoeff, hl0, ↓reduceIte]
    apply norm_sum_le_rho_zpow
    intro r _
    rw [norm_mul, show Cc + Ca + ((q F ^ R.dim L D Γ B T : ℕ) : ℤ) * l =
      Cc + (Ca + ((q F ^ R.dim L D Γ B T : ℕ) : ℤ) * l) by ring, zpow_add₀ rho_pos.ne']
    refine mul_le_mul (hn r) ?_ (norm_nonneg _) (rho_zpow_pos _).le
    apply norm_sum_le_rho_zpow
    intro b hb
    have hpre : ‖ιK (prefixPow (F := F) n r.val)‖ = 1 := by
      have := norm_eq_rho_zpow_of_w_eq (F := F) (C := 0)
        (by rw [w_prefixPow, WithZero.exp_zero] : w (prefixPow (F := F) n r.val) = WithZero.exp 0)
      rwa [zpow_zero] at this
    rw [norm_mul, norm_mul, norm_pow, hpre, one_pow, mul_one, zpow_add₀ rho_pos.ne']
    refine mul_le_mul (hna (r, ⟨b, hb⟩)) ?_ (norm_nonneg _) (rho_zpow_pos _).le
    refine (norm_le_rho_zpow_of_w_le
      (w_periodCoeffMap_le r.val (periodCoeff_natDegree_le_index b l))).trans
      (rho_zpow_le_rho_zpow ?_)
    have hq : 0 < q F := Fintype.card_pos
    have h := Nat.mul_le_mul_right l
      (Nat.pow_le_pow_right hq (Nat.lt_succ_iff.mp r.isLt))
    push_cast at h ⊢
    linarith
  · filter_upwards [eventually_ge_atTop (R.dim L D Γ B T)] with n hn
    exact R.hasSum_auxPer L ν D g Γ B T n hn

end AlgKernelRel

end

end Carlitz
