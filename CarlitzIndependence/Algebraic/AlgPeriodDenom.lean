module

public import CarlitzIndependence.Algebraic.AlgPeriodExp
public import CarlitzIndependence.Algebraic.AlgT11Final

@[expose] public section

/-! # Denominators and heights for the period engine at algebraic arguments

Port of `Kernels/PeriodDenom` with Good denominators (`GD`): prefix powers are `GD θ^{scale}`
of height `scale` (`GD_prefixPow`); every non-target entry of the matrix of is `GD B_n`
with `B_n = G_n^D θ^{B·scale + Λ_n}` (`GD_matEntry`); hence the auxiliary value is
`GD (θ^{qⁿ NE} B_n^{d+1})` (`GD_aux`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

namespace AlgKernelRel

variable (R : AlgKernelRel F)

/-- Prefix powers: `θ^{scale} b_r` is a polynomial of degree `≤ scale`. -/
theorem GD_prefixPow {n r : ℕ} (hr : r ≤ scaleIndex F n) :
    GD R.L (X ^ scale F n) (scale F n) (ιK (prefixPow (F := F) n r)) := by
  obtain ⟨P, hP⟩ := exists_prefixPow_eq_div (F := F) n r hr
  have hX : polynomialMap (X ^ scale F n : A F) ≠ 0 := polynomialMap_ne_zero (pow_ne_zero _ X_ne_zero)
  have hP0 : P ≠ 0 := by
    rintro rfl
    have := w_prefixPow (F := F) n r
    rw [hP, map_zero, zero_div, map_zero] at this
    exact zero_ne_one this
  have hdeg : P.natDegree ≤ scale F n := by
    have h1 := w_prefixPow (F := F) n r
    rw [hP, map_div₀, w_polynomial hP0, w_polynomial (pow_ne_zero _ X_ne_zero), natDegree_X_pow,
      ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_inj] at h1
    omega
  unfold GD
  have : algebraMap (A F) (Ω F) (X ^ scale F n) * ιK (prefixPow (F := F) n r) =
      algebraMap (A F) (Ω F) P := by
    rw [hP, map_div₀, algebraMap_AΩ, algebraMap_AΩ, mul_div_cancel₀ _ ((_root_.map_ne_zero _).mpr hX)]
  rw [this]
  exact Good.algebraMap_A hdeg

/-- The common row denominator `B_n = G_n^D θ^{B scale + Λ_n}`. -/
def rowDen (D g B n d : ℕ) : A F :=
  Gden R.Q R.h₀ d n ^ D * X ^ (B * scale F n + R.lam D g n)

theorem rowDen_ne_zero (D g B n d : ℕ) : R.rowDen D g B n d ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Gden_ne_zero R.hQ d n)) (pow_ne_zero _ X_ne_zero)

omit [Fintype F] in
/-- Lifting a `GD` statement to a multiple of its denominator. -/
theorem GD.lift {L : IntermediateField (k F) (Ω F)} {δ δ' e : A F} {H E : ℕ} {z : Ω F}
    (h : GD L δ H z) (he : e.natDegree ≤ E) (hδ : δ * e = δ') : GD L δ' (H + E) z := by
  rw [← hδ]; exact h.mul_denom he

theorem GD_ιK_periodCoeffMap_X_pow (L : IntermediateField (k F) (Ω F)) {r d m M : ℕ} (hr : r ≤ d)
    (hm : m ≤ M) :
    GD L 1 (M * q F ^ d) (ιK (periodCoeffMap r (X ^ m : A F))) := by
  rw [periodCoeffMap_eq_pow, ← map_pow, algebraMap_polynomialMap, ← pow_mul]
  apply GD.ofA
  rw [natDegree_X_pow]
  exact Nat.mul_le_mul hm (Nat.pow_le_pow_right Fintype.card_pos hr)

/-- The common height of the rows. -/
def Hrow (Kd TQ cdeg D B g n d T L : ℕ) : ℕ :=
  Kd + D * TQ + cdeg * q F ^ d + D * R.Happ d n + 2 * B * scale F n + R.lam D g n +
    (T + L) * q F ^ d

variable {R}

omit [Fintype F] in
theorem rowDen_combine_per (G : A F) (D Λ s b c : ℕ) :
    X ^ Λ * G ^ D * (X ^ s) ^ b * 1 * X ^ (c * s) = G ^ D * X ^ ((b + c) * s + Λ) := by
  rw [← pow_mul, show (b + c) * s + Λ = s * b + c * s + Λ by ring, pow_add, pow_add]
  ring

omit [Fintype F] in
theorem rowDen_combine_exp (G : A F) (D Λ s b c : ℕ) :
    1 * G ^ D * (X ^ s) ^ b * 1 * X ^ (c * s + Λ) = G ^ D * X ^ ((b + c) * s + Λ) := by
  rw [← pow_mul, show (b + c) * s + Λ = s * b + (c * s + Λ) by ring, pow_add]
  ring

/-- **Every non-target matrix entry is `GD B_n`.** -/
theorem GD_matEntry {L ν D g B T n cdeg Kd TQ : ℕ}
    (hdn : R.dim L D (wts F D g) B T ≤ n) (hB : R.P.natDegree ≤ B)
    (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D) (hcdeg : ∀ b m, ((R.P.coeff b).coeff m).natDegree ≤ cdeg)
    (hK : ∀ W ∈ wts F D g, ∀ r ≤ R.dim L D (wts F D g) B T, (Kcan (F := F) r n W).natDegree ≤ Kd)
    (hTQ : ∀ r ≤ R.dim L D (wts F D g) B T, (twEval r (Qtot R.Q n g)).natDegree ≤ TQ)
    (x : R.Row L (wts F D g) D B T) (hx : x ≠ Sum.inl none)
    (r : Fin (R.dim L D (wts F D g) B T + 1)) :
    GD R.L (R.rowDen D g B n (R.dim L D (wts F D g) B T))
      (R.Hrow Kd TQ cdeg D B g n (R.dim L D (wts F D g) B T) T L)
      (R.matEntry L ν D g (wts F D g) B T n x r.val) := by
  have hr : r.val ≤ R.dim L D (wts F D g) B T := Nat.lt_succ_iff.mp r.isLt
  have hrs : r.val ≤ scaleIndex F n := by simp only [scaleIndex]; omega
  have hpre := R.GD_prefixPow hrs
  rcases x with (_ | ⟨b, i⟩) | ⟨W, a, b, μ⟩
  · exact absurd rfl hx
  · -- a period row
    have hbB : b.1 ≤ B := (le_natDegree_of_mem_supp b.1
      (Finset.mem_filter.mp b.2).1).trans hB
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hbB
    have h := (((R.GD_colMul (D := D) g n r.val (hTQ r.val hr)).mul
      (R.GD_pval hr (hr.trans hdn) (R.P.coeff b.1) (hPdeg b.1) (hcdeg b.1))).mul (hpre.pow b.1)).mul
      (GD_ιK_periodCoeffMap_X_pow R.L (r := r.val) (m := i.val + 1) (M := L) hr i.isLt)
    have h2 := GD.lift h (δ' := R.rowDen D g B n (R.dim L D (wts F D g) B T))
      (e := X ^ (c * scale F n)) (E := c * scale F n) (by rw [natDegree_X_pow]) (by
        rw [rowDen_combine_per, ← hc]; rfl)
    have he : R.matEntry L ν D g (wts F D g) B T n (Sum.inl (some (b, i))) r.val =
        R.colMul D g n r.val * R.pval r.val n (R.P.coeff b.1) *
          ιK (prefixPow (F := F) n r.val) ^ b.1 *
            ιK (periodCoeffMap r.val (X ^ (i.val + 1))) := by
      simp only [matEntry, BlockSystem.entryΩ, KernelRel.rowBlock, id, zero_mul, mul_zero,
        pow_zero, one_mul, normEntry, pvalB, periodCoeffMap_eq_pow, map_pow]
      ring
    rw [he]
    refine h2.mono ?_
    unfold Hrow
    have hbc : b.1 * scale F n + c * scale F n = B * scale F n := by rw [← add_mul, ← hc]
    nlinarith [hbc, Nat.zero_le Kd, Nat.zero_le (R.lam D g n), Nat.zero_le (B * scale F n),
      Nat.zero_le (T * q F ^ R.dim L D (wts F D g) B T)]
  · -- an exponential row
    have hbB : (b : ℕ) ≤ B := Nat.lt_succ_iff.mp b.isLt
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hbB
    have h := (((GD.ofA (L := R.L) (hK W.1 W.2 r.val hr)).mul (R.GD_mono hr (hr.trans hdn) a)).mul
      (hpre.pow b)).mul
      (GD_ιK_periodCoeffMap_X_pow R.L (r := r.val) (m := μ) (M := T) hr (Nat.le_of_lt_succ μ.isLt))
    have h2 := GD.lift h (δ' := R.rowDen D g B n (R.dim L D (wts F D g) B T))
      (e := X ^ (c * scale F n + R.lam D g n))
      (E := c * scale F n + R.lam D g n) (by rw [natDegree_X_pow]) (by
        rw [rowDen_combine_exp, ← hc]; rfl)
    rw [R.matEntry_exp]
    refine h2.mono ?_
    unfold Hrow
    have hbc : (b : ℕ) * scale F n + c * scale F n = B * scale F n := by rw [← add_mul, ← hc]
    nlinarith [hbc, Nat.zero_le (D * TQ), Nat.zero_le (cdeg * q F ^ R.dim L D (wts F D g) B T),
      Nat.zero_le (B * scale F n), Nat.zero_le (L * q F ^ R.dim L D (wts F D g) B T)]

omit [Fintype F] in
theorem rowDen_combine_al (G : A F) (D Λ s b c : ℕ) :
    X ^ Λ * G ^ D * (X ^ s) ^ b * X ^ (c * s) = G ^ D * X ^ ((b + c) * s + Λ) := by
  rw [← pow_mul, show (b + c) * s + Λ = s * b + c * s + Λ by ring, pow_add, pow_add]
  ring

/-- `C_r P^{(r)}(X_r, b_r)` is `GD B_n`. -/
theorem GD_alignedSum {L D g B T n cdeg TQ Kd : ℕ}
    (hdn : R.dim L D (wts F D g) B T ≤ n) (hB : R.P.natDegree ≤ B)
    (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D) (hcdeg : ∀ b m, ((R.P.coeff b).coeff m).natDegree ≤ cdeg)
    (hTQ : ∀ r ≤ R.dim L D (wts F D g) B T, (twEval r (Qtot R.Q n g)).natDegree ≤ TQ)
    (r : Fin (R.dim L D (wts F D g) B T + 1)) :
    GD R.L (R.rowDen D g B n (R.dim L D (wts F D g) B T))
      (R.Hrow Kd TQ cdeg D B g n (R.dim L D (wts F D g) B T) T L)
      (R.alignedSum D g n r.val) := by
  have hr : r.val ≤ R.dim L D (wts F D g) B T := Nat.lt_succ_iff.mp r.isLt
  have hrs : r.val ≤ scaleIndex F n := by simp only [scaleIndex]; omega
  apply GD.sum
  intro b hb
  have hbB : b ≤ B := (le_natDegree_of_mem_supp b hb).trans hB
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hbB
  have h := ((R.GD_colMul (D := D) g n r.val (hTQ r.val hr)).mul
    (R.GD_pval hr (hr.trans hdn) (R.P.coeff b) (hPdeg b) (hcdeg b))).mul
      ((R.GD_prefixPow hrs).pow b)
  have h2 := GD.lift h (δ' := R.rowDen D g B n (R.dim L D (wts F D g) B T))
    (e := X ^ (c * scale F n)) (E := c * scale F n) (by rw [natDegree_X_pow]) (by
      rw [rowDen_combine_al, ← hc]; rfl)
  refine h2.mono ?_
  unfold Hrow
  have hbc : b * scale F n + c * scale F n = B * scale F n := by rw [← add_mul, ← hc]
  nlinarith [hbc, Nat.zero_le Kd, Nat.zero_le (R.lam D g n), Nat.zero_le (B * scale F n),
    Nat.zero_le ((T + L) * q F ^ R.dim L D (wts F D g) B T)]

/-- **The auxiliary value is `GD (θ^{qⁿ NE} B_n^{d+1})`**. -/
theorem GD_aux {L ν D g B T n cdeg Kd TQ : ℕ}
    (hdn : R.dim L D (wts F D g) B T ≤ n) (hB : R.P.natDegree ≤ B)
    (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D) (hcdeg : ∀ b m, ((R.P.coeff b).coeff m).natDegree ≤ cdeg)
    (hK : ∀ W ∈ wts F D g, ∀ r ≤ R.dim L D (wts F D g) B T, (Kcan (F := F) r n W).natDegree ≤ Kd)
    (hTQ : ∀ r ≤ R.dim L D (wts F D g) B T, (twEval r (Qtot R.Q n g)).natDegree ≤ TQ) :
    GD R.L (X ^ (q F ^ n * BlockSystem.normExp KernelRel.rowBlock (R.card_row L D (wts F D g) B T) id) *
        R.rowDen D g B n (R.dim L D (wts F D g) B T) ^ R.dim L D (wts F D g) B T *
          R.rowDen D g B n (R.dim L D (wts F D g) B T))
      (R.dim L D (wts F D g) B T * R.Hrow Kd TQ cdeg D B g n (R.dim L D (wts F D g) B T) T L +
        R.Hrow Kd TQ cdeg D B g n (R.dim L D (wts F D g) B T) T L)
      (R.aux L ν D g (wts F D g) B T n) := by
  apply GD.neg
  apply GD.sum
  intro r _
  have hcof := BlockSystem.GD_coeffVecΩ (L := R.L) KernelRel.rowBlock
    (R.card_row L D (wts F D g) B T) id
    (fun n x r => R.normEntry L ν D g n x r) (Sum.inl none) n
    (fun x hx r => GD_matEntry (ν := ν) hdn hB hPdeg hcdeg hK hTQ x hx r) r
  exact hcof.mul (GD_alignedSum (Kd := Kd) hdn hB hPdeg hcdeg hTQ r)

end AlgKernelRel

end

end Carlitz
