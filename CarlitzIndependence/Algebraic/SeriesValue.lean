module

public import CarlitzIndependence.Algebraic.Complete
public import CarlitzIndependence.Kernels.KernelValue
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

/-! # Factorial series values at algebraic arguments

For `α ∈ Ω` and a kernel `R = N/Q` (with `Q(T_h) ≠ 0` for `h ≥ h₀`), the terms
`α^{q^h} N(T_h)/(Q(T_h) D_h)` tend to `0` in `Ω` (`tendsto_seriesTerm`): their norms are at most
`‖θ‖^c (‖α‖ ‖θ‖^{t_N - h})^{q^h}`. Since `Ω` is ultrametric and the finite subextension
`K_∞(α)` is complete, the series has a sum in `K_∞(α)` (`exists_hasSum_seriesTerm`); this
is `S_α(R)` of (`seriesValue`).
-/

namespace Carlitz

open Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

open scoped Carlitz

attribute [local instance] kInfNormedField ΩnormedField

/-- The `h`-th term `α^{q^h} N(T_h)/(Q(T_h) D_h)` in `Ω`. -/
def seriesTerm (α : Ω F) (N Q : Polynomial (A F)) (h : ℕ) : Ω F :=
  α ^ (q F ^ h) * algebraMap (KInf F) (Ω F) (kernelTerm N Q h)

omit [Fintype F] in
theorem norm_le_theta_zpow {x : KInf F} {m : ℤ} (h : w x ≤ exp m) :
    ‖x‖ ≤ ‖(theta : KInf F)‖ ^ m := by
  have hθ : (theta : KInf F) ≠ 0 := by
    intro h0; have := w_theta (F := F); rw [h0, map_zero] at this; exact exp_ne_zero this.symm
  rw [← norm_zpow]
  apply (Valued.toNormedField.norm_le_iff).mpr
  rw [map_zpow₀, w_theta, ← exp_zsmul, smul_eq_mul, mul_one]
  exact h

theorem tendsto_seriesTerm (α : Ω F) (N Q : Polynomial (A F)) :
    Tendsto (seriesTerm α N Q) atTop (𝓝 0) := by
  set r : ℝ := ‖(theta : KInf F)‖
  have hr : 1 < r := one_lt_norm_theta
  set c := coeffBound N
  set tN := N.natDegree
  -- the base `‖α‖ r^{tN - h}` is eventually at most `1/2`
  have hsmall : ∀ᶠ h : ℕ in atTop, ‖α‖ * r ^ ((tN : ℤ) - h) ≤ 1 / 2 := by
    have ht : Tendsto (fun h : ℕ => ‖α‖ * r ^ ((tN : ℤ) - h)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun h : ℕ => (r⁻¹) ^ h) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)
      have h2 := (h1.const_mul (‖α‖ * r ^ (tN : ℤ)))
      rw [mul_zero] at h2
      refine h2.congr fun h => ?_
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, mul_assoc, ← zpow_add₀ (by positivity)]
      ring_nf
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun h hh => hh.le
  -- the norm bound
  have hbound : ∀ᶠ h : ℕ in atTop, ‖seriesTerm α N Q h‖ ≤ r ^ (c : ℤ) * (1 / 2 : ℝ) ^ h := by
    filter_upwards [hsmall] with h hh
    have hk : ‖kernelTerm N Q h‖ ≤ r ^ ((c : ℤ) + ((tN : ℤ) - h) * (q F ^ h : ℕ)) := by
      by_cases hQ : Q.eval (Tpow F h) = 0
      · have : kernelTerm N Q h = 0 := by simp [kernelTerm, hQ]
        rw [this, norm_zero]; positivity
      · apply norm_le_theta_zpow
        refine (w_kernelTerm_le N Q h c tN (coeff_natDegree_le_coeffBound N) le_rfl hQ).trans ?_
        rw [exp_le_exp]
        push_cast
        ring_nf
        rfl
    rw [seriesTerm, norm_mul, norm_pow, spectralNorm_extends_w]
    have hq1 : (h : ℕ) ≤ q F ^ h := (Nat.lt_pow_self Fintype.one_lt_card).le
    calc ‖α‖ ^ (q F ^ h) * ‖kernelTerm N Q h‖
        ≤ ‖α‖ ^ (q F ^ h) * r ^ ((c : ℤ) + ((tN : ℤ) - h) * (q F ^ h : ℕ)) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = r ^ (c : ℤ) * (‖α‖ * r ^ ((tN : ℤ) - h)) ^ (q F ^ h) := by
          rw [zpow_add₀ (by positivity), mul_pow, ← zpow_natCast (r ^ ((tN : ℤ) - h)),
            ← zpow_mul]
          ring
      _ ≤ r ^ (c : ℤ) * (1 / 2) ^ (q F ^ h) := by
          gcongr
      _ ≤ r ^ (c : ℤ) * (1 / 2 : ℝ) ^ h :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hq1)
            (by positivity)
  refine squeeze_zero_norm' hbound ?_
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (r ^ (c : ℤ))
  rwa [mul_zero] at this

/-- **A2b.** The series `S_α(R)` converges in `Ω`, with sum in the complete field `K_∞(α)`. -/
theorem exists_hasSum_seriesTerm (α : Ω F) (N Q : Polynomial (A F)) :
    ∃ S ∈ IntermediateField.adjoin (KInf F) {α}, HasSum (seriesTerm α N Q) S := by
  classical
  set K := IntermediateField.adjoin (KInf F) {α}
  have hfin : FiniteDimensional (KInf F) K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
  have hK : IsComplete (K : Set (Ω F)) := isComplete_of_finiteDimensional K
  have hmem : ∀ h, seriesTerm α N Q h ∈ K := by
    intro h
    exact K.mul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _)
      (K.algebraMap_mem _)
  have hcauchy : CauchySeq fun s : Finset ℕ => ∑ h ∈ s, seriesTerm α N Q h :=
    NonarchimedeanAddGroup.cauchySeq_sum_of_tendsto_cofinite_zero
      (by simpa [Nat.cofinite_eq_atTop] using tendsto_seriesTerm α N Q)
  obtain ⟨S, hS, hlim⟩ := cauchySeq_tendsto_of_isComplete hK
    (fun s => K.sum_mem fun h _ => hmem h) hcauchy
  exact ⟨S, hS, hlim⟩

/-- **A2b.** The factorial series value `S_α(N/Q)` (starting at `h = 0`; terms with
`Q(T_h) = 0` vanish). -/
def seriesValue (α : Ω F) (N Q : Polynomial (A F)) : Ω F :=
  (exists_hasSum_seriesTerm α N Q).choose

theorem hasSum_seriesValue (α : Ω F) (N Q : Polynomial (A F)) :
    HasSum (seriesTerm α N Q) (seriesValue α N Q) :=
  (exists_hasSum_seriesTerm α N Q).choose_spec.2

theorem seriesValue_mem (α : Ω F) (N Q : Polynomial (A F)) :
    seriesValue α N Q ∈ IntermediateField.adjoin (KInf F) {α} :=
  (exists_hasSum_seriesTerm α N Q).choose_spec.1

end

end Carlitz
