module

public import CarlitzIndependence.Algebraic.AlgCorollary64
public import CarlitzIndependence.Period.PeriodRelation

@[expose] public section

/-! # Π2 · `e_C(π̃) = 0` and the unconditional Corollary 8

Let `ρ ∈ Ω` with `ρ^{q-1} = -θ` (a nonzero `θ`-torsion point of the Carlitz module:
`φ_θ(ρ) = θρ + ρ^q = 0`) and `π̃ = θρ/H` (the product normalization, as in
`Period/FundamentalPeriod`: `π̃ = -ρ^q/H`).

* `expΩ_rho_div_H`: `e_C(ρ/H) = ρ`, from the period relation `∑_h (-θ)^{s_h}/(D_h H^{q^h}) = 1`
  (`hasSum_periodRelTerm`, Lagrange interpolation at the nodes `θ^{q^j}`), since
  `(ρ/H)^{q^h}/D_h = ρ · (-θ)^{s_h}/(D_h H^{q^h})`.
* `expΩ_carlitzPeriod`: `e_C(π̃) = e_C(θ · ρ/H) = θρ + ρ^q = 0` (functional equation).
* `corollary64_carlitzPeriod`: Corollary 8 for `π̃`, with no hypothesis.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ


/-- `s_h = 1 + q + ⋯ + q^{h-1}`. -/
def sq (h : ℕ) : ℕ := ∑ i ∈ Finset.range h, q F ^ i

theorem sq_mul (h : ℕ) : (q F - 1) * sq (F := F) h = q F ^ h - 1 := by
  have hq : 1 ≤ q F := Fintype.card_pos
  induction h with
  | zero => simp [sq]
  | succ h ih =>
    rw [sq, Finset.sum_range_succ, ← sq, mul_add, ih, pow_succ]
    have h1 : 1 ≤ q F ^ h := Nat.one_le_pow _ _ hq
    have h2 : 1 ≤ q F ^ h * q F := Nat.one_le_iff_ne_zero.mpr (by positivity)
    zify [hq, h1, h2]
    ring

theorem neg_one_pow_sq (h : ℕ) : (-1 : KInf F) ^ sq (F := F) h = (-1) ^ h := by
  rw [sq, ← Finset.prod_pow_eq_pow_sum]
  have : ∀ i, (-1 : KInf F) ^ (q F ^ i) = -1 := fun i => by
    rw [← frobKInf_apply, map_neg, map_one]
  simp only [this, Finset.prod_const, Finset.card_range]

/-- The Lagrange head in closed form: `∏_{j<h} x_j/(x_j - x_h) · D_h = (-θ)^{s_h}`. -/
theorem lagHead_mul_D (h : ℕ) :
    lagHead (F := F) h * polynomialMap (D (Fq := F) h) = (-theta) ^ sq (F := F) h := by
  have hD : polynomialMap (D (Fq := F) h) = ∏ j ∈ Finset.range h, (xT (F := F) h - xT j) := by
    rw [D_eq_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_sub, polynomialMap_Tpow, polynomialMap_Tpow]
    rfl
  have hD0 : polynomialMap (D (Fq := F) h) ≠ 0 := polynomialMap_ne_zero (D_ne_zero Fintype.one_lt_card h)
  have hden : ∏ j ∈ Finset.range h, (xT (F := F) j - xT h) =
      (-1) ^ h * polynomialMap (D (Fq := F) h) := by
    calc ∏ j ∈ Finset.range h, (xT (F := F) j - xT h)
        = ∏ j ∈ Finset.range h, ((-1) * (xT (F := F) h - xT j)) :=
          Finset.prod_congr rfl fun j _ => by ring
      _ = (-1) ^ h * polynomialMap (D (Fq := F) h) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hD]
  have hnum : ∏ j ∈ Finset.range h, xT (F := F) j = theta ^ sq (F := F) h := by
    rw [sq, ← Finset.prod_pow_eq_pow_sum]; rfl
  have hs : ((-1 : KInf F) ^ h)⁻¹ = (-1) ^ h := by rw [← inv_pow, inv_neg, inv_one]
  rw [lagHead, Finset.prod_div_distrib, hnum, hden, neg_pow (theta : KInf F), neg_one_pow_sq,
    div_mul_eq_mul_div, mul_comm ((-1 : KInf F) ^ h), ← div_div, mul_div_cancel_right₀ _ hD0,
    div_eq_mul_inv, hs, mul_comm]

omit [Fintype F] in
theorem thetaΩ_eq : thetaΩ (F := F) = algebraMap (KInf F) (Ω F) theta := by
  rw [thetaΩ, algebraMap_AΩ]
  simp [polynomialMap]

theorem expTermΩ_rho {ρ : Ω F} (hρ : ρ ^ (q F - 1) = -thetaΩ) (h : ℕ) :
    expTermΩ (ρ / AlgKernelRel.ιK (H (F := F))) h =
      ρ * algebraMap (KInf F) (Ω F) (periodRelTerm h) := by
  have hq : 1 ≤ q F := Fintype.card_pos
  have hH : AlgKernelRel.ιK (H (F := F)) ≠ 0 := (_root_.map_ne_zero _).mpr H_ne_zero
  have hD : algebraMap (KInf F) (Ω F) (polynomialMap (D (Fq := F) h)) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (polynomialMap_ne_zero (D_ne_zero Fintype.one_lt_card h))
  have hρpow : ρ ^ (q F ^ h) = ρ * algebraMap (KInf F) (Ω F) ((-theta) ^ sq (F := F) h) := by
    have h1 : q F ^ h = (q F - 1) * sq (F := F) h + 1 := by
      rw [sq_mul]; have := Nat.one_le_pow h _ hq; omega
    rw [h1, pow_succ, pow_mul, hρ, thetaΩ_eq, ← map_neg, ← map_pow, mul_comm]
  rw [expTermΩ, div_pow, hρpow, periodRelTerm, ← lagHead_mul_D, algebraMap_AΩ]
  simp only [map_mul, map_inv₀, map_pow]
  change _ = ρ * (algebraMap (KInf F) (Ω F) (lagHead h) *
    (AlgKernelRel.ιK (H (F := F)) ^ q F ^ h)⁻¹)
  field_simp

/-- **`e_C(ρ/H) = ρ`.** -/
theorem expΩ_rho_div_H {ρ : Ω F} (hρ : ρ ^ (q F - 1) = -thetaΩ) :
    expΩ (ρ / AlgKernelRel.ιK (H (F := F))) = ρ := by
  have h1 := (hasSum_periodRelTerm (F := F)).map (algebraMap (KInf F) (Ω F)).toAddMonoidHom
    (continuous_algebraMap_KInf (F := F))
  have h2 : HasSum (fun h => ρ * algebraMap (KInf F) (Ω F) (periodRelTerm h)) ρ := by
    simpa using h1.mul_left ρ
  refine (hasSum_expΩ _).unique (h2.congr_fun fun h => ?_)
  exact expTermΩ_rho hρ h

/-- **Π2 · `e_C(π̃) = 0`** for `π̃ = θρ/H`. -/
theorem expΩ_carlitzPeriod {ρ : Ω F} (hρ : ρ ^ (q F - 1) = -thetaΩ) :
    expΩ (thetaΩ * ρ / AlgKernelRel.ιK (H (F := F))) = 0 := by
  have hq : 1 ≤ q F := Fintype.card_pos
  rw [mul_div_assoc, expΩ_theta_mul, expΩ_rho_div_H hρ]
  have : ρ ^ q F = ρ * ρ ^ (q F - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [this, hρ]
  ring

theorem exists_rho : ∃ ρ : Ω F, ρ ^ (q F - 1) = -thetaΩ :=
  IsAlgClosed.exists_pow_nat_eq _ (by have : 1 < q F := Fintype.one_lt_card; omega)

open Classical in
/-- **Corollary 8 for the Carlitz period** `π̃ = θρ/H`, unconditionally. -/
theorem corollary64_carlitzPeriod {t : ℕ} (α : Fin t → Ω F) (hα : ∀ i, IsIntegral (k F) (α i))
    (c : Fin t → k F) {ρ : Ω F} (hρ : ρ ^ (q F - 1) = -thetaΩ) :
    Algebra.trdeg (k F) (IntermediateField.adjoin (k F) (Set.range (Sum.elim
        (fun i => α i + algebraMap (k F) (Ω F) (c i) *
          (thetaΩ * ρ / AlgKernelRel.ιK (H (F := F))))
        (fun i => expΩ (α i + algebraMap (k F) (Ω F) (c i) *
          (thetaΩ * ρ / AlgKernelRel.ιK (H (F := F)))))))) =
      ((Module.finrank (k F) (Submodule.span (k F) (Set.range α)) +
        if ∃ i, c i ≠ 0 then 1 else 0 : ℕ) : Cardinal) := by
  classical
  have hq : 1 < q F := Fintype.one_lt_card
  have hH : AlgKernelRel.ιK (H (F := F)) ≠ 0 := (_root_.map_ne_zero _).mpr H_ne_zero
  have hθ : thetaΩ (F := F) ≠ 0 := algebraMap_AΩ_ne_zero X_ne_zero
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), eq_comm, neg_eq_zero] at hρ
    exact hθ hρ
  have hθalg : IsAlgebraic (k F) (thetaΩ (F := F)) := by
    rw [thetaΩ, IsScalarTower.algebraMap_apply (A F) (k F) (Ω F)]
    exact isAlgebraic_algebraMap _
  have hρalg : IsAlgebraic (k F) ρ := by
    refine ⟨X ^ (q F - 1) + C (algebraMap (A F) (k F) Polynomial.X), ?_, ?_⟩
    · intro h0
      have := congrArg (fun p => p.coeff (q F - 1)) h0
      simp only [coeff_add, coeff_X_pow_self, coeff_C, coeff_zero] at this
      simp [show q F - 1 ≠ 0 by omega] at this
    · rw [map_add, map_pow, aeval_X, aeval_C, hρ, ← IsScalarTower.algebraMap_apply]
      simp [thetaΩ]
  have hγ : IsAlgebraic (k F) (thetaΩ (F := F) * ρ) := by
    rw [← mem_algebraicClosure_iff] at hθalg hρalg ⊢
    exact mul_mem hθalg hρalg
  exact corollary64 α hα c (expΩ_carlitzPeriod hρ) hγ (mul_ne_zero hθ hρ0)
    (div_mul_cancel₀ _ hH)

end

end Carlitz
