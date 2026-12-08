module

public import CarlitzIndependence.Algebraic.AlgPeriodAux

@[expose] public section

/-! # Cancellation of early errors against low period coefficients at algebraic arguments

Port of `Kernels/PeriodCancel`: an `Ω`-twisted fraction times `f(θ)^{q^r}` is an
`r`-independent combination of the `θ^{μ q^r}` (`TwFracΩ.exists_mul_expand_le`); the exponential
entries are `K_{W,r}(n) X_r^a b_r^b θ^{μ q^r}` (`matEntry_exp`); `r`-independent combinations of
exponential rows are annihilated (`sum_cof_exp_comb`); hence the early errors cancel against the
low period coefficients (`early_low_eq_zero`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

theorem ιK_periodCoeffMap (r : ℕ) (f : A F) :
    AlgKernelRel.ιK (periodCoeffMap r f) =
      twEvalΩ r ((f.map (algebraMap F (A F))).map (algebraMap (A F) (Ω F))) := by
  rw [periodCoeffMap_eq_pow, ← map_pow, pow_q_pow_eq_eval, algebraMap_polynomialMap]
  exact algebraMap_twEval r _

theorem ιK_periodCoeffMap_X_pow (r μ : ℕ) :
    AlgKernelRel.ιK (periodCoeffMap r (X ^ μ : A F)) = AlgKernelRel.thetaPow (F := F) μ ^ (q F ^ r) := by
  rw [periodCoeffMap_eq_pow, map_pow]
  rfl

/-- A twisted fraction times `f(θ)^{q^r}` is an `r`-independent combination of the `θ^{μ q^r}`. -/
theorem TwFracΩ.exists_mul_expand_le {L : IntermediateField (k F) (Ω F)} {T H : ℕ}
    {v : ℕ → Ω F} (hv : TwFracΩ L T H v) (f : A F) {Lf : ℕ} (hf : f.natDegree ≤ Lf) :
    ∃ κ : ℕ → Ω F, ∀ r, v r * AlgKernelRel.ιK (periodCoeffMap r f) =
      ∑ μ ∈ Finset.range (T + Lf + 1), κ μ * AlgKernelRel.ιK (periodCoeffMap r (X ^ μ)) := by
  obtain ⟨Φ, b, hb, -, hΦd, -, hv⟩ := hv
  let f' := (f.map (algebraMap F (A F))).map (algebraMap (A F) (Ω F))
  let Ψ := Φ * f'
  have hΨ : Ψ.natDegree ≤ T + Lf := by
    refine (natDegree_mul_le).trans (Nat.add_le_add hΦd ?_)
    refine (natDegree_map_le).trans ?_
    rw [natDegree_map_eq_of_injective (algebraMap F (A F)).injective]
    exact hf
  refine ⟨fun μ => Ψ.coeff μ / algebraMap (A F) (Ω F) b, fun r => ?_⟩
  rw [hv, ιK_periodCoeffMap, div_mul_eq_mul_div]
  have : twEvalΩ r Φ * twEvalΩ r f' = twEvalΩ r Ψ := by
    simp only [twEvalΩ, Ψ, eval_mul]
  rw [this, twEvalΩ_eq_sum r Ψ hΨ, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro μ _
  rw [ιK_periodCoeffMap_X_pow]
  ring

namespace AlgKernelRel

variable (R : AlgKernelRel F) (L ν D g : ℕ) (Γ : Finset ℕ) (B T : ℕ)

theorem matEntry_exp (n r : ℕ) (W : {W // W ∈ Γ}) (a : R.LowMono D) (b : Fin (B + 1))
    (μ : Fin (T + 1)) :
    R.matEntry L ν D g Γ B T n (Sum.inr ⟨W, a, b, μ⟩) r =
      algebraMap (A F) (Ω F) (Kcan r n W.1) * R.mono D a (R.approx r n) *
        ιK (prefixPow (F := F) n r) ^ (b : ℕ) * ιK (periodCoeffMap r (X ^ (μ : ℕ))) := by
  simp only [matEntry, BlockSystem.entryΩ, KernelRel.rowBlock, id, normEntry,
    ιK_periodCoeffMap_X_pow]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (uΩ_ne_zero (F := F))), one_mul]

theorem sum_cof_exp_comb (n : ℕ) (κ : R.ERow Γ D B T → Ω F)
    (Z : ℕ → Ω F) (hZ : ∀ r : Fin (R.dim L D Γ B T + 1),
      Z r.val = ∑ y, κ y * R.matEntry L ν D g Γ B T n (Sum.inr y) r.val) :
    ∑ r : Fin (R.dim L D Γ B T + 1), R.cof L ν D g Γ B T n r * Z r.val = 0 := by
  simp_rw [hZ, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y _
  have h := R.sum_matEntry_mul_cof L ν D g Γ B T (Sum.inr y) (by simp) n
  calc ∑ r : Fin (R.dim L D Γ B T + 1),
        R.cof L ν D g Γ B T n r * (κ y * R.matEntry L ν D g Γ B T n (Sum.inr y) r.val)
      = κ y * ∑ r : Fin (R.dim L D Γ B T + 1),
          (R.matEntry L ν D g Γ B T n (Sum.inr y) r.val * R.cof L ν D g Γ B T n r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
    _ = 0 := by rw [h, mul_zero]

/-- **Cancellation of the early errors against the low period coefficients** at algebraic
arguments. -/
theorem early_low_eq_zero (n : ℕ) {T₃ H : ℕ}
    (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D) (hB : R.P.natDegree ≤ B)
    (hlow : ∀ l < ν, ∀ b ∈ R.P.support, (periodCoeff F b l).natDegree ≤ L)
    (hT : T₃ + L ≤ T)
    (hkt : ∀ (b : ℕ) (a : R.LowMono D), IsKTΩ R.L n (R.dim L D (wts F D g) B T) D T₃ H
      (D * q F ^ g) (Qtot R.Q n g) (fun r => MvPolynomial.eval₂ (twistCoeffΩ r)
        (fun i => errPolyΩ (R.α i) (R.N i) R.Q n g r)
          (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ)))) :
    ∑ r : Fin (R.dim L D (wts F D g) B T + 1), R.cof L ν D g (wts F D g) B T n r *
      (R.colMul D g n r.val * ∑ b ∈ R.P.support,
        (R.evalTw r.val (fun i => R.approx r.val n i + R.early n g r.val i) (R.P.coeff b) -
          R.evalTw r.val (R.approx r.val n) (R.P.coeff b)) * ιK (prefixPow (F := F) n r.val) ^ b *
            ∑ l ∈ Finset.range ν, ιK (periodTerm (F := F) b r.val n l)) = 0 := by
  classical
  let Γ := wts F D g
  let S₀ : Ω F := s0Ω n
  let Λ := R.lam D g n
  let K := T₃ + L + 1
  unfold IsKTΩ at hkt
  choose hz v hv using hkt
  have hexp : ∀ (b : ℕ) (a : R.LowMono D) (W l : ℕ), ∃ κ : ℕ → Ω F,
      W ≤ D * q F ^ g → (periodCoeff F b l).natDegree ≤ L → ∀ r,
        v b a W r * ιK (periodCoeffMap r (periodCoeff F b l)) =
          ∑ μ ∈ Finset.range K, κ μ * ιK (periodCoeffMap r (X ^ μ)) := by
    intro b a W l
    by_cases h : W ≤ D * q F ^ g ∧ (periodCoeff F b l).natDegree ≤ L
    · obtain ⟨κ, hκ⟩ := TwFracΩ.exists_mul_expand_le (hv b a W h.1).1 (periodCoeff F b l) h.2
      exact ⟨κ, fun _ _ => hκ⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c hc using hexp
  let term (r b : ℕ) (a : R.LowMono D) (W μ l : ℕ) : Ω F :=
    (uΩ : Ω F) ^ Λ * ((uΩ : Ω F) ^ (scale F n * l) * (S₀ ^ W * c b a W l μ)) *
      (algebraMap (A F) (Ω F) (Kcan r n W) * R.mono D a (R.approx r n) *
        ιK (prefixPow (F := F) n r) ^ b * ιK (periodCoeffMap r (X ^ μ)))
  let κ : R.ERow Γ D B T → Ω F := fun y =>
    if (y.2.2.1 : ℕ) ∈ R.P.support then
      ∑ l ∈ Finset.range ν, (uΩ : Ω F) ^ Λ * ((uΩ : Ω F) ^ (scale F n * l) *
        (S₀ ^ y.1.1 * (if (y.2.2.2 : ℕ) < K then c y.2.2.1 y.2.1 y.1.1 l y.2.2.2 else 0)))
    else 0
  let Z : ℕ → Ω F := fun r' => R.colMul D g n r' * ∑ b ∈ R.P.support,
    (R.evalTw r' (fun i => R.approx r' n i + R.early n g r' i) (R.P.coeff b) -
      R.evalTw r' (R.approx r' n) (R.P.coeff b)) * ιK (prefixPow (F := F) n r') ^ b *
        ∑ l ∈ Finset.range ν, ιK (periodTerm (F := F) b r' n l)
  refine R.sum_cof_exp_comb L ν D g Γ B T n κ Z (fun r => ?_)
  have hr : r.val ≤ R.dim L D Γ B T := Nat.lt_succ_iff.mp r.isLt
  have hleft : Z r.val =
      ∑ b ∈ R.P.support, ∑ a : R.LowMono D, ∑ W ∈ Γ, ∑ μ ∈ Finset.range K,
        ∑ l ∈ Finset.range ν, term r.val b a W μ l := by
    simp only [Z]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hdiff : R.evalTw r.val (fun i => R.approx r.val n i + R.early n g r.val i)
        (R.P.coeff b) - R.evalTw r.val (R.approx r.val n) (R.P.coeff b) =
        ∑ a : R.LowMono D, (∏ i, R.approx r.val n i ^ (a.1 i : ℕ)) *
          ∑ W ∈ Γ, (MvPolynomial.eval₂ (twistCoeffΩ r.val)
            (fun i => errPolyΩ (R.α i) (R.N i) R.Q n g r.val)
            (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ))).coeff W * S₀ ^ W := by
      rw [R.evalTw_add_sub_trans, R.sum_transIdx_eq_sum_lowMonoΩ _ (hPdeg b)
        (fun f G => (∏ i, R.approx r.val n i ^ f i) * R.evalTw r.val (R.early n g r.val) G)
        (fun f => by simp [evalTw])]
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      rw [show R.early n g r.val = fun i => (errPolyΩ (R.α i) (R.N i) R.Q n g r.val).eval S₀
        from rfl, ← R.eval_eval₂_twistCoeffΩ]
      exact eval_eq_sum_of_suppInΩ (suppInΩ_eval₂_errPolyΩ _ _ _ _ _ _ _ _
        ((R.totalDegree_transCoeff_le _ _).trans (hPdeg b)) (R.constantCoeff_transCoeff _ _)) S₀
    rw [hdiff]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro W hW
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    have hWle : W ≤ D * q F ^ g := le_of_mem_wts hW
    have hdeg : (periodCoeff F b l).natDegree ≤ L := hlow l (Finset.mem_range.mp hl) b hb
    have key := (hv b a W hWle).2 r.val hr
    have hcc := hc b a W l hWle hdeg r.val
    calc R.colMul D g n r.val * ((∏ i, R.approx r.val n i ^ (a.1 i : ℕ)) *
          ((MvPolynomial.eval₂ (twistCoeffΩ r.val)
            (fun i => errPolyΩ (R.α i) (R.N i) R.Q n g r.val)
            (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ))).coeff W * S₀ ^ W) *
          ιK (prefixPow (F := F) n r.val) ^ b * ιK (periodTerm (F := F) b r.val n l))
        = (uΩ : Ω F) ^ Λ * (QtwΩ (Qtot R.Q n g) r.val ^ D *
            (MvPolynomial.eval₂ (twistCoeffΩ r.val)
              (fun i => errPolyΩ (R.α i) (R.N i) R.Q n g r.val)
              (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ))).coeff W) *
          (S₀ ^ W * (∏ i, R.approx r.val n i ^ (a.1 i : ℕ)) * ιK (prefixPow (F := F) n r.val) ^ b *
            (uΩ : Ω F) ^ (scale F n * l) * ιK (periodCoeffMap r.val (periodCoeff F b l))) := by
          simp only [colMul, periodTerm, map_mul, map_pow, Λ, uΩ]
          ring
      _ = (uΩ : Ω F) ^ Λ * algebraMap (A F) (Ω F) (Kcan r.val n W) *
          (S₀ ^ W * (∏ i, R.approx r.val n i ^ (a.1 i : ℕ)) * ιK (prefixPow (F := F) n r.val) ^ b *
            (uΩ : Ω F) ^ (scale F n * l)) *
          (v b a W r.val * ιK (periodCoeffMap r.val (periodCoeff F b l))) := by
          rw [key]
          ring
      _ = ∑ μ ∈ Finset.range K, term r.val b a W μ l := by
          rw [hcc, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro μ _
          simp only [term, mono]
          ring
  have hright : ∑ y, κ y * R.matEntry L ν D g Γ B T n (Sum.inr y) r.val =
      ∑ b ∈ R.P.support, ∑ a : R.LowMono D, ∑ W ∈ Γ, ∑ μ ∈ Finset.range K,
        ∑ l ∈ Finset.range ν, term r.val b a W μ l := by
    have hsupp : ∀ b ∈ R.P.support, b ≤ B := fun b hb =>
      (le_natDegree_of_mem_supp b hb).trans hB
    rw [KernelRel.sum_reorder5]
    simp only [Fintype.sum_prod_type]
    rw [← Finset.sum_coe_sort Γ]
    apply Finset.sum_congr rfl
    intro W _
    apply Finset.sum_congr rfl
    intro a _
    rw [← KernelRel.sum_fin_ite_mem R.P.support B hsupp]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : (b : ℕ) ∈ R.P.support
    · simp only [hb, ↓reduceIte]
      rw [← KernelRel.sum_fin_ite_lt K T (by omega)]
      apply Finset.sum_congr rfl
      intro μ _
      rw [matEntry_exp]
      by_cases hμ : (μ : ℕ) < K
      · simp only [κ, hb, hμ, ↓reduceIte, Finset.sum_mul, term]
      · simp only [κ, hb, hμ, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_mul]
    · simp only [κ, hb, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  rw [hleft, hright]

end AlgKernelRel

end

end Carlitz
