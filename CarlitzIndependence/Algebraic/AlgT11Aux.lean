module

public import CarlitzIndependence.Algebraic.AlgTranslate
public import CarlitzIndependence.Kernels.T11Aux

@[expose] public section

/-! # The auxiliary value and its cancellation at algebraic arguments

Port of `Kernels/T11Aux`. With `S₀ = 1/D_n` and the early-error polynomials at the arguments
`α_i` (`errPolyΩ`), `G_{r,a,W} = [S^W] F_a^{(r)}(E_{r,n}(S))` (`t11G`). Lemma 3.2 at algebraic
arguments (`exists_expansionΩ'`) gives `Q_r^D G_{r,a,W} = K_{W,r}(n) Φ_{a,W}(θ^{q^r}) / b_{a,W}` with
`Φ_{a,W} ∈ Ω[U]` (Good, `r`-independent coefficients) and `0 ≠ b_{a,W} ∈ A`; then the weight-`Γ`
early part is an `r`-independent combination of the rows `(W, a, μ)` of (4.4) with coefficients
`κ_{(W,a,μ)} = θ^{-Λ_n} S₀^W Φ_{a,W,μ} / b_{a,W}` (`t11Coef`), and the cofactor vector of `y₀`
leaves `κ_{y₀} ∑_r M_{y₀,r} c'_r` (`sum_cof_t11EarlyLow`). The auxiliary value
`z_n = ∑_r c'_r C_r (P₀^{(r)}(x^{q^r}) - P₀^{(r)}(X_r))` splits into that term plus the early
terms of weight `> W*` and the late part (`t11Aux_eq`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] algebraAΩ algebraFΩ

omit [Fintype F] in
theorem algebraMap_polynomialMap (a : A F) :
    algebraMap (KInf F) (Ω F) (polynomialMap a) = algebraMap (A F) (Ω F) a :=
  (algebraMap_AΩ a).symm

omit [Fintype F] in
theorem thetaPow_eq (μ : ℕ) : AlgKernelRel.thetaPow (F := F) μ = thetaΩ ^ μ := by
  rw [AlgKernelRel.thetaPow, algebraMap_polynomialMap, map_pow, thetaΩ]

/-- `Φ(θ^{q^r}) = ∑_{μ ≤ T} Φ_μ (θ^μ)^{q^r}` for `deg Φ ≤ T`. -/
theorem twEvalΩ_eq_sum (r : ℕ) (Φ : Polynomial (Ω F)) {T : ℕ} (hT : Φ.natDegree ≤ T) :
    twEvalΩ r Φ = ∑ μ ∈ Finset.range (T + 1),
      Φ.coeff μ * AlgKernelRel.thetaPow (F := F) μ ^ (q F ^ r) := by
  rw [twEvalΩ, eval_eq_sum_range' (Nat.lt_succ_of_le hT)]
  exact Finset.sum_congr rfl fun μ _ => by rw [thetaPow_eq, ← pow_mul, ← pow_mul]; ring

namespace AlgKernelRel

variable (R : AlgKernelRel F) {Γ : Finset ℕ} {D T : ℕ}

/-- `G_{r,a,W} = [S^W] F_a^{(r)}(E_{r,n}(S))`. -/
def t11G (P₀ : MvPolynomial (Fin R.t) (A F)) (n g r : ℕ) (a : R.LowMono D) (W : ℕ) : Ω F :=
  (MvPolynomial.eval₂ (twistCoeffΩ r) (fun i => errPolyΩ (R.α i) (R.N i) R.Q n g r)
    (R.transCoeff P₀ fun i => (a.1 i : ℕ))).coeff W

/-- The column multiplier `C_r = θ^{-Λ_n} Q_r^D`. -/
def colMul (D g n r : ℕ) : Ω F :=
  (uΩ : Ω F) ^ (R.lam D g n) * QtwΩ (Qtot R.Q n g) r ^ D

/-- The coefficient `κ_{(W,a,μ)} = θ^{-Λ_n} S₀^W Φ_{a,W,μ} / b_{a,W}` of row `(W, a, μ)`. -/
def t11Coef (g n : ℕ) (Φ : R.LowMono D → ℕ → Polynomial (Ω F)) (bd : R.LowMono D → ℕ → A F)
    (y : R.T11Row Γ D T) : Ω F :=
  (uΩ : Ω F) ^ R.lam D g n * s0Ω n ^ y.1.1 *
    ((Φ y.2.1 y.1.1).coeff y.2.2 / algebraMap (A F) (Ω F) (bd y.2.1 y.1.1))

/-- The weight-`Γ` early part in column `r`. -/
def t11EarlyLow (P₀ : MvPolynomial (Fin R.t) (A F)) (Γ : Finset ℕ) (D g n r : ℕ) : Ω F :=
  R.colMul D g n r * ∑ a : R.LowMono D, R.mono D a (R.approx r n) *
    ∑ W ∈ Γ, R.t11G P₀ n g r a W * s0Ω n ^ W

theorem t11Entry_eq (n r : ℕ) (y : R.T11Row Γ D T) :
    R.t11Entry n y r = algebraMap (A F) (Ω F) (Kcan r n y.1.1) * R.mono D y.2.1 (R.approx r n) *
      thetaPow (y.2.2 : ℕ) ^ (q F ^ r) := by
  simp only [t11Entry, BlockSystem.entryΩ, KernelRel.t11Block, id, t11Norm]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, inv_pow, inv_mul_cancel₀
    (pow_ne_zero _ (uΩ_ne_zero (F := F))), one_mul]

/-- **** at algebraic arguments. -/
theorem sum_cof_t11EarlyLow (y₀ : R.T11Row Γ D T) (P₀ : MvPolynomial (Fin R.t) (A F))
    (g n : ℕ) (Φ : R.LowMono D → ℕ → Polynomial (Ω F)) (bd : R.LowMono D → ℕ → A F)
    (hΦ : ∀ a, ∀ W ∈ Γ, (Φ a W).natDegree ≤ T)
    (hexp : ∀ a, ∀ W ∈ Γ, ∀ r ≤ R.t11Dim Γ D T,
      QtwΩ (Qtot R.Q n g) r ^ D * R.t11G P₀ n g r a W =
        algebraMap (A F) (Ω F) (Kcan r n W) *
          (twEvalΩ r (Φ a W) / algebraMap (A F) (Ω F) (bd a W))) :
    ∑ r : Fin (R.t11Dim Γ D T + 1), R.t11Cof y₀ n r * R.t11EarlyLow P₀ Γ D g n r.val =
      R.t11Coef g n Φ bd y₀ *
        ∑ r : Fin (R.t11Dim Γ D T + 1), R.t11Entry n y₀ r.val * R.t11Cof y₀ n r := by
  classical
  have hcol : ∀ r : Fin (R.t11Dim Γ D T + 1), R.t11EarlyLow P₀ Γ D g n r.val =
      ∑ y : R.T11Row Γ D T, R.t11Coef g n Φ bd y * R.t11Entry n y r.val := by
    intro r
    have hr : r.val ≤ R.t11Dim Γ D T := Nat.lt_succ_iff.mp r.isLt
    have hterm : ∀ (W : {W // W ∈ Γ}) (a : R.LowMono D),
        R.colMul D g n r.val * (R.mono D a (R.approx r.val n) * (R.t11G P₀ n g r.val a W.1 *
          s0Ω n ^ W.1)) = ∑ μ : Fin (T + 1), R.t11Coef g n Φ bd (W, a, μ) *
            R.t11Entry n (W, a, μ) r.val := by
      intro W a
      have key := hexp a W.1 W.2 r.val hr
      rw [twEvalΩ_eq_sum r.val (Φ a W.1) (hΦ a W.1 W.2), Finset.sum_div] at key
      calc R.colMul D g n r.val * (R.mono D a (R.approx r.val n) * (R.t11G P₀ n g r.val a W.1 *
            s0Ω n ^ W.1))
          = (uΩ : Ω F) ^ R.lam D g n * s0Ω n ^ W.1 * R.mono D a (R.approx r.val n) *
              (QtwΩ (Qtot R.Q n g) r.val ^ D * R.t11G P₀ n g r.val a W.1) := by
            simp only [colMul]; ring
        _ = _ := by
            rw [key]
            erw [Finset.mul_sum, Finset.mul_sum, Finset.sum_range]
            apply Finset.sum_congr rfl
            intro μ _
            rw [t11Entry_eq]
            simp only [t11Coef]
            ring
    calc R.t11EarlyLow P₀ Γ D g n r.val
        = ∑ a : R.LowMono D, ∑ W : {W // W ∈ Γ}, R.colMul D g n r.val *
            (R.mono D a (R.approx r.val n) * (R.t11G P₀ n g r.val a W.1 * s0Ω n ^ W.1)) := by
          rw [t11EarlyLow]
          erw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          erw [Finset.mul_sum, ← Finset.sum_coe_sort Γ, Finset.mul_sum]
      _ = ∑ W : {W // W ∈ Γ}, ∑ a : R.LowMono D, ∑ μ : Fin (T + 1),
            R.t11Coef g n Φ bd (W, a, μ) * R.t11Entry n (W, a, μ) r.val := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro W _
          apply Finset.sum_congr rfl; intro a _
          exact hterm W a
      _ = _ := by simp only [Fintype.sum_prod_type]
  simp_rw [hcol, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single y₀]
  · apply Finset.sum_congr rfl
    intro r _
    ring
  · intro y _ hy
    have h := R.sum_t11Entry_mul_cof y₀ y hy n
    calc ∑ r : Fin (R.t11Dim Γ D T + 1),
          R.t11Cof y₀ n r * (R.t11Coef g n Φ bd y * R.t11Entry n y r.val)
        = R.t11Coef g n Φ bd y * ∑ r : Fin (R.t11Dim Γ D T + 1),
            R.t11Entry n y r.val * R.t11Cof y₀ n r := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
      _ = 0 := by rw [h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ y₀) h

/-- Lemma 3.2 (`IsKTΩ`) supplies the expansion data `(Φ, b)`. -/
theorem exists_t11Data (P₀ : MvPolynomial (Fin R.t) (A F)) {n g d T₃ H M : ℕ}
    (hkt : ∀ a : R.LowMono D, IsKTΩ R.L n d D T₃ H M (Qtot R.Q n g)
      (fun r => MvPolynomial.eval₂ (twistCoeffΩ r) (fun i => errPolyΩ (R.α i) (R.N i) R.Q n g r)
        (R.transCoeff P₀ fun i => (a.1 i : ℕ)))) :
    ∃ (Φ : R.LowMono D → ℕ → Polynomial (Ω F)) (bd : R.LowMono D → ℕ → A F),
      ∀ a W, W ≤ M → bd a W ≠ 0 ∧ (bd a W).natDegree ≤ H ∧ (Φ a W).natDegree ≤ T₃ ∧
        (∀ i, Good R.L H ((Φ a W).coeff i)) ∧ ∀ r ≤ d, QtwΩ (Qtot R.Q n g) r ^ D * R.t11G P₀ n g r a W =
          algebraMap (A F) (Ω F) (Kcan r n W) *
            (twEvalΩ r (Φ a W) / algebraMap (A F) (Ω F) (bd a W)) := by
  classical
  have h : ∀ (a : R.LowMono D) (W : ℕ), ∃ (Φ : Polynomial (Ω F)) (bd : A F), W ≤ M →
      bd ≠ 0 ∧ bd.natDegree ≤ H ∧ Φ.natDegree ≤ T₃ ∧ (∀ i, Good R.L H (Φ.coeff i)) ∧
        ∀ r ≤ d, QtwΩ (Qtot R.Q n g) r ^ D * R.t11G P₀ n g r a W =
          algebraMap (A F) (Ω F) (Kcan r n W) *
            (twEvalΩ r Φ / algebraMap (A F) (Ω F) bd) := by
    intro a W
    obtain ⟨-, v, hv⟩ := hkt a
    by_cases hW : W ≤ M
    · obtain ⟨hfr, hrel⟩ := hv W hW
      obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hvr⟩ := hfr
      refine ⟨Φ, b, fun _ => ⟨hb, hbd, hΦd, hΦc, fun r hr => ?_⟩⟩
      rw [← hvr r]
      exact hrel r hr
    · exact ⟨0, 0, fun h => absurd h hW⟩
  choose Φ bd hΦ using h
  exact ⟨Φ, bd, fun a W hW => hΦ a W hW⟩

/-- ** ⇒ a surviving index `μ`.** -/
theorem exists_coeff_ne_zero_of_t11G {Qt : Polynomial (A F)} {Φ : Polynomial (Ω F)} {bd : A F}
    {G : Ω F} {n W : ℕ} (hT : Φ.natDegree ≤ T)
    (h : QtwΩ Qt 0 ^ D * G = algebraMap (A F) (Ω F) (Kcan 0 n W) *
      (twEvalΩ 0 Φ / algebraMap (A F) (Ω F) bd))
    (hG : G ≠ 0) (hQ : QtwΩ Qt 0 ≠ 0) : ∃ μ : Fin (T + 1), Φ.coeff μ ≠ 0 := by
  by_contra hall
  push Not at hall
  have hΦ : Φ = 0 := by
    by_contra hne
    exact (leadingCoeff_ne_zero.mpr hne) (hall ⟨Φ.natDegree, Nat.lt_succ_of_le hT⟩)
  have : QtwΩ Qt 0 ^ D * G = 0 := by
    rw [h, hΦ]
    simp [twEvalΩ]
  exact (mul_ne_zero (pow_ne_zero _ hQ) hG) this

/-! ### The decomposition of the auxiliary value -/

/-- `P₀^{(r)}(X_r)`. -/
def pval (r n : ℕ) (P₀ : MvPolynomial (Fin R.t) (A F)) : Ω F := R.evalTw r (R.approx r n) P₀

/-- The early piece `P₀^{(r)}(X_r + E_r) - P₀^{(r)}(X_r)`. -/
def dEarly (g n r : ℕ) (P₀ : MvPolynomial (Fin R.t) (A F)) : Ω F :=
  R.evalTw r (fun i => R.approx r n i + R.early n g r i) P₀ - R.evalTw r (R.approx r n) P₀

/-- The late piece `P₀^{(r)}(x^{q^r}) - P₀^{(r)}(X_r + E_r)`. -/
def dLate (g n r : ℕ) (P₀ : MvPolynomial (Fin R.t) (A F)) : Ω F :=
  R.evalTw r (fun i => R.x i ^ (q F ^ r)) P₀ -
    R.evalTw r (fun i => R.approx r n i + R.early n g r i) P₀

/-- The early piece as a weight expansion at `S₀ = 1/D_n`. -/
theorem dEarly_eq_sum (g n r : ℕ) (P₀ : MvPolynomial (Fin R.t) (A F))
    (hPdeg : P₀.totalDegree ≤ D) :
    R.dEarly g n r P₀ = ∑ a : R.LowMono D, R.mono D a (R.approx r n) *
      ∑ W ∈ wts F D g, R.t11G P₀ n g r a W * s0Ω n ^ W := by
  rw [dEarly, R.evalTw_add_sub_trans, R.sum_transIdx_eq_sum_lowMonoΩ _ hPdeg
    (fun f G => (∏ i, R.approx r n i ^ f i) * R.evalTw r (R.early n g r) G)
    (fun f => by simp [evalTw])]
  apply Finset.sum_congr rfl
  intro a _
  rw [mono]
  congr 1
  rw [show R.early n g r = fun i => (errPolyΩ (R.α i) (R.N i) R.Q n g r).eval (s0Ω n) from rfl,
    ← R.eval_eval₂_twistCoeffΩ]
  exact eval_eq_sum_of_suppInΩ (suppInΩ_eval₂_errPolyΩ _ _ _ _ _ _ _ _
    ((R.totalDegree_transCoeff_le _ _).trans hPdeg) (R.constantCoeff_transCoeff _ _)) (s0Ω n)

/-- The early terms of weight greater than `W*`, in column `r`. -/
def t11EarlyHigh (P₀ : MvPolynomial (Fin R.t) (A F)) (D g Ws n r : ℕ) : Ω F :=
  R.colMul D g n r * ∑ a : R.LowMono D, R.mono D a (R.approx r n) *
    ∑ W ∈ (wts F D g).filter (fun W => ¬ W ≤ Ws), R.t11G P₀ n g r a W * s0Ω n ^ W

/-- The auxiliary value `z_n`. -/
def t11Aux (P₀ : MvPolynomial (Fin R.t) (A F)) (g Ws : ℕ)
    (y₀ : R.T11Row (KernelRel.lowWts F D g Ws) D T) (n : ℕ) : Ω F :=
  ∑ r : Fin (R.t11Dim (KernelRel.lowWts F D g Ws) D T + 1), R.t11Cof y₀ n r *
    (R.colMul D g n r.val * (R.evalTw r.val (fun i => R.x i ^ (q F ^ r.val)) P₀ -
      R.pval r.val n P₀))

/-- `z_n` is the surviving term plus the early-high and late remainders. -/
theorem t11Aux_eq (P₀ : MvPolynomial (Fin R.t) (A F)) (g Ws n : ℕ)
    (y₀ : R.T11Row (KernelRel.lowWts F D g Ws) D T) (hPdeg : P₀.totalDegree ≤ D)
    (Φ : R.LowMono D → ℕ → Polynomial (Ω F)) (bd : R.LowMono D → ℕ → A F)
    (hΦ : ∀ a, ∀ W ∈ KernelRel.lowWts F D g Ws, (Φ a W).natDegree ≤ T)
    (hexp : ∀ a, ∀ W ∈ KernelRel.lowWts F D g Ws,
      ∀ r ≤ R.t11Dim (KernelRel.lowWts F D g Ws) D T,
      QtwΩ (Qtot R.Q n g) r ^ D * R.t11G P₀ n g r a W =
        algebraMap (A F) (Ω F) (Kcan r n W) *
          (twEvalΩ r (Φ a W) / algebraMap (A F) (Ω F) (bd a W))) :
    R.t11Aux P₀ g Ws y₀ n =
      R.t11Coef g n Φ bd y₀ * ∑ r : Fin (R.t11Dim (KernelRel.lowWts F D g Ws) D T + 1),
        R.t11Entry n y₀ r.val * R.t11Cof y₀ n r +
      ∑ r : Fin (R.t11Dim (KernelRel.lowWts F D g Ws) D T + 1), R.t11Cof y₀ n r *
        (R.t11EarlyHigh P₀ D g Ws n r.val + R.colMul D g n r.val * R.dLate g n r.val P₀) := by
  rw [← R.sum_cof_t11EarlyLow y₀ P₀ g n Φ bd hΦ hexp, ← Finset.sum_add_distrib, t11Aux]
  apply Finset.sum_congr rfl
  intro r _
  rw [← mul_add]
  congr 1
  have hsplit : R.evalTw r.val (fun i => R.x i ^ (q F ^ r.val)) P₀ - R.pval r.val n P₀ =
      R.dEarly g n r.val P₀ + R.dLate g n r.val P₀ := by
    simp only [dEarly, dLate, pval]
    ring
  rw [hsplit, mul_add, ← add_assoc]
  congr 1
  rw [R.dEarly_eq_sum g n r.val P₀ hPdeg, t11EarlyLow, t11EarlyHigh, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_add]
  unfold KernelRel.lowWts
  rw [Finset.sum_filter_add_sum_filter_not]

end AlgKernelRel

end

end Carlitz
