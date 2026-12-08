module

public import CarlitzIndependence.Algebraic.A11Aux
public import CarlitzIndependence.Algebraic.AlgT11Rest

@[expose] public section

/-! # Remainder bounds with `η`-kernels and relations over `B`

Port of `AlgT11Rest`: the Lipschitz bound for `p^{φ_r}` (`norm_evalTwη_sub_le`), the late piece
(`norm_dLateη_le`), the size of `C_r G_{r,a,W}` (`norm_colMul_Gη_le`), the early-high remainder
(`norm_earlyHighη_le`) and Lemma 3.2 uniformly in `n` (`exists_uniform_expansionη`), the
relation coefficients entering through `η`-coordinates `co` (`C(ιB c^{q^r}) = twCη (co c) r`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

namespace AlgKernelRelη

variable (R : AlgKernelRelη F) {Rc : Type*} [CommRing Rc] (ιB : Rc →+* Ω F) {D T : ℕ}

/-- Lipschitz bound for `p^{φ_r}`. -/
theorem norm_evalTwη_sub_le (r : ℕ) (p : MvPolynomial (Fin R.t) Rc) {N : ℕ}
    (hN : p.totalDegree ≤ N) {K Y δ : ℤ} (hY : 0 ≤ Y)
    (hK : ∀ m ∈ p.support, ‖φr ιB r (p.coeff m)‖ ≤ rho F ^ K)
    (y z : Fin R.t → Ω F) (hy : ∀ i, ‖y i‖ ≤ rho F ^ Y) (hz : ∀ i, ‖z i‖ ≤ rho F ^ Y)
    (hyz : ∀ i, ‖y i - z i‖ ≤ rho F ^ δ) :
    ‖R.evalTwη ιB r y p - R.evalTwη ιB r z p‖ ≤ rho F ^ (K + ((R.t + 1) * N : ℕ) * Y + δ) := by
  classical
  rw [evalTwη, evalTwη, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, ← Finset.sum_sub_distrib]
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
theorem norm_dLateη_le {n r N g : ℕ} (P₀ : MvPolynomial (Fin R.t) Rc)
    (hN : P₀.totalDegree ≤ N) {K : ℤ} (hK : ∀ m ∈ P₀.support, ‖φr ιB r (P₀.coeff m)‖ ≤ rho F ^ K)
    {Y δ δ' : ℤ} (hY : 0 ≤ Y) (hδ : δ ≤ Y) (hx : ∀ i, ‖R.x i ^ (q F ^ r)‖ ≤ rho F ^ Y)
    (hX : ∀ i, ‖R.approx r n i‖ ≤ rho F ^ Y) (he : ∀ i, ‖R.early n g r i‖ ≤ rho F ^ δ)
    (hl : ∀ i, ‖R.late n g r i‖ ≤ rho F ^ δ') :
    ‖R.dLateη ιB g n r P₀‖ ≤ rho F ^ (K + ((R.t + 1) * N : ℕ) * Y + δ') := by
  have hXe (i : Fin R.t) : ‖R.approx r n i + R.early n g r i‖ ≤ rho F ^ Y :=
    (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hX i) ((he i).trans (rho_zpow_le_rho_zpow hδ)))
  exact R.norm_evalTwη_sub_le ιB r P₀ hN hY hK _ _ hx hXe (fun i => by
    have : R.x i ^ (q F ^ r) - (R.approx r n i + R.early n g r i) = R.late n g r i := by
      rw [R.x_pow_eq r n g i]; ring
    rw [this]; exact hl i)

/-- `‖∑_l Φ_l(θ^{q^r}) η_l^{q^r}‖ ≤ ρ^{H + T q^r + Hη q^r}`. -/
theorem norm_twEval_eta_le (r : ℕ) {Φ : Fin R.E.m → Polynomial (Ω F)} {H : ℕ}
    (hT : ∀ l, (Φ l).natDegree ≤ T) (hH : ∀ l i, Good R.L H ((Φ l).coeff i)) :
    ‖∑ l, twEvalΩ r (Φ l) * R.E.η l ^ (q F ^ r)‖ ≤
      rho F ^ ((H + T * q F ^ r + R.E.Hη * q F ^ r : ℕ) : ℤ) := by
  apply norm_sum_le_rho_zpow
  intro l _
  rw [norm_mul]
  have h1 := R.aux.norm_twEvalΩ_le r (T := T) (hT l) (hH l)
  have h2 : ‖R.E.η l ^ (q F ^ r)‖ ≤ rho F ^ ((R.E.Hη * q F ^ r : ℕ) : ℤ) := by
    rw [norm_pow]
    have h := (R.E.good l).norm_le
    rw [zpow_natCast] at h
    calc ‖R.E.η l‖ ^ q F ^ r ≤ (rho F ^ R.E.Hη) ^ q F ^ r := pow_le_pow_left₀ (norm_nonneg _) h _
      _ = _ := by rw [← pow_mul, zpow_natCast]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (rho_zpow_pos _).le).trans ?_
  rw [← zpow_add₀ rho_pos.ne']
  exact rho_zpow_le_rho_zpow (by push_cast; linarith)

/-- **The size of `C_r G_{r,a,W}`.** -/
theorem norm_colMul_Gη_le (P₀ : MvPolynomial (Fin R.t) Rc) {g n r W H : ℕ}
    {a : R.kr.LowMono D} {Φ : Fin R.E.m → Polynomial (Ω F)} {bd : A F}
    (hb : bd ≠ 0) (hT : ∀ l, (Φ l).natDegree ≤ T) (hH : ∀ l i, Good R.L H ((Φ l).coeff i))
    (hexp : QtwΩ (Qtot R.Q n g) r ^ D * R.Gη ιB P₀ n g r a W =
      algebraMap (A F) (Ω F) (Kcan r n W) *
        ((∑ l, twEvalΩ r (Φ l) * R.E.η l ^ (q F ^ r)) / algebraMap (A F) (Ω F) bd))
    {KW : ℤ} (hK : ‖algebraMap (A F) (Ω F) (Kcan (F := F) r n W)‖ ≤ rho F ^ KW) :
    ‖R.colMulη D g n r * R.Gη ιB P₀ n g r a W‖ ≤
      rho F ^ (KW + ((H + T * q F ^ r + R.E.Hη * q F ^ r : ℕ) : ℤ)) := by
  have hcol : R.colMulη D g n r * R.Gη ιB P₀ n g r a W =
      (uΩ : Ω F) ^ R.kr.lam D g n * (QtwΩ (Qtot R.Q n g) r ^ D * R.Gη ιB P₀ n g r a W) := by
    simp only [colMulη]; ring
  have hu : ‖(uΩ : Ω F) ^ R.kr.lam D g n‖ ≤ 1 := by
    rw [norm_pow, norm_uΩ]
    exact pow_le_one₀ (rho_zpow_pos _).le
      (by rw [← zpow_zero (rho F)]; exact rho_zpow_le_rho_zpow (by norm_num))
  have hbd : 1 ≤ ‖algebraMap (A F) (Ω F) bd‖ := one_le_norm_algebraMap_A hb
  have hfrac : ‖(∑ l, twEvalΩ r (Φ l) * R.E.η l ^ (q F ^ r)) / algebraMap (A F) (Ω F) bd‖ ≤
      rho F ^ ((H + T * q F ^ r + R.E.Hη * q F ^ r : ℕ) : ℤ) := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hbd).trans (R.norm_twEval_eta_le r hT hH)
  rw [hcol, hexp, norm_mul, norm_mul, zpow_add₀ rho_pos.ne']
  calc ‖(uΩ : Ω F) ^ R.kr.lam D g n‖ * (‖algebraMap (A F) (Ω F) (Kcan r n W)‖ *
        ‖(∑ l, twEvalΩ r (Φ l) * R.E.η l ^ (q F ^ r)) / algebraMap (A F) (Ω F) bd‖)
      ≤ 1 * (rho F ^ KW * rho F ^ ((H + T * q F ^ r + R.E.Hη * q F ^ r : ℕ) : ℤ)) :=
        mul_le_mul hu (mul_le_mul hK hfrac (norm_nonneg _) (rho_zpow_pos _).le)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = _ := one_mul _

/-- **The early-high remainder.** -/
theorem norm_earlyHighη_le (P₀ : MvPolynomial (Fin R.t) Rc) {g Ws n r : ℕ} {Cg Cx : ℤ}
    (hG : ∀ a : R.kr.LowMono D, ∀ W ∈ (wts F D g).filter (fun W => ¬ W ≤ Ws),
      ‖R.colMulη D g n r * R.Gη ιB P₀ n g r a W‖ ≤ rho F ^ Cg)
    (hX : ∀ a : R.kr.LowMono D, ‖R.monoη D a (R.approx r n)‖ ≤ rho F ^ Cx) :
    ‖R.earlyHighη ιB P₀ D g Ws n r‖ ≤
      rho F ^ (Cx + Cg - (((Ws + 1) * (n * q F ^ n) : ℕ) : ℤ)) := by
  rw [earlyHighη, Finset.mul_sum]
  apply norm_sum_le_rho_zpow
  intro a _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply norm_sum_le_rho_zpow
  intro W hW
  have hWs : Ws + 1 ≤ W := by
    have := (Finset.mem_filter.mp hW).2
    omega
  have hterm : R.colMulη D g n r * (R.monoη D a (R.approx r n) *
      (R.Gη ιB P₀ n g r a W * AlgKernelRel.s0Ω n ^ W)) =
      R.monoη D a (R.approx r n) * (R.colMulη D g n r * R.Gη ιB P₀ n g r a W) *
        AlgKernelRel.s0Ω n ^ W := by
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

/-- **Lemma 3.2 uniformly in `n`**, relation coefficients in `η`-coordinates. -/
theorem exists_uniform_expansionη (P₀ : MvPolynomial (Fin R.t) Rc) (g d : ℕ)
    (hP : P₀.totalDegree ≤ D) (co : Rc → Fin R.E.m → A F)
    (hco : ∀ c r, Polynomial.C (ιB c ^ (q F ^ r)) = twCη R.E (co c) r) {cdeg cbN : ℕ}
    (hcdeg : ∀ (a : R.kr.LowMono D) s l,
      (co ((TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).coeff s) l).natDegree ≤ cdeg)
    (hcbN : ∀ i l, coeffBound (R.Nη i l) ≤ cbN) :
    ∃ c : ℕ, ∀ n ≥ R.h₀ + d, ∀ a : R.kr.LowMono D,
      IsKTηΩ R.E n d D (expDegη F D g cdeg cbN (coeffBound R.Q) R.E.Tc) (c * q F ^ n)
        (D * q F ^ g) (Qtot R.Q n g) (fun r => MvPolynomial.eval₂ (Polynomial.C.comp (φr ιB r))
          (fun i => errPolyηΩ R.E (R.α i) (R.Nη i) R.Q n g r)
          (TransG.transCoeffG P₀ fun i => (a.1 i : ℕ))) := by
  classical
  have h (a : R.kr.LowMono D) := by
    set G := TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)
    have hS : ∀ s ∈ G.support, ∑ i ∈ s.support, s i ≤ D := fun s hs => by
      have := (MvPolynomial.le_totalDegree hs).trans
        ((TransG.totalDegree_transCoeffG_le _ _).trans hP)
      simpa [Finsupp.sum] using this
    have he := exists_expansionηΩ (E := R.E) R.α R.hα R.Nη R.Q R.h₀ g d D R.hQ G.support
      (fun s l => co (G.coeff s) l) hS (hcdeg a) hcbN
    have heq : (fun n r => ∑ s ∈ G.support, twCη R.E (fun l => co (G.coeff s) l) r *
        ∏ i ∈ s.support, errPolyηΩ R.E (R.α i) (R.Nη i) R.Q n g r ^ s i) =
        fun n r => MvPolynomial.eval₂ (Polynomial.C.comp (φr ιB r))
          (fun i => errPolyηΩ R.E (R.α i) (R.Nη i) R.Q n g r) G := by
      funext n r
      rw [MvPolynomial.eval₂_eq]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [RingHom.comp_apply, φr_apply, hco]
    rw [heq] at he
    exact he
  choose c hc using h
  refine ⟨∑ a, c a, fun n hn a => ?_⟩
  have hca : c a ≤ ∑ a, c a :=
    Finset.single_le_sum (f := fun a => c a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  exact (hc a n hn).mono le_rfl (Nat.mul_le_mul_right _ hca) le_rfl

end AlgKernelRelη

end

end Carlitz
