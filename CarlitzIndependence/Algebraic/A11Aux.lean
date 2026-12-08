module

public import CarlitzIndependence.Algebraic.A11Data
public import CarlitzIndependence.Algebraic.AlgT11Aux

@[expose] public section

/-! # The auxiliary value with `η`-kernels and relations over `B`

Port of `AlgT11Aux`. The relation has coefficients in a ring `Rc` with `ιB: Rc → Ω`
(e.g. `Rc = B`), twisted by `φ_r = (·)^{q^r} ∘ ιB` (`φr`). The early-error polynomials are
`errPolyηΩ`; `G_{r,a,W} = [S^W] F_a^{φ_r}(E_{r,n}(S))` (`Gη`). An `η`-kernel-twisted expansion
gives `Q_r^D G = K_{W,r}(n) (∑_l Φ_{a,W,l}(θ^{q^r}) η_l^{q^r}) / b_{a,W}` and the weight-`Γ`
early part is an `r`-independent combination of the rows `(W, a, μ, l)` (`sum_cof_earlyLowη`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

namespace AlgKernelRelη

variable (R : AlgKernelRelη F) {Rc : Type*} [CommRing Rc] (ιB : Rc →+* Ω F)

/-- `φ_r = (·)^{q^r} ∘ ιB`. -/
def φr (r : ℕ) : Rc →+* Ω F := (omegaFrobenius (F := F) r).toRingHom.comp ιB

theorem φr_apply (r : ℕ) (c : Rc) : φr ιB r c = ιB c ^ (q F ^ r) := omegaFrobenius_apply r _

/-- `p^{φ_r}(y)`. -/
def evalTwη (r : ℕ) (y : Fin R.t → Ω F) (p : MvPolynomial (Fin R.t) Rc) : Ω F :=
  MvPolynomial.eval₂ (φr ιB r) y p

theorem early_eq_eval (n g r : ℕ) (i : Fin R.t) :
    R.early n g r i =
      (errPolyηΩ R.E (R.α i) (R.Nη i) R.Q n g r).eval (AlgKernelRel.s0Ω n) := by
  rw [early, errPolyηΩ, eval_finsetSum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eval_mul, eval_C]
  refine congrArg (R.E.η l ^ (q F ^ r) * ·) ?_
  have h1 := R.aux_α i l
  have h2 := R.aux_N i l
  show (errPolyΩ (R.aux.α (R.comp i l)) (R.aux.N (R.comp i l)) R.Q n g r).eval
    (AlgKernelRel.s0Ω n) = _
  rw [h1, h2]

variable {R}

theorem suppInΩ_errPolyηΩ {E : EtaBasis R.L} (α : Ω F) (Nη : Fin E.m → Polynomial (A F))
    (n g r : ℕ) : SuppInΩ (lev F g 1) (errPolyηΩ E α Nη R.Q n g r) :=
  SuppInΩ.sum _ fun l _ => (suppInΩ_errPolyΩ α (Nη l) R.Q n g r).C_mul _

variable (R)

theorem suppInΩ_eval₂_errPolyηΩ (n g r D : ℕ) (P : MvPolynomial (Fin R.t) Rc)
    (hP : P.totalDegree ≤ D) (h0 : MvPolynomial.constantCoeff P = 0) :
    SuppInΩ (wts F D g) (MvPolynomial.eval₂ (Polynomial.C.comp (φr ιB r))
      (fun i => errPolyηΩ R.E (R.α i) (R.Nη i) R.Q n g r) P) := by
  classical
  rw [MvPolynomial.eval₂_eq]
  apply SuppInΩ.sum
  intro m hm
  apply SuppInΩ.C_mul
  have hprod := SuppInΩ.prod m.support (k := fun i => m i * 1)
    (fun i _ => (suppInΩ_errPolyηΩ (R := R) (R.α i) (R.Nη i) n g r).pow (m i))
  refine hprod.mono ?_
  have hdeg : ∑ i ∈ m.support, m i * 1 = m.sum (fun _ e => e) := by
    simp [Finsupp.sum]
  rw [hdeg]
  intro W hW
  simp only [wts, Finset.mem_biUnion, Finset.mem_Icc]
  refine ⟨_, ⟨?_, (MvPolynomial.le_totalDegree hm).trans hP⟩, hW⟩
  by_contra hlt
  push Not at hlt
  have hm0 : m = 0 := by
    ext i
    have : m i ≤ m.sum (fun _ e => e) := Finsupp.le_degree i m
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  rw [MvPolynomial.mem_support_iff, hm0, ← MvPolynomial.constantCoeff_eq, h0] at hm
  exact hm rfl

omit [Fintype F] in
theorem eval_eval₂_C_comp {t : ℕ} (φ : Rc →+* Ω F) (E : Fin t → Polynomial (Ω F)) (S₀ : Ω F)
    (p : MvPolynomial (Fin t) Rc) :
    (MvPolynomial.eval₂ (Polynomial.C.comp φ) E p).eval S₀ =
      MvPolynomial.eval₂ φ (fun i => (E i).eval S₀) p := by
  change Polynomial.evalRingHom S₀ (MvPolynomial.eval₂ (Polynomial.C.comp φ) E p) = _
  rw [MvPolynomial.hom_eval₂ (p := p) (f := Polynomial.C.comp φ) (g := E)
    (φ := Polynomial.evalRingHom S₀)]
  congr 1
  refine RingHom.ext fun c => ?_
  simp

/-- Only `f` with `|f| < D` carry nonzero `F_f`. -/
theorem sum_transIdxG_eq_sum_lowMono {D : ℕ} (p : MvPolynomial (Fin R.t) Rc)
    (hp : p.totalDegree ≤ D) (ψ : (Fin R.t → ℕ) → MvPolynomial (Fin R.t) Rc → Ω F)
    (hψ : ∀ f, ψ f 0 = 0) :
    ∑ f ∈ TransG.transIdxG p, ψ f (TransG.transCoeffG p f) =
      ∑ a : R.kr.LowMono D, ψ (fun i => (a.1 i : ℕ))
        (TransG.transCoeffG p fun i => (a.1 i : ℕ)) := by
  classical
  have hzero (f : Fin R.t → ℕ) (hf : f ∉ TransG.transIdxG p) : TransG.transCoeffG p f = 0 := by
    by_contra h
    exact hf (TransG.mem_transIdxG_of_ne_zero p h)
  let e : R.kr.LowMono D → (Fin R.t → ℕ) := fun a i => (a.1 i : ℕ)
  have he : Function.Injective e := by
    intro a a' h
    apply Subtype.ext
    funext i
    exact Fin.ext (congrFun h i)
  symm
  apply Finset.sum_bij_ne_zero (fun a _ _ => e a)
  · intro a _ ha
    by_contra hf
    exact ha (by rw [hzero _ hf, hψ])
  · intro a _ _ a' _ _ h
    exact he h
  · intro f hf hne
    have hF : TransG.transCoeffG p f ≠ 0 := fun h => hne (by rw [h, hψ])
    have hlt := (TransG.sum_lt_of_transCoeffG_ne_zero p f hF).trans_le hp
    have hfi (i : Fin R.t) : f i < D :=
      lt_of_le_of_lt (Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)) hlt
    refine ⟨⟨fun i => ⟨f i, hfi i⟩, by simp only []; exact Nat.lt_of_lt_of_le hlt le_rfl⟩, Finset.mem_univ _, ?_, ?_⟩
    · simpa [e] using hne
    · rfl
  · intro a _ _
    rfl

variable {Γ : Finset ℕ} {D T : ℕ}

/-- `G_{r,a,W}`. -/
def Gη (P₀ : MvPolynomial (Fin R.t) Rc) (n g r : ℕ) (a : R.kr.LowMono D) (W : ℕ) : Ω F :=
  (MvPolynomial.eval₂ (Polynomial.C.comp (φr ιB r))
    (fun i => errPolyηΩ R.E (R.α i) (R.Nη i) R.Q n g r)
    (TransG.transCoeffG P₀ fun i => (a.1 i : ℕ))).coeff W

/-- The column multiplier `C_r = θ^{-Λ_n} Q_r^D`. -/
def colMulη (D g n r : ℕ) : Ω F := (uΩ : Ω F) ^ (R.kr.lam D g n) * QtwΩ (Qtot R.Q n g) r ^ D

/-- The row coefficient `κ_{(W,a,μ,l)}`. -/
def coefη (g n : ℕ) (Φ : R.kr.LowMono D → ℕ → Fin R.E.m → Polynomial (Ω F))
    (bd : R.kr.LowMono D → ℕ → A F) (y : R.Row Γ D T) : Ω F :=
  (uΩ : Ω F) ^ R.kr.lam D g n * AlgKernelRel.s0Ω n ^ y.1.1.1 *
    ((Φ y.1.2.1 y.1.1.1 y.2).coeff y.1.2.2 / algebraMap (A F) (Ω F) (bd y.1.2.1 y.1.1.1))

/-- The weight-`Γ` early part in column `r`. -/
def earlyLowη (P₀ : MvPolynomial (Fin R.t) Rc) (Γ : Finset ℕ) (D g n r : ℕ) : Ω F :=
  R.colMulη D g n r * ∑ a : R.kr.LowMono D, R.monoη D a (R.approx r n) *
    ∑ W ∈ Γ, R.Gη ιB P₀ n g r a W * AlgKernelRel.s0Ω n ^ W

/-- `∑_l Φ_l(θ^{q^r}) η_l^{q^r} = ∑_{μ ≤ T, l} Φ_{l,μ} (θ^μ η_l)^{q^r}`. -/
theorem sum_twEval_eta (r : ℕ) (Φ : Fin R.E.m → Polynomial (Ω F)) {T : ℕ}
    (hT : ∀ l, (Φ l).natDegree ≤ T) :
    ∑ l, twEvalΩ r (Φ l) * R.E.η l ^ (q F ^ r) =
      ∑ μ ∈ Finset.range (T + 1), ∑ l, (Φ l).coeff μ * R.colGen μ l ^ (q F ^ r) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [twEvalΩ_eq_sum r (Φ l) (hT l), Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [colGen, mul_pow]
  ring

/-- **** with `η`-columns. -/
theorem sum_cof_earlyLowη (y₀ : R.Row Γ D T) (P₀ : MvPolynomial (Fin R.t) Rc)
    (g n : ℕ) (Φ : R.kr.LowMono D → ℕ → Fin R.E.m → Polynomial (Ω F))
    (bd : R.kr.LowMono D → ℕ → A F)
    (hΦ : ∀ a, ∀ W ∈ Γ, ∀ l, (Φ a W l).natDegree ≤ T)
    (hexp : ∀ a, ∀ W ∈ Γ, ∀ r ≤ R.dim Γ D T,
      QtwΩ (Qtot R.Q n g) r ^ D * R.Gη ιB P₀ n g r a W =
        algebraMap (A F) (Ω F) (Kcan r n W) *
          ((∑ l, twEvalΩ r (Φ a W l) * R.E.η l ^ (q F ^ r)) /
            algebraMap (A F) (Ω F) (bd a W))) :
    ∑ r : Fin (R.dim Γ D T + 1), R.tCof y₀ n r * R.earlyLowη ιB P₀ Γ D g n r.val =
      R.coefη g n Φ bd y₀ * ∑ r : Fin (R.dim Γ D T + 1), R.tEntry n y₀ r.val * R.tCof y₀ n r := by
  classical
  have hcol : ∀ r : Fin (R.dim Γ D T + 1), R.earlyLowη ιB P₀ Γ D g n r.val =
      ∑ y : R.Row Γ D T, R.coefη g n Φ bd y * R.tEntry n y r.val := by
    intro r
    have hr : r.val ≤ R.dim Γ D T := Nat.lt_succ_iff.mp r.isLt
    have hterm : ∀ (W : {W // W ∈ Γ}) (a : R.kr.LowMono D),
        R.colMulη D g n r.val * (R.monoη D a (R.approx r.val n) * (R.Gη ιB P₀ n g r.val a W.1 *
          AlgKernelRel.s0Ω n ^ W.1)) = ∑ μ : Fin (T + 1), ∑ l : Fin R.E.m,
            R.coefη g n Φ bd ((W, a, μ), l) * R.tEntry n ((W, a, μ), l) r.val := by
      intro W a
      have key := hexp a W.1 W.2 r.val hr
      rw [R.sum_twEval_eta r.val (Φ a W.1) (hΦ a W.1 W.2), Finset.sum_div] at key
      calc R.colMulη D g n r.val * (R.monoη D a (R.approx r.val n) *
            (R.Gη ιB P₀ n g r.val a W.1 * AlgKernelRel.s0Ω n ^ W.1))
          = (uΩ : Ω F) ^ R.kr.lam D g n * AlgKernelRel.s0Ω n ^ W.1 * R.monoη D a (R.approx r.val n) *
              (QtwΩ (Qtot R.Q n g) r.val ^ D * R.Gη ιB P₀ n g r.val a W.1) := by
            simp only [colMulη]; ring
        _ = _ := by
            rw [key]
            erw [Finset.mul_sum, Finset.mul_sum, Finset.sum_range]
            apply Finset.sum_congr rfl
            intro μ _
            rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro l _
            rw [tEntry_eq]
            simp only [coefη]
            ring
    calc R.earlyLowη ιB P₀ Γ D g n r.val
        = ∑ a : R.kr.LowMono D, ∑ W : {W // W ∈ Γ}, R.colMulη D g n r.val *
            (R.monoη D a (R.approx r.val n) * (R.Gη ιB P₀ n g r.val a W.1 * AlgKernelRel.s0Ω n ^ W.1)) := by
          rw [earlyLowη]
          erw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          erw [Finset.mul_sum, ← Finset.sum_coe_sort Γ, Finset.mul_sum]
      _ = ∑ W : {W // W ∈ Γ}, ∑ a : R.kr.LowMono D, ∑ μ : Fin (T + 1), ∑ l : Fin R.E.m,
            R.coefη g n Φ bd ((W, a, μ), l) * R.tEntry n ((W, a, μ), l) r.val := by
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
    have h := R.sum_tEntry_mul_cof y₀ y hy n
    calc ∑ r : Fin (R.dim Γ D T + 1), R.tCof y₀ n r * (R.coefη g n Φ bd y * R.tEntry n y r.val)
        = R.coefη g n Φ bd y * ∑ r : Fin (R.dim Γ D T + 1), R.tEntry n y r.val * R.tCof y₀ n r := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
      _ = 0 := by rw [h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ y₀) h

/-- Lemma 3.2 (`IsKTηΩ`) supplies the expansion data `(Φ, b)`. -/
theorem exists_dataη (P₀ : MvPolynomial (Fin R.t) Rc) {n g d T₃ H M : ℕ}
    (hkt : ∀ a : R.kr.LowMono D, IsKTηΩ R.E n d D T₃ H M (Qtot R.Q n g)
      (fun r => MvPolynomial.eval₂ (Polynomial.C.comp (φr ιB r))
        (fun i => errPolyηΩ R.E (R.α i) (R.Nη i) R.Q n g r)
        (TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)))) :
    ∃ (Φ : R.kr.LowMono D → ℕ → Fin R.E.m → Polynomial (Ω F)) (bd : R.kr.LowMono D → ℕ → A F),
      ∀ a W, W ≤ M → bd a W ≠ 0 ∧ (bd a W).natDegree ≤ H ∧ (∀ l, (Φ a W l).natDegree ≤ T₃) ∧
        (∀ l i, Good R.L H ((Φ a W l).coeff i)) ∧ ∀ r ≤ d,
          QtwΩ (Qtot R.Q n g) r ^ D * R.Gη ιB P₀ n g r a W =
            algebraMap (A F) (Ω F) (Kcan r n W) *
              ((∑ l, twEvalΩ r (Φ a W l) * R.E.η l ^ (q F ^ r)) /
                algebraMap (A F) (Ω F) (bd a W)) := by
  classical
  have h : ∀ (a : R.kr.LowMono D) (W : ℕ), ∃ (Φ : Fin R.E.m → Polynomial (Ω F)) (bd : A F),
      W ≤ M → bd ≠ 0 ∧ bd.natDegree ≤ H ∧ (∀ l, (Φ l).natDegree ≤ T₃) ∧
        (∀ l i, Good R.L H ((Φ l).coeff i)) ∧ ∀ r ≤ d,
          QtwΩ (Qtot R.Q n g) r ^ D * R.Gη ιB P₀ n g r a W =
            algebraMap (A F) (Ω F) (Kcan r n W) *
              ((∑ l, twEvalΩ r (Φ l) * R.E.η l ^ (q F ^ r)) / algebraMap (A F) (Ω F) bd) := by
    intro a W
    obtain ⟨-, v, hv⟩ := hkt a
    by_cases hW : W ≤ M
    · obtain ⟨hfr, hrel⟩ := hv W hW
      obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hvr⟩ := hfr
      refine ⟨Φ, b, fun _ => ⟨hb, hbd, hΦd, hΦc, fun r hr => ?_⟩⟩
      rw [← hvr r]
      exact hrel r hr
    · exact ⟨fun _ => 0, 0, fun h => absurd h hW⟩
  choose Φ bd hΦ using h
  exact ⟨Φ, bd, fun a W hW => hΦ a W hW⟩

/-! ### The decomposition of the auxiliary value -/

/-- `P₀^{φ_r}(X_r)`. -/
def pvalη (r n : ℕ) (P₀ : MvPolynomial (Fin R.t) Rc) : Ω F := R.evalTwη ιB r (R.approx r n) P₀

/-- The early piece. -/
def dEarlyη (g n r : ℕ) (P₀ : MvPolynomial (Fin R.t) Rc) : Ω F :=
  R.evalTwη ιB r (fun i => R.approx r n i + R.early n g r i) P₀ - R.evalTwη ιB r (R.approx r n) P₀

/-- The late piece. -/
def dLateη (g n r : ℕ) (P₀ : MvPolynomial (Fin R.t) Rc) : Ω F :=
  R.evalTwη ιB r (fun i => R.x i ^ (q F ^ r)) P₀ -
    R.evalTwη ιB r (fun i => R.approx r n i + R.early n g r i) P₀

/-- The early piece as a weight expansion at `S₀ = 1/D_n`. -/
theorem dEarlyη_eq_sum (g n r : ℕ) (P₀ : MvPolynomial (Fin R.t) Rc)
    (hPdeg : P₀.totalDegree ≤ D) :
    R.dEarlyη ιB g n r P₀ = ∑ a : R.kr.LowMono D, R.monoη D a (R.approx r n) *
      ∑ W ∈ wts F D g, R.Gη ιB P₀ n g r a W * AlgKernelRel.s0Ω n ^ W := by
  rw [dEarlyη, evalTwη, evalTwη, TransG.eval₂_add_sub_transG,
    R.sum_transIdxG_eq_sum_lowMono _ hPdeg
    (fun f G => (∏ i, R.approx r n i ^ f i) * MvPolynomial.eval₂ (φr ιB r) (R.early n g r) G)
    (fun f => by simp)]
  apply Finset.sum_congr rfl
  intro a _
  rw [monoη]
  congr 1
  rw [show R.early n g r = fun i => (errPolyηΩ R.E (R.α i) (R.Nη i) R.Q n g r).eval
      (AlgKernelRel.s0Ω n) from funext (R.early_eq_eval n g r), ← eval_eval₂_C_comp]
  exact eval_eq_sum_of_suppInΩ (R.suppInΩ_eval₂_errPolyηΩ ιB _ _ _ _ _
    ((TransG.totalDegree_transCoeffG_le _ _).trans hPdeg) (TransG.constantCoeff_transCoeffG _ _))
    (AlgKernelRel.s0Ω n)

/-- The early terms of weight greater than `W*`. -/
def earlyHighη (P₀ : MvPolynomial (Fin R.t) Rc) (D g Ws n r : ℕ) : Ω F :=
  R.colMulη D g n r * ∑ a : R.kr.LowMono D, R.monoη D a (R.approx r n) *
    ∑ W ∈ (wts F D g).filter (fun W => ¬ W ≤ Ws), R.Gη ιB P₀ n g r a W * AlgKernelRel.s0Ω n ^ W

/-- The auxiliary value `z_n`. -/
def auxη (P₀ : MvPolynomial (Fin R.t) Rc) (g Ws : ℕ)
    (y₀ : R.Row (KernelRel.lowWts F D g Ws) D T) (n : ℕ) : Ω F :=
  ∑ r : Fin (R.dim (KernelRel.lowWts F D g Ws) D T + 1), R.tCof y₀ n r *
    (R.colMulη D g n r.val * (R.evalTwη ιB r.val (fun i => R.x i ^ (q F ^ r.val)) P₀ -
      R.pvalη ιB r.val n P₀))

/-- `z_n` is the surviving term plus the early-high and late remainders. -/
theorem auxη_eq (P₀ : MvPolynomial (Fin R.t) Rc) (g Ws n : ℕ)
    (y₀ : R.Row (KernelRel.lowWts F D g Ws) D T) (hPdeg : P₀.totalDegree ≤ D)
    (Φ : R.kr.LowMono D → ℕ → Fin R.E.m → Polynomial (Ω F)) (bd : R.kr.LowMono D → ℕ → A F)
    (hΦ : ∀ a, ∀ W ∈ KernelRel.lowWts F D g Ws, ∀ l, (Φ a W l).natDegree ≤ T)
    (hexp : ∀ a, ∀ W ∈ KernelRel.lowWts F D g Ws,
      ∀ r ≤ R.dim (KernelRel.lowWts F D g Ws) D T,
      QtwΩ (Qtot R.Q n g) r ^ D * R.Gη ιB P₀ n g r a W =
        algebraMap (A F) (Ω F) (Kcan r n W) *
          ((∑ l, twEvalΩ r (Φ a W l) * R.E.η l ^ (q F ^ r)) /
            algebraMap (A F) (Ω F) (bd a W))) :
    R.auxη ιB P₀ g Ws y₀ n =
      R.coefη g n Φ bd y₀ * ∑ r : Fin (R.dim (KernelRel.lowWts F D g Ws) D T + 1),
        R.tEntry n y₀ r.val * R.tCof y₀ n r +
      ∑ r : Fin (R.dim (KernelRel.lowWts F D g Ws) D T + 1), R.tCof y₀ n r *
        (R.earlyHighη ιB P₀ D g Ws n r.val + R.colMulη D g n r.val * R.dLateη ιB g n r.val P₀) := by
  rw [← R.sum_cof_earlyLowη ιB y₀ P₀ g n Φ bd hΦ hexp, ← Finset.sum_add_distrib, auxη]
  apply Finset.sum_congr rfl
  intro r _
  rw [← mul_add]
  congr 1
  have hsplit : R.evalTwη ιB r.val (fun i => R.x i ^ (q F ^ r.val)) P₀ - R.pvalη ιB r.val n P₀ =
      R.dEarlyη ιB g n r.val P₀ + R.dLateη ιB g n r.val P₀ := by
    simp only [dEarlyη, dLateη, pvalη]
    ring
  rw [hsplit, mul_add, ← add_assoc]
  congr 1
  rw [R.dEarlyη_eq_sum ιB g n r.val P₀ hPdeg, earlyLowη, earlyHighη, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_add]
  unfold KernelRel.lowWts
  rw [Finset.sum_filter_add_sum_filter_not]

end AlgKernelRelη

end

end Carlitz
