module

public import CarlitzIndependence.Algebraic.AlgDenom

@[expose] public section

/-! # Denominators and heights of the T1.1 quantities at algebraic arguments

With `G_n = Gden Q h₀ d n` (Lemma 2.2; the arguments are integral, so no extra `a^{qⁿ}`), every
twisted approximant is `GD G_n (H_app)` with `H_app = deg G_n + (c_N q^d + t_N + cα) qⁿ`
(`GD_approx`); hence the monomials `X_r^a` and `P₀^{(r)}(X_r)` are `GD G_n^D`
(`GD_mono`, `GD_pval`), the column multiplier is `GD θ^{Λ_n}` (`GD_colMul`), and the matrix
entries are `GD G_n^D` (`GD_t11Entry`). Under the relation `P₀(x) = 0`,
`z_n = -∑_r c'_r C_r P₀^{(r)}(X_r)` (`t11Aux_eq_neg`). Finally, a nonzero `GD δ H z` in a field of
degree `κ` has `‖z‖ ≥ ρ^{-(H(κ-1) + deg δ)}` (`GD.norm_ge`, A4).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

omit [Fintype F] in
/-- **A4 for `GD`.** -/
theorem GD.norm_ge {L : IntermediateField (k F) (Ω F)} [FiniteDimensional (k F) L] {δ : A F}
    {H : ℕ} {z : Ω F} (h : GD L δ H z) (hδ : δ ≠ 0) (hz : z ≠ 0) :
    rho F ^ (-((H * (Module.finrank (k F) L - 1) + δ.natDegree : ℕ) : ℤ)) ≤ ‖z‖ := by
  have hδz : algebraMap (A F) (Ω F) δ * z ≠ 0 := mul_ne_zero (algebraMap_AΩ_ne_zero hδ) hz
  have h1 := Good.one_le_pow_mul_norm h hδz
  have hdeg := Good.natDegree_minpoly_le h
  have hρH : 1 ≤ rho F ^ (H : ℤ) := one_le_zpow₀ one_lt_rho.le (by positivity)
  have h2 : (rho F ^ (H : ℤ)) ^ ((minpoly (k F) (algebraMap (A F) (Ω F) δ * z)).natDegree - 1) ≤
      rho F ^ ((H * (Module.finrank (k F) L - 1) : ℕ) : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul]
    apply rho_zpow_le_rho_zpow
    push_cast
    have : ((minpoly (k F) (algebraMap (A F) (Ω F) δ * z)).natDegree - 1 : ℕ) ≤
        Module.finrank (k F) L - 1 := Nat.sub_le_sub_right hdeg 1
    have h0 : (0 : ℤ) ≤ H := by positivity
    calc (H : ℤ) * (((minpoly (k F) (algebraMap (A F) (Ω F) δ * z)).natDegree - 1 : ℕ) : ℤ)
        ≤ (H : ℤ) * ((Module.finrank (k F) L - 1 : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast this) h0
      _ = _ := by ring
  rw [norm_mul, norm_algebraMap_A hδ] at h1
  have h3 : 1 ≤ rho F ^ ((H * (Module.finrank (k F) L - 1) : ℕ) : ℤ) *
      (rho F ^ (δ.natDegree : ℤ) * ‖z‖) :=
    h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg (rho_zpow_pos _).le (norm_nonneg _)))
  rw [← mul_assoc, ← zpow_add₀ rho_pos.ne'] at h3
  have hpos := rho_zpow_pos (F := F) (((H * (Module.finrank (k F) L - 1) : ℕ) : ℤ) +
    (δ.natDegree : ℤ))
  rw [show (-((H * (Module.finrank (k F) L - 1) + δ.natDegree : ℕ) : ℤ)) =
      -(((H * (Module.finrank (k F) L - 1) : ℕ) : ℤ) + (δ.natDegree : ℤ)) by push_cast; ring,
    zpow_neg]
  rw [inv_le_iff_one_le_mul₀ hpos, mul_comm]
  exact h3

namespace AlgKernelRel

variable (R : AlgKernelRel F) {D T : ℕ}

/-- The height of the twisted approximants. -/
def Happ (d n : ℕ) : ℕ :=
  (Gden R.Q R.h₀ d n).natDegree + (R.cN * q F ^ d + R.tN + R.cα) * q F ^ n

/-- One twisted term: `G_n · term(h)^{q^r}` is Good when `h + r ≤ n`. -/
theorem GD_term_pow (i : Fin R.t) {d n r h : ℕ} (hr : r ≤ d) (hh₀ : R.h₀ ≤ h)
    (hhn : h + r ≤ n) :
    GD R.L (Gden R.Q R.h₀ d n) (R.Happ d n) (R.term i h ^ (q F ^ r)) := by
  have hq : 1 < q F := Fintype.one_lt_card
  set b := algebraMap (A F) (Ω F)
  obtain ⟨e, he⟩ := D_pow_dvd (F := F) hhn
  have hprod : (R.Q).eval (Tpow F h) ^ (q F ^ r) ∣ ∏ r ∈ Finset.range (d + 1),
      ∏ h ∈ Finset.Ico R.h₀ (n - r + 1), (R.Q).eval (Tpow F h) ^ (q F ^ r) :=
    (Finset.dvd_prod_of_mem (fun h => (R.Q).eval (Tpow F h) ^ (q F ^ r))
      (Finset.mem_Ico.mpr ⟨hh₀, by omega⟩)).trans
      (Finset.dvd_prod_of_mem (fun r => ∏ h ∈ Finset.Ico R.h₀ (n - r + 1),
        (R.Q).eval (Tpow F h) ^ (q F ^ r)) (Finset.mem_range.mpr (by omega)))
  obtain ⟨f, hf⟩ := hprod
  have hQh : b ((R.Q).eval (Tpow F h)) ≠ 0 := algebraMap_AΩ_ne_zero (R.hQ h hh₀)
  have hDh : b (D (Fq := F) h) ≠ 0 := algebraMap_AΩ_ne_zero (D_ne_zero hq h)
  set t := algebraMap (KInf F) (Ω F) (kernelTerm (R.N i) R.Q h)
  have ht : t * (b ((R.Q).eval (Tpow F h)) * b (D (Fq := F) h)) =
      b ((R.N i).eval (Tpow F h)) := by
    have : t = b ((R.N i).eval (Tpow F h)) / (b ((R.Q).eval (Tpow F h)) * b (D (Fq := F) h)) := by
      simp only [t, kernelTerm, map_div₀, map_mul, b, algebraMap_AΩ]
    rw [this, div_mul_cancel₀ _ (mul_ne_zero hQh hDh)]
  have hkey : b (Gden R.Q R.h₀ d n) * R.term i h ^ (q F ^ r) =
      b (e * f * ((R.N i).eval (Tpow F h)) ^ (q F ^ r)) * R.α i ^ (q F ^ h * q F ^ r) := by
    calc b (Gden R.Q R.h₀ d n) * R.term i h ^ (q F ^ r)
        = b e * b f * R.α i ^ (q F ^ h * q F ^ r) *
            (t * (b ((R.Q).eval (Tpow F h)) * b (D (Fq := F) h))) ^ (q F ^ r) := by
          rw [term, seriesTerm, Gden, he, hf]
          simp only [map_mul, map_pow]
          ring
      _ = _ := by rw [ht]; simp only [map_mul, map_pow]; ring
  unfold GD
  rw [hkey]
  -- degrees
  have hG0 : Gden R.Q R.h₀ d n ≠ 0 := Gden_ne_zero R.hQ d n
  have hDn0 : D (Fq := F) n ≠ 0 := D_ne_zero hq n
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact hDn0 he
  have hPr0 : ∏ r ∈ Finset.range (d + 1), ∏ h ∈ Finset.Ico R.h₀ (n - r + 1),
      (R.Q).eval (Tpow F h) ^ (q F ^ r) ≠ 0 := right_ne_zero_of_mul hG0
  have hf0 : f ≠ 0 := by rintro rfl; rw [mul_zero] at hf; exact hPr0 hf
  have hdeg_ef : (e * f).natDegree ≤ (Gden R.Q R.h₀ d n).natDegree := by
    rw [natDegree_mul he0 hf0, Gden, natDegree_mul hDn0 hPr0, he, hf,
      natDegree_mul (pow_ne_zero _ (D_ne_zero hq h)) he0,
      natDegree_mul (pow_ne_zero _ (R.hQ h hh₀)) hf0]
    omega
  have htN : (R.N i).natDegree ≤ R.tN :=
    Finset.le_sup (f := fun i : Fin R.t => (R.N i).natDegree) (Finset.mem_univ i)
  have hcN : coeffBound (R.N i) ≤ R.cN :=
    Finset.le_sup (f := fun i : Fin R.t => coeffBound (R.N i)) (Finset.mem_univ i)
  have hqh : q F ^ h * q F ^ r ≤ q F ^ n := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) hhn
  have hqrd : q F ^ r ≤ q F ^ d := Nat.pow_le_pow_right (by omega) hr
  have hqn1 : 1 ≤ q F ^ n := Nat.one_le_pow _ _ (by omega)
  have hdegN : (((R.N i).eval (Tpow F h)) ^ (q F ^ r)).natDegree ≤
      R.cN * q F ^ d * q F ^ n + R.tN * q F ^ n := by
    refine natDegree_pow_le.trans ?_
    have h1 := natDegree_eval_Tpow_le (R.N i) h
    calc q F ^ r * ((R.N i).eval (Tpow F h)).natDegree
        ≤ q F ^ r * (coeffBound (R.N i) + (R.N i).natDegree * q F ^ h) :=
          Nat.mul_le_mul_left _ h1
      _ = q F ^ r * coeffBound (R.N i) + (R.N i).natDegree * (q F ^ h * q F ^ r) := by ring
      _ ≤ q F ^ d * R.cN * q F ^ n + R.tN * q F ^ n := by
          refine Nat.add_le_add ?_ (Nat.mul_le_mul htN hqh)
          calc q F ^ r * coeffBound (R.N i) ≤ q F ^ d * R.cN := Nat.mul_le_mul hqrd hcN
            _ ≤ q F ^ d * R.cN * q F ^ n := Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := by ring
  have hgood := (Good.algebraMap_A (L := R.L) (le_refl
      (e * f * ((R.N i).eval (Tpow F h)) ^ (q F ^ r)).natDegree)).mul
    ((R.hα i).pow (q F ^ h * q F ^ r))
  refine hgood.mono ?_
  have hc : (e * f * ((R.N i).eval (Tpow F h)) ^ (q F ^ r)).natDegree ≤
      (Gden R.Q R.h₀ d n).natDegree + (R.cN * q F ^ d * q F ^ n + R.tN * q F ^ n) :=
    (natDegree_mul_le).trans (Nat.add_le_add hdeg_ef hdegN)
  have hα' : q F ^ h * q F ^ r * R.cα ≤ R.cα * q F ^ n := by
    rw [mul_comm R.cα]; exact Nat.mul_le_mul_right _ hqh
  unfold Happ
  nlinarith [hc, hα']

/-- **Approximants** are `GD G_n H_app`. -/
theorem GD_approx (i : Fin R.t) {d n r : ℕ} (hr : r ≤ d) (hrn : r ≤ n) :
    GD R.L (Gden R.Q R.h₀ d n) (R.Happ d n) (R.approx r n i) := by
  rw [approx, ← omegaFrobenius_apply, map_sum]
  apply GD.sum
  intro h hh
  obtain ⟨hh₀, hhn⟩ := Finset.mem_Ico.mp hh
  rw [omegaFrobenius_apply]
  exact R.GD_term_pow i hr hh₀ (by omega)

theorem Happ_ge (d n : ℕ) : (Gden R.Q R.h₀ d n).natDegree ≤ R.Happ d n := Nat.le_add_right _ _

/-- A product of approximants with total exponent `k ≤ D` is `GD G_n^D (D H_app)`. -/
theorem GD_prod_approx {d n r : ℕ} (hr : r ≤ d) (hrn : r ≤ n) (s : Finset (Fin R.t))
    (m : Fin R.t → ℕ) (hm : ∑ i ∈ s, m i ≤ D) :
    GD R.L (Gden R.Q R.h₀ d n ^ D) (D * R.Happ d n) (∏ i ∈ s, R.approx r n i ^ m i) := by
  have hp := GD.prod s (fun i _ => (R.GD_approx i hr hrn).pow (m i))
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul] at hp
  set k := ∑ i ∈ s, m i
  have hG0 : Gden R.Q R.h₀ d n ≠ 0 := Gden_ne_zero R.hQ d n
  have h2 := hp.of_dvd (δ' := Gden R.Q R.h₀ d n ^ D) (pow_dvd_pow _ hm)
    (E := (D - k) * (Gden R.Q R.h₀ d n).natDegree)
    (by rw [natDegree_pow, natDegree_pow, ← Nat.add_mul, Nat.add_sub_cancel' hm])
    (pow_ne_zero _ hG0)
  refine h2.mono ?_
  have := R.Happ_ge d n
  calc k * R.Happ d n + (D - k) * (Gden R.Q R.h₀ d n).natDegree
      ≤ k * R.Happ d n + (D - k) * R.Happ d n := Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
    _ = D * R.Happ d n := by rw [← Nat.add_mul, Nat.add_sub_cancel' hm]

theorem GD_mono {d n r : ℕ} (hr : r ≤ d) (hrn : r ≤ n) (a : R.LowMono D) :
    GD R.L (Gden R.Q R.h₀ d n ^ D) (D * R.Happ d n) (R.mono D a (R.approx r n)) :=
  R.GD_prod_approx hr hrn Finset.univ (fun i => (a.1 i : ℕ)) (le_of_lt a.2)

/-- `P₀^{(r)}(X_r)` is `GD G_n^D`. -/
theorem GD_pval {d n r cdeg : ℕ} (hr : r ≤ d) (hrn : r ≤ n) (P₀ : MvPolynomial (Fin R.t) (A F))
    (hP : P₀.totalDegree ≤ D) (hcdeg : ∀ m, (P₀.coeff m).natDegree ≤ cdeg) :
    GD R.L (Gden R.Q R.h₀ d n ^ D) (cdeg * q F ^ d + D * R.Happ d n) (R.pval r n P₀) := by
  classical
  rw [pval, evalTw, MvPolynomial.eval₂_eq]
  apply GD.sum
  intro m hm
  have hdeg : ∑ i ∈ m.support, m i ≤ D := by
    have := (MvPolynomial.le_totalDegree hm).trans hP
    simpa [Finsupp.sum] using this
  have hc : GD R.L 1 (cdeg * q F ^ d) (twHomΩ r (P₀.coeff m)) := by
    have e : twHomΩ r (P₀.coeff m) = algebraMap (A F) (Ω F) (P₀.coeff m ^ (q F ^ r)) := by
      rw [twHomΩ, RingHom.comp_apply, KernelRel.twHom_apply, ← map_pow, algebraMap_polynomialMap]
    rw [e]
    apply GD.ofA
    rw [natDegree_pow]
    calc q F ^ r * (P₀.coeff m).natDegree ≤ q F ^ d * cdeg :=
          Nat.mul_le_mul (Nat.pow_le_pow_right Fintype.card_pos hr) (hcdeg m)
      _ = cdeg * q F ^ d := mul_comm _ _
  have hp := R.GD_prod_approx hr hrn m.support (fun i => m i) hdeg
  have := hc.mul hp
  rwa [one_mul] at this

/-- The column multiplier `C_r = θ^{-Λ_n} Q_r^D` is `GD θ^{Λ_n}`. -/
theorem GD_colMul (g n r : ℕ) {TQ : ℕ} (hTQ : (twEval r (Qtot R.Q n g)).natDegree ≤ TQ) :
    GD R.L (X ^ R.lam D g n) (D * TQ) (R.colMul D g n r) := by
  unfold GD
  have hX : algebraMap (A F) (Ω F) (X ^ R.lam D g n) * (uΩ : Ω F) ^ R.lam D g n = 1 := by
    rw [map_pow, ← mul_pow]
    have : algebraMap (A F) (Ω F) X * uΩ = 1 := by
      rw [← algebraMap_polynomialMap, uΩ, ← map_mul]
      have hX' : polynomialMap (X : A F) = theta := by simp [polynomialMap]
      rw [hX', theta, inv_mul_cancel₀]
      · exact map_one _
      · intro h0
        have h := w_u (F := F)
        rw [h0, map_zero] at h
        exact WithZero.exp_ne_zero h.symm
    rw [this, one_pow]
  rw [colMul, ← mul_assoc, hX, one_mul, QtwΩ, ← map_pow]
  apply Good.algebraMap_A
  rw [natDegree_pow]
  exact Nat.mul_le_mul_left _ hTQ

/-- The matrix entries are `GD G_n^D`. -/
theorem GD_t11Entry {Γ : Finset ℕ} {d n r Kd : ℕ} (hr : r ≤ d) (hrn : r ≤ n)
    (y : R.T11Row Γ D T) (hK : (Kcan (F := F) r n y.1.1).natDegree ≤ Kd) :
    GD R.L (Gden R.Q R.h₀ d n ^ D) (Kd + D * R.Happ d n + T * q F ^ d) (R.t11Entry n y r) := by
  rw [t11Entry_eq]
  have hθ : GD R.L 1 (T * q F ^ d) (thetaPow (F := F) (y.2.2 : ℕ) ^ (q F ^ r)) := by
    rw [thetaPow, algebraMap_polynomialMap, ← map_pow]
    apply GD.ofA
    rw [natDegree_pow, natDegree_X_pow]
    calc q F ^ r * (y.2.2 : ℕ) ≤ q F ^ d * T :=
          Nat.mul_le_mul (Nat.pow_le_pow_right Fintype.card_pos hr) (Nat.le_of_lt_succ y.2.2.isLt)
      _ = T * q F ^ d := mul_comm _ _
  have := ((GD.ofA (L := R.L) hK).mul (R.GD_mono hr hrn y.2.1)).mul hθ
  rwa [one_mul, mul_one] at this

/-- Frobenius and twisted evaluation: `P^{(r)}(y^{q^r}) = P(y)^{q^r}`. -/
theorem evalTw_pow (r : ℕ) (y : Fin R.t → Ω F) (p : MvPolynomial (Fin R.t) (A F)) :
    R.evalTw r (fun i => y i ^ (q F ^ r)) p = R.evalTw 0 y p ^ (q F ^ r) := by
  rw [← omegaFrobenius_apply, evalTw, evalTw]
  rw [show (omegaFrobenius (F := F) r : Ω F → Ω F) =
      ((omegaFrobenius (F := F) r).toRingHom : Ω F → Ω F) from rfl,
    MvPolynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [twHomΩ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      omegaFrobenius_apply, KernelRel.twHom_apply, map_pow, pow_zero, pow_one]
  · funext i; simp [omegaFrobenius_apply]

/-- Under the relation, `z_n = -∑_r c'_r C_r P₀^{(r)}(X_r)`. -/
theorem t11Aux_eq_neg (P₀ : MvPolynomial (Fin R.t) (A F)) {g Ws n : ℕ}
    (y₀ : R.T11Row (KernelRel.lowWts F D g Ws) D T) (hrel : R.evalTw 0 R.x P₀ = 0) :
    R.t11Aux P₀ g Ws y₀ n = -∑ r : Fin (R.t11Dim (KernelRel.lowWts F D g Ws) D T + 1),
      R.t11Cof y₀ n r * (R.colMul D g n r.val * R.pval r.val n P₀) := by
  rw [t11Aux, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have h0 : (0 : Ω F) ^ (q F ^ r.val) = 0 := zero_pow (pow_ne_zero _ Fintype.card_ne_zero)
  rw [R.evalTw_pow r.val R.x, hrel, h0]
  ring

end AlgKernelRel

end

end Carlitz
