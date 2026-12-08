module

public import CarlitzIndependence.Algebraic.A11Rest
public import CarlitzIndependence.Algebraic.AlgT11Denom

@[expose] public section

/-! # Denominators and heights with `η`-kernels and relations over `B`

Port of `AlgT11Denom`: approximants are `GD G_n (H_app + Hη q^d)` (`GD_approxη`), monomials and
`P₀^{φ_r}(X_r)` are `GD G_n^D` (`GD_monoη`, `GD_pvalη`, relation coefficients Good of height
`Hc`), the column multiplier is `GD θ^{Λ_n}` (`GD_colMulη`), the entries are `GD G_n^D`
(`GD_tEntryη`), and under `P₀(x) = 0` the auxiliary value is `-∑ c'_r C_r P₀^{φ_r}(X_r)`
(`auxη_eq_neg`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

namespace AlgKernelRelη

variable (R : AlgKernelRelη F) {Rc : Type*} [CommRing Rc] (ιB : Rc →+* Ω F) {D T : ℕ}

/-- The height of the `η`-approximants. -/
def Happη (d n : ℕ) : ℕ := R.aux.Happ d n + R.E.Hη * q F ^ d

theorem good_eta_pow (l : Fin R.E.m) {r d : ℕ} (hr : r ≤ d) :
    GD R.L 1 (R.E.Hη * q F ^ d) (R.E.η l ^ (q F ^ r)) := by
  unfold GD
  rw [map_one, one_mul]
  refine ((R.E.good l).pow (q F ^ r)).mono ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos hr)

theorem GD_approxη (i : Fin R.t) {d n r : ℕ} (hr : r ≤ d) (hrn : r ≤ n) :
    GD R.L (Gden R.Q R.h₀ d n) (R.Happη d n) (R.approx r n i) := by
  rw [approx]
  apply GD.sum
  intro l _
  have h1 := R.aux.GD_approx (R.comp i l) hr hrn
  have h2 := (R.good_eta_pow l hr).mul h1
  rw [one_mul] at h2
  refine h2.mono ?_
  unfold Happη
  have : R.aux.Q = R.Q := rfl
  omega

theorem Happη_ge (d n : ℕ) : (Gden R.Q R.h₀ d n).natDegree ≤ R.Happη d n :=
  (R.aux.Happ_ge d n).trans (Nat.le_add_right _ _)

theorem GD_prod_approxη {d n r : ℕ} (hr : r ≤ d) (hrn : r ≤ n) (s : Finset (Fin R.t))
    (m : Fin R.t → ℕ) (hm : ∑ i ∈ s, m i ≤ D) :
    GD R.L (Gden R.Q R.h₀ d n ^ D) (D * R.Happη d n) (∏ i ∈ s, R.approx r n i ^ m i) := by
  have hp := GD.prod s (fun i _ => (R.GD_approxη i hr hrn).pow (m i))
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul] at hp
  set k := ∑ i ∈ s, m i
  have hG0 : Gden R.Q R.h₀ d n ≠ 0 := Gden_ne_zero R.hQ d n
  have h2 := hp.of_dvd (δ' := Gden R.Q R.h₀ d n ^ D) (pow_dvd_pow _ hm)
    (E := (D - k) * (Gden R.Q R.h₀ d n).natDegree)
    (by rw [natDegree_pow, natDegree_pow, ← Nat.add_mul, Nat.add_sub_cancel' hm])
    (pow_ne_zero _ hG0)
  refine h2.mono ?_
  have := R.Happη_ge d n
  calc k * R.Happη d n + (D - k) * (Gden R.Q R.h₀ d n).natDegree
      ≤ k * R.Happη d n + (D - k) * R.Happη d n :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
    _ = D * R.Happη d n := by rw [← Nat.add_mul, Nat.add_sub_cancel' hm]

theorem GD_monoη {d n r : ℕ} (hr : r ≤ d) (hrn : r ≤ n) (a : R.kr.LowMono D) :
    GD R.L (Gden R.Q R.h₀ d n ^ D) (D * R.Happη d n) (R.monoη D a (R.approx r n)) :=
  R.GD_prod_approxη hr hrn Finset.univ (fun i => (a.1 i : ℕ)) (le_of_lt a.2)

/-- `P₀^{φ_r}(X_r)` is `GD G_n^D`, for relation coefficients Good of height `Hc`. -/
theorem GD_pvalη {d n r Hc : ℕ} (hr : r ≤ d) (hrn : r ≤ n) (P₀ : MvPolynomial (Fin R.t) Rc)
    (hP : P₀.totalDegree ≤ D) (hc : ∀ m, Good R.L Hc (ιB (P₀.coeff m))) :
    GD R.L (Gden R.Q R.h₀ d n ^ D) (Hc * q F ^ d + D * R.Happη d n) (R.pvalη ιB r n P₀) := by
  classical
  rw [pvalη, evalTwη, MvPolynomial.eval₂_eq]
  apply GD.sum
  intro m hm
  have hdeg : ∑ i ∈ m.support, m i ≤ D := by
    have := (MvPolynomial.le_totalDegree hm).trans hP
    simpa [Finsupp.sum] using this
  have hcm : GD R.L 1 (Hc * q F ^ d) (φr ιB r (P₀.coeff m)) := by
    unfold GD
    rw [map_one, one_mul, φr_apply]
    refine ((hc m).pow (q F ^ r)).mono ?_
    rw [mul_comm (q F ^ r)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos hr)
  have hp := R.GD_prod_approxη hr hrn m.support (fun i => m i) hdeg
  have := hcm.mul hp
  rwa [one_mul] at this

/-- The column multiplier is `GD θ^{Λ_n}`. -/
theorem GD_colMulη (g n r : ℕ) {TQ : ℕ} (hTQ : (twEval r (Qtot R.Q n g)).natDegree ≤ TQ) :
    GD R.L (X ^ R.kr.lam D g n) (D * TQ) (R.colMulη D g n r) := by
  have h := R.aux.GD_colMul (D := D) g n r hTQ
  exact h

/-- The matrix entries are `GD G_n^D`. -/
theorem GD_tEntryη {Γ : Finset ℕ} {d n r Kd : ℕ} (hr : r ≤ d) (hrn : r ≤ n)
    (y : R.Row Γ D T) (hK : (Kcan (F := F) r n y.1.1.1).natDegree ≤ Kd) :
    GD R.L (Gden R.Q R.h₀ d n ^ D)
      (Kd + D * R.Happη d n + (T * q F ^ d + R.E.Hη * q F ^ d)) (R.tEntry n y r) := by
  rw [tEntry_eq]
  have hθ : GD R.L 1 (T * q F ^ d) (AlgKernelRel.thetaPow (F := F) (y.1.2.2 : ℕ) ^ (q F ^ r)) := by
    rw [AlgKernelRel.thetaPow, algebraMap_polynomialMap, ← map_pow]
    apply GD.ofA
    rw [natDegree_pow, natDegree_X_pow]
    calc q F ^ r * (y.1.2.2 : ℕ) ≤ q F ^ d * T :=
          Nat.mul_le_mul (Nat.pow_le_pow_right Fintype.card_pos hr)
            (Nat.le_of_lt_succ y.1.2.2.isLt)
      _ = T * q F ^ d := mul_comm _ _
  have hcol : GD R.L 1 (T * q F ^ d + R.E.Hη * q F ^ d) (R.colGen (y.1.2.2 : ℕ) y.2 ^ (q F ^ r)) := by
    rw [colGen, mul_pow]
    have := hθ.mul (R.good_eta_pow y.2 hr)
    rwa [one_mul] at this
  have := ((GD.ofA (L := R.L) hK).mul (R.GD_monoη hr hrn y.1.2.1)).mul hcol
  rwa [one_mul, mul_one] at this

/-- `P^{φ_r}(y^{q^r}) = P^{φ_0}(y)^{q^r}`. -/
theorem evalTwη_pow (r : ℕ) (y : Fin R.t → Ω F) (p : MvPolynomial (Fin R.t) Rc) :
    R.evalTwη ιB r (fun i => y i ^ (q F ^ r)) p = R.evalTwη ιB 0 y p ^ (q F ^ r) := by
  rw [← omegaFrobenius_apply, evalTwη, evalTwη]
  rw [show (omegaFrobenius (F := F) r : Ω F → Ω F) =
      ((omegaFrobenius (F := F) r).toRingHom : Ω F → Ω F) from rfl,
    MvPolynomial.hom_eval₂]
  congr 1
  funext i; simp [omegaFrobenius_apply]

/-- Under the relation, `z_n = -∑_r c'_r C_r P₀^{φ_r}(X_r)`. -/
theorem auxη_eq_neg (P₀ : MvPolynomial (Fin R.t) Rc) {g Ws n : ℕ}
    (y₀ : R.Row (KernelRel.lowWts F D g Ws) D T) (hrel : R.evalTwη ιB 0 R.x P₀ = 0) :
    R.auxη ιB P₀ g Ws y₀ n = -∑ r : Fin (R.dim (KernelRel.lowWts F D g Ws) D T + 1),
      R.tCof y₀ n r * (R.colMulη D g n r.val * R.pvalη ιB r.val n P₀) := by
  rw [auxη, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have h0 : (0 : Ω F) ^ (q F ^ r.val) = 0 := zero_pow (pow_ne_zero _ Fintype.card_ne_zero)
  rw [R.evalTwη_pow ιB r.val R.x, hrel, h0]
  ring

end AlgKernelRelη

end

end Carlitz
