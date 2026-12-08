module

public import CarlitzIndependence.Hyper.Exponential
public import CarlitzIndependence.Hyper.Shift

@[expose] public section

/-! # Corollary 6

For every `N ≥ 0`, the normalized reciprocal Carlitz period `H` (with `k(H) = k(π̃)`) and the
Hasse hyperderivatives `∂_θ^{[0]} e_C(1), …, ∂_θ^{[N]} e_C(1)` satisfy no nonzero polynomial
relation over `A` (`corollary16`); i.e. `trdeg_k k(π̃, e_C(1), ∂^{[1]} e_C(1), …, ∂^{[N]} e_C(1)) = N + 2`.

Proof: `∂^{[s]} e_C(1) = S_1(R_s) + a_s` with `a_s ∈ k` (Lemma 6.5, `hasseTheta_expOne_eq`,
`exists_hasseTheta_inv`), the `S_1(R_s)` and `H` are independent
(`eq_zero_of_relation_hyper_period`, via Theorems 1.1–1.2 and Lemma 6.6), and independence is
invariant under shifts by elements of `k` (`eq_zero_of_relation_shift`).
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- The finite parts `a_s = ∑_{h ≤ N} ∂^{[s]}(1/D_h)` have a common denominator in `A`. -/
theorem exists_common_denom (N : ℕ) :
    ∃ (d : A F) (n : Fin (N + 1) → A F), d ≠ 0 ∧ ∀ s : Fin (N + 1),
      ∑ h ∈ Finset.range (N + 1), hasseTheta (s : ℕ) (expTerm (F := F) h) =
        polynomialMap (n s) / polynomialMap d := by
  classical
  have hD : ∀ h, D (Fq := F) h ≠ 0 := fun h => D_ne_zero Fintype.one_lt_card h
  set d : A F := ∏ h ∈ Finset.range (N + 1), D (Fq := F) h ^ (N + 1)
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h _ => pow_ne_zero _ (hD h)
  have hpd : polynomialMap (F := F) d ≠ 0 := (map_ne_zero_iff _ polynomialMap_injective).mpr hd
  choose Q hQ using fun (s h : ℕ) => exists_hasseTheta_inv (F := F) (D (Fq := F) h) (hD h) s
  have hdvd : ∀ (s : Fin (N + 1)) h, h ∈ Finset.range (N + 1) →
      D (Fq := F) h ^ ((s : ℕ) + 1) ∣ d := fun s h hh =>
    dvd_trans (pow_dvd_pow _ (by have := s.isLt; omega)) (Finset.dvd_prod_of_mem _ hh)
  choose f hf using fun (s : Fin (N + 1)) (h : ℕ) (hh : h ∈ Finset.range (N + 1)) => hdvd s h hh
  refine ⟨d, fun s => ∑ h ∈ (Finset.range (N + 1)).attach, Q s h.1 * f s h.1 h.2, hd, fun s => ?_⟩
  rw [map_sum, Finset.sum_div, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro h _
  rw [expTerm, hQ, map_mul]
  have hfd := hf s h.1 h.2
  have hpf : polynomialMap (F := F) (f s h.1 h.2) ≠ 0 := by
    intro h0
    apply hpd
    rw [hfd, map_mul, h0, mul_zero]
  rw [show polynomialMap (F := F) d = polynomialMap (D (Fq := F) h.1) ^ ((s : ℕ) + 1) *
    polynomialMap (f s h.1 h.2) by rw [hfd, map_mul, map_pow]]
  field_simp

/-- **Corollary 6.** `H` and `∂_θ^{[0]} e_C(1), …, ∂_θ^{[N]} e_C(1)` satisfy no nonzero
polynomial relation over `A`. -/
theorem corollary16 (N : ℕ) (P : Polynomial (MvPolynomial (Fin (N + 1)) (A F)))
    (hP : P.eval₂ (MvPolynomial.eval₂Hom (polynomialMap (F := F)).toRingHom
      (fun s : Fin (N + 1) => hasseTheta (s : ℕ) (expOne (F := F)))) H = 0) : P = 0 := by
  obtain ⟨d, n, hd, hn⟩ := exists_common_denom (F := F) N
  have hvals : (fun s : Fin (N + 1) => hasseTheta (s : ℕ) (expOne (F := F))) =
      fun s : Fin (N + 1) => kernelValue (hyperNum (F := F) N s) (hyperDen N) (N + 1) +
        polynomialMap (n s) / polynomialMap d := by
    funext s
    rw [hasseTheta_expOne_eq N s (Nat.lt_succ_iff.mp s.isLt), hn s, add_comm]
  rw [hvals] at hP
  exact eq_zero_of_relation_shift d n
    (fun s : Fin (N + 1) => kernelValue (hyperNum (F := F) N s) (hyperDen N) (N + 1))
    (fun s : Fin (N + 1) => polynomialMap (n s) / polynomialMap d) H hd (fun _ => rfl)
    (eq_zero_of_relation_hyper_period N) P hP

end

end Carlitz
