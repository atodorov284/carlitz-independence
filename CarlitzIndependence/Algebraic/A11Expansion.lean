module

public import CarlitzIndependence.Algebraic.A11KT

@[expose] public section

/-! # The coefficient expansion for kernels and relations over `B`

Kernels with algebraic coefficients are `N = ∑_l η_l N_l` (`N_l ∈ A[T]`); their early-error
polynomial is `∑_l η_l^{q^r} E_{α, N_l, r, n}(S)` (`errPolyηΩ`). Relations have coefficients
`c_s = ∑_l a_{s,l} η_l ∈ B` (`a_{s,l} ∈ A`), twisted to `c_s^{q^r} = ∑_l η_l^{q^r} a_{s,l}(θ^{q^r})`
(`twCη`). `exists_expansionηΩ` is in this setting, with `θ`-degree `expDegη`.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ

variable {L : IntermediateField (k F) (Ω F)} (E : EtaBasis L)

/-- The early-error polynomial of the kernel `∑_l η_l N_l` at the argument `α`. -/
def errPolyηΩ (α : Ω F) (Nη : Fin E.m → Polynomial (A F)) (Q : Polynomial (A F)) (n g r : ℕ) :
    Polynomial (Ω F) :=
  ∑ l, Polynomial.C (E.η l ^ (q F ^ r)) * errPolyΩ α (Nη l) Q n g r

/-- The twisted relation coefficient `(∑_l a_l η_l)^{q^r}`. -/
def twCη (a : Fin E.m → A F) (r : ℕ) : Polynomial (Ω F) :=
  ∑ l, Polynomial.C (E.η l ^ (q F ^ r)) *
    Polynomial.C (algebraMap (A F) (Ω F) (twEval r ((a l).map (algebraMap F (A F)))))

/-- The `θ`-degree of the expansion. -/
def expDegη (F : Type*) [Fintype F] (D g cdeg cbN cbQ Tc : ℕ) : ℕ :=
  cdeg + D * (cbN + g * cbQ) + (2 * D + 1) * carryDeg F (D * q F ^ g) + (3 * D + 2) * Tc +
    D * (g * cbQ)

variable {E}

theorem ukt_errPolyηΩ {α : Ω F} {cα : ℕ} (hα : Good L cα α) (Nη : Fin E.m → Polynomial (A F))
    (Q : Polynomial (A F)) (h₀ g d cbN : ℕ) (hcbN : ∀ l, coeffBound (Nη l) ≤ cbN)
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) :
    UKTηΩ E (h₀ + d) d (fun n => Qtot Q n g) 1 (q F ^ g) (cbN + g * coeffBound Q)
      (fun n => errPolyηΩ E α Nη Q n g) := by
  have h := UKTηΩ.sum (E := E) (Finset.univ : Finset (Fin E.m)) (f := fun l n r =>
    Polynomial.C (E.η l ^ (q F ^ r)) * errPolyΩ α (Nη l) Q n g r) fun l _ =>
    ((ukt'Ω_errPolyΩ hα (Nη l) Q h₀ g d hQ).mono (T' := cbN + g * coeffBound Q) le_rfl
      (Nat.add_le_add_right (hcbN l) _)).mul_eta (E := E) l
  exact h

theorem ukt_twCη (a : Fin E.m → A F) {cdeg : ℕ} (ha : ∀ l, (a l).natDegree ≤ cdeg)
    (n₀ d : ℕ) (Qs : ℕ → Polynomial (A F)) :
    UKTηΩ E n₀ d Qs 0 0 cdeg (fun _ r => twCη E a r) := by
  refine UKTηΩ.sum (E := E) (Finset.univ : Finset (Fin E.m)) (f := fun l _ r =>
    Polynomial.C (E.η l ^ (q F ^ r)) *
      Polynomial.C (algebraMap (A F) (Ω F) (twEval r ((a l).map (algebraMap F (A F)))))) ?_
  intro l _
  exact (UKT'Ω.const (L := L) (n₀ := n₀) (d := d) (Qs := Qs) (T₀ := cdeg) (H₀ := 0)
    (Φ₀ := (a l).map (algebraMap F (A F)))
    (by rw [natDegree_map_eq_of_injective (algebraMap F (A F)).injective]; exact ha l)
    (fun i => by simp [coeff_map])).mul_eta (E := E) l

/-- ** for kernels and relations over `B`.** -/
theorem exists_expansionηΩ {t : ℕ} (α : Fin t → Ω F) {cα : ℕ} (hα : ∀ i, Good L cα (α i))
    (Nη : Fin t → Fin E.m → Polynomial (A F)) (Q : Polynomial (A F))
    (h₀ g d D : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (S : Finset (Fin t →₀ ℕ))
    (a : (Fin t →₀ ℕ) → Fin E.m → A F) (hS : ∀ s ∈ S, ∑ i ∈ s.support, s i ≤ D)
    {cdeg cbN : ℕ} (hcdeg : ∀ s l, (a s l).natDegree ≤ cdeg)
    (hcbN : ∀ i l, coeffBound (Nη i l) ≤ cbN) :
    UKTηΩ E (h₀ + d) d (fun n => Qtot Q n g) D (D * q F ^ g)
      (expDegη F D g cdeg cbN (coeffBound Q) E.Tc)
      (fun n r => ∑ s ∈ S, twCη E (a s) r *
        ∏ i ∈ s.support, errPolyηΩ E (α i) (Nη i) Q n g r ^ s i) := by
  classical
  set K := carryDeg F (D * q F ^ g)
  set TE := cbN + g * coeffBound Q
  have hE (i : Fin t) := ukt_errPolyηΩ (E := E) (hα i) (Nη i) Q h₀ g d cbN (hcbN i) hQ
  have hQd (n : ℕ) := natDegree_Qtot_le Q n g
  have hQc (n : ℕ) := coeffDegLE_Qtot (F := F) Q n g
  refine UKTηΩ.sum (E := E) S fun s hs => ?_
  have hdeg := hS s hs
  have hc := ukt_twCη (E := E) (a s) (hcdeg s) (h₀ + d) d (fun n => Qtot Q n g)
  have hpow (i : Fin t) (hi : i ∈ s.support) :
      UKTηΩ E (h₀ + d) d (fun n => Qtot Q n g) (s i * 1) (s i * q F ^ g)
        (E.Tc + s i * (TE + E.Tc + K)) (fun n r => errPolyηΩ E (α i) (Nη i) Q n g r ^ s i) :=
    (hE i).pow (s i) (by
      have : s i ≤ D := (Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) hi).trans hdeg
      exact Nat.mul_le_mul_right _ this)
  have hMsum : ∑ i ∈ s.support, s i * q F ^ g ≤ D * q F ^ g := by
    rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hdeg
  have hp := UKTηΩ.prod (E := E) (n₀ := h₀ + d) (d := d) (Qs := fun n => Qtot Q n g) s.support
    (ℓ := fun i => s i * 1) (M := fun i => s i * q F ^ g)
    (T := fun i => E.Tc + s i * (TE + E.Tc + K))
    (f := fun i n r => errPolyηΩ E (α i) (Nη i) Q n g r ^ s i) hpow hMsum
  have hm := hc.mul hp (Mx := D * q F ^ g) (by rw [zero_add]; exact hMsum)
  have hr := hm.raise (ℓ' := D) (by simpa using hdeg) hQd hQc
  refine hr.mono (by rw [zero_add]; exact hMsum) ?_
  have hcard : s.support.card ≤ ∑ i ∈ s.support, s i := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  set k := ∑ i ∈ s.support, s i with hk_def
  have hsumT : ∑ i ∈ s.support, (E.Tc + s i * (TE + E.Tc + K) + E.Tc + K) =
      s.support.card * (2 * E.Tc + K) + k * (TE + E.Tc + K) := by
    rw [hk_def, Finset.sum_mul, Finset.card_eq_sum_ones, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsub : (D - (0 + ∑ i ∈ s.support, s i * 1)) * (g * coeffBound Q) ≤
      D * (g * coeffBound Q) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  rw [hsumT]
  unfold expDegη
  have e1 : k * (TE + E.Tc + K) ≤ D * (TE + E.Tc + K) := Nat.mul_le_mul_right _ hdeg
  have e2 : s.support.card * (2 * E.Tc + K) ≤ D * (2 * E.Tc + K) :=
    Nat.mul_le_mul_right _ (hcard.trans hdeg)
  simp only [TE, K] at e1 e2 hsub ⊢
  nlinarith

end

end Carlitz
