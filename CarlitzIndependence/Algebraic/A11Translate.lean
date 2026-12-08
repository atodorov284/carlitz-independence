module

public import CarlitzIndependence.Algebraic.A11Rel

@[expose] public section

/-! # Translation coefficients over an arbitrary coefficient ring

Generic version of `Kernels/Translate` (there for coefficients in `A`): for
`p ∈ R[X_1..X_t]` and an exponent vector `f`, `F_f(Y) = ∑_{m ≥ f, m ≠ f} binom(m,f) c_m Y^{m-f}`,
and for any ring hom `φ: R → S`, `p^φ(y + δ) - p^φ(y) = ∑_f y^f F_f^φ(δ)`
(`eval₂_add_sub_transG`). Used with `R = B` and `φ = (·)^{q^r}` (relations over `B`).
-/

namespace Carlitz

open Polynomial

noncomputable section

namespace TransG

variable {R : Type*} [CommRing R] {t : ℕ}

/-- The exponent vectors `f ≤ m`, `m ∈ supp p`. -/
def transIdxG (p : MvPolynomial (Fin t) R) : Finset (Fin t → ℕ) :=
  p.support.biUnion fun m => Fintype.piFinset fun i => Finset.range (m i + 1)

/-- The monomials of `p` strictly above `f`. -/
def aboveG (p : MvPolynomial (Fin t) R) (f : Fin t → ℕ) : Finset (Fin t →₀ ℕ) :=
  p.support.filter fun m => (∀ i, f i ≤ m i) ∧ (⇑m ≠ f)

/-- The translation coefficient `F_f(Y)`. -/
def transCoeffG (p : MvPolynomial (Fin t) R) (f : Fin t → ℕ) : MvPolynomial (Fin t) R :=
  ∑ m ∈ aboveG p f, MvPolynomial.monomial (m - Finsupp.equivFunOnFinite.symm f)
    ((∏ i, ((m i).choose (f i) : R)) * p.coeff m)

variable {S : Type*} [CommRing S]

theorem prod_add_pow_subG (y δ : Fin t → S) (m : Fin t → ℕ) :
    ∏ i, (y i + δ i) ^ m i - ∏ i, y i ^ m i =
      ∑ f ∈ (Fintype.piFinset fun i => Finset.range (m i + 1)).erase m,
        ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : S)) := by
  have hexp : ∏ i, (y i + δ i) ^ m i = ∑ f ∈ Fintype.piFinset fun i => Finset.range (m i + 1),
      ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : S)) := by
    simp_rw [add_pow]
    exact Finset.prod_univ_sum _ _
  have hm : m ∈ Fintype.piFinset fun i => Finset.range (m i + 1) := by
    simp [Fintype.mem_piFinset]
  rw [hexp, ← Finset.add_sum_erase _ _ hm]
  simp

/-- **Translation identity.** -/
theorem eval₂_add_sub_transG (φ : R →+* S) (y δ : Fin t → S) (p : MvPolynomial (Fin t) R) :
    MvPolynomial.eval₂ φ (fun i => y i + δ i) p - MvPolynomial.eval₂ φ y p =
      ∑ f ∈ transIdxG p, (∏ i, y i ^ f i) * MvPolynomial.eval₂ φ δ (transCoeffG p f) := by
  classical
  have hL : MvPolynomial.eval₂ φ (fun i => y i + δ i) p - MvPolynomial.eval₂ φ y p =
      ∑ m ∈ p.support, ∑ f ∈ (Fintype.piFinset fun i => Finset.range (m i + 1)).erase ⇑m,
        φ (p.coeff m) * ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : S)) := by
    rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [← mul_sub, prod_add_pow_subG, Finset.mul_sum]
  have hterm (f : Fin t → ℕ) (m : Fin t →₀ ℕ) :
      (∏ i, y i ^ f i) * (φ ((∏ i, ((m i).choose (f i) : R)) * p.coeff m) *
        ∏ i, δ i ^ ((m - Finsupp.equivFunOnFinite.symm f) i)) =
      φ (p.coeff m) * ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : S)) := by
    rw [map_mul, map_prod]
    simp only [map_natCast, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_equivFunOnFinite_symm,
      Finset.prod_mul_distrib]
    ring
  have hR : ∑ f ∈ transIdxG p, (∏ i, y i ^ f i) * MvPolynomial.eval₂ φ δ (transCoeffG p f) =
      ∑ f ∈ transIdxG p, ∑ m ∈ aboveG p f, φ (p.coeff m) *
        ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : S)) := by
    apply Finset.sum_congr rfl
    intro f _
    rw [transCoeffG, MvPolynomial.eval₂_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hterm f m]
  rw [hL, hR]
  refine (Finset.sum_comm' ?_).symm
  intro f m
  simp only [transIdxG, aboveG, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase,
    Fintype.mem_piFinset, Finset.mem_range, MvPolynomial.mem_support_iff]
  constructor
  · rintro ⟨-, hm, hle, hne⟩
    exact ⟨⟨Ne.symm hne, fun i => Nat.lt_succ_of_le (hle i)⟩, hm⟩
  · rintro ⟨⟨hne, hlt⟩, hm⟩
    exact ⟨⟨m, hm, hlt⟩, hm, fun i => Nat.le_of_lt_succ (hlt i), Ne.symm hne⟩

theorem constantCoeff_transCoeffG (p : MvPolynomial (Fin t) R) (f : Fin t → ℕ) :
    MvPolynomial.constantCoeff (transCoeffG p f) = 0 := by
  classical
  rw [transCoeffG, map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨-, hle, hne⟩ := Finset.mem_filter.mp hm
  rw [MvPolynomial.constantCoeff_monomial]
  split_ifs with h
  · exfalso
    apply hne
    funext i
    have := DFunLike.congr_fun h i
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.coe_zero, Pi.zero_apply] at this
    have := hle i
    omega
  · rfl

theorem totalDegree_transCoeffG_le (p : MvPolynomial (Fin t) R) (f : Fin t → ℕ) :
    (transCoeffG p f).totalDegree ≤ p.totalDegree := by
  classical
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hmem : m ∈ p.support := (Finset.mem_filter.mp hm).1
  refine le_trans ?_ (MvPolynomial.le_totalDegree hmem)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Finsupp.coe_tsub, Pi.sub_apply]
    exact Nat.sub_le _ _

theorem sum_lt_of_transCoeffG_ne_zero (p : MvPolynomial (Fin t) R) (f : Fin t → ℕ)
    (hf : transCoeffG p f ≠ 0) : ∑ i, f i < p.totalDegree := by
  classical
  obtain ⟨m, hm⟩ : (aboveG p f).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hf (by rw [transCoeffG, h, Finset.sum_empty])
  obtain ⟨hmem, hle, hne⟩ := Finset.mem_filter.mp hm
  refine lt_of_lt_of_le ?_ (MvPolynomial.le_totalDegree hmem)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  obtain ⟨j, hj⟩ : ∃ j, f j ≠ m j := by
    by_contra h
    push Not at h
    exact hne (funext fun i => (h i).symm)
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j) hj⟩

theorem mem_transIdxG_of_ne_zero (p : MvPolynomial (Fin t) R) {f : Fin t → ℕ}
    (hf : transCoeffG p f ≠ 0) : f ∈ transIdxG p := by
  classical
  obtain ⟨m, hm⟩ : (aboveG p f).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hf (by rw [transCoeffG, h, Finset.sum_empty])
  obtain ⟨hmem, hle, -⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_biUnion.mpr ⟨m, hmem, Fintype.mem_piFinset.mpr fun i =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i))⟩

end TransG

end

end Carlitz
