module

public import CarlitzIndependence.Algebraic.AlgTheorem12Full
public import CarlitzIndependence.Algebraic.AlgCorollary61

@[expose] public section

/-! # Kernels with coefficients in `k̄`

For `N ∈ Ω[T]` and `Q ∈ A[T]`:

* `algValueΩ α N Q h₀ = ∑_j N_j · algValue α T^j Q h₀`, the value
  `∑_{h ≥ h₀} α^{q^h} N(T_h)/(Q(T_h) D_h)` (`hasSum_algValueΩ`);
* `kernelSeqΩ α N Q r h = α^{q^h} ∑_j N_j^{q^r} K_r(T_h) T_h^j / Q^{(r)}(T_h)`, i.e.
  `α^{q^h} K_r(T_h) N^{(r)}(T_h)/Q^{(r)}(T_h)` with `N^{(r)}` the coefficientwise `q^r`-power;
* `KIndepBarΩ`: condition (2) of Theorem 1 over `k̄`.

Linearity over `A` of `algValue` and `kernelSequence` in the kernel (`algValue_sum_C_mul`,
`kernelSequence_sum_C_mul`) and the effect of `Q ↦ Q · a` (`algValue_mul_C`,
`kernelSequence_mul_C`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

/-! ### Linearity over `A` and scaling of `Q` -/

theorem kernelTerm_sum_C_mul {ι : Type*} (s : Finset ι) (a : ι → A F) (N : ι → Polynomial (A F))
    (Q : Polynomial (A F)) (h : ℕ) :
    kernelTerm (∑ j ∈ s, Polynomial.C (a j) * N j) Q h =
      ∑ j ∈ s, polynomialMap (a j) * kernelTerm (N j) Q h := by
  simp only [kernelTerm, eval_finsetSum, eval_mul, eval_C, map_sum, map_mul, Finset.sum_div,
    mul_div_assoc]

theorem seriesTerm_sum_C_mul {ι : Type*} (s : Finset ι) (α : Ω F) (a : ι → A F)
    (N : ι → Polynomial (A F)) (Q : Polynomial (A F)) (h : ℕ) :
    seriesTerm α (∑ j ∈ s, Polynomial.C (a j) * N j) Q h =
      ∑ j ∈ s, algebraMap (A F) (Ω F) (a j) * seriesTerm α (N j) Q h := by
  rw [seriesTerm, kernelTerm_sum_C_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [seriesTerm, map_mul, algebraMap_polynomialMap]
  ring

theorem algValue_sum_C_mul {ι : Type*} (s : Finset ι) (α : Ω F) (a : ι → A F)
    (N : ι → Polynomial (A F)) (Q : Polynomial (A F)) (h₀ : ℕ) :
    algValue α (∑ j ∈ s, Polynomial.C (a j) * N j) Q h₀ =
      ∑ j ∈ s, algebraMap (A F) (Ω F) (a j) * algValue α (N j) Q h₀ := by
  have h1 := hasSum_algValue α (∑ j ∈ s, Polynomial.C (a j) * N j) Q h₀
  have h2 : HasSum (fun h => ∑ j ∈ s, algebraMap (A F) (Ω F) (a j) * seriesTerm α (N j) Q (h + h₀))
      (∑ j ∈ s, algebraMap (A F) (Ω F) (a j) * algValue α (N j) Q h₀) :=
    hasSum_sum fun j _ => (hasSum_algValue α (N j) Q h₀).mul_left _
  refine h1.unique (h2.congr_fun fun h => ?_)
  rw [seriesTerm_sum_C_mul]

theorem twist_sum_C_mul {ι : Type*} (s : Finset ι) (r : ℕ) (a : ι → A F)
    (N : ι → Polynomial (A F)) :
    twist (F := F) r (∑ j ∈ s, Polynomial.C (a j) * N j) =
      ∑ j ∈ s, Polynomial.C (a j ^ (q F ^ r)) * twist r (N j) := by
  simp only [twist, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polyFrobenius_apply]

theorem kernelSequence_sum_C_mul {ι : Type*} (s : Finset ι) (a : ι → A F)
    (N : ι → Polynomial (A F)) (Q : Polynomial (A F)) (r h : ℕ) :
    kernelSequence (∑ j ∈ s, Polynomial.C (a j) * N j) Q r h =
      ∑ j ∈ s, polynomialMap (a j) ^ (q F ^ r) * kernelSequence (N j) Q r h := by
  simp only [kernelSequence, twist_sum_C_mul, eval_finsetSum, eval_mul, eval_pow, eval_C, map_sum,
    map_mul, map_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem algValue_mul_C (α : Ω F) (N Q : Polynomial (A F)) {a : A F} (ha : a ≠ 0) (h₀ : ℕ) :
    algebraMap (A F) (Ω F) a * algValue α N (Q * Polynomial.C a) h₀ = algValue α N Q h₀ := by
  have h1 := (hasSum_algValue α N (Q * Polynomial.C a) h₀).mul_left (algebraMap (A F) (Ω F) a)
  refine h1.unique ((hasSum_algValue α N Q h₀).congr_fun fun h => ?_)
  have hpa : polynomialMap a ≠ 0 := polynomialMap_ne_zero ha
  rw [seriesTerm, seriesTerm, kernelTerm, kernelTerm, eval_mul, eval_C, algebraMap_AΩ,
    mul_left_comm, ← map_mul]
  congr 2
  rw [map_mul, mul_comm (polynomialMap (Q.eval (Tpow F (h + h₀)))), mul_assoc,
    mul_div_assoc', mul_div_mul_left _ _ hpa]

theorem kernelSequence_mul_C (N Q : Polynomial (A F)) {a : A F} (ha : a ≠ 0) (r h : ℕ) :
    polynomialMap a ^ (q F ^ r) * kernelSequence N (Q * Polynomial.C a) r h =
      kernelSequence N Q r h := by
  have hpa : polynomialMap a ^ (q F ^ r) ≠ 0 := pow_ne_zero _ (polynomialMap_ne_zero ha)
  have htw : twist (F := F) r (Polynomial.C a) = Polynomial.C (a ^ (q F ^ r)) := by
    rw [twist, Polynomial.map_C]; simp [polyFrobenius_apply]
  rw [kernelSequence, kernelSequence, twist_mul', htw, eval_mul, eval_C, map_mul, map_pow, mul_comm (polynomialMap ((twist r Q).eval (Tpow F h))), mul_div_assoc',
    mul_div_mul_left _ _ hpa]

/-! ### Kernels in `Ω[T]` -/

/-- The value `∑_{h ≥ h₀} α^{q^h} N(T_h)/(Q(T_h) D_h)` for `N ∈ Ω[T]`. -/
def algValueΩ (α : Ω F) (N : Polynomial (Ω F)) (Q : Polynomial (A F)) (h₀ : ℕ) : Ω F :=
  ∑ j ∈ Finset.range (N.natDegree + 1), N.coeff j * algValue α (X ^ j) Q h₀

theorem algValueΩ_eq_sum (α : Ω F) (N : Polynomial (Ω F)) (Q : Polynomial (A F)) (h₀ : ℕ)
    {J : ℕ} (hJ : N.natDegree < J) :
    algValueΩ α N Q h₀ = ∑ j ∈ Finset.range J, N.coeff j * algValue α (X ^ j) Q h₀ := by
  rw [algValueΩ]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j _ hj => ?_
  rw [coeff_eq_zero_of_natDegree_lt (by simp at hj; omega), zero_mul]

theorem hasSum_algValueΩ (α : Ω F) (N : Polynomial (Ω F)) (Q : Polynomial (A F)) (h₀ : ℕ) :
    HasSum (fun h => α ^ (q F ^ (h + h₀)) * N.eval (TΩ (h + h₀)) /
      algebraMap (A F) (Ω F) (Q.eval (Tpow F (h + h₀)) * D (Fq := F) (h + h₀)))
      (algValueΩ α N Q h₀) := by
  have h2 : HasSum (fun h => ∑ j ∈ Finset.range (N.natDegree + 1),
      N.coeff j * seriesTerm α (X ^ j) Q (h + h₀)) (algValueΩ α N Q h₀) :=
    hasSum_sum fun j _ => (hasSum_algValue α (X ^ j) Q h₀).mul_left _
  refine h2.congr_fun fun h => ?_
  rw [eval_eq_sum_range, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [seriesTerm_X_pow]
  ring

/-- The kernel sequence `α^{q^h} K_r(T_h) N^{(r)}(T_h)/Q^{(r)}(T_h)` for `N ∈ Ω[T]`. -/
def kernelSeqΩ (α : Ω F) (N : Polynomial (Ω F)) (Q : Polynomial (A F)) (r h : ℕ) : Ω F :=
  α ^ (q F ^ h) * ∑ j ∈ Finset.range (N.natDegree + 1),
    N.coeff j ^ (q F ^ r) * algebraMap (KInf F) (Ω F) (kernelSequence (X ^ j) Q r h)

theorem kernelSeqΩ_eq_sum (α : Ω F) (N : Polynomial (Ω F)) (Q : Polynomial (A F)) (r h : ℕ)
    {J : ℕ} (hJ : N.natDegree < J) :
    kernelSeqΩ α N Q r h = α ^ (q F ^ h) * ∑ j ∈ Finset.range J,
      N.coeff j ^ (q F ^ r) * algebraMap (KInf F) (Ω F) (kernelSequence (X ^ j) Q r h) := by
  rw [kernelSeqΩ]
  congr 1
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j _ hj => ?_
  have hq0 : q F ^ r ≠ 0 := pow_ne_zero _ Fintype.card_ne_zero
  rw [coeff_eq_zero_of_natDegree_lt (by simp at hj; omega), zero_pow hq0, zero_mul]

variable (F) in
/-- **Condition (2) of Theorem 1 over `k̄`** for kernels `N_i/Q` with `N_i ∈ Ω[T]`. -/
def KIndepBarΩ {t : ℕ} (N : Fin t → Polynomial (Ω F)) (Q : Polynomial (A F)) (α : Fin t → Ω F) :
    Prop :=
  ∀ (s : Finset (Fin t × ℕ)) (c : Fin t × ℕ → Ω F), (∀ x, IsAlgebraic (k F) (c x)) →
    (∀ᶠ h in atTop, ∑ x ∈ s, c x * kernelSeqΩ (α x.1) (N x.1) Q x.2 h = 0) →
      ∀ x ∈ s, c x = 0

end

end Carlitz
