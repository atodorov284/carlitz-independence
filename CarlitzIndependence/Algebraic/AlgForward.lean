module

public import CarlitzIndependence.Algebraic.AlgCorollary15Prep

@[expose] public section

/-! # The easy direction of Theorem 1 at algebraic arguments

If the kernel sequences `α_i^{q^h} K_r(T_h) R_i^{(r)}(T_h)` satisfy an eventual linear relation
with coefficients `d_{i,r} ∈ A`, then the affine `q`-linear combination
`∑ d_{i,r} x_i^{q^r}` of the values `x_i = S_{α_i}(R_i)` (summed from `h₀`) equals a finite
approximant, hence is algebraic over `k` (`isAlgebraic_sum_of_kernel_rel`). For `α_i ∈ k` the
approximant lies in `k`, which is the statement of
(`Kernels/KernelDependence.exists_affine_qLinear_relation`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ


theorem hasSum_algValue (α : Ω F) (N Q : Polynomial (A F)) (h₀ : ℕ) :
    HasSum (fun h => seriesTerm α N Q (h + h₀)) (algValue α N Q h₀) :=
  (hasSum_nat_add_iff' h₀).mpr (hasSum_seriesValue _ _ _)

/-- The tail after the twisted approximant. -/
theorem hasSum_algValue_tail (α : Ω F) (N Q : Polynomial (A F)) (h₀ : ℕ) {r n : ℕ}
    (hn : h₀ ≤ n - r + 1) :
    HasSum (fun m => seriesTerm α N Q (m + (n - r + 1)) ^ (q F ^ r))
      (algValue α N Q h₀ ^ (q F ^ r) -
        (∑ h ∈ Finset.Ico h₀ (n - r + 1), seriesTerm α N Q h) ^ (q F ^ r)) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  have h1 := (hasSum_nat_add_iff' k).mpr (hasSum_algValue α N Q h₀)
  have h2 : ∑ h ∈ Finset.range k, seriesTerm α N Q (h + h₀) =
      ∑ h ∈ Finset.Ico h₀ (n - r + 1), seriesTerm α N Q h := by
    rw [hk, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun h _ => by rw [add_comm]
  erw [h2] at h1
  have h3 := HasSum.pow_q h1 r
  simp only [← omegaFrobenius_apply, map_sub] at h3
  simp only [omegaFrobenius_apply] at h3
  refine h3.congr_fun fun m => ?_
  rw [hk, show m + k + h₀ = m + (h₀ + k) by ring]

/-- A twisted term is `α^{q^m}` times the aligned kernel term. -/
theorem seriesTerm_pow_eq (α : Ω F) (N Q : Polynomial (A F)) {r m : ℕ} (hrm : r ≤ m) :
    seriesTerm α N Q (m - r) ^ (q F ^ r) =
      α ^ (q F ^ m) * algebraMap (KInf F) (Ω F) (alignedKernelTerm N Q r m) := by
  rw [seriesTerm, mul_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hrm, ← map_pow,
    kernelTerm_pow_eq_aligned _ _ _ _ hrm]

/-- A term `α^{q^h} N(T_h)/(Q(T_h) D_h)` is algebraic over `k` when `α` is. -/
theorem seriesTerm_mem_algebraicClosure (α : Ω F) (hα : IsAlgebraic (k F) α)
    (N Q : Polynomial (A F)) (h : ℕ) :
    seriesTerm α N Q h ∈ algebraicClosure (k F) (Ω F) := by
  rw [seriesTerm, kernelTerm, map_div₀, map_mul, ← algebraMap_AΩ, ← algebraMap_AΩ,
    ← algebraMap_AΩ]
  exact mul_mem (pow_mem (mem_algebraicClosure_iff.mpr hα) _)
    (div_mem (algebraMap_A_mem_algebraicClosure _)
      (mul_mem (algebraMap_A_mem_algebraicClosure _) (algebraMap_A_mem_algebraicClosure _)))

/-- ** at algebraic arguments.** An eventual relation among the kernel sequences
makes the corresponding affine `q`-linear combination of the values algebraic over `k`. -/
theorem isAlgebraic_sum_of_kernel_rel {t : ℕ} (N : Fin t → Polynomial (A F))
    (Q : Polynomial (A F)) (h₀ : ℕ) (α : Fin t → Ω F) (hα : ∀ i, IsAlgebraic (k F) (α i))
    (s : Finset (Fin t × ℕ)) (d : Fin t × ℕ → A F)
    (hrel : ∀ᶠ h in atTop, ∑ x ∈ s, algebraMap (A F) (Ω F) (d x) *
      (α x.1 ^ (q F ^ h) * algebraMap (KInf F) (Ω F) (kernelSequence (N x.1) Q x.2 h)) = 0) :
    IsAlgebraic (k F)
      (∑ x ∈ s, algebraMap (A F) (Ω F) (d x) * algValue (α x.1) (N x.1) Q h₀ ^ (q F ^ x.2)) := by
  classical
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hrel
  set M := s.sup Prod.snd
  set n := max n₀ (h₀ + M)
  have hM : ∀ x ∈ s, x.2 ≤ M := fun x hx => Finset.le_sup (f := Prod.snd) hx
  set app : Fin t × ℕ → Ω F := fun x =>
    (∑ h ∈ Finset.Ico h₀ (n - x.2 + 1), seriesTerm (α x.1) (N x.1) Q h) ^ (q F ^ x.2)
  -- the tails
  have htail : ∀ x ∈ s, HasSum
      (fun m => algebraMap (A F) (Ω F) (d x) *
        (α x.1 ^ (q F ^ (m + (n + 1))) * algebraMap (KInf F) (Ω F)
          (alignedKernelTerm (N x.1) Q x.2 (m + (n + 1)))))
      (algebraMap (A F) (Ω F) (d x) * (algValue (α x.1) (N x.1) Q h₀ ^ (q F ^ x.2) - app x)) := by
    intro x hx
    have hxM := hM x hx
    have h1 := hasSum_algValue_tail (α x.1) (N x.1) Q h₀ (r := x.2) (n := n) (by omega)
    refine (h1.mul_left _).congr_fun fun m => ?_
    rw [← seriesTerm_pow_eq _ _ _ (by omega : x.2 ≤ m + (n + 1)),
      show m + (n + 1) - x.2 = m + (n - x.2 + 1) by omega]
  have hsum := hasSum_sum htail
  have hzero : (fun m => ∑ x ∈ s, algebraMap (A F) (Ω F) (d x) *
      (α x.1 ^ (q F ^ (m + (n + 1))) * algebraMap (KInf F) (Ω F)
        (alignedKernelTerm (N x.1) Q x.2 (m + (n + 1))))) = fun _ => 0 := by
    funext m
    have hrelm := hn₀ (m + (n + 1)) (by omega)
    have hD : ∀ x : Fin t × ℕ, alignedKernelTerm (N x.1) Q x.2 (m + (n + 1)) =
        kernelSequence (N x.1) Q x.2 (m + (n + 1)) *
          (polynomialMap (D (Fq := F) (m + (n + 1))))⁻¹ := fun x => by
      rw [alignedKernelTerm, kernelSequence, ← div_eq_mul_inv, div_div]
    simp only [hD, map_mul]
    rw [← mul_zero (algebraMap (KInf F) (Ω F) (polynomialMap (D (Fq := F) (m + (n + 1))))⁻¹),
      ← hrelm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hzero] at hsum
  have heq := hsum.unique hasSum_zero
  have hval : ∑ x ∈ s, algebraMap (A F) (Ω F) (d x) * algValue (α x.1) (N x.1) Q h₀ ^ (q F ^ x.2) =
      ∑ x ∈ s, algebraMap (A F) (Ω F) (d x) * app x := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← heq]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hval, ← mem_algebraicClosure_iff]
  exact sum_mem fun x _ => mul_mem (algebraMap_A_mem_algebraicClosure _)
    (pow_mem (sum_mem fun h _ => seriesTerm_mem_algebraicClosure _ (hα _) _ _ _) _)

end

end Carlitz
