module

public import CarlitzIndependence.Algebraic.AlgTheorem12Full

@[expose] public section

/-! # Theorem 1 over `k̄` (kernels over `k`)

Theorem 1 is stated over `k̄`: (1) the `x_i = S_{α_i}(R_i)` are algebraically independent
over `k̄`; (2) the sequences `F_{i,r}(h) = α_i^{q^h} K_r(T_h) R_i^{(r)}(T_h)` are linearly
independent over `k̄` modulo eventual equality. Here `k̄ = algebraicClosure k Ω` (`kbarΩ`).

* `isAlgebraic_sum_of_kernel_rel_bar`: the summation argument with coefficients in `k̄`.
* `algebraicIndependent_kbar_iff` (Theorem 1 for `α_i ∈ k̄`, `R_i = N_i/Q ∈ k(T)`):
  (1) ⇔ (2) exactly as stated. `⇐` goes through independence over `k`
  (`algebraicIndependent_iff_kIndep`) and algebraic base change; `⇒` turns a `k̄`-relation into
  the nonzero polynomial `∑ c_{i,r} X_i^{q^r} - c` over `k̄`.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ


/-- `k̄ ⊆ Ω`. -/
abbrev kbarΩ (F : Type*) [Field F] [Fintype F] : IntermediateField (k F) (Ω F) :=
  algebraicClosure (k F) (Ω F)

/-- **The summation argument of with coefficients in `k̄`.** -/
theorem isAlgebraic_sum_of_kernel_rel_bar {t : ℕ} (N : Fin t → Polynomial (A F))
    (Q : Polynomial (A F)) (h₀ : ℕ) (α : Fin t → Ω F) (hα : ∀ i, IsAlgebraic (k F) (α i))
    (s : Finset (Fin t × ℕ)) (c : Fin t × ℕ → Ω F) (hc : ∀ x, IsAlgebraic (k F) (c x))
    (hrel : ∀ᶠ h in atTop, ∑ x ∈ s, c x *
      (α x.1 ^ (q F ^ h) * algebraMap (KInf F) (Ω F) (kernelSequence (N x.1) Q x.2 h)) = 0) :
    IsAlgebraic (k F) (∑ x ∈ s, c x * algValue (α x.1) (N x.1) Q h₀ ^ (q F ^ x.2)) := by
  classical
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hrel
  set M := s.sup Prod.snd
  set n := max n₀ (h₀ + M)
  have hM : ∀ x ∈ s, x.2 ≤ M := fun x hx => Finset.le_sup (f := Prod.snd) hx
  set app : Fin t × ℕ → Ω F := fun x =>
    (∑ h ∈ Finset.Ico h₀ (n - x.2 + 1), seriesTerm (α x.1) (N x.1) Q h) ^ (q F ^ x.2)
  have htail : ∀ x ∈ s, HasSum
      (fun m => c x * (α x.1 ^ (q F ^ (m + (n + 1))) * algebraMap (KInf F) (Ω F)
          (alignedKernelTerm (N x.1) Q x.2 (m + (n + 1)))))
      (c x * (algValue (α x.1) (N x.1) Q h₀ ^ (q F ^ x.2) - app x)) := by
    intro x hx
    have hxM := hM x hx
    have h1 := hasSum_algValue_tail (α x.1) (N x.1) Q h₀ (r := x.2) (n := n) (by omega)
    refine (h1.mul_left _).congr_fun fun m => ?_
    rw [← seriesTerm_pow_eq _ _ _ (by omega : x.2 ≤ m + (n + 1)),
      show m + (n + 1) - x.2 = m + (n - x.2 + 1) by omega]
  have hsum := hasSum_sum htail
  have hzero : (fun m => ∑ x ∈ s, c x *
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
  have hval : ∑ x ∈ s, c x * algValue (α x.1) (N x.1) Q h₀ ^ (q F ^ x.2) =
      ∑ x ∈ s, c x * app x := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← heq]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hval, ← mem_algebraicClosure_iff]
  exact sum_mem fun x _ => mul_mem (mem_algebraicClosure_iff.mpr (hc x))
    (pow_mem (sum_mem fun h _ => seriesTerm_mem_algebraicClosure _ (hα _) _ _ _) _)

variable (F) in
/-- Condition (2) of Theorem 1: linear independence over `k̄` modulo eventual equality. -/
def KIndepBar {t : ℕ} (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F)) (α : Fin t → Ω F) :
    Prop :=
  ∀ (s : Finset (Fin t × ℕ)) (c : Fin t × ℕ → Ω F), (∀ x, IsAlgebraic (k F) (c x)) →
    (∀ᶠ h in atTop, ∑ x ∈ s, c x *
      (α x.1 ^ (q F ^ h) * algebraMap (KInf F) (Ω F) (kernelSequence (N x.1) Q x.2 h)) = 0) →
      ∀ x ∈ s, c x = 0

/-- **Theorem 1 as stated (over `k̄`)**, for `α_i ∈ k̄` and kernels `N_i/Q ∈ k(T)`. -/
theorem algebraicIndependent_kbar_iff {t : ℕ} (N : Fin t → Polynomial (A F))
    (Q : Polynomial (A F)) (h₀ : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (α : Fin t → Ω F)
    (hα : ∀ i, IsIntegral (k F) (α i)) :
    AlgebraicIndependent (kbarΩ F) (fun i => algValue (α i) (N i) Q h₀) ↔ KIndepBar F N Q α := by
  classical
  constructor
  · intro hind s c hc hrel x0 hx0
    by_contra hc0
    set x : Fin t → Ω F := fun i => algValue (α i) (N i) Q h₀
    have hz := isAlgebraic_sum_of_kernel_rel_bar N Q h₀ α (fun i => (hα i).isAlgebraic) s c hc hrel
    set z := ∑ y ∈ s, c y * x y.1 ^ (q F ^ y.2)
    let cK : Fin t × ℕ → kbarΩ F := fun y => ⟨c y, mem_algebraicClosure_iff.mpr (hc y)⟩
    let zK : kbarΩ F := ⟨z, mem_algebraicClosure_iff.mpr hz⟩
    let P : MvPolynomial (Fin t) (kbarΩ F) :=
      ∑ y ∈ s, MvPolynomial.C (cK y) * MvPolynomial.X y.1 ^ (q F ^ y.2) - MvPolynomial.C zK
    have hP : MvPolynomial.aeval x P = 0 := by
      simp only [P, map_sub, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        map_pow, sub_eq_zero]
      rfl
    have hq : 1 < q F := Fintype.one_lt_card
    have hcoef : P.coeff (Finsupp.single x0.1 (q F ^ x0.2)) = cK x0 := by
      have hne : (Finsupp.single x0.1 (q F ^ x0.2) : Fin t →₀ ℕ) ≠ 0 := by
        rw [Ne, Finsupp.single_eq_zero]; exact (pow_pos (by omega) _).ne'
      simp only [P, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X_pow, MvPolynomial.coeff_C, hne.symm, ite_false, sub_zero]
      rw [Finset.sum_eq_single x0]
      · simp
      · intro y _ hy
        split_ifs with h
        swap
        · rw [mul_zero]
        exfalso
        apply hy
        have h1 := Finsupp.single_eq_single_iff _ _ _ _ |>.mp h
        rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 (Nat.pow_right_injective hq h2)
        · exact absurd h1 (pow_pos (by omega) _).ne'
      · intro h; exact absurd hx0 h
    have hP0 : P ≠ 0 := fun h => by
      have := hcoef
      rw [h] at this
      have h2 : cK x0 = 0 := by rw [← this]; simp
      exact hc0 (congrArg Subtype.val h2)
    exact hP0 (hind (by rw [hP, map_zero]))
  · intro hK
    have hA : KIndep F N Q α Finset.univ := by
      intro s d _ hrel x hx
      have := hK s (fun y => algebraMap (A F) (Ω F) (d y)) (fun y => by
        rw [IsScalarTower.algebraMap_apply (A F) (k F) (Ω F)]; exact isAlgebraic_algebraMap _)
        hrel x hx
      by_contra h
      exact algebraMap_AΩ_ne_zero h this
    exact ((algebraicIndependent_iff_kIndep N Q h₀ hQ α hα).mpr hA).extendScalars _

end

end Carlitz
