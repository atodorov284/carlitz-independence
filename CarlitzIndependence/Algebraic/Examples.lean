module

public import CarlitzIndependence.Algebraic.AlgCorollary15
public import CarlitzIndependence.Algebraic.A11Corollary61

@[expose] public section

/-! # Small specialization checks for the general Carlitz theorems

These examples instantiate Theorem 5 at `t = 1`, `α = 1`, `N = 0`, and Corollary 7 at a
family indexed by `Fin 2`.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- The `t = 1`, `α = 1`, `N = 0` specialization of Theorem 5, containing Theorem 3's
`e_C(1)` and normalized period generators. -/
theorem algebraicIndependent_cor14_specialized :
    AlgebraicIndependent (k F) (fun o : Option (Fin 1 × Fin 1) =>
      o.elim (AlgKernelRel.ιK (H (F := F))) (fun _ => hypExpΩ (1 : Ω F) 0)) := by
  let α : Fin 1 → Ω F := fun _ => 1
  have hα : ∀ i, IsIntegral (k F) (α i) := by
    intro i
    simpa [α] using (isIntegral_one : IsIntegral (k F) (1 : Ω F))
  have hind : LinearIndependent (k F) α := by
    rw [linearIndependent_subsingleton_index_iff]
    simp [α]
  simpa [α] using algebraicIndependent_hypExpΩ_H (F := F) α hα hind 0

/-- Two kernels satisfying condition (2) give transcendence degree two by Corollary 7. -/
theorem trdeg_two_value_family {N : Fin 2 → Polynomial (Ω F)}
    (hN : ∀ i j, IsAlgebraic (k F) ((N i).coeff j)) (Q : Polynomial (A F)) (h₀ : ℕ)
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (α : Fin 2 → Ω F)
    (hα : ∀ i, IsAlgebraic (k F) (α i))
    (hI : KIndepBarΩOn F N Q α Finset.univ) :
    Algebra.trdeg (k F) (IntermediateField.adjoin (k F)
      (Set.range fun i => algValueΩ (α i) (N i) Q h₀)) = 2 := by
  have hmax : ∀ J : Finset (Fin 2), KIndepBarΩOn F N Q α J → J.card ≤ (Finset.univ : Finset (Fin 2)).card := by
    intro J _
    exact Finset.card_le_card (Finset.subset_univ J)
  simpa using trdeg_eq_of_maximal_kIndepBarΩ (I := (Finset.univ : Finset (Fin 2))) N hN Q h₀ hQ α hα hI hmax

end

end Carlitz
