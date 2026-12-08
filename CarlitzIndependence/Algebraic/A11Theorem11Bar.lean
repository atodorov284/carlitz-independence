module

public import CarlitzIndependence.Algebraic.A11Theorem11
public import CarlitzIndependence.Algebraic.AlgTheorem12Bar
public import CarlitzIndependence.Algebraic.AlgLemma62Frac

@[expose] public section

/-! # Theorem 1 with algebraic denominators

This wrapper starts with `N_i, Q ∈ Ω[T]` whose coefficients are algebraic over `k`.  It clears
`Q` by `AlgTheorem12Bar.exists_A_multiple`, shifts the starting index past the finitely many zeros
of the resulting `A`-denominator, and applies `A11Theorem11.algebraicIndependent_kbar_iffΩ` to the
equivalent kernels `(N_i M)/P`.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

/-- **Theorem 1 with a denominator in `Ω[T]` algebraic over `k`.**

For algebraic-coefficient data `N_i / Q`, one can clear the denominator by a polynomial `M` so that
`Q M = P` with `P ∈ A[T]`.  After shifting `h₀` past the finite zero set of `P(T_h)`, the theorem
is exactly `algebraicIndependent_kbar_iffΩ` for the equivalent kernels `(N_i M)/P`.
The returned representation also certifies that neither `Q(T_h)` nor `M(T_h)` vanishes on the tail.
-/
theorem algebraicIndependent_kbar_iffΩ_barDenom {t : ℕ}
    (N : Fin t → Polynomial (Ω F)) (hN : ∀ i j, IsAlgebraic (k F) ((N i).coeff j))
    (Q : Polynomial (Ω F)) (hQ : ∀ j, IsAlgebraic (k F) (Q.coeff j)) (hQ0 : Q ≠ 0)
    (α : Fin t → Ω F) (hα : ∀ i, IsAlgebraic (k F) (α i)) (h₀ : ℕ) :
    ∃ (P : Polynomial (A F)) (M : Polynomial (Ω F)) (h₁ : ℕ),
      h₀ ≤ h₁ ∧ P ≠ 0 ∧ (∀ j, IsAlgebraic (k F) (M.coeff j)) ∧
      Q * M = (P.map (algebraMap (A F) (Ω F))) ∧
      (∀ h ≥ h₁, P.eval (Tpow F h) ≠ 0) ∧
      (∀ h ≥ h₁, Q.eval (TΩ h) ≠ 0) ∧
      (∀ h ≥ h₁, M.eval (TΩ h) ≠ 0) ∧
      (AlgebraicIndependent (kbarΩ F)
          (fun i => algValueΩ (α i) (N i * M) P h₁) ↔
        KIndepBarΩ F (fun i => N i * M) P α) := by
  classical
  -- Lift the denominator to the algebraic closure of `k` inside `Ω`.
  obtain ⟨QL, hQL⟩ := (mem_lifts Q).mp
    ((lifts_iff_coeff_lifts (f := algebraMap (kbarΩ F) (Ω F)) Q).mpr fun j =>
      ⟨⟨Q.coeff j, mem_algebraicClosure_iff.mpr (hQ j)⟩, rfl⟩)
  have hQL0 : QL ≠ 0 := fun h => hQ0 (by rw [← hQL, h, Polynomial.map_zero])
  obtain ⟨P, ML, hP0, hQML⟩ := exists_A_multiple QL hQL0
  let M : Polynomial (Ω F) := ML.map (algebraMap (kbarΩ F) (Ω F))
  have hM : ∀ j, IsAlgebraic (k F) (M.coeff j) := by
    intro j
    change IsAlgebraic (k F) ((ML.map (algebraMap (kbarΩ F) (Ω F))).coeff j)
    rw [coeff_map]
    exact mem_algebraicClosure_iff.mp (ML.coeff j).2
  have hQM : Q * M = P.map (algebraMap (A F) (Ω F)) := by
    have h := congrArg (fun p : Polynomial (kbarΩ F) =>
      (p.map (algebraMap (kbarΩ F) (Ω F)))) hQML
    rw [Polynomial.map_mul, Polynomial.map_map] at h
    have hcomp : (algebraMap (kbarΩ F) (Ω F)).comp (ψAkbar (F := F)) =
        algebraMap (A F) (Ω F) := RingHom.ext fun a => rfl
    rw [← hQL]
    simpa [M, hcomp] using h
  have hP_event : ∀ᶠ h in atTop, P.eval (Tpow F h) ≠ 0 :=
    eventually_eval_Tpow_ne_zero hP0
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hP_event
  let h₁ := max h₀ (B + 1)
  have hP : ∀ h ≥ h₁, P.eval (Tpow F h) ≠ 0 := by
    intro h hh
    exact hB h (by omega)
  have hQM_eval : ∀ h, Q.eval (TΩ h) * M.eval (TΩ h) =
      algebraMap (A F) (Ω F) (P.eval (Tpow F h)) := by
    intro h
    have heval := congrArg (fun p : Polynomial (Ω F) => p.eval (TΩ h)) hQM
    simpa [eval_map, TΩ, eval₂_at_apply] using heval
  have hQ_tail : ∀ h ≥ h₁, Q.eval (TΩ h) ≠ 0 := by
    intro h hh hzero
    have hp := hP h hh
    have hEval := hQM_eval h
    rw [hzero, zero_mul] at hEval
    exact algebraMap_AΩ_ne_zero hp hEval.symm
  have hM_tail : ∀ h ≥ h₁, M.eval (TΩ h) ≠ 0 := by
    intro h hh hzero
    have hp := hP h hh
    have hEval := hQM_eval h
    rw [hzero, mul_zero] at hEval
    exact algebraMap_AΩ_ne_zero hp hEval.symm
  have hNM : ∀ i j, IsAlgebraic (k F) ((N i * M).coeff j) := by
    intro i j
    rw [coeff_mul]
    apply mem_algebraicClosure_iff.mp
    exact sum_mem fun a _ => mul_mem (mem_algebraicClosure_iff.mpr (hN i a.1))
      (mem_algebraicClosure_iff.mpr (hM a.2))
  have hthm := algebraicIndependent_kbar_iffΩ (F := F) (N := fun i => N i * M)
    hNM P h₁ hP α hα
  exact ⟨P, M, h₁, le_max_left _ _, hP0, hM, hQM, hP, hQ_tail, hM_tail, hthm⟩

end

end Carlitz
