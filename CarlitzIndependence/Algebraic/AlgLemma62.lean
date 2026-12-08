module

public import CarlitzIndependence.Algebraic.AlgCorollary13
public import CarlitzIndependence.LinearAlgebra.Moore

@[expose] public section

/-! # (polynomial case) and Theorem 4 at algebraic arguments

Let `α_1, …, α_t ∈ Ω` be linearly independent over `k` and `P_i ∈ A[T]`. If
`∑_i α_i^{q^h} P_i(T_h) = 0` for all large `h`, then every `P_i = 0` (`lemma62Ω`): writing
`P_i = ∑_j c_{ij} T^j`, the relation reads `∑_{i,j} c_{ij} (α_i θ^j)^{q^h} = 0`; the elements
`α_i θ^j` are `F`-independent (`linearIndependent_mul_thetaPowΩ`), so the shifted Moore matrix of
consecutive Frobenius powers is invertible (`mooreMatrix_shift_det_ne_zero`) and all `c_{ij} = 0`.

With it, Theorem 4 holds unconditionally (`algebraicIndependent_expΩ`): for `α_i ∈ Ω`
algebraic and `k`-linearly independent, the `e_C(α_i)` satisfy no nonzero polynomial relation
over `A`.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] algebraAΩ algebraFΩ

/-- **, polynomial case.** -/
theorem lemma62Ω {t : ℕ} (α : Fin t → Ω F) (hα : LinearIndependent (k F) α)
    (P : Fin t → Polynomial (A F))
    (h : ∀ᶠ h in atTop, ∑ i, α i ^ (q F ^ h) *
      algebraMap (A F) (Ω F) ((P i).eval (Tpow F h)) = 0) : ∀ i, P i = 0 := by
  classical
  set D := ∑ i, (P i).natDegree
  have hD (i : Fin t) : (P i).natDegree ≤ D :=
    Finset.single_le_sum (f := fun i => (P i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  -- `A`-independence of the `α_i`
  have hAind : ∀ e : Fin t → A F, ∑ i, algebraMap (A F) (Ω F) (e i) * α i = 0 → ∀ i, e i = 0 := by
    intro e he i
    have := Fintype.linearIndependent_iff.mp hα (fun i => algebraMap (A F) (k F) (e i)) (by
      rw [← he]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      rfl) i
    exact IsFractionRing.injective (A F) (k F) (by rw [this, map_zero])
  -- the family `α_i θ^j` and the coefficients
  let y : Fin t × Fin (D + 1) → Ω F := fun p => α p.1 * AlgKernelRel.thetaPow (F := F) (p.2 : ℕ)
  have hy : LinearIndependent F y := linearIndependent_mul_thetaPowΩ α D hAind
  let c : Fin t × Fin (D + 1) → Ω F := fun p => algebraMap (A F) (Ω F) ((P p.1).coeff p.2)
  -- the relation in these terms
  have hrel : ∀ h, ∑ i, α i ^ (q F ^ h) * algebraMap (A F) (Ω F) ((P i).eval (Tpow F h)) =
      ∑ p, y p ^ (q F ^ h) * c p := by
    intro h
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hD i)), map_sum, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [y, c, map_mul, map_pow, mul_pow, thetaPow_eq, Tpow]
    rw [← pow_mul, ← pow_mul, mul_comm (q F ^ h), thetaΩ]
    ring
  obtain ⟨H, hH⟩ := Filter.eventually_atTop.mp h
  -- reindex along `Fin m`
  let e := Fintype.equivFin (Fin t × Fin (D + 1))
  set m := Fintype.card (Fin t × Fin (D + 1))
  let y' : Fin m → Ω F := y ∘ e.symm
  let c' : Fin m → Ω F := c ∘ e.symm
  have hy' : LinearIndependent F y' := hy.comp _ e.symm.injective
  let M := shiftedMooreMatrix F (Ω F) H y'
  have hM : M.det ≠ 0 := mooreMatrix_shift_det_ne_zero F (Ω F) y' hy' H
  have hker : M.mulVec c' = 0 := by
    funext r
    have h0 := hH (H + r.val) (Nat.le_add_right _ _)
    rw [hrel] at h0
    simp only [M, shiftedMooreMatrix, Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← h0]
    exact Fintype.sum_equiv e.symm _ _ fun k => rfl
  have hc' : c' = 0 := Matrix.eq_zero_of_mulVec_eq_zero hM hker
  -- conclusion
  intro i
  ext j : 2
  rw [coeff_zero]
  by_cases hj : j ≤ D
  · have := congrFun hc' (e (i, ⟨j, Nat.lt_succ_of_le hj⟩))
    simp only [c', c, Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] at this
    by_contra hne
    exact algebraMap_AΩ_ne_zero hne this
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hD i) (Nat.lt_of_not_le hj))

/-- **Theorem 4 at algebraic arguments.** For `α_1, …, α_t ∈ Ω` algebraic over `k` and
linearly independent over `k`, the values `e_C(α_i)` satisfy no nonzero polynomial relation over
`A` (equivalently, they are algebraically independent over `k`). -/
theorem algebraicIndependent_expΩ {t : ℕ} (α : Fin t → Ω F) (hα : ∀ i, IsIntegral (k F) (α i))
    (hind : LinearIndependent (k F) α) (P : MvPolynomial (Fin t) (A F))
    (hP : MvPolynomial.eval₂ (algebraMap (A F) (Ω F)) (fun i => expΩ (α i)) P = 0) : P = 0 :=
  algebraicIndependent_expΩ_of_lemma62 α hα (fun P h => lemma62Ω α hind P h) P hP

end

end Carlitz
