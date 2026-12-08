module

public import CarlitzIndependence.Algebraic.A11Surv
public import CarlitzIndependence.Algebraic.A11Data
public import CarlitzIndependence.Algebraic.AlgTheoremT11

@[expose] public section

/-! # Inputs for the outer argument with kernels over `B`

* `linearIndependent_mul_colGen`: if `v_i` are independent over an order `B` with `A`-basis `b`,
  then the `v_i θ^μ b_l` are independent over `F` (R7f with the `η`-basis).
* `expDegη_eq`: `expDegη = expDeg + (3D+2) Tc`, so the `θ`-degree stays linear in `g`.
* `colMulη_bounded`, `qtw_zero_ne_zeroη`, `evalTwη_zero`: the analytic and algebraic side
  conditions, from the auxiliary relation.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ


omit [Fintype F] in
/-- **R7f with the `η`-basis.** -/
theorem linearIndependent_mul_colGen {B : Subalgebra (A F) (Ω F)} {m : ℕ}
    (b : Module.Basis (Fin m) (A F) B) {ι : Type*} [Fintype ι] (v : ι → Ω F) (T : ℕ)
    (hv : ∀ e : ι → B, ∑ i, (e i : Ω F) * v i = 0 → ∀ i, e i = 0) :
    LinearIndependent F (fun y : ι × Fin (T + 1) × Fin m =>
      v y.1 * (AlgKernelRel.thetaPow (F := F) (y.2.1 : ℕ) * (b y.2.2 : Ω F))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc y
  let a : ι → Fin m → A F := fun i l =>
    ∑ μ : Fin (T + 1), Polynomial.C (c (i, μ, l)) * X ^ (μ : ℕ)
  let e : ι → B := fun i => b.equivFun.symm (a i)
  have hrepr : ∀ i l, b.repr (e i) l = a i l := fun i l => by
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have hcoe : ∀ i, (e i : Ω F) = ∑ l, algebraMap (A F) (Ω F) (a i l) * (b l : Ω F) := by
    intro i
    rw [coe_eq_sum_repr B b (e i)]
    simp only [hrepr]
  have he : ∑ i, (e i : Ω F) * v i = 0 := by
    rw [← hc, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcoe, Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    simp only [a, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro μ _
    rw [Algebra.smul_def, AlgKernelRel.thetaPow, algebraMap_polynomialMap,
      show algebraMap F (Ω F) (c (i, μ, l)) = algebraMap (A F) (Ω F) (Polynomial.C (c (i, μ, l))) by
        rw [← algebraMap_polynomialMap, ← algebraMap_KInf_eq]; rfl, map_mul, map_pow]
    ring
  have h0 := hv e he y.1
  have hrep : a y.1 y.2.2 = 0 := by rw [← hrepr, h0, map_zero]; rfl
  have hco := congrArg (fun p : A F => p.coeff (y.2.1 : ℕ)) hrep
  simp only [a, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hco
  rw [Finset.sum_eq_single y.2.1] at hco
  · simpa using hco
  · intro μ _ hμ
    have : ¬ ((y.2.1 : ℕ) = (μ : ℕ)) := fun h => hμ (Fin.ext h.symm)
    simp only [this, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Field F] in
theorem expDegη_eq (D g cdeg cbN cbQ Tc : ℕ) :
    expDegη F D g cdeg cbN cbQ Tc = expDeg F D g cdeg cbN cbQ + (3 * D + 2) * Tc := by
  unfold expDegη expDeg; ring

namespace AlgKernelRelη

variable (R : AlgKernelRelη F)

theorem colMulη_eq (D g n r : ℕ) : R.colMulη D g n r = R.aux.colMul D g n r := rfl

theorem colMulη_bounded (D g r : ℕ) :
    ∃ C : ℤ, ∀ᶠ n in atTop, ‖R.colMulη D g n r‖ ≤ rho F ^ C :=
  R.aux.colMul_bounded D g r

theorem qtw_zero_ne_zeroη (g : ℕ) : ∀ᶠ n in atTop, QtwΩ (Qtot R.Q n g) 0 ≠ 0 :=
  R.aux.qtw_zero_ne_zero g

theorem evalTwη_zero {Rc : Type*} [CommRing Rc] (ιB : Rc →+* Ω F) (y : Fin R.t → Ω F)
    (p : MvPolynomial (Fin R.t) Rc) : R.evalTwη ιB 0 y p = MvPolynomial.eval₂ ιB y p := by
  rw [evalTwη]
  congr 1

end AlgKernelRelη

end

end Carlitz
