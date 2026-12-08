module

public import CarlitzIndependence.Algebraic.AlgKernelRel

@[expose] public section

/-! # Early and late error bounds at algebraic arguments

The twisted term at position `m` is `α^{q^m}` times the aligned `α = 1` term (`term_pow_eq`), so
by E4 (`w_aligned_le`) and `‖α‖ ≤ ρ^{cα}` it is at most `ρ^{-(m - c₀) q^m}` with
`c₀ = d + t_N + cα + c_N q^d` (`norm_term_pow_le`). Hence, uniformly in `r ≤ d`, the early
error is at most `ρ^{-(n + 1 - c₀) q^{n+1}}` (`norm_early_le`) and the late error at most
`ρ^{-(n + g + 1 - c₀) q^{n+g+1}}` (`norm_late_le`): the shape of the hypotheses `hEarly`,
`hLate` of the `α = 1` engines.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

omit [Fintype F] in
/-- A norm bound on the limit of a series with uniformly bounded terms. -/
theorem norm_le_of_hasSum {f : ℕ → Ω F} {a : Ω F} (h : HasSum f a) {C : ℤ}
    (hf : ∀ m, ‖f m‖ ≤ rho F ^ C) : ‖a‖ ≤ rho F ^ C := by
  have ht := (h.tendsto_sum_nat).norm
  refine le_of_tendsto' ht fun s => ?_
  exact norm_sum_le_rho_zpow fun m _ => hf m

namespace AlgKernelRel

variable (R : AlgKernelRel F)

/-- The degree bound `t_N` and coefficient bound `c_N` over all kernels. -/
def tN : ℕ := Finset.univ.sup fun i : Fin R.t => (R.N i).natDegree

def cN : ℕ := Finset.univ.sup fun i : Fin R.t => coeffBound (R.N i)

/-- The error constant `c₀ = d + t_N + cα + c_N q^d`. -/
def c0 (d : ℕ) : ℕ := d + R.tN + R.cα + R.cN * q F ^ d

theorem norm_term_pow_le (i : Fin R.t) {d r m : ℕ} (hr : r ≤ d) (hm : R.h₀ + R.c0 d ≤ m) :
    ‖R.term i (m - r) ^ (q F ^ r)‖ ≤ rho F ^ (-(((m - R.c0 d) * q F ^ m : ℕ) : ℤ)) := by
  have hq : 1 ≤ q F := Fintype.card_pos
  have htN : (R.N i).natDegree ≤ R.tN :=
    Finset.le_sup (f := fun i : Fin R.t => (R.N i).natDegree) (Finset.mem_univ i)
  have hcN : coeffBound (R.N i) ≤ R.cN :=
    Finset.le_sup (f := fun i : Fin R.t => coeffBound (R.N i)) (Finset.mem_univ i)
  have hc0 : d + (R.N i).natDegree ≤ R.c0 d := by unfold c0; omega
  rw [R.term_pow_eq i (by unfold c0 at hm; omega), norm_mul]
  have h1 : ‖R.α i ^ (q F ^ m)‖ ≤ rho F ^ ((q F ^ m * R.cα : ℕ) : ℤ) :=
    ((R.hα i).pow (q F ^ m)).norm_le
  have h2 := norm_le_rho_zpow_of_w_le (w_aligned_le (R.N i) R.Q R.h₀ R.hQ
    (c := coeffBound (R.N i)) (tN := (R.N i).natDegree) (d := d) (r := r) (h := m)
    (coeff_natDegree_le_coeffBound _) le_rfl hr (by omega))
  refine (mul_le_mul h1 h2 (norm_nonneg _) (rho_zpow_pos _).le).trans ?_
  rw [← zpow_add₀ rho_pos.ne']
  apply rho_zpow_le_rho_zpow
  have hqm : 1 ≤ q F ^ m := Nat.one_le_pow _ _ hq
  have e1 : ((m - (d + (R.N i).natDegree)) * q F ^ m : ℕ) =
      (m - R.c0 d) * q F ^ m + (R.c0 d - (d + (R.N i).natDegree)) * q F ^ m := by
    rw [← Nat.add_mul]; congr 1; omega
  have e2 : R.c0 d - (d + (R.N i).natDegree) = (R.tN - (R.N i).natDegree) + R.cα +
      R.cN * q F ^ d := by unfold c0; omega
  have e3 : coeffBound (R.N i) * q F ^ d ≤ R.cN * q F ^ d * q F ^ m :=
    (Nat.mul_le_mul_right _ hcN).trans (Nat.le_mul_of_pos_right _ hqm)
  rw [e1, e2]
  push_cast
  nlinarith [e3, (by positivity : (0 : ℤ) ≤ ((R.tN - (R.N i).natDegree : ℕ) : ℤ) * q F ^ m)]

/-- **Early errors**, uniformly in `r ≤ d`. -/
theorem norm_early_le (i : Fin R.t) {d r n g : ℕ} (hr : r ≤ d) (hn : R.h₀ + R.c0 d ≤ n + 1)
    (hrn : r ≤ n) :
    ‖R.early n g r i‖ ≤ rho F ^ (-(((n + 1 - R.c0 d) * q F ^ (n + 1) : ℕ) : ℤ)) := by
  rw [R.early_eq n g r i hrn]
  apply norm_sum_le_rho_zpow
  intro j hj
  have hj1 := (Finset.mem_Icc.mp hj).1
  refine (R.norm_term_pow_le i hr (by omega)).trans (rho_zpow_le_rho_zpow ?_)
  rw [neg_le_neg_iff]
  exact_mod_cast gap_mono' (R.c0 d) (n + j) (n + 1) (by omega)

/-- **Late errors**, uniformly in `r ≤ d`. -/
theorem norm_late_le (i : Fin R.t) {d r n g : ℕ} (hr : r ≤ d) (hn : R.h₀ + R.c0 d ≤ n + 1)
    (hrn : r ≤ n) :
    ‖R.late n g r i‖ ≤ rho F ^ (-(((n + g + 1 - R.c0 d) * q F ^ (n + g + 1) : ℕ) : ℤ)) := by
  refine norm_le_of_hasSum (R.hasSum_late n g r i hrn (by unfold c0 at hn; omega)) fun m => ?_
  have := R.norm_term_pow_le i (m := m + (n + g + 1)) hr (by omega)
  rw [show m + (n - r + g + 1) = m + (n + g + 1) - r by omega]
  refine this.trans (rho_zpow_le_rho_zpow ?_)
  rw [neg_le_neg_iff]
  exact_mod_cast gap_mono' (R.c0 d) (m + (n + g + 1)) (n + g + 1) (by omega)

end AlgKernelRel

end

end Carlitz
