module

public import CarlitzIndependence.Algebraic.AlgExpansion
public import CarlitzIndependence.Kernels.ErrorBounds

@[expose] public section

/-! # Relations among factorial series at algebraic arguments: data and errors

`AlgKernelRel` extends `KernelRel` (kernels `N_i/Q` over `A`, the relation `P`) by arguments
`α_i ∈ Ω` in a finite extension `L/k`, Good of height `cα` (integral over `A`, all conjugates `≤ ρ^{cα}`; replacing `α` by
`aα` replaces `N` by `a(T)N`, so integrality is no restriction). The values are
`x_i = ∑_{h ≥ h₀} α_i^{q^h} N_i(T_h)/(Q(T_h) D_h)` (`x`, `hasSum_x`). For column `r` and
truncation `n`:

* `approx r n i = (∑_{h₀ ≤ h ≤ n-r} …)^{q^r}` (the twisted approximant `X_{i,r}`);
* `early n g r i = E_{i,r,n}(1/D_n)`, the early-error polynomial of `AlgExpansion` at `S₀`,
  equal to the next `g` twisted terms (`early_eq`);
* `late n g r i = x_i^{q^r} - X_{i,r} - early`, the remaining tail (`hasSum_late`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

/-- Per term: `c_{r,j} S₀^{q^j}` is the aligned kernel term at `n + j`. -/
theorem errCoef_mul_s0 (N Q : Polynomial (A F)) (n r j : ℕ) :
    errCoef N Q n r j * (polynomialMap (D (Fq := F) n))⁻¹ ^ (q F ^ j) =
      alignedKernelTerm N Q r (n + j) := by
  have hD := D_factorial_identity (Fq := F) (n + j) j (by omega)
  rw [Nat.add_sub_cancel] at hD
  rw [errCoef, alignedKernelTerm, hD, map_mul, map_pow, ← eval_K, ← Kat]
  simp only [Kat]
  ring

omit [Fintype F] in
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (G : ℕ → M) (g : ℕ) :
    ∑ j ∈ Finset.Icc 1 g, G j = ∑ m ∈ Finset.range g, G (m + 1) := by
  induction g with
  | zero => simp
  | succ g ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem omegaFrobenius_continuous (r : ℕ) : Continuous (omegaFrobenius (F := F) r) := by
  have : (omegaFrobenius (F := F) r : Ω F → Ω F) = fun x => x ^ (q F ^ r) :=
    funext (omegaFrobenius_apply r)
  rw [this]; exact continuous_pow _

theorem HasSum.pow_q {f : ℕ → Ω F} {a : Ω F} (h : HasSum f a) (r : ℕ) :
    HasSum (fun m => f m ^ (q F ^ r)) (a ^ (q F ^ r)) := by
  have := h.map (omegaFrobenius (F := F) r).toRingHom.toAddMonoidHom
    (omegaFrobenius_continuous r)
  have e : (fun m => f m ^ (q F ^ r)) = (omegaFrobenius (F := F) r) ∘ f :=
    funext fun m => (omegaFrobenius_apply r (f m)).symm
  rw [e, ← omegaFrobenius_apply]
  exact this

/-- A relation among factorial series values at Good algebraic arguments. -/
structure AlgKernelRel (F : Type*) [Field F] [Fintype F] extends KernelRel F where
  α : Fin t → Ω F
  /-- A finite extension of `k` containing the arguments (e.g. `k(α_1, …, α_t)`). -/
  L : IntermediateField (k F) (Ω F)
  finL : FiniteDimensional (k F) L
  cα : ℕ
  hα : ∀ i, Good L cα (α i)

namespace AlgKernelRel

variable (R : AlgKernelRel F)

/-- The `h`-th term `α_i^{q^h} N_i(T_h)/(Q(T_h) D_h)`. -/
def term (i : Fin R.t) (h : ℕ) : Ω F := seriesTerm (R.α i) (R.N i) R.Q h

/-- `x_i = ∑_{h ≥ h₀} α_i^{q^h} N_i(T_h)/(Q(T_h) D_h)`. -/
def x (i : Fin R.t) : Ω F :=
  seriesValue (R.α i) (R.N i) R.Q - ∑ h ∈ Finset.range R.h₀, R.term i h

theorem hasSum_x (i : Fin R.t) : HasSum (fun h => R.term i (h + R.h₀)) (R.x i) :=
  (hasSum_nat_add_iff' R.h₀).mpr (hasSum_seriesValue _ _ _)

/-- The twisted approximants `X_{i,r} = (∑_{h₀ ≤ h ≤ n-r} …)^{q^r}`. -/
def approx (r n : ℕ) (i : Fin R.t) : Ω F :=
  (∑ h ∈ Finset.Ico R.h₀ (n - r + 1), R.term i h) ^ (q F ^ r)

/-- `S₀ = 1/D_n` in `Ω`. -/
def s0Ω (n : ℕ) : Ω F := algebraMap (KInf F) (Ω F) (polynomialMap (D (Fq := F) n))⁻¹

/-- The early errors `E_{i,r,n}(S₀)`. -/
def early (n g r : ℕ) (i : Fin R.t) : Ω F :=
  (errPolyΩ (R.α i) (R.N i) R.Q n g r).eval (s0Ω n)

/-- The late errors. -/
def late (n g r : ℕ) (i : Fin R.t) : Ω F :=
  R.x i ^ (q F ^ r) - R.approx r n i - R.early n g r i

/-- The twisted term `(α^{q^h} …)^{q^r}` at `h = m - r` is `α^{q^m}` times the aligned term. -/
theorem term_pow_eq (i : Fin R.t) {r m : ℕ} (hrm : r ≤ m) :
    R.term i (m - r) ^ (q F ^ r) =
      R.α i ^ (q F ^ m) * algebraMap (KInf F) (Ω F) (alignedKernelTerm (R.N i) R.Q r m) := by
  rw [term, seriesTerm, mul_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hrm, ← map_pow,
    kernelTerm_pow_eq_aligned _ _ _ _ hrm]

/-- The early error is the sum of the next `g` twisted terms. -/
theorem early_eq (n g r : ℕ) (i : Fin R.t) (hr : r ≤ n) :
    R.early n g r i = ∑ j ∈ Finset.Icc 1 g, R.term i (n + j - r) ^ (q F ^ r) := by
  rw [early, errPolyΩ, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [R.term_pow_eq i (by omega), eval_mul, eval_C, eval_pow, eval_X, s0Ω, ← map_pow,
    mul_assoc, ← map_mul, errCoef_mul_s0]

/-- The tail after the approximant: `x^{q^r} - X_r = ∑_{m ≥ 0} term(n - r + 1 + m)^{q^r}`. -/
theorem hasSum_tail (i : Fin R.t) {r n : ℕ} (hn : R.h₀ ≤ n - r + 1) :
    HasSum (fun m => R.term i (m + (n - r + 1)) ^ (q F ^ r))
      (R.x i ^ (q F ^ r) - R.approx r n i) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  have h1 := (hasSum_nat_add_iff' k).mpr (R.hasSum_x i)
  have h2 : ∑ h ∈ Finset.range k, R.term i (h + R.h₀) =
      ∑ h ∈ Finset.Ico R.h₀ (n - r + 1), R.term i h := by
    rw [hk, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun h _ => by rw [add_comm]
  erw [h2] at h1
  have h3 := HasSum.pow_q h1 r
  simp only [← omegaFrobenius_apply, map_sub] at h3
  simp only [omegaFrobenius_apply] at h3
  rw [approx]
  refine h3.congr_fun fun m => ?_
  rw [hk, show m + k + R.h₀ = m + (R.h₀ + k) by ring]

/-- The late error is the tail after `g` further terms. -/
theorem hasSum_late (n g r : ℕ) (i : Fin R.t) (hr : r ≤ n) (hn : R.h₀ ≤ n - r + 1) :
    HasSum (fun m => R.term i (m + (n - r + g + 1)) ^ (q F ^ r)) (R.late n g r i) := by
  have h1 := (hasSum_nat_add_iff' g).mpr (R.hasSum_tail i hn)
  have h2 : ∑ m ∈ Finset.range g, R.term i (m + (n - r + 1)) ^ (q F ^ r) = R.early n g r i := by
    rw [R.early_eq n g r i hr]
    rw [sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show m + (n - r + 1) = n + (m + 1) - r by omega]
  erw [h2] at h1
  rw [late]
  refine h1.congr_fun fun m => ?_
  rw [show m + g + (n - r + 1) = m + (n - r + g + 1) by ring]

end AlgKernelRel

end

end Carlitz
