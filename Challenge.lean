module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

@[expose] public section

/-!
# Challenge: algebraic independence of the Carlitz exponential value and period

This file is the statement a reader should audit. It imports only Mathlib, restates
verbatim every definition that the two main theorems mention, and states the
theorems themselves with `sorry`. `Solution.lean` imports the full development,
and Comparator checks that it proves exactly these statements.

Objects (for a finite field `F` with `q` elements):

* `k F = F(θ)` and `KInf F = F((1/θ))`, the completion at infinity with `v(θ) = -1`.
  The `k`-algebra structure on `KInf F` is `fractionAlgebra`, induced by `θ ↦ θ`.
* `D h`: the Carlitz factorials, `D 0 = 1`, `D (h+1) = (θ^{q^{h+1}} - θ) (D h)^q`.
* `expOne`: the Carlitz exponential at one, `e_C(1) = ∑_{h ≥ 0} 1/D_h`, as the limit
  of its partial sums.
* `H`: the normalized reciprocal period `∏_{h ≥ 1} (1 - θ^{1-q^h})`, as the limit
  of its partial products.
* `fundamentalPeriod j ρ = -ρ^q / j H`: the Carlitz period `θ (-θ)^{1/(q-1)} / H`,
  in a field `E` with `j : KInf F →ₐ[k F] E` and `ρ^{q-1} = -θ`.
-/

-- Carlitz factorials
/-! Polynomial arithmetic of the Carlitz factorial. -/

namespace Carlitz

open Polynomial BigOperators

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- `q` is the cardinality of the finite base field. -/
noncomputable def q (Fq : Type*) [Fintype Fq] : ℕ := Fintype.card Fq

/-- The Carlitz bracket `[h] = X^(q^h) - X` in `Fq[X]` (θ = X). -/
noncomputable def bracket (Fq : Type*) [Field Fq] [Fintype Fq] (h : ℕ) : Polynomial Fq :=
  Polynomial.X ^ (q Fq ^ h) - Polynomial.X

/-- Carlitz factorial denominator `D_0 = 1`, `D_h = [h] * D_{h-1}^q`. -/
noncomputable def D : (h : ℕ) → Polynomial Fq
  | 0 => 1
  | h + 1 => bracket Fq (h + 1) * (D h) ^ (q Fq)

@[simp] lemma D_zero : D (Fq := Fq) 0 = 1 := rfl

lemma D_succ (h : ℕ) :
    D (Fq := Fq) (h + 1) = bracket Fq (h + 1) * (D h) ^ (q Fq) := rfl

/-- Frobenius alignment factor `K_0(T)=1`, `K_r(T)=∏_{i=0}^{r-1} (T - X^(q^i))`. -/
noncomputable def K (Fq : Type*) [Field Fq] [Fintype Fq] (r : ℕ) : Polynomial (Polynomial Fq) :=
  ∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (Polynomial.X ^ (q Fq ^ i)))

@[simp] lemma K_zero : K Fq 0 = 1 := by
  simp [K]

lemma K_succ (r : ℕ) :
    K Fq (r + 1) = K Fq r * (Polynomial.X - Polynomial.C (Polynomial.X ^ (q Fq ^ r))) := by
  simp [K, Finset.prod_range_succ]

/-- `T_h = θ^(q^h) = X^(q^h)` as an element of `Fq[X]`. -/
noncomputable def Tpow (Fq : Type*) [Field Fq] [Fintype Fq] (h : ℕ) : Polynomial Fq :=
  Polynomial.X ^ (q Fq ^ h)

/-- Basic nontriviality: `[h]` is nonzero when `q^h > 1` and `Fq` is a finite field. -/
lemma bracket_ne_zero (h : ℕ) (hh : 1 < q Fq ^ h) : bracket Fq h ≠ 0 := by
  classical
  intro hzero
  have hEq : (Polynomial.X ^ (q Fq ^ h) : Polynomial Fq) = Polynomial.X := sub_eq_zero.mp hzero
  have hnat := congrArg Polynomial.natDegree hEq
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one] at hnat
  omega

lemma bracket_natDegree (h : ℕ) (hh : 1 < q Fq ^ h) : (bracket Fq h).natDegree = q Fq ^ h := by
  -- [h] = X^(q^h) - X has degree q^h
  unfold bracket
  have hdeg : (Polynomial.X : Polynomial Fq).natDegree < (Polynomial.X ^ (q Fq ^ h) : Polynomial Fq).natDegree := by
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
    exact hh
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg]
  simp [Polynomial.natDegree_pow]

lemma D_ne_zero (hq : 1 < q Fq) : ∀ n : ℕ, D (Fq := Fq) n ≠ 0
  | 0 => by simp [D]
  | n + 1 => by
      have hq1 : 1 < (q Fq) ^ (n + 1) := by
        have hle : q Fq ≤ (q Fq) ^ (n + 1) := by
          have : (q Fq) ^ 1 ≤ (q Fq) ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        omega
      have hbr : bracket Fq (n + 1) ≠ 0 := bracket_ne_zero (Fq := Fq) (h := n + 1) hq1
      have hDn : D (Fq := Fq) n ≠ 0 := D_ne_zero hq n
      simp [D, hbr, hDn]

/-- The factorial has degree `n * q^n` in the base variable. -/
theorem D_natDegree (n : ℕ) : (D (Fq := Fq) n).natDegree = n * q Fq ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hq : 1 < q Fq := Fintype.one_lt_card
    have hp : 1 < q Fq ^ (n + 1) := one_lt_pow₀ hq (by omega)
    rw [D_succ, natDegree_mul (bracket_ne_zero _ hp)
      (pow_ne_zero _ (D_ne_zero hq n)), bracket_natDegree _ hp, natDegree_pow, ih]
    rw [pow_succ]
    ring

end Carlitz

-- The Laurent model of the completion at infinity
/-! The Carlitz local field at infinity with local parameter `u = θ⁻¹`. -/

namespace Carlitz

open Polynomial WithZero Filter Topology
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F]

abbrev A (F : Type*) [Field F] := Polynomial F
abbrev k (F : Type*) [Field F] := RatFunc F
abbrev KInf (F : Type*) [Field F] := LaurentSeries F

def u : KInf F := HahnSeries.single 1 1
def theta : KInf F := (u : KInf F)⁻¹

abbrev w : Valuation (KInf F) (WithZero (Multiplicative ℤ)) := Valued.v

theorem w_u : w (u : KInf F) = exp (-1) :=
  LaurentSeries.valuation_single_zpow F 1

theorem w_theta : w (theta : KInf F) = exp 1 := by
  rw [theta, map_inv₀, w_u, ← exp_neg, neg_neg]

def polynomialMap : A F →ₐ[F] KInf F := aeval theta

theorem w_const {c : F} (hc : c ≠ 0) : w (algebraMap F (KInf F) c) = 1 := by
  have he : (algebraMap F (KInf F) c) = (HahnSeries.single 0 c : KInf F) :=
    LaurentSeries.algebraMap_apply F c
  rw [he, ← exp_zero]
  apply le_antisymm
  · have h := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero F
        (D := 0) (f := HahnSeries.single 0 c)).2
    simpa using h (fun n hn => by simp [ne_of_lt hn])
  · by_contra! h
    have hs : (HahnSeries.single 0 c : KInf F) ≠ 0 := by
      intro hk
      have hz := congrArg (fun x : KInf F => x.coeff 0) hk
      exact hc (by simpa using hz)
    have hv : w (HahnSeries.single 0 c : KInf F) ≠ 0 := (_root_.map_ne_zero w).2 hs
    obtain ⟨j, hj⟩ : ∃ j : ℤ, w (HahnSeries.single 0 c : KInf F) = exp j :=
      ⟨_, (exp_log hv).symm⟩
    rw [hj, exp_lt_exp] at h
    have hz := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero F
      (D := -j) (f := HahnSeries.single 0 c)).1 (by simp [hj]) 0 (by omega)
    exact hc (by simpa using hz)

theorem w_polynomial {P : A F} (hP : P ≠ 0) :
    w (polynomialMap P) = exp (P.natDegree : ℤ) := by
  have hm (i : ℕ) (hi : i ∈ P.support) :
      w (polynomialMap (monomial i (P.coeff i))) = exp (i : ℤ) := by
    simp [polynomialMap, aeval_monomial, w_const (mem_support_iff.mp hi),
      w_theta, ← exp_nsmul]
  conv_lhs => rw [P.as_sum_support]
  rw [map_sum, w.map_sum_eq_of_lt (natDegree_mem_support_of_ne_zero hP)]
  · exact hm _ (natDegree_mem_support_of_ne_zero hP)
  · intro i hi
    have his := Finset.mem_sdiff.mp hi
    rw [hm _ his.1, hm _ (natDegree_mem_support_of_ne_zero hP), exp_lt_exp]
    exact_mod_cast lt_of_le_of_ne (le_natDegree_of_mem_supp i his.1)
      (by simpa using his.2)

theorem polynomialMap_injective : Function.Injective (polynomialMap (F := F)) := by
  apply (injective_iff_map_eq_zero _).2
  intro P hP
  by_contra hn
  exact exp_ne_zero (by simpa only [hP, map_zero] using (w_polynomial hn).symm)

def fractionMap : k F →ₐ[F] KInf F :=
  RatFunc.liftAlgHom polynomialMap
    (by
      intro P hP
      exact mem_nonZeroDivisors_iff_ne_zero.mpr
        (map_ne_zero_iff polynomialMap polynomialMap_injective |>.2
          (mem_nonZeroDivisors_iff_ne_zero.mp hP)))

theorem theta_transcendental : Transcendental F (theta : KInf F) := by
  intro ⟨P, hn, hz⟩
  exact hn ((injective_iff_map_eq_zero polynomialMap).1 polynomialMap_injective P hz)

/-- Bounds on consecutive differences propagate to all later differences. -/
theorem w_sub_le_of_steps {a : ℕ → KInf F} {B : WithZero (Multiplicative ℤ)} {N : ℕ}
    (h : ∀ i ≥ N, w (a (i + 1) - a i) ≤ B) :
    ∀ m ≥ N, ∀ n ≥ m, w (a n - a m) ≤ B := by
  intro m hm n hmn
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [show a (n + 1) - a m = (a (n + 1) - a n) + (a n - a m) by abel]
    exact w.map_add_le (h n (hm.trans hmn)) ih

theorem cauchy_of_small_steps {a : ℕ → KInf F}
    (h : ∀ j : ℤ, ∀ᶠ i in atTop, w (a (i + 1) - a i) ≤ exp j) : CauchySeq a := by
  rw [cauchySeq_iff]
  intro V hV
  obtain ⟨r, -, hr⟩ :=
    (Valued.hasBasis_uniformity (KInf F) (WithZero (Multiplicative ℤ))).mem_iff.mp hV
  let b := embedding r.val
  have hb : b ≠ 0 := by
    intro hz
    simp [b] at hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h (b.log - 1))
  refine ⟨N, fun k hk l hl => hr ?_⟩
  change w.restrict (a l - a k) < r.val
  rw [w.restrict_lt_iff_lt_embedding]
  change w (a l - a k) < b
  have hdiff : w (a l - a k) ≤ exp (b.log - 1) := by
    rcases le_total k l with hkl | hlk
    · exact w_sub_le_of_steps hN k hk l hkl
    · rw [w.map_sub_swap]
      exact w_sub_le_of_steps hN l hl k hlk
  apply hdiff.trans_lt
  rw [← exp_log hb, exp_lt_exp]
  simp

/-- A Laurent sequence whose valuation decays at least as fast as `u ^ n` tends to zero. -/
theorem tendsto_zero_of_w_le_neg_index {f : ℕ → KInf F}
    (hf : ∀ i, w (f i) ≤ exp (-(i : ℤ))) : Tendsto f atTop (𝓝 0) := by
  apply (Valued.hasBasis_nhds_zero (KInf F) (WithZero (Multiplicative ℤ))).tendsto_right_iff.mpr
  intro γ _
  let b := embedding γ.val
  have hb : b ≠ 0 := by
    intro hz
    simp [b] at hz
  filter_upwards [eventually_ge_atTop ((-b.log).toNat + 1)] with i hi
  change w.restrict (f i) < γ.val
  rw [w.restrict_lt_iff_lt_embedding]
  apply (hf i).trans_lt
  change exp (-(i : ℤ)) < b
  rw [← exp_log hb, exp_lt_exp]
  omega


end
end Carlitz

-- The Carlitz exponential at one
/-! Convergence of the factorial definition of the Carlitz exponential at one. -/

namespace Carlitz

open Polynomial WithZero Filter Topology
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F]

variable [Fintype F]

def expTerm (h : ℕ) : KInf F := (polynomialMap (D (Fq := F) h))⁻¹

theorem w_expTerm (h : ℕ) : w (expTerm (F := F) h) = exp (-(h * q F ^ h : ℕ) : ℤ) := by
  rw [expTerm, map_inv₀, w_polynomial (D_ne_zero Fintype.one_lt_card h), D_natDegree, exp_neg]

/-- Partial sums with the first n factorial terms. -/
def E (n : ℕ) : KInf F := ∑ h ∈ Finset.range n, expTerm h

theorem E_cauchy : CauchySeq (E (F := F)) := by
  apply cauchy_of_small_steps
  intro j
  filter_upwards [eventually_ge_atTop ((-j).toNat)] with i hi
  rw [E, Finset.sum_range_succ, ← E, add_sub_cancel_left, w_expTerm]
  apply exp_le_exp.mpr
  have hq : 1 < q F := Fintype.one_lt_card
  have hp : 1 ≤ q F ^ i := Nat.one_le_pow i _ (Nat.zero_lt_of_lt hq)
  have hmul : i ≤ i * q F ^ i := by simpa using Nat.mul_le_mul_left i hp
  omega

/-- The Carlitz exponential at 1, defined by the convergent factorial sums. -/
def expOne : KInf F := (cauchySeq_tendsto_of_complete (E_cauchy (F := F))).choose

theorem tendsto_E : Tendsto (E (F := F)) atTop (𝓝 expOne) :=
  (cauchySeq_tendsto_of_complete E_cauchy).choose_spec

end
end Carlitz

-- The normalized reciprocal period
/-! Convergence of the normalized reciprocal Carlitz period product. -/

namespace Carlitz

open Polynomial WithZero Filter Topology
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F]

variable [Fintype F]

/-- The first n factors of the normalized reciprocal period product. -/
def Hpartial (n : ℕ) : KInf F :=
  ∏ i ∈ Finset.range n, (1 - u ^ (q F ^ (i + 1) - 1))

theorem w_period_power (i : ℕ) :
    w ((u : KInf F) ^ (q F ^ (i + 1) - 1)) = exp (-((q F ^ (i + 1) - 1 : ℕ) : ℤ)) := by
  rw [map_pow, w_u, ← exp_nsmul]
  simp

theorem index_le_period_exponent (i : ℕ) : i + 1 ≤ q F ^ (i + 1) - 1 := by
  have hq : 1 < q F := Fintype.one_lt_card
  induction i with
  | zero =>
    simp only [zero_add, pow_one]
    omega
  | succ i ih =>
    have h := Nat.mul_le_mul_left (q F ^ (i + 1)) (show 2 ≤ q F from hq)
    rw [pow_succ]
    omega

theorem w_Hpartial (n : ℕ) : w (Hpartial (F := F) n) = 1 := by
  induction n with
  | zero => simp [Hpartial]
  | succ n ih =>
    rw [Hpartial, Finset.prod_range_succ, ← Hpartial, map_mul, ih, one_mul]
    calc
      _ = w (1 : KInf F) := by
        apply w.map_sub_eq_of_lt_left
        rw [w_period_power, map_one, ← exp_zero, exp_lt_exp]
        have := index_le_period_exponent (F := F) n
        omega
      _ = 1 := map_one w

theorem w_Hpartial_step (i : ℕ) :
    w (Hpartial (F := F) (i + 1) - Hpartial i) =
      exp (-((q F ^ (i + 1) - 1 : ℕ) : ℤ)) := by
  rw [Hpartial, Finset.prod_range_succ, ← Hpartial, mul_sub, mul_one, sub_sub_cancel_left,
    w.map_neg, map_mul, w_Hpartial, one_mul, w_period_power]

theorem Hpartial_cauchy : CauchySeq (Hpartial (F := F)) := by
  apply cauchy_of_small_steps
  intro j
  filter_upwards [eventually_ge_atTop ((-j).toNat)] with i hi
  rw [w_Hpartial_step, exp_le_exp]
  have := index_le_period_exponent (F := F) i
  omega

/-- The normalized reciprocal period H. -/
def H : KInf F := (cauchySeq_tendsto_of_complete (Hpartial_cauchy (F := F))).choose

theorem tendsto_Hpartial : Tendsto (Hpartial (F := F)) atTop (𝓝 H) :=
  (cauchySeq_tendsto_of_complete Hpartial_cauchy).choose_spec

end
end Carlitz

-- The `k`-algebra structure on the completion
namespace Carlitz

open Polynomial Filter Topology WithZero WithZeroTopology IntermediateField
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

-- Lean caches the auxiliary lemmas it creates for proofs nested in definitions, so
-- within one file a later definition reuses an earlier lemma, while in the
-- multi-file development each module creates its own. Clearing this elaboration
-- cache (it adds no declarations) makes the next definition elaborate exactly as in
-- the development, so Comparator sees identical definition bodies.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}

/-- The canonical scalar action of the rational-function field on its
Laurent-series completion. -/
@[instance_reducible]
def fractionAlgebra : Algebra (k F) (KInf F) := (fractionMap (F := F)).toAlgebra

end

end Carlitz

-- The Carlitz period
namespace Carlitz

noncomputable section

variable {F : Type*} [Field F] [Fintype F]
variable {E : Type*} [Field E] [Algebra (k F) E]

local instance fundamentalPeriodFractionAlgebra : Algebra (k F) (KInf F) := fractionAlgebra

-- Lean caches the auxiliary lemmas it creates for proofs nested in definitions, so
-- within one file a later definition reuses an earlier lemma, while in the
-- multi-file development each module creates its own. Clearing this elaboration
-- cache (it adds no declarations) makes the next definition elaborate exactly as in
-- the development, so Comparator sees identical definition bodies.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}

/-- The Carlitz period in its standard product normalization, for the chosen
`(q-1)`st root of `-θ` in the coefficient field. -/
def fundamentalPeriod (j : KInf F →ₐ[k F] E) (ρ : E) : E :=
  -(ρ ^ q F) / j H

end

end Carlitz

-- The main theorems
namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

local instance theoremFractionAlgebra : Algebra (k F) (KInf F) := fractionAlgebra

/-- The Carlitz exponential `e_C(1)` and the normalized reciprocal period
`H` are algebraically independent over `k = F(θ)`, for every finite field `F`. -/
theorem algebraicIndependent_expOne_H :
    AlgebraicIndependent (k F) ![expOne (F := F), H] := by
  sorry

/-- `e_C(1)` and the Carlitz period `π̃` are algebraically independent
over `k`, in any field containing a chosen `(q-1)`-st root of `-θ`, with `π̃` given by
the standard product normalization. -/
theorem algebraicIndependent_expOne_fundamentalPeriod {E : Type*} [Field E] [Algebra (k F) E]
    (j : KInf F →ₐ[k F] E) (ρ : E) (hρ : ρ ^ (q F - 1) = -algebraMap (k F) E RatFunc.X) :
    AlgebraicIndependent (k F) ![j expOne, fundamentalPeriod j ρ] := by
  sorry

end

end Carlitz
