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
verbatim every definition that the two main theorems mention, and states with `sorry`
the main theorems and the three facts the definitions themselves use (`θ ↦ θ` is
injective on `F[θ]`, and the partial sums and partial products are Cauchy).
`Solution.lean` imports the full development, and Comparator checks that it defines
these objects identically and proves exactly these statements.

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

/-
Each section below reproduces one module of the development. Lean caches the
auxiliary lemmas it creates for proofs nested in declarations: within one file a
later declaration reuses an earlier lemma, while each module of the development
starts with an empty cache. The `run_cmd` line at the start of each section clears
this elaboration cache (it adds no declarations), so every declaration here
elaborates exactly as in the development and Comparator sees identical constants.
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

end Carlitz

-- The Laurent model of the completion at infinity
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}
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

def polynomialMap : A F →ₐ[F] KInf F := aeval theta

/-- `P ↦ P(θ)` is injective on `F[θ]`, so it extends to `F(θ)`. -/
theorem polynomialMap_injective : Function.Injective (polynomialMap (F := F)) := by
  sorry

def fractionMap : k F →ₐ[F] KInf F :=
  RatFunc.liftAlgHom polynomialMap
    (by
      intro P hP
      exact mem_nonZeroDivisors_iff_ne_zero.mpr
        (map_ne_zero_iff polynomialMap polynomialMap_injective |>.2
          (mem_nonZeroDivisors_iff_ne_zero.mp hP)))

end
end Carlitz

-- The Carlitz exponential at one
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}
/-! Convergence of the factorial definition of the Carlitz exponential at one. -/

namespace Carlitz

open Polynomial WithZero Filter Topology
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F]

variable [Fintype F]

def expTerm (h : ℕ) : KInf F := (polynomialMap (D (Fq := F) h))⁻¹

/-- Partial sums with the first n factorial terms. -/
def E (n : ℕ) : KInf F := ∑ h ∈ Finset.range n, expTerm h

/-- The partial sums of `e_C(1)` form a Cauchy sequence. -/
theorem E_cauchy : CauchySeq (E (F := F)) := by
  sorry

/-- The Carlitz exponential at 1, defined by the convergent factorial sums. -/
def expOne : KInf F := (cauchySeq_tendsto_of_complete (E_cauchy (F := F))).choose

end
end Carlitz

-- The normalized reciprocal period
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}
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

/-- The partial products of `H` form a Cauchy sequence. -/
theorem Hpartial_cauchy : CauchySeq (Hpartial (F := F)) := by
  sorry

/-- The normalized reciprocal period H. -/
def H : KInf F := (cauchySeq_tendsto_of_complete (Hpartial_cauchy (F := F))).choose

end
end Carlitz

-- The `k`-algebra structure on the completion
namespace Carlitz

open Polynomial Filter Topology WithZero WithZeroTopology IntermediateField
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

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

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}

/-- The Carlitz period in its standard product normalization, for the chosen
`(q-1)`st root of `-θ` in the coefficient field. -/
def fundamentalPeriod (j : KInf F →ₐ[k F] E) (ρ : E) : E :=
  -(ρ ^ q F) / j H

end

end Carlitz

-- The main theorems
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}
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
