module

public import CarlitzIndependence.Algebraic.AlgPeriodKernel

@[expose] public section

/-! # The order `B = A[S]` and its `A`-basis

For a finite set `S ⊆ Ω` of elements integral over `A`, `B = A[S]` is a finite torsion-free
module over the PID `A`, hence free (`ordA_free`). An `A`-basis `η` of `B` (`ordBasis`) has
structure constants in `A` (`ordBasis_mul`): this is the `η`-basis replacing `θ^μ` in the
engine for kernels with algebraic coefficients.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] algebraAΩ

/-- `B = A[S] ⊆ Ω`. -/
def ordA (S : Finset (Ω F)) : Subalgebra (A F) (Ω F) := Algebra.adjoin (A F) (S : Set (Ω F))

omit [Fintype F] in
theorem ordA_finite (S : Finset (Ω F)) (hS : ∀ x ∈ S, IsIntegral (A F) x) :
    Module.Finite (A F) (ordA S) :=
  Algebra.finite_adjoin_of_finite_of_isIntegral S.finite_toSet hS

omit [Fintype F] in
theorem ordA_free (S : Finset (Ω F)) (hS : ∀ x ∈ S, IsIntegral (A F) x) :
    Module.Free (A F) (ordA S) := by
  have := ordA_finite S hS
  have : Module.IsTorsionFree (A F) (ordA S) := Module.IsTorsionFree.of_smul_eq_zero
    fun r m h => by
      by_contra hne
      push Not at hne
      have h' := congrArg Subtype.val h
      rw [Subalgebra.coe_smul, Algebra.smul_def, ZeroMemClass.coe_zero, mul_eq_zero] at h'
      rcases h' with h1 | h1
      · exact hne.1 (by by_contra h0; exact algebraMap_AΩ_ne_zero h0 h1)
      · exact hne.2 (Subtype.ext h1)
  infer_instance

omit [Fintype F] in
theorem mem_ordA (S : Finset (Ω F)) {x : Ω F} (hx : x ∈ S) : x ∈ ordA S :=
  Algebra.subset_adjoin hx

end

end Carlitz
