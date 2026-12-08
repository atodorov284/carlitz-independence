module

public import CarlitzIndependence.Assembly.Theorem
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

/-! # Transcendence-degree form of Theorem 3

The algebraic independence `algebraicIndependent_expOne_fundamentalPeriod` (Theorem 3,
) restated as `Algebra.trdeg = 2`, plus a general lemma: an algebraically independent
family is a transcendence basis of the subalgebra it generates, hence has `trdeg` equal to its
size. This general lemma is reused by H6, R11 and A9a.
-/

namespace Carlitz

universe uR uA uι

noncomputable section

/-- An algebraically independent family `x: ι → A` is a transcendence basis of the
subalgebra `Algebra.adjoin R (Set.range x)` it generates. -/
theorem isTranscendenceBasis_adjoin
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Nontrivial R]
    {ι : Type*} {x : ι → A} (hx : AlgebraicIndependent R x) :
    IsTranscendenceBasis R
      (fun i => (⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : Algebra.adjoin R (Set.range x))) := by
  classical
  set S : Subalgebra R A := Algebra.adjoin R (Set.range x) with hS
  let x' : ι → S := fun i => ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have hx' : AlgebraicIndependent R x' := algebraicIndependent_adjoin hx
  have hntA : Nontrivial A := hx.algebraMap_injective.nontrivial
  have h01S : (0 : S) ≠ (1 : S) := by
    intro h
    have h' : (1 : A) = (0 : A) := congrArg Subtype.val h.symm
    exact one_ne_zero h'
  have hntS : Nontrivial S := ⟨⟨0, 1, h01S⟩⟩
  apply hx'.isTranscendenceBasis_iff_isAlgebraic.mpr
  have hsub : (((↑) : S → A) ⁻¹' Set.range x) ⊆ Set.range x' := by
    rintro a ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi⟩
  have htop : Algebra.adjoin R (Set.range x') = ⊤ := by
    apply le_antisymm le_top
    rw [← Algebra.adjoin_adjoin_coe_preimage (R := R) (s := Set.range x)]
    exact Algebra.adjoin_mono hsub
  have hntadj : Nontrivial (Algebra.adjoin R (Set.range x')) := by
    rw [htop]
    exact ⟨⟨0, 1, fun h => h01S (congrArg Subtype.val h)⟩⟩
  refine Algebra.isAlgebraic_def.mpr fun a => ?_
  have hmem : a ∈ Algebra.adjoin R (Set.range x') := by rw [htop]; trivial
  refine ⟨Polynomial.X - Polynomial.C ⟨a, hmem⟩, ?_, ?_⟩
  · intro h
    simpa using congrArg (fun p => p.coeff 1) h
  · simp

/-- **An algebraically independent generating family has `trdeg` equal to its size.**
If `x: ι → A` is algebraically independent over `R`, then `x` is a transcendence basis of
`Algebra.adjoin R (Set.range x)`, so `Algebra.trdeg R (Algebra.adjoin R (Set.range x)) = #ι`
(with `Cardinal.lift` to reconcile universes). -/
theorem trdeg_adjoin_eq_cardinalMk
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] [Algebra R A] [Nontrivial R] [NoZeroDivisors A]
    {ι : Type uι} {x : ι → A} (hx : AlgebraicIndependent R x) :
    Cardinal.lift.{uA, uι} (Cardinal.mk ι) =
      Cardinal.lift.{uι, uA} (Algebra.trdeg R (Algebra.adjoin R (Set.range x))) :=
  (isTranscendenceBasis_adjoin hx).lift_cardinalMk_eq_trdeg

/-- **R13 · Transcendence-degree form of Theorem 3** (Theorem 3):
`trdeg_k k(e_C(1), π̃) = 2`, i.e. `trdeg_k k(j e_C(1), fundamentalPeriod j ρ) = 2`. -/
local instance r13FractionAlgebra {F : Type*} [Field F] : Algebra (k F) (KInf F) :=
  fractionAlgebra

theorem trdeg_expOne_fundamentalPeriod
    {F : Type*} [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra (k F) E]
    (j : KInf F →ₐ[k F] E) (ρ : E) (hρ : ρ ^ (q F - 1) = -algebraMap (k F) E RatFunc.X) :
    Algebra.trdeg (k F)
      (Algebra.adjoin (k F) {j expOne, fundamentalPeriod j ρ}) = 2 := by
  have hx : AlgebraicIndependent (k F) ![j expOne, fundamentalPeriod j ρ] :=
    algebraicIndependent_expOne_fundamentalPeriod j ρ hρ
  have h := trdeg_adjoin_eq_cardinalMk hx
  have hrange : Set.range ![j expOne, fundamentalPeriod j ρ] = {j expOne, fundamentalPeriod j ρ} := by
    simp [Set.pair_comm]
  rw [hrange, Cardinal.mk_fin] at h
  have h' : (2 : Cardinal) =
      Algebra.trdeg (k F) (Algebra.adjoin (k F) {j expOne, fundamentalPeriod j ρ}) := by simpa using h
  exact h'.symm

end

end Carlitz
