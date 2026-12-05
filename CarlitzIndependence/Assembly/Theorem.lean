module

public import CarlitzIndependence.Assembly.Linearization
public import CarlitzIndependence.Period.FundamentalPeriod
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

/-! # Algebraic independence of the Carlitz exponential and period (the informal proof)

For every finite field `F`, the Carlitz exponential `e_C(1)` and the normalized
reciprocal period `H` are algebraically independent over `k = F(θ)`. Since the
Carlitz period is a nonzero algebraic multiple of `H⁻¹`, the same holds for
`e_C(1)` and the period `π̃`, in any field containing a `(q-1)`-st root of `-θ`.

The linearization of the informal proof, §3: if `e` is algebraic over `k[H]`, an integral
multiple `y e` generates a finite `k[H]`-module, so `1` and the powers
`(y e)^{q^j}` satisfy a nontrivial `k[H]`-linear relation.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

local instance theoremFractionAlgebra : Algebra (k F) (KInf F) := fractionAlgebra

omit [Fintype F] in
/-- `(a, b)` is independent iff `a` is transcendental and `b` is transcendental over `k[a]`. -/
theorem algebraicIndependent_pair_iff' (a b : KInf F) :
    AlgebraicIndependent (k F) ![a, b] ↔
      Transcendental (k F) a ∧ Transcendental (Algebra.adjoin (k F) {a}) b := by
  let e : Fin 2 ≃ Option (Fin 1) :=
    { toFun := fun i => if i = 0 then some 0 else none
      invFun := fun o => o.elim 1 fun _ => 0
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun o => by rcases o with _ | i <;> [rfl; (fin_cases i; rfl)] }
  have hcomp : (fun o : Option (Fin 1) => o.elim b ![a]) ∘ e = ![a, b] := by
    funext i; fin_cases i <;> rfl
  refine (algebraicIndependent_equiv' (R := k F) (A := KInf F) e hcomp).trans ?_
  rw [AlgebraicIndependent.option_iff (R := k F) (A := KInf F) (x := ![a]) (a := b),
    algebraicIndependent_iff_transcendental]
  have hr : Set.range ![a] = {a} := by
    ext z; simp [eq_comm]
  rw [hr]

omit [Fintype F] in
theorem algebraicIndependent_swap (a b : KInf F) :
    AlgebraicIndependent (k F) ![b, a] → AlgebraicIndependent (k F) ![a, b] := by
  intro h
  have hcomp : ![b, a] ∘ (Equiv.swap (0 : Fin 2) 1) = ![a, b] := by
    funext i; fin_cases i <;> rfl
  exact (algebraicIndependent_equiv' (R := k F) (A := KInf F) (Equiv.swap (0 : Fin 2) 1)
    hcomp).mpr h

omit [Fintype F] in
theorem aevalTower_map_C (e x : KInf F) (ρ : Polynomial (k F)) :
    aevalTower (aeval e) x (ρ.map C) = aeval x ρ := by
  induction ρ using Polynomial.induction_on' with
  | add p r hp hr => simp [Polynomial.map_add, hp, hr]
  | monomial n a =>
    simp [← C_mul_X_pow_eq_monomial, aevalTower_C, aevalTower_X]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- The informal proof, §3: algebraic dependence yields an affine Frobenius period relation. -/
theorem exists_affine_relation (hH : Transcendental (k F) (H (F := F)))
    (hdep : ¬ AlgebraicIndependent (k F) ![expOne (F := F), H]) :
    ∃ P : Polynomial (Polynomial (k F)),
      PeriodRelation (AffineExponent F) (expOne (F := F)) (H (F := F)) P := by
  classical
  have hq : 2 ≤ q F := Fintype.one_lt_card
  have halg : IsAlgebraic (Algebra.adjoin (k F) {(H : KInf F)}) (expOne : KInf F) := by
    by_contra hna
    exact hdep (algebraicIndependent_swap _ _ ((algebraicIndependent_pair_iff' _ _).mpr ⟨hH, hna⟩))
  obtain ⟨y, hy0, hyint⟩ := halg.exists_integral_multiple
  have hz : y • (expOne : KInf F) = (y : KInf F) * expOne := Algebra.smul_def y expOne
  let M := Algebra.adjoin (Algebra.adjoin (k F) {(H : KInf F)}) {y • (expOne : KInf F)}
  have hfin : Module.Finite (Algebra.adjoin (k F) {(H : KInf F)}) M :=
    Algebra.finite_adjoin_simple_of_isIntegral hyint
  let v : Option ℕ → M := fun i => i.elim 1
    (fun j => ⟨(y • (expOne : KInf F)) ^ (q F ^ j), pow_mem (Algebra.subset_adjoin rfl) _⟩)
  have hnot := Module.Finite.not_linearIndependent_of_infinite
    (R := Algebra.adjoin (k F) {(H : KInf F)}) v
  obtain ⟨s, f1, f2, hg, i0, hi0, hgi0⟩ := not_linearIndependent_iffₛ.mp hnot
  let mono : Option ℕ → Polynomial (k F) := fun i => i.elim 1 (fun j => X ^ (q F ^ j))
  let ex : Option ℕ → ℕ := fun i => i.elim 0 (fun j => q F ^ j)
  have hex : Function.Injective ex := by
    have hpos (j : ℕ) : q F ^ j ≠ 0 := (pow_pos (by omega : 0 < q F) j).ne'
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd hab.symm (hpos b)
    · exact absurd hab (hpos a)
    · exact congrArg some (Nat.pow_right_injective hq hab)
  let g : Option ℕ → KInf F := fun i => (f1 i : KInf F) - (f2 i : KInf F)
  have hgmem (i : Option ℕ) : g i ∈ Algebra.adjoin (k F) {(H : KInf F)} :=
    sub_mem (f1 i).property (f2 i).property
  let c : Option ℕ → KInf F := fun i => i.elim (g none)
    (fun j => g (some j) * (y : KInf F) ^ (q F ^ j))
  have hcmem (i : Option ℕ) : c i ∈ Algebra.adjoin (k F) {(H : KInf F)} := by
    rcases i with _ | j
    · exact hgmem none
    · exact mul_mem (hgmem (some j)) (pow_mem y.property _)
  have hv (i : Option ℕ) : ((v i : M) : KInf F) =
      (i.elim 1 fun j => (y : KInf F) ^ (q F ^ j)) * aeval (expOne : KInf F) (mono i) := by
    rcases i with _ | j
    · simp [v, mono]
    · simp only [v, mono, Option.elim, map_pow, aeval_X, hz, mul_pow]
  have hsum : ∑ i ∈ s, c i * aeval (expOne : KInf F) (mono i) = 0 := by
    have h := congrArg (Subalgebra.val M) hg
    simp only [map_sum, Subalgebra.coe_val, Algebra.smul_def, MulMemClass.coe_mul,
      Subalgebra.coe_algebraMap] at h
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [hv]
    rcases i with _ | j
    · simp only [c, g, mono, Option.elim, map_one, mul_one]
      change _ = (f1 none : KInf F) - (f2 none : KInf F)
      ring
    · simp only [c, g, mono, Option.elim]
      change _ = (f1 (some j) : KInf F) * _ - (f2 (some j) : KInf F) * _
      ring
  have hc0 : c i0 ≠ 0 := by
    have hg0 : g i0 ≠ 0 := sub_ne_zero.mpr (fun h => hgi0 (Subtype.ext h))
    have hy : (y : KInf F) ≠ 0 := fun h => hy0 (Subtype.ext h)
    rcases i0 with _ | j
    · exact hg0
    · exact mul_ne_zero hg0 (pow_ne_zero _ hy)
  have hρ (i : Option ℕ) : ∃ ρ : Polynomial (k F), aeval (H : KInf F) ρ = c i := by
    have h : c i ∈ Algebra.adjoin (k F) {(H : KInf F)} := hcmem i
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    obtain ⟨ρ, hρ⟩ := h
    exact ⟨ρ, hρ⟩
  choose ρ hρ using hρ
  let P : Polynomial (Polynomial (k F)) := ∑ i ∈ s, (ρ i).map C * C (mono i)
  have hmono (i : Option ℕ) (j : ℕ) : (mono i).coeff j = if j = ex i then 1 else 0 := by
    rcases i with _ | i
    · by_cases hj : j = 0 <;> simp [mono, ex, coeff_one, hj]
    · by_cases hj : j = q F ^ i <;> simp [mono, ex, coeff_X_pow, hj]
  have hcoeff (b j : ℕ) : (P.coeff b).coeff j = ∑ i ∈ s, (ρ i).coeff b * (mono i).coeff j := by
    simp only [P, finsetSum_coeff, coeff_mul_C, coeff_map, coeff_C_mul]
  refine ⟨P, ?_, ?_, ?_⟩
  · have hρ0 : ρ i0 ≠ 0 := by
      intro h; apply hc0; rw [← hρ i0, h, map_zero]
    obtain ⟨b, hb⟩ : ∃ b, (ρ i0).coeff b ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      apply hρ0
      ext n
      simpa using h n
    intro hP
    apply hb
    have h := hcoeff b (ex i0)
    rw [hP, coeff_zero, coeff_zero, Finset.sum_eq_single i0] at h
    · rw [hmono] at h
      simpa using h.symm
    · intro i _ hi
      rw [hmono]
      simp [show ex i0 ≠ ex i from fun h => hi (hex h).symm]
    · intro h; exact absurd hi0 h
  · simp only [P, map_sum, map_mul, aevalTower_map_C, aevalTower_C, hρ]
    exact hsum
  · intro b j hj
    rw [hcoeff] at hj
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    rw [hmono] at hi
    have hji : j = ex i := by
      by_contra h; simp [h] at hi
    rcases i with _ | i
    · exact Or.inl hji
    · exact Or.inr ⟨i, hji⟩

/-- The Carlitz exponential `e_C(1)` and the normalized reciprocal period
`H` are algebraically independent over `k = F(θ)`, for every finite field `F`. -/
theorem algebraicIndependent_expOne_H :
    AlgebraicIndependent (k F) ![expOne (F := F), H] := by
  by_contra hdep
  exact false_of_periodRelation (F := F) (allowed := AffineExponent F) (fun j hj => hj)
    (exists_affine_relation transcendental_H hdep) (Or.inl transcendental_H)

/-- `e_C(1)` and the Carlitz period `π̃` are algebraically independent
over `k`, in any field containing a chosen `(q-1)`-st root of `-θ`, with `π̃` given by
the standard product normalization. -/
theorem algebraicIndependent_expOne_fundamentalPeriod {E : Type*} [Field E] [Algebra (k F) E]
    (j : KInf F →ₐ[k F] E) (ρ : E) (hρ : ρ ^ (q F - 1) = -algebraMap (k F) E RatFunc.X) :
    AlgebraicIndependent (k F) ![j expOne, fundamentalPeriod j ρ] :=
  (algebraicIndependent_fundamentalPeriod_iff j ρ hρ).mp algebraicIndependent_expOne_H

end

end Carlitz
