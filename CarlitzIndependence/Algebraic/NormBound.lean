module

public import CarlitzIndependence.Algebraic.SeriesValue
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import CarlitzIndependence.Assembly.Combinations

@[expose] public section

/-! # The norm inequality of

Let `w ∈ Ω` be nonzero and integral over `A`, of degree `d` over `k`, and suppose every conjugate
`ρ` of `w` (root of its minimal polynomial over `k`, with multiplicity) has `‖ρ‖ ≤ B`, `B ≥ 1`.
Then `1 ≤ B^{d-1} ‖w‖` (`one_le_pow_mul_norm`). Indeed the minimal polynomial has coefficients in
`A` (integral closedness), so the product of the conjugates is `±a` with `0 ≠ a ∈ A`, of norm
`≥ 1`. Applied to `w = J z` this is: `v(z) ≤ κ deg J + κ H`.
-/

namespace Carlitz

open Polynomial WithZero

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

open scoped Carlitz

attribute [local instance] kInfNormedField ΩnormedField


omit [Fintype F] in
theorem algebraMap_AΩ (a : A F) :
    algebraMap (A F) (Ω F) a = algebraMap (KInf F) (Ω F) (polynomialMap a) := by
  show kToΩ F (algebraMap (A F) (k F) a) = _
  simp only [kToΩ, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, kToKInf]
  rw [fractionMap_algebraMap]

omit [Fintype F] in
theorem one_le_norm_algebraMap_A {a : A F} (ha : a ≠ 0) : 1 ≤ ‖algebraMap (A F) (Ω F) a‖ := by
  rw [algebraMap_AΩ, spectralNorm_extends_w, ← norm_one (α := KInf F)]
  apply (Valued.toNormedField.norm_le_iff).mpr
  rw [map_one, w_polynomial ha, ← exp_zero, exp_le_exp]
  positivity

omit [Fintype F] in
/-- **A4 /.** -/
theorem one_le_pow_mul_norm (w : Ω F) (hw : w ≠ 0) (hint : IsIntegral (A F) w) {B : ℝ}
    (hconj : ∀ ρ ∈ (minpoly (k F) w).aroots (Ω F), ‖ρ‖ ≤ B) :
    1 ≤ B ^ ((minpoly (k F) w).natDegree - 1) * ‖w‖ := by
  classical
  have hintk : IsIntegral (k F) w := hint.tower_top
  set P := (minpoly (k F) w).map (algebraMap (k F) (Ω F))
  have hmon : P.Monic := (minpoly.monic hintk).map _
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hdeg : P.natDegree = (minpoly (k F) w).natDegree := natDegree_map _
  -- the constant coefficient is `±a`, `0 ≠ a ∈ A`
  have hminA : minpoly (k F) w = (minpoly (A F) w).map (algebraMap (A F) (k F)) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (k F) hint
  set a := (minpoly (A F) w).coeff 0
  have ha : a ≠ 0 := by
    intro h0
    apply minpoly.coeff_zero_ne_zero hintk hw
    rw [hminA, coeff_map]
    exact (congrArg (algebraMap (A F) (k F)) h0).trans (map_zero _)
  have hc0 : P.coeff 0 = algebraMap (A F) (Ω F) a := by
    rw [coeff_map, hminA, coeff_map]; rfl
  have hprod := hsplit.coeff_zero_eq_prod_roots_of_monic hmon
  rw [hc0] at hprod
  have hnorm : 1 ≤ ‖P.roots.prod‖ := by
    have := one_le_norm_algebraMap_A (F := F) ha
    rw [hprod, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at this
    exact this
  -- `w` is one of the roots
  have hwroot : w ∈ P.roots := by
    rw [mem_roots (hmon.ne_zero), IsRoot, eval_map_algebraMap, minpoly.aeval]
  have hcard : P.roots.card = (minpoly (k F) w).natDegree := by
    rw [← hdeg]; exact hsplit.natDegree_eq_card_roots.symm
  rw [← Multiset.cons_erase hwroot, Multiset.prod_cons, norm_mul] at hnorm
  have hrest : ‖(P.roots.erase w).prod‖ ≤ B ^ ((minpoly (k F) w).natDegree - 1) := by
    rw [show ‖(P.roots.erase w).prod‖ = ((P.roots.erase w).map (‖·‖)).prod from
      map_multiset_prod (normHom : Ω F →*₀ ℝ) _]
    have hc : (P.roots.erase w).card = (minpoly (k F) w).natDegree - 1 := by
      rw [Multiset.card_erase_of_mem hwroot, hcard]; rfl
    rw [← hc]
    exact Multiset.prod_map_le_pow_card (f := (normHom : Ω F →*₀ ℝ)) (fun x _ => norm_nonneg x)
      (fun x hx => hconj x (Multiset.mem_of_mem_erase hx))
  calc 1 ≤ ‖w‖ * ‖(P.roots.erase w).prod‖ := hnorm
    _ ≤ ‖w‖ * B ^ ((minpoly (k F) w).natDegree - 1) :=
        mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
    _ = _ := mul_comm _ _

end

end Carlitz
