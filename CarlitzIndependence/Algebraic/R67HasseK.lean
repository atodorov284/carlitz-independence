module

public import CarlitzIndependence.Hyper.HasseTheta
public import CarlitzIndependence.Assembly.Combinations

@[expose] public section

/-! # Rem 6.7 (1) · The Hasse series on `k`

`hasseK: k →+* k⟦t⟧` is the Hasse–Schmidt series of `∂_θ` on `k = F(θ)`: on `A = F[θ]` it is
`P ↦ P(θ + t)`, extended to the fraction field (`P(θ + t)` is a unit, its constant term is `P ≠ 0`).
It is compatible with `hasseSeries` on `K_∞` (`map_hasseK`) and has constant term the identity
(`constantCoeff_hasseK`).
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- `P ↦ P(θ + t)` on `A`. -/
def hasseA : A F →+* PowerSeries (k F) :=
  Polynomial.eval₂RingHom ((PowerSeries.C).comp (algebraMap F (k F)))
    (PowerSeries.C (algebraMap (A F) (k F) X) + PowerSeries.X)

omit [Fintype F] in
theorem constantCoeff_comp_hasseA :
    (PowerSeries.constantCoeff).comp (hasseA (F := F)) = algebraMap (A F) (k F) := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp [hasseA]
  · simp [hasseA]

omit [Fintype F] in
theorem isUnit_hasseA {P : A F} (hP : P ∈ nonZeroDivisors (A F)) : IsUnit (hasseA P) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h := congrArg (fun φ => φ P) (constantCoeff_comp_hasseA (F := F))
  simp only [RingHom.comp_apply] at h
  rw [h, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (IsFractionRing.injective (A F) (k F))).mpr
    (nonZeroDivisors.ne_zero hP)

/-- **The Hasse series on `k`.** -/
def hasseK : k F →+* PowerSeries (k F) :=
  IsLocalization.lift (M := nonZeroDivisors (A F)) (S := k F) fun P => isUnit_hasseA P.2

omit [Fintype F] in
theorem hasseK_algebraMap (P : A F) : hasseK (algebraMap (A F) (k F) P) = hasseA P :=
  IsLocalization.lift_eq _ _

omit [Fintype F] in
/-- The constant term of `hasseK c` is `c`. -/
theorem constantCoeff_hasseK (c : k F) : PowerSeries.constantCoeff (hasseK c) = c := by
  have h : (PowerSeries.constantCoeff).comp (hasseK (F := F)) = RingHom.id (k F) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (A F)) (RingHom.ext fun P => ?_)
    simp only [RingHom.comp_apply, hasseK_algebraMap, RingHom.id_apply]
    exact congrArg (fun φ => φ P) (constantCoeff_comp_hasseA (F := F))
  exact congrArg (fun φ => φ c) h

omit [Fintype F] in
theorem hasseSeries_polynomialMap_C (a : F) :
    hasseSeries (polynomialMap (Polynomial.C a : A F)) =
      PowerSeries.C (polynomialMap (Polynomial.C a : A F)) := by
  refine PowerSeries.ext fun s => ?_
  rw [coeff_hasseSeries, hasseTheta_polynomialMap, PowerSeries.coeff_C]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [hasseDeriv_zero]
  · simp [hasseDeriv_C _ _ hs, hs.ne']

omit [Fintype F] in
/-- **Compatibility with `K_∞`**: `hasseSeries ∘ (k → K_∞) = (k⟦t⟧ → K_∞⟦t⟧) ∘ hasseK`. -/
theorem map_hasseK (c : k F) :
    PowerSeries.map (fractionMap (F := F)).toRingHom (hasseK c) =
      hasseSeries (fractionMap (F := F) c) := by
  have hθ : (theta : KInf F) = polynomialMap (X : A F) := by simp [polynomialMap]
  have h : (PowerSeries.map (fractionMap (F := F)).toRingHom).comp (hasseK (F := F)) =
      (hasseSeries (F := F)).comp (fractionMap (F := F)).toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (A F)) ?_
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        hasseK_algebraMap]
      show PowerSeries.map _ (Polynomial.eval₂ _ _ (Polynomial.C a)) = hasseSeries
        (fractionMap (algebraMap (A F) (k F) (Polynomial.C a)))
      rw [eval₂_C, fractionMap_algebraMap, hasseSeries_polynomialMap_C, RingHom.comp_apply,
        PowerSeries.map_C]
      congr 1
      rw [← fractionMap_algebraMap]
      rfl
    · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        hasseK_algebraMap]
      show PowerSeries.map _ (Polynomial.eval₂ _ _ X) = hasseSeries
        (fractionMap (algebraMap (A F) (k F) X))
      rw [eval₂_X, fractionMap_algebraMap, ← hθ, hasseSeries_theta, map_add, PowerSeries.map_C,
        PowerSeries.map_X]
      congr 2
      show fractionMap (algebraMap (A F) (k F) X) = _
      rw [fractionMap_algebraMap, hθ]
  exact congrArg (fun φ => φ c) h

end

end Carlitz
