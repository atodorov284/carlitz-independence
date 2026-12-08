module

public import CarlitzIndependence.Ore.PoleStep
public import CarlitzIndependence.Foundations.LaurentModel
public import CarlitzIndependence.Foundations.Factorial

@[expose] public section

/-!
# R12a · The Ore operator `τ` on `RatFunc (k F)`

On `RatFunc (k F)` (rational functions in `T` with coefficients in `k = k F`),
`R^{(1)}` is coefficientwise `q`-Frobenius (`oreTwist`, `twistK`) and
`τ R = (T - θ) R^{(1)}` (`oreTau`, `oreTauK`), `θ = θ_k ∈ k` (`ktheta`).

We prove:
* `τ` is additive (`oreTauK_add`);
* `τ` is `σ`-semilinear for `σ = q`-Frobenius on `k`: `τ (c • R) = c^q • τ R` (`oreTauK_smul`,
  `oreTauK_mul_C`);
* `τ^[r] R = K_r(T) R^{(r)}` (`oreTauK_iterate`), with `K_r(T)` (`Carlitz.K`, here `krFunc`)
  and `R^{(r)} = (oreTwist)^[r] R` (`twistK_iterate`, `R^{(r)}` in);
  the auxiliary `K_r`-fact `τ K_r = K_{r+1}` is `oreTau_krFunc`.

`K_r(T)` on `RatFunc (k F)` is `krFunc r`, the image of `K F r` (`Carlitz.K`) under
`Polynomial (Polynomial F) → Polynomial (k F) → RatFunc (k F)`.
(`Ore/PoleStep` has the single-pole case.)
-/

namespace Carlitz

open Polynomial
open scoped Carlitz nonZeroDivisors

noncomputable section

variable (F : Type*) [Field F] [Fintype F]

/-- `θ ∈ k F`. -/
def ktheta : k F := RatFunc.X

/-- Coefficientwise `q`-Frobenius on `Polynomial (k F)`. -/
noncomputable def frobPolyK : Polynomial (k F) →ₐ[F] Polynomial (k F) :=
  Polynomial.mapAlgHom (FiniteField.frobeniusAlgHom F (k F))

lemma frobPolyK_nonZeroDivisors :
    (Polynomial (k F))⁰ ≤ (Polynomial (k F))⁰.comap (frobPolyK F) := by
  apply nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
  exact Polynomial.map_injective _ (FiniteField.frobeniusAlgHom F (k F)).injective

/-- Twist `R ↦ R^{(1)}`: coefficientwise `q`-Frobenius on `RatFunc (k F)`. -/
noncomputable def twistK : RatFunc (k F) →ₐ[F] RatFunc (k F) :=
  RatFunc.mapAlgHom (frobPolyK F) (frobPolyK_nonZeroDivisors F)

lemma twistK_eq_oreTwist : twistK F = oreTwist F := rfl

lemma twistK_algebraMap (P : Polynomial (k F)) :
    twistK F (algebraMap (Polynomial (k F)) (RatFunc (k F)) P) =
      algebraMap (Polynomial (k F)) (RatFunc (k F)) ((frobPolyK F) P) := by
  unfold twistK
  rw [RatFunc.coe_mapAlgHom_eq_coe_map]
  simpa only [map_one, div_one] using
    (RatFunc.map_apply_div (frobPolyK F) (frobPolyK_nonZeroDivisors F) P 1)

/-- `R^{(r)}`: `r`-fold twist `(oreTwist F)^[r]`. -/
noncomputable def twistKIter (r : ℕ) (R : RatFunc (k F)) : RatFunc (k F) :=
  (twistK F)^[r] R

@[simp] lemma twistKIter_zero (R : RatFunc (k F)) : twistKIter F 0 R = R := rfl

lemma twistKIter_succ (r : ℕ) (R : RatFunc (k F)) :
    twistKIter F (r + 1) R = twistK F (twistKIter F r R) := by
  rw [twistKIter, Function.iterate_succ_apply']
  rfl

/-- `K_r(T)` as an element of `RatFunc (k F)` (, `Carlitz.K`). -/
noncomputable def krFunc (r : ℕ) : RatFunc (k F) :=
  algebraMap (Polynomial (k F)) (RatFunc (k F))
    (Polynomial.map (algebraMap (Polynomial F) (k F)) (K F r))

/-- The Ore operator `τ R = (T - θ) R^{(1)}`. -/
noncomputable def oreTauK (R : RatFunc (k F)) : RatFunc (k F) :=
  oreTau F (ktheta F) R

/-- `τ R = (T - θ) R^{(1)}`. -/
lemma oreTauK_eq (R : RatFunc (k F)) :
    oreTauK F R = (RatFunc.X - RatFunc.C (ktheta F)) * twistK F R := rfl

@[simp] lemma krFunc_zero : krFunc F 0 = 1 := by
  simp [krFunc, K_zero]

lemma krFunc_succ (r : ℕ) :
    krFunc F (r + 1) = krFunc F r * (RatFunc.X - RatFunc.C (ktheta F ^ q F ^ r)) := by
  unfold krFunc
  rw [K_succ, Polynomial.map_mul, map_mul]
  congr 1
  simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ktheta, map_pow, RatFunc.algebraMap_X]

/-- `τ` is additive. -/
theorem oreTauK_add (R S : RatFunc (k F)) :
    oreTauK F (R + S) = oreTauK F R + oreTauK F S := by
  rw [oreTauK_eq, oreTauK_eq, oreTauK_eq, map_add, mul_add]


/-- `τ` is `σ`-semilinear over `k` with `σ = q`-Frobenius: `τ (c • R) = c^q • τ R`. -/
theorem oreTauK_smul (c : k F) (R : RatFunc (k F)) :
    oreTauK F (c • R) = (c ^ q F) • oreTauK F R := by
  have hc : (c • R : RatFunc (k F)) = RatFunc.C c * R := by
    rw [RatFunc.smul_eq_C_smul, Algebra.smul_def]; simp
  have hcsmul : ((c ^ q F) • oreTauK F R : RatFunc (k F)) =
      RatFunc.C (c ^ q F) * oreTauK F R := by
    rw [RatFunc.smul_eq_C_smul, Algebra.smul_def]; simp
  have htw : twistK F (RatFunc.C c) = RatFunc.C (c ^ q F) := by
    rw [twistK_eq_oreTwist, oreTwist_C]
  rw [hc, hcsmul, oreTauK_eq, oreTauK_eq, map_mul, htw]
  ring

/-- `τ (A * B) = τ A * B^{(1)}`. -/
lemma oreTau_mul_twist (A B : RatFunc (k F)) :
    oreTauK F (A * B) = oreTauK F A * twistK F B := by
  rw [oreTauK_eq, oreTauK_eq, map_mul, mul_assoc]

/-- Reindexing identity in `Polynomial (k F)`: `(T - θ) K_r^{(1)} = K_r (T - θ^{q^r})`. -/
lemma krPoly_swap (r : ℕ) :
    (Polynomial.X - Polynomial.C (RatFunc.X : k F)) *
        Polynomial.map (FiniteField.frobeniusAlgHom F (k F)).toRingHom
          (Polynomial.map (algebraMap (Polynomial F) (k F)) (K F r)) =
      Polynomial.map (algebraMap (Polynomial F) (k F)) (K F r) *
        (Polynomial.X - Polynomial.C (RatFunc.X ^ q F ^ r)) := by
  simp only [K, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.C_pow,
    RatFunc.algebraMap_X]
  simp [FiniteField.frobeniusAlgHom_apply, ← pow_mul]
  simp only [q]
  simp only [mul_comm (Fintype.card F) (Fintype.card F ^ _), ← pow_succ]
  simp only [← Polynomial.C_pow]
  rw [show (Polynomial.X - Polynomial.C RatFunc.X : Polynomial (k F)) =
      Polynomial.X - Polynomial.C (RatFunc.X ^ Fintype.card F ^ 0) by simp]
  rw [mul_comm (Polynomial.X - Polynomial.C (RatFunc.X ^ Fintype.card F ^ 0))
      (∏ x ∈ Finset.range r, (Polynomial.X - Polynomial.C (RatFunc.X ^ Fintype.card F ^ (x + 1)))),
    ← Finset.prod_range_succ' (fun x : ℕ => Polynomial.X - Polynomial.C (RatFunc.X ^ Fintype.card F ^ x)),
    Finset.prod_range_succ]

/-- `τ K_r = K_{r+1}`. -/
theorem oreTau_krFunc (r : ℕ) : oreTauK F (krFunc F r) = krFunc F (r + 1) := by
  unfold oreTauK oreTau
  rw [← twistK_eq_oreTwist F]
  have htw : twistK F (krFunc F r) =
      algebraMap (Polynomial (k F)) (RatFunc (k F))
        ((frobPolyK F) (Polynomial.map (algebraMap (Polynomial F) (k F)) (K F r))) := by
    unfold krFunc
    rw [twistK_algebraMap]
  rw [htw, krFunc_succ F r]
  unfold krFunc ktheta
  have hX : (RatFunc.X - RatFunc.C (RatFunc.X : k F) : RatFunc (k F)) =
      algebraMap (Polynomial (k F)) (RatFunc (k F))
        (Polynomial.X - Polynomial.C (RatFunc.X : k F)) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [hX, ← map_mul]
  simp only [frobPolyK, Polynomial.coe_mapAlgHom]
  have hcoef : (↑(FiniteField.frobeniusAlgHom F (k F)) : k F →+* k F) =
      (FiniteField.frobeniusAlgHom F (k F)).toRingHom := rfl
  rw [hcoef, krPoly_swap, map_mul]
  simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]

/-- **R12a.** `τ^[r] R = K_r(T) R^{(r)}`. -/
theorem oreTauK_iterate (r : ℕ) (R : RatFunc (k F)) :
    (oreTauK F)^[r] R = krFunc F r * twistKIter F r R := by
  induction r with
  | zero => simp [twistKIter]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, oreTau_mul_twist, oreTau_krFunc, twistKIter_succ]

end

end Carlitz
