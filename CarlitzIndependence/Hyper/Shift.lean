module

public import CarlitzIndependence.Kernels.TheoremT12

@[expose] public section

/-! # Algebraic independence is invariant under shifts by elements of `k`

If `(x_i)` and `H` satisfy no nonzero polynomial relation over `A`, then neither do
`(x_i + a_i)` and `H` for `a_i = n_i/d ∈ k` (`eq_zero_of_relation_shift`). Proof: the
homogenized substitution `τ(c) = ∑_μ c_μ d^{L-|μ|} ∏_i (d X_i + n_i)^{μ_i}` satisfies
`τ(c)(x) = d^L c(x + a)`; over `k` it is `d^L σ(c)` with `σ: X_i ↦ X_i + n_i/d` an automorphism,
so it is injective.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

local instance shiftFractionAlgebra : Algebra (k F) (KInf F) := fractionAlgebra

variable {m : ℕ} (d : A F) (n : Fin m → A F)

/-- The homogenized shift of a coefficient. -/
def shiftHom (L : ℕ) (c : MvPolynomial (Fin m) (A F)) : MvPolynomial (Fin m) (A F) :=
  ∑ μ ∈ c.support, MvPolynomial.C (c.coeff μ * d ^ (L - μ.sum fun _ e => e)) *
    ∏ i, (MvPolynomial.C d * MvPolynomial.X i + MvPolynomial.C (n i)) ^ μ i

/-- The shift `σ: X_i ↦ X_i + b_i` over `k`. -/
def shiftK (b : Fin m → k F) : MvPolynomial (Fin m) (k F) →ₐ[k F] MvPolynomial (Fin m) (k F) :=
  MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (b i)

omit [Fintype F] in
theorem shiftK_injective (b : Fin m → k F) : Function.Injective (shiftK (F := F) b) := by
  have hinv : (shiftK (F := F) (-b)).comp (shiftK b) = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shiftK]
  exact Function.LeftInverse.injective (g := shiftK (F := F) (-b))
    (fun c => by simpa using congrArg (fun φ => φ c) hinv)

omit [Fintype F] in
theorem map_shiftHom (hd : d ≠ 0) (L : ℕ) (c : MvPolynomial (Fin m) (A F))
    (hc : c.totalDegree ≤ L) :
    MvPolynomial.map (algebraMap (A F) (k F)) (shiftHom d n L c) =
      MvPolynomial.C (algebraMap (A F) (k F) d ^ L) *
        shiftK (fun i => algebraMap (A F) (k F) (n i) / algebraMap (A F) (k F) d)
          (MvPolynomial.map (algebraMap (A F) (k F)) c) := by
  classical
  have hd' : algebraMap (A F) (k F) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (A F) (k F))).mpr hd
  rw [shiftHom, map_sum, shiftK, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_eq', Finset.mul_sum]
  rw [Finset.sum_subset (MvPolynomial.support_map_subset _ c) (fun μ _ hμ => by
    rw [MvPolynomial.notMem_support_iff.mp hμ, map_zero, zero_mul, mul_zero])]
  apply Finset.sum_congr rfl
  intro μ hμ
  have hμL : (μ.sum fun _ e => e) ≤ L := (MvPolynomial.le_totalDegree hμ).trans hc
  rw [MvPolynomial.coeff_map]
  simp only [map_mul, MvPolynomial.map_C, map_prod, map_pow, map_add, MvPolynomial.map_X,
    MvPolynomial.algebraMap_eq]
  have hfac : ∀ i, MvPolynomial.C (algebraMap (A F) (k F) d) * MvPolynomial.X i + MvPolynomial.C (algebraMap (A F) (k F) (n i)) =
      MvPolynomial.C (algebraMap (A F) (k F) d) * (MvPolynomial.X i + MvPolynomial.C (algebraMap (A F) (k F) (n i) / (algebraMap (A F) (k F) d))) := by
    intro i
    rw [mul_add, ← map_mul, mul_div_cancel₀ _ hd']
  simp only [hfac, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ i, μ i = μ.sum fun _ e => e :=
    (Finsupp.sum_fintype μ (fun _ e => e) (fun _ => rfl)).symm
  rw [hsum]
  have hpow : d ^ L = d ^ (L - μ.sum fun _ e => e) * d ^ (μ.sum fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hμL]
  rw [hpow, map_mul, map_mul]
  ring

omit [Fintype F] in
theorem eq_zero_of_shiftHom_eq_zero (hd : d ≠ 0) {L : ℕ} {c : MvPolynomial (Fin m) (A F)}
    (hc : c.totalDegree ≤ L) (h : shiftHom d n L c = 0) : c = 0 := by
  have hm := map_shiftHom d n hd L c hc
  rw [h, map_zero] at hm
  have hdL : MvPolynomial.C (algebraMap (A F) (k F) d ^ L) ≠ (0 : MvPolynomial (Fin m) (k F)) := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective (A F) (k F))).mpr hd)
  have h2 := (mul_eq_zero.mp hm.symm).resolve_left hdL
  have h3 := shiftK_injective _ (h2.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (IsFractionRing.injective (A F) (k F)) (h3.trans (map_zero _).symm)

omit [Fintype F] in
theorem eval_shiftHom (x a : Fin m → KInf F)
    (ha : ∀ i, a i = polynomialMap (n i) / polynomialMap d) (hd : d ≠ 0) (L : ℕ)
    (c : MvPolynomial (Fin m) (A F)) (hc : c.totalDegree ≤ L) :
    MvPolynomial.eval₂ (polynomialMap (F := F)).toRingHom x (shiftHom d n L c) =
      polynomialMap d ^ L *
        MvPolynomial.eval₂ (polynomialMap (F := F)).toRingHom (fun i => x i + a i) c := by
  classical
  have hd' : polynomialMap (F := F) d ≠ 0 := (map_ne_zero_iff _ polynomialMap_injective).mpr hd
  rw [shiftHom, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ hμ
  have hμL : (μ.sum fun _ e => e) ≤ L := (MvPolynomial.le_totalDegree hμ).trans hc
  have hsum : ∑ i, μ i = μ.sum fun _ e => e :=
    (Finsupp.sum_fintype μ (fun _ e => e) (fun _ => rfl)).symm
  have hlin : ∀ i, polynomialMap (F := F) d * x i + polynomialMap (n i) =
      polynomialMap d * (x i + a i) := by
    intro i; rw [ha i, mul_add, mul_div_cancel₀ _ hd']
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_prod,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_add, MvPolynomial.eval₂_X]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hlin ⊢
  simp only [hlin, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum, map_mul,
    map_pow]
  have hpow : polynomialMap (F := F) d ^ L =
      polynomialMap d ^ (L - μ.sum fun _ e => e) * polynomialMap d ^ (μ.sum fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hμL]
  rw [hpow]
  ring

omit [Fintype F] in
/-- **Shift invariance.** -/
theorem eq_zero_of_relation_shift (x a : Fin m → KInf F) (Hv : KInf F) (hd : d ≠ 0)
    (ha : ∀ i, a i = polynomialMap (n i) / polynomialMap d)
    (hind : ∀ P : Polynomial (MvPolynomial (Fin m) (A F)),
      P.eval₂ (MvPolynomial.eval₂Hom (polynomialMap (F := F)).toRingHom x) Hv = 0 → P = 0)
    (P : Polynomial (MvPolynomial (Fin m) (A F)))
    (hP : P.eval₂ (MvPolynomial.eval₂Hom (polynomialMap (F := F)).toRingHom
      (fun i => x i + a i)) Hv = 0) : P = 0 := by
  classical
  set L := xDeg P
  set T : Polynomial (MvPolynomial (Fin m) (A F)) :=
    ∑ b ∈ P.support, Polynomial.monomial b (shiftHom d n L (P.coeff b))
  have hT : T.eval₂ (MvPolynomial.eval₂Hom (polynomialMap (F := F)).toRingHom x) Hv = 0 := by
    have : T.eval₂ (MvPolynomial.eval₂Hom (polynomialMap (F := F)).toRingHom x) Hv =
        polynomialMap d ^ L * P.eval₂ (MvPolynomial.eval₂Hom (polynomialMap (F := F)).toRingHom
          (fun i => x i + a i)) Hv := by
      rw [eval₂_finsetSum, eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [eval₂_monomial, MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom,
        eval_shiftHom d n x a ha hd L _ (totalDegree_coeff_le_xDeg P b)]
      ring
    rw [this, hP, mul_zero]
  have hT0 := hind T hT
  by_contra hP0
  obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr hP0
  have hcoef : T.coeff b = shiftHom d n L (P.coeff b) := by
    simp only [T, finsetSum_coeff, coeff_monomial_apply]
    rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [hb']) (fun h => absurd hb h)]
    simp
  rw [hT0, coeff_zero] at hcoef
  exact Polynomial.mem_support_iff.mp hb
    (eq_zero_of_shiftHom_eq_zero d n hd (totalDegree_coeff_le_xDeg P b) hcoef.symm)

end

end Carlitz
