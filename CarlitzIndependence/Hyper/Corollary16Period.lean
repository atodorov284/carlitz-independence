module

public import CarlitzIndependence.Hyper.Corollary16
public import CarlitzIndependence.Period.FundamentalPeriod
public import CarlitzIndependence.Assembly.Combinations

@[expose] public section

/-! # Corollary 6 with the Carlitz period `π̃`

`algebraicIndependent_of_noRel` turns "no nonzero relation over `A`" (the form of the main
theorems) into Mathlib's `AlgebraicIndependent (k F)` (clear denominators). With the product
normalization `H · π̃ = θ ρ` (`fundamentalPeriod`), Corollary 6 becomes
`AlgebraicIndependent (k F) (π̃, ∂^{[0]} e_C(1), …, ∂^{[N]} e_C(1))` in any field `E` over `K_∞`
containing a root `ρ^{q-1} = -θ` (`corollary16_fundamentalPeriod`).
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] assemblyFractionAlgebra

omit [Fintype F] in
theorem eval_optionEquivLeft {m : ℕ} (x : Fin m → KInf F) (Hv : KInf F)
    (p : MvPolynomial (Option (Fin m)) (A F)) :
    (MvPolynomial.optionEquivLeft (A F) (Fin m) p).eval₂
        (MvPolynomial.eval₂Hom (polynomialMap (F := F)).toRingHom x) Hv =
      MvPolynomial.eval₂ (polynomialMap (F := F)).toRingHom (fun o => o.elim Hv x) p := by
  have h : (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (polynomialMap (F := F)).toRingHom x)
      Hv).comp (MvPolynomial.optionEquivLeft (A F) (Fin m)).toAlgHom.toRingHom =
      MvPolynomial.eval₂Hom (polynomialMap (F := F)).toRingHom (fun o => o.elim Hv x) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · rintro (_ | i) <;> simp
  exact congrArg (fun φ => φ p) h

omit [Fintype F] in
/-- **No relation over `A` ⇒ algebraic independence over `k`.** -/
theorem algebraicIndependent_of_noRel {m : ℕ} (x : Fin m → KInf F) (Hv : KInf F)
    (hind : ∀ P : Polynomial (MvPolynomial (Fin m) (A F)),
      P.eval₂ (MvPolynomial.eval₂Hom (polynomialMap (F := F)).toRingHom x) Hv = 0 → P = 0) :
    AlgebraicIndependent (k F) (fun o : Option (Fin m) => o.elim Hv x) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (A F)) p.support
    (fun μ => p.coeff μ)
  choose e he using hb
  set pA : MvPolynomial (Option (Fin m)) (A F) :=
    ∑ μ ∈ p.support.attach, MvPolynomial.monomial μ.1 (e μ.1 μ.2)
  have hmap : MvPolynomial.map (algebraMap (A F) (k F)) pA =
      MvPolynomial.C (algebraMap (A F) (k F) b) * p := by
    rw [map_sum]
    conv_rhs => rw [p.as_sum, Finset.mul_sum, ← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro μ _
    rw [MvPolynomial.map_monomial, he μ.1 μ.2, MvPolynomial.C_mul_monomial, Algebra.smul_def,
      mul_comm]
  have heval : MvPolynomial.eval₂ (polynomialMap (F := F)).toRingHom (fun o => o.elim Hv x) pA = 0 := by
    have h1 : MvPolynomial.aeval (fun o : Option (Fin m) => o.elim Hv x)
        (MvPolynomial.map (algebraMap (A F) (k F)) pA) = 0 := by
      rw [hmap, map_mul, hp, mul_zero]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h1
    convert h1 using 2
    refine RingHom.ext fun a => ?_
    exact (fractionMap_algebraMap a).symm
  have hA : pA = 0 := by
    have := hind _ (by rw [eval_optionEquivLeft]; exact heval)
    exact (MvPolynomial.optionEquivLeft (A F) (Fin m)).injective (this.trans (map_zero _).symm)
  rw [hA, map_zero] at hmap
  have hb0 : algebraMap (A F) (k F) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (A F) (k F))).mpr (nonZeroDivisors.ne_zero b.2)
  exact ((mul_eq_zero.mp hmap.symm).resolve_left (fun h0 =>
    hb0 (MvPolynomial.C_eq_zero.mp h0)))

/-- **Corollary 6 with `π̃`.** -/
theorem corollary16_fundamentalPeriod {E : Type*} [Field E] [Algebra (k F) E] (N : ℕ)
    (j : KInf F →ₐ[k F] E) (ρ : E) (hρ : ρ ^ (q F - 1) = -algebraMap (k F) E RatFunc.X) :
    AlgebraicIndependent (k F) (fun o : Option (Fin (N + 1)) =>
      o.elim (fundamentalPeriod j ρ) (fun s => j (hasseTheta (s : ℕ) (expOne (F := F))))) := by
  have hq : 1 < q F := Fintype.one_lt_card
  have hK := algebraicIndependent_of_noRel (F := F)
    (fun s : Fin (N + 1) => hasseTheta (s : ℕ) (expOne (F := F))) H (corollary16 N)
  have hE := (AlgHom.algebraicIndependent_iff j j.injective).mpr hK
  have hθ : algebraMap (k F) E (RatFunc.X : k F) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (k F) E).injective).mpr RatFunc.X_ne_zero
  have hρ' : ρ ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : q F - 1 ≠ 0)] at hρ
    exact hθ (neg_eq_zero.mp hρ.symm)
  have halg : IsAlgebraic (k F) ρ := by
    apply IsAlgebraic.of_pow (n := q F - 1) (by omega)
    rw [hρ, ← map_neg]
    exact isAlgebraic_algebraMap (-RatFunc.X : k F)
  have hc : IsAlgebraic (k F) (algebraMap (k F) E RatFunc.X * ρ) :=
    (isIntegral_algebraMap.mul halg.isIntegral).isAlgebraic
  have hcomp : (j ∘ fun o : Option (Fin (N + 1)) =>
      o.elim (H (F := F)) (fun s => hasseTheta (s : ℕ) (expOne (F := F)))) =
      fun o => o.elim (j H) (fun s => j (hasseTheta (s : ℕ) (expOne (F := F)))) := by
    funext o; cases o <;> rfl
  rw [hcomp] at hE
  exact (algebraicIndependent_option_period_normalization _
    (fundamentalPeriod_normalization j ρ hρ) (mul_ne_zero hθ hρ') hc).mp hE

end

end Carlitz
