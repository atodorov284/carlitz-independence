module

public import CarlitzIndependence.Algebraic.AlgTheorem11Bar

@[expose] public section

/-! # Theorem 2 with arbitrary kernels `R ∈ k̄(T)`

`factorialSeriesValuesBar` allows denominators `Q ∈ k̄[T]` (all of `k̄(T)` as `N/Q`). Every
nonzero `Q ∈ k̄[T]` divides a nonzero `P ∈ A[T]` (`exists_A_multiple`: the product of the minimal
polynomials of its roots, denominators cleared), so `N/Q = NM/P` and each value differs from a
value with denominator in `A[T]` by finitely many algebraic terms
(`mem_algebraicClosure_of_mem_valuesBar`). Hence `transcendental_H_factorialSeriesValuesBar`:
`π̃` is transcendental over `E = k(S_α(R): α ∈ k̄, R ∈ k̄(T))`, Theorem 2 verbatim.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ


/-- `A → k̄`. -/
def ψAkbar : A F →+* kbarΩ F := (algebraMap (k F) (kbarΩ F)).comp (algebraMap (A F) (k F))

/-- **Every nonzero `Q ∈ k̄[T]` divides a nonzero `P ∈ A[T]`.** -/
theorem exists_A_multiple (QL : Polynomial (kbarΩ F)) (hQ : QL ≠ 0) :
    ∃ (P : Polynomial (A F)) (ML : Polynomial (kbarΩ F)), P ≠ 0 ∧
      QL * ML = P.map (ψAkbar (F := F)) := by
  classical
  have : IsAlgClosed (kbarΩ F) := IsAlgClosure.isAlgClosed (k F)
  set P0 : Polynomial (k F) := (QL.roots.map fun r => minpoly (k F) r).prod
  have hint : ∀ r : kbarΩ F, IsIntegral (k F) r := fun r => Algebra.IsIntegral.isIntegral r
  have hP0 : P0 ≠ 0 := by
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp h
    exact minpoly.ne_zero (hint r) hr
  have hdvd : QL ∣ P0.map (algebraMap (k F) (kbarΩ F)) := by
    have h1 : (QL.roots.map fun a => X - C a).prod ∣ P0.map (algebraMap (k F) (kbarΩ F)) := by
      rw [Polynomial.map_multiset_prod, Multiset.map_map]
      refine Multiset.prod_dvd_prod_of_dvd _ _ fun r _ => ?_
      rw [Function.comp_apply, dvd_iff_isRoot, IsRoot, eval_map, ← aeval_def]
      exact minpoly.aeval (k F) r
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := QL)
      IsAlgClosed.card_roots_eq_natDegree]
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hQ))).mul_left_dvd.mpr h1
  obtain ⟨b, hb, hbP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (A F)) P0
  set P := IsLocalization.integerNormalization (nonZeroDivisors (A F)) P0
  have hPmap : P.map (ψAkbar (F := F)) =
      C (algebraMap (k F) (kbarΩ F) (algebraMap (A F) (k F) b)) *
        P0.map (algebraMap (k F) (kbarΩ F)) := by
    rw [ψAkbar, ← Polynomial.map_map, hbP, Algebra.smul_def, Polynomial.map_mul,
      Polynomial.algebraMap_apply, Polynomial.map_C]
  obtain ⟨ML, hML⟩ := hdvd
  refine ⟨P, C (algebraMap (k F) (kbarΩ F) (algebraMap (A F) (k F) b)) * ML, ?_, ?_⟩
  · rwa [Ne, IsLocalization.integerNormalization_eq_zero_iff]
  · rw [hPmap, hML]; ring

omit [Fintype F] in
theorem eval_mem_algClosure (K0 : IntermediateField (k F) (Ω F)) (P : Polynomial (Ω F))
    (hP : ∀ n, IsAlgebraic (k F) (P.coeff n)) {y : Ω F} (hy : IsAlgebraic (k F) y) :
    P.eval y ∈ algebraicClosure K0 (Ω F) := by
  rw [eval_eq_sum_range]
  exact sum_mem fun n _ => mul_mem (mem_algClosure_of_isAlgebraic_k K0 (hP n))
    (pow_mem (mem_algClosure_of_isAlgebraic_k K0 hy) _)

theorem isAlgebraic_TΩ (h : ℕ) : IsAlgebraic (k F) (TΩ (F := F) h) := by
  rw [TΩ, IsScalarTower.algebraMap_apply (A F) (k F) (Ω F)]
  exact isAlgebraic_algebraMap _

variable (F) in
/-- All factorial series values `S_α(N/Q)` with `α ∈ k̄` and `N, Q ∈ k̄[T]`. -/
def factorialSeriesValuesBar : Set (Ω F) :=
  {x | ∃ (α : Ω F) (N Q : Polynomial (Ω F)) (h₀ : ℕ),
    IsAlgebraic (k F) α ∧ (∀ n, IsAlgebraic (k F) (N.coeff n)) ∧
    (∀ n, IsAlgebraic (k F) (Q.coeff n)) ∧ (∀ h ≥ h₀, Q.eval (TΩ h) ≠ 0) ∧
    HasSum (fun h => α ^ (q F ^ (h + h₀)) * N.eval (TΩ (h + h₀)) /
      (Q.eval (TΩ (h + h₀)) * algebraMap (A F) (Ω F) (D (Fq := F) (h + h₀)))) x}

/-- Each value with a `k̄`-denominator is algebraic over the values with `A`-denominators. -/
theorem mem_algebraicClosure_of_mem_valuesBar {x : Ω F} (hx : x ∈ factorialSeriesValuesBar F) :
    x ∈ algebraicClosure (IntermediateField.adjoin (k F) (factorialSeriesValues F)) (Ω F) := by
  classical
  set K0 := IntermediateField.adjoin (k F) (factorialSeriesValues F)
  obtain ⟨α, N, Q, h₀, hα, hN, hQa, hQ, hsum⟩ := hx
  have hQ0 : Q ≠ 0 := fun h => hQ h₀ le_rfl (by rw [h, eval_zero])
  -- lift `Q` to `k̄[T]`
  obtain ⟨QL, hQL⟩ := (mem_lifts Q).mp ((lifts_iff_coeff_lifts (f := algebraMap (kbarΩ F) (Ω F)) Q).mpr
    fun n => ⟨⟨_, mem_algebraicClosure_iff.mpr (hQa n)⟩, rfl⟩)
  have hQL0 : QL ≠ 0 := fun h => hQ0 (by rw [← hQL, h, Polynomial.map_zero])
  obtain ⟨P, ML, hP0, hQM⟩ := exists_A_multiple QL hQL0
  set M := ML.map (algebraMap (kbarΩ F) (Ω F))
  have hMalg : ∀ n, IsAlgebraic (k F) (M.coeff n) := fun n => by
    rw [coeff_map]; exact mem_algebraicClosure_iff.mp (ML.coeff n).2
  have hQMΩ : ∀ h, Q.eval (TΩ h) * M.eval (TΩ h) = algebraMap (A F) (Ω F) (P.eval (Tpow F h)) := by
    intro h
    have := congrArg (fun p => (p.map (algebraMap (kbarΩ F) (Ω F))).eval (TΩ h)) hQM
    simp only [Polynomial.map_mul, eval_mul, Polynomial.map_map] at this
    rw [hQL] at this
    have hcomp : (algebraMap (kbarΩ F) (Ω F)).comp (ψAkbar (F := F)) = algebraMap (A F) (Ω F) :=
      RingHom.ext fun a => rfl
    rw [this, eval_map, hcomp, TΩ, eval₂_at_apply]
  -- eventually `P(T_h) ≠ 0`
  have hfin : {h | P.eval (Tpow F h) = 0}.Finite := by
    refine (P.roots.toFinset.finite_toSet).preimage (Tpow_injective (F := F)).injOn |>.subset ?_
    intro h hh
    have hh' : P.eval (Tpow F h) = 0 := hh
    simp [mem_roots hP0, IsRoot, hh']
  obtain ⟨B, hB⟩ := hfin.bddAbove
  set h₁ := max h₀ (B + 1)
  have hP : ∀ h ≥ h₁, P.eval (Tpow F h) ≠ 0 := fun h hh h0 => by
    have := hB h0; omega
  -- split off the first `h₁ - h₀` terms
  set f : ℕ → Ω F := fun h => α ^ (q F ^ (h + h₀)) * N.eval (TΩ (h + h₀)) /
    (Q.eval (TΩ (h + h₀)) * algebraMap (A F) (Ω F) (D (Fq := F) (h + h₀)))
  have hsplit := (hasSum_nat_add_iff' (h₁ - h₀)).mpr hsum
  set x' := x - ∑ i ∈ Finset.range (h₁ - h₀), f i
  have hx' : x' ∈ factorialSeriesValues F := by
    refine ⟨α, N * M, P, h₁, hα, fun n => ?_, hP, hsplit.congr_fun fun h => ?_⟩
    · rw [coeff_mul, ← mem_algebraicClosure_iff]
      exact sum_mem fun p _ => mul_mem (mem_algebraicClosure_iff.mpr (hN _))
        (mem_algebraicClosure_iff.mpr (hMalg _))
    · have he : h + (h₁ - h₀) + h₀ = h + h₁ := by omega
      simp only [f, he]
      have hPh := hP (h + h₁) (by omega)
      have hMne : M.eval (TΩ (h + h₁)) ≠ 0 := fun h0 => by
        have := hQMΩ (h + h₁)
        rw [h0, mul_zero, eq_comm] at this
        exact algebraMap_AΩ_ne_zero hPh this
      rw [eval_mul, map_mul, ← hQMΩ]
      field_simp
  have hx_eq : x = x' + ∑ i ∈ Finset.range (h₁ - h₀), f i := by simp [x']
  rw [hx_eq]
  refine add_mem (mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap
    (⟨x', IntermediateField.subset_adjoin _ _ hx'⟩ : K0))) (sum_mem fun i _ => ?_)
  exact div_mem (mul_mem (pow_mem (mem_algClosure_of_isAlgebraic_k K0 hα) _)
      (eval_mem_algClosure K0 N hN (isAlgebraic_TΩ _)))
    (mul_mem (eval_mem_algClosure K0 Q hQa (isAlgebraic_TΩ _))
      (algebraMap_A_mem_algClosure K0 _))

/-- **Theorem 2 verbatim**: `π̃` (via `H`) is transcendental over
`E = k(S_α(R): α ∈ k̄, R ∈ k̄(T))`. -/
theorem transcendental_H_factorialSeriesValuesBar :
    Transcendental (IntermediateField.adjoin (k F) (factorialSeriesValuesBar F))
      (AlgKernelRel.ιK (H (F := F))) := fun halg =>
  transcendental_H_factorialSeriesValues (isAlgebraic_of_subset_algClosure
    (IntermediateField.adjoin (k F) (factorialSeriesValues F)) _
    (fun _ hx => mem_algebraicClosure_of_mem_valuesBar hx) halg)

end

end Carlitz
