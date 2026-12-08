module

public import CarlitzIndependence.Algebraic.OmegaBounds
public import CarlitzIndependence.Kernels.Expansion

@[expose] public section

/-! # Good scalars and twisted fractions over `Ω`

For algebraic arguments the scalars of the coefficient expansion are no longer in
`A`: they contain the factors `α_i^{q^{n+j}}`. We track the two properties of that the
arithmetic step needs: `z` is integral over `A`, and every `k`-conjugate `σ z` has norm at
most `ρ^H` (`Good H z`). Good scalars form a "filtered subring" (`Good.add`, `Good.mul`, …), contain
`A` with `H = deg` (`Good.algebraMap_A`), and contain `α^m` when `α` is integral with bounded
conjugates (`Good.pow`).

`TwFracΩ T H v` is the analogue of `TwFrac`: `v r = Φ(θ^{q^r}) / b` with `Φ ∈ Ω[U]` of
`U`-degree `≤ T` with Good coefficients and `0 ≠ b ∈ A` of degree `≤ H`. The coefficients of
`Φ` are independent of `r`, which is all that the cancellation argument uses.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ


theorem algHom_algebraMap_A (σ : Ω F →ₐ[k F] Ω F) (a : A F) :
    σ (algebraMap (A F) (Ω F) a) = algebraMap (A F) (Ω F) a := by
  rw [IsScalarTower.algebraMap_apply (A F) (k F) (Ω F), σ.commutes]

variable (F) in
/-- The algebraic closure of `k` inside `Ω`; it is algebraic over `k`, so every root of a
minimal polynomial is the image of the element under some `k`-embedding into `Ω`. -/
abbrev Ealg : IntermediateField (k F) (Ω F) := algebraicClosure (k F) (Ω F)

theorem mem_Ealg {z : Ω F} (hz : IsIntegral (A F) z) : z ∈ Ealg F :=
  mem_algebraicClosure_iff'.mpr hz.tower_top

/-- `z` is integral over `A` and all its `k`-conjugates have norm `≤ ρ^H`: for every
`k`-embedding `σ` of the algebraic closure of `k` in `Ω`, `‖σ z‖ ≤ ρ^H`. -/
def GoodC (H : ℕ) (z : Ω F) : Prop :=
  ∃ hz : IsIntegral (A F) z, ∀ σ : Ealg F →ₐ[k F] Ω F, ‖σ ⟨z, mem_Ealg hz⟩‖ ≤ rho F ^ (H : ℤ)

namespace GoodC

variable {H H' : ℕ} {z z' : Ω F}

theorem isIntegral (h : GoodC H z) : IsIntegral (A F) z := h.1

theorem norm_le (h : GoodC H z) : ‖z‖ ≤ rho F ^ (H : ℤ) := h.2 (Ealg F).val

theorem mono (h : GoodC H z) (hH : H ≤ H') : GoodC H' z :=
  ⟨h.1, fun σ => (h.2 σ).trans (rho_zpow_le_rho_zpow (by exact_mod_cast hH))⟩

theorem zero (H : ℕ) : GoodC H (0 : Ω F) :=
  ⟨isIntegral_zero, fun σ => by
    have e : (⟨0, mem_Ealg isIntegral_zero⟩ : Ealg F) = 0 := rfl
    rw [e, map_zero, norm_zero]; exact (rho_zpow_pos _).le⟩

theorem algebraMap_A {a : A F} (ha : a.natDegree ≤ H) : GoodC H (algebraMap (A F) (Ω F) a) :=
  ⟨isIntegral_algebraMap, fun σ => by
    have e : (⟨algebraMap (A F) (Ω F) a, mem_Ealg isIntegral_algebraMap⟩ : Ealg F) =
        algebraMap (k F) (Ealg F) (algebraMap (A F) (k F) a) := rfl
    rw [e, σ.commutes]
    exact norm_algebraMap_A_le a ha⟩

theorem one (H : ℕ) : GoodC H (1 : Ω F) := by
  simpa using algebraMap_A (F := F) (a := 1) (H := H) (by simp)

theorem add (h : GoodC H z) (h' : GoodC H z') : GoodC H (z + z') :=
  ⟨h.1.add h'.1, fun σ => by
    have e : (⟨z + z', mem_Ealg (h.1.add h'.1)⟩ : Ealg F) =
        ⟨z, mem_Ealg h.1⟩ + ⟨z', mem_Ealg h'.1⟩ := rfl
    rw [e, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.2 σ) (h'.2 σ))⟩

theorem neg (h : GoodC H z) : GoodC H (-z) :=
  ⟨h.1.neg, fun σ => by
    have e : (⟨-z, mem_Ealg h.1.neg⟩ : Ealg F) = -⟨z, mem_Ealg h.1⟩ := rfl
    rw [e, map_neg, norm_neg]; exact h.2 σ⟩

theorem sub (h : GoodC H z) (h' : GoodC H z') : GoodC H (z - z') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem mul (h : GoodC H z) (h' : GoodC H' z') : GoodC (H + H') (z * z') :=
  ⟨h.1.mul h'.1, fun σ => by
    have e : (⟨z * z', mem_Ealg (h.1.mul h'.1)⟩ : Ealg F) =
        ⟨z, mem_Ealg h.1⟩ * ⟨z', mem_Ealg h'.1⟩ := rfl
    rw [e, map_mul, norm_mul, Nat.cast_add, zpow_add₀ rho_pos.ne']
    exact mul_le_mul (h.2 σ) (h'.2 σ) (norm_nonneg _) (rho_zpow_pos _).le⟩

theorem pow (h : GoodC H z) (m : ℕ) : GoodC (m * H) (z ^ m) := by
  induction m with
  | zero => simpa using one (F := F) 0
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Ω F} (h : ∀ i ∈ s, GoodC H (f i)) :
    GoodC H (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (F := F) H
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod {ι : Type*} (s : Finset ι) {f : ι → Ω F} {Hf : ι → ℕ}
    (h : ∀ i ∈ s, GoodC (Hf i) (f i)) : GoodC (∑ i ∈ s, Hf i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one (F := F) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Every root of the minimal polynomial of a Good `z` over `k` has norm `≤ ρ^H`. -/
theorem norm_root_le (h : GoodC H z) {ρ' : Ω F} (hρ : ρ' ∈ (minpoly (k F) z).aroots (Ω F)) :
    ‖ρ'‖ ≤ rho F ^ (H : ℤ) := by
  have hroot : Polynomial.aeval ρ' (minpoly (k F) (⟨z, mem_Ealg h.1⟩ : Ealg F)) = 0 := by
    rw [IntermediateField.minpoly_eq]
    exact (mem_aroots.mp hρ).2
  obtain ⟨σ, hσ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun x => ⟨(Algebra.IsIntegral.isIntegral x), IsAlgClosed.splits _⟩) hroot
  rw [← hσ]
  exact h.2 σ

/-- **A4 for GoodC scalars.** A nonzero Good `z` of degree `d` over `k` has
`1 ≤ (ρ^H)^{d-1} ‖z‖`. -/
theorem one_le_pow_mul_norm (h : GoodC H z) (hz : z ≠ 0) :
    1 ≤ (rho F ^ (H : ℤ)) ^ ((minpoly (k F) z).natDegree - 1) * ‖z‖ :=
  Carlitz.one_le_pow_mul_norm z hz h.1 fun _ hρ => h.norm_root_le hρ

end GoodC

/-- **Good scalars of a field `L`**: `z ∈ L`, integral over `A`, all `k`-conjugates `≤ ρ^H`. -/
def Good (L : IntermediateField (k F) (Ω F)) (H : ℕ) (z : Ω F) : Prop := z ∈ L ∧ GoodC H z

namespace Good

variable {L : IntermediateField (k F) (Ω F)} {H H' : ℕ} {z z' : Ω F}

theorem isIntegral (h : Good L H z) : IsIntegral (A F) z := h.2.1

theorem norm_le (h : Good L H z) : ‖z‖ ≤ rho F ^ (H : ℤ) := h.2.norm_le

theorem mono (h : Good L H z) (hH : H ≤ H') : Good L H' z := ⟨h.1, h.2.mono hH⟩

theorem zero (H : ℕ) : Good L H (0 : Ω F) := ⟨L.zero_mem, GoodC.zero H⟩

theorem algebraMap_A {a : A F} (ha : a.natDegree ≤ H) : Good L H (algebraMap (A F) (Ω F) a) :=
  ⟨L.algebraMap_mem (algebraMap (A F) (k F) a), GoodC.algebraMap_A ha⟩

theorem one (H : ℕ) : Good L H (1 : Ω F) := ⟨L.one_mem, GoodC.one H⟩

theorem add (h : Good L H z) (h' : Good L H z') : Good L H (z + z') :=
  ⟨L.add_mem h.1 h'.1, h.2.add h'.2⟩

theorem neg (h : Good L H z) : Good L H (-z) := ⟨L.neg_mem h.1, h.2.neg⟩

theorem sub (h : Good L H z) (h' : Good L H z') : Good L H (z - z') :=
  ⟨L.sub_mem h.1 h'.1, h.2.sub h'.2⟩

theorem mul (h : Good L H z) (h' : Good L H' z') : Good L (H + H') (z * z') :=
  ⟨L.mul_mem h.1 h'.1, h.2.mul h'.2⟩

theorem pow (h : Good L H z) (m : ℕ) : Good L (m * H) (z ^ m) := ⟨pow_mem h.1 m, h.2.pow m⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Ω F} (h : ∀ i ∈ s, Good L H (f i)) :
    Good L H (∑ i ∈ s, f i) :=
  ⟨L.sum_mem fun i hi => (h i hi).1, GoodC.sum s fun i hi => (h i hi).2⟩

theorem prod {ι : Type*} (s : Finset ι) {f : ι → Ω F} {Hf : ι → ℕ}
    (h : ∀ i ∈ s, Good L (Hf i) (f i)) : Good L (∑ i ∈ s, Hf i) (∏ i ∈ s, f i) :=
  ⟨L.prod_mem fun i hi => (h i hi).1, GoodC.prod s fun i hi => (h i hi).2⟩

/-- The degree over `k` of an element of a finite `L` is at most `[L: k]`. -/
theorem natDegree_minpoly_le [FiniteDimensional (k F) L] (h : Good L H z) :
    (minpoly (k F) z).natDegree ≤ Module.finrank (k F) L := by
  have := minpoly.natDegree_le (A := k F) (⟨z, h.1⟩ : L)
  rwa [IntermediateField.minpoly_eq] at this

/-- **A4 for Good scalars.** -/
theorem one_le_pow_mul_norm (h : Good L H z) (hz : z ≠ 0) :
    1 ≤ (rho F ^ (H : ℤ)) ^ ((minpoly (k F) z).natDegree - 1) * ‖z‖ :=
  h.2.one_le_pow_mul_norm hz

end Good

/-- `θ` in `Ω`. -/
def thetaΩ : Ω F := algebraMap (A F) (Ω F) X

variable [Fintype F]

/-- The twisted evaluation `Φ(θ^{q^r})` of `Φ ∈ Ω[U]` (coefficients untwisted). -/
def twEvalΩ (r : ℕ) (Φ : Polynomial (Ω F)) : Ω F := Φ.eval (thetaΩ ^ (q F ^ r))

theorem algebraMap_twEval (r : ℕ) (Φ : Polynomial (A F)) :
    algebraMap (A F) (Ω F) (twEval r Φ) = twEvalΩ r (Φ.map (algebraMap (A F) (Ω F))) := by
  rw [twEval, twEvalΩ, eval_map, thetaΩ, ← map_pow]
  exact (eval₂_at_apply _ _).symm

/-- **`TwFracΩ`.** `v r = Φ(θ^{q^r}) / b`, `Φ ∈ Ω[U]` with Good coefficients. -/
def TwFracΩ (L : IntermediateField (k F) (Ω F)) (T H : ℕ) (v : ℕ → Ω F) : Prop :=
  ∃ (Φ : Polynomial (Ω F)) (b : A F), b ≠ 0 ∧ b.natDegree ≤ H ∧ Φ.natDegree ≤ T ∧
    (∀ i, Good L H (Φ.coeff i)) ∧ ∀ r, v r = twEvalΩ r Φ / algebraMap (A F) (Ω F) b

namespace TwFracΩ

variable {L : IntermediateField (k F) (Ω F)} {T T' H H' : ℕ} {v v' : ℕ → Ω F}

theorem mono (h : TwFracΩ L T H v) (hT : T ≤ T') (hH : H ≤ H') : TwFracΩ L T' H' v := by
  obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hv⟩ := h
  exact ⟨Φ, b, hb, hbd.trans hH, hΦd.trans hT, fun i => (hΦc i).mono hH, hv⟩

theorem zero (T H : ℕ) : TwFracΩ (F := F) (L := L) T H (fun _ => 0) :=
  ⟨0, 1, one_ne_zero, by simp, by simp, fun i => by simpa using Good.zero (F := F) H,
    fun _ => by simp [twEvalΩ]⟩

/-- The `α = 1` twisted fractions are `Ω`-twisted fractions. -/
theorem ofTwFrac {u : ℕ → KInf F} (h : TwFrac T H u) :
    TwFracΩ L T H (fun r => algebraMap (KInf F) (Ω F) (u r)) := by
  obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hv⟩ := h
  refine ⟨Φ.map (algebraMap (A F) (Ω F)), b, hb, hbd, (natDegree_map_le).trans hΦd,
    fun i => ?_, fun r => ?_⟩
  · rw [coeff_map]; exact Good.algebraMap_A (hΦc i)
  · show algebraMap (KInf F) (Ω F) (u r) = _
    rw [hv, map_div₀, ← algebraMap_twEval, algebraMap_AΩ, algebraMap_AΩ]

theorem add (h : TwFracΩ L T H v) (h' : TwFracΩ L T' H' v') :
    TwFracΩ L (max T T') (H + H') (fun r => v r + v' r) := by
  obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hv⟩ := h
  obtain ⟨Ψ, c, hc, hcd, hΨd, hΨc, hw⟩ := h'
  set ι := algebraMap (A F) (Ω F)
  refine ⟨C (ι c) * Φ + C (ι b) * Ψ, b * c, mul_ne_zero hb hc, (natDegree_mul_le).trans (by omega),
    (natDegree_add_le _ _).trans (max_le_max ((natDegree_C_mul_le _ _).trans hΦd)
      ((natDegree_C_mul_le _ _).trans hΨd)), fun i => ?_, fun r => ?_⟩
  · rw [coeff_add, coeff_C_mul, coeff_C_mul]
    refine Good.add ?_ ?_
    · rw [add_comm H H']
      exact ((Good.algebraMap_A hcd).mul (hΦc i)).mono (by omega)
    · exact (Good.algebraMap_A hbd).mul (hΨc i)
  · have hb' : ι b ≠ 0 := algebraMap_AΩ_ne_zero hb
    have hc' : ι c ≠ 0 := algebraMap_AΩ_ne_zero hc
    show v r + v' r = _
    rw [hv, hw]
    simp only [twEvalΩ, eval_add, eval_mul, eval_C, map_mul]
    field_simp
    exact (mul_div_cancel_left₀ _ (mul_ne_zero hb' hc')).symm

theorem mul (h : TwFracΩ L T H v) (h' : TwFracΩ L T' H' v') :
    TwFracΩ L (T + T') (H + H') (fun r => v r * v' r) := by
  obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hv⟩ := h
  obtain ⟨Ψ, c, hc, hcd, hΨd, hΨc, hw⟩ := h'
  refine ⟨Φ * Ψ, b * c, mul_ne_zero hb hc, (natDegree_mul_le).trans (by omega),
    (natDegree_mul_le).trans (by omega), fun i => ?_, fun r => ?_⟩
  · rw [coeff_mul]
    exact Good.sum _ fun x _ => (hΦc x.1).mul (hΨc x.2)
  · show v r * v' r = _
    rw [hv, hw]
    simp only [twEvalΩ, eval_mul, map_mul]
    rw [div_mul_div_comm]

/-- Multiplication by an `r`-independent Good scalar. -/
theorem smul_good {s : Ω F} {E : ℕ} (hs : Good L E s) (h : TwFracΩ L T H v) :
    TwFracΩ L T (E + H) (fun r => s * v r) := by
  obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hv⟩ := h
  refine ⟨C s * Φ, b, hb, hbd.trans (by omega), (natDegree_C_mul_le _ _).trans hΦd,
    fun i => ?_, fun r => ?_⟩
  · rw [coeff_C_mul]; exact hs.mul (hΦc i)
  · show s * v r = _
    rw [hv]
    simp only [twEvalΩ, eval_mul, eval_C]
    rw [mul_div_assoc]

theorem sum {ι : Type*} (s : Finset ι) {T H : ℕ} {v : ι → ℕ → Ω F}
    (hv : ∀ i ∈ s, TwFracΩ L T H (v i)) :
    TwFracΩ L T (s.card * H) (fun r => ∑ i ∈ s, v i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TwFracΩ.zero (F := F) (L := L) T 0
  | insert a s ha ih =>
    have h := (hv a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    exact h.mono (by simp) (by ring_nf; omega)

end TwFracΩ

end

end Carlitz
