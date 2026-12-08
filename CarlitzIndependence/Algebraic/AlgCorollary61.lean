module

public import CarlitzIndependence.Algebraic.AlgForward

@[expose] public section

/-! # Corollary 7 at algebraic arguments: the transcendence-degree formula

Values `x_i = S_{α_i}(N_i/Q)` (summed from `h₀`), `α_i` algebraic over `k`. For `I ⊆ {1..t}`,
`KIndep N Q α I` says that the kernel sequences `α_i^{q^h} K_r(T_h) R_i^{(r)}(T_h)`, `i ∈ I`,
`r ≥ 0`, satisfy no eventual nontrivial `A`-linear relation (condition (2) for the subfamily).

* `algebraicIndependent_of_kIndep` (Theorems 1.1 and 1.2): if `KIndep I`, then `π̃` (via `H`)
  and the `x_i`, `i ∈ I`, are algebraically independent over `k`.
* `isAlgebraic_of_not_kIndep_insert` (the summation argument): if `KIndep I` but not
  `KIndep (I ∪ {j})`, then `x_j` is algebraic over `k(x_i: i ∈ I)`.

Hence a kernel-independent `I` of maximal size `d` gives a transcendence basis `{x_i: i ∈ I}`
of `k(x_1, …, x_t)` (and with `π̃` of `k(π̃, x_1, …, x_t)`): `trdeg = d` and `d + 1`.
-/

namespace Carlitz

open Polynomial Filter

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ


/-! ### Scaling the arguments by `a ∈ A` -/

theorem seriesTerm_scale (α : Ω F) (N Q : Polynomial (A F)) {a : A F} (ha : a ≠ 0) (h : ℕ) :
    seriesTerm α N Q h = seriesTerm (algebraMap (A F) (Ω F) a * α) N (Q * aT a) h := by
  have hah : polynomialMap (a ^ (q F ^ h)) ≠ 0 := polynomialMap_ne_zero (pow_ne_zero _ ha)
  rw [seriesTerm, seriesTerm, kernelTerm, kernelTerm, eval_mul, eval_aT_Tpow, mul_pow,
    algebraMap_AΩ, ← map_pow, ← map_pow (polynomialMap (F := F))]
  rw [mul_assoc, mul_left_comm]
  congr 1
  rw [← map_mul (algebraMap (KInf F) (Ω F)), map_mul (polynomialMap (F := F))]
  exact congrArg (algebraMap (KInf F) (Ω F)) (div_eq_mul_div_mul_cancel _ _ _ _ hah)

theorem algValue_scale (α : Ω F) (N Q : Polynomial (A F)) {a : A F} (ha : a ≠ 0) (h₀ : ℕ) :
    algValue α N Q h₀ = algValue (algebraMap (A F) (Ω F) a * α) N (Q * aT a) h₀ := by
  have h1 := hasSum_algValue α N Q h₀
  have h2 := hasSum_algValue (algebraMap (A F) (Ω F) a * α) N (Q * aT a) h₀
  simp only [← seriesTerm_scale α N Q ha] at h2
  exact h1.unique h2

theorem kernelSequence_scale (α : Ω F) (N Q : Polynomial (A F)) {a : A F} (ha : a ≠ 0)
    (r h : ℕ) :
    (algebraMap (A F) (Ω F) a * α) ^ (q F ^ h) *
        algebraMap (KInf F) (Ω F) (kernelSequence N (Q * aT a) r h) =
      α ^ (q F ^ h) * algebraMap (KInf F) (Ω F) (kernelSequence N Q r h) := by
  have hah : polynomialMap (a ^ (q F ^ h)) ≠ 0 := polynomialMap_ne_zero (pow_ne_zero _ ha)
  rw [kernelSequence, kernelSequence, twist_mul', twist_aT, eval_mul, eval_aT_Tpow, mul_pow,
    algebraMap_AΩ, ← map_pow, ← map_pow (polynomialMap (F := F))]
  rw [mul_assoc, mul_left_comm]
  congr 1
  rw [← map_mul (algebraMap (KInf F) (Ω F)), map_mul (polynomialMap (F := F))]
  refine congrArg (algebraMap (KInf F) (Ω F)) ?_
  rw [mul_div_assoc', mul_comm _ (polynomialMap (a ^ q F ^ h)),
    mul_div_mul_left _ _ hah]

/-! ### Kernel independence of a subfamily -/

variable (F) in
/-- Condition (2) of Theorem 1 for the subfamily indexed by `I`. -/
def KIndep {t : ℕ} (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F)) (α : Fin t → Ω F)
    (I : Finset (Fin t)) : Prop :=
  ∀ (s : Finset (Fin t × ℕ)) (d : Fin t × ℕ → A F), (∀ x ∈ s, x.1 ∈ I) →
    (∀ᶠ h in atTop, ∑ x ∈ s, algebraMap (A F) (Ω F) (d x) *
      (α x.1 ^ (q F ^ h) * algebraMap (KInf F) (Ω F) (kernelSequence (N x.1) Q x.2 h)) = 0) →
      ∀ x ∈ s, d x = 0

/-- **Theorems 1.1 and 1.2 for a kernel-independent subfamily.** -/
theorem algebraicIndependent_of_kIndep {t : ℕ} (N : Fin t → Polynomial (A F))
    (Q : Polynomial (A F)) (h₀ : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (α : Fin t → Ω F)
    (hα : ∀ i, IsIntegral (k F) (α i)) {I : Finset (Fin t)} (hI : KIndep F N Q α I) :
    AlgebraicIndependent (k F) (fun o : Option I =>
      o.elim (AlgKernelRel.ιK (H (F := F))) (fun i => algValue (α i) (N i) Q h₀)) := by
  classical
  set L := IntermediateField.adjoin (k F) (Set.range α)
  have hfin : FiniteDimensional (k F) L :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by
      obtain ⟨i, rfl⟩ := hx; exact hα i)
  obtain ⟨a, ha, haint⟩ := exists_common_integral_multiple (F := F)
    (Finset.univ.image α) (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact (hα i).isAlgebraic)
  set β : Fin t → Ω F := fun i => algebraMap (A F) (Ω F) a * α i
  have hβint : ∀ i, IsIntegral (A F) (β i) := fun i =>
    haint (α i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hβL : ∀ i, β i ∈ L := fun i =>
    L.mul_mem (L.algebraMap_mem (algebraMap (A F) (k F) a))
      (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  choose c hc using fun i => exists_good (L := L) (hβint i) (hβL i)
  set cα := Finset.univ.sup c
  have hgood : ∀ i, Good L cα (β i) := fun i =>
    (hc i).mono (Finset.le_sup (f := c) (Finset.mem_univ i))
  -- the subfamily, indexed by `Fin m`
  set m := I.card
  let e : Fin m ≃ I := I.equivFin.symm
  set Q' := Q * aT a
  have hQ' : ∀ h ≥ h₀, Q'.eval (Tpow F h) ≠ 0 := fun h hh => by
    rw [eval_mul, eval_aT_Tpow]; exact mul_ne_zero (hQ h hh) (pow_ne_zero _ ha)
  set y : Fin m → Ω F := fun j => algValue (β (e j)) (N (e j)) Q' h₀
  -- condition (2) for the subfamily
  have hcond : Cond2Ω F (fun j => N (e j)) Q' (fun j => β (e j)) := by
    intro s d hrel x hx
    let φ : Fin m × ℕ → Fin t × ℕ := fun z => ((e z.1 : Fin t), z.2)
    have hφ : Set.InjOn φ s := by
      intro z _ z' _ hzz
      simp only [φ, Prod.mk.injEq] at hzz
      exact Prod.ext (e.injective (Subtype.ext hzz.1)) hzz.2
    let d' : Fin t × ℕ → A F := fun z => if hz : z.1 ∈ I then d (e.symm ⟨z.1, hz⟩, z.2) else 0
    have hd' : ∀ z, d' (φ z) = d z := fun z => by
      simp [d', φ]
    have := hI (s.image φ) d' (fun z hz => by
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hz; exact (e w.1).2)
      (by
        filter_upwards [hrel] with h hh
        rw [Finset.sum_image hφ, ← hh]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hd' z, ← kernelSequence_scale _ _ _ ha])
      (φ x) (Finset.mem_image_of_mem _ hx)
    rwa [hd'] at this
  have hx : ∀ P₀ : MvPolynomial (Fin m) (A F),
      MvPolynomial.eval₂ (algebraMap (A F) (Ω F)) y P₀ = 0 → P₀ = 0 := fun P₀ hP₀ =>
    eq_zero_of_relation_T11Ω (fun j => N (e j)) Q' h₀ hQ' (fun j => β (e j)) L cα
      (fun j => hgood _) hcond P₀ hP₀
  have hnoRel : ∀ P : Polynomial (MvPolynomial (Fin m) (A F)),
      P.eval₂ (MvPolynomial.eval₂Hom (algebraMap (A F) (Ω F)) y)
        (AlgKernelRel.ιK (H (F := F))) = 0 → P = 0 := fun P hP =>
    eq_zero_of_relation_T12Ω (fun j => N (e j)) Q' h₀ hQ' (fun j => β (e j)) L cα
      (fun j => hgood _) hx (eval₂_H_ne_zero (F := F)) P hP
  have hy := algebraicIndependent_option_of_noRelΩ y _ hnoRel
  have := hy.comp (Equiv.optionCongr e.symm) (Equiv.injective _)
  convert this using 1
  funext o
  rcases o with _ | i
  · rfl
  · simp only [Function.comp_apply, Equiv.optionCongr_apply, Option.map_some, Option.elim,
      Equiv.apply_symm_apply, y, β, Q']
    exact algValue_scale _ _ _ ha _

/-- **The summation argument of**: if `I` is kernel-independent but `I ∪ {j}` is not,
then `x_j` is algebraic over `k(x_i: i ∈ I)`. -/
theorem isAlgebraic_of_not_kIndep_insert {t : ℕ} (N : Fin t → Polynomial (A F))
    (Q : Polynomial (A F)) (h₀ : ℕ) (α : Fin t → Ω F) (hα : ∀ i, IsAlgebraic (k F) (α i))
    {I : Finset (Fin t)} (hI : KIndep F N Q α I) {j : Fin t}
    (hdep : ¬ KIndep F N Q α (insert j I)) :
    IsAlgebraic (IntermediateField.adjoin (k F)
        ((fun i => algValue (α i) (N i) Q h₀) '' (I : Set (Fin t))))
      (algValue (α j) (N j) Q h₀) := by
  classical
  set x : Fin t → Ω F := fun i => algValue (α i) (N i) Q h₀
  set K0 := IntermediateField.adjoin (k F) (x '' (I : Set (Fin t)))
  simp only [KIndep, not_forall] at hdep
  obtain ⟨s, d, hsI, hrel, y0, hy0s, hy0⟩ := hdep
  -- the relation involves `j`
  have hj0 : ∃ y ∈ s, y.1 = j ∧ d y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hs' := hI (s.filter (·.1 ≠ j)) d
      (fun y hy => by
        have := hsI y (Finset.mem_filter.mp hy).1
        rcases Finset.mem_insert.mp this with h | h
        · exact absurd h (Finset.mem_filter.mp hy).2
        · exact h)
      (by
        filter_upwards [hrel] with h hh
        rw [← hh, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y hy => ?_
        split_ifs with hyj
        · rfl
        · push Not at hyj; rw [hcon y hy hyj, map_zero, zero_mul])
    by_cases hy0j : y0.1 = j
    · exact hy0 (hcon y0 hy0s hy0j)
    · exact hy0 (hs' y0 (Finset.mem_filter.mpr ⟨hy0s, hy0j⟩))
  obtain ⟨y1, hy1s, hy1j, hy1⟩ := hj0
  -- the affine `q`-linear relation
  have hc := isAlgebraic_sum_of_kernel_rel N Q h₀ α hα s d hrel
  set c := ∑ y ∈ s, algebraMap (A F) (Ω F) (d y) * x y.1 ^ (q F ^ y.2)
  -- the polynomial `p(X) = ∑_{y.1 = j} d_y X^{q^{y.2}} + (terms in K0)`
  have hmemA : ∀ b : A F, algebraMap (A F) (Ω F) b ∈ K0 := fun b => by
    rw [IsScalarTower.algebraMap_apply (A F) (k F) (Ω F)]
    exact K0.algebraMap_mem _
  set sj := s.filter (·.1 = j)
  set so := s.filter (·.1 ≠ j)
  have hrest : ∑ y ∈ so, algebraMap (A F) (Ω F) (d y) * x y.1 ^ (q F ^ y.2) ∈ K0 := by
    refine sum_mem fun y hy => K0.mul_mem (hmemA _) (pow_mem ?_ _)
    have hyI : y.1 ∈ I := by
      have := hsI y (Finset.mem_filter.mp hy).1
      rcases Finset.mem_insert.mp this with h | h
      · exact absurd h (Finset.mem_filter.mp hy).2
      · exact h
    exact IntermediateField.subset_adjoin _ _ ⟨y.1, hyI, rfl⟩
  let p : Polynomial K0 :=
    ∑ y ∈ sj, C (⟨algebraMap (A F) (Ω F) (d y), hmemA _⟩ : K0) * X ^ (q F ^ y.2) +
      C (⟨_, hrest⟩ : K0)
  have hpx : aeval (x j) p = c := by
    simp only [p, map_add, map_sum, map_mul, aeval_C, aeval_X_pow,
      IntermediateField.algebraMap_apply]
    rw [show c = ∑ y ∈ sj, algebraMap (A F) (Ω F) (d y) * x y.1 ^ (q F ^ y.2) +
        ∑ y ∈ so, algebraMap (A F) (Ω F) (d y) * x y.1 ^ (q F ^ y.2) from
      (Finset.sum_filter_add_sum_filter_not s (·.1 = j) _).symm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y hy => ?_) rfl
    rw [(Finset.mem_filter.mp hy).2]
  -- `p` is nonconstant
  have hq1 : ∀ r, 1 ≤ q F ^ r := fun r => Nat.one_le_pow _ _ (by
    have : 1 < q F := Fintype.one_lt_card; omega)
  have hcoef : p.coeff (q F ^ y1.2) = ⟨algebraMap (A F) (Ω F) (d y1), hmemA _⟩ := by
    have hq : 1 < q F := Fintype.one_lt_card
    have hne0 : q F ^ y1.2 ≠ 0 := Nat.one_le_iff_ne_zero.mp (hq1 y1.2)
    simp only [p, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_C, hne0,
      ite_false, add_zero]
    rw [Finset.sum_eq_single y1]
    · simp
    · intro y hy hne
      have hr : q F ^ y1.2 ≠ q F ^ y.2 := fun hpow =>
        hne (Prod.ext ((Finset.mem_filter.mp hy).2.trans hy1j.symm)
          (Nat.pow_right_injective hq hpow).symm)
      simp [hr]
    · intro hn; exact absurd (Finset.mem_filter.mpr ⟨hy1s, hy1j⟩) hn
  have hpdeg : 1 ≤ p.natDegree := by
    refine le_trans (hq1 y1.2) (le_natDegree_of_ne_zero ?_)
    rw [hcoef]
    intro h0
    exact algebraMap_AΩ_ne_zero hy1 (by simpa using congrArg Subtype.val h0)
  -- `x_j` is a root of `minpoly(c) ∘ p`
  have hcK0 : IsIntegral K0 c := (hc.tower_top (L := K0)).isIntegral
  refine ⟨(minpoly K0 c).comp p, ?_, ?_⟩
  · intro h0
    have := congrArg natDegree h0
    rw [natDegree_comp, natDegree_zero] at this
    exact (Nat.mul_ne_zero (minpoly.natDegree_pos hcK0).ne' (by omega)) this
  · rw [aeval_comp, hpx, minpoly.aeval]

end

end Carlitz
