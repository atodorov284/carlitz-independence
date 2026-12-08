module

public import CarlitzIndependence.Algebraic.A11Integral
public import CarlitzIndependence.Algebraic.AlgTheorem11Bar

@[expose] public section

/-! # Theorem 1 over `k̄` for kernels in `k̄(T)`

`algebraicIndependent_kbar_iffΩ`: for `α_i ∈ k̄`, `N_i ∈ k̄[T]` and `Q ∈ A[T]` with
`Q(T_h) ≠ 0` for `h ≥ h₀`, the values `∑_{h ≥ h₀} α_i^{q^h} N_i(T_h)/(Q(T_h) D_h)`
(`algValueΩ`, `hasSum_algValueΩ`) are algebraically independent over `k̄` iff the kernel sequences
`α_i^{q^h} K_r(T_h) N_i^{(r)}(T_h)/Q^{(r)}(T_h)` satisfy condition (2) over `k̄` (`KIndepBarΩ`).
Every `R_i ∈ k̄(T)` with poles off `{T_h}` is `N_i/Q` with a common `Q ∈ A[T]`
(`exists_A_multiple`).

* (2) ⇒ (1): clear denominators (`a ∈ A` with `a α_i`, `a c_{ij}`, `a P_m` integral, `Q ↦ Q · a(T) · a`)
  and apply `eq_zero_of_relation_kbar_int`.
* (1) ⇒ (2): split `x_i = ∑_j c_{ij} y_{ij}` with `A`-kernels `T^j`; the summation argument
  (`isAlgebraic_sum_of_kernel_rel_bar`) makes `∑ d_{i,r} x_i^{q^r}` algebraic, which contradicts
  independence unless `d = 0` (`eq_zero_of_isAlgebraic_frobSum`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ


/-- If `x` is algebraically independent over `k̄` and `∑_{(i,r) ∈ s} c_{i,r} x_i^{q^r}` is algebraic
(with algebraic `c`), then `c = 0` on `s`. -/
theorem eq_zero_of_isAlgebraic_frobSum {t : ℕ} (x : Fin t → Ω F)
    (hind : AlgebraicIndependent (kbarΩ F) x) (s : Finset (Fin t × ℕ)) (c : Fin t × ℕ → Ω F)
    (hc : ∀ y, IsAlgebraic (k F) (c y))
    (hz : IsAlgebraic (k F) (∑ y ∈ s, c y * x y.1 ^ (q F ^ y.2))) : ∀ y ∈ s, c y = 0 := by
  classical
  intro x0 hx0
  by_contra hc0
  set z := ∑ y ∈ s, c y * x y.1 ^ (q F ^ y.2)
  let cK : Fin t × ℕ → kbarΩ F := fun y => ⟨c y, mem_algebraicClosure_iff.mpr (hc y)⟩
  let zK : kbarΩ F := ⟨z, mem_algebraicClosure_iff.mpr hz⟩
  let P : MvPolynomial (Fin t) (kbarΩ F) :=
    ∑ y ∈ s, MvPolynomial.C (cK y) * MvPolynomial.X y.1 ^ (q F ^ y.2) - MvPolynomial.C zK
  have hP : MvPolynomial.aeval x P = 0 := by
    simp only [P, map_sub, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      map_pow, sub_eq_zero]
    rfl
  have hq : 1 < q F := Fintype.one_lt_card
  have hcoef : P.coeff (Finsupp.single x0.1 (q F ^ x0.2)) = cK x0 := by
    have hne : (Finsupp.single x0.1 (q F ^ x0.2) : Fin t →₀ ℕ) ≠ 0 := by
      rw [Ne, Finsupp.single_eq_zero]; exact (pow_pos (by omega) _).ne'
    simp only [P, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X_pow, MvPolynomial.coeff_C, hne.symm, ite_false, sub_zero]
    rw [Finset.sum_eq_single x0]
    · simp
    · intro y _ hy
      split_ifs with h
      swap
      · rw [mul_zero]
      exfalso
      apply hy
      have h1 := Finsupp.single_eq_single_iff _ _ _ _ |>.mp h
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 (Nat.pow_right_injective hq h2)
      · exact absurd h1 (pow_pos (by omega) _).ne'
    · intro h; exact absurd hx0 h
  have hP0 : P ≠ 0 := fun h => by
    have := hcoef
    rw [h] at this
    have h2 : cK x0 = 0 := by rw [← this]; simp
    exact hc0 (congrArg Subtype.val h2)
  exact hP0 (hind (by rw [hP, map_zero]))

/-- **The summation argument of for kernels in `k̄[T]`**: an eventual `k̄`-relation among
the kernel sequences makes `∑ d_{i,r} x_i^{q^r}` algebraic over `k`. -/
theorem isAlgebraic_sum_of_kernel_relΩ {t : ℕ} (N : Fin t → Polynomial (Ω F))
    (hN : ∀ i j, IsAlgebraic (k F) ((N i).coeff j)) (Q : Polynomial (A F)) (h₀ : ℕ)
    (α : Fin t → Ω F) (hα : ∀ i, IsAlgebraic (k F) (α i)) (s : Finset (Fin t × ℕ))
    (d : Fin t × ℕ → Ω F) (hd : ∀ x, IsAlgebraic (k F) (d x))
    (hrel : ∀ᶠ h in atTop, ∑ x ∈ s, d x * kernelSeqΩ (α x.1) (N x.1) Q x.2 h = 0) :
    IsAlgebraic (k F) (∑ x ∈ s, d x * algValueΩ (α x.1) (N x.1) Q h₀ ^ (q F ^ x.2)) := by
  classical
  set J := Finset.univ.sup (fun i => (N i).natDegree) + 1
  have hJ : ∀ i, (N i).natDegree < J := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (N i).natDegree) (Finset.mem_univ i))
  set c : Fin t → Fin J → Ω F := fun i j => (N i).coeff j
  set y : Fin t → Fin J → Ω F := fun i j => algValue (α i) (X ^ (j : ℕ)) Q h₀
  have hx : ∀ i, algValueΩ (α i) (N i) Q h₀ = ∑ j : Fin J, c i j * y i j := fun i => by
    rw [algValueΩ_eq_sum _ _ _ _ (hJ i), Finset.sum_range]
  have hks : ∀ i r h, kernelSeqΩ (α i) (N i) Q r h = α i ^ (q F ^ h) * ∑ j : Fin J,
      c i j ^ (q F ^ r) * algebraMap (KInf F) (Ω F) (kernelSequence (X ^ (j : ℕ)) Q r h) :=
    fun i r h => by rw [kernelSeqΩ_eq_sum _ _ _ _ _ (hJ i), Finset.sum_range]
  set e : Fin t × Fin J ≃ Fin (t * J) := finProdFinEquiv
  let φ : (Fin t × ℕ) × Fin J → Fin (t * J) × ℕ := fun z => (e (z.1.1, z.2), z.1.2)
  have hφ : Function.Injective φ := by
    rintro ⟨⟨i, r⟩, j⟩ ⟨⟨i', r'⟩, j'⟩ h
    simp only [φ, Prod.mk.injEq] at h
    have h1 := e.injective h.1
    simp only [Prod.mk.injEq] at h1
    rw [h1.1, h1.2, h.2]
  let s' := (s ×ˢ Finset.univ).image φ
  let N' : Fin (t * J) → Polynomial (A F) := fun z => X ^ ((e.symm z).2 : ℕ)
  let α' : Fin (t * J) → Ω F := fun z => α (e.symm z).1
  let d' : Fin (t * J) × ℕ → Ω F := fun z =>
    d ((e.symm z.1).1, z.2) * c (e.symm z.1).1 (e.symm z.1).2 ^ (q F ^ z.2)
  have hd' : ∀ z, IsAlgebraic (k F) (d' z) := fun z =>
    (hd ((e.symm z.1).1, z.2)).mul ((hN (e.symm z.1).1 (e.symm z.1).2).pow _)
  have hφd : ∀ z, d' (φ z) = d z.1 * c z.1.1 z.2 ^ (q F ^ z.1.2) := fun z => by
    simp [d', φ]
  have hrel' : ∀ᶠ h in atTop, ∑ z ∈ s', d' z * (α' z.1 ^ (q F ^ h) *
      algebraMap (KInf F) (Ω F) (kernelSequence (N' z.1) Q z.2 h)) = 0 := by
    filter_upwards [hrel] with h hh
    rw [Finset.sum_image (fun a _ b _ hab => hφ hab), Finset.sum_product, ← hh]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hks, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hφd]
    simp only [φ, α', N', Equiv.symm_apply_apply]
    ring
  have hz := isAlgebraic_sum_of_kernel_rel_bar N' Q h₀ α' (fun z => hα _) s' d' hd' hrel'
  have hzeq : ∑ z ∈ s', d' z * algValue (α' z.1) (N' z.1) Q h₀ ^ (q F ^ z.2) =
      ∑ x ∈ s, d x * algValueΩ (α x.1) (N x.1) Q h₀ ^ (q F ^ x.2) := by
    rw [Finset.sum_image (fun a _ b _ hab => hφ hab), Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hx, ← omegaFrobenius_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hφd, omegaFrobenius_apply, mul_pow]
    simp only [φ, α', N', y, Equiv.symm_apply_apply]
    ring
  rw [hzeq] at hz
  exact hz

/-- **Theorem 1 over `k̄` for kernels `N_i/Q ∈ k̄(T)`.** -/
theorem algebraicIndependent_kbar_iffΩ {t : ℕ} (N : Fin t → Polynomial (Ω F))
    (hN : ∀ i j, IsAlgebraic (k F) ((N i).coeff j)) (Q : Polynomial (A F)) (h₀ : ℕ)
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (α : Fin t → Ω F) (hα : ∀ i, IsAlgebraic (k F) (α i)) :
    AlgebraicIndependent (kbarΩ F) (fun i => algValueΩ (α i) (N i) Q h₀) ↔
      KIndepBarΩ F N Q α := by
  classical
  set J := Finset.univ.sup (fun i => (N i).natDegree) + 1
  have hJ : ∀ i, (N i).natDegree < J := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (N i).natDegree) (Finset.mem_univ i))
  set c : Fin t → Fin J → Ω F := fun i j => (N i).coeff j
  set y : Fin t → Fin J → Ω F := fun i j => algValue (α i) (X ^ (j : ℕ)) Q h₀
  have hx : ∀ i, algValueΩ (α i) (N i) Q h₀ = ∑ j : Fin J, c i j * y i j := fun i => by
    rw [algValueΩ_eq_sum _ _ _ _ (hJ i), Finset.sum_range]
  have hks : ∀ i r h, kernelSeqΩ (α i) (N i) Q r h = α i ^ (q F ^ h) * ∑ j : Fin J,
      c i j ^ (q F ^ r) * algebraMap (KInf F) (Ω F) (kernelSequence (X ^ (j : ℕ)) Q r h) :=
    fun i r h => by rw [kernelSeqΩ_eq_sum _ _ _ _ _ (hJ i), Finset.sum_range]
  constructor
  · -- (1) ⇒ (2)
    intro hind s d hd hrel
    exact eq_zero_of_isAlgebraic_frobSum _ hind s d hd
      (isAlgebraic_sum_of_kernel_relΩ N hN Q h₀ α hα s d hd hrel)
  · -- (2) ⇒ (1)
    intro hK
    rw [algebraicIndependent_iff]
    intro P hP
    set P' : MvPolynomial (Fin t) (Ω F) := MvPolynomial.map (kbarΩ F).val.toRingHom P
    have hP'alg : ∀ m, IsAlgebraic (k F) (P'.coeff m) := fun m => by
      rw [MvPolynomial.coeff_map]
      exact mem_algebraicClosure_iff.mp (P.coeff m).2
    -- a common denominator
    obtain ⟨a, ha, haint⟩ := exists_common_integral_multiple (F := F)
      (Finset.univ.image α ∪ Finset.univ.image (fun z : Fin t × Fin J => c z.1 z.2) ∪
        P'.support.image P'.coeff) (by
        intro z hz
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
        rcases hz with (⟨i, rfl⟩ | ⟨w, rfl⟩) | ⟨m, -, rfl⟩
        · exact hα i
        · exact hN _ _
        · exact hP'alg m)
    set ι := algebraMap (A F) (Ω F)
    have hαi : ∀ i, IsIntegral (A F) (ι a * α i) := fun i => haint _ (by simp)
    have hci : ∀ i j, IsIntegral (A F) (ι a * c i j) := fun i j => haint _ (by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨(i, j), rfl⟩))
    set Q₁ := Q * aT a * Polynomial.C a
    have hQ₁ : ∀ h ≥ h₀, Q₁.eval (Tpow F h) ≠ 0 := fun h hh => by
      rw [eval_mul, eval_mul, eval_aT_Tpow, eval_C]
      exact mul_ne_zero (mul_ne_zero (hQ h hh) (pow_ne_zero _ ha)) ha
    have hval : ∀ i j, c i j * y i j =
        (ι a * c i j) * algValue (ι a * α i) (X ^ (j : ℕ)) Q₁ h₀ := fun i j => by
      have h1 := algValue_scale (α i) (X ^ (j : ℕ)) Q ha h₀
      have h2 := algValue_mul_C (ι a * α i) (X ^ (j : ℕ)) (Q * aT a) ha h₀
      simp only [y]
      rw [h1, ← h2]
      ring
    -- the relation with integral coefficients
    set P'' : MvPolynomial (Fin t) (Ω F) := MvPolynomial.C (ι a) * P'
    have hP''int : ∀ m, IsIntegral (A F) (P''.coeff m) := fun m => by
      rw [MvPolynomial.coeff_C_mul]
      by_cases hm : m ∈ P'.support
      · exact haint _ (by
          simp only [Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨m, hm, rfl⟩)
      · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]; exact isIntegral_zero
    have hP'' : MvPolynomial.eval (fun i => ∑ j : Fin J,
        (ι a * c i j) * algValue (ι a * α i) (X ^ (j : ℕ)) Q₁ h₀) P'' = 0 := by
      have hxx : (fun i => ∑ j : Fin J, (ι a * c i j) * algValue (ι a * α i) (X ^ (j : ℕ)) Q₁ h₀) =
          fun i => algValueΩ (α i) (N i) Q h₀ := funext fun i => by
        rw [hx]; exact (Finset.sum_congr rfl fun j _ => hval i j).symm
      rw [hxx, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_map]
      have : MvPolynomial.eval₂ (kbarΩ F).val.toRingHom (fun i => algValueΩ (α i) (N i) Q h₀) P =
          MvPolynomial.aeval (fun i => algValueΩ (α i) (N i) Q h₀) P := rfl
      rw [this, hP, mul_zero]
    have hcond : ∀ (s : Finset (Fin t × ℕ)) (d : Fin t × ℕ → Ω F), (∀ x, IsAlgebraic (k F) (d x)) →
        (∀ᶠ h in atTop, ∑ x ∈ s, d x * ((ι a * α x.1) ^ (q F ^ h) * ∑ j : Fin J,
          (ι a * c x.1 j) ^ (q F ^ x.2) *
            algebraMap (KInf F) (Ω F) (kernelSequence (X ^ (j : ℕ)) Q₁ x.2 h)) = 0) →
          ∀ x ∈ s, d x = 0 := by
      intro s d hd hrel
      refine hK s d hd ?_
      filter_upwards [hrel] with h hh
      rw [← hh]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hks]
      refine congrArg (d x * ·) ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := kernelSequence_mul_C (X ^ (j : ℕ)) (Q * aT a) ha x.2 h
      have h2 := kernelSequence_scale (α x.1) (X ^ (j : ℕ)) Q ha x.2 h
      rw [← h1, map_mul, map_pow, algebraMap_polynomialMap] at h2
      linear_combination (-(c x.1 j ^ (q F ^ x.2))) * h2
    have h0 := eq_zero_of_relation_kbar_int (fun i j => ι a * c i j) Q₁ h₀ hQ₁
      (fun i => ι a * α i) hαi hci hcond P'' hP''int hP''
    have hι0 : ι a ≠ 0 := algebraMap_AΩ_ne_zero ha
    have hP'0 : P' = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd (MvPolynomial.C_eq_zero.mp h) hι0
      · exact h
    exact MvPolynomial.map_injective _ (kbarΩ F).val.injective (by rw [map_zero]; exact hP'0)

end

end Carlitz
