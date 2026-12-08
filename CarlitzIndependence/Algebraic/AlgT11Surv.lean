module

public import CarlitzIndependence.Algebraic.AlgSeparable
public import CarlitzIndependence.Kernels.T11Surv

@[expose] public section

/-! # The high-weight coefficient survives at algebraic arguments

With pure `p`-power monomials in the top translation coefficient `F_a` (`p = char F`),
`[S^{p^b q^g}] F_a(E_{0,n}(S)) = λ_n^{p^b} ∑_{i, ℓ<g} F_a[Y_i^{p^b q^ℓ}]
  (α_i^{q^{n+g}} K_ℓ(T_{n+g}) R_i^{(ℓ)}(T_{n+g}))^{p^b}` (`t11G_eq_kernelΩ`): every selected error
carries `(α_i^{q^{n+g-ℓ}})^{p^b q^ℓ} = (α_i^{q^{n+g}})^{p^b}`. Under condition (2) at algebraic
arguments (`hcond`), this is nonzero infinitely often (`frequently_t11G_ne_zeroΩ`): the
Frobenius decomposition of the coefficients and `eq_zero_of_sum_theta_mul_powΩ`, applicable since
`α_i^{q^h}` is separable over `K∞` for `h` large. This replaces `p^b`-th roots in `k`.
-/

namespace Carlitz

open Polynomial Filter

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] algebraAΩ algebraFΩ

instance charP_Ω : CharP (Ω F) (ringChar F) := by
  have : CharP F (ringChar F) := ringChar.charP F
  have := charP_KInf (F := F) (ringChar F)
  exact charP_of_injective_algebraMap (algebraMap (KInf F) (Ω F)).injective (ringChar F)


instance fact_ringChar_prime : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩

theorem twistCoeffΩ_zero (c : A F) :
    twistCoeffΩ 0 c = Polynomial.C (algebraMap (A F) (Ω F) c) := by
  rw [twistCoeffΩ, RingHom.comp_apply, twistCoeff_zero, coe_mapRingHom, map_C,
    algebraMap_polynomialMap]

namespace AlgKernelRel

variable (R : AlgKernelRel F) {D : ℕ}

/-- The algebraic kernel sequences `α_i^{q^h} K_ℓ(T_h) R_i^{(ℓ)}(T_h)`. -/
def kernelSeq (i : Fin R.t) (ℓ h : ℕ) : Ω F :=
  R.α i ^ (q F ^ h) * algebraMap (KInf F) (Ω F) (kernelSequence (R.N i) R.Q ℓ h)

/-- **(4.3), first equality.** -/
theorem t11G_of_shapeΩ (P₀ : MvPolynomial (Fin R.t) (A F)) (n g : ℕ) (a : R.LowMono D) (W : ℕ)
    (hshape : ∀ m ∈ (R.transCoeff P₀ fun i => (a.1 i : ℕ)).support,
      ∃ i k, m = Finsupp.single i (ringChar F ^ k)) :
    R.t11G P₀ n g 0 a W = ∑ m ∈ (R.transCoeff P₀ fun i => (a.1 i : ℕ)).support,
      algebraMap (A F) (Ω F) ((R.transCoeff P₀ fun i => (a.1 i : ℕ)).coeff m) *
        ∑ j ∈ Finset.Icc 1 g, if (∑ i, m i) * q F ^ j = W then
          ∏ i, (R.α i ^ (q F ^ (n + j)) *
            algebraMap (KInf F) (Ω F) (errCoef (R.N i) R.Q n 0 j)) ^ (m i) else 0 := by
  classical
  set p := ringChar F
  unfold t11G
  rw [MvPolynomial.eval₂_eq, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨i, k, rfl⟩ := hshape m hm
  have hpk : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  rw [Finsupp.support_single _ hpk, Finset.prod_singleton, Finsupp.single_eq_same,
    twistCoeffΩ_zero, coeff_C_mul, errPolyΩ, sum_pow_char_pow, finsetSum_coeff]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hsum : ∑ i', (Finsupp.single i (p ^ k) : Fin R.t →₀ ℕ) i' = p ^ k := by
    simp [Finsupp.single_apply]
  have hprod : ∏ i', (R.α i' ^ (q F ^ (n + j)) *
      algebraMap (KInf F) (Ω F) (errCoef (R.N i') R.Q n 0 j)) ^
        ((Finsupp.single i (p ^ k) : Fin R.t →₀ ℕ) i') =
      (R.α i ^ (q F ^ (n + j)) * algebraMap (KInf F) (Ω F) (errCoef (R.N i) R.Q n 0 j)) ^ (p ^ k) := by
    rw [Finset.prod_eq_single i]
    · rw [Finsupp.single_eq_same]
    · intro i' _ hi'
      rw [Finsupp.single_eq_of_ne hi', pow_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum, hprod, mul_pow, ← C_pow, ← pow_mul, coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2 <;> first
    | rfl
    | (exfalso; rw [mul_comm] at h1; exact h2 h1.symm)
    | (exfalso; rw [mul_comm] at h2; exact h1 h2.symm)

/-- **(4.3) in kernel form** at algebraic arguments. -/
theorem t11G_eq_kernelΩ (P₀ : MvPolynomial (Fin R.t) (A F)) (n g b : ℕ) (a : R.LowMono D)
    (hshape : ∀ m ∈ (R.transCoeff P₀ fun i => (a.1 i : ℕ)).support,
      ∃ i k, m = Finsupp.single i (ringChar F ^ k)) :
    R.t11G P₀ n g 0 a (ringChar F ^ b * q F ^ g) =
      algebraMap (KInf F) (Ω F)
        (polynomialMap (Carlitz.D (Fq := F) n) ^ (q F ^ g) /
          polynomialMap (Carlitz.D (Fq := F) (n + g))) ^ (ringChar F ^ b) *
        ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g,
          algebraMap (A F) (Ω F) ((R.transCoeff P₀ fun i => (a.1 i : ℕ)).coeff
            (Finsupp.single i (ringChar F ^ b * q F ^ ℓ))) *
          R.kernelSeq i ℓ (n + g) ^ (ringChar F ^ b) := by
  classical
  set p := ringChar F
  set Fa := R.transCoeff P₀ fun i => (a.1 i : ℕ)
  set lam : KInf F := polynomialMap (Carlitz.D (Fq := F) n) ^ (q F ^ g) /
    polynomialMap (Carlitz.D (Fq := F) (n + g))
  set ι := algebraMap (KInf F) (Ω F)
  have hq0 : 0 < q F := Fintype.card_pos
  have hDn : polynomialMap (Carlitz.D (Fq := F) n) ≠ 0 :=
    (map_ne_zero_iff _ polynomialMap_injective).mpr (D_ne_zero Fintype.one_lt_card n)
  -- the error coefficients in kernel form
  have hcoef (i : Fin R.t) (ℓ : ℕ) (hℓ : ℓ < g) :
      (R.α i ^ (q F ^ (n + (g - ℓ))) * ι (errCoef (R.N i) R.Q n 0 (g - ℓ))) ^ (q F ^ ℓ) =
        R.kernelSeq i ℓ (n + g) * ι lam := by
    have h := errCoef_pow_eq (F := F) (R.N i) R.Q n (g - ℓ) ℓ
    rw [show g - ℓ + ℓ = g by omega, show n + (g - ℓ) + ℓ = n + g by omega, inv_pow] at h
    have hDg : polynomialMap (Carlitz.D (Fq := F) n) ^ (q F ^ g) ≠ 0 := pow_ne_zero _ hDn
    have hk : errCoef (R.N i) R.Q n 0 (g - ℓ) ^ (q F ^ ℓ) = kernelSequence (R.N i) R.Q ℓ (n + g) * lam := by
      simp only [lam]
      field_simp at h ⊢
      exact h
    rw [mul_pow, ← pow_mul, ← pow_add, show n + (g - ℓ) + ℓ = n + g by omega, ← map_pow, hk,
      map_mul, kernelSeq]
    ring
  have hR : ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g, algebraMap (A F) (Ω F) (Fa.coeff
        (Finsupp.single i (p ^ b * q F ^ ℓ))) * R.kernelSeq i ℓ (n + g) ^ (p ^ b) =
      ∑ m ∈ Fa.support, algebraMap (A F) (Ω F) (Fa.coeff m) * ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g,
        if m = Finsupp.single i (p ^ b * q F ^ ℓ) then
          R.kernelSeq i ℓ (n + g) ^ (p ^ b) else 0 := by
    symm
    calc ∑ m ∈ Fa.support, algebraMap (A F) (Ω F) (Fa.coeff m) * ∑ i : Fin R.t,
          ∑ ℓ ∈ Finset.range g, (if m = Finsupp.single i (p ^ b * q F ^ ℓ) then
            R.kernelSeq i ℓ (n + g) ^ (p ^ b) else 0)
        = ∑ m ∈ Fa.support, ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g,
            (if m = Finsupp.single i (p ^ b * q F ^ ℓ) then algebraMap (A F) (Ω F) (Fa.coeff m) *
              R.kernelSeq i ℓ (n + g) ^ (p ^ b) else 0) := by
          simp only [Finset.mul_sum, mul_ite, mul_zero]
      _ = ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g, ∑ m ∈ Fa.support,
            (if m = Finsupp.single i (p ^ b * q F ^ ℓ) then algebraMap (A F) (Ω F) (Fa.coeff m) *
              R.kernelSeq i ℓ (n + g) ^ (p ^ b) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro ℓ _
          rw [Finset.sum_ite_eq']
          split_ifs with h
          · rfl
          · rw [MvPolynomial.notMem_support_iff.mp h, map_zero, zero_mul]
  rw [R.t11G_of_shapeΩ P₀ n g a _ hshape, hR, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨i₀, k, rfl⟩ := hshape m hm
  have hsum : ∑ i', (Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) i' = p ^ k := by
    simp [Finsupp.single_apply]
  have hprod (j : ℕ) : ∏ i', (R.α i' ^ (q F ^ (n + j)) * ι (errCoef (R.N i') R.Q n 0 j)) ^
      ((Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) i') =
      (R.α i₀ ^ (q F ^ (n + j)) * ι (errCoef (R.N i₀) R.Q n 0 j)) ^ (p ^ k) := by
    rw [Finset.prod_eq_single i₀]
    · rw [Finsupp.single_eq_same]
    · intro i' _ hi'
      rw [Finsupp.single_eq_of_ne hi', pow_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hpk : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hRi (ℓ : ℕ) : ∑ i : Fin R.t, (if (Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) =
      Finsupp.single i (p ^ b * q F ^ ℓ) then R.kernelSeq i ℓ (n + g) ^ (p ^ b) else 0) =
      if p ^ k = p ^ b * q F ^ ℓ then R.kernelSeq i₀ ℓ (n + g) ^ (p ^ b) else 0 := by
    rw [Finset.sum_eq_single i₀]
    · by_cases h : p ^ k = p ^ b * q F ^ ℓ
      · have h' : (Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) =
            Finsupp.single i₀ (p ^ b * q F ^ ℓ) := by rw [h]
        simp only [h', ↓reduceIte]
        simp only [h, ↓reduceIte]
      · have h' : (Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) ≠
            Finsupp.single i₀ (p ^ b * q F ^ ℓ) := fun h' => h (Finsupp.single_injective i₀ h')
        simp only [h', h, ↓reduceIte]
    · intro i _ hi
      refine ite_eq_right_iff.mpr fun h' => ?_
      exfalso
      rcases Finsupp.single_eq_single_iff _ _ _ _ |>.mp h' with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hi h1.symm
      · exact hpk h1
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hinner : ∑ j ∈ Finset.Icc 1 g, (if (∑ i', (Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) i') *
        q F ^ j = p ^ b * q F ^ g then ∏ i', (R.α i' ^ (q F ^ (n + j)) *
          ι (errCoef (R.N i') R.Q n 0 j)) ^ ((Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) i')
          else 0) =
      ι lam ^ (p ^ b) * ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g,
        (if (Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) = Finsupp.single i (p ^ b * q F ^ ℓ) then
          R.kernelSeq i ℓ (n + g) ^ (p ^ b) else 0) := by
    rw [Finset.sum_comm, sum_Icc_eq_sum_range_reflect, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    have hℓg : ℓ < g := Finset.mem_range.mp hℓ
    rw [hRi, hsum, hprod]
    have hsplit : q F ^ g = q F ^ ℓ * q F ^ (g - ℓ) := by
      rw [← pow_add]; congr 1; omega
    have hpos : 0 < q F ^ (g - ℓ) := pow_pos hq0 _
    by_cases h : p ^ k = p ^ b * q F ^ ℓ
    · have h1 : p ^ k * q F ^ (g - ℓ) = p ^ b * q F ^ g := by rw [h, hsplit]; ring
      simp only [h1, ↓reduceIte]
      simp only [h, ↓reduceIte]
      rw [mul_comm (p ^ b), pow_mul, hcoef i₀ ℓ hℓg, mul_pow]
      ring
    · have h1 : ¬ p ^ k * q F ^ (g - ℓ) = p ^ b * q F ^ g := by
        intro h'
        apply h
        rw [hsplit, ← mul_assoc] at h'
        exact Nat.eq_of_mul_eq_mul_right hpos h'
      simp only [h1, h, ↓reduceIte, mul_zero]
  rw [hinner]
  ring

end AlgKernelRel

/-- **Condition (2) survives Frobenius powers** at algebraic arguments: for sequences that are
eventually separable over `K∞`. -/
theorem frequently_sum_pow_ne_zeroΩ (b : ℕ) {ι : Type*} [Fintype ι] (Y : ι → ℕ → Ω F)
    (hY : ∀ᶠ h in atTop, ∀ x, Y x h ∈ sepKInf F) (c : ι → A F) (hc : ∃ x, c x ≠ 0)
    (hcond : ∀ d : ι → A F, (∀ᶠ h in atTop, ∑ x, algebraMap (A F) (Ω F) (d x) * Y x h = 0) →
      ∀ x, d x = 0) :
    ∃ᶠ h in atTop, ∑ x, algebraMap (A F) (Ω F) (c x) * Y x h ^ (ringChar F ^ b) ≠ 0 := by
  classical
  set p := ringChar F
  intro hev
  simp only [not_not] at hev
  choose d hd using fun x => exists_frob_decomp (F := F) p b (c x)
  have hX : algebraMap (A F) (Ω F) (X : A F) = algebraMap (KInf F) (Ω F) theta := by
    rw [← algebraMap_polynomialMap]; congr 1; simp [polynomialMap]
  have hreg : ∀ h, ∑ x, algebraMap (A F) (Ω F) (c x) * Y x h ^ (p ^ b) =
      ∑ s : Fin (p ^ b), algebraMap (KInf F) (Ω F) (theta ^ (s : ℕ)) *
        (∑ x, algebraMap (A F) (Ω F) (d x s) * Y x h) ^ (p ^ b) := by
    intro h
    simp_rw [sum_pow_char_pow, mul_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    conv_lhs => rw [hd x]
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [map_mul, map_pow, map_pow, hX, map_pow]
    ring
  have hs : ∀ s : Fin (p ^ b), ∀ᶠ h in atTop,
      ∑ x, algebraMap (A F) (Ω F) (d x s) * Y x h = 0 := by
    intro s
    filter_upwards [hev, hY] with h hh hsep
    rw [hreg] at hh
    refine eq_zero_of_sum_theta_mul_powΩ b (fun s => ∑ x, algebraMap (A F) (Ω F) (d x s) * Y x h)
      (fun s => ?_) hh s
    rw [← mem_sepKInf_iff]
    refine IntermediateField.sum_mem _ fun x _ => IntermediateField.mul_mem _ ?_ (hsep x)
    have : algebraMap (A F) (Ω F) (d x s) =
        algebraMap (KInf F) (Ω F) (polynomialMap (d x s)) := algebraMap_AΩ _
    rw [this]
    exact IntermediateField.algebraMap_mem _ _
  obtain ⟨x₀, hx₀⟩ := hc
  apply hx₀
  rw [hd x₀]
  apply Finset.sum_eq_zero
  intro s _
  rw [hcond (fun x => d x s) (hs s) x₀]
  simp [(Fact.out : p.Prime).ne_zero]

namespace AlgKernelRel

variable (R : AlgKernelRel F) {D : ℕ}

/-- The algebraic kernel sequences are eventually separable over `K∞`. -/
theorem eventually_kernelSeq_mem_sepKInf (g : ℕ) :
    ∀ᶠ h in atTop, ∀ x : Fin R.t × Fin g, R.kernelSeq x.1 x.2 h ∈ sepKInf F := by
  have hint (i : Fin R.t) : IsIntegral (k F) (R.α i) :=
    (R.hα i).isIntegral.tower_top
  choose N hN using fun i => eventually_mem_sepKInf_qpow (hint i)
  refine (eventually_ge_atTop (Finset.univ.sup N)).mono fun h hh x => ?_
  refine IntermediateField.mul_mem _ (hN x.1 h ((Finset.le_sup (Finset.mem_univ x.1)).trans hh))
    (IntermediateField.algebraMap_mem _ _)

/-- **R5c at algebraic arguments: the high-weight coefficient (4.3) is nonzero infinitely often.** -/
theorem frequently_t11G_ne_zeroΩ (P₀ : MvPolynomial (Fin R.t) (A F)) (g b : ℕ) (a : R.LowMono D)
    (hshape : ∀ m ∈ (R.transCoeff P₀ fun i => (a.1 i : ℕ)).support,
      ∃ i k, m = Finsupp.single i (ringChar F ^ k))
    (hc : ∃ x : Fin R.t × Fin g, (R.transCoeff P₀ fun i => (a.1 i : ℕ)).coeff
      (Finsupp.single x.1 (ringChar F ^ b * q F ^ (x.2 : ℕ))) ≠ 0)
    (hcond : ∀ d : Fin R.t × Fin g → A F, (∀ᶠ h in atTop, ∑ x, algebraMap (A F) (Ω F) (d x) *
      R.kernelSeq x.1 x.2 h = 0) → ∀ x, d x = 0) :
    ∃ᶠ n in atTop, R.t11G P₀ n g 0 a (ringChar F ^ b * q F ^ g) ≠ 0 := by
  classical
  have hfreq := frequently_sum_pow_ne_zeroΩ (F := F) b
    (fun (x : Fin R.t × Fin g) h => R.kernelSeq x.1 x.2 h)
    (R.eventually_kernelSeq_mem_sepKInf g)
    (fun x => (R.transCoeff P₀ fun i => (a.1 i : ℕ)).coeff
      (Finsupp.single x.1 (ringChar F ^ b * q F ^ (x.2 : ℕ)))) hc hcond
  intro hev
  apply hfreq
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨N, hN⟩ := hev
  refine ⟨N + g, fun h hh => ?_⟩
  have hz := hN (h - g) (by omega)
  rw [not_not, R.t11G_eq_kernelΩ P₀ (h - g) g b a hshape, Nat.sub_add_cancel (by omega)] at hz
  have hDn : polynomialMap (Carlitz.D (Fq := F) (h - g)) ≠ 0 :=
    (map_ne_zero_iff _ polynomialMap_injective).mpr (D_ne_zero Fintype.one_lt_card _)
  have hDg : polynomialMap (Carlitz.D (Fq := F) h) ≠ 0 :=
    (map_ne_zero_iff _ polynomialMap_injective).mpr (D_ne_zero Fintype.one_lt_card _)
  have hlam : algebraMap (KInf F) (Ω F) (polynomialMap (Carlitz.D (Fq := F) (h - g)) ^ (q F ^ g) /
      polynomialMap (Carlitz.D (Fq := F) h)) ^ (ringChar F ^ b) ≠ 0 :=
    pow_ne_zero _ ((_root_.map_ne_zero _).mpr (div_ne_zero (pow_ne_zero _ hDn) hDg))
  rw [not_not]
  have hsum := (mul_eq_zero.mp hz).resolve_left hlam
  rw [← hsum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_eq_sum_range (fun ℓ => algebraMap (A F) (Ω F)
    ((R.transCoeff P₀ fun i => (a.1 i : ℕ)).coeff
      (Finsupp.single i (ringChar F ^ b * q F ^ ℓ))) * R.kernelSeq i ℓ h ^ (ringChar F ^ b)) g]

end AlgKernelRel

end

end Carlitz
