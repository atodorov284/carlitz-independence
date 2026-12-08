module

public import CarlitzIndependence.Algebraic.A11Engine
public import CarlitzIndependence.Algebraic.AlgT11Surv

@[expose] public section

/-! # The high-weight coefficient survives (, kernels over `k̄`)

The kernel sequences of `N_i = ∑_l η_l N_{i,l}` are
`F_{i,ℓ}(h) = α_i^{q^h} K_ℓ(T_h) N_i^{(ℓ)}(T_h)/Q^{(ℓ)}(T_h) = ∑_l η_l^{q^ℓ} α_i^{q^h} K_ℓ(T_h) N_{i,l}^{(ℓ)}(T_h)/Q^{(ℓ)}(T_h)`
(`kernelSeqη`). With pure `p`-power monomials in the top coefficient `F_a`,
`G_{0,a,p^b q^g} = λ^{p^b} ∑_{i, ℓ < g} F_a[Y_i^{p^b q^ℓ}] F_{i,ℓ}(n+g)^{p^b}` (`Gη_eq_kernelη`).
Under condition (2) over `k̄` this is nonzero infinitely often (`frequently_Gη_ne_zero`): as `k̄` is
perfect, `∑ c F^{p^b} = (∑ c^{1/p^b} F)^{p^b}` with `c^{1/p^b} ∈ k̄`.
-/

namespace Carlitz

open Polynomial Filter

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

namespace AlgKernelRelη

variable (R : AlgKernelRelη F) {Rc : Type*} [CommRing Rc] (ιB : Rc →+* Ω F) {D : ℕ}

/-- The kernel sequences `F_{i,ℓ}(h)` of the kernels `∑_l η_l N_{i,l}`. -/
def kernelSeqη (i : Fin R.t) (ℓ h : ℕ) : Ω F :=
  ∑ l, R.E.η l ^ (q F ^ ℓ) *
    (R.α i ^ (q F ^ h) * algebraMap (KInf F) (Ω F) (kernelSequence (R.Nη i l) R.Q ℓ h))

/-- The coefficient of `S^{q^j}` in the early error at `r = 0`. -/
def eη (n j : ℕ) (i : Fin R.t) : Ω F :=
  R.α i ^ (q F ^ (n + j)) *
    ∑ l, R.E.η l * algebraMap (KInf F) (Ω F) (errCoef (R.Nη i l) R.Q n 0 j)

theorem errPolyηΩ_zero (n g : ℕ) (i : Fin R.t) :
    errPolyηΩ R.E (R.α i) (R.Nη i) R.Q n g 0 =
      ∑ j ∈ Finset.Icc 1 g, Polynomial.C (R.eη n j i) * X ^ (q F ^ j) := by
  simp only [errPolyηΩ, errPolyΩ, pow_zero, pow_one, Finset.mul_sum, eη]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← Finset.sum_mul, ← map_sum, ← mul_assoc, ← C_mul]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **(4.3), first equality**, over `Rc`. -/
theorem Gη_of_shape (P₀ : MvPolynomial (Fin R.t) Rc) (n g : ℕ) (a : R.kr.LowMono D) (W : ℕ)
    (hshape : ∀ m ∈ (TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).support,
      ∃ i k, m = Finsupp.single i (ringChar F ^ k)) :
    R.Gη ιB P₀ n g 0 a W = ∑ m ∈ (TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).support,
      ιB ((TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).coeff m) *
        ∑ j ∈ Finset.Icc 1 g, if (∑ i, m i) * q F ^ j = W then
          ∏ i, R.eη n j i ^ (m i) else 0 := by
  classical
  set p := ringChar F
  unfold Gη
  rw [MvPolynomial.eval₂_eq, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨i, k, rfl⟩ := hshape m hm
  have hpk : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  rw [Finsupp.support_single _ hpk, Finset.prod_singleton, Finsupp.single_eq_same,
    RingHom.comp_apply, φr_apply, pow_zero, pow_one, coeff_C_mul, R.errPolyηΩ_zero,
    sum_pow_char_pow, finsetSum_coeff]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hsum : ∑ i', (Finsupp.single i (p ^ k) : Fin R.t →₀ ℕ) i' = p ^ k := by
    simp [Finsupp.single_apply]
  have hprod : ∏ i', R.eη n j i' ^ ((Finsupp.single i (p ^ k) : Fin R.t →₀ ℕ) i') =
      R.eη n j i ^ (p ^ k) := by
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

/-- **(4.3) in kernel form** with `η`-kernels. -/
theorem Gη_eq_kernelη (P₀ : MvPolynomial (Fin R.t) Rc) (n g b : ℕ) (a : R.kr.LowMono D)
    (hshape : ∀ m ∈ (TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).support,
      ∃ i k, m = Finsupp.single i (ringChar F ^ k)) :
    R.Gη ιB P₀ n g 0 a (ringChar F ^ b * q F ^ g) =
      algebraMap (KInf F) (Ω F)
        (polynomialMap (Carlitz.D (Fq := F) n) ^ (q F ^ g) /
          polynomialMap (Carlitz.D (Fq := F) (n + g))) ^ (ringChar F ^ b) *
        ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g,
          ιB ((TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).coeff
            (Finsupp.single i (ringChar F ^ b * q F ^ ℓ))) *
          R.kernelSeqη i ℓ (n + g) ^ (ringChar F ^ b) := by
  classical
  set p := ringChar F
  set Fa := TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)
  set lam : KInf F := polynomialMap (Carlitz.D (Fq := F) n) ^ (q F ^ g) /
    polynomialMap (Carlitz.D (Fq := F) (n + g))
  set ι := algebraMap (KInf F) (Ω F)
  have hq0 : 0 < q F := Fintype.card_pos
  have hDn : polynomialMap (Carlitz.D (Fq := F) n) ≠ 0 :=
    (map_ne_zero_iff _ polynomialMap_injective).mpr (D_ne_zero Fintype.one_lt_card n)
  -- the error coefficients in kernel form
  have hcoef1 (N : Polynomial (A F)) (ℓ : ℕ) (hℓ : ℓ < g) :
      errCoef N R.Q n 0 (g - ℓ) ^ (q F ^ ℓ) = kernelSequence N R.Q ℓ (n + g) * lam := by
    have h := errCoef_pow_eq (F := F) N R.Q n (g - ℓ) ℓ
    rw [show g - ℓ + ℓ = g by omega, show n + (g - ℓ) + ℓ = n + g by omega, inv_pow] at h
    have hDg : polynomialMap (Carlitz.D (Fq := F) n) ^ (q F ^ g) ≠ 0 := pow_ne_zero _ hDn
    simp only [lam]
    field_simp at h ⊢
    exact h
  have hcoef (i : Fin R.t) (ℓ : ℕ) (hℓ : ℓ < g) :
      R.eη n (g - ℓ) i ^ (q F ^ ℓ) = R.kernelSeqη i ℓ (n + g) * ι lam := by
    rw [eη, mul_pow, ← pow_mul, ← pow_add, show n + (g - ℓ) + ℓ = n + g by omega,
      ← omegaFrobenius_apply ℓ (∑ l, _), map_sum, kernelSeqη, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, omegaFrobenius_apply, omegaFrobenius_apply, ← map_pow, hcoef1 _ ℓ hℓ, map_mul]
    ring
  have hR : ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g, ιB (Fa.coeff
        (Finsupp.single i (p ^ b * q F ^ ℓ))) * R.kernelSeqη i ℓ (n + g) ^ (p ^ b) =
      ∑ m ∈ Fa.support, ιB (Fa.coeff m) * ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g,
        if m = Finsupp.single i (p ^ b * q F ^ ℓ) then
          R.kernelSeqη i ℓ (n + g) ^ (p ^ b) else 0 := by
    symm
    calc ∑ m ∈ Fa.support, ιB (Fa.coeff m) * ∑ i : Fin R.t,
          ∑ ℓ ∈ Finset.range g, (if m = Finsupp.single i (p ^ b * q F ^ ℓ) then
            R.kernelSeqη i ℓ (n + g) ^ (p ^ b) else 0)
        = ∑ m ∈ Fa.support, ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g,
            (if m = Finsupp.single i (p ^ b * q F ^ ℓ) then ιB (Fa.coeff m) *
              R.kernelSeqη i ℓ (n + g) ^ (p ^ b) else 0) := by
          simp only [Finset.mul_sum, mul_ite, mul_zero]
      _ = ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g, ∑ m ∈ Fa.support,
            (if m = Finsupp.single i (p ^ b * q F ^ ℓ) then ιB (Fa.coeff m) *
              R.kernelSeqη i ℓ (n + g) ^ (p ^ b) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro ℓ _
          rw [Finset.sum_ite_eq']
          split_ifs with h
          · rfl
          · rw [MvPolynomial.notMem_support_iff.mp h, map_zero, zero_mul]
  rw [R.Gη_of_shape ιB P₀ n g a _ hshape, hR, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨i₀, k, rfl⟩ := hshape m hm
  have hsum : ∑ i', (Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) i' = p ^ k := by
    simp [Finsupp.single_apply]
  have hprod (j : ℕ) : ∏ i', R.eη n j i' ^ ((Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) i') =
      R.eη n j i₀ ^ (p ^ k) := by
    rw [Finset.prod_eq_single i₀]
    · rw [Finsupp.single_eq_same]
    · intro i' _ hi'
      rw [Finsupp.single_eq_of_ne hi', pow_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hpk : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hRi (ℓ : ℕ) : ∑ i : Fin R.t, (if (Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) =
      Finsupp.single i (p ^ b * q F ^ ℓ) then R.kernelSeqη i ℓ (n + g) ^ (p ^ b) else 0) =
      if p ^ k = p ^ b * q F ^ ℓ then R.kernelSeqη i₀ ℓ (n + g) ^ (p ^ b) else 0 := by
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
        q F ^ j = p ^ b * q F ^ g then ∏ i', R.eη n j i' ^
          ((Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) i') else 0) =
      ι lam ^ (p ^ b) * ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g,
        (if (Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) = Finsupp.single i (p ^ b * q F ^ ℓ) then
          R.kernelSeqη i ℓ (n + g) ^ (p ^ b) else 0) := by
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

/-- **The high-weight coefficient is nonzero infinitely often**, under condition (2) over `k̄`. -/
theorem frequently_Gη_ne_zero (P₀ : MvPolynomial (Fin R.t) Rc) (g b : ℕ) (a : R.kr.LowMono D)
    (hshape : ∀ m ∈ (TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).support,
      ∃ i k, m = Finsupp.single i (ringChar F ^ k))
    (hinj : Function.Injective ιB) (halg : ∀ c, IsAlgebraic (k F) (ιB c))
    (hc : ∃ x : Fin R.t × Fin g, (TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).coeff
      (Finsupp.single x.1 (ringChar F ^ b * q F ^ (x.2 : ℕ))) ≠ 0)
    (hcond : ∀ d : Fin R.t × Fin g → Ω F, (∀ x, IsAlgebraic (k F) (d x)) →
      (∀ᶠ h in atTop, ∑ x, d x * R.kernelSeqη x.1 x.2 h = 0) → ∀ x, d x = 0) :
    ∃ᶠ n in atTop, R.Gη ιB P₀ n g 0 a (ringChar F ^ b * q F ^ g) ≠ 0 := by
  classical
  set p := ringChar F
  set c : Fin R.t × Fin g → Ω F := fun x => ιB ((TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).coeff
    (Finsupp.single x.1 (p ^ b * q F ^ (x.2 : ℕ))))
  have hpb : 0 < p ^ b := pow_pos (Fact.out : p.Prime).pos _
  choose ρ hρ using fun x => IsAlgClosed.exists_pow_nat_eq (c x) hpb
  have hρalg : ∀ x, IsAlgebraic (k F) (ρ x) := fun x =>
    IsAlgebraic.of_pow hpb (by rw [hρ x]; exact halg _)
  intro hev
  obtain ⟨x₀, hx₀⟩ := hc
  apply hx₀
  have hall : ∀ x, ρ x = 0 := hcond ρ hρalg (by
    rw [Filter.eventually_atTop] at hev ⊢
    obtain ⟨N, hN⟩ := hev
    refine ⟨N + g, fun h hh => ?_⟩
    have hz := hN (h - g) (by omega)
    rw [not_not, R.Gη_eq_kernelη ιB P₀ (h - g) g b a hshape, Nat.sub_add_cancel (by omega)] at hz
    have hDn : polynomialMap (Carlitz.D (Fq := F) (h - g)) ≠ 0 :=
      (map_ne_zero_iff _ polynomialMap_injective).mpr (D_ne_zero Fintype.one_lt_card _)
    have hDg : polynomialMap (Carlitz.D (Fq := F) h) ≠ 0 :=
      (map_ne_zero_iff _ polynomialMap_injective).mpr (D_ne_zero Fintype.one_lt_card _)
    have hlam : algebraMap (KInf F) (Ω F) (polynomialMap (Carlitz.D (Fq := F) (h - g)) ^
        (q F ^ g) / polynomialMap (Carlitz.D (Fq := F) h)) ^ (p ^ b) ≠ 0 :=
      pow_ne_zero _ ((_root_.map_ne_zero _).mpr (div_ne_zero (pow_ne_zero _ hDn) hDg))
    have hsum := (mul_eq_zero.mp hz).resolve_left hlam
    have hpow : (∑ x, ρ x * R.kernelSeqη x.1 x.2 h) ^ (p ^ b) = 0 := by
      rw [sum_pow_char_pow, ← hsum, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Fin.sum_univ_eq_sum_range (fun ℓ => ιB ((TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).coeff
        (Finsupp.single i (p ^ b * q F ^ ℓ))) * R.kernelSeqη i ℓ h ^ (p ^ b)) g]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [mul_pow, hρ (i, ℓ)]
    exact pow_eq_zero_iff hpb.ne' |>.mp hpow)
  have h1 := hρ x₀
  rw [hall x₀, zero_pow hpb.ne'] at h1
  exact hinj (by rw [map_zero]; exact h1.symm)

end AlgKernelRelη

end

end Carlitz
