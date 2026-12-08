module

public import CarlitzIndependence.Algebraic.AlgT11Matrix
public import CarlitzIndependence.Kernels.PeriodCancel

@[expose] public section

/-! # Twisted evaluation, translation and weight supports over `Ω`

Ports of the ring identities of `Kernels/Translate`, `Kernels/PeriodCancel` and `Kernels/Weights`
used by the auxiliary value: twisted evaluation `p^{(r)}(y)` in `Ω` (`evalTwΩ`), the
translation identity `p^{(r)}(y + δ) - p^{(r)}(y) = ∑_f y^f F_f^{(r)}(δ)`
(`evalTwΩ_add_sub_trans`), evaluation of `eval₂ twistCoeffΩ E p` at `S₀`
(`eval_eval₂_twistCoeffΩ`), and the support of the early-error expansion in `Γ_g`
(`suppInΩ_eval₂_errPolyΩ`).
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] algebraAΩ algebraFΩ

namespace AlgKernelRel

variable (R : AlgKernelRel F)

/-- `c ↦ c^{q^r}`, `A → Ω`. -/
def twHomΩ (r : ℕ) : A F →+* Ω F := (algebraMap (KInf F) (Ω F)).comp (KernelRel.twHom r)

/-- `p^{(r)}(y)` in `Ω`. -/
def evalTw (r : ℕ) (y : Fin R.t → Ω F) (p : MvPolynomial (Fin R.t) (A F)) : Ω F :=
  MvPolynomial.eval₂ (twHomΩ r) y p

omit [Fintype F] in
theorem prod_pow_eqΩ {t : ℕ} (y : Fin t → Ω F) (m : Fin t →₀ ℕ) :
    (m.prod fun i e => y i ^ e) = ∏ i, y i ^ m i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

omit [Fintype F] in
theorem prod_add_pow_subΩ {t : ℕ} (y δ : Fin t → Ω F) (m : Fin t → ℕ) :
    ∏ i, (y i + δ i) ^ m i - ∏ i, y i ^ m i =
      ∑ f ∈ (Fintype.piFinset fun i => Finset.range (m i + 1)).erase m,
        ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : Ω F)) := by
  have hexp : ∏ i, (y i + δ i) ^ m i = ∑ f ∈ Fintype.piFinset fun i => Finset.range (m i + 1),
      ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : Ω F)) := by
    simp_rw [add_pow]
    exact Finset.prod_univ_sum _ _
  have hm : m ∈ Fintype.piFinset fun i => Finset.range (m i + 1) := by
    simp [Fintype.mem_piFinset]
  rw [hexp, ← Finset.add_sum_erase _ _ hm]
  simp

/-- **Translation identity over `Ω`.** -/
theorem evalTw_add_sub_trans (r : ℕ) (y δ : Fin R.t → Ω F) (p : MvPolynomial (Fin R.t) (A F)) :
    R.evalTw r (fun i => y i + δ i) p - R.evalTw r y p =
      ∑ f ∈ R.transIdx p, (∏ i, y i ^ f i) * R.evalTw r δ (R.transCoeff p f) := by
  classical
  have hL : R.evalTw r (fun i => y i + δ i) p - R.evalTw r y p =
      ∑ m ∈ p.support, ∑ f ∈ (Fintype.piFinset fun i => Finset.range (m i + 1)).erase ⇑m,
        twHomΩ r (p.coeff m) *
          ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : Ω F)) := by
    rw [evalTw, evalTw, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [← mul_sub, prod_add_pow_subΩ, Finset.mul_sum]
  have hterm (f : Fin R.t → ℕ) (m : Fin R.t →₀ ℕ) (hfm : ∀ i, f i ≤ m i) :
      (∏ i, y i ^ f i) * (twHomΩ r ((∏ i, ((m i).choose (f i) : A F)) * p.coeff m) *
        ∏ i, δ i ^ ((m - Finsupp.equivFunOnFinite.symm f) i)) =
      twHomΩ r (p.coeff m) *
        ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : Ω F)) := by
    rw [map_mul, map_prod]
    simp only [map_natCast, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_equivFunOnFinite_symm,
      Finset.prod_mul_distrib]
    ring
  have hR : ∑ f ∈ R.transIdx p, (∏ i, y i ^ f i) * R.evalTw r δ (R.transCoeff p f) =
      ∑ f ∈ R.transIdx p, ∑ m ∈ R.above p f, twHomΩ r (p.coeff m) *
        ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : Ω F)) := by
    apply Finset.sum_congr rfl
    intro f _
    rw [KernelRel.transCoeff, evalTw, MvPolynomial.eval₂_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hfm := (Finset.mem_filter.mp hm).2.1
    rw [MvPolynomial.eval₂_monomial, prod_pow_eqΩ, hterm f m hfm]
  rw [hL, hR]
  refine (Finset.sum_comm' ?_).symm
  intro f m
  simp only [KernelRel.transIdx, KernelRel.above, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_erase, Fintype.mem_piFinset, Finset.mem_range, MvPolynomial.mem_support_iff]
  constructor
  · rintro ⟨-, hm, hle, hne⟩
    exact ⟨⟨Ne.symm hne, fun i => Nat.lt_succ_of_le (hle i)⟩, hm⟩
  · rintro ⟨⟨hne, hlt⟩, hm⟩
    exact ⟨⟨m, hm, hlt⟩, hm, fun i => Nat.le_of_lt_succ (hlt i), Ne.symm hne⟩

theorem eval_eval₂_twistCoeffΩ (r : ℕ) (E : Fin R.t → Polynomial (Ω F)) (S₀ : Ω F)
    (p : MvPolynomial (Fin R.t) (A F)) :
    (MvPolynomial.eval₂ (twistCoeffΩ r) E p).eval S₀ = R.evalTw r (fun i => (E i).eval S₀) p := by
  change Polynomial.evalRingHom S₀ (MvPolynomial.eval₂ (twistCoeffΩ r) E p) = _
  rw [MvPolynomial.hom_eval₂ (p := p) (f := twistCoeffΩ r) (g := E)
    (φ := Polynomial.evalRingHom S₀), evalTw]
  congr 1
  refine RingHom.ext fun c => ?_
  simp [twistCoeffΩ, twistCoeff, twHomΩ, KernelRel.twHom]

/-- Only `f` with `|f| < D` carry nonzero `F_f`: the translation sum is over `LowMono D`. -/
theorem sum_transIdx_eq_sum_lowMonoΩ {D : ℕ} (p : MvPolynomial (Fin R.t) (A F))
    (hp : p.totalDegree ≤ D) (φ : (Fin R.t → ℕ) → MvPolynomial (Fin R.t) (A F) → Ω F)
    (hφ : ∀ f, φ f 0 = 0) :
    ∑ f ∈ R.transIdx p, φ f (R.transCoeff p f) =
      ∑ a : R.LowMono D, φ (fun i => (a.1 i : ℕ)) (R.transCoeff p fun i => (a.1 i : ℕ)) := by
  classical
  have hzero (f : Fin R.t → ℕ) (hf : f ∉ R.transIdx p) : R.transCoeff p f = 0 := by
    rw [KernelRel.transCoeff]
    apply Finset.sum_eq_zero
    intro m hm
    exfalso
    obtain ⟨hmem, hle, -⟩ := Finset.mem_filter.mp hm
    apply hf
    simp only [KernelRel.transIdx, Finset.mem_biUnion, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨m, hmem, fun i => Nat.lt_succ_of_le (hle i)⟩
  let e : R.LowMono D → (Fin R.t → ℕ) := fun a i => (a.1 i : ℕ)
  have he : Function.Injective e := by
    intro a a' h
    apply Subtype.ext
    funext i
    exact Fin.ext (congrFun h i)
  symm
  apply Finset.sum_bij_ne_zero (fun a _ _ => e a)
  · intro a _ ha
    by_contra hf
    exact ha (by rw [hzero _ hf, hφ])
  · intro a _ _ a' _ _ h
    exact he h
  · intro f hf hne
    have hF : R.transCoeff p f ≠ 0 := fun h => hne (by rw [h, hφ])
    have hlt := (R.sum_lt_of_transCoeff_ne_zero p f hF).trans_le hp
    have hfi (i : Fin R.t) : f i < D :=
      lt_of_le_of_lt (Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)) hlt
    refine ⟨⟨fun i => ⟨f i, hfi i⟩, by simpa using hlt⟩, Finset.mem_univ _, ?_, ?_⟩
    · simpa [e] using hne
    · rfl
  · intro a _ _
    rfl

end AlgKernelRel

/-! ### Supports in `Γ_g` -/

/-- All nonzero coefficients of `p` lie in `s`. -/
def SuppInΩ (s : Finset ℕ) (p : Polynomial (Ω F)) : Prop := ∀ W, p.coeff W ≠ 0 → W ∈ s

omit [Fintype F] in
theorem SuppInΩ.mono {s s' : Finset ℕ} {p : Polynomial (Ω F)} (h : SuppInΩ s p) (hs : s ⊆ s') :
    SuppInΩ s' p := fun W hW => hs (h W hW)

theorem SuppInΩ.mul_lev {g k₁ k₂ : ℕ} {p p' : Polynomial (Ω F)} (h : SuppInΩ (lev F g k₁) p)
    (h' : SuppInΩ (lev F g k₂) p') : SuppInΩ (lev F g (k₁ + k₂)) (p * p') := by
  intro W hW
  rw [coeff_mul] at hW
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx]
  exact add_mem_lev (h _ (left_ne_zero_of_mul hne)) (h' _ (right_ne_zero_of_mul hne))

omit [Fintype F] in
theorem SuppInΩ.C_mul {s : Finset ℕ} {p : Polynomial (Ω F)} (h : SuppInΩ s p) (c : Ω F) :
    SuppInΩ s (Polynomial.C c * p) := by
  intro W hW
  rw [coeff_C_mul] at hW
  exact h W (right_ne_zero_of_mul hW)

omit [Fintype F] in
theorem SuppInΩ.sum {ι : Type*} (t : Finset ι) {s : Finset ℕ} {p : ι → Polynomial (Ω F)}
    (h : ∀ i ∈ t, SuppInΩ s (p i)) : SuppInΩ s (∑ i ∈ t, p i) := by
  intro W hW
  rw [finsetSum_coeff] at hW
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW
  exact h i hi W hne

theorem suppInΩ_one (g : ℕ) : SuppInΩ (lev F g 0) (1 : Polynomial (Ω F)) := by
  intro W hW
  rw [lev_zero, Finset.mem_singleton]
  by_contra h
  exact hW (by simp [coeff_one, h])

theorem SuppInΩ.pow {g k : ℕ} {p : Polynomial (Ω F)} (h : SuppInΩ (lev F g k) p) (e : ℕ) :
    SuppInΩ (lev F g (e * k)) (p ^ e) := by
  induction e with
  | zero => simpa using suppInΩ_one (F := F) g
  | succ e ih =>
    rw [pow_succ, show (e + 1) * k = e * k + k by ring]
    exact ih.mul_lev h

theorem SuppInΩ.prod {ι : Type*} (t : Finset ι) {g : ℕ} {k : ι → ℕ} {p : ι → Polynomial (Ω F)}
    (h : ∀ i ∈ t, SuppInΩ (lev F g (k i)) (p i)) :
    SuppInΩ (lev F g (∑ i ∈ t, k i)) (∏ i ∈ t, p i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using suppInΩ_one (F := F) g
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).mul_lev
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem suppInΩ_errPolyΩ (α : Ω F) (N Q : Polynomial (A F)) (n g r : ℕ) :
    SuppInΩ (lev F g 1) (errPolyΩ α N Q n g r) := by
  rw [errPolyΩ]
  apply SuppInΩ.sum
  intro j hj
  apply SuppInΩ.C_mul
  intro W hW
  rw [coeff_X_pow] at hW
  have hWj : W = q F ^ j := by
    by_contra h
    exact hW (by simp [h])
  simp only [lev, Finset.mem_image, Fintype.mem_piFinset]
  exact ⟨fun _ => j, fun _ => hj, by simp [hWj]⟩

theorem suppInΩ_eval₂_errPolyΩ {t : ℕ} (α : Fin t → Ω F) (N : Fin t → Polynomial (A F))
    (Q : Polynomial (A F)) (n g r D : ℕ) (P : MvPolynomial (Fin t) (A F)) (hP : P.totalDegree ≤ D)
    (h0 : MvPolynomial.constantCoeff P = 0) :
    SuppInΩ (wts F D g)
      (MvPolynomial.eval₂ (twistCoeffΩ r) (fun i => errPolyΩ (α i) (N i) Q n g r) P) := by
  classical
  rw [MvPolynomial.eval₂_eq]
  apply SuppInΩ.sum
  intro m hm
  rw [twistCoeffΩ_apply]
  apply SuppInΩ.C_mul
  have hprod := SuppInΩ.prod m.support (k := fun i => m i * 1)
    (fun i _ => (suppInΩ_errPolyΩ (α i) (N i) Q n g r).pow (m i))
  refine hprod.mono ?_
  have hdeg : ∑ i ∈ m.support, m i * 1 = m.sum (fun _ e => e) := by
    simp [Finsupp.sum]
  rw [hdeg]
  intro W hW
  simp only [wts, Finset.mem_biUnion, Finset.mem_Icc]
  refine ⟨_, ⟨?_, (MvPolynomial.le_totalDegree hm).trans hP⟩, hW⟩
  by_contra hlt
  push Not at hlt
  have hm0 : m = 0 := by
    ext i
    have : m i ≤ m.sum (fun _ e => e) := Finsupp.le_degree i m
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  rw [MvPolynomial.mem_support_iff, hm0, ← MvPolynomial.constantCoeff_eq, h0] at hm
  exact hm rfl

omit [Fintype F] in
theorem eval_eq_sum_of_suppInΩ {s : Finset ℕ} {G : Polynomial (Ω F)} (hG : SuppInΩ s G)
    (S₀ : Ω F) : G.eval S₀ = ∑ W ∈ s, G.coeff W * S₀ ^ W := by
  rw [eval_eq_sum, Polynomial.sum_def]
  apply Finset.sum_subset
  · intro W hW
    exact hG W (mem_support_iff.mp hW)
  · intro W _ hW
    rw [notMem_support_iff.mp hW, zero_mul]

end

end Carlitz
