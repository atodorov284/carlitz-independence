module

public import CarlitzIndependence.Algebraic.Good

@[expose] public section

/-! # The coefficient expansion at algebraic `α`

Port of the kernel-twisted layer of `Kernels/Expansion` to `Ω`. A family `r ↦ f r ∈ Ω[S]` is
kernel-twisted (`IsKTΩ`) when every coefficient of `S^W`, times `Q_r^ℓ`, is
`K_{W,r}(n) · v_W(r)` with `v_W` an `Ω`-twisted fraction (`TwFracΩ`, Good `r`-independent
coefficients). The early-error polynomial of the argument `α` has the coefficients of the
`α = 1` one multiplied by `α^{q^{n+j}}`, which is Good L and independent of `r`
(`IsKT.scaleΩ`); so the expansion of `P^{(r)}(E_{1,r,n}(S), …, E_{t,r,n}(S))` has exactly the
shape of the `α = 1` expansion (`exists_expansionΩ'`).
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ

variable {L : IntermediateField (k F) (Ω F)}

/-- `Q_r = Q̃(θ^{q^r})` in `Ω`. -/
def QtwΩ (Qt : Polynomial (A F)) (r : ℕ) : Ω F := algebraMap (A F) (Ω F) (twEval r Qt)

theorem algebraMap_Qtw (Qt : Polynomial (A F)) (r : ℕ) :
    algebraMap (KInf F) (Ω F) (Qtw Qt r) = QtwΩ Qt r := by
  rw [Qtw, QtwΩ, algebraMap_AΩ]

theorem TwFracΩ.ofA {T H : ℕ} {Φ : Polynomial (A F)} (hT : Φ.natDegree ≤ T)
    (hH : CoeffDegLE H Φ) : TwFracΩ L T H (fun r => algebraMap (A F) (Ω F) (twEval r Φ)) := by
  have h := TwFracΩ.ofTwFrac (L := L) (TwFrac.ofPoly hT hH)
  simpa only [algebraMap_AΩ] using h

/-- Kernel-twisted families over `Ω`. -/
def IsKTΩ (L : IntermediateField (k F) (Ω F)) (n d ℓ T H M : ℕ) (Qt : Polynomial (A F)) (f : ℕ → Polynomial (Ω F)) : Prop :=
  (∀ r ≤ d, ∀ W, M < W → (f r).coeff W = 0) ∧
  ∃ v : ℕ → ℕ → Ω F, ∀ W ≤ M, TwFracΩ L T H (v W) ∧
    ∀ r ≤ d, QtwΩ Qt r ^ ℓ * (f r).coeff W = algebraMap (A F) (Ω F) (Kcan r n W) * v W r

variable {n d : ℕ} {Qt : Polynomial (A F)}

/-- **Scaling.** An `α = 1` kernel-twisted family whose coefficients are multiplied by Good
`r`-independent scalars gives an `Ω`-kernel-twisted family. -/
theorem IsKT.scaleΩ {ℓ T H M E : ℕ} {f : ℕ → Polynomial (KInf F)} (h : IsKT n d ℓ T H M Qt f)
    {f' : ℕ → Polynomial (Ω F)} (s : ℕ → Ω F) (hs : ∀ W, Good L E (s W))
    (hf' : ∀ r W, (f' r).coeff W = s W * algebraMap (KInf F) (Ω F) ((f r).coeff W)) :
    IsKTΩ L n d ℓ T (E + H) M Qt f' := by
  obtain ⟨hz, v, hv⟩ := h
  refine ⟨fun r hr W hW => by rw [hf', hz r hr W hW, map_zero, mul_zero],
    fun W r => s W * algebraMap (KInf F) (Ω F) (v W r), fun W hW =>
      ⟨(TwFracΩ.ofTwFrac (hv W hW).1).smul_good (hs W), fun r hr => ?_⟩⟩
  have h2 := congrArg (algebraMap (KInf F) (Ω F)) ((hv W hW).2 r hr)
  rw [map_mul, map_pow, map_mul, algebraMap_Qtw, ← algebraMap_AΩ] at h2
  rw [hf', mul_left_comm, h2]
  ring

theorem IsKTΩ.mono {ℓ T H M T' H' M' : ℕ} {f : ℕ → Polynomial (Ω F)}
    (h : IsKTΩ L n d ℓ T H M Qt f) (hT : T ≤ T') (hH : H ≤ H') (hM : M ≤ M') :
    IsKTΩ L n d ℓ T' H' M' Qt f := by
  obtain ⟨hz, v, hv⟩ := h
  refine ⟨fun r hr W hW => hz r hr W (by omega), fun W r => if W ≤ M then v W r else 0,
    fun W _ => ?_⟩
  by_cases hWM : W ≤ M
  · simp only [hWM, ↓reduceIte]
    exact ⟨(hv W hWM).1.mono hT hH, (hv W hWM).2⟩
  · simp only [hWM, ↓reduceIte]
    refine ⟨TwFracΩ.zero _ _, fun r hr => ?_⟩
    rw [hz r hr W (by omega), mul_zero, mul_zero]

theorem IsKTΩ.succ {ℓ T H M TQ HQ : ℕ} {f : ℕ → Polynomial (Ω F)}
    (h : IsKTΩ L n d ℓ T H M Qt f) (hQd : Qt.natDegree ≤ TQ) (hQc : CoeffDegLE HQ Qt) :
    IsKTΩ L n d (ℓ + 1) (T + TQ) (H + HQ) M Qt f := by
  obtain ⟨hz, v, hv⟩ := h
  refine ⟨hz, fun W r => v W r * QtwΩ Qt r, fun W hW =>
    ⟨(hv W hW).1.mul (TwFracΩ.ofA hQd hQc), fun r hr => ?_⟩⟩
  rw [pow_succ, mul_comm (QtwΩ Qt r ^ ℓ), mul_assoc, (hv W hW).2 r hr]
  ring

theorem IsKTΩ.add_ell {ℓ T H M TQ HQ : ℕ} {f : ℕ → Polynomial (Ω F)}
    (h : IsKTΩ L n d ℓ T H M Qt f) (hQd : Qt.natDegree ≤ TQ) (hQc : CoeffDegLE HQ Qt) (k : ℕ) :
    IsKTΩ L n d (ℓ + k) (T + k * TQ) (H + k * HQ) M Qt f := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := ih.succ hQd hQc
    rw [show T + (k + 1) * TQ = T + k * TQ + TQ by ring,
      show H + (k + 1) * HQ = H + k * HQ + HQ by ring]
    exact this

theorem IsKTΩ.const {T H : ℕ} {Φ₀ : Polynomial (A F)} (hT : Φ₀.natDegree ≤ T)
    (hH : CoeffDegLE H Φ₀) :
    IsKTΩ L n d 0 T H 0 Qt (fun r => Polynomial.C (algebraMap (A F) (Ω F) (twEval r Φ₀))) := by
  refine ⟨fun r _ W hW => by simp [coeff_C, show W ≠ 0 by omega],
    fun _ r => algebraMap (A F) (Ω F) (twEval r Φ₀), fun W hW => ⟨TwFracΩ.ofA hT hH, fun r _ => ?_⟩⟩
  obtain rfl : W = 0 := by omega
  simp [Kcan, kerProd, digitsMs_zero]

theorem IsKTΩ.add {ℓ T₁ T₂ H₁ H₂ M₁ M₂ : ℕ} {f g : ℕ → Polynomial (Ω F)}
    (hf : IsKTΩ L n d ℓ T₁ H₁ M₁ Qt f) (hg : IsKTΩ L n d ℓ T₂ H₂ M₂ Qt g) :
    IsKTΩ L n d ℓ (max T₁ T₂) (H₁ + H₂) (max M₁ M₂) Qt (fun r => f r + g r) := by
  have hf' := hf.mono (le_refl T₁) (le_refl H₁) (le_max_left M₁ M₂)
  have hg' := hg.mono (le_refl T₂) (le_refl H₂) (le_max_right M₁ M₂)
  obtain ⟨hzf, v, hv⟩ := hf'
  obtain ⟨hzg, w, hw⟩ := hg'
  refine ⟨fun r hr W hW => by rw [coeff_add, hzf r hr W hW, hzg r hr W hW, add_zero],
    fun W r => v W r + w W r, fun W hW => ⟨(hv W hW).1.add (hw W hW).1, fun r hr => ?_⟩⟩
  rw [coeff_add, mul_add, (hv W hW).2 r hr, (hw W hW).2 r hr, mul_add]

theorem IsKTΩ.sum {ι : Type*} (s : Finset ι) {ℓ T H M : ℕ} {f : ι → ℕ → Polynomial (Ω F)}
    (hf : ∀ i ∈ s, IsKTΩ L n d ℓ T H M Qt (f i)) :
    IsKTΩ L n d ℓ T (s.card * H) M Qt (fun r => ∑ i ∈ s, f i r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun r _ W _ => by simp, fun _ _ => 0, fun W _ => ⟨TwFracΩ.zero _ _, fun r _ => ?_⟩⟩
    simp
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, max_self] at h ⊢
    exact h.mono le_rfl (by ring_nf; omega) le_rfl

/-- Products with the sharp carrying degree. -/
theorem IsKTΩ.mul' {ℓ₁ ℓ₂ T₁ T₂ H₁ H₂ M₁ M₂ : ℕ} {f g : ℕ → Polynomial (Ω F)}
    (hf : IsKTΩ L n d ℓ₁ T₁ H₁ M₁ Qt f) (hg : IsKTΩ L n d ℓ₂ T₂ H₂ M₂ Qt g) {Mx : ℕ}
    (hMx : M₁ + M₂ ≤ Mx) :
    IsKTΩ L n d (ℓ₁ + ℓ₂) (T₁ + T₂ + carryDeg F Mx)
      ((M₁ + M₂ + 1) * (H₁ + H₂ + carryBound F n (M₁ + M₂))) (M₁ + M₂) Qt
      (fun r => f r * g r) := by
  classical
  obtain ⟨hzf, v, hv⟩ := hf
  obtain ⟨hzg, w, hw⟩ := hg
  have hcarry := fun W₁ W₂ => exists_Kcan_mul' (F := F) n W₁ W₂ (W₁ + W₂) le_rfl
  choose U V hV hUd hVd hUc hrel using hcarry
  set M := M₁ + M₂
  set ι := algebraMap (A F) (Ω F)
  let S (W : ℕ) := (Finset.HasAntidiagonal.antidiagonal W).filter fun x => x.1 ≤ M₁ ∧ x.2 ≤ M₂
  have hcoeff (r : ℕ) (hr : r ≤ d) (W : ℕ) :
      (f r * g r).coeff W = ∑ x ∈ S W, (f r).coeff x.1 * (g r).coeff x.2 := by
    rw [coeff_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs with hx
    · rfl
    · rcases not_and_or.mp hx with h | h
      · rw [hzf r hr _ (by omega), zero_mul]
      · rw [hzg r hr _ (by omega), mul_zero]
  refine ⟨fun r hr W hW => ?_, fun W r => ∑ x ∈ S W, v x.1 r * w x.2 r *
    (ι (twEval r (U x.1 x.2)) / ι (V x.1 x.2)), fun W hW => ⟨?_, ?_⟩⟩
  · rw [hcoeff r hr W]
    apply Finset.sum_eq_zero
    intro x hx
    simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    omega
  · have hcard : (S W).card ≤ M + 1 :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.Nat.card_antidiagonal]; omega)
    have hterm : ∀ x ∈ S W, TwFracΩ L (T₁ + T₂ + carryDeg F Mx) (H₁ + H₂ + carryBound F n M)
        (fun r => v x.1 r * w x.2 r * (ι (twEval r (U x.1 x.2)) / ι (V x.1 x.2))) := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hcb : carryBound F n (x.1 + x.2) ≤ carryBound F n M := carryBound_mono n (by omega)
      have hfr := TwFracΩ.ofTwFrac (L := L) (TwFrac.ofFrac (hV x.1 x.2) ((hVd _ _).trans hcb)
          ((hUd _ _).trans (carryDeg_mono (show x.1 + x.2 ≤ Mx by rw [hx.1]; omega)))
          ((hUc _ _).mono hcb))
      simp only [map_div₀, ← algebraMap_AΩ] at hfr
      exact ((hv x.1 hx.2.1).1.mul (hw x.2 hx.2.2).1).mul hfr
    exact (TwFracΩ.sum (S W) hterm).mono le_rfl (Nat.mul_le_mul_right _ hcard)
  · intro r hr
    rw [hcoeff r hr W]
    beta_reduce
    erw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 := (hv x.1 hx.2.1).2 r hr
    have h2 := (hw x.2 hx.2.2).2 r hr
    have hV' : ι (V x.1 x.2) ≠ 0 := algebraMap_AΩ_ne_zero (hV x.1 x.2)
    have hK : ι (Kcan r n x.1) * ι (Kcan r n x.2) =
        ι (Kcan r n W) * (ι (twEval r (U x.1 x.2)) / ι (V x.1 x.2)) := by
      rw [← hx.1, mul_div_assoc', eq_div_iff hV', ← map_mul, ← map_mul, ← map_mul,
        mul_comm _ (V x.1 x.2), hrel]
    calc QtwΩ Qt r ^ (ℓ₁ + ℓ₂) * ((f r).coeff x.1 * (g r).coeff x.2)
        = (QtwΩ Qt r ^ ℓ₁ * (f r).coeff x.1) * (QtwΩ Qt r ^ ℓ₂ * (g r).coeff x.2) := by ring
      _ = ι (Kcan r n x.1) * ι (Kcan r n x.2) * (v x.1 r * w x.2 r) := by
        rw [h1, h2]; ring
      _ = _ := by rw [hK]; ring

/-! ### Uniformity in `n` -/

/-- `UKT'` over `Ω`. -/
def UKT'Ω (L : IntermediateField (k F) (Ω F)) (n₀ d : ℕ) (Qt : ℕ → Polynomial (A F)) (ℓ M T : ℕ)
    (f : ℕ → ℕ → Polynomial (Ω F)) : Prop :=
  ∃ c, ∀ n ≥ n₀, IsKTΩ L n d ℓ T (c * q F ^ n) M (Qt n) (f n)

variable {n₀ : ℕ} {Qs : ℕ → Polynomial (A F)}

theorem UKT'Ω.mono {ℓ M T M' T' : ℕ} {f : ℕ → ℕ → Polynomial (Ω F)}
    (h : UKT'Ω L n₀ d Qs ℓ M T f) (hM : M ≤ M') (hT : T ≤ T') : UKT'Ω L n₀ d Qs ℓ M' T' f := by
  obtain ⟨c, h⟩ := h
  exact ⟨c, fun n hn => (h n hn).mono hT le_rfl hM⟩

theorem UKT'Ω.add {ℓ M T : ℕ} {f g : ℕ → ℕ → Polynomial (Ω F)} (hf : UKT'Ω L n₀ d Qs ℓ M T f)
    (hg : UKT'Ω L n₀ d Qs ℓ M T g) : UKT'Ω L n₀ d Qs ℓ M T (fun n r => f n r + g n r) := by
  obtain ⟨c₁, hf⟩ := hf
  obtain ⟨c₂, hg⟩ := hg
  refine ⟨c₁ + c₂, fun n hn => ?_⟩
  have h := (hf n hn).add (hg n hn)
  simp only [max_self] at h
  exact h.mono le_rfl (by rw [add_mul]) le_rfl

theorem UKT'Ω.mul {ℓ₁ ℓ₂ M₁ M₂ T₁ T₂ Mx : ℕ} {f g : ℕ → ℕ → Polynomial (Ω F)}
    (hf : UKT'Ω L n₀ d Qs ℓ₁ M₁ T₁ f) (hg : UKT'Ω L n₀ d Qs ℓ₂ M₂ T₂ g) (hMx : M₁ + M₂ ≤ Mx) :
    UKT'Ω L n₀ d Qs (ℓ₁ + ℓ₂) (M₁ + M₂) (T₁ + T₂ + carryDeg F Mx)
      (fun n r => f n r * g n r) := by
  obtain ⟨c₁, hf⟩ := hf
  obtain ⟨c₂, hg⟩ := hg
  refine ⟨(M₁ + M₂ + 1) * (c₁ + c₂ + (M₁ + M₂) * q F ^ (2 * (M₁ + M₂) + 1)), fun n hn => ?_⟩
  refine ((hf n hn).mul' (hg n hn) hMx).mono le_rfl (le_of_eq ?_) le_rfl
  unfold carryBound
  rw [show n + 2 * (M₁ + M₂) + 1 = (2 * (M₁ + M₂) + 1) + n by ring, pow_add]
  ring

theorem UKT'Ω.sum {ι : Type*} (s : Finset ι) {ℓ M T : ℕ} {f : ι → ℕ → ℕ → Polynomial (Ω F)}
    (hf : ∀ i ∈ s, UKT'Ω L n₀ d Qs ℓ M T (f i)) :
    UKT'Ω L n₀ d Qs ℓ M T (fun n r => ∑ i ∈ s, f i n r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun n _ => ?_⟩
    simpa using IsKTΩ.sum (n := n) (d := d) (Qt := Qs n) (ℓ := ℓ) (T := T) (H := 0) (M := M)
      (∅ : Finset ι) (f := fun _ _ => 0) (by simp)
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha] at h ⊢
    exact h

theorem UKT'Ω.raise {ℓ ℓ' M T TQ cQ : ℕ} {f : ℕ → ℕ → Polynomial (Ω F)}
    (h : UKT'Ω L n₀ d Qs ℓ M T f) (hℓ : ℓ ≤ ℓ') (hQd : ∀ n, (Qs n).natDegree ≤ TQ)
    (hQc : ∀ n, CoeffDegLE (cQ * q F ^ n) (Qs n)) :
    UKT'Ω L n₀ d Qs ℓ' M (T + (ℓ' - ℓ) * TQ) f := by
  obtain ⟨c, h⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  refine ⟨c + k * cQ, fun n hn => ?_⟩
  rw [Nat.add_sub_cancel_left]
  refine ((h n hn).add_ell (hQd n) (hQc n) k).mono le_rfl (le_of_eq ?_) le_rfl
  ring

theorem UKT'Ω.const {H₀ T₀ : ℕ} {Φ₀ : Polynomial (A F)} (hT : Φ₀.natDegree ≤ T₀)
    (hH : CoeffDegLE H₀ Φ₀) :
    UKT'Ω L n₀ d Qs 0 0 T₀ (fun _ r => Polynomial.C (algebraMap (A F) (Ω F) (twEval r Φ₀))) := by
  refine ⟨H₀, fun n _ => (IsKTΩ.const hT hH).mono le_rfl ?_ le_rfl⟩
  have : 1 ≤ q F ^ n := Nat.one_le_pow _ _ Fintype.card_pos
  nlinarith

theorem UKT'Ω.one : UKT'Ω L n₀ d Qs 0 0 0 (fun _ _ => (1 : Polynomial (Ω F))) := by
  have h := UKT'Ω.const (L := L) (n₀ := n₀) (d := d) (Qs := Qs) (T₀ := 0) (H₀ := 0) (Φ₀ := 1)
    (by simp) (CoeffDegLE.C (by simp))
  simpa [twEval] using h

theorem UKT'Ω.pow {ℓ M T Mx : ℕ} {f : ℕ → ℕ → Polynomial (Ω F)} (h : UKT'Ω L n₀ d Qs ℓ M T f)
    (k : ℕ) (hMx : k * M ≤ Mx) :
    UKT'Ω L n₀ d Qs (k * ℓ) (k * M) (k * T + k * carryDeg F Mx) (fun n r => f n r ^ k) := by
  induction k with
  | zero => simpa using UKT'Ω.one (n₀ := n₀) (d := d) (Qs := Qs)
  | succ k ih =>
    have ih' := ih (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ k)) hMx)
    have hk : k * M + M ≤ Mx := by
      have e : k * M + M = (k + 1) * M := by ring
      rw [e]; exact hMx
    have := ih'.mul h (Mx := Mx) hk
    simp only [← pow_succ] at this
    rw [show (k + 1) * ℓ = k * ℓ + ℓ by ring, show (k + 1) * M = k * M + M by ring,
      show (k + 1) * T + (k + 1) * carryDeg F Mx = k * T + k * carryDeg F Mx + T +
        carryDeg F Mx by ring]
    exact this

theorem UKT'Ω.prod {ι : Type*} (s : Finset ι) {ℓ M T : ι → ℕ} {Mx : ℕ}
    {f : ι → ℕ → ℕ → Polynomial (Ω F)} (hf : ∀ i ∈ s, UKT'Ω L n₀ d Qs (ℓ i) (M i) (T i) (f i))
    (hMx : ∑ i ∈ s, M i ≤ Mx) :
    UKT'Ω L n₀ d Qs (∑ i ∈ s, ℓ i) (∑ i ∈ s, M i) (∑ i ∈ s, T i + s.card * carryDeg F Mx)
      (fun n r => ∏ i ∈ s, f i n r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UKT'Ω.one (n₀ := n₀) (d := d) (Qs := Qs)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hMx
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (by omega)
    have h := (hf a (Finset.mem_insert_self a s)).mul ih' (Mx := Mx) (by omega)
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha] at h ⊢
    refine h.mono le_rfl (le_of_eq ?_)
    ring

/-! ### The early errors at algebraic `α` -/

/-- The early-error polynomial at the argument `α`: the coefficient of `S^{q^j}` is
`α^{q^{n+j}}` times the `α = 1` coefficient. -/
def errPolyΩ (α : Ω F) (N Q : Polynomial (A F)) (n g r : ℕ) : Polynomial (Ω F) :=
  ∑ j ∈ Finset.Icc 1 g,
    Polynomial.C (α ^ (q F ^ (n + j)) * algebraMap (KInf F) (Ω F) (errCoef N Q n r j)) *
      X ^ (q F ^ j)

/-- The `r`-independent scalar multiplying the coefficient of `S^W`: at `W = q^j` it is
`α^{q^n q^j} = α^{q^{n+j}}`. -/
def errScale (α : Ω F) (n g W : ℕ) : Ω F := if W ≤ q F ^ g then α ^ (q F ^ n * W) else 0

theorem coeff_errPolyΩ (α : Ω F) (N Q : Polynomial (A F)) (n g r W : ℕ) :
    (errPolyΩ α N Q n g r).coeff W =
      errScale α n g W * algebraMap (KInf F) (Ω F) ((errPoly N Q n g r).coeff W) := by
  have hq : 1 ≤ q F := Fintype.card_pos
  rw [errPolyΩ, errPoly, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, map_sum]
  erw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  by_cases hW : W = q F ^ j
  · have hjg : q F ^ j ≤ q F ^ g := Nat.pow_le_pow_right hq (Finset.mem_Icc.mp hj).2
    simp only [hW, ↓reduceIte, errScale, hjg, ← pow_add]
  · simp only [hW, ↓reduceIte, map_zero, mul_zero]

/-- The scalar is Good, uniformly in `W`. -/
theorem good_errScale {α : Ω F} {cα : ℕ} (hα : Good L cα α) (n g W : ℕ) :
    Good L (q F ^ g * cα * q F ^ n) (errScale α n g W) := by
  unfold errScale
  split_ifs with hW
  · refine (hα.pow (q F ^ n * W)).mono ?_
    calc q F ^ n * W * cα ≤ q F ^ n * q F ^ g * cα :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hW)
      _ = q F ^ g * cα * q F ^ n := by ring
  · exact Good.zero _

theorem ukt'Ω_errPolyΩ {α : Ω F} {cα : ℕ} (hα : Good L cα α) (N Q : Polynomial (A F))
    (h₀ g d : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) :
    UKT'Ω L (h₀ + d) d (fun n => Qtot Q n g) 1 (q F ^ g) (coeffBound N + g * coeffBound Q)
      (fun n => errPolyΩ α N Q n g) := by
  obtain ⟨c, h⟩ := ukt'_errPoly (F := F) N Q h₀ g d hQ
  refine ⟨q F ^ g * cα + c, fun n hn => ?_⟩
  refine ((h n hn).scaleΩ (errScale α n g) (good_errScale hα n g)
    (fun r W => coeff_errPolyΩ α N Q n g r W)).mono le_rfl (le_of_eq ?_) le_rfl
  ring

/-- The twisted coefficient `c ↦ c^{q^r}` as a constant of `Ω[S]`. -/
def twistCoeffΩ (r : ℕ) : A F →+* Polynomial (Ω F) :=
  (Polynomial.mapRingHom (algebraMap (KInf F) (Ω F))).comp (twistCoeff r)

theorem twistCoeffΩ_apply (r : ℕ) (c : A F) :
    twistCoeffΩ r c =
      Polynomial.C (algebraMap (A F) (Ω F) (twEval r (c.map (algebraMap F (A F))))) := by
  rw [twistCoeffΩ, RingHom.comp_apply, twistCoeff_apply, coe_mapRingHom, map_C, algebraMap_AΩ]

/-- ** at algebraic arguments.** Same shape as `exists_expansion'`, for the
early-error polynomials `errPolyΩ (α i)` of Good L arguments `α i`. -/
theorem exists_expansionΩ' {t : ℕ} (α : Fin t → Ω F) {cα : ℕ} (hα : ∀ i, Good L cα (α i))
    (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F))
    (h₀ g d D : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (P : MvPolynomial (Fin t) (A F))
    (hP : P.totalDegree ≤ D) {cdeg cbN : ℕ} (hcdeg : ∀ m, (P.coeff m).natDegree ≤ cdeg)
    (hcbN : ∀ i, coeffBound (N i) ≤ cbN) :
    UKT'Ω L (h₀ + d) d (fun n => Qtot Q n g) D (D * q F ^ g)
      (expDeg F D g cdeg cbN (coeffBound Q))
      (fun n r => MvPolynomial.eval₂ (twistCoeffΩ r)
        (fun i => errPolyΩ (α i) (N i) Q n g r) P) := by
  classical
  set K := carryDeg F (D * q F ^ g)
  set TE := cbN + g * coeffBound Q
  have hE (i : Fin t) : UKT'Ω L (h₀ + d) d (fun n => Qtot Q n g) 1 (q F ^ g) TE
      (fun n => errPolyΩ (α i) (N i) Q n g) :=
    (ukt'Ω_errPolyΩ (hα i) (N i) Q h₀ g d hQ).mono le_rfl (by
      have := hcbN i; simp only [TE]; omega)
  have hQd (n : ℕ) := natDegree_Qtot_le Q n g
  have hQc (n : ℕ) := coeffDegLE_Qtot (F := F) Q n g
  have hmon : ∀ s ∈ P.support, UKT'Ω L (h₀ + d) d (fun n => Qtot Q n g) D (D * q F ^ g)
      (expDeg F D g cdeg cbN (coeffBound Q))
      (fun n r => twistCoeffΩ r (P.coeff s) *
        ∏ i ∈ s.support, errPolyΩ (α i) (N i) Q n g r ^ s i) := by
    intro s hs
    have hdeg : ∑ i ∈ s.support, s i ≤ D := by
      have := (MvPolynomial.le_totalDegree hs).trans hP
      simpa [Finsupp.sum] using this
    have hc : UKT'Ω L (h₀ + d) d (fun n => Qtot Q n g) 0 0 cdeg
        (fun _ r => twistCoeffΩ r (P.coeff s)) := by
      have h := UKT'Ω.const (L := L) (n₀ := h₀ + d) (d := d) (Qs := fun n => Qtot Q n g)
        (T₀ := cdeg) (H₀ := 0) (Φ₀ := (P.coeff s).map (algebraMap F (A F)))
        (by rw [natDegree_map_eq_of_injective (algebraMap F (A F)).injective]; exact hcdeg s)
        (fun i => by simp [coeff_map])
      simpa only [twistCoeffΩ_apply] using h
    have hpow (i : Fin t) (hi : i ∈ s.support) :
        UKT'Ω L (h₀ + d) d (fun n => Qtot Q n g) (s i * 1) (s i * q F ^ g)
          (s i * TE + s i * K) (fun n r => errPolyΩ (α i) (N i) Q n g r ^ s i) :=
      (hE i).pow (s i) (by
        have : s i ≤ D := (Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) hi).trans hdeg
        exact Nat.mul_le_mul_right _ this)
    have hMsum : ∑ i ∈ s.support, s i * q F ^ g ≤ D * q F ^ g := by
      rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hdeg
    have hp := UKT'Ω.prod (n₀ := h₀ + d) (d := d) (Qs := fun n => Qtot Q n g) s.support
      (ℓ := fun i => s i * 1) (M := fun i => s i * q F ^ g) (T := fun i => s i * TE + s i * K)
      (f := fun i n r => errPolyΩ (α i) (N i) Q n g r ^ s i) hpow hMsum
    have hcard : s.support.card ≤ ∑ i ∈ s.support, s i := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    have hm := hc.mul hp (Mx := D * q F ^ g) (by rw [zero_add]; exact hMsum)
    have hr := hm.raise (ℓ' := D) (by simpa using hdeg) hQd hQc
    refine hr.mono (by rw [zero_add]; exact hMsum) ?_
    have hsumT : ∑ i ∈ s.support, (s i * TE + s i * K) = (∑ i ∈ s.support, s i) * (TE + K) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    have hk := hdeg
    set k := ∑ i ∈ s.support, s i
    have hTQ : (D - (0 + ∑ i ∈ s.support, s i * 1)) * (g * coeffBound Q) ≤ D * (g * coeffBound Q) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    rw [hsumT]
    unfold expDeg
    have e1 : k * (TE + K) ≤ D * TE + D * K := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_right _ hk
    have e2 : s.support.card * K ≤ D * K := Nat.mul_le_mul_right _ (hcard.trans hk)
    simp only [TE, K] at e1 e2 ⊢
    linarith
  have h := UKT'Ω.sum P.support hmon
  have heq : (fun n r => MvPolynomial.eval₂ (twistCoeffΩ r)
      (fun i => errPolyΩ (α i) (N i) Q n g r) P) =
      fun n r => ∑ s ∈ P.support,
        twistCoeffΩ r (P.coeff s) * ∏ i ∈ s.support, errPolyΩ (α i) (N i) Q n g r ^ s i := by
    funext n r
    rw [MvPolynomial.eval₂_eq]
  rw [heq]
  exact h

end

end Carlitz
