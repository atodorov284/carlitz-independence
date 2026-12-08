module

public import CarlitzIndependence.Algebraic.A11TwFrac
public import CarlitzIndependence.Algebraic.AlgExpansion

@[expose] public section

/-! # `η`-kernel-twisted families

Port of the kernel-twisted layer (`AlgExpansion`: `IsKTΩ`, `UKT'Ω`) to `η`-twisted fractions:
`IsKTηΩ E n d ℓ T H M Qt f` says every coefficient of `S^W` of `f r`, times `Q_r^ℓ`, is
`K_{W,r}(n) · v_W(r)` with `v_W` an `η`-twisted fraction (`TwFracηΩ E`). Products of two
`η`-sums use the structure constants (`TwFracηΩ.mul`, degree `+ E.Tc`); the carry factors and
`Q`-powers are `θ`-polynomials (`TwFracηΩ.mul_twA`, `TwFracηΩ.div_A`) and cost nothing extra.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ

variable {L : IntermediateField (k F) (Ω F)} {E : EtaBasis L}

namespace TwFracηΩ

variable {T H : ℕ} {v : ℕ → Ω F}

/-- Multiplication by a `θ`-twisted `A`-polynomial `Φ(θ^{q^r})`. -/
theorem mul_twA (h : TwFracηΩ E T H v) {Φ : Polynomial (A F)} {TQ HQ : ℕ}
    (hT : Φ.natDegree ≤ TQ) (hH : CoeffDegLE HQ Φ) :
    TwFracηΩ E (T + TQ) (H + HQ) (fun r => v r * algebraMap (A F) (Ω F) (twEval r Φ)) := by
  obtain ⟨Ψ, b, hb, hbd, hΨd, hΨc, hv⟩ := h
  set ι := algebraMap (A F) (Ω F)
  refine ⟨fun l => Ψ l * Φ.map ι, b, hb, hbd.trans (by omega), fun l => (natDegree_mul_le).trans
    (by have := (natDegree_map_le (f := ι) (p := Φ)); have := hΨd l; omega), fun l i => ?_,
    fun r => ?_⟩
  · rw [coeff_mul]
    exact Good.sum _ fun y _ => (hΨc l y.1).mul (by rw [coeff_map]; exact Good.algebraMap_A (hH y.2))
  · show v r * ι (twEval r Φ) = _
    rw [hv, algebraMap_twEval, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [twEvalΩ, eval_mul]
    ring

/-- Division by `0 ≠ V ∈ A`. -/
theorem div_A (h : TwFracηΩ E T H v) {V : A F} (hV : V ≠ 0) {HV : ℕ} (hVd : V.natDegree ≤ HV) :
    TwFracηΩ E T (H + HV) (fun r => v r / algebraMap (A F) (Ω F) V) := by
  obtain ⟨Ψ, b, hb, hbd, hΨd, hΨc, hv⟩ := h
  refine ⟨Ψ, b * V, mul_ne_zero hb hV, (natDegree_mul_le).trans (by omega), hΨd,
    fun l i => (hΨc l i).mono (by omega), fun r => ?_⟩
  show v r / _ = _
  rw [hv, map_mul, div_div]

/-- `θ`-twisted `A`-polynomials are `η`-twisted fractions. -/
theorem ofA {Φ : Polynomial (A F)} {TQ HQ : ℕ} (hT : Φ.natDegree ≤ TQ) (hH : CoeffDegLE HQ Φ) :
    TwFracηΩ E (TQ + E.Tc) HQ (fun r => algebraMap (A F) (Ω F) (twEval r Φ)) :=
  TwFracηΩ.ofTwFracΩ (TwFracΩ.ofA hT hH)

end TwFracηΩ

/-- `η`-kernel-twisted families. -/
def IsKTηΩ (E : EtaBasis L) (n d ℓ T H M : ℕ) (Qt : Polynomial (A F))
    (f : ℕ → Polynomial (Ω F)) : Prop :=
  (∀ r ≤ d, ∀ W, M < W → (f r).coeff W = 0) ∧
  ∃ v : ℕ → ℕ → Ω F, ∀ W ≤ M, TwFracηΩ E T H (v W) ∧
    ∀ r ≤ d, QtwΩ Qt r ^ ℓ * (f r).coeff W = algebraMap (A F) (Ω F) (Kcan r n W) * v W r

variable {n d : ℕ} {Qt : Polynomial (A F)}

theorem IsKTηΩ.mono {ℓ T H M T' H' M' : ℕ} {f : ℕ → Polynomial (Ω F)}
    (h : IsKTηΩ E n d ℓ T H M Qt f) (hT : T ≤ T') (hH : H ≤ H') (hM : M ≤ M') :
    IsKTηΩ E n d ℓ T' H' M' Qt f := by
  obtain ⟨hz, v, hv⟩ := h
  refine ⟨fun r hr W hW => hz r hr W (by omega), fun W r => if W ≤ M then v W r else 0,
    fun W _ => ?_⟩
  by_cases hWM : W ≤ M
  · simp only [hWM, ↓reduceIte]
    exact ⟨(hv W hWM).1.mono hT hH, (hv W hWM).2⟩
  · simp only [hWM, ↓reduceIte]
    refine ⟨TwFracηΩ.zero _ _, fun r hr => ?_⟩
    rw [hz r hr W (by omega), mul_zero, mul_zero]

/-- An `IsKTΩ` family is an `IsKTηΩ` family. -/
theorem IsKTΩ.toη {ℓ T H M : ℕ} {f : ℕ → Polynomial (Ω F)} (h : IsKTΩ L n d ℓ T H M Qt f) :
    IsKTηΩ E n d ℓ (T + E.Tc) H M Qt f := by
  obtain ⟨hz, v, hv⟩ := h
  exact ⟨hz, v, fun W hW => ⟨TwFracηΩ.ofTwFracΩ (hv W hW).1, (hv W hW).2⟩⟩

/-- Multiplying an `IsKTΩ` family by the twisted basis element `η_l^{q^r}`. -/
theorem IsKTΩ.mul_eta {ℓ T H M : ℕ} {f : ℕ → Polynomial (Ω F)} (h : IsKTΩ L n d ℓ T H M Qt f)
    (l : Fin E.m) :
    IsKTηΩ E n d ℓ T H M Qt (fun r => Polynomial.C (E.η l ^ (q F ^ r)) * f r) := by
  classical
  obtain ⟨hz, v, hv⟩ := h
  refine ⟨fun r hr W hW => by rw [coeff_C_mul, hz r hr W hW, mul_zero],
    fun W r => E.η l ^ (q F ^ r) * v W r, fun W hW => ⟨?_, fun r hr => ?_⟩⟩
  · obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hvW⟩ := (hv W hW).1
    refine ⟨fun l' => if l' = l then Φ else 0, b, hb, hbd, fun l' => ?_, fun l' i => ?_,
      fun r => ?_⟩
    · dsimp only; split_ifs <;> simp [hΦd]
    · dsimp only; split_ifs
      · exact hΦc i
      · simpa using Good.zero (F := F) (L := L) H
    · show E.η l ^ q F ^ r * v W r = _
      rw [hvW r, Finset.sum_eq_single l (fun l' _ h => by simp [h, twEvalΩ]) (by simp)]
      simp only [↓reduceIte]
      ring
  · rw [coeff_C_mul, mul_left_comm, (hv W hW).2 r hr]
    ring

theorem IsKTηΩ.succ {ℓ T H M TQ HQ : ℕ} {f : ℕ → Polynomial (Ω F)}
    (h : IsKTηΩ E n d ℓ T H M Qt f) (hQd : Qt.natDegree ≤ TQ) (hQc : CoeffDegLE HQ Qt) :
    IsKTηΩ E n d (ℓ + 1) (T + TQ) (H + HQ) M Qt f := by
  obtain ⟨hz, v, hv⟩ := h
  refine ⟨hz, fun W r => v W r * QtwΩ Qt r, fun W hW =>
    ⟨(hv W hW).1.mul_twA hQd hQc, fun r hr => ?_⟩⟩
  rw [pow_succ, mul_comm (QtwΩ Qt r ^ ℓ), mul_assoc, (hv W hW).2 r hr]
  ring

theorem IsKTηΩ.add_ell {ℓ T H M TQ HQ : ℕ} {f : ℕ → Polynomial (Ω F)}
    (h : IsKTηΩ E n d ℓ T H M Qt f) (hQd : Qt.natDegree ≤ TQ) (hQc : CoeffDegLE HQ Qt) (k : ℕ) :
    IsKTηΩ E n d (ℓ + k) (T + k * TQ) (H + k * HQ) M Qt f := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := ih.succ hQd hQc
    rw [show T + (k + 1) * TQ = T + k * TQ + TQ by ring,
      show H + (k + 1) * HQ = H + k * HQ + HQ by ring]
    exact this

theorem IsKTηΩ.const {T H : ℕ} {Φ₀ : Polynomial (A F)} (hT : Φ₀.natDegree ≤ T)
    (hH : CoeffDegLE H Φ₀) :
    IsKTηΩ E n d 0 (T + E.Tc) H 0 Qt
      (fun r => Polynomial.C (algebraMap (A F) (Ω F) (twEval r Φ₀))) :=
  (IsKTΩ.const (L := L) hT hH).toη

theorem IsKTηΩ.add {ℓ T₁ T₂ H₁ H₂ M₁ M₂ : ℕ} {f g : ℕ → Polynomial (Ω F)}
    (hf : IsKTηΩ E n d ℓ T₁ H₁ M₁ Qt f) (hg : IsKTηΩ E n d ℓ T₂ H₂ M₂ Qt g) :
    IsKTηΩ E n d ℓ (max T₁ T₂) (H₁ + H₂) (max M₁ M₂) Qt (fun r => f r + g r) := by
  have hf' := hf.mono (le_refl T₁) (le_refl H₁) (le_max_left M₁ M₂)
  have hg' := hg.mono (le_refl T₂) (le_refl H₂) (le_max_right M₁ M₂)
  obtain ⟨hzf, v, hv⟩ := hf'
  obtain ⟨hzg, w, hw⟩ := hg'
  refine ⟨fun r hr W hW => by rw [coeff_add, hzf r hr W hW, hzg r hr W hW, add_zero],
    fun W r => v W r + w W r, fun W hW => ⟨(hv W hW).1.add (hw W hW).1, fun r hr => ?_⟩⟩
  rw [coeff_add, mul_add, (hv W hW).2 r hr, (hw W hW).2 r hr, mul_add]

theorem IsKTηΩ.sum {ι : Type*} (s : Finset ι) {ℓ T H M : ℕ} {f : ι → ℕ → Polynomial (Ω F)}
    (hf : ∀ i ∈ s, IsKTηΩ E n d ℓ T H M Qt (f i)) :
    IsKTηΩ E n d ℓ T (s.card * H) M Qt (fun r => ∑ i ∈ s, f i r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun r _ W _ => by simp, fun _ _ => 0, fun W _ => ⟨TwFracηΩ.zero _ _, fun r _ => ?_⟩⟩
    simp
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, max_self] at h ⊢
    exact h.mono le_rfl (by ring_nf; omega) le_rfl

/-- Products with the sharp carrying degree (plus `E.Tc` for the structure constants). -/
theorem IsKTηΩ.mul' {ℓ₁ ℓ₂ T₁ T₂ H₁ H₂ M₁ M₂ : ℕ} {f g : ℕ → Polynomial (Ω F)}
    (hf : IsKTηΩ E n d ℓ₁ T₁ H₁ M₁ Qt f) (hg : IsKTηΩ E n d ℓ₂ T₂ H₂ M₂ Qt g) {Mx : ℕ}
    (hMx : M₁ + M₂ ≤ Mx) :
    IsKTηΩ E n d (ℓ₁ + ℓ₂) (T₁ + T₂ + E.Tc + carryDeg F Mx)
      ((M₁ + M₂ + 1) * ((E.m * E.m + 1) * (H₁ + H₂) + 2 * carryBound F n (M₁ + M₂)))
      (M₁ + M₂) Qt (fun r => f r * g r) := by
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
    ι (twEval r (U x.1 x.2)) / ι (V x.1 x.2), fun W hW => ⟨?_, ?_⟩⟩
  · rw [hcoeff r hr W]
    apply Finset.sum_eq_zero
    intro x hx
    simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    omega
  · have hcard : (S W).card ≤ M + 1 :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.Nat.card_antidiagonal]; omega)
    have hterm : ∀ x ∈ S W, TwFracηΩ E (T₁ + T₂ + E.Tc + carryDeg F Mx)
        ((E.m * E.m + 1) * (H₁ + H₂) + 2 * carryBound F n M)
        (fun r => v x.1 r * w x.2 r * ι (twEval r (U x.1 x.2)) / ι (V x.1 x.2)) := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hcb : carryBound F n (x.1 + x.2) ≤ carryBound F n M := carryBound_mono n (by omega)
      have hvw := (hv x.1 hx.2.1).1.mul (hw x.2 hx.2.2).1
      have h1 := (hvw.mul_twA ((hUd _ _).trans (carryDeg_mono (show x.1 + x.2 ≤ Mx by
        rw [hx.1]; omega))) ((hUc _ _).mono hcb)).div_A (hV x.1 x.2) ((hVd _ _).trans hcb)
      exact h1.mono le_rfl (by ring_nf; omega)
    exact (TwFracηΩ.sum (S W) hterm).mono le_rfl (Nat.mul_le_mul_right _ hcard)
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

/-- `UKT'` for `η`-kernel-twisted families. -/
def UKTηΩ (E : EtaBasis L) (n₀ d : ℕ) (Qt : ℕ → Polynomial (A F)) (ℓ M T : ℕ)
    (f : ℕ → ℕ → Polynomial (Ω F)) : Prop :=
  ∃ c, ∀ n ≥ n₀, IsKTηΩ E n d ℓ T (c * q F ^ n) M (Qt n) (f n)

variable {n₀ : ℕ} {Qs : ℕ → Polynomial (A F)}

theorem UKTηΩ.mono {ℓ M T M' T' : ℕ} {f : ℕ → ℕ → Polynomial (Ω F)}
    (h : UKTηΩ E n₀ d Qs ℓ M T f) (hM : M ≤ M') (hT : T ≤ T') : UKTηΩ E n₀ d Qs ℓ M' T' f := by
  obtain ⟨c, h⟩ := h
  exact ⟨c, fun n hn => (h n hn).mono hT le_rfl hM⟩

theorem UKT'Ω.toη {ℓ M T : ℕ} {f : ℕ → ℕ → Polynomial (Ω F)} (h : UKT'Ω L n₀ d Qs ℓ M T f) :
    UKTηΩ E n₀ d Qs ℓ M (T + E.Tc) f := by
  obtain ⟨c, h⟩ := h
  exact ⟨c, fun n hn => (h n hn).toη⟩

theorem UKT'Ω.mul_eta {ℓ M T : ℕ} {f : ℕ → ℕ → Polynomial (Ω F)} (h : UKT'Ω L n₀ d Qs ℓ M T f)
    (l : Fin E.m) :
    UKTηΩ E n₀ d Qs ℓ M T (fun n r => Polynomial.C (E.η l ^ (q F ^ r)) * f n r) := by
  obtain ⟨c, h⟩ := h
  exact ⟨c, fun n hn => (h n hn).mul_eta l⟩

theorem UKTηΩ.add {ℓ M T : ℕ} {f g : ℕ → ℕ → Polynomial (Ω F)} (hf : UKTηΩ E n₀ d Qs ℓ M T f)
    (hg : UKTηΩ E n₀ d Qs ℓ M T g) : UKTηΩ E n₀ d Qs ℓ M T (fun n r => f n r + g n r) := by
  obtain ⟨c₁, hf⟩ := hf
  obtain ⟨c₂, hg⟩ := hg
  refine ⟨c₁ + c₂, fun n hn => ?_⟩
  have h := (hf n hn).add (hg n hn)
  simp only [max_self] at h
  exact h.mono le_rfl (by rw [add_mul]) le_rfl

theorem UKTηΩ.mul {ℓ₁ ℓ₂ M₁ M₂ T₁ T₂ Mx : ℕ} {f g : ℕ → ℕ → Polynomial (Ω F)}
    (hf : UKTηΩ E n₀ d Qs ℓ₁ M₁ T₁ f) (hg : UKTηΩ E n₀ d Qs ℓ₂ M₂ T₂ g) (hMx : M₁ + M₂ ≤ Mx) :
    UKTηΩ E n₀ d Qs (ℓ₁ + ℓ₂) (M₁ + M₂) (T₁ + T₂ + E.Tc + carryDeg F Mx)
      (fun n r => f n r * g n r) := by
  obtain ⟨c₁, hf⟩ := hf
  obtain ⟨c₂, hg⟩ := hg
  refine ⟨(M₁ + M₂ + 1) * ((E.m * E.m + 1) * (c₁ + c₂) +
    2 * ((M₁ + M₂) * q F ^ (2 * (M₁ + M₂) + 1))), fun n hn => ?_⟩
  refine ((hf n hn).mul' (hg n hn) hMx).mono le_rfl (le_of_eq ?_) le_rfl
  unfold carryBound
  rw [show n + 2 * (M₁ + M₂) + 1 = (2 * (M₁ + M₂) + 1) + n by ring, pow_add]
  ring

theorem UKTηΩ.sum {ι : Type*} (s : Finset ι) {ℓ M T : ℕ} {f : ι → ℕ → ℕ → Polynomial (Ω F)}
    (hf : ∀ i ∈ s, UKTηΩ E n₀ d Qs ℓ M T (f i)) :
    UKTηΩ E n₀ d Qs ℓ M T (fun n r => ∑ i ∈ s, f i n r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun n _ => ?_⟩
    simpa using IsKTηΩ.sum (E := E) (n := n) (d := d) (Qt := Qs n) (ℓ := ℓ) (T := T) (H := 0)
      (M := M) (∅ : Finset ι) (f := fun _ _ => 0) (by simp)
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha] at h ⊢
    exact h

theorem UKTηΩ.raise {ℓ ℓ' M T TQ cQ : ℕ} {f : ℕ → ℕ → Polynomial (Ω F)}
    (h : UKTηΩ E n₀ d Qs ℓ M T f) (hℓ : ℓ ≤ ℓ') (hQd : ∀ n, (Qs n).natDegree ≤ TQ)
    (hQc : ∀ n, CoeffDegLE (cQ * q F ^ n) (Qs n)) :
    UKTηΩ E n₀ d Qs ℓ' M (T + (ℓ' - ℓ) * TQ) f := by
  obtain ⟨c, h⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  refine ⟨c + k * cQ, fun n hn => ?_⟩
  rw [Nat.add_sub_cancel_left]
  refine ((h n hn).add_ell (hQd n) (hQc n) k).mono le_rfl (le_of_eq ?_) le_rfl
  ring

theorem UKTηΩ.const {H₀ T₀ : ℕ} {Φ₀ : Polynomial (A F)} (hT : Φ₀.natDegree ≤ T₀)
    (hH : CoeffDegLE H₀ Φ₀) :
    UKTηΩ E n₀ d Qs 0 0 (T₀ + E.Tc)
      (fun _ r => Polynomial.C (algebraMap (A F) (Ω F) (twEval r Φ₀))) :=
  (UKT'Ω.const (L := L) (n₀ := n₀) (d := d) (Qs := Qs) hT hH).toη

theorem UKTηΩ.one : UKTηΩ E n₀ d Qs 0 0 E.Tc (fun _ _ => (1 : Polynomial (Ω F))) := by
  simpa using (UKT'Ω.one (L := L) (n₀ := n₀) (d := d) (Qs := Qs)).toη (E := E)

theorem UKTηΩ.pow {ℓ M T Mx : ℕ} {f : ℕ → ℕ → Polynomial (Ω F)} (h : UKTηΩ E n₀ d Qs ℓ M T f)
    (k : ℕ) (hMx : k * M ≤ Mx) :
    UKTηΩ E n₀ d Qs (k * ℓ) (k * M) (E.Tc + k * (T + E.Tc + carryDeg F Mx))
      (fun n r => f n r ^ k) := by
  induction k with
  | zero => simpa using UKTηΩ.one (E := E) (n₀ := n₀) (d := d) (Qs := Qs)
  | succ k ih =>
    have ih' := ih (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ k)) hMx)
    have hk : k * M + M ≤ Mx := by
      have e : k * M + M = (k + 1) * M := by ring
      rw [e]; exact hMx
    have := ih'.mul h (Mx := Mx) hk
    simp only [← pow_succ] at this
    rw [show (k + 1) * ℓ = k * ℓ + ℓ by ring, show (k + 1) * M = k * M + M by ring]
    exact this.mono le_rfl (le_of_eq (by ring))

theorem UKTηΩ.prod {ι : Type*} (s : Finset ι) {ℓ M T : ι → ℕ} {Mx : ℕ}
    {f : ι → ℕ → ℕ → Polynomial (Ω F)} (hf : ∀ i ∈ s, UKTηΩ E n₀ d Qs (ℓ i) (M i) (T i) (f i))
    (hMx : ∑ i ∈ s, M i ≤ Mx) :
    UKTηΩ E n₀ d Qs (∑ i ∈ s, ℓ i) (∑ i ∈ s, M i)
      (E.Tc + ∑ i ∈ s, (T i + E.Tc + carryDeg F Mx)) (fun n r => ∏ i ∈ s, f i n r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UKTηΩ.one (E := E) (n₀ := n₀) (d := d) (Qs := Qs)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hMx
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (by omega)
    have h := (hf a (Finset.mem_insert_self a s)).mul ih' (Mx := Mx) (by omega)
    simp only [Finset.prod_insert ha, Finset.sum_insert ha] at h ⊢
    refine h.mono le_rfl (le_of_eq ?_)
    ring

end

end Carlitz
