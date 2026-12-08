module

public import CarlitzIndependence.Algebraic.A11Order

@[expose] public section

/-! # `η`-twisted fractions

An `η`-basis (`EtaBasis`) is a finite family `η_l ∈ L`, Good of height `Hη`, with structure
constants in `A` (`η_l η_{l'} = ∑_n c_{l l' n} η_n`, `1 = ∑_n e_n η_n`), e.g. an `A`-basis of an
order `B` (`A11Order`). An `η`-twisted fraction (`TwFracηΩ`) is
`v r = (∑_l Φ_l(θ^{q^r}) η_l^{q^r}) / b` with `Φ_l ∈ Ω[U]` Good and `r`-independent, `b ∈ A`.
These are closed under sums and products (`TwFracηΩ.add`, `.mul`) and contain the twisted
fractions of `Good` (`TwFracηΩ.ofTwFracΩ`). For `η = (1)` they are exactly `TwFracΩ`.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] algebraAΩ algebraFΩ

/-- `F → Ω` through `A`. -/
def ψFΩ : F →+* Ω F := (algebraMap (A F) (Ω F)).comp Polynomial.C

/-- `a ∈ A = F[θ]` as a polynomial in `U` over `Ω` (constant coefficients). -/
def aPolyΩ (a : A F) : Polynomial (Ω F) := a.map (ψFΩ (F := F))

omit [Fintype F] in
theorem algebraMap_A_eq_eval₂ (a : A F) :
    algebraMap (A F) (Ω F) a = a.eval₂ (ψFΩ (F := F)) thetaΩ := by
  have : algebraMap (A F) (Ω F) = eval₂RingHom (ψFΩ (F := F)) thetaΩ :=
    Polynomial.ringHom_ext (fun c => by simp [ψFΩ]) (by simp [thetaΩ])
  rw [this]; rfl

/-- `a(θ^{q^r}) = a^{q^r}` for `a ∈ A`. -/
theorem twEvalΩ_aPoly (r : ℕ) (a : A F) :
    twEvalΩ r (aPolyΩ a) = algebraMap (A F) (Ω F) a ^ (q F ^ r) := by
  set φ : Ω F →+* Ω F := (omegaFrobenius (F := F) r).toRingHom
  have hφ : ∀ x, φ x = x ^ (q F ^ r) := fun x => omegaFrobenius_apply r x
  have h := Polynomial.hom_eval₂ a (ψFΩ (F := F)) φ thetaΩ
  have hc : φ.comp (ψFΩ (F := F)) = ψFΩ := RingHom.ext fun c => by
    rw [RingHom.comp_apply, hφ, ψFΩ, RingHom.comp_apply, ← map_pow, ← map_pow,
      show c ^ q F ^ r = c from FiniteField.pow_card_pow r c]
  rw [hc, hφ, hφ] at h
  rw [twEvalΩ, aPolyΩ, eval_map, algebraMap_A_eq_eval₂, h]

omit [Fintype F] in
theorem natDegree_aPoly_le (a : A F) : (aPolyΩ a).natDegree ≤ a.natDegree := natDegree_map_le

omit [Fintype F] in
theorem good_coeff_aPoly {L : IntermediateField (k F) (Ω F)} (a : A F) (i : ℕ) :
    Good L 0 ((aPolyΩ a).coeff i) := by
  rw [aPolyΩ, coeff_map]
  exact Good.algebraMap_A (by simp)

variable (L : IntermediateField (k F) (Ω F))

/-- An `η`-basis with structure constants in `A`. -/
structure EtaBasis where
  m : ℕ
  η : Fin m → Ω F
  Hη : ℕ
  good : ∀ l, Good L Hη (η l)
  c : Fin m → Fin m → Fin m → A F
  hc : ∀ l l', η l * η l' = ∑ n, algebraMap (A F) (Ω F) (c l l' n) * η n
  e : Fin m → A F
  he : (1 : Ω F) = ∑ n, algebraMap (A F) (Ω F) (e n) * η n
  Tc : ℕ
  hcdeg : ∀ l l' n, (c l l' n).natDegree ≤ Tc
  hedeg : ∀ n, (e n).natDegree ≤ Tc

variable {L}

/-- **`η`-twisted fractions** `v r = (∑_l Φ_l(θ^{q^r}) η_l^{q^r}) / b`. -/
def TwFracηΩ (E : EtaBasis L) (T H : ℕ) (v : ℕ → Ω F) : Prop :=
  ∃ (Φ : Fin E.m → Polynomial (Ω F)) (b : A F), b ≠ 0 ∧ b.natDegree ≤ H ∧
    (∀ l, (Φ l).natDegree ≤ T) ∧ (∀ l i, Good L H ((Φ l).coeff i)) ∧
    ∀ r, v r = (∑ l, twEvalΩ r (Φ l) * E.η l ^ (q F ^ r)) / algebraMap (A F) (Ω F) b

namespace TwFracηΩ

variable {E : EtaBasis L} {T T' H H' : ℕ} {v v' : ℕ → Ω F}

theorem mono (h : TwFracηΩ E T H v) (hT : T ≤ T') (hH : H ≤ H') : TwFracηΩ E T' H' v := by
  obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hv⟩ := h
  exact ⟨Φ, b, hb, hbd.trans hH, fun l => (hΦd l).trans hT, fun l i => (hΦc l i).mono hH, hv⟩

theorem zero (T H : ℕ) : TwFracηΩ E T H (fun _ => 0) :=
  ⟨fun _ => 0, 1, one_ne_zero, by simp, fun _ => by simp,
    fun _ i => by simpa using Good.zero (F := F) (L := L) H, fun _ => by simp [twEvalΩ]⟩

theorem add (h : TwFracηΩ E T H v) (h' : TwFracηΩ E T' H' v') :
    TwFracηΩ E (max T T') (H + H') (fun r => v r + v' r) := by
  obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hv⟩ := h
  obtain ⟨Ψ, c, hc, hcd, hΨd, hΨc, hw⟩ := h'
  set ι := algebraMap (A F) (Ω F)
  refine ⟨fun l => C (ι c) * Φ l + C (ι b) * Ψ l, b * c, mul_ne_zero hb hc,
    (natDegree_mul_le).trans (by omega), fun l => (natDegree_add_le _ _).trans
      (max_le_max ((natDegree_C_mul_le _ _).trans (hΦd l)) ((natDegree_C_mul_le _ _).trans
        (hΨd l))), fun l i => ?_, fun r => ?_⟩
  · rw [coeff_add, coeff_C_mul, coeff_C_mul]
    refine Good.add ?_ ?_
    · rw [add_comm H H']
      exact ((Good.algebraMap_A hcd).mul (hΦc l i)).mono (by omega)
    · exact (Good.algebraMap_A hbd).mul (hΨc l i)
  · have hb' : ι b ≠ 0 := algebraMap_AΩ_ne_zero hb
    have hc' : ι c ≠ 0 := algebraMap_AΩ_ne_zero hc
    show v r + v' r = _
    rw [hv, hw]
    rw [div_add_div _ _ hb' hc', map_mul]
    congr 1
    simp only [twEvalΩ, eval_add, eval_mul, eval_C, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring

theorem smul_good {s : Ω F} {Hs : ℕ} (hs : Good L Hs s) (h : TwFracηΩ E T H v) :
    TwFracηΩ E T (Hs + H) (fun r => s * v r) := by
  obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hv⟩ := h
  refine ⟨fun l => C s * Φ l, b, hb, hbd.trans (by omega),
    fun l => (natDegree_C_mul_le _ _).trans (hΦd l), fun l i => ?_, fun r => ?_⟩
  · rw [coeff_C_mul]; exact hs.mul (hΦc l i)
  · show s * v r = _
    rw [hv]
    simp only [twEvalΩ, eval_mul, eval_C]
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring

theorem sum {ι : Type*} (s : Finset ι) {T H : ℕ} {v : ι → ℕ → Ω F}
    (hv : ∀ i ∈ s, TwFracηΩ E T H (v i)) :
    TwFracηΩ E T (s.card * H) (fun r => ∑ i ∈ s, v i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TwFracηΩ.zero (E := E) T 0
  | insert a s ha ih =>
    have h := (hv a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    exact h.mono (by simp) (by ring_nf; omega)

/-- The products of twisted basis elements, via the structure constants. -/
theorem eta_pow_mul (r : ℕ) (l l' : Fin E.m) :
    E.η l ^ (q F ^ r) * E.η l' ^ (q F ^ r) =
      ∑ n, twEvalΩ r (aPolyΩ (E.c l l' n)) * E.η n ^ (q F ^ r) := by
  rw [← mul_pow, E.hc, ← omegaFrobenius_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, omegaFrobenius_apply, omegaFrobenius_apply, twEvalΩ_aPoly]

theorem mul (h : TwFracηΩ E T H v) (h' : TwFracηΩ E T' H' v') :
    TwFracηΩ E (T + T' + E.Tc) (E.m * E.m * (H + H') + (H + H')) (fun r => v r * v' r) := by
  obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hv⟩ := h
  obtain ⟨Ψ, c, hc, hcd, hΨd, hΨc, hw⟩ := h'
  set ι := algebraMap (A F) (Ω F)
  let Ξ : Fin E.m → Polynomial (Ω F) := fun n => ∑ ll : Fin E.m × Fin E.m,
    Φ ll.1 * Ψ ll.2 * aPolyΩ (E.c ll.1 ll.2 n)
  refine ⟨Ξ, b * c, mul_ne_zero hb hc, (natDegree_mul_le).trans (by omega), fun n => ?_,
    fun n i => ?_, fun r => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun ll _ => ?_
    refine (natDegree_mul_le).trans ?_
    have := natDegree_mul_le (p := Φ ll.1) (q := Ψ ll.2)
    have h3 := (natDegree_aPoly_le (E.c ll.1 ll.2 n)).trans (E.hcdeg ll.1 ll.2 n)
    have := hΦd ll.1; have := hΨd ll.2
    omega
  · rw [finsetSum_coeff]
    refine (Good.sum (H := H + H') _ fun ll _ => ?_).mono (by omega)
    rw [coeff_mul]
    refine Good.sum _ fun x _ => ?_
    refine (Good.mul (H := H + H') (H' := 0) ?_ (good_coeff_aPoly (L := L) _ x.2)).mono
      (by omega)
    rw [coeff_mul]
    exact Good.sum _ fun y _ => (hΦc ll.1 y.1).mul (hΨc ll.2 y.2)
  · show v r * v' r = _
    rw [hv, hw, div_mul_div_comm, map_mul]
    congr 1
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    simp only [Ξ, twEvalΩ, eval_finsetSum, eval_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ll _ => ?_
    have := eta_pow_mul (E := E) r ll.1 ll.2
    simp only [twEvalΩ] at this
    calc eval (thetaΩ ^ q F ^ r) (Φ ll.1) * E.η ll.1 ^ q F ^ r *
          (eval (thetaΩ ^ q F ^ r) (Ψ ll.2) * E.η ll.2 ^ q F ^ r)
        = eval (thetaΩ ^ q F ^ r) (Φ ll.1) * eval (thetaΩ ^ q F ^ r) (Ψ ll.2) *
            (E.η ll.1 ^ q F ^ r * E.η ll.2 ^ q F ^ r) := by ring
      _ = _ := by rw [this, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring

/-- The twisted fractions of `Good` are `η`-twisted fractions (via `1 = ∑ e_n η_n`). -/
theorem ofTwFracΩ (h : TwFracΩ L T H v) : TwFracηΩ E (T + E.Tc) H v := by
  obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hv⟩ := h
  set ι := algebraMap (A F) (Ω F)
  refine ⟨fun n => Φ * aPolyΩ (E.e n), b, hb, hbd, fun n => (natDegree_mul_le).trans
    (by have := (natDegree_aPoly_le (E.e n)).trans (E.hedeg n); have := hΦd; omega),
    fun n i => ?_, fun r => ?_⟩
  · rw [coeff_mul]
    refine Good.sum _ fun y _ => ?_
    simpa using (hΦc y.1).mul (good_coeff_aPoly (L := L) _ y.2)
  · rw [hv]
    congr 1
    have h1 : (1 : Ω F) ^ (q F ^ r) = ∑ n, twEvalΩ r (aPolyΩ (E.e n)) * E.η n ^ (q F ^ r) := by
      conv_lhs => rw [E.he]
      rw [← omegaFrobenius_apply, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, omegaFrobenius_apply, omegaFrobenius_apply, twEvalΩ_aPoly]
    rw [← mul_one (twEvalΩ r Φ), ← one_pow (q F ^ r), h1, Finset.mul_sum]
    simp only [twEvalΩ, eval_mul]
    exact Finset.sum_congr rfl fun n _ => by ring

end TwFracηΩ

end

end Carlitz
