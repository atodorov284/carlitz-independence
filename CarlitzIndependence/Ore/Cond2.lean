module

public import CarlitzIndependence.Ore.Module
public import CarlitzIndependence.Algebraic.AlgCorollary13Prep

@[expose] public section

/-!
# R12b · The Ore-module form of Theorem 1

For `α = 1` and `R_i = N_i / Q ∈ k(T)`, condition (2) of Theorem 1 (`Cond2`: no eventual
`A`-linear relation among the kernel sequences `K_r(T_h) R_i^{(r)}(T_h)`) is equivalent to the
linear independence of `R_1, …, R_t` in the left `k[τ; σ]`-module `k(T)`, where
`τ R = (T - θ) R^{(1)}` (`oreTauK`, R12a): `∑_i A_i(τ) R_i = 0` forces all `A_i = 0`
(`OreIndep`, with `A_i(τ) = ∑_r c_{i,r} τ^r`).  This is `cond2_iff_oreIndep`.

The proof is the one sketched in: `τ^r R = K_r(T) R^{(r)}(T)` (`oreTauK_iterate`), and
a rational function vanishing at the infinitely many distinct points `T_h` is zero.  Coefficients
in `k` are reduced to coefficients in `A` by clearing denominators.

Combined with Theorem 1 at algebraic arguments (`eq_zero_of_relation_T11Ω` at `α_i = 1`), this
gives Theorem 1 in Ore form (`eq_zero_of_relation_oreIndep`).
-/

namespace Carlitz

open Polynomial Filter

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- `A[T] → k(T)`: a polynomial with coefficients in `A` as a rational function over `k`. -/
def ratK : Polynomial (A F) →+* RatFunc (k F) :=
  (algebraMap (Polynomial (k F)) (RatFunc (k F))).comp (mapRingHom (algebraMap (A F) (k F)))

omit [Fintype F] in
theorem ratK_injective : Function.Injective (ratK (F := F)) :=
  (RatFunc.algebraMap_injective (k F)).comp
    (Polynomial.map_injective _ (IsFractionRing.injective (A F) (k F)))

variable (F) in
/-- Linear independence of `R_1, …, R_t` over `k[τ; σ]`: `∑_{(i,r) ∈ s} c_{i,r} τ^r R_i = 0`
forces all `c_{i,r} = 0`. -/
def OreIndep {t : ℕ} (R : Fin t → RatFunc (k F)) : Prop :=
  ∀ (s : Finset (Fin t × ℕ)) (c : Fin t × ℕ → k F),
    ∑ x ∈ s, c x • (oreTauK F)^[x.2] (R x.1) = 0 → ∀ x ∈ s, c x = 0

omit [Fintype F] in
theorem ratK_apply (P : Polynomial (A F)) :
    ratK P = algebraMap (Polynomial (k F)) (RatFunc (k F)) (P.map (algebraMap (A F) (k F))) :=
  rfl

theorem twist_zero (P : Polynomial (A F)) : twist 0 P = P := by
  ext j : 2
  simp [twist, polyFrobenius_apply]

theorem twist_succ (r : ℕ) (P : Polynomial (A F)) : twist (r + 1) P = twist 1 (twist r P) := by
  ext j : 2
  simp only [twist, coeff_map]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polyFrobenius_apply]
  rw [← pow_mul, ← pow_add, add_comm]

/-- `ratK P ^{(1)} = ratK (P^{(1)})`. -/
theorem twistK_ratK (P : Polynomial (A F)) :
    twistK F (ratK P) = ratK (twist 1 P) := by
  rw [ratK_apply, ratK_apply, twistK_algebraMap]
  congr 1
  ext j : 2
  simp only [frobPolyK, Polynomial.coe_mapAlgHom, twist, coeff_map]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polyFrobenius_apply,
    FiniteField.frobeniusAlgHom_apply, map_pow, pow_one, q]

/-- `R^{(r)}` commutes with division. -/
theorem twistKIter_div (r : ℕ) (a b : RatFunc (k F)) :
    twistKIter F r (a / b) = twistKIter F r a / twistKIter F r b := by
  induction r with
  | zero => rfl
  | succ r ih => rw [twistKIter_succ, twistKIter_succ, twistKIter_succ, ih, map_div₀]

/-- `ratK P ^{(r)} = ratK (P^{(r)})`. -/
theorem twistKIter_ratK (r : ℕ) (P : Polynomial (A F)) :
    twistKIter F r (ratK P) = ratK (twist r P) := by
  induction r with
  | zero => rw [twistKIter_zero, twist_zero]
  | succ r ih => rw [twistKIter_succ, ih, twistK_ratK, twist_succ r P]

/-- `τ^r (N/Q) = K_r N^{(r)} / Q^{(r)}`. -/
theorem oreTauK_iterate_ratK (r : ℕ) (N Q : Polynomial (A F)) :
    (oreTauK F)^[r] (ratK N / ratK Q) = ratK (K F r * twist r N) / ratK (twist r Q) := by
  rw [oreTauK_iterate, twistKIter_div, twistKIter_ratK, twistKIter_ratK, map_mul, mul_div_assoc]
  rfl

/-- `T_h` is injective in `h`. -/
private theorem tpow_inj : Function.Injective (Tpow F) := by
  intro a b hab
  have hq : 1 < q F := Fintype.one_lt_card
  have := congrArg Polynomial.natDegree hab
  simp only [Tpow, natDegree_pow, natDegree_X, mul_one] at this
  exact Nat.pow_right_injective hq this

/-- A polynomial vanishing at all `T_h`, `h ≥ n`, is zero. -/
theorem eq_zero_of_eval_Tpow (G : Polynomial (A F)) (n : ℕ)
    (hG : ∀ h ≥ n, G.eval (Tpow F h) = 0) : G = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot G ?_
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => Tpow F (n + m)) ?_ ?_
  · intro a b hab; have := tpow_inj hab; omega
  · intro m; exact hG _ (by omega)

/-- The kernel combination `∑ d_x K_r(T_h) R_i^{(r)}(T_h)` vanishes eventually iff the
corresponding combination `∑ d_x τ^r R_i` in `k(T)` is zero. -/
theorem sum_oreTau_eq_zero_iff {t : ℕ} (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F))
    (hQ : ∀ᶠ h in atTop, Q.eval (Tpow F h) ≠ 0) (s : Finset (Fin t × ℕ)) (d : Fin t × ℕ → A F) :
    ∑ x ∈ s, algebraMap (A F) (k F) (d x) • (oreTauK F)^[x.2] (ratK (N x.1) / ratK Q) = 0 ↔
      ∀ᶠ h in atTop, ∑ x ∈ s, polynomialMap (d x) * kernelSequence (N x.1) Q x.2 h = 0 := by
  classical
  set M := s.sup Prod.snd
  set S := Finset.range (M + 1)
  have hxS : ∀ x ∈ s, x.2 ∈ S := fun x hx =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hx))
  -- eventually all twisted denominators are nonzero at `T_h`
  obtain ⟨h₁, hh₁⟩ := eventually_atTop.mp hQ
  have htwQ : ∀ h ≥ h₁ + M, ∀ r ∈ S, (twist r Q).eval (Tpow F h) ≠ 0 := by
    intro h hh r hr
    have hr' : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    obtain ⟨m, rfl⟩ : ∃ m, h = m + r := ⟨h - r, by omega⟩
    rw [eval_twist]
    exact pow_ne_zero _ (hh₁ m (by omega))
  have hQr : ∀ r ∈ S, twist r Q ≠ 0 := fun r hr h0 =>
    htwQ (h₁ + M) le_rfl r hr (by rw [h0, eval_zero])
  have hQrK : ∀ r ∈ S, ratK (twist r Q) ≠ 0 := fun r hr h0 =>
    hQr r hr (ratK_injective (h0.trans (map_zero _).symm))
  set rest : ℕ → Polynomial (A F) := fun r => ∏ r' ∈ S.erase r, twist r' Q
  set Qs : Polynomial (A F) := ∏ r ∈ S, twist r Q
  have hQs : ∀ r ∈ S, Qs = twist r Q * rest r := fun r hr => (Finset.mul_prod_erase S _ hr).symm
  have hQsK : ratK Qs ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr hQrK
  set G : Polynomial (A F) :=
    ∑ x ∈ s, C (d x) * (K F x.2 * twist x.2 (N x.1)) * rest x.2
  -- the combination times the common denominator is `ratK G`
  have hG : (∑ x ∈ s, algebraMap (A F) (k F) (d x) • (oreTauK F)^[x.2] (ratK (N x.1) / ratK Q))
      * ratK Qs = ratK G := by
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [oreTauK_iterate_ratK, hQs _ (hxS x hx), map_mul, map_mul, map_mul, map_mul,
      RatFunc.smul_eq_C_smul, Algebra.smul_def]
    have h1 : algebraMap (Polynomial (k F)) (RatFunc (k F)) (C (algebraMap (A F) (k F) (d x)))
        = ratK (C (d x)) := by
      rw [ratK_apply, Polynomial.map_C]
    rw [h1]
    field_simp [hQrK _ (hxS x hx)]
    rw [map_mul]
    ring
  -- the evaluation of `G` at `T_h`
  have hGev : ∀ h ≥ h₁ + M, polynomialMap (G.eval (Tpow F h)) =
      polynomialMap (Qs.eval (Tpow F h)) *
        ∑ x ∈ s, polynomialMap (d x) * kernelSequence (N x.1) Q x.2 h := by
    intro h hh
    rw [Finset.mul_sum, eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : polynomialMap ((twist x.2 Q).eval (Tpow F h)) ≠ 0 :=
      (map_ne_zero_iff _ polynomialMap_injective).mpr (htwQ h hh _ (hxS x hx))
    rw [hQs _ (hxS x hx), kernelSequence]
    simp only [eval_mul, eval_C, map_mul]
    field_simp
  have hQsev : ∀ h ≥ h₁ + M, polynomialMap (Qs.eval (Tpow F h)) ≠ 0 := by
    intro h hh
    refine (map_ne_zero_iff _ polynomialMap_injective).mpr ?_
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun r hr => htwQ h hh r hr
  constructor
  · intro h0
    have hG0 : G = 0 := ratK_injective (by rw [← hG, h0, zero_mul, map_zero])
    refine eventually_atTop.mpr ⟨h₁ + M, fun h hh => ?_⟩
    have := hGev h hh
    rw [hG0, eval_zero, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (hQsev h hh)
  · intro hev
    obtain ⟨n, hn⟩ := eventually_atTop.mp hev
    have hG0 : G = 0 := eq_zero_of_eval_Tpow G (max n (h₁ + M)) fun h hh => by
      have := hGev h (le_of_max_le_right hh)
      rw [hn h (le_of_max_le_left hh), mul_zero] at this
      exact polynomialMap_injective (this.trans (map_zero _).symm)
    have := hG
    rw [hG0, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hQsK

/-- **R12b ·.** For `α = 1`, condition (2) of Theorem 1 is the linear independence
of `R_i = N_i / Q` over `k[τ; σ]`. -/
theorem cond2_iff_oreIndep {t : ℕ} (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F))
    (hQ : ∀ᶠ h in atTop, Q.eval (Tpow F h) ≠ 0) :
    Cond2 F N Q ↔ OreIndep F (fun i => ratK (N i) / ratK Q) := by
  classical
  have hι := IsFractionRing.injective (A F) (k F)
  constructor
  · intro hc s c hsum
    -- clear denominators
    obtain ⟨⟨b, hb⟩, hbint⟩ :=
      IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (A F)) (s.image c)
    choose d hd using fun x : s => hbint (c x) (Finset.mem_image_of_mem c x.2)
    let d' : Fin t × ℕ → A F := fun x => if hx : x ∈ s then d ⟨x, hx⟩ else 0
    have hd' : ∀ x ∈ s, algebraMap (A F) (k F) (d' x) = algebraMap (A F) (k F) b * c x :=
      fun x hx => by simp [d', hx, hd ⟨x, hx⟩, Algebra.smul_def]
    have hsum' : ∑ x ∈ s, algebraMap (A F) (k F) (d' x) •
        (oreTauK F)^[x.2] (ratK (N x.1) / ratK Q) = 0 := by
      rw [Finset.sum_congr rfl fun x hx => by rw [hd' x hx, mul_smul], ← Finset.smul_sum, hsum,
        smul_zero]
    have hd0 := hc s d' ((sum_oreTau_eq_zero_iff N Q hQ s d').mp hsum')
    intro x hx
    have hb0 : algebraMap (A F) (k F) b ≠ 0 :=
      (map_ne_zero_iff _ hι).mpr (nonZeroDivisors.ne_zero hb)
    have := hd' x hx
    rw [hd0 x hx, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hb0
  · intro ho s d hev
    have := ho s (fun x => algebraMap (A F) (k F) (d x))
      ((sum_oreTau_eq_zero_iff N Q hQ s d).mpr hev)
    intro x hx
    exact hι ((this x hx).trans (map_zero _).symm)

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

/-- `Cond2Ω` at `α_i = 1` is `Cond2`. -/
theorem cond2Ω_one_of_cond2 {t : ℕ} {N : Fin t → Polynomial (A F)} {Q : Polynomial (A F)}
    (hc : Cond2 F N Q) : Cond2Ω F N Q (fun _ => 1) := by
  intro s d hev
  refine hc s d (hev.mono fun h hh => ?_)
  simp only [one_pow, one_mul] at hh
  refine (algebraMap (KInf F) (Ω F)).injective ?_
  rw [map_sum, map_zero, ← hh]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul]
  congr 1
  exact (algebraMap_AΩ (d x)).symm

/-- **Theorem 1 in Ore form.** If `R_i = N_i/Q` are linearly independent
over `k[τ; σ]`, the values `S_1(R_i)` satisfy no nonzero polynomial relation over `A`. -/
theorem eq_zero_of_relation_oreIndep {t : ℕ} (N : Fin t → Polynomial (A F))
    (Q : Polynomial (A F)) (h₀ : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0)
    (hind : OreIndep F (fun i => ratK (N i) / ratK Q)) (P : MvPolynomial (Fin t) (A F))
    (hP : MvPolynomial.eval₂ (algebraMap (A F) (Ω F)) (fun i => algValue 1 (N i) Q h₀) P = 0) :
    P = 0 := by
  have hQ' : ∀ᶠ h in atTop, Q.eval (Tpow F h) ≠ 0 := eventually_atTop.mpr ⟨h₀, hQ⟩
  obtain ⟨c, hc⟩ := exists_good (L := ⊥) (isIntegral_one (R := A F) (B := Ω F))
    (IntermediateField.one_mem ⊥)
  exact eq_zero_of_relation_T11Ω N Q h₀ hQ (fun _ => 1) ⊥ c (fun _ => hc)
    (cond2Ω_one_of_cond2 ((cond2_iff_oreIndep N Q hQ').mpr hind)) P hP

end

end Carlitz
