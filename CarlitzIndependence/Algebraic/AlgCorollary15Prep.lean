module

public import CarlitzIndependence.Algebraic.AlgShift
public import CarlitzIndependence.Hyper.Lemma65
public import CarlitzIndependence.Hyper.Exponential

@[expose] public section

/-! # Coefficient hyperderivatives of `e_C` at algebraic arguments

* `hypExpΩ α s = ∑_h α^{q^h} ∂_θ^{[s]}(1/D_h)`, the coefficient hyperderivative `e_C^{[s]}(α)` of
  (`∂^{[s]}_θ` acts on the coefficients `1/D_h ∈ K_∞`).
* `hypExpΩ_eq` ( at algebraic arguments): for `0 ≠ a ∈ A` and `s ≤ N`,
  `e_C^{[s]}(α) = S_{aα}(R_s/a(T))` (from `h₀ = N + 1`) `+ ∑_{h ≤ N} α^{q^h} ∂^{[s]}(1/D_h)`,
  and the finite sum is algebraic over `k` when `α` is (`isAlgebraic_hypHead`).
* `lemma66_superset`: with the denominators cleared over any superset of the
  twist indices.
* `cond2Ω_hyper`: condition (2) for the family `S_{aα_i}(R_s/a(T))` from
  (`lemma62Ω`) and Lemma 6.6, as in the proof of Theorem 5.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ


/-- The `h`-th term `α^{q^h} ∂_θ^{[s]}(1/D_h)` of the coefficient hyperderivative. -/
def hypTerm (α : Ω F) (s h : ℕ) : Ω F :=
  α ^ (q F ^ h) * algebraMap (KInf F) (Ω F) (hasseTheta s (polynomialMap (D (Fq := F) h))⁻¹)

/-- The coefficient hyperderivative `e_C^{[s]}(α) = ∑_h α^{q^h} ∂_θ^{[s]}(1/D_h)`. -/
def hypExpΩ (α : Ω F) (s : ℕ) : Ω F := ∑' h, hypTerm α s h

omit [Fintype F] in
theorem div_eq_mul_div_mul_cancel {K : Type*} [Field K] (X Y D c : K) (hc : c ≠ 0) :
    X / (Y * D) = c * (X / (Y * c * D)) := by
  rw [mul_div_assoc', mul_right_comm Y c D, mul_comm c X, mul_div_mul_right _ _ hc]

/-- Termwise, with the integral argument `aα` and kernel `R_s/a(T)`. -/
theorem hypTerm_eq (α : Ω F) {a : A F} (ha : a ≠ 0) {N s h : ℕ} (hs : s ≤ N) (hh : N < h) :
    hypTerm α s h =
      seriesTerm (algebraMap (A F) (Ω F) a * α) (hyperNum N s) (hyperDen N * aT a) h := by
  have hq : 1 < q F := Fintype.one_lt_card
  have hD : polynomialMap (D (Fq := F) h) ≠ 0 := polynomialMap_ne_zero (D_ne_zero hq h)
  have hah : polynomialMap (a ^ (q F ^ h)) ≠ 0 := polynomialMap_ne_zero (pow_ne_zero _ ha)
  rw [hypTerm, hasseTheta_inv_D N s h hs hh, seriesTerm, kernelTerm, eval_mul, eval_aT_Tpow,
    mul_pow, algebraMap_AΩ, ← map_pow, ← map_pow (polynomialMap (F := F))]
  rw [mul_assoc, mul_left_comm]
  congr 1
  rw [← map_mul (algebraMap (KInf F) (Ω F)), map_mul (polynomialMap (F := F))]
  exact congrArg (algebraMap (KInf F) (Ω F)) (div_eq_mul_div_mul_cancel _ _ _ _ hah)

/-- ** at algebraic arguments.** -/
theorem hasSum_hypTerm (α : Ω F) {a : A F} (ha : a ≠ 0) {N s : ℕ} (hs : s ≤ N) :
    HasSum (hypTerm α s)
      (algValue (algebraMap (A F) (Ω F) a * α) (hyperNum N s) (hyperDen N * aT a) (N + 1) +
        ∑ h ∈ Finset.range (N + 1), hypTerm α s h) := by
  set g := seriesTerm (algebraMap (A F) (Ω F) a * α) (hyperNum N s) (hyperDen N * aT a)
  have h1 := hasSum_seriesValue (algebraMap (A F) (Ω F) a * α) (hyperNum N s) (hyperDen N * aT a)
  have h2 : HasSum (fun h => hypTerm α s h - g h)
      (∑ h ∈ Finset.range (N + 1), (hypTerm α s h - g h)) :=
    hasSum_sum_of_ne_finset_zero fun h hh => by
      rw [Finset.mem_range, not_lt] at hh
      rw [hypTerm_eq α ha hs (by omega), sub_self]
  convert h1.add h2 using 1
  · funext h; ring
  · rw [algValue, Finset.sum_sub_distrib]; ring

theorem hypExpΩ_eq (α : Ω F) {a : A F} (ha : a ≠ 0) {N s : ℕ} (hs : s ≤ N) :
    hypExpΩ α s =
      algValue (algebraMap (A F) (Ω F) a * α) (hyperNum N s) (hyperDen N * aT a) (N + 1) +
        ∑ h ∈ Finset.range (N + 1), hypTerm α s h :=
  (hasSum_hypTerm α ha hs).tsum_eq

omit [Fintype F] in
theorem algebraMap_A_mem_algebraicClosure (x : A F) :
    algebraMap (A F) (Ω F) x ∈ algebraicClosure (k F) (Ω F) := by
  rw [IsScalarTower.algebraMap_apply (A F) (k F) (Ω F)]
  exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap _)

/-- The finite head `∑_{h ≤ N} α^{q^h} ∂^{[s]}(1/D_h)` is algebraic over `k`. -/
theorem isAlgebraic_hypHead (α : Ω F) (hα : IsAlgebraic (k F) α) (s N : ℕ) :
    IsAlgebraic (k F) (∑ h ∈ Finset.range (N + 1), hypTerm α s h) := by
  rw [← mem_algebraicClosure_iff]
  refine sum_mem fun h _ => ?_
  obtain ⟨Q, hQ⟩ := exists_hasseTheta_inv (D (Fq := F) h) (D_ne_zero Fintype.one_lt_card h) s
  rw [hypTerm, hQ, map_div₀, map_pow, ← algebraMap_AΩ, ← algebraMap_AΩ]
  exact mul_mem (pow_mem (mem_algebraicClosure_iff.mpr hα) _)
    (div_mem (algebraMap_A_mem_algebraicClosure Q)
      (pow_mem (algebraMap_A_mem_algebraicClosure _) _))

theorem twist_mul' (r : ℕ) (P Q : Polynomial (A F)) :
    twist (F := F) r (P * Q) = twist r P * twist r Q :=
  Polynomial.map_mul _

/-- ****, denominators cleared over a superset `R` of the twist indices. -/
theorem lemma66_superset (N : ℕ) (S : Finset (ℕ × ℕ)) (hS : ∀ x ∈ S, x.1 ≤ N) (R : Finset ℕ)
    (hR : ∀ x ∈ S, x.2 ∈ R) (d : ℕ × ℕ → A F)
    (h : ∑ x ∈ S, C (d x) * K F x.2 * twist (F := F) x.2 (hyperNum N x.1) *
      ∏ r' ∈ R.erase x.2, twist (F := F) r' (hyperDen N) = 0) :
    ∀ x ∈ S, d x = 0 := by
  classical
  set S' := S ∪ R.image (fun r => ((0 : ℕ), r))
  set d' : ℕ × ℕ → A F := fun z => if z ∈ S then d z else 0
  have himg : S'.image Prod.snd = R := by
    ext r
    simp only [S', Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨z, hz | ⟨r', hr', rfl⟩, rfl⟩
      · exact hR z hz
      · exact hr'
    · intro hr
      exact ⟨(0, r), Or.inr ⟨r, hr, rfl⟩, rfl⟩
  have hS'N : ∀ x ∈ S', x.1 ≤ N := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hS x hx
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
      exact Nat.zero_le _
  have h' := lemma66 (F := F) N S' hS'N d' (by
    rw [himg, ← h]
    rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := R.image (fun r => ((0 : ℕ), r))))
      (fun z _ hz => by simp [d', hz])]
    exact Finset.sum_congr rfl fun z hz => by simp [d', hz])
  intro x hx
  have := h' x (Finset.mem_union_left _ hx)
  simpa [d', hx] using this

/-- **Condition (2) for the hyperderivative kernels at algebraic arguments** (proof of
Theorem 5): Lemma 6.2 separates the `α_i`, then Lemma 6.6. -/
theorem cond2Ω_hyper {t N : ℕ} (α : Fin t → Ω F) (hind : LinearIndependent (k F) α)
    {a : A F} (ha : a ≠ 0) {m : ℕ} (e : Fin m ≃ Fin t × Fin (N + 1)) :
    Cond2Ω F (fun j => hyperNum (F := F) N (e j).2) (hyperDen N * aT a)
      (fun j => algebraMap (A F) (Ω F) a * α (e j).1) := by
  classical
  intro s d hrel x hx
  set Rs := s.image Prod.snd
  set M := Rs.sup id
  have hQne : ∀ h, M + N < h → ∀ r' ∈ Rs,
      polynomialMap ((twist (F := F) r' (hyperDen N)).eval (Tpow F h)) ≠ 0 := fun h hh r' hr' =>
    (map_ne_zero_iff _ polynomialMap_injective).mpr (eval_twist_hyperDen_ne_zero N r' h (by
      have := Finset.le_sup (f := id) hr'; simp only [id] at this; omega))
  -- the sequences reduce to `α_i^{q^h} K_r(T_h) R_s^{(r)}(T_h)`
  have hseq : ∀ (j : Fin m) (r h : ℕ), (algebraMap (A F) (Ω F) a * α (e j).1) ^ (q F ^ h) *
        algebraMap (KInf F) (Ω F)
          (kernelSequence (hyperNum (F := F) N (e j).2) (hyperDen N * aT a) r h) =
      α (e j).1 ^ (q F ^ h) * algebraMap (KInf F) (Ω F)
        (kernelSequence (hyperNum (F := F) N (e j).2) (hyperDen N) r h) := by
    intro j r h
    have hah : polynomialMap (a ^ (q F ^ h)) ≠ 0 := polynomialMap_ne_zero (pow_ne_zero _ ha)
    rw [kernelSequence, kernelSequence, twist_mul', twist_aT, eval_mul, eval_aT_Tpow, mul_pow,
      algebraMap_AΩ, ← map_pow, ← map_pow (polynomialMap (F := F))]
    rw [mul_comm (algebraMap (KInf F) (Ω F) (polynomialMap (a ^ q F ^ h))), mul_assoc,
      ← map_mul]
    congr 2
    rw [map_mul]
    by_cases hY : polynomialMap ((twist (F := F) r (hyperDen N)).eval (Tpow F h)) = 0
    · simp [hY]
    · field_simp
  -- the polynomials `P_i`
  let P : Fin t → Polynomial (A F) := fun i =>
    ∑ y ∈ s.filter (fun y => (e y.1).1 = i), C (d y) * K F y.2 *
      twist (F := F) y.2 (hyperNum N (e y.1).2) * ∏ r' ∈ Rs.erase y.2, twist (F := F) r' (hyperDen N)
  have hP : ∀ᶠ h in atTop, ∑ i, α i ^ (q F ^ h) *
      algebraMap (A F) (Ω F) ((P i).eval (Tpow F h)) = 0 := by
    filter_upwards [hrel, eventually_gt_atTop (M + N)] with h hh hbig
    set PP := ∏ r' ∈ Rs, polynomialMap ((twist (F := F) r' (hyperDen N)).eval (Tpow F h))
    have key : ∑ i, α i ^ (q F ^ h) * algebraMap (A F) (Ω F) ((P i).eval (Tpow F h)) =
        algebraMap (KInf F) (Ω F) PP * ∑ y ∈ s, algebraMap (A F) (Ω F) (d y) *
          ((algebraMap (A F) (Ω F) a * α (e y.1).1) ^ (q F ^ h) * algebraMap (KInf F) (Ω F)
            (kernelSequence (hyperNum (F := F) N (e y.1).2) (hyperDen N * aT a) y.2 h)) := by
      rw [Finset.mul_sum, ← Finset.sum_fiberwise s (fun y => (e y.1).1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [P, eval_finsetSum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyi : (e y.1).1 = i := (Finset.mem_filter.mp hy).2
      have hyR : y.2 ∈ Rs := Finset.mem_image_of_mem _ (Finset.mem_filter.mp hy).1
      rw [hseq, hyi, kernelSequence, show PP = _ from (Finset.mul_prod_erase Rs _ hyR).symm]
      have hne := hQne h hbig y.2 hyR
      simp only [eval_mul, eval_C, eval_prod, map_mul, map_prod, algebraMap_AΩ, map_div₀]
      field_simp
      rw [mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).mpr hne)]
    rw [key, hh, mul_zero]
  have hPi := lemma62Ω α hind P hP (e x.1).1
  -- on the fibre of `i = (e x.1).1`
  set i := (e x.1).1
  set fib := s.filter (fun y => (e y.1).1 = i)
  let φ : Fin m × ℕ → ℕ × ℕ := fun y => (((e y.1).2 : ℕ), y.2)
  have hinj : Set.InjOn φ fib := by
    intro y hy y' hy' hyy
    simp only [fib, Finset.coe_filter, Set.mem_ofPred_eq] at hy hy'
    simp only [φ, Prod.mk.injEq] at hyy
    have h1 : e y.1 = e y'.1 := Prod.ext (hy.2.trans hy'.2.symm) (Fin.ext hyy.1)
    exact Prod.ext (e.injective h1) hyy.2
  let d' : ℕ × ℕ → A F := fun z =>
    if hz : z.1 < N + 1 then d (e.symm (i, ⟨z.1, hz⟩), z.2) else 0
  have hd' : ∀ y ∈ fib, d' (φ y) = d y := by
    intro y hy
    have hyi : (e y.1).1 = i := (Finset.mem_filter.mp hy).2
    have he : (i, (⟨((e y.1).2 : ℕ), (e y.1).2.isLt⟩ : Fin (N + 1))) = e y.1 :=
      Prod.ext hyi.symm rfl
    simp only [d', φ, (e y.1).2.isLt, ↓reduceDIte, he, Equiv.symm_apply_apply]
  have hxfib : x ∈ fib := Finset.mem_filter.mpr ⟨hx, rfl⟩
  have h66 := lemma66_superset (F := F) N (fib.image φ)
    (fun z hz => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hz
      exact Nat.lt_succ_iff.mp (e y.1).2.isLt)
    Rs
    (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hy).1)
    d' (by
      rw [Finset.sum_image hinj, ← hPi]
      exact Finset.sum_congr rfl fun y hy => by rw [hd' y hy])
  have := h66 (φ x) (Finset.mem_image_of_mem _ hxfib)
  rwa [hd' x hxfib] at this

end

end Carlitz
