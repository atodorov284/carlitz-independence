module

public import CarlitzIndependence.Algebraic.AlgTheoremT11
public import CarlitzIndependence.Kernels.CorollaryExp

@[expose] public section

/-! # Reductions for Theorem 4 at algebraic arguments

* `exists_good`: an element integral over `A` in a finite `L/k` is Good of some height (its
  conjugates are the finitely many roots of its minimal polynomial).
* `algValue_exp_eq`: `e_C(α) = ∑ α^{q^h}/D_h = S_{aα}(1/a(T))` for `0 ≠ a ∈ A`, since
  `a^{q^h} = a(T_h)`; choosing `a` with `aα` integral makes the arguments integral.
* `cond2Ω_exp`: for these kernels, condition (2) is the statement of for the
  polynomials `P_i = ∑_ℓ d_{i,ℓ} K_ℓ` (`H62`), using the independence of the `K_ℓ`.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ


omit [Fintype F] in
/-- An element integral over `A` in `L` is Good of some height. -/
theorem exists_good {L : IntermediateField (k F) (Ω F)} {x : Ω F} (hx : IsIntegral (A F) x)
    (hxL : x ∈ L) : ∃ c : ℕ, Good L c x := by
  classical
  set R := (minpoly (k F) x).aroots (Ω F)
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt ((R.map (‖·‖)).sum + 1) (one_lt_rho (F := F))
  refine ⟨c, hxL, hx, fun σ => ?_⟩
  set y : Ealg F := ⟨x, mem_Ealg hx⟩
  have hroot : σ y ∈ R := by
    have hint : IsIntegral (k F) x := hx.tower_top
    rw [mem_aroots]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    rw [← IntermediateField.minpoly_eq (S := Ealg F) y, Polynomial.aeval_algHom_apply,
      minpoly.aeval, map_zero]
  have h1 : ‖σ y‖ ≤ (R.map (‖·‖)).sum :=
    Multiset.single_le_sum (fun _ hm => by
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hm; exact norm_nonneg r) _
      (Multiset.mem_map_of_mem _ hroot)
  rw [zpow_natCast]
  linarith

/-- `e_C(α) = S_α(1)` with `h₀ = 0`. -/
def expΩ (α : Ω F) : Ω F := algValue α 1 1 0

theorem seriesTerm_exp_eq (α : Ω F) {a : A F} (ha : a ≠ 0) (h : ℕ) :
    seriesTerm α 1 1 h = seriesTerm (algebraMap (A F) (Ω F) a * α) 1 (aT a) h := by
  have hq : 1 < q F := Fintype.one_lt_card
  have hD : polynomialMap (D (Fq := F) h) ≠ 0 := polynomialMap_ne_zero (D_ne_zero hq h)
  have hah : polynomialMap (a ^ (q F ^ h)) ≠ 0 := polynomialMap_ne_zero (pow_ne_zero _ ha)
  rw [seriesTerm, seriesTerm, kernelTerm, kernelTerm, eval_aT_Tpow, mul_pow, algebraMap_AΩ,
    ← map_pow, ← map_pow (polynomialMap (F := F))]
  simp only [Polynomial.eval_one, map_one, one_mul]
  rw [mul_comm (algebraMap (KInf F) (Ω F) (polynomialMap (a ^ q F ^ h))), mul_assoc, ← map_mul]
  congr 2
  field_simp

theorem algValue_exp_eq (α : Ω F) {a : A F} (ha : a ≠ 0) :
    expΩ α = algValue (algebraMap (A F) (Ω F) a * α) 1 (aT a) 0 := by
  simp only [expΩ, algValue, Finset.range_zero, Finset.sum_empty, sub_zero]
  have h1 := hasSum_seriesValue α 1 1
  have h2 := hasSum_seriesValue (algebraMap (A F) (Ω F) a * α) 1 (aT a)
  rw [show seriesTerm (algebraMap (A F) (Ω F) a * α) 1 (aT a) = seriesTerm α 1 1 from
    funext fun h => (seriesTerm_exp_eq α ha h).symm] at h2
  exact h1.unique h2

/-- **Condition (2) for the exponential kernels** from (`H62`). -/
theorem cond2Ω_exp {t : ℕ} (α : Fin t → Ω F) {a : A F} (ha : a ≠ 0)
    (H62 : ∀ P : Fin t → Polynomial (A F), (∀ᶠ h in atTop, ∑ i, α i ^ (q F ^ h) *
      algebraMap (A F) (Ω F) ((P i).eval (Tpow F h)) = 0) → ∀ i, P i = 0) :
    Cond2Ω F (fun _ => (1 : Polynomial (A F))) (aT a)
      (fun i => algebraMap (A F) (Ω F) a * α i) := by
  classical
  intro s d hrel x hx
  have hq : 1 < q F := Fintype.one_lt_card
  -- the sequences reduce to `α_i^{q^h} K_ℓ(T_h)`
  have hseq : ∀ (i : Fin t) (ℓ h : ℕ),
      (algebraMap (A F) (Ω F) a * α i) ^ (q F ^ h) *
        algebraMap (KInf F) (Ω F) (kernelSequence 1 (aT a) ℓ h) =
      α i ^ (q F ^ h) * algebraMap (A F) (Ω F) ((K F ℓ).eval (Tpow F h)) := by
    intro i ℓ h
    have hah : polynomialMap (a ^ (q F ^ h)) ≠ 0 := polynomialMap_ne_zero (pow_ne_zero _ ha)
    rw [kernelSequence, twist_aT, eval_aT_Tpow, mul_pow, algebraMap_AΩ, ← map_pow,
      ← map_pow (polynomialMap (F := F))]
    have htw : twist (F := F) ℓ (1 : Polynomial (A F)) = 1 := by
      simp [twist]
    rw [htw, eval_one, map_one, mul_one, algebraMap_AΩ]
    rw [mul_comm (algebraMap (KInf F) (Ω F) (polynomialMap (a ^ q F ^ h))), mul_assoc, ← map_mul]
    congr 2
    field_simp
  -- the polynomials `P_i = ∑_{x ∈ s, x.1 = i} d_x K_{x.2}`
  let P : Fin t → Polynomial (A F) := fun i =>
    ∑ y ∈ s.filter (·.1 = i), Polynomial.C (d y) * K F y.2
  have hP : ∀ᶠ h in atTop, ∑ i, α i ^ (q F ^ h) *
      algebraMap (A F) (Ω F) ((P i).eval (Tpow F h)) = 0 := by
    filter_upwards [hrel] with h hh
    rw [← hh]
    simp only [P, eval_finsetSum, eval_mul, eval_C, map_sum, map_mul, Finset.mul_sum]
    rw [← Finset.sum_fiberwise s (·.1) (fun y => algebraMap (A F) (Ω F) (d y) *
      ((algebraMap (A F) (Ω F) a * α y.1) ^ (q F ^ h) *
        algebraMap (KInf F) (Ω F) (kernelSequence 1 (aT a) y.2 h)))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y hy => ?_
    have hyi : y.1 = i := (Finset.mem_filter.mp hy).2
    rw [hseq, hyi]
    ring
  have hPi := H62 P hP x.1
  -- the `K_ℓ` are independent
  have hinj : Set.InjOn (·.2) ((s.filter (·.1 = x.1)) : Set (Fin t × ℕ)) := by
    intro y hy y' hy' h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy hy'
    exact Prod.ext (hy.2.trans hy'.2.symm) h
  have hsum : ∑ r ∈ (s.filter (·.1 = x.1)).image (·.2),
      Polynomial.C (d (x.1, r)) * K F r = 0 := by
    rw [Finset.sum_image hinj]
    rw [← hPi]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyi : y.1 = x.1 := (Finset.mem_filter.mp hy).2
    rw [show (x.1, y.2) = y from Prod.ext hyi.symm rfl]
  have := eq_zero_of_sum_K (F := F) _ (fun r => d (x.1, r)) hsum x.2
    (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩)
  simpa using this

end

end Carlitz
