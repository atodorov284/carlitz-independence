module

public import CarlitzIndependence.Algebraic.AlgErrorBounds

@[expose] public section

/-! # Convergence and boundedness of the approximants at algebraic arguments (E3, E8)

`X_{i,r}(n) → x_i^{q^r}` as `n → ∞` (`tendsto_approx`), and for each `d` there is one `Y ≥ 0`
bounding all `X_{i,r}(n)` and `x_i^{q^r}`, `r ≤ d`, for large `n` (`exists_approx_bounded`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

omit [Fintype F] in
theorem sum_Ico_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∑ h ∈ Finset.Ico a b, f h = ∑ k ∈ Finset.range (b - a), f (k + a) := by
  rw [Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ => by rw [add_comm]

namespace AlgKernelRel

variable (R : AlgKernelRel F)

theorem approx_eq (r n : ℕ) (i : Fin R.t) :
    R.approx r n i = (∑ k ∈ Finset.range (n - r + 1 - R.h₀), R.term i (k + R.h₀)) ^ (q F ^ r) := by
  rw [approx, sum_Ico_shift]

/-- **E3.** -/
theorem tendsto_approx (r : ℕ) (i : Fin R.t) :
    Tendsto (fun n => R.approx r n i) atTop (𝓝 (R.x i ^ (q F ^ r))) := by
  have hS := (R.hasSum_x i).tendsto_sum_nat
  have hidx : Tendsto (fun n => n - r + 1 - R.h₀) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨b + r + R.h₀, fun n hn => by omega⟩
  have := ((continuous_pow (q F ^ r)).tendsto _).comp (hS.comp hidx)
  refine this.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [approx_eq]

/-- **E8.** -/
theorem exists_approx_bounded (d : ℕ) :
    ∃ Y : ℤ, 0 ≤ Y ∧ ∀ᶠ n in atTop, ∀ r ≤ d, ∀ i,
      ‖R.approx r n i‖ ≤ rho F ^ Y ∧ ‖R.x i ^ (q F ^ r)‖ ≤ rho F ^ Y := by
  obtain ⟨Y₁, hY₁⟩ := exists_eventually_norm_le_all (ι := Fin (d + 1) × Fin R.t)
    (f := fun y n => R.approx y.1.val n y.2) fun y =>
      eventually_norm_le_of_tendsto (R.tendsto_approx y.1.val y.2)
  obtain ⟨Y₂, hY₂⟩ := exists_eventually_norm_le_all (ι := Fin (d + 1) × Fin R.t)
    (f := fun y _ => R.x y.2 ^ (q F ^ y.1.val)) fun y =>
      eventually_norm_le_of_tendsto (tendsto_const_nhds (x := R.x y.2 ^ (q F ^ y.1.val)))
  refine ⟨|Y₁| + |Y₂|, by positivity, ?_⟩
  filter_upwards [hY₁, hY₂] with n h1 h2
  intro r hr i
  have hr' : r < d + 1 := Nat.lt_succ_of_le hr
  exact ⟨(h1 (⟨r, hr'⟩, i)).trans (rho_zpow_le_rho_zpow (by
      have := le_abs_self Y₁; have := abs_nonneg Y₂; omega)),
    (h2 (⟨r, hr'⟩, i)).trans (rho_zpow_le_rho_zpow (by
      have := le_abs_self Y₂; have := abs_nonneg Y₁; omega))⟩

end AlgKernelRel

end

end Carlitz
