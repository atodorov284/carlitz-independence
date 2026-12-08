module

public import CarlitzIndependence.Algebraic.DenomIntegral

@[expose] public section

/-! # Norm toolkit on `Ω` (replacing the `w`-bookkeeping of `Kernels`)

The engines of `Kernels` estimate elements of `K_∞` by `w x ≤ exp C`, `C: ℤ`. Over `Ω` the same
estimates are stated as `‖x‖ ≤ ρ ^ C` with `ρ = ‖θ‖ > 1` (`rho`). This file provides the
translation from `w` (`norm_le_rho_zpow_of_w_le`, `rho_zpow_le_norm_of_le_w`), the norm of
nonzero elements of `A` (`norm_algebraMap_A`), the ultrametric bounds for sums, and eventual
bounds from limits.
-/

namespace Carlitz

open Filter Topology WithZero

noncomputable section

variable {F : Type*} [Field F]

open scoped Carlitz

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ

variable (F) in
/-- `ρ = ‖θ‖ > 1`, the base of all norm estimates on `Ω`. -/
def rho : ℝ := ‖(theta : KInf F)‖

theorem one_lt_rho : 1 < rho F := one_lt_norm_theta

theorem rho_pos : 0 < rho F := one_pos.trans one_lt_rho

theorem rho_zpow_pos (C : ℤ) : 0 < rho F ^ C := zpow_pos rho_pos C

theorem rho_zpow_le_rho_zpow {C C' : ℤ} (h : C ≤ C') : rho F ^ C ≤ rho F ^ C' :=
  zpow_le_zpow_right₀ one_lt_rho.le h

theorem rho_zpow_lt_rho_zpow {C C' : ℤ} (h : C < C') : rho F ^ C < rho F ^ C' :=
  zpow_lt_zpow_right₀ one_lt_rho h

theorem norm_algebraMap_KInf (x : KInf F) : ‖algebraMap (KInf F) (Ω F) x‖ = ‖x‖ :=
  spectralNorm_extends_w x

theorem norm_theta_zpow (C : ℤ) : ‖(theta : KInf F) ^ C‖ = rho F ^ C := by
  rw [norm_zpow]; rfl

theorem norm_le_rho_zpow_of_w_le {x : KInf F} {C : ℤ} (h : w x ≤ exp C) :
    ‖algebraMap (KInf F) (Ω F) x‖ ≤ rho F ^ C := by
  rw [norm_algebraMap_KInf]
  exact norm_le_theta_zpow h

theorem rho_zpow_le_norm_of_le_w {x : KInf F} {C : ℤ} (h : exp C ≤ w x) :
    rho F ^ C ≤ ‖algebraMap (KInf F) (Ω F) x‖ := by
  have hθ : (theta : KInf F) ≠ 0 := by
    intro h0; have := w_theta (F := F); rw [h0, map_zero] at this; exact exp_ne_zero this.symm
  rw [norm_algebraMap_KInf, ← norm_theta_zpow]
  apply (Valued.toNormedField.norm_le_iff).mpr
  rw [map_zpow₀, w_theta, ← exp_zsmul, smul_eq_mul, mul_one]
  exact h

theorem norm_eq_rho_zpow_of_w_eq {x : KInf F} {C : ℤ} (h : w x = exp C) :
    ‖algebraMap (KInf F) (Ω F) x‖ = rho F ^ C :=
  le_antisymm (norm_le_rho_zpow_of_w_le h.le) (rho_zpow_le_norm_of_le_w h.ge)

/-- `‖a‖ = ρ^{deg a}` for `0 ≠ a ∈ A`. -/
theorem norm_algebraMap_A {a : A F} (ha : a ≠ 0) :
    ‖algebraMap (A F) (Ω F) a‖ = rho F ^ (a.natDegree : ℤ) := by
  rw [algebraMap_AΩ]
  exact norm_eq_rho_zpow_of_w_eq (w_polynomial ha)

theorem norm_algebraMap_A_le (a : A F) {C : ℕ} (ha : a.natDegree ≤ C) :
    ‖algebraMap (A F) (Ω F) a‖ ≤ rho F ^ (C : ℤ) := by
  by_cases h0 : a = 0
  · rw [h0, map_zero, norm_zero]; exact (rho_zpow_pos _).le
  · rw [norm_algebraMap_A h0]; exact rho_zpow_le_rho_zpow (by exact_mod_cast ha)

/-- Ultrametric bound for finite sums. -/
theorem norm_sum_le_rho_zpow {ι : Type*} {s : Finset ι} {f : ι → Ω F} {C : ℤ}
    (h : ∀ i ∈ s, ‖f i‖ ≤ rho F ^ C) : ‖∑ i ∈ s, f i‖ ≤ rho F ^ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (rho_zpow_pos C).le h

/-- A strictly dominant term determines the norm of a sum. -/
theorem norm_add_eq_left {x y : Ω F} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

/-- Convergent sequences are eventually bounded by some `ρ^J`. -/
theorem eventually_norm_le_of_tendsto {f : ℕ → Ω F} {c : Ω F} (h : Tendsto f atTop (𝓝 c)) :
    ∃ J : ℤ, ∀ᶠ n in atTop, ‖f n‖ ≤ rho F ^ J := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ‖c‖ + 1 ≤ rho F ^ (J : ℤ) := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (‖c‖ + 1) (one_lt_rho (F := F))
    exact ⟨J, by rw [zpow_natCast]; exact hJ.le⟩
  refine ⟨J, ?_⟩
  have hn := (h.norm).eventually (gt_mem_nhds (lt_add_one ‖c‖))
  exact hn.mono fun n hn => hn.le.trans hJ

/-- A uniform eventual bound for a finite family. -/
theorem exists_eventually_norm_le_all {ι : Type*} [Finite ι] {f : ι → ℕ → Ω F}
    (h : ∀ i, ∃ C : ℤ, ∀ᶠ n in atTop, ‖f i n‖ ≤ rho F ^ C) :
    ∃ C : ℤ, ∀ᶠ n in atTop, ∀ i, ‖f i n‖ ≤ rho F ^ C := by
  classical
  have := Fintype.ofFinite ι
  choose C hC using h
  refine ⟨∑ i, |C i|, ?_⟩
  rw [eventually_all]
  intro i
  refine (hC i).mono fun n hn => hn.trans (rho_zpow_le_rho_zpow ?_)
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

end

end Carlitz
