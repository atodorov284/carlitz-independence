module

public import CarlitzIndependence.Algebraic.AlgLemma62
public import CarlitzIndependence.Kernels.CorollaryExp

@[expose] public section

/-! # for rational functions

Every family `P_i ∈ k(T)` is `N_i / Dn` with `N_i, Dn ∈ A[T]`, `Dn ≠ 0`. If `α_1, …, α_t ∈ Ω` are
linearly independent over `k` and `∑_i α_i^{q^h} N_i(T_h)/Dn(T_h) = 0` for all large `h`, then every
`N_i = 0`: `Dn(T_h) ≠ 0` for all large `h` (`Dn` has finitely many roots and `h ↦ T_h` is
injective), so the polynomial case `lemma62Ω` applies.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] algebraAΩ algebraFΩ

/-- A nonzero `Dn ∈ A[T]` is nonzero at `T_h` for all large `h`. -/
theorem eventually_eval_Tpow_ne_zero {Dn : Polynomial (A F)} (hD : Dn ≠ 0) :
    ∀ᶠ h in atTop, Dn.eval (Tpow F h) ≠ 0 := by
  classical
  have hfin : {h | Dn.eval (Tpow F h) = 0}.Finite := by
    refine (Dn.roots.toFinset.finite_toSet).preimage (Tpow_injective (F := F)).injOn |>.subset ?_
    intro h hh
    have hh' : Dn.eval (Tpow F h) = 0 := hh
    simp [mem_roots hD, IsRoot, hh']
  obtain ⟨B, hB⟩ := hfin.bddAbove
  filter_upwards [eventually_gt_atTop B] with h hh h0
  have := hB h0
  omega

/-- **** (rational functions `N_i/Dn ∈ k(T)`). -/
theorem lemma62Ω_frac {t : ℕ} (α : Fin t → Ω F) (hα : LinearIndependent (k F) α)
    (N : Fin t → Polynomial (A F)) {Dn : Polynomial (A F)} (hD : Dn ≠ 0)
    (h : ∀ᶠ h in atTop, ∑ i, α i ^ (q F ^ h) *
      (algebraMap (A F) (Ω F) ((N i).eval (Tpow F h)) /
        algebraMap (A F) (Ω F) (Dn.eval (Tpow F h))) = 0) : ∀ i, N i = 0 := by
  refine lemma62Ω α hα N ?_
  filter_upwards [h, eventually_eval_Tpow_ne_zero hD] with h hh hne
  have hne' : algebraMap (A F) (Ω F) (Dn.eval (Tpow F h)) ≠ 0 := algebraMap_AΩ_ne_zero hne
  have := congrArg (· * algebraMap (A F) (Ω F) (Dn.eval (Tpow F h))) hh
  simp only [zero_mul, Finset.sum_mul] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, div_mul_cancel₀ _ hne']

end

end Carlitz
