module

public import CarlitzIndependence.Algebraic.A11Expansion
public import CarlitzIndependence.Algebraic.AlgApprox
public import CarlitzIndependence.Algebraic.AlgErrorBounds

@[expose] public section

/-! # Relations with kernels over `B`: data, approximants and errors

`AlgKernelRelη`: arguments `α_i` (Good in `L`), kernels `N_i = ∑_l η_l N_{i,l}` over an
`η`-basis `E` (`N_{i,l} ∈ A[T]`), common denominator `Q`. Everything is linear in the kernel, so the
data of the auxiliary relation `aux` with the `t·m` kernels `N_{i,l}` (an `AlgKernelRel`) gives
the `η`-level values `x_i = ∑_l η_l y_{i,l}`, approximants, early and late errors
(`x_pow_eq`: `x_i^{q^r} = X + E + L`), with the bounds of `AlgApprox`/`AlgErrorBounds` up to the
constant factors `‖η_l‖^{q^r}` (`norm_earlyη_le`, `norm_lateη_le`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

/-- A relation datum with kernels over `B`. -/
structure AlgKernelRelη (F : Type*) [Field F] [Fintype F] where
  t : ℕ
  L : IntermediateField (k F) (Ω F)
  finL : FiniteDimensional (k F) L
  E : EtaBasis L
  Nη : Fin t → Fin E.m → Polynomial (A F)
  Q : Polynomial (A F)
  h₀ : ℕ
  hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0
  α : Fin t → Ω F
  cα : ℕ
  hα : ∀ i, Good L cα (α i)

namespace AlgKernelRelη

variable (R : AlgKernelRelη F)

/-- `(i, l) ↔ j`. -/
def idx : Fin (R.t * R.E.m) ≃ Fin R.t × Fin R.E.m := finProdFinEquiv.symm

/-- The index of the component `(i, l)`. -/
def comp (i : Fin R.t) (l : Fin R.E.m) : Fin (R.t * R.E.m) := R.idx.symm (i, l)

/-- The auxiliary relation with the `t·m` kernels `N_{i,l}` over `A`. -/
def aux : AlgKernelRel F :=
  ⟨⟨R.t * R.E.m, fun j => R.Nη (R.idx j).1 (R.idx j).2, R.Q, R.h₀, R.hQ, 0⟩,
    fun j => R.α (R.idx j).1, R.L, R.finL, R.cα, fun _ => R.hα _⟩

theorem aux_α (i : Fin R.t) (l : Fin R.E.m) : R.aux.α (R.comp i l) = R.α i := by
  simp [aux, comp]

theorem aux_N (i : Fin R.t) (l : Fin R.E.m) : R.aux.N (R.comp i l) = R.Nη i l := by
  simp [aux, comp]

/-- `x_i = ∑_l η_l y_{i,l}`. -/
def x (i : Fin R.t) : Ω F := ∑ l, R.E.η l * R.aux.x (R.comp i l)

/-- Twisted approximants. -/
def approx (r n : ℕ) (i : Fin R.t) : Ω F :=
  ∑ l, R.E.η l ^ (q F ^ r) * R.aux.approx r n (R.comp i l)

/-- Early errors. -/
def early (n g r : ℕ) (i : Fin R.t) : Ω F :=
  ∑ l, R.E.η l ^ (q F ^ r) * R.aux.early n g r (R.comp i l)

/-- Late errors. -/
def late (n g r : ℕ) (i : Fin R.t) : Ω F :=
  ∑ l, R.E.η l ^ (q F ^ r) * R.aux.late n g r (R.comp i l)

theorem sum_pow_q (r : ℕ) {ι : Type*} (s : Finset ι) (f : ι → Ω F) :
    (∑ i ∈ s, f i) ^ (q F ^ r) = ∑ i ∈ s, f i ^ (q F ^ r) := by
  rw [← omegaFrobenius_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => omegaFrobenius_apply r _

theorem x_pow_eq (r n g : ℕ) (i : Fin R.t) :
    R.x i ^ (q F ^ r) = R.approx r n i + R.early n g r i + R.late n g r i := by
  rw [x, sum_pow_q, approx, early, late, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl : R.aux.late n g r (R.comp i l) = R.aux.x (R.comp i l) ^ (q F ^ r) -
      R.aux.approx r n (R.comp i l) - R.aux.early n g r (R.comp i l) := rfl
  rw [mul_pow, hl]
  ring

theorem tendsto_approx (r : ℕ) (i : Fin R.t) :
    Tendsto (fun n => R.approx r n i) atTop (𝓝 (R.x i ^ (q F ^ r))) := by
  rw [x, sum_pow_q]
  refine tendsto_finsetSum _ fun l _ => ?_
  rw [mul_pow]
  exact (R.aux.tendsto_approx r _).const_mul _

theorem exists_approx_bounded (d : ℕ) :
    ∃ Y : ℤ, 0 ≤ Y ∧ ∀ᶠ n in atTop, ∀ r ≤ d, ∀ i,
      ‖R.approx r n i‖ ≤ rho F ^ Y ∧ ‖R.x i ^ (q F ^ r)‖ ≤ rho F ^ Y := by
  obtain ⟨Y₁, hY₁⟩ := exists_eventually_norm_le_all (ι := Fin (d + 1) × Fin R.t)
    (f := fun y n => R.approx y.1.val n y.2) fun y =>
      eventually_norm_le_of_tendsto (R.tendsto_approx y.1.val y.2)
  obtain ⟨Y₂, hY₂⟩ : ∃ Y₂ : ℤ, ∀ (r : Fin (d + 1)) (i : Fin R.t),
      ‖R.x i ^ (q F ^ (r : ℕ))‖ ≤ rho F ^ Y₂ := by
    obtain ⟨Y₂, hY₂⟩ := exists_eventually_norm_le_all (ι := Fin (d + 1) × Fin R.t)
      (f := fun y _ => R.x y.2 ^ (q F ^ (y.1 : ℕ))) fun y =>
        eventually_norm_le_of_tendsto (tendsto_const_nhds (x := R.x y.2 ^ (q F ^ (y.1 : ℕ))))
    obtain ⟨n, hn⟩ := hY₂.exists
    exact ⟨Y₂, fun r i => hn (r, i)⟩
  refine ⟨max (max Y₁ Y₂) 0, le_max_right _ _, hY₁.mono fun n hn r hr i => ⟨?_, ?_⟩⟩
  · exact (hn (⟨r, Nat.lt_succ_of_le hr⟩, i)).trans
      (rho_zpow_le_rho_zpow ((le_max_left _ _).trans (le_max_left _ _)))
  · exact (hY₂ ⟨r, Nat.lt_succ_of_le hr⟩ i).trans
      (rho_zpow_le_rho_zpow ((le_max_right _ _).trans (le_max_left _ _)))

/-- The error offset: `c₀(aux) + 1 + Hη + d`. -/
def c0η (d : ℕ) : ℕ := R.aux.c0 d + 1 + R.E.Hη + d

theorem norm_eta_pow_le (l : Fin R.E.m) {d r : ℕ} (hr : r ≤ d) :
    ‖R.E.η l ^ (q F ^ r)‖ ≤ rho F ^ ((R.E.Hη * q F ^ d : ℕ) : ℤ) := by
  have hq : 1 ≤ q F := Fintype.card_pos
  rw [norm_pow]
  have h1 := (R.E.good l).norm_le
  have h2 : rho F ^ ((R.E.Hη : ℕ) : ℤ) = rho F ^ R.E.Hη := zpow_natCast _ _
  rw [h2] at h1
  calc ‖R.E.η l‖ ^ q F ^ r ≤ (rho F ^ R.E.Hη) ^ q F ^ r :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ ≤ (rho F ^ R.E.Hη) ^ q F ^ d :=
        pow_le_pow_right₀ (one_le_pow₀ (one_lt_rho (F := F)).le) (Nat.pow_le_pow_right hq hr)
    _ = rho F ^ ((R.E.Hη * q F ^ d : ℕ) : ℤ) := by rw [← pow_mul, zpow_natCast]

/-- A bound `ρ^{Hη q^d} ρ^{-(m - c₀) q^m} ≤ ρ^{-(m - c₀ - 1) q^m}` once `m ≥ Hη + d + c₀ + 1`. -/
theorem absorb_eta {d c m : ℕ} (Hη : ℕ) (hm : c + 1 + Hη + d ≤ m) :
    ((Hη * q F ^ d : ℕ) : ℤ) + (-(((m - c) * q F ^ m : ℕ) : ℤ)) ≤
      -(((m - (c + 1 + Hη + d)) * q F ^ m : ℕ) : ℤ) := by
  have hq : 2 ≤ q F := Fintype.one_lt_card
  have h1 : Hη * q F ^ d ≤ (1 + Hη + d) * q F ^ m := by
    have : q F ^ d ≤ q F ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    calc Hη * q F ^ d ≤ Hη * q F ^ m := Nat.mul_le_mul_left _ this
      _ ≤ (1 + Hη + d) * q F ^ m := Nat.mul_le_mul_right _ (by omega)
  have h2 : (m - c) * q F ^ m = (m - (c + 1 + Hη + d)) * q F ^ m + (1 + Hη + d) * q F ^ m := by
    rw [← add_mul]; congr 1; omega
  rw [h2]; push_cast; linarith

theorem norm_earlyη_le (i : Fin R.t) {d r n g : ℕ} (hr : r ≤ d)
    (hn : R.h₀ + R.c0η d ≤ n + 1) (hrn : r ≤ n) :
    ‖R.early n g r i‖ ≤ rho F ^ (-(((n + 1 - R.c0η d) * q F ^ (n + 1) : ℕ) : ℤ)) := by
  refine norm_sum_le_rho_zpow fun l _ => ?_
  have hh : R.aux.h₀ = R.h₀ := rfl
  have he := R.aux.norm_early_le (R.comp i l) (g := g) hr (by unfold c0η at hn; omega) hrn
  rw [norm_mul]
  calc ‖R.E.η l ^ (q F ^ r)‖ * ‖R.aux.early n g r (R.comp i l)‖
      ≤ rho F ^ ((R.E.Hη * q F ^ d : ℕ) : ℤ) *
          rho F ^ (-(((n + 1 - R.aux.c0 d) * q F ^ (n + 1) : ℕ) : ℤ)) :=
        mul_le_mul (R.norm_eta_pow_le l hr) he (norm_nonneg _) (rho_zpow_pos _).le
    _ ≤ _ := by
        rw [← zpow_add₀ rho_pos.ne']
        unfold c0η
        exact rho_zpow_le_rho_zpow (absorb_eta R.E.Hη (by unfold c0η at hn; omega))

theorem norm_lateη_le (i : Fin R.t) {d r n g : ℕ} (hr : r ≤ d)
    (hn : R.h₀ + R.c0η d ≤ n + 1) (hrn : r ≤ n) :
    ‖R.late n g r i‖ ≤ rho F ^ (-(((n + g + 1 - R.c0η d) * q F ^ (n + g + 1) : ℕ) : ℤ)) := by
  refine norm_sum_le_rho_zpow fun l _ => ?_
  have hh : R.aux.h₀ = R.h₀ := rfl
  have he := R.aux.norm_late_le (R.comp i l) (g := g) hr (by unfold c0η at hn; omega) hrn
  rw [norm_mul]
  calc ‖R.E.η l ^ (q F ^ r)‖ * ‖R.aux.late n g r (R.comp i l)‖
      ≤ rho F ^ ((R.E.Hη * q F ^ d : ℕ) : ℤ) *
          rho F ^ (-(((n + g + 1 - R.aux.c0 d) * q F ^ (n + g + 1) : ℕ) : ℤ)) :=
        mul_le_mul (R.norm_eta_pow_le l hr) he (norm_nonneg _) (rho_zpow_pos _).le
    _ ≤ _ := by
        rw [← zpow_add₀ rho_pos.ne']
        unfold c0η
        exact rho_zpow_le_rho_zpow (absorb_eta R.E.Hη (by unfold c0η at hn; omega))

end AlgKernelRelη

end

end Carlitz
