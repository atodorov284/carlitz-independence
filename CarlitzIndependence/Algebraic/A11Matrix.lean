module

public import CarlitzIndependence.Algebraic.A11TopShape
public import CarlitzIndependence.Algebraic.AlgT11Matrix

@[expose] public section

/-! # The cancellation matrix with `η`-columns

Rows `(W, a, μ, l)` (`Row`: the rows of (4.4) times the `η`-basis), columns `r`; the normalized
entry is `θ^{-q^n W r} K_{W,r}(n) X_a^{q^r} (θ^μ η_l)^{q^r}` (`tNorm`) with limit
`(x^a θ^μ η_l)^{q^r}` (`tendsto_tNorm`). Lemma 3.1 holds for the deleted row `y₀`
(`cancellationη`) once the limits `x^a θ^μ η_l` are `F`-independent (`hmon`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

namespace AlgKernelRelη

variable (R : AlgKernelRelη F) (Γ : Finset ℕ) (D T : ℕ)

/-- The auxiliary `KernelRel` with `t` indices (for `LowMono`, `T11Row`, weights). -/
def kr : KernelRel F := ⟨R.t, fun _ => 0, R.Q, R.h₀, R.hQ, 0⟩

/-- Rows `(W, a, μ, l)`. -/
abbrev Row := R.kr.T11Row Γ D T × Fin R.E.m

/-- The block (weight) of a row. -/
def block (y : R.Row Γ D T) : ℕ := y.1.1.1

/-- The number of columns minus one. -/
def dim : ℕ := Fintype.card (R.Row Γ D T) - 1

/-- `y^a = ∏ y_i^{a_i}`. -/
def monoη (a : R.kr.LowMono D) (y : Fin R.t → Ω F) : Ω F := ∏ i, y i ^ (a.1 i : ℕ)

/-- The column generator `θ^μ η_l`. -/
def colGen (μ : ℕ) (l : Fin R.E.m) : Ω F := AlgKernelRel.thetaPow (F := F) μ * R.E.η l

/-- The normalized entry. -/
def tNorm (n : ℕ) (y : R.Row Γ D T) (r : ℕ) : Ω F :=
  (uΩ : Ω F) ^ (q F ^ n * (y.1.1.1 * r)) * algebraMap (A F) (Ω F) (Kcan r n y.1.1.1) *
    R.monoη D y.1.2.1 (R.approx r n) * R.colGen (y.1.2.2 : ℕ) y.2 ^ (q F ^ r)

/-- The limits `x^a θ^μ η_l`. -/
def tLimit (y : R.Row Γ D T) : Ω F := R.monoη D y.1.2.1 R.x * R.colGen (y.1.2.2 : ℕ) y.2

variable {R Γ D T}

theorem tendsto_monoη (a : R.kr.LowMono D) (r : ℕ) :
    Tendsto (fun n => R.monoη D a (R.approx r n)) atTop (𝓝 (R.monoη D a R.x ^ (q F ^ r))) := by
  have h := tendsto_finsetProd (Finset.univ : Finset (Fin R.t)) fun i _ =>
    (R.tendsto_approx r i).pow (a.1 i : ℕ)
  have e : R.monoη D a R.x ^ (q F ^ r) = ∏ i, (R.x i ^ (q F ^ r)) ^ (a.1 i : ℕ) := by
    rw [monoη, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [e]
  exact h

theorem tendsto_tNorm (y : R.Row Γ D T) (r : ℕ) :
    Tendsto (fun n => R.tNorm Γ D T n y r) atTop (𝓝 (R.tLimit Γ D T y ^ (q F ^ r))) := by
  have h := ((AlgKernelRel.tendsto_normalized_KcanΩ (F := F) y.1.1.1 r).mul
    (R.tendsto_monoη y.1.2.1 r)).mul
    (tendsto_const_nhds (x := R.colGen (y.1.2.2 : ℕ) y.2 ^ (q F ^ r)))
  rw [one_mul, ← mul_pow] at h
  exact h

theorem card_row (y₀ : R.Row Γ D T) : Fintype.card (R.Row Γ D T) = R.dim Γ D T + 1 := by
  have : 0 < Fintype.card (R.Row Γ D T) := Fintype.card_pos_iff.mpr ⟨y₀⟩
  unfold dim
  omega

theorem linearIndependent_blockη
    (hmon : LinearIndependent F (fun a : R.kr.LowMono D × Fin (T + 1) × Fin R.E.m =>
      R.monoη D a.1 R.x * R.colGen (a.2.1 : ℕ) a.2.2)) (β : ℕ) :
    LinearIndependent F (fun y : {y : R.Row Γ D T // R.block Γ D T y = β} =>
      R.tLimit Γ D T y.1) := by
  classical
  let φ : {y : R.Row Γ D T // R.block Γ D T y = β} → R.kr.LowMono D × Fin (T + 1) × Fin R.E.m :=
    fun y => (y.1.1.2.1, y.1.1.2.2, y.1.2)
  have hφ : Function.Injective φ := by
    rintro ⟨⟨⟨⟨W, hW⟩, a, μ⟩, l⟩, hy⟩ ⟨⟨⟨⟨W', hW'⟩, a', μ'⟩, l'⟩, hy'⟩ h
    simp only [block] at hy hy'
    subst hy hy'
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  exact hmon.comp φ hφ

variable (y₀ : R.Row Γ D T)

/-- The normalized cofactor vector of the deleted row `y₀`. -/
def tCof (n : ℕ) (r : Fin (R.dim Γ D T + 1)) : Ω F :=
  BlockSystem.coeffVecΩ (R.block Γ D T) (card_row y₀) id (fun n y r => R.tNorm Γ D T n y r) y₀ n r

/-- The matrix entry `K_{W,r}(n) X_a^{q^r} (θ^μ η_l)^{q^r}`. -/
def tEntry (n : ℕ) (y : R.Row Γ D T) (r : ℕ) : Ω F :=
  BlockSystem.entryΩ (R.block Γ D T) id (fun n y r => R.tNorm Γ D T n y r) n y r

theorem sum_tEntry_mul_cof (y : R.Row Γ D T) (hy : y ≠ y₀) (n : ℕ) :
    ∑ r : Fin (R.dim Γ D T + 1), R.tEntry n y r.val * R.tCof y₀ n r = 0 :=
  BlockSystem.sum_entryΩ_mul_coeffVecΩ (R.block Γ D T) (card_row y₀) id _ y₀ y hy n

theorem tEntry_eq (n r : ℕ) (y : R.Row Γ D T) :
    R.tEntry n y r = algebraMap (A F) (Ω F) (Kcan r n y.1.1.1) *
      R.monoη D y.1.2.1 (R.approx r n) * R.colGen (y.1.2.2 : ℕ) y.2 ^ (q F ^ r) := by
  simp only [tEntry, BlockSystem.entryΩ, block, id, tNorm]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, inv_pow, inv_mul_cancel₀
    (pow_ne_zero _ (uΩ_ne_zero (F := F))), one_mul]

/-- ** and bounded cofactors, with `η`-columns.** -/
theorem cancellationη
    (hmon : LinearIndependent F (fun a : R.kr.LowMono D × Fin (T + 1) × Fin R.E.m =>
      R.monoη D a.1 R.x * R.colGen (a.2.1 : ℕ) a.2.2)) :
    (∃ c : Ω F, c ≠ 0 ∧ Tendsto (fun n => ∑ r : Fin (R.dim Γ D T + 1),
      R.tEntry n y₀ r.val * R.tCof y₀ n r) atTop (𝓝 c)) ∧
    ∀ r, ∃ C : ℤ, ∀ᶠ n in atTop, ‖R.tCof y₀ n r‖ ≤ rho F ^ C := by
  have ha := tendsto_tNorm (R := R) (Γ := Γ) (D := D) (T := T)
  refine ⟨BlockSystem.exists_target_limitΩ (R.block Γ D T) (card_row y₀) id
    strictMono_id _ (R.tLimit Γ D T) ha y₀ (linearIndependent_blockη hmon), fun r => ?_⟩
  exact BlockSystem.coeffVecΩ_bounded (R.block Γ D T) (card_row y₀) id
    strictMono_id _ (R.tLimit Γ D T) ha y₀ r

end AlgKernelRelη

end

end Carlitz
