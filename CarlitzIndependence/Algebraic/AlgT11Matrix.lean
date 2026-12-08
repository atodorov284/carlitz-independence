module

public import CarlitzIndependence.Algebraic.AlgBlockToolkit
public import CarlitzIndependence.Kernels.T11Matrix

@[expose] public section

/-! # The cancellation matrix (4.4) at algebraic arguments

Port of `Kernels/T11Matrix` to `Ω`. Rows `(W, a, μ)` (`KernelRel.T11Row`), columns `r`; the
normalized entry is `θ^{-q^n W r} K_{W,r}(n) X_a^{q^r} θ^{μ q^r}` and its limit
`(x^a θ^μ)^{q^r}` (`tendsto_t11NormΩ`, from `tendsto_normalized_Kcan` and the convergence of
the approximants, A5.5). Lemma 3.1 holds for the deleted row `y₀` (`t11_cancellationΩ`) as soon
as the limits `x^a θ^μ` are `F`-independent (`hmon`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

namespace AlgKernelRel

variable (R : AlgKernelRel F) (Γ : Finset ℕ) (D T : ℕ)

/-- `y^a = ∏ y_i^{a_i}` in `Ω`. -/
def mono (a : R.LowMono D) (y : Fin R.t → Ω F) : Ω F := ∏ i, y i ^ (a.1 i : ℕ)

/-- `θ^μ` in `Ω`, as the image of the polynomial `X^μ`. -/
def thetaPow (μ : ℕ) : Ω F := algebraMap (KInf F) (Ω F) (polynomialMap (X ^ μ))

/-- The normalized entry `θ^{-q^n W r} K_{W,r}(n) X_a^{q^r} θ^{μ q^r}`. -/
def t11Norm (n : ℕ) (y : R.T11Row Γ D T) (r : ℕ) : Ω F :=
  (uΩ : Ω F) ^ (q F ^ n * (y.1.1 * r)) * algebraMap (A F) (Ω F) (Kcan r n y.1.1) *
    R.mono D y.2.1 (R.approx r n) * thetaPow (y.2.2 : ℕ) ^ (q F ^ r)

/-- The limits `x^a θ^μ`. -/
def t11Limit (y : R.T11Row Γ D T) : Ω F := R.mono D y.2.1 R.x * thetaPow (y.2.2 : ℕ)

variable {R Γ D T}

theorem tendsto_mono (a : R.LowMono D) (r : ℕ) :
    Tendsto (fun n => R.mono D a (R.approx r n)) atTop (𝓝 (R.mono D a R.x ^ (q F ^ r))) := by
  have h := tendsto_finsetProd (Finset.univ : Finset (Fin R.t)) fun i _ =>
    (R.tendsto_approx r i).pow (a.1 i : ℕ)
  have e : R.mono D a R.x ^ (q F ^ r) = ∏ i, (R.x i ^ (q F ^ r)) ^ (a.1 i : ℕ) := by
    rw [mono, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [e]
  exact h

theorem tendsto_normalized_KcanΩ (W r : ℕ) :
    Tendsto (fun n : ℕ => (uΩ : Ω F) ^ (q F ^ n * (W * r)) *
      algebraMap (A F) (Ω F) (Kcan (F := F) r n W)) atTop (𝓝 1) := by
  have h := (continuous_algebraMap_KInf (F := F)).continuousAt.tendsto.comp
    (tendsto_normalized_Kcan (F := F) W r)
  rw [map_one] at h
  refine h.congr fun n => ?_
  simp [uΩ, algebraMap_AΩ]

theorem tendsto_t11Norm (y : R.T11Row Γ D T) (r : ℕ) :
    Tendsto (fun n => R.t11Norm Γ D T n y r) atTop (𝓝 (R.t11Limit Γ D T y ^ (q F ^ r))) := by
  have h := ((tendsto_normalized_KcanΩ (F := F) y.1.1 r).mul (R.tendsto_mono y.2.1 r)).mul
    (tendsto_const_nhds (x := thetaPow (F := F) (y.2.2 : ℕ) ^ (q F ^ r)))
  rw [one_mul, ← mul_pow] at h
  exact h

theorem linearIndependent_t11BlockΩ
    (hmon : LinearIndependent F (fun a : R.LowMono D × Fin (T + 1) =>
      R.mono D a.1 R.x * thetaPow (a.2 : ℕ))) (β : ℕ) :
    LinearIndependent F (fun y : {y : R.T11Row Γ D T // R.t11Block Γ D T y = β} =>
      R.t11Limit Γ D T y.1) := by
  classical
  by_cases hβ : β ∈ Γ
  · let φ : {y : R.T11Row Γ D T // R.t11Block Γ D T y = β} → R.LowMono D × Fin (T + 1) :=
      fun y => y.1.2
    have hφ : Function.Injective φ := by
      rintro ⟨⟨⟨W, hW⟩, a⟩, hy⟩ ⟨⟨⟨W', hW'⟩, a'⟩, hy'⟩ h
      simp only [KernelRel.t11Block] at hy hy'
      subst hy hy'
      simp only [φ] at h
      subst h
      rfl
    exact hmon.comp φ hφ
  · have : IsEmpty {y : R.T11Row Γ D T // R.t11Block Γ D T y = β} :=
      ⟨fun ⟨y, hy⟩ => hβ (by simp only [KernelRel.t11Block] at hy; rw [← hy]; exact y.1.2)⟩
    exact linearIndependent_empty_type

variable (y₀ : R.T11Row Γ D T)

/-- The normalized cofactor vector of the deleted row `y₀`. -/
def t11Cof (n : ℕ) (r : Fin (R.t11Dim Γ D T + 1)) : Ω F :=
  BlockSystem.coeffVecΩ (R.t11Block Γ D T) (KernelRel.card_t11Row y₀) id
    (fun n y r => R.t11Norm Γ D T n y r) y₀ n r

/-- The matrix entry `K_{W,r}(n) X_a^{q^r} θ^{μ q^r}`. -/
def t11Entry (n : ℕ) (y : R.T11Row Γ D T) (r : ℕ) : Ω F :=
  BlockSystem.entryΩ (R.t11Block Γ D T) id (fun n y r => R.t11Norm Γ D T n y r) n y r

theorem sum_t11Entry_mul_cof (y : R.T11Row Γ D T) (hy : y ≠ y₀) (n : ℕ) :
    ∑ r : Fin (R.t11Dim Γ D T + 1), R.t11Entry n y r.val * R.t11Cof y₀ n r = 0 :=
  BlockSystem.sum_entryΩ_mul_coeffVecΩ (R.t11Block Γ D T) (KernelRel.card_t11Row y₀) id _ y₀ y hy n

/-- ** and boundedness of the cofactors, at algebraic arguments.** -/
theorem t11_cancellationΩ
    (hmon : LinearIndependent F (fun a : R.LowMono D × Fin (T + 1) =>
      R.mono D a.1 R.x * thetaPow (a.2 : ℕ))) :
    (∃ c : Ω F, c ≠ 0 ∧ Tendsto (fun n => ∑ r : Fin (R.t11Dim Γ D T + 1),
      R.t11Entry n y₀ r.val * R.t11Cof y₀ n r) atTop (𝓝 c)) ∧
    ∀ r, ∃ C : ℤ, ∀ᶠ n in atTop, ‖R.t11Cof y₀ n r‖ ≤ rho F ^ C := by
  have ha := tendsto_t11Norm (R := R) (Γ := Γ) (D := D) (T := T)
  refine ⟨BlockSystem.exists_target_limitΩ (R.t11Block Γ D T) (KernelRel.card_t11Row y₀) id
    strictMono_id _ (R.t11Limit Γ D T) ha y₀ (linearIndependent_t11BlockΩ hmon), fun r => ?_⟩
  exact BlockSystem.coeffVecΩ_bounded (R.t11Block Γ D T) (KernelRel.card_t11Row y₀) id
    strictMono_id _ (R.t11Limit Γ D T) ha y₀ r

end AlgKernelRel

end

end Carlitz
