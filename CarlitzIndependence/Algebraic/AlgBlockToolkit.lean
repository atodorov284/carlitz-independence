module

public import CarlitzIndependence.Algebraic.AlgBlockLimit
public import CarlitzIndependence.Kernels.BlockToolkit

@[expose] public section

/-! # The weighted block cancellation matrix over `Ω`

Port of `Kernels/BlockToolkit` to `Ω`: rows `ρ` with block labels and strictly increasing block
weights, entries `θ^{q^n wt(β) r} a_n(x, r)` with `a_n(x, r) → ξ(x)^{q^r}`. The normalized cofactor
vector of a target row annihilates every other row (`sum_entryΩ_mul_coeffVecΩ`), is eventually
bounded (`coeffVecΩ_bounded`), and pairs with the target row to a nonzero limit when the limits
are `F`-independent within each block (`exists_target_limitΩ`, ).
-/

namespace Carlitz

open Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

namespace BlockSystem

variable {ρ : Type*} [Fintype ρ] (blockOf : ρ → ℕ)
variable {d : ℕ} (hd : Fintype.card ρ = d + 1) (wt : ℕ → ℕ)

/-- The weighted matrix over `Ω` in `Fin` indexing. -/
def matΩ (a : ℕ → ρ → ℕ → Ω F) (n : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) (Ω F) :=
  Matrix.of fun i r =>
    (uΩ : Ω F)⁻¹ ^ (q F ^ n * (wt (blockOf (enum blockOf hd i)) * r.val)) *
      a n (enum blockOf hd i) r.val

/-- The normalized cofactor vector of the target row `x₀`. -/
def coeffVecΩ (a : ℕ → ρ → ℕ → Ω F) (x₀ : ρ) (n : ℕ) (r : Fin (d + 1)) : Ω F :=
  (uΩ : Ω F) ^ (q F ^ n * normExp blockOf hd wt) *
    cofactor (matΩ blockOf hd wt a n) ((enum blockOf hd).symm x₀) r

/-- The natural entry `θ^{q^n wt(β) r} a_n(x, r)`. -/
def entryΩ (a : ℕ → ρ → ℕ → Ω F) (n : ℕ) (x : ρ) (r : ℕ) : Ω F :=
  (uΩ : Ω F)⁻¹ ^ (q F ^ n * (wt (blockOf x) * r)) * a n x r

theorem matΩ_enum_symm (a : ℕ → ρ → ℕ → Ω F) (n : ℕ) (x : ρ) (r : Fin (d + 1)) :
    matΩ blockOf hd wt a n ((enum blockOf hd).symm x) r = entryΩ blockOf wt a n x r.val := by
  simp [matΩ, entryΩ]

/-- The cofactor vector annihilates every non-target row. -/
theorem sum_entryΩ_mul_coeffVecΩ (a : ℕ → ρ → ℕ → Ω F) (x₀ x : ρ) (hx : x ≠ x₀) (n : ℕ) :
    ∑ r : Fin (d + 1), entryΩ blockOf wt a n x r.val * coeffVecΩ blockOf hd wt a x₀ n r = 0 := by
  have hk : (enum blockOf hd).symm x ≠ (enum blockOf hd).symm x₀ :=
    fun h => hx ((enum blockOf hd).symm.injective h)
  have h := cofactor_annihilate_retained (matΩ blockOf hd wt a n) _ _ hk
  calc ∑ r : Fin (d + 1), entryΩ blockOf wt a n x r.val * coeffVecΩ blockOf hd wt a x₀ n r
      = ∑ r : Fin (d + 1), (uΩ : Ω F) ^ (q F ^ n * normExp blockOf hd wt) *
          (matΩ blockOf hd wt a n ((enum blockOf hd).symm x) r *
            cofactor (matΩ blockOf hd wt a n) ((enum blockOf hd).symm x₀) r) :=
        Finset.sum_congr rfl fun r _ => by rw [coeffVecΩ, matΩ_enum_symm]; ring
    _ = (uΩ : Ω F) ^ (q F ^ n * normExp blockOf hd wt) *
          ∑ r : Fin (d + 1), matΩ blockOf hd wt a n ((enum blockOf hd).symm x) r *
            cofactor (matΩ blockOf hd wt a n) ((enum blockOf hd).symm x₀) r :=
        (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [h, mul_zero]

theorem sum_target_mul_coeffVecΩ (a : ℕ → ρ → ℕ → Ω F) (x₀ : ρ) (n : ℕ) :
    ∑ r : Fin (d + 1), entryΩ blockOf wt a n x₀ r.val * coeffVecΩ blockOf hd wt a x₀ n r =
      (uΩ : Ω F) ^ (q F ^ n * normExp blockOf hd wt) * (matΩ blockOf hd wt a n).det := by
  calc ∑ r : Fin (d + 1), entryΩ blockOf wt a n x₀ r.val * coeffVecΩ blockOf hd wt a x₀ n r
      = ∑ r : Fin (d + 1), (uΩ : Ω F) ^ (q F ^ n * normExp blockOf hd wt) *
          (matΩ blockOf hd wt a n ((enum blockOf hd).symm x₀) r *
            cofactor (matΩ blockOf hd wt a n) ((enum blockOf hd).symm x₀) r) :=
        Finset.sum_congr rfl fun r _ => by rw [coeffVecΩ, matΩ_enum_symm]; ring
    _ = (uΩ : Ω F) ^ (q F ^ n * normExp blockOf hd wt) *
          ∑ r : Fin (d + 1), matΩ blockOf hd wt a n ((enum blockOf hd).symm x₀) r *
            cofactor (matΩ blockOf hd wt a n) ((enum blockOf hd).symm x₀) r :=
        (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [cofactor_pair_deleted]

variable (hwt : StrictMono wt) (a : ℕ → ρ → ℕ → Ω F) (ξ : ρ → Ω F)
  (ha : ∀ x r, Tendsto (fun n => a n x r) atTop (𝓝 (ξ x ^ (q F ^ r))))

include hwt ha in
theorem coeffVecΩ_bounded (x₀ : ρ) (r : Fin (d + 1)) :
    ∃ C : ℤ, ∀ᶠ n in atTop, ‖coeffVecΩ blockOf hd wt a x₀ n r‖ ≤ rho F ^ C := by
  obtain ⟨c, hc⟩ := tendsto_normalizedCofactorΩ (F := F) (blockOf_enum_monotone blockOf hd) hwt
    (fun n i r => a n (enum blockOf hd i) r.val)
    (fun i r => ξ (enum blockOf hd i) ^ (q F ^ r.val))
    (fun i r => ha _ _) ((enum blockOf hd).symm x₀) r
  exact eventually_norm_le_of_tendsto hc

include hwt ha in
/-- Lemma 2 over `Ω`: blockwise independence of the limits gives a nonzero target limit. -/
theorem exists_target_limitΩ (x₀ : ρ)
    (hind : ∀ β, LinearIndependent F (fun x : {x // blockOf x = β} => ξ x.val)) :
    ∃ c : Ω F, c ≠ 0 ∧ Tendsto (fun n => ∑ r : Fin (d + 1),
      entryΩ blockOf wt a n x₀ r.val * coeffVecΩ blockOf hd wt a x₀ n r) atTop (𝓝 c) := by
  classical
  let e := enum blockOf hd
  let blk : Fin (d + 1) → ℕ := fun i => blockOf (e i)
  let y : Fin (d + 1) → Ω F := fun i => ξ (e i)
  have hdet := tendsto_weightedDetΩ_blockDiagonal (F := F) (blockOf_enum_monotone blockOf hd) hwt
    (fun n i r => a n (e i) r.val) (fun i r => y i ^ (q F ^ r.val)) (fun i r => ha _ _)
  refine ⟨Matrix.det (fun i j : Fin (d + 1) =>
    if blk i = blk j then y i ^ (q F ^ j.val) else 0), ?_, ?_⟩
  · apply det_blockMask_moore_ne_zero (F := F) blk y
    · intro β
      let φ : {i // blk i = β} ≃ {x // blockOf x = β} :=
        e.subtypeEquiv (fun i => Iff.rfl)
      exact (hind β).comp φ φ.injective
    · exact fun β => monotone_fiber_consecutive (blockOf_enum_monotone blockOf hd) β
  · simp_rw [sum_target_mul_coeffVecΩ]
    exact hdet

end BlockSystem

end

end Carlitz
