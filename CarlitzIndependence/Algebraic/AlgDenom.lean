module

public import CarlitzIndependence.Algebraic.AlgT11Rest

@[expose] public section

/-! # Good scalars with a denominator ( at algebraic arguments)

`GD L δ H z` says that `δ z` is Good in `L` of height `H` (`z ∈ L`, `δ z` integral over `A`, all
conjugates of `δ z` at most `ρ^H`); it replaces `HasDenom δ z` of the `α = 1` engine. It is
closed under sums, products, powers, enlarging the denominator, determinants (`GD.det`) and the
normalized cofactor vectors of the block toolkit (`GD.coeffVecΩ`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

variable {L : IntermediateField (k F) (Ω F)}

/-- `δ z` is Good of height `H`. -/
def GD (L : IntermediateField (k F) (Ω F)) (δ : A F) (H : ℕ) (z : Ω F) : Prop :=
  Good L H (algebraMap (A F) (Ω F) δ * z)

namespace GD

variable {δ δ' : A F} {H H' : ℕ} {z z' : Ω F}

theorem mono (h : GD L δ H z) (hH : H ≤ H') : GD L δ H' z := Good.mono h hH

theorem zero (δ : A F) (H : ℕ) : GD L δ H 0 := by
  unfold GD; rw [mul_zero]; exact Good.zero H

theorem add (h : GD L δ H z) (h' : GD L δ H z') : GD L δ H (z + z') := by
  unfold GD at *; rw [mul_add]; exact h.add h'

theorem neg (h : GD L δ H z) : GD L δ H (-z) := by
  unfold GD at *; rw [mul_neg]; exact h.neg

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Ω F} (h : ∀ i ∈ s, GD L δ H (f i)) :
    GD L δ H (∑ i ∈ s, f i) := by
  unfold GD at *; rw [Finset.mul_sum]; exact Good.sum s h

theorem mul (h : GD L δ H z) (h' : GD L δ' H' z') : GD L (δ * δ') (H + H') (z * z') := by
  unfold GD at *
  rw [map_mul, show algebraMap (A F) (Ω F) δ * algebraMap (A F) (Ω F) δ' * (z * z') =
    (algebraMap (A F) (Ω F) δ * z) * (algebraMap (A F) (Ω F) δ' * z') by ring]
  exact h.mul h'

theorem one : GD L 1 0 (1 : Ω F) := by
  unfold GD; rw [map_one, one_mul]; exact Good.one 0

theorem ofA {a : A F} {H : ℕ} (ha : a.natDegree ≤ H) : GD L 1 H (algebraMap (A F) (Ω F) a) := by
  unfold GD; rw [map_one, one_mul]; exact Good.algebraMap_A ha

theorem pow (h : GD L δ H z) (m : ℕ) : GD L (δ ^ m) (m * H) (z ^ m) := by
  induction m with
  | zero => simpa using one (L := L)
  | succ m ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h

theorem prod {ι : Type*} (s : Finset ι) {δ : ι → A F} {Hf : ι → ℕ} {f : ι → Ω F}
    (h : ∀ i ∈ s, GD L (δ i) (Hf i) (f i)) :
    GD L (∏ i ∈ s, δ i) (∑ i ∈ s, Hf i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one (L := L)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Enlarging the denominator by `e` costs `deg e`. -/
theorem mul_denom (h : GD L δ H z) {e : A F} {E : ℕ} (he : e.natDegree ≤ E) :
    GD L (δ * e) (H + E) z := by
  unfold GD at *
  rw [map_mul, mul_right_comm]
  exact h.mul (Good.algebraMap_A he)

theorem of_dvd (h : GD L δ H z) {δ' : A F} (hd : δ ∣ δ') {E : ℕ}
    (hE : δ'.natDegree ≤ δ.natDegree + E) (hδ : δ ≠ 0) : GD L δ' (H + E) z := by
  obtain ⟨e, rfl⟩ := hd
  have : e.natDegree ≤ E := by
    by_cases he0 : e = 0
    · simp [he0]
    · rw [natDegree_mul hδ he0] at hE; omega
  exact h.mul_denom this

/-- **Determinants.** -/
theorem det {m : ℕ} (M : Matrix (Fin m) (Fin m) (Ω F)) (h : ∀ i j, GD L δ H (M i j)) :
    GD L (δ ^ m) (m * H) M.det := by
  classical
  rw [Matrix.det_apply]
  apply sum
  intro σ _
  have hp : GD L (∏ _i : Fin m, δ) (∑ _i : Fin m, H) (∏ i, M (σ i) i) :=
    prod Finset.univ fun i _ => h (σ i) i
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.neg

theorem cofactor {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (Ω F)) (i j : Fin (m + 1))
    (h : ∀ a b, a ≠ i → GD L δ H (M a b)) : GD L (δ ^ m) (m * H) (cofactor M i j) := by
  rw [Carlitz.cofactor]
  have hd := det (M.submatrix i.succAbove j.succAbove) fun a b => h _ _ (Fin.succAbove_ne i a)
  rcases neg_one_pow_eq_or (Ω F) (i + j : ℕ) with hs | hs
  · rw [hs, one_mul]; exact hd
  · rw [hs, neg_one_mul]; exact hd.neg

end GD

variable [Fintype F]

namespace BlockSystem

variable {ρ : Type*} [Fintype ρ] (blockOf : ρ → ℕ)
variable {d : ℕ} (hd : Fintype.card ρ = d + 1) (wt : ℕ → ℕ)

/-- **Normalized cofactor vectors**: if every non-target entry is `GD δ H`, the cofactor vector
is `GD (θ^{q^n NE} δ^d) (d H)`. -/
theorem GD_coeffVecΩ (a : ℕ → ρ → ℕ → Ω F) (x₀ : ρ) (n : ℕ) {δ : A F} {H : ℕ}
    (hent : ∀ x, x ≠ x₀ → ∀ r : Fin (d + 1), GD L δ H (entryΩ blockOf wt a n x r.val))
    (r : Fin (d + 1)) :
    GD L (X ^ (q F ^ n * normExp blockOf hd wt) * δ ^ d) (d * H)
      (coeffVecΩ blockOf hd wt a x₀ n r) := by
  set e := enum blockOf hd
  have hc : GD L (δ ^ d) (d * H)
      (cofactor (matΩ blockOf hd wt a n) (e.symm x₀) r) := by
    apply GD.cofactor
    intro i c hi
    have hne : e i ≠ x₀ := fun h' => hi (by rw [← h', Equiv.symm_apply_apply])
    have h := matΩ_enum_symm blockOf hd wt a n (e i) c
    rw [Equiv.symm_apply_apply] at h
    rw [h]
    exact hent _ hne c
  unfold GD at hc ⊢
  have hX : algebraMap (A F) (Ω F) (X ^ (q F ^ n * normExp blockOf hd wt)) *
      (uΩ : Ω F) ^ (q F ^ n * normExp blockOf hd wt) = 1 := by
    rw [map_pow, ← mul_pow]
    have : algebraMap (A F) (Ω F) X * uΩ = 1 := by
      rw [← algebraMap_polynomialMap, uΩ, ← map_mul]
      have hX' : polynomialMap (X : A F) = theta := by simp [polynomialMap]
      rw [hX', theta, inv_mul_cancel₀]
      · exact map_one _
      · intro h0
        have h := w_u (F := F)
        rw [h0, map_zero] at h
        exact WithZero.exp_ne_zero h.symm
    rw [this, one_pow]
  rw [coeffVecΩ, map_mul, show algebraMap (A F) (Ω F) (X ^ (q F ^ n * normExp blockOf hd wt)) *
      algebraMap (A F) (Ω F) (δ ^ d) * ((uΩ : Ω F) ^ (q F ^ n * normExp blockOf hd wt) *
        cofactor (matΩ blockOf hd wt a n) (e.symm x₀) r) =
      (algebraMap (A F) (Ω F) (X ^ (q F ^ n * normExp blockOf hd wt)) *
        (uΩ : Ω F) ^ (q F ^ n * normExp blockOf hd wt)) *
        (algebraMap (A F) (Ω F) (δ ^ d) * cofactor (matΩ blockOf hd wt a n) (e.symm x₀) r) by
      ring, hX, one_mul]
  exact hc

end BlockSystem

end

end Carlitz
