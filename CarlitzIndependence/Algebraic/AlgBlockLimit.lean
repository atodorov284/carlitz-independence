module

public import CarlitzIndependence.Algebraic.AlgApprox
public import CarlitzIndependence.LinearAlgebra.CofactorBound

@[expose] public section

/-! # Normalized weighted determinants and cofactors over `Ω`

Port of `LinearAlgebra/BlockLimit` and `LinearAlgebra/CofactorBound` to `Ω`, with
`u_Ω = ι(1/θ)` and `θ = u_Ω⁻¹`. The only analytic input is `u_Ω^{q^n d} → 0`
(`tendsto_scaled_uΩ_pow`), from the isometric embedding `K_∞ → Ω`.
-/

namespace Carlitz

open Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]
variable {m : ℕ}

attribute [local instance] kInfNormedField ΩnormedField

/-- `u = 1/θ` in `Ω`. -/
def uΩ : Ω F := algebraMap (KInf F) (Ω F) (u : KInf F)

omit [Fintype F] in
theorem continuous_algebraMap_KInf : Continuous (algebraMap (KInf F) (Ω F)) := by
  have : Isometry (algebraMap (KInf F) (Ω F)) :=
    AddMonoidHomClass.isometry_of_norm _ fun x => norm_algebraMap_KInf x
  exact this.continuous

omit [Fintype F] in
theorem uΩ_ne_zero : (uΩ : Ω F) ≠ 0 := by
  have hU : (u : KInf F) ≠ 0 := by
    intro hz
    have h := w_u (F := F)
    rw [hz, map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  exact (map_ne_zero _).mpr hU

theorem tendsto_scaled_uΩ_pow (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => (uΩ : Ω F) ^ (q F ^ n * d)) atTop (𝓝 0) := by
  have h := (continuous_algebraMap_KInf (F := F)).continuousAt.tendsto.comp
    (tendsto_scaled_u_pow (F := F) d hd)
  rw [map_zero] at h
  refine h.congr fun n => ?_
  simp [uΩ]

/-- **Normalized weighted determinants over `Ω`.** -/
theorem tendsto_weightedDetΩ_blockDiagonal {B : Type*} [LinearOrder B]
    {block : Fin m → B} {weight : B → ℕ} (hb : Monotone block) (hw : StrictMono weight)
    (a : ℕ → Matrix (Fin m) (Fin m) (Ω F)) (limit : Matrix (Fin m) (Fin m) (Ω F))
    (ha : ∀ i j, Tendsto (fun n => a n i j) atTop (𝓝 (limit i j))) :
    Tendsto (fun n : ℕ =>
      (uΩ : Ω F) ^ (q F ^ n * (∑ j : Fin m, weight (block j) * j.val)) *
        Matrix.det (fun i j : Fin m =>
          (uΩ : Ω F)⁻¹ ^ (q F ^ n * (weight (block i) * j.val)) * a n i j))
      atTop (𝓝 (Matrix.det (fun i j : Fin m => if block i = block j then limit i j else 0))) := by
  classical
  let C := ∑ j : Fin m, weight (block j) * j.val
  let score (σ : Equiv.Perm (Fin m)) := ∑ j : Fin m, weight (block (σ j)) * j.val
  have hscore (σ : Equiv.Perm (Fin m)) : score σ ≤ C :=
    blockAllocation_le (hw.monotone.comp hb) Fin.val_strictMono.monotone σ
  have hmatch (σ : Equiv.Perm (Fin m)) :
      score σ = C ↔ ∀ j, block (σ j) = block j :=
    blockAllocation_eq_iff hb hw Fin.val_strictMono σ
  let M (n : ℕ) : Matrix (Fin m) (Fin m) (Ω F) :=
    fun i j => (uΩ : Ω F)⁻¹ ^ (q F ^ n * (weight (block i) * j.val)) * a n i j
  let D : Matrix (Fin m) (Fin m) (Ω F) :=
    fun i j => if block i = block j then limit i j else 0
  let term (σ : Equiv.Perm (Fin m)) (n : ℕ) : Ω F :=
    Equiv.Perm.sign σ •
      ((uΩ : Ω F) ^ (q F ^ n * (C - score σ)) * ∏ j, a n (σ j) j)
  have he (n : ℕ) : (uΩ : Ω F) ^ (q F ^ n * C) * (M n).det = ∑ σ, term σ n := by
    rw [Matrix.det_apply]
    erw [Finset.mul_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))]
    apply Finset.sum_congr rfl
    intro σ _
    dsimp only [M, term]
    rw [mul_smul_comm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
      ← mul_assoc, inv_pow, ← pow_sub₀ _ (uΩ_ne_zero (F := F))]
    · congr 2
      rw [← Nat.mul_sub_left_distrib]
    · exact Nat.mul_le_mul_left _ (hscore σ)
  have ht (σ : Equiv.Perm (Fin m)) :
      Tendsto (term σ) atTop (𝓝 (Equiv.Perm.sign σ • ∏ j, D (σ j) j)) := by
    have hp : Tendsto (fun n => ∏ j, a n (σ j) j) atTop (𝓝 (∏ j, limit (σ j) j)) :=
      tendsto_finsetProd Finset.univ fun j _ => ha (σ j) j
    by_cases h : score σ = C
    · have hD (j : Fin m) : D (σ j) j = limit (σ j) j := by
        dsimp only [D]
        rw [ite_eq_left ((hmatch σ).mp h j)]
      simpa only [term, h, Nat.sub_self, mul_zero, pow_zero, one_mul, hD] using
        hp.const_smul (Equiv.Perm.sign σ)
    · have hlt : 0 < C - score σ := Nat.sub_pos_of_lt (lt_of_le_of_ne (hscore σ) h)
      have hd : (∏ j, D (σ j) j) = 0 := by
        have hbad : ∃ j, block (σ j) ≠ block j := by
          simpa only [not_forall] using mt (hmatch σ).mpr h
        obtain ⟨j, hj⟩ := hbad
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        dsimp only [D]
        rw [ite_eq_right hj]
      simpa only [term, hd, zero_mul] using
        ((tendsto_scaled_uΩ_pow (F := F) _ hlt).mul hp).const_smul (Equiv.Perm.sign σ)
  change Tendsto (fun n => (uΩ : Ω F) ^ (q F ^ n * C) * (M n).det) atTop (𝓝 D.det)
  simp_rw [he, Matrix.det_apply D]
  exact tendsto_finsetSum Finset.univ fun σ _ => ht σ

/-- **Normalized cofactors over `Ω` converge.** -/
theorem tendsto_normalizedCofactorΩ {B : Type*} [LinearOrder B]
    {block : Fin (m + 1) → B} {weight : B → ℕ} (hb : Monotone block) (hw : StrictMono weight)
    (a : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) (Ω F))
    (limit : Matrix (Fin (m + 1)) (Fin (m + 1)) (Ω F))
    (ha : ∀ i j, Tendsto (fun n => a n i j) atTop (𝓝 (limit i j)))
    (i j : Fin (m + 1)) :
    ∃ c : Ω F, Tendsto (fun n : ℕ =>
      (uΩ : Ω F) ^ (q F ^ n * (∑ k : Fin (m + 1), weight (block k) * k.val)) *
        cofactor (Matrix.of (fun k l : Fin (m + 1) =>
          (uΩ : Ω F)⁻¹ ^ (q F ^ n * (weight (block k) * l.val)) * a n k l)) i j)
      atTop (𝓝 c) := by
  classical
  let row : Fin (m + 1) → Ω F := Pi.single j 1
  let a' (n : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) (Ω F) :=
    fun k l => if k = i then
      (uΩ : Ω F) ^ (q F ^ n * (weight (block k) * l.val)) * row l else a n k l
  let limit' : Matrix (Fin (m + 1)) (Fin (m + 1)) (Ω F) :=
    fun k l => if k = i then
      if weight (block k) * l.val = 0 then row l else 0 else limit k l
  have ha' (k l : Fin (m + 1)) : Tendsto (fun n => a' n k l) atTop (𝓝 (limit' k l)) := by
    by_cases hk : k = i
    · subst k
      by_cases hw₀ : weight (block i) * l.val = 0
      · simpa only [a', limit', ↓reduceIte, hw₀, mul_zero, pow_zero, one_mul] using
          (tendsto_const_nhds (x := row l) (f := (atTop : Filter ℕ)))
      · simpa only [a', limit', ↓reduceIte, hw₀, zero_mul] using
          (tendsto_scaled_uΩ_pow (F := F) _ (Nat.pos_of_ne_zero hw₀)).mul_const (row l)
    · simpa only [a', limit', hk, ↓reduceIte] using ha k l
  have hM (n : ℕ) :
      (fun k l : Fin (m + 1) =>
        (uΩ : Ω F)⁻¹ ^ (q F ^ n * (weight (block k) * l.val)) * a' n k l) =
      (Matrix.of (fun k l : Fin (m + 1) =>
        (uΩ : Ω F)⁻¹ ^ (q F ^ n * (weight (block k) * l.val)) * a n k l)).updateRow i row := by
    funext k l
    by_cases hk : k = i
    · subst k
      simp only [a', ↓reduceIte, Matrix.updateRow_self, inv_pow, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ (uΩ_ne_zero (F := F))), one_mul]
    · simp [a', hk, Matrix.updateRow_ne]
  have hcofactor (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (Ω F)) :
      (M.updateRow i row).det = cofactor M i j := by
    rw [cofactor_eq_adjugate, Matrix.adjugate_def, Matrix.of_apply,
      Matrix.cramer_transpose_apply]
  refine ⟨Matrix.det (fun k l : Fin (m + 1) =>
    if block k = block l then limit' k l else 0), ?_⟩
  have h := tendsto_weightedDetΩ_blockDiagonal hb hw a' limit' ha'
  simpa only [hM, hcofactor] using h

end

end Carlitz
