module

public import CarlitzIndependence.Algebraic.AlgLemma62
public import CarlitzIndependence.Kernels.PeriodMatrix

@[expose] public section

/-! # The cancellation matrix of at algebraic arguments

Port of `Kernels/PeriodMatrix` to `Ω`. Rows: the target row, the period rows `(b, i)` (block `0`)
and the exponential rows `(W, a, b, μ)` (block `W`), as in `KernelRel.Row`. The period-side
quantities (`H`, the prefix powers, the period coefficients) live in `K∞` and are mapped by
`ι: K∞ → Ω`; only the approximants depend on the arguments. Under the analytic inputs every
normalized entry converges (`tendsto_normEntry`), the limits are blockwise `F`-independent
(`linearIndependent_block`), and Lemma 3.1 holds for the target row (`cancellation`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

local instance towerFkΩ_PM : IsScalarTower F (k F) (Ω F) :=
  IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap (KInf F) (Ω F) (algebraMap F (KInf F) a) =
      algebraMap (KInf F) (Ω F) (fractionMap (algebraMap F (k F) a))
    rw [fractionMap.commutes]

omit [Fintype F] in
/-- The period rows over `Ω`: a target whose coefficient has degree `> L` somewhere is
independent of the rows `X^{i+1} u_b`. -/
theorem linearIndependent_periodPolynomialRowsΩ {ι : Type*} [Fintype ι] (L : ℕ) (u : ι → Ω F)
    (hu : LinearIndependent (k F) u) (f : ι → A F) (hf : ∃ i, L < (f i).natDegree) :
    LinearIndependent F (fun o : Option (ι × Fin L) =>
      o.casesOn' (∑ i, algebraMap (A F) (k F) (f i) • u i)
        (fun p => algebraMap (A F) (k F) (X ^ (p.2.val + 1)) • u p.1)) := by
  let g := IsScalarTower.toAlgHom F (A F) (k F)
  have hg : Function.Injective g := IsFractionRing.injective (A F) (k F)
  let v (i : Fin L) : A F := X ^ (i.val + 1)
  have hv : LinearIndependent F v := by
    have hh := (basisMonomials F).linearIndependent.comp (fun i : Fin L => i.val + 1)
      (by intro i j h; change i.val + 1 = j.val + 1 at h; exact Fin.ext (Nat.add_right_cancel h))
    simpa [v, Function.comp_def, coe_basisMonomials, monomial_one_right_eq_X_pow] using hh
  have hv' : LinearIndependent F (g ∘ v) :=
    hv.map' g.toLinearMap (LinearMap.ker_eq_bot.mpr hg)
  apply linearIndependent_periodRows_withTarget u (g ∘ v) (fun i => g (f i)) hu hv'
  obtain ⟨i, hi⟩ := hf
  refine ⟨i, ?_⟩
  intro hspan
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hspan
  have he : (∑ j, c j • v j) = f i := by
    apply hg
    simpa only [map_sum, map_smul, Function.comp_def] using hc
  have hdeg : (∑ j, c j • v j).natDegree ≤ L := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    apply (natDegree_smul_le _ _).trans
    dsimp only [v]
    rw [natDegree_pow, natDegree_X, mul_one]
    exact j.isLt
  exact (not_le_of_gt hi) (he ▸ hdeg)

omit [Fintype F] in
theorem linearIndependent_mul_leftΩ {ι : Type*} {v : ι → Ω F} (hv : LinearIndependent F v)
    {β : Ω F} (hβ : β ≠ 0) : LinearIndependent F (fun i => β * v i) := by
  classical
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hg i hi
  apply hv s g _ i hi
  simp only [Algebra.smul_def] at hg ⊢
  have : β * ∑ i ∈ s, algebraMap F (Ω F) (g i) * v i = 0 := by
    rw [Finset.mul_sum, ← hg]
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact (mul_eq_zero.mp this).resolve_left hβ

namespace AlgKernelRel

variable (R : AlgKernelRel F)

/-- `ι: K∞ → Ω`. -/
abbrev ιK : KInf F →+* Ω F := algebraMap (KInf F) (Ω F)

/-- The relation term `u_b = P_b(x) H^b` in `Ω`. -/
def relTerm (b : ℕ) : Ω F := R.evalTw 0 R.x (R.P.coeff b) * ιK (H (F := F)) ^ b

/-- `P_b^{(r)}(X_r)`. -/
def pvalB (r n b : ℕ) : Ω F := R.pval r n (R.P.coeff b)

/-- The normalized entry over `Ω`. -/
def normEntry (L ν D g : ℕ) {Γ : Finset ℕ} {B T : ℕ} (n : ℕ) :
    R.Row L Γ D B T → ℕ → Ω F
  | Sum.inl none, r => R.colMul D g n r * ∑ b ∈ R.Iplus,
      R.pvalB r n b * ιK (prefixPow (F := F) n r) ^ b *
        ιK (polynomialMap (periodCoeff F b ν)) ^ (q F ^ r)
  | Sum.inl (some (b, i)), r => R.colMul D g n r * R.pvalB r n b.1 *
      ιK (prefixPow (F := F) n r) ^ b.1 * ιK (polynomialMap (X ^ (i.val + 1))) ^ (q F ^ r)
  | Sum.inr ⟨W, a, b, μ⟩, r => (uΩ : Ω F) ^ (q F ^ n * (W.1 * r)) *
      algebraMap (A F) (Ω F) (Kcan r n W.1) * R.mono D a (R.approx r n) *
      ιK (prefixPow (F := F) n r) ^ (b : ℕ) * thetaPow (μ : ℕ) ^ (q F ^ r)

/-- The limits (`β = lc(Q)^{Dg}`). -/
def limitVec (L ν : ℕ) {Γ : Finset ℕ} {D B T : ℕ} (β : Ω F) : R.Row L Γ D B T → Ω F
  | Sum.inl none => β * ∑ b ∈ R.Iplus, R.relTerm b * ιK (polynomialMap (periodCoeff F b ν))
  | Sum.inl (some (b, i)) => β * R.relTerm b.1 * ιK (polynomialMap (X ^ (i.val + 1)))
  | Sum.inr ⟨_, a, b, μ⟩ => R.mono D a R.x * ιK (H (F := F)) ^ (b : ℕ) * thetaPow (μ : ℕ)

theorem continuous_evalTw (r : ℕ) (p : MvPolynomial (Fin R.t) (A F)) :
    Continuous fun y : Fin R.t → Ω F => R.evalTw r y p := by
  have : (fun y : Fin R.t → Ω F => R.evalTw r y p) =
      fun y => MvPolynomial.eval y (p.map (twHomΩ r)) := by
    funext y
    rw [evalTw, MvPolynomial.eval₂_eq_eval_map]
  rw [this]
  exact MvPolynomial.continuous_eval _

theorem tendsto_pvalB (r b : ℕ) :
    Tendsto (fun n => R.pvalB r n b) atTop
      (𝓝 (R.evalTw 0 R.x (R.P.coeff b) ^ (q F ^ r))) := by
  rw [← R.evalTw_pow]
  exact ((R.continuous_evalTw r _).tendsto _).comp
    (tendsto_pi_nhds.mpr fun i => R.tendsto_approx r i)

omit [Fintype F] in
theorem tendsto_ιK {f : ℕ → KInf F} {c : KInf F} (h : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun n => ιK (f n)) atTop (𝓝 (ιK c)) :=
  (continuous_algebraMap_KInf (F := F)).continuousAt.tendsto.comp h

/-- Every normalized entry converges to the `q^r`-th power of its limit. -/
theorem tendsto_normEntry (L ν D g : ℕ) {Γ : Finset ℕ} {B T : ℕ} (β : Ω F)
    (hC : ∀ r, Tendsto (fun n => R.colMul D g n r) atTop (𝓝 (β ^ (q F ^ r))))
    (x : R.Row L Γ D B T) (r : ℕ) :
    Tendsto (fun n => R.normEntry L ν D g n x r) atTop
      (𝓝 (R.limitVec L ν β x ^ (q F ^ r))) := by
  have hP := fun r => tendsto_ιK (tendsto_prefixPow (F := F) r)
  simp only [map_pow] at hP
  rcases x with (_ | ⟨b, i⟩) | ⟨W, a, b, μ⟩
  · have hlim : R.limitVec L ν β (Sum.inl none : R.Row L Γ D B T) ^ (q F ^ r) =
        β ^ (q F ^ r) * ∑ b ∈ R.Iplus, R.evalTw 0 R.x (R.P.coeff b) ^ (q F ^ r) *
          (ιK (H (F := F)) ^ (q F ^ r)) ^ b *
            ιK (polynomialMap (periodCoeff F b ν)) ^ (q F ^ r) := by
      simp only [limitVec, relTerm]
      rw [mul_pow, ← omegaFrobenius_apply r (∑ b ∈ R.Iplus, _), map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      simp only [map_mul, map_pow, omegaFrobenius_apply]
    rw [hlim]
    show Tendsto (fun n => R.colMul D g n r * ∑ b ∈ R.Iplus,
      R.pvalB r n b * ιK (prefixPow (F := F) n r) ^ b *
        ιK (polynomialMap (periodCoeff F b ν)) ^ (q F ^ r)) atTop _
    exact (hC r).mul (tendsto_finsetSum _ fun b _ =>
      ((R.tendsto_pvalB r b).mul ((hP r).pow b)).mul tendsto_const_nhds)
  · have hlim : R.limitVec L ν β (Sum.inl (some (b, i)) : R.Row L Γ D B T) ^ (q F ^ r) =
        β ^ (q F ^ r) * R.evalTw 0 R.x (R.P.coeff b.1) ^ (q F ^ r) *
          (ιK (H (F := F)) ^ (q F ^ r)) ^ b.1 *
            ιK (polynomialMap (X ^ (i.val + 1))) ^ (q F ^ r) := by
      simp only [limitVec, relTerm]
      ring
    rw [hlim]
    exact (((hC r).mul (R.tendsto_pvalB r b.1)).mul ((hP r).pow b.1)).mul tendsto_const_nhds
  · have hlim : R.limitVec L ν β (Sum.inr ⟨W, a, b, μ⟩ : R.Row L Γ D B T) ^ (q F ^ r) =
        1 * R.mono D a R.x ^ (q F ^ r) * (ιK (H (F := F)) ^ (q F ^ r)) ^ (b : ℕ) *
          thetaPow (F := F) (μ : ℕ) ^ (q F ^ r) := by
      simp only [limitVec]
      ring
    rw [hlim]
    exact (((tendsto_normalized_KcanΩ (F := F) W.1 r).mul (R.tendsto_mono a r)).mul
      ((hP r).pow _)).mul tendsto_const_nhds

/-- Lemma 3.1's hypothesis over `Ω`: the limits are `F`-independent within every block. -/
theorem linearIndependent_block {L ν D B T : ℕ} {Γ : Finset ℕ} {β : Ω F} (hβ : β ≠ 0)
    (h0Γ : 0 ∉ Γ)
    (hu : LinearIndependent (k F) (fun b : {b // b ∈ R.Iplus} => R.relTerm b))
    (hsurv : ∃ b ∈ R.Iplus, L < (periodCoeff F b ν).natDegree)
    (hexp : LinearIndependent F (fun y : R.LowMono D × Fin (B + 1) × Fin (T + 1) =>
      R.mono D y.1 R.x * ιK (H (F := F)) ^ (y.2.1 : ℕ) * thetaPow (y.2.2 : ℕ)))
    (β' : ℕ) :
    LinearIndependent F (fun x : {x : R.Row L Γ D B T // KernelRel.rowBlock x = β'} =>
      R.limitVec L ν β x.1) := by
  classical
  rcases Nat.eq_zero_or_pos β' with rfl | hβ'
  · obtain ⟨b, hb, hL⟩ := hsurv
    have hP := linearIndependent_periodPolynomialRowsΩ (F := F) L
      (fun b : {b // b ∈ R.Iplus} => R.relTerm b) hu (fun b => periodCoeff F b ν)
      ⟨⟨b, hb⟩, hL⟩
    have hP' := (linearIndependent_mul_leftΩ hP hβ).comp
      (KernelRel.toPeriodRow (R := R.toKernelRel) (L := L) (Γ := Γ) (D := D) (B := B) (T := T)
        h0Γ) (KernelRel.toPeriodRow_injective h0Γ)
    convert hP' using 1
    funext ⟨x, hx⟩
    have hsm : ∀ (c : A F) (z : Ω F), algebraMap (A F) (k F) c • z =
        ιK (polynomialMap c) * z := fun c z => by
      rw [Algebra.smul_def]; exact congrArg (· * z) (algebraMap_AΩ c)
    rcases x with (_ | ⟨b, i⟩) | y
    · simp only [KernelRel.toPeriodRow, Function.comp_apply, Option.casesOn'_none, limitVec, hsm]
      rw [← Finset.sum_coe_sort R.Iplus]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      ring
    · simp only [KernelRel.toPeriodRow, Function.comp_apply, Option.casesOn'_some, limitVec, hsm]
      ring
    · exact (h0Γ (by simp only [KernelRel.rowBlock] at hx; rw [← hx]; exact y.1.2)).elim
  · by_cases hΓ : β' ∈ Γ
    · have hE := hexp.comp
        (KernelRel.toExpRow (R := R.toKernelRel) (L := L) (Γ := Γ) (D := D) (B := B) (T := T)
          β' h0Γ hβ'.ne') (KernelRel.toExpRow_injective β' h0Γ hβ'.ne')
      convert hE using 1
      funext ⟨x, hx⟩
      rcases x with o | ⟨W, a, b, μ⟩
      · exact absurd hx.symm (by simpa [KernelRel.rowBlock] using hβ'.ne')
      · simp [KernelRel.toExpRow, limitVec]
    · have : IsEmpty {x : R.Row L Γ D B T // KernelRel.rowBlock x = β'} := by
        refine ⟨fun ⟨x, hx⟩ => ?_⟩
        rcases x with o | y
        · exact absurd hx.symm (by simpa [KernelRel.rowBlock] using hβ'.ne')
        · exact hΓ (by simp only [KernelRel.rowBlock] at hx; rw [← hx]; exact y.1.2)
      exact linearIndependent_empty_type

variable (L ν D g : ℕ) (Γ : Finset ℕ) (B T : ℕ)

/-- The normalized cofactor vector of the target row. -/
def cof (n : ℕ) (r : Fin (R.dim L D Γ B T + 1)) : Ω F :=
  BlockSystem.coeffVecΩ KernelRel.rowBlock (R.card_row L D Γ B T) id
    (fun n x r => R.normEntry L ν D g n x r) (Sum.inl none) n r

/-- The matrix entry. -/
def matEntry (n : ℕ) (x : R.Row L Γ D B T) (r : ℕ) : Ω F :=
  BlockSystem.entryΩ KernelRel.rowBlock id (fun n x r => R.normEntry L ν D g n x r) n x r

theorem sum_matEntry_mul_cof (x : R.Row L Γ D B T) (hx : x ≠ Sum.inl none) (n : ℕ) :
    ∑ r : Fin (R.dim L D Γ B T + 1),
      R.matEntry L ν D g Γ B T n x r.val * R.cof L ν D g Γ B T n r = 0 :=
  BlockSystem.sum_entryΩ_mul_coeffVecΩ KernelRel.rowBlock (R.card_row L D Γ B T) id _ _ x hx n

variable {L ν D g Γ B T}

/-- **Lemma 3.1 for the matrix of** at algebraic arguments. -/
theorem cancellation {β : Ω F} (hβ : β ≠ 0) (h0Γ : 0 ∉ Γ)
    (hu : LinearIndependent (k F) (fun b : {b // b ∈ R.Iplus} => R.relTerm b))
    (hsurv : ∃ b ∈ R.Iplus, L < (periodCoeff F b ν).natDegree)
    (hexp : LinearIndependent F (fun y : R.LowMono D × Fin (B + 1) × Fin (T + 1) =>
      R.mono D y.1 R.x * ιK (H (F := F)) ^ (y.2.1 : ℕ) * thetaPow (y.2.2 : ℕ)))
    (hC : ∀ r, Tendsto (fun n => R.colMul D g n r) atTop (𝓝 (β ^ (q F ^ r)))) :
    (∃ c : Ω F, c ≠ 0 ∧ Tendsto (fun n => ∑ r : Fin (R.dim L D Γ B T + 1),
      R.matEntry L ν D g Γ B T n (Sum.inl none) r.val * R.cof L ν D g Γ B T n r) atTop (𝓝 c)) ∧
    ∀ r, ∃ C : ℤ, ∀ᶠ n in atTop, ‖R.cof L ν D g Γ B T n r‖ ≤ rho F ^ C := by
  have ha := R.tendsto_normEntry (Γ := Γ) (B := B) (T := T) L ν D g β hC
  refine ⟨BlockSystem.exists_target_limitΩ KernelRel.rowBlock (R.card_row L D Γ B T) id
    strictMono_id _ (R.limitVec L ν β) ha (Sum.inl none)
    (R.linearIndependent_block hβ h0Γ hu hsurv hexp), fun r => ?_⟩
  exact BlockSystem.coeffVecΩ_bounded KernelRel.rowBlock (R.card_row L D Γ B T) id strictMono_id _
    (R.limitVec L ν β) ha (Sum.inl none) r

end AlgKernelRel

end

end Carlitz
