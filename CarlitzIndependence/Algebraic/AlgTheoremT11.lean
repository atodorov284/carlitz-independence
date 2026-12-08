module

public import CarlitzIndependence.Algebraic.AlgT11Surv
public import CarlitzIndependence.Kernels.Final

@[expose] public section

/-! # Theorem 1 at algebraic arguments

For arguments `α_i` in a finite extension `L/k` inside `Ω`, Good of height `cα` (integral over
`A`, conjugates `≤ ρ^{cα}`), and kernels `N_i/Q` over `A`: under condition (2) for the sequences
`α_i^{q^h} K_ℓ(T_h) R_i^{(ℓ)}(T_h)` (`Cond2Ω`), the values
`x_i = ∑_{h ≥ h₀} α_i^{q^h} N_i(T_h)/(Q(T_h) D_h)` satisfy no nonzero polynomial relation over `A`
(`eq_zero_of_relation_T11Ω`). The outer argument is that of `Kernels/TheoremT11` (minimal relation,
top translation index, residue, parameters), with the size condition inflated by `κ = [L: k]`
and the survivor from A6.7.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

omit [Fintype F] in
/-- R7f over `Ω`: independence of `v_i` over `A` gives independence of `v_i θ^μ` over `F`. -/
theorem linearIndependent_mul_thetaPowΩ {ι : Type*} [Fintype ι] (v : ι → Ω F) (T : ℕ)
    (hv : ∀ e : ι → A F, ∑ i, algebraMap (A F) (Ω F) (e i) * v i = 0 → ∀ i, e i = 0) :
    LinearIndependent F (fun y : ι × Fin (T + 1) =>
      v y.1 * AlgKernelRel.thetaPow (F := F) (y.2 : ℕ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc y
  let e : ι → A F := fun i => ∑ μ : Fin (T + 1), Polynomial.C (c (i, μ)) * X ^ (μ : ℕ)
  have he : ∑ i, algebraMap (A F) (Ω F) (e i) * v i = 0 := by
    rw [← hc, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [e, map_sum, Finset.sum_mul, map_mul]
    apply Finset.sum_congr rfl
    intro μ _
    rw [Algebra.smul_def, AlgKernelRel.thetaPow, algebraMap_polynomialMap,
      show algebraMap F (Ω F) (c (i, μ)) = algebraMap (A F) (Ω F) (Polynomial.C (c (i, μ))) by
        rw [← algebraMap_polynomialMap, ← algebraMap_KInf_eq]; rfl]
    ring
  have h0 := hv e he y.1
  have hco := congrArg (fun p : A F => p.coeff (y.2 : ℕ)) h0
  simp only [e, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hco
  rw [Finset.sum_eq_single y.2] at hco
  · simpa using hco
  · intro μ _ hμ
    have : ¬ ((y.2 : ℕ) = (μ : ℕ)) := fun h => hμ (Fin.ext h.symm)
    simp only [this, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

namespace AlgKernelRel

variable (R : AlgKernelRel F)

theorem colMul_eq (D g n r : ℕ) :
    R.colMul D g n r = algebraMap (KInf F) (Ω F) (R.toKernelRel.colMul D g n r) := by
  rw [colMul, KernelRel.colMul, map_mul, map_pow, map_pow, algebraMap_Qtw]
  rfl

theorem colMul_bounded (D g r : ℕ) :
    ∃ C : ℤ, ∀ᶠ n in atTop, ‖R.colMul D g n r‖ ≤ rho F ^ C := by
  obtain ⟨β, -, hC⟩ := colMulLimit_holds R.toKernelRel D g
  have h := (continuous_algebraMap_KInf (F := F)).continuousAt.tendsto.comp (hC r)
  obtain ⟨C, hC'⟩ := eventually_norm_le_of_tendsto h
  exact ⟨C, hC'.mono fun n hn => by rw [colMul_eq]; exact hn⟩

theorem qtw_zero_ne_zero (g : ℕ) : ∀ᶠ n in atTop, QtwΩ (Qtot R.Q n g) 0 ≠ 0 :=
  (qtotZeroNonzero_holds R.toKernelRel g).mono fun n hn => by
    rw [← algebraMap_Qtw]; exact (_root_.map_ne_zero _).mpr hn

theorem evalTw_zero (y : Fin R.t → Ω F) (p : MvPolynomial (Fin R.t) (A F)) :
    R.evalTw 0 y p = MvPolynomial.eval₂ (algebraMap (A F) (Ω F)) y p := by
  rw [evalTw]
  congr 1
  refine RingHom.ext fun c => ?_
  rw [twHomΩ, RingHom.comp_apply, KernelRel.twHom_apply, pow_zero, pow_one,
    algebraMap_polynomialMap]

end AlgKernelRel

variable (F) in
/-- **Condition (2) at algebraic arguments**: no eventual `A`-linear relation among the sequences
`α_i^{q^h} K_ℓ(T_h) R_i^{(ℓ)}(T_h)`. -/
def Cond2Ω {t : ℕ} (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F)) (α : Fin t → Ω F) :
    Prop :=
  ∀ (s : Finset (Fin t × ℕ)) (d : Fin t × ℕ → A F),
    (∀ᶠ h in atTop, ∑ x ∈ s, algebraMap (A F) (Ω F) (d x) *
      (α x.1 ^ (q F ^ h) * algebraMap (KInf F) (Ω F) (kernelSequence (N x.1) Q x.2 h)) = 0) →
      ∀ x ∈ s, d x = 0

/-- The value `∑_{h ≥ h₀} α^{q^h} N(T_h)/(Q(T_h) D_h)`. -/
def algValue (α : Ω F) (N Q : Polynomial (A F)) (h₀ : ℕ) : Ω F :=
  seriesValue α N Q - ∑ h ∈ Finset.range h₀, seriesTerm α N Q h

/-- **Theorem 1 at algebraic arguments** (reverse implication). -/
theorem eq_zero_of_relation_T11Ω {t : ℕ} (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F))
    (h₀ : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (α : Fin t → Ω F)
    (L : IntermediateField (k F) (Ω F)) [FiniteDimensional (k F) L] (cα : ℕ)
    (hα : ∀ i, Good L cα (α i)) (hcond : Cond2Ω F N Q α)
    (P : MvPolynomial (Fin t) (A F))
    (hP : MvPolynomial.eval₂ (algebraMap (A F) (Ω F)) (fun i => algValue (α i) (N i) Q h₀) P = 0) :
    P = 0 := by
  classical
  by_contra hP0
  set φ := algebraMap (A F) (Ω F)
  set x : Fin t → Ω F := fun i => algValue (α i) (N i) Q h₀
  have hex : ∃ D, ∃ P' : MvPolynomial (Fin t) (A F), P' ≠ 0 ∧ MvPolynomial.eval₂ φ x P' = 0 ∧
      P'.totalDegree = D := ⟨_, P, hP0, hP, rfl⟩
  set D := Nat.find hex
  obtain ⟨P₀, hP₀, hrel₀, hdeg₀⟩ := Nat.find_spec hex
  have hmin : ∀ P' : MvPolynomial (Fin t) (A F), P' ≠ 0 → MvPolynomial.eval₂ φ x P' = 0 →
      D ≤ P'.totalDegree := fun P' h1 h2 => Nat.find_min' hex ⟨P', h1, h2, rfl⟩
  -- the relation as an `AlgKernelRel`
  let R : AlgKernelRel F := ⟨⟨t, N, Q, h₀, hQ, Polynomial.C P₀⟩, α, L, inferInstance, cα, hα⟩
  have hRx : R.x = x := rfl
  have hrel : R.evalTw 0 R.x P₀ = 0 := by rw [R.evalTw_zero, hRx]; exact hrel₀
  have hPdeg : P₀.totalDegree ≤ D := hdeg₀.le
  set cdeg := P₀.support.sup fun m => (P₀.coeff m).natDegree
  have hcdeg : ∀ m, (P₀.coeff m).natDegree ≤ cdeg := by
    intro m
    by_cases hm : m ∈ P₀.support
    · exact Finset.le_sup (f := fun m => (P₀.coeff m).natDegree) hm
    · rw [MvPolynomial.notMem_support_iff.mp hm]; simp
  set cbN := ∑ i, coeffBound (N i)
  have hcbN : ∀ i, coeffBound (R.N i) ≤ cbN := fun i =>
    Finset.single_le_sum (f := fun i => coeffBound (N i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hφinj : Function.Injective φ := fun a b h => polynomialMap_injective (by
    have := congrArg (fun z => z) h
    simp only [φ, algebraMap_AΩ] at this
    exact (algebraMap (KInf F) (Ω F)).injective this)
  have hD1 : 1 ≤ D := by
    by_contra h0
    have hD0 : P₀.totalDegree = 0 := by omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hD0
    rw [hC, MvPolynomial.eval₂_C] at hrel₀
    have : P₀.coeff 0 = 0 := hφinj (hrel₀.trans (map_zero φ).symm)
    exact hP₀ (by rw [hC, this, map_zero])
  -- independence of the `x^a`, `|a| < D`, over `A` (minimality)
  have hindA : ∀ e : R.LowMono D → A F,
      ∑ a, φ (e a) * R.mono D a R.x = 0 → ∀ a, e a = 0 := by
    intro e he
    let toF : R.LowMono D → (Fin t →₀ ℕ) :=
      fun a => Finsupp.equivFunOnFinite.symm (fun i => (a.1 i : ℕ))
    have hinj : Function.Injective toF := by
      intro a a' h
      apply Subtype.ext
      funext i
      have := congrArg (fun m : Fin t →₀ ℕ => m i) h
      simp only [toF, Finsupp.coe_equivFunOnFinite_symm] at this
      exact Fin.ext this
    let Pe : MvPolynomial (Fin t) (A F) := ∑ a, MvPolynomial.monomial (toF a) (e a)
    have hev : MvPolynomial.eval₂ φ x Pe = 0 := by
      rw [← he]
      simp only [Pe, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    have hdeg : Pe.totalDegree < D := by
      refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum _ _) ?_
      rw [Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)]
      intro a _
      refine lt_of_le_of_lt (MvPolynomial.totalDegree_monomial_le _ _) ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact a.2
    have hPe : Pe = 0 := by
      by_contra h
      exact absurd (hmin Pe h hev) (not_le.mpr hdeg)
    intro a
    have hco := congrArg (fun q : MvPolynomial (Fin t) (A F) => q.coeff (toF a)) hPe
    simp only [Pe, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hco
    rw [Finset.sum_eq_single a] at hco
    · simpa using hco
    · intro a' _ ha'
      simp [hinj.ne ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  -- a nonzero translation coefficient and the top index `a₀`
  have hexF : ∃ f, R.transCoeff P₀ f ≠ 0 := by
    by_contra hall
    push Not at hall
    have h := R.aeval_add_sub_trans (S := MvPolynomial (Fin t) (A F)) 0
      (fun i => MvPolynomial.X i) P₀
    simp only [hall, map_zero, mul_zero, Finset.sum_const_zero] at h
    have hX : (fun i => (0 : Fin t → MvPolynomial (Fin t) (A F)) i + MvPolynomial.X i) =
        MvPolynomial.X := by funext i; simp
    rw [hX, MvPolynomial.aeval_X_left_apply, MvPolynomial.aeval_zero, sub_eq_zero] at h
    have h0 : P₀.totalDegree = 0 := by
      rw [h]; exact MvPolynomial.totalDegree_C _
    omega
  set S := (R.transIdx P₀).filter (fun f => R.transCoeff P₀ f ≠ 0)
  obtain ⟨f₁, hf₁⟩ := hexF
  have hS : S.Nonempty := ⟨f₁, Finset.mem_filter.mpr ⟨R.mem_transIdx_of_ne_zero hf₁, hf₁⟩⟩
  obtain ⟨fs, hfsS, hfsmax⟩ := S.exists_max_image (fun f => ∑ i, f i) hS
  have hne : R.transCoeff P₀ fs ≠ 0 := (Finset.mem_filter.mp hfsS).2
  have hmax : ∀ f, R.transCoeff P₀ f ≠ 0 → ∑ i, f i ≤ ∑ i, fs i := fun f hf =>
    hfsmax f (Finset.mem_filter.mpr ⟨R.mem_transIdx_of_ne_zero hf, hf⟩)
  have hlt : ∑ i, fs i < D := by
    have := R.sum_lt_of_transCoeff_ne_zero P₀ fs hne
    rw [hdeg₀] at this
    exact this
  let a₀ : R.LowMono D := ⟨fun i => ⟨fs i, lt_of_le_of_lt
    (Finset.single_le_sum (fun j _ => Nat.zero_le (fs j)) (Finset.mem_univ i)) hlt⟩, hlt⟩
  -- the characteristic
  have hchar : CharP F (ringChar F) := ringChar.charP F
  set p := ringChar F
  obtain ⟨fN, hpprime, hcard⟩ := FiniteField.card F p
  have hq : q F = p ^ (fN : ℕ) := hcard
  have hp2 : 2 ≤ p := hpprime.two_le
  -- shape and residue (R5d, R5b)
  have hshape := topShape_holds R.toKernelRel p P₀ fs hne hmax
  obtain ⟨b, hbf, i₁, ℓ, hcoef, hwts⟩ :=
    topResidue_holds R.toKernelRel p fN D P₀ fs hp2 hq hdeg₀.le hne hshape
  -- the parameters, inflated by `κ = [L: k]`
  set κ := Module.finrank (k F) L
  set c₁ := 2 * D * coeffBound Q + 2 * (2 * D + 1) * (q F - 1)
  set c₀ := cdeg + D * cbN + 2 * (2 * D + 1) * (q F - 1) * (D + 1)
  obtain ⟨g₀, hg₀⟩ := paramGrowth_holds (F := F) p fN b t D c₀ c₁ hp2 hq
  obtain ⟨g₁, hg₁⟩ := paramGrowth_holds (F := F) p fN b t D (κ * c₀ + κ) (κ * c₁) hp2 hq
  set g := max (max g₀ g₁) (ℓ + 1)
  set Ws := p ^ b * q F ^ g
  set T := expDeg F D g cdeg cbN (coeffBound R.Q)
  have hTlin : T ≤ c₁ * g + c₀ := expDeg_le_linear D g cdeg cbN (coeffBound Q) hD1
  have hWs : Ws ∈ wts F D g := hwts g (by omega)
  have hWsq : Ws < q F ^ (g + 1) := by
    rw [pow_succ, mul_comm (q F ^ g)]
    refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos Fintype.card_pos _)
    rw [hq]
    exact Nat.pow_lt_pow_right hp2 hbf
  have hWsΓ : Ws ∈ KernelRel.lowWts F D g Ws := by simp [KernelRel.lowWts, hWs]
  let y₀ : R.T11Row (KernelRel.lowWts F D g Ws) D T := (⟨Ws, hWsΓ⟩, a₀, 0)
  have hbig : κ * (D * (R.t11Dim (KernelRel.lowWts F D g Ws) D T + 1)) < Ws := by
    have h1 := KernelRel.t11Dim_succ_le (R := R.toKernelRel) y₀
    have h2 := hg₁ g (le_trans (le_max_right _ _) (le_max_left _ _))
    calc κ * (D * (R.t11Dim (KernelRel.lowWts F D g Ws) D T + 1))
        ≤ κ * (D * (D * (g + 1) ^ D * D ^ R.t * (T + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = D * (D * (g + 1) ^ D) * D ^ t * (κ * (T + 1)) := by ring
      _ ≤ D * (D * (g + 1) ^ D) * D ^ t * (κ * c₁ * g + (κ * c₀ + κ) + 1) := by
          refine Nat.mul_le_mul_left _ ?_
          have : κ * (T + 1) ≤ κ * (c₁ * g + c₀ + 1) := Nat.mul_le_mul_left _ (by omega)
          calc κ * (T + 1) ≤ κ * (c₁ * g + c₀ + 1) := this
            _ = κ * c₁ * g + (κ * c₀ + κ) := by ring
            _ ≤ _ := Nat.le_succ _
      _ < Ws := h2
  -- independence
  have hmon := linearIndependent_mul_thetaPowΩ (fun a => R.mono D a R.x) T hindA
  -- the coefficient (4.3) survives
  have hcond' : ∀ d : Fin R.t × Fin g → A F, (∀ᶠ h in atTop, ∑ x, algebraMap (A F) (Ω F) (d x) *
      R.kernelSeq x.1 x.2 h = 0) → ∀ x, d x = 0 := by
    intro d hd x'
    let e : Fin t × Fin g → Fin t × ℕ := fun x => (x.1, (x.2 : ℕ))
    have he : Function.Injective e := by
      rintro ⟨i, j⟩ ⟨i', j'⟩ h
      simp only [e, Prod.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext h.2)
    let d' : Fin t × ℕ → A F := fun y => if h : y.2 < g then d (y.1, ⟨y.2, h⟩) else 0
    have hd' : ∀ x : Fin t × Fin g, d' (e x) = d x := by
      rintro ⟨i, j⟩
      simp [d', e, j.isLt]
    have := hcond (Finset.univ.image e) d' (by
      filter_upwards [hd] with h hh
      rw [Finset.sum_image (fun a _ b _ hab => he hab)]
      simpa only [hd', AlgKernelRel.kernelSeq] using hh) (e x')
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rwa [hd'] at this
  have hsurv : ∃ᶠ n in atTop, R.t11G P₀ n g 0 a₀ Ws ≠ 0 :=
    R.frequently_t11G_ne_zeroΩ P₀ g b a₀ hshape ⟨(i₁, ⟨ℓ, by omega⟩), hcoef⟩ hcond'
  -- the analytic inputs and the engine
  set d := R.t11Dim (KernelRel.lowWts F D g Ws) D T
  obtain ⟨Y, hY, hXb⟩ := R.exists_approx_bounded d
  have hE : ∀ᶠ n in atTop, ∀ r ≤ d, ∀ i,
      ‖R.early n g r i‖ ≤ rho F ^ (-(((n + 1 - R.c0 d) * q F ^ (n + 1) : ℕ) : ℤ)) :=
    (eventually_ge_atTop (R.h₀ + R.c0 d + d)).mono fun n hn r hr i =>
      R.norm_early_le i hr (by omega) (by omega)
  have hL : ∀ᶠ n in atTop, ∀ r ≤ d, ∀ i,
      ‖R.late n g r i‖ ≤ rho F ^ (-(((n + g + 1 - R.c0 d) * q F ^ (n + g + 1) : ℕ) : ℤ)) :=
    (eventually_ge_atTop (R.h₀ + R.c0 d + d)).mono fun n hn r hr i =>
      R.norm_late_le i hr (by omega) (by omega)
  exact AlgKernelRel.false_of_engine_T11Ω R P₀ hrel hPdeg hcdeg hcbN le_rfl hWs hWsq hbig hmon
    hsurv (R.qtw_zero_ne_zero g) (fun r => R.colMul_bounded D g r) hY hXb hE hL

end

end Carlitz
