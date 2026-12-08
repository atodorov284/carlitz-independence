module

public import CarlitzIndependence.Algebraic.AlgPeriodEngine

@[expose] public section

/-! # Theorem 2 at algebraic arguments

If the values `x_i = ∑_{h≥h₀} α_i^{q^h} N_i(T_h)/(Q(T_h) D_h)` (arguments Good in a finite `L/k`)
are algebraically independent over `A` (`hx`) and `H` is transcendental over `A` (`hH`), then
`P(x, H) = 0` forces `P = 0` (`eq_zero_of_relation_T12Ω`). The outer argument is that of
`Kernels/TheoremT12` (lexicographically minimal relation, Lemma 5.2, parameters (5.10)), with the
size condition inflated by `2κ`, `κ = [L: k]`.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

omit [Fintype F] in
/-- E15 over `Ω`: independence over `A` gives independence over `k`. -/
theorem linearIndependent_k_of_A {ι : Type*} [Fintype ι] (v : ι → Ω F)
    (hv : ∀ e : ι → A F, ∑ i, algebraMap (A F) (Ω F) (e i) * v i = 0 → ∀ i, e i = 0) :
    LinearIndependent (k F) v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (A F))
    (Finset.univ.image c)
  choose e he using fun j => hb (c j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hsum : ∑ j, algebraMap (A F) (Ω F) (e j) * v j = 0 := by
    have : ∑ j, algebraMap (A F) (Ω F) (e j) * v j =
        algebraMap (k F) (Ω F) (algebraMap (A F) (k F) b) * ∑ j, c j • v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul]
      have := he j
      rw [Algebra.smul_def] at this
      rw [← this]
      rfl
    rw [this, hc, mul_zero]
  have hei := hv e hsum i
  have := he i
  rw [hei, map_zero, Algebra.smul_def] at this
  have hb0 : algebraMap (A F) (k F) b ≠ 0 :=
    IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors _ le_rfl b.2
  exact (mul_eq_zero.mp this.symm).resolve_left hb0

/-- The parameter growth with the factor `2κ`. -/
theorem paramGrowth12_kappa (κ s t D B G c₀ c₁ : ℕ) (_hκ : 1 ≤ κ) (hD : 1 ≤ D) (hB : 1 ≤ B) :
    ∃ L₀, ∀ L ≥ L₀, 2 * κ * ((1 + s * L + D * (L + G + 1) ^ D * D ^ t * (B + 1) *
      (c₁ * (L + G) + c₀ + L + 1)) * (D + B)) < q F ^ (L / B) := by
  obtain ⟨L₀, hL₀⟩ := paramGrowth12_holds (F := F) (2 * κ * s) t D B G
    (2 * κ * (c₀ + 2)) (2 * κ * (c₁ + 1)) hB
  refine ⟨L₀, fun L hL => lt_of_le_of_lt ?_ (hL₀ L hL)⟩
  set Z := D * (L + G + 1) ^ D * D ^ t * (B + 1)
  have hZ : 1 ≤ Z := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have key : 2 * κ * (1 + s * L + Z * (c₁ * (L + G) + c₀ + L + 1)) ≤
      1 + 2 * κ * s * L + Z * (2 * κ * (c₁ + 1) * (L + G) + 2 * κ * (c₀ + 2) + L + 1) := by
    have h1 : 2 * κ * (c₁ * (L + G) + c₀ + L + 1) + 2 * κ ≤
        2 * κ * (c₁ + 1) * (L + G) + 2 * κ * (c₀ + 2) + L + 1 := by nlinarith
    have h2 : Z * (2 * κ * (c₁ * (L + G) + c₀ + L + 1) + 2 * κ) ≤
        Z * (2 * κ * (c₁ + 1) * (L + G) + 2 * κ * (c₀ + 2) + L + 1) := Nat.mul_le_mul_left _ h1
    have h3 : 2 * κ ≤ Z * (2 * κ) := Nat.le_mul_of_pos_left _ hZ
    nlinarith [h2, h3]
  calc 2 * κ * ((1 + s * L + Z * (c₁ * (L + G) + c₀ + L + 1)) * (D + B))
      = (2 * κ * (1 + s * L + Z * (c₁ * (L + G) + c₀ + L + 1))) * (D + B) := by ring
    _ ≤ (1 + 2 * κ * s * L + Z * (2 * κ * (c₁ + 1) * (L + G) + 2 * κ * (c₀ + 2) + L + 1)) *
        (D + B) := Nat.mul_le_mul_right _ key

/-- **Theorem 2 at algebraic arguments.** -/
theorem eq_zero_of_relation_T12Ω {t : ℕ} (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F))
    (h₀ : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (α : Fin t → Ω F)
    (L : IntermediateField (k F) (Ω F)) [FiniteDimensional (k F) L] (cα : ℕ)
    (hα : ∀ i, Good L cα (α i))
    (hx : ∀ P₀ : MvPolynomial (Fin t) (A F), MvPolynomial.eval₂ (algebraMap (A F) (Ω F))
      (fun i => algValue (α i) (N i) Q h₀) P₀ = 0 → P₀ = 0)
    (hH : ∀ p : Polynomial (A F), p ≠ 0 → p.eval₂ (polynomialMap (F := F)).toRingHom H ≠ 0)
    (P : Polynomial (MvPolynomial (Fin t) (A F)))
    (hP : P.eval₂ (MvPolynomial.eval₂Hom (algebraMap (A F) (Ω F))
      (fun i => algValue (α i) (N i) Q h₀)) (AlgKernelRel.ιK (H (F := F))) = 0) : P = 0 := by
  classical
  by_contra hP0
  set x : Fin t → Ω F := fun i => algValue (α i) (N i) Q h₀
  set φ := algebraMap (A F) (Ω F)
  set ev := MvPolynomial.eval₂Hom φ x
  set Hι : Ω F := AlgKernelRel.ιK (H (F := F))
  have hφinj : Function.Injective φ := fun a b h => polynomialMap_injective (by
    have := congrArg (fun z => z) h
    simp only [φ, algebraMap_AΩ] at this
    exact (algebraMap (KInf F) (Ω F)).injective this)
  have hHΩ : ∀ p : Polynomial (A F), p ≠ 0 → p.eval₂ φ Hι ≠ 0 := by
    intro p hp h0
    apply hH p hp
    apply (algebraMap (KInf F) (Ω F)).injective
    rw [map_zero, ← h0, hom_eval₂]
    congr 1
    refine RingHom.ext fun a => ?_
    simp [φ, algebraMap_AΩ]
  let Rel : Polynomial (MvPolynomial (Fin t) (A F)) → Prop := fun P' => P' ≠ 0 ∧ P'.eval₂ ev Hι = 0
  have hexD : ∃ D, ∃ P', Rel P' ∧ xDeg P' = D := ⟨_, P, ⟨hP0, hP⟩, rfl⟩
  set D := Nat.find hexD
  have minD : ∀ P', Rel P' → D ≤ xDeg P' := fun P' h => Nat.find_min' hexD ⟨P', h, rfl⟩
  have hexB : ∃ B, ∃ P', Rel P' ∧ xDeg P' = D ∧ P'.natDegree = B := by
    obtain ⟨P', h1, h2⟩ := Nat.find_spec hexD
    exact ⟨_, P', h1, h2, rfl⟩
  set B := Nat.find hexB
  have minB : ∀ P', Rel P' → xDeg P' = D → B ≤ P'.natDegree :=
    fun P' h1 h2 => Nat.find_min' hexB ⟨P', h1, h2, rfl⟩
  obtain ⟨P₁, ⟨hP₁, hrel₁⟩, hD₁, hB₁⟩ := Nat.find_spec hexB
  have hH0 : Hι ≠ 0 := by
    have := hHΩ X X_ne_zero
    rwa [eval₂_X] at this
  have hlc : P₁.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP₁
  have hD1 : 1 ≤ D := by
    by_contra h0
    have hcoef : ∀ b, P₁.coeff b = MvPolynomial.C ((P₁.coeff b).coeff 0) := fun b =>
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by
        have := totalDegree_coeff_le_xDeg P₁ b; omega)
    set p₀ : Polynomial (A F) := P₁.map MvPolynomial.constantCoeff
    have hp₀ : p₀ ≠ 0 := by
      intro h
      apply hlc
      have : p₀.coeff P₁.natDegree = 0 := by rw [h, coeff_zero]
      rw [coeff_map, MvPolynomial.constantCoeff_eq] at this
      rw [leadingCoeff, hcoef P₁.natDegree, this, map_zero]
    apply hHΩ p₀ hp₀
    rw [← hrel₁, eval₂_eq_sum_range' (n := P₁.natDegree + 1) _ (Nat.lt_succ_self _),
      eval₂_eq_sum_range' (n := P₁.natDegree + 1) _
        (lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_self _))]
    apply Finset.sum_congr rfl
    intro b _
    rw [coeff_map, hcoef b, MvPolynomial.constantCoeff_C, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_C]
  have hB1 : 1 ≤ B := by
    by_contra h0
    have hnd : P₁.natDegree = 0 := by omega
    have h0' : MvPolynomial.eval₂ φ x (P₁.coeff 0) = 0 := by
      rw [← hrel₁, eval₂_eq_sum_range' (n := 1) _ (by omega)]
      simp [MvPolynomial.coe_eval₂Hom, ev]
    apply hlc
    rw [leadingCoeff, hnd]
    exact hx _ h0'
  -- the relation as an `AlgKernelRel`
  let R : AlgKernelRel F := ⟨⟨t, N, Q, h₀, hQ, P₁⟩, α, L, inferInstance, cα, hα⟩
  have hRx : R.x = x := rfl
  have hevc : ∀ c : MvPolynomial (Fin t) (A F), ev c = R.evalTw 0 R.x c := fun c => by
    rw [R.evalTw_zero, hRx]; rfl
  have hrel : R.relValue R.x Hι = 0 := by
    rw [← hrel₁, eval₂_eq_sum, Polynomial.sum_def, AlgKernelRel.relValue,
      AlgKernelRel.evalTwRel]
    exact Finset.sum_congr rfl fun b _ => by rw [hevc]
  have hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D := fun b => hD₁ ▸ totalDegree_coeff_le_xDeg P₁ b
  have hB : R.P.natDegree ≤ B := hB₁.le
  set cdeg := P₁.support.sup fun b => (P₁.coeff b).support.sup fun m => ((P₁.coeff b).coeff m).natDegree
  have hcdeg : ∀ b m, ((R.P.coeff b).coeff m).natDegree ≤ cdeg := by
    intro b m
    by_cases hb : b ∈ P₁.support
    · refine le_trans ?_ (Finset.le_sup (f := fun b => (P₁.coeff b).support.sup
        fun m => ((P₁.coeff b).coeff m).natDegree) hb)
      by_cases hm : m ∈ (P₁.coeff b).support
      · exact Finset.le_sup (f := fun m => ((P₁.coeff b).coeff m).natDegree) hm
      · show ((P₁.coeff b).coeff m).natDegree ≤ _
        rw [MvPolynomial.notMem_support_iff.mp hm]; simp
    · show ((P₁.coeff b).coeff m).natDegree ≤ _
      rw [Polynomial.notMem_support_iff.mp hb]; simp
  set cbN := ∑ i, coeffBound (N i)
  have hcbN : ∀ i, coeffBound (R.N i) ≤ cbN := fun i =>
    Finset.single_le_sum (f := fun i => coeffBound (N i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  -- Lemma 5.2 (1)
  let toF : R.LowMono D → (Fin t →₀ ℕ) :=
    fun a => Finsupp.equivFunOnFinite.symm (fun i => (a.1 i : ℕ))
  have hinj : Function.Injective toF := by
    intro a a' h
    apply Subtype.ext
    funext i
    have := congrArg (fun m : Fin t →₀ ℕ => m i) h
    simp only [toF, Finsupp.coe_equivFunOnFinite_symm] at this
    exact Fin.ext this
  have hmonoEv : ∀ (a : R.LowMono D) (c : A F),
      ev (MvPolynomial.monomial (toF a) c) = φ c * R.mono D a R.x := by
    intro a c
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  have hexpA : ∀ e : R.LowMono D × Fin (B + 1) → A F,
      ∑ y, φ (e y) * (R.mono D y.1 R.x * Hι ^ (y.2 : ℕ)) = 0 → ∀ y, e y = 0 := by
    intro e he
    let Pe : Polynomial (MvPolynomial (Fin t) (A F)) :=
      ∑ y, Polynomial.monomial (y.2 : ℕ) (MvPolynomial.monomial (toF y.1) (e y))
    have hev : Pe.eval₂ ev Hι = 0 := by
      rw [← he]
      simp only [Pe, eval₂_finsetSum, eval₂_monomial, hmonoEv]
      apply Finset.sum_congr rfl
      intro y _
      rw [mul_assoc]
    have hcoe : ∀ b, Pe.coeff b = ∑ y, if (y.2 : ℕ) = b then
        MvPolynomial.monomial (toF y.1) (e y) else 0 := by
      intro b
      simp only [Pe]
      rw [finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro y _
      exact Polynomial.coeff_monomial_apply
    have hdeg : xDeg Pe < D := by
      unfold xDeg
      rw [Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)]
      intro b _
      rw [hcoe b]
      refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum _ _) ?_
      rw [Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)]
      intro y _
      split_ifs
      · refine lt_of_le_of_lt (MvPolynomial.totalDegree_monomial_le _ _) ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact y.1.2
      · simp; omega
    have hPe : Pe = 0 := by
      by_contra h
      exact absurd (minD Pe ⟨h, hev⟩) (not_le.mpr hdeg)
    intro y
    have hco := congrArg (fun P' : Polynomial (MvPolynomial (Fin t) (A F)) =>
      (P'.coeff (y.2 : ℕ)).coeff (toF y.1)) hPe
    simp only [hcoe, MvPolynomial.coeff_sum, coeff_zero] at hco
    rw [Finset.sum_eq_single y] at hco
    · simpa [MvPolynomial.coeff_monomial] using hco
    · intro y' _ hy'
      split_ifs with h1
      · rw [MvPolynomial.coeff_monomial]
        exact ite_eq_right_iff.mpr fun h2 => absurd (Prod.ext (hinj h2) (Fin.ext h1)) hy'
      · simp
    · intro h; exact absurd (Finset.mem_univ y) h
  -- Lemma 5.2 (2)
  have hIpos : ∀ b ∈ R.Iplus, 1 ≤ b := fun b hb => (Finset.mem_filter.mp hb).2
  have hIsupp : ∀ b ∈ R.Iplus, P₁.coeff b ≠ 0 := fun b hb =>
    Polynomial.mem_support_iff.mp (Finset.mem_filter.mp hb).1
  have hIle : ∀ b ∈ R.Iplus, b ≤ B := fun b hb => by
    have := le_natDegree_of_ne_zero (hIsupp b hb)
    rw [hB₁] at this
    exact this
  have huA : ∀ e : {b // b ∈ R.Iplus} → A F,
      ∑ b, φ (e b) * R.relTerm b = 0 → ∀ b, e b = 0 := by
    intro e he
    let Pe : Polynomial (MvPolynomial (Fin t) (A F)) :=
      ∑ b : {b // b ∈ R.Iplus}, Polynomial.monomial (b.1 - 1) (MvPolynomial.C (e b) * P₁.coeff b)
    have hev : Pe.eval₂ ev Hι = 0 := by
      have hmul : Pe.eval₂ ev Hι * Hι = 0 := by
        rw [← he]
        simp only [Pe, eval₂_finsetSum, eval₂_monomial, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        rw [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, AlgKernelRel.relTerm]
        rw [show R.evalTw 0 R.x (R.P.coeff b) = ev (P₁.coeff b) from (hevc _).symm]
        have : Hι ^ b.1 = Hι ^ (b.1 - 1) * Hι := by
          rw [← pow_succ, Nat.sub_add_cancel (hIpos b b.2)]
        rw [this]
        show φ (e b) * ev (P₁.coeff b) * Hι ^ (b.1 - 1) * Hι =
          φ (e b) * (ev (P₁.coeff b) * (Hι ^ (b.1 - 1) * Hι))
        ring
      exact (mul_eq_zero.mp hmul).resolve_right hH0
    have hcoe : ∀ j, Pe.coeff j = ∑ b : {b // b ∈ R.Iplus}, if b.1 - 1 = j then
        MvPolynomial.C (e b) * P₁.coeff b else 0 := by
      intro j
      simp only [Pe]
      rw [finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro b _
      exact Polynomial.coeff_monomial_apply
    have hxdeg : xDeg Pe ≤ D := by
      unfold xDeg
      apply Finset.sup_le
      intro j _
      rw [hcoe j]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => ?_)
      split_ifs
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add, ← hD₁]
        exact totalDegree_coeff_le_xDeg P₁ b
      · simp
    have hndeg : Pe.natDegree ≤ B - 1 := by
      refine (natDegree_sum_le_of_forall_le _ _ fun b _ => ?_)
      refine (natDegree_monomial_le _).trans ?_
      have := hIle b.1 b.2
      omega
    have hPe : Pe = 0 := by
      by_contra h
      have h1 := minD Pe ⟨h, hev⟩
      have h2 := minB Pe ⟨h, hev⟩ (le_antisymm hxdeg h1)
      omega
    intro b
    have hco := congrArg (fun P' : Polynomial (MvPolynomial (Fin t) (A F)) => P'.coeff (b.1 - 1)) hPe
    simp only [hcoe, coeff_zero] at hco
    rw [Finset.sum_eq_single b] at hco
    · simp only [↓reduceIte] at hco
      have hC : MvPolynomial.C (e b) = (0 : MvPolynomial (Fin t) (A F)) :=
        (mul_eq_zero.mp hco).resolve_right (hIsupp b.1 b.2)
      exact MvPolynomial.C_injective _ _ (hC.trans MvPolynomial.C_0.symm)
    · intro b' _ hb'
      have : ¬ (b'.1 - 1 = b.1 - 1) := by
        intro h
        apply hb'
        apply Subtype.ext
        have := hIpos b'.1 b'.2
        have := hIpos b.1 b.2
        omega
      simp only [this, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hu := linearIndependent_k_of_A (fun b : {b // b ∈ R.Iplus} => R.relTerm b) huA
  have hBI : B ∈ R.Iplus := by
    refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr ?_, by omega⟩
    show P₁.coeff B ≠ 0
    have hB' : P₁.natDegree = B := hB₁
    rw [← hB']; exact hlc
  -- the parameters, inflated by `2κ`
  set κ := Module.finrank (k F) L
  have hκ : 1 ≤ κ := Module.finrank_pos
  set s := R.Iplus.card
  set G := Nat.log (q F) B + 3
  set c₁ := 2 * D * coeffBound Q + 2 * (2 * D + 1) * (q F - 1)
  set c₀ := cdeg + D * cbN + 2 * (2 * D + 1) * (q F - 1) * (D + 1)
  obtain ⟨L₀, hL₀⟩ := paramGrowth12_kappa (F := F) κ s t D B G c₀ c₁ hκ hD1 hB1
  set Lp := max L₀ 1
  obtain ⟨ν, hνlo, hνhi, hlowI, hsurv⟩ :=
    exists_first_period_survivor (F := F) R.Iplus B Lp hBI (by omega) hIle
  set g := Lp + G
  have hg : ν + 1 ≤ q F ^ g := periodIndexBound_holds (F := F) B Lp ν hB1 hνhi
  set T := expDeg F D g cdeg cbN (coeffBound R.Q) + Lp
  have hν : ν ≠ 0 := by
    have := Nat.one_le_pow (Lp / B) (q F) Fintype.card_pos
    omega
  have hlow : ∀ l < ν, ∀ b ∈ R.P.support, (periodCoeff F b l).natDegree ≤ Lp := by
    intro l hl b hb
    by_cases hb0 : b = 0
    · subst hb0; rw [natDegree_periodCoeff_zero_left]; omega
    · exact hlowI l hl b (Finset.mem_filter.mpr ⟨hb, by omega⟩)
  have hbig : 2 * κ * (R.dim Lp D (wts F D g) B T + 1) * (D + B) < ν := by
    have hcard : Fintype.card (R.Row Lp (wts F D g) D B T) ≤
        1 + s * Lp + (wts F D g).card * D ^ t * (B + 1) * (T + 1) :=
      R.card_row_le Lp D B T (wts F D g)
    have hdim := R.card_row Lp D (wts F D g) B T
    have hw := card_wts_le (F := F) D g
    have hTl : T + 1 ≤ c₁ * g + c₀ + Lp + 1 := by
      have h := expDeg_le_linear (F := F) D g cdeg cbN (coeffBound Q) hD1
      change expDeg F D g cdeg cbN (coeffBound R.Q) ≤ c₁ * g + c₀ at h
      show expDeg F D g cdeg cbN (coeffBound R.Q) + Lp + 1 ≤ c₁ * g + c₀ + Lp + 1
      omega
    have hrows : (wts F D g).card * D ^ t * (B + 1) * (T + 1) ≤
        D * (g + 1) ^ D * D ^ t * (B + 1) * (c₁ * g + c₀ + Lp + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw le_rfl) le_rfl) hTl
    have h2 := hL₀ Lp (le_max_left _ _)
    calc 2 * κ * (R.dim Lp D (wts F D g) B T + 1) * (D + B)
        ≤ 2 * κ * ((1 + s * Lp + D * (g + 1) ^ D * D ^ t * (B + 1) * (c₁ * g + c₀ + Lp + 1)) *
            (D + B)) := by
          rw [mul_assoc (2 * κ)]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ < q F ^ (Lp / B) := h2
      _ ≤ ν := hνlo
  have hexp : LinearIndependent F (fun y : R.LowMono D × Fin (B + 1) × Fin (T + 1) =>
      R.mono D y.1 R.x * Hι ^ (y.2.1 : ℕ) * AlgKernelRel.thetaPow (y.2.2 : ℕ)) := by
    have h := linearIndependent_mul_thetaPowΩ
      (fun y : R.LowMono D × Fin (B + 1) => R.mono D y.1 R.x * Hι ^ (y.2 : ℕ)) T hexpA
    have h' := h.comp (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm.injective
    convert h' using 1
    funext y
    rfl
  obtain ⟨Y, hY, hXb⟩ := R.exists_approx_bounded (R.dim Lp D (wts F D g) B T)
  set dd := R.dim Lp D (wts F D g) B T
  have hE : ∀ᶠ n in atTop, ∀ r ≤ dd, ∀ i,
      ‖R.early n g r i‖ ≤ rho F ^ (-(((n + 1 - R.c0 dd) * q F ^ (n + 1) : ℕ) : ℤ)) :=
    (eventually_ge_atTop (R.h₀ + R.c0 dd + dd)).mono fun n hn r hr i =>
      R.norm_early_le i hr (by omega) (by omega)
  have hL : ∀ᶠ n in atTop, ∀ r ≤ dd, ∀ i,
      ‖R.late n g r i‖ ≤ rho F ^ (-(((n + g + 1 - R.c0 dd) * q F ^ (n + g + 1) : ℕ) : ℤ)) :=
    (eventually_ge_atTop (R.h₀ + R.c0 dd + dd)).mono fun n hn r hr i =>
      R.norm_late_le i hr (by omega) (by omega)
  exact AlgKernelRel.false_of_engineΩ (R := R) hrel hPdeg hB hcdeg hcbN le_rfl hν hlow hsurv hg
    hbig hu hexp hY hXb hE hL

end

end Carlitz
