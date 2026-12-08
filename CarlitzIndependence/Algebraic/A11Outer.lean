module

public import CarlitzIndependence.Algebraic.A11Prep
public import CarlitzIndependence.Algebraic.A11Engine

@[expose] public section

/-! # The outer argument with `η`-kernels and relations over an order `B`

`eq_zero_of_relationη`: let `B ⊆ L` be an order (integral over `A`) with `A`-basis `b = η` and
twisted coordinates `C(c^{q^r}) = twCη E (b.repr c) r`. If the `η`-kernel sequences satisfy
condition (2) with algebraic coefficients (`Cond2η`), then every polynomial relation over `B`
among the values `x_i = ∑_l η_l y_{i,l}` is trivial.

The proof is that of `eq_zero_of_relation_T11Ω`: a relation of minimal total degree, its top
translation coefficient (`topShapeG`, `topResidueG`), the parameters (inflated by `m = rk_A B`),
independence (`linearIndependent_mul_colGen`), the survivor (`frequently_Gη_ne_zero`) and the
engine (`false_of_engineη`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ


namespace AlgKernelRelη

variable (R : AlgKernelRelη F)

/-- **Condition (2) with algebraic coefficients** for the `η`-kernel sequences. -/
def Cond2η : Prop :=
  ∀ (s : Finset (Fin R.t × ℕ)) (d : Fin R.t × ℕ → Ω F), (∀ x, IsAlgebraic (k F) (d x)) →
    (∀ᶠ h in atTop, ∑ x ∈ s, d x * R.kernelSeqη x.1 x.2 h = 0) → ∀ x ∈ s, d x = 0

theorem cond2η_fin (hcond : R.Cond2η) (g : ℕ) (d : Fin R.t × Fin g → Ω F)
    (halg : ∀ x, IsAlgebraic (k F) (d x))
    (hd : ∀ᶠ h in atTop, ∑ x, d x * R.kernelSeqη x.1 x.2 h = 0) : ∀ x, d x = 0 := by
  classical
  intro x'
  let e : Fin R.t × Fin g → Fin R.t × ℕ := fun x => (x.1, (x.2 : ℕ))
  have he : Function.Injective e := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Fin.ext h.2)
  let d' : Fin R.t × ℕ → Ω F := fun y => if h : y.2 < g then d (y.1, ⟨y.2, h⟩) else 0
  have hd' : ∀ x : Fin R.t × Fin g, d' (e x) = d x := by
    rintro ⟨i, j⟩
    simp [d', e, j.isLt]
  have halg' : ∀ y, IsAlgebraic (k F) (d' y) := by
    intro y
    by_cases h : y.2 < g
    · simp only [d', h, ↓reduceDIte]; exact halg _
    · simp only [d', h, ↓reduceDIte]; exact isAlgebraic_zero
  have := hcond (Finset.univ.image e) d' halg' (by
    filter_upwards [hd] with h hh
    rw [Finset.sum_image (fun a _ b _ hab => he hab)]
    simpa only [hd'] using hh) (e x') (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rwa [hd'] at this

set_option maxHeartbeats 1000000 in
/-- **Theorem 1 (2) ⇒ (1) with `η`-kernels, over an order `B`.** -/
theorem eq_zero_of_relationη (B : Subalgebra (A F) (Ω F)) (b : Module.Basis (Fin R.E.m) (A F) B)
    (hη : ∀ l, R.E.η l = (b l : Ω F)) (hBL : ∀ x ∈ B, x ∈ R.L)
    (hint : ∀ x ∈ B, IsIntegral (A F) x)
    (hco : ∀ (c : B) (r : ℕ), Polynomial.C ((c : Ω F) ^ (q F ^ r)) =
      twCη R.E (fun l => b.repr c l) r)
    (hcond : R.Cond2η) (P : MvPolynomial (Fin R.t) B)
    (hP : MvPolynomial.eval₂ B.val.toRingHom R.x P = 0) : P = 0 := by
  classical
  have := R.finL
  by_contra hP0
  set ιB : B →+* Ω F := B.val.toRingHom with hιB
  have hιinj : Function.Injective ιB := Subtype.val_injective
  have hex : ∃ D, ∃ P' : MvPolynomial (Fin R.t) B, P' ≠ 0 ∧ MvPolynomial.eval₂ ιB R.x P' = 0 ∧
      P'.totalDegree = D := ⟨_, P, hP0, hP, rfl⟩
  set D := Nat.find hex
  obtain ⟨P₀, hP₀, hrel₀, hdeg₀⟩ := Nat.find_spec hex
  have hmin : ∀ P' : MvPolynomial (Fin R.t) B, P' ≠ 0 → MvPolynomial.eval₂ ιB R.x P' = 0 →
      D ≤ P'.totalDegree := fun P' h1 h2 => Nat.find_min' hex ⟨P', h1, h2, rfl⟩
  have hrel : R.evalTwη ιB 0 R.x P₀ = 0 := by rw [R.evalTwη_zero]; exact hrel₀
  have hPdeg : P₀.totalDegree ≤ D := hdeg₀.le
  have hD1 : 1 ≤ D := by
    by_contra h0
    have hD0 : P₀.totalDegree = 0 := by omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hD0
    rw [hC, MvPolynomial.eval₂_C] at hrel₀
    have : P₀.coeff 0 = 0 := hιinj (hrel₀.trans (map_zero ιB).symm)
    exact hP₀ (by rw [hC, this, map_zero])
  -- independence of the `x^a`, `|a| < D`, over `B` (minimality)
  have hindB : ∀ e : R.kr.LowMono D → B,
      ∑ a, (e a : Ω F) * R.monoη D a R.x = 0 → ∀ a, e a = 0 := by
    intro e he
    let toF : R.kr.LowMono D → (Fin R.t →₀ ℕ) :=
      fun a => Finsupp.equivFunOnFinite.symm (fun i => (a.1 i : ℕ))
    have hinj : Function.Injective toF := by
      intro a a' h
      apply Subtype.ext
      funext i
      have := congrArg (fun m : Fin R.t →₀ ℕ => m i) h
      simp only [toF, Finsupp.coe_equivFunOnFinite_symm] at this
      exact Fin.ext this
    let Pe : MvPolynomial (Fin R.t) B := ∑ a, MvPolynomial.monomial (toF a) (e a)
    have hev : MvPolynomial.eval₂ ιB R.x Pe = 0 := by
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
    have hco := congrArg (fun q : MvPolynomial (Fin R.t) B => q.coeff (toF a)) hPe
    simp only [Pe, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hco
    rw [Finset.sum_eq_single a] at hco
    · simpa using hco
    · intro a' _ ha'
      simp [hinj.ne ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  -- a nonzero translation coefficient and the top index `a₀`
  have hexF : ∃ f, TransG.transCoeffG P₀ f ≠ 0 := by
    by_contra hall
    push Not at hall
    have h := TransG.eval₂_add_sub_transG (R := B) (S := MvPolynomial (Fin R.t) B) MvPolynomial.C 0
      (fun i => MvPolynomial.X i) P₀
    simp only [hall, MvPolynomial.eval₂_zero, mul_zero, Finset.sum_const_zero] at h
    have hX : (fun i => (0 : Fin R.t → MvPolynomial (Fin R.t) B) i + MvPolynomial.X i) =
        MvPolynomial.X := by funext i; simp
    rw [hX, MvPolynomial.eval₂_eta, MvPolynomial.eval₂_zero_apply, sub_eq_zero] at h
    have h0 : P₀.totalDegree = 0 := by
      rw [h]; exact MvPolynomial.totalDegree_C _
    omega
  set S := (TransG.transIdxG P₀).filter (fun f => TransG.transCoeffG P₀ f ≠ 0)
  obtain ⟨f₁, hf₁⟩ := hexF
  have hS : S.Nonempty :=
    ⟨f₁, Finset.mem_filter.mpr ⟨TransG.mem_transIdxG_of_ne_zero _ hf₁, hf₁⟩⟩
  obtain ⟨fs, hfsS, hfsmax⟩ := S.exists_max_image (fun f => ∑ i, f i) hS
  have hne : TransG.transCoeffG P₀ fs ≠ 0 := (Finset.mem_filter.mp hfsS).2
  have hmax : ∀ f, TransG.transCoeffG P₀ f ≠ 0 → ∑ i, f i ≤ ∑ i, fs i := fun f hf =>
    hfsmax f (Finset.mem_filter.mpr ⟨TransG.mem_transIdxG_of_ne_zero _ hf, hf⟩)
  have hlt : ∑ i, fs i < D := by
    have := TransG.sum_lt_of_transCoeffG_ne_zero P₀ fs hne
    rw [hdeg₀] at this
    exact this
  let a₀ : R.kr.LowMono D := ⟨fun i => ⟨fs i, lt_of_le_of_lt
    (Finset.single_le_sum (fun j _ => Nat.zero_le (fs j)) (Finset.mem_univ i)) hlt⟩, hlt⟩
  -- the characteristic
  have hchar : CharP F (ringChar F) := ringChar.charP F
  set p := ringChar F
  obtain ⟨fN, hpprime, hcard⟩ := FiniteField.card F p
  have hq : q F = p ^ (fN : ℕ) := hcard
  have hp2 : 2 ≤ p := hpprime.two_le
  have : Fact p.Prime := ⟨hpprime⟩
  have hcharB : CharP B p :=
    charP_of_injective_ringHom ((algebraMap (A F) B).comp Polynomial.C).injective p
  -- shape and residue
  have hshape := TransG.topShapeG p P₀ fs hne hmax
  obtain ⟨bb, hbf, i₁, ℓ, hcoef, hwts⟩ :=
    TransG.topResidueG (F := F) p fN D P₀ fs hp2 hq hdeg₀.le hne hshape
  -- coordinate degrees and heights of the relation
  let co : B → Fin R.E.m → A F := fun c l => b.repr c l
  set cdeg := Finset.univ.sup fun a : R.kr.LowMono D =>
    (TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).support.sup fun s =>
      Finset.univ.sup fun l => (co ((TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).coeff s) l).natDegree
  have hcdeg : ∀ (a : R.kr.LowMono D) s l,
      (co ((TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).coeff s) l).natDegree ≤ cdeg := by
    intro a s l
    by_cases hs : s ∈ (TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).support
    · refine le_trans ?_ (Finset.le_sup (f := fun a : R.kr.LowMono D =>
        (TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).support.sup fun s =>
          Finset.univ.sup fun l =>
            (co ((TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).coeff s) l).natDegree)
        (Finset.mem_univ a))
      refine le_trans ?_ (Finset.le_sup (f := fun s =>
          Finset.univ.sup fun l =>
            (co ((TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).coeff s) l).natDegree) hs)
      exact Finset.le_sup (f := fun l =>
        (co ((TransG.transCoeffG P₀ fun i => (a.1 i : ℕ)).coeff s) l).natDegree)
        (Finset.mem_univ l)
    · rw [MvPolynomial.notMem_support_iff.mp hs]
      simp [co]
  choose Hg hHg using fun c : B => exists_good (L := R.L) (hint _ c.2) (hBL _ c.2)
  set Hc := P₀.support.sup fun m => Hg (P₀.coeff m)
  have hHc : ∀ m, Good R.L Hc (ιB (P₀.coeff m)) := by
    intro m
    by_cases hm : m ∈ P₀.support
    · exact (hHg _).mono (Finset.le_sup (f := fun m => Hg (P₀.coeff m)) hm)
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]; exact Good.zero _
  set cbN := ∑ i, ∑ l, coeffBound (R.Nη i l)
  have hcbN : ∀ i l, coeffBound (R.Nη i l) ≤ cbN := fun i l =>
    le_trans (Finset.single_le_sum (f := fun l => coeffBound (R.Nη i l))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
      (Finset.single_le_sum (f := fun i => ∑ l, coeffBound (R.Nη i l))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  -- the parameters, inflated by `κ = [L: k]` and `m`
  set κ := Module.finrank (k F) R.L
  set c₁ := 2 * D * coeffBound R.Q + 2 * (2 * D + 1) * (q F - 1)
  set c₀ := cdeg + D * cbN + 2 * (2 * D + 1) * (q F - 1) * (D + 1) + (3 * D + 2) * R.E.Tc
  obtain ⟨g₁, hg₁⟩ := paramGrowth_holds (F := F) p fN bb R.t D (κ * R.E.m * c₀ + κ * R.E.m)
    (κ * R.E.m * c₁) hp2 hq
  set g := max g₁ (ℓ + 1)
  set Ws := p ^ bb * q F ^ g
  set T := expDegη F D g cdeg cbN (coeffBound R.Q) R.E.Tc
  have hTlin : T ≤ c₁ * g + c₀ := by
    have h1 := expDeg_le_linear (F := F) D g cdeg cbN (coeffBound R.Q) hD1
    have h2 : T = expDeg F D g cdeg cbN (coeffBound R.Q) + (3 * D + 2) * R.E.Tc :=
      expDegη_eq D g cdeg cbN (coeffBound R.Q) R.E.Tc
    simp only [c₁, c₀] at h1 ⊢
    omega
  have hWs : Ws ∈ wts F D g := hwts g (by omega)
  have hWsq : Ws < q F ^ (g + 1) := by
    rw [pow_succ, mul_comm (q F ^ g)]
    refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos Fintype.card_pos _)
    rw [hq]
    exact Nat.pow_lt_pow_right hp2 hbf
  have hWsΓ : Ws ∈ KernelRel.lowWts F D g Ws := by simp [KernelRel.lowWts, hWs]
  have hm0 : 0 < R.E.m := by
    by_contra h0
    have hm : R.E.m = 0 := by omega
    have h1 := R.E.he
    have : (1 : Ω F) = 0 := by
      rw [h1]
      exact Finset.sum_eq_zero fun n _ => absurd n.isLt (by omega)
    exact one_ne_zero this
  let y₀ : R.Row (KernelRel.lowWts F D g Ws) D T := ((⟨Ws, hWsΓ⟩, a₀, 0), ⟨0, hm0⟩)
  have hbig : κ * (D * (R.dim (KernelRel.lowWts F D g Ws) D T + 1)) < Ws := by
    have h0 := R.card_row y₀
    have h1 := KernelRel.t11Dim_succ_le (R := R.kr) y₀.1
    rw [← KernelRel.card_t11Row y₀.1] at h1
    have hcard : R.dim (KernelRel.lowWts F D g Ws) D T + 1 =
        Fintype.card (R.kr.T11Row (KernelRel.lowWts F D g Ws) D T) * R.E.m := by
      rw [← h0, Fintype.card_prod, Fintype.card_fin]
    have h1' : Fintype.card (R.kr.T11Row (KernelRel.lowWts F D g Ws) D T) ≤
        D * (g + 1) ^ D * D ^ R.t * (T + 1) := h1
    have h2 := hg₁ g (le_max_left _ _)
    calc κ * (D * (R.dim (KernelRel.lowWts F D g Ws) D T + 1))
        ≤ κ * (D * (D * (g + 1) ^ D * D ^ R.t * (T + 1) * R.E.m)) := by
          rw [hcard]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1'))
      _ = D * (D * (g + 1) ^ D) * D ^ R.t * (κ * R.E.m * (T + 1)) := by ring
      _ ≤ D * (D * (g + 1) ^ D) * D ^ R.t * (κ * R.E.m * c₁ * g + (κ * R.E.m * c₀ + κ * R.E.m) + 1) := by
          refine Nat.mul_le_mul_left _ ?_
          calc κ * R.E.m * (T + 1) ≤ κ * R.E.m * (c₁ * g + c₀ + 1) := Nat.mul_le_mul_left _ (by omega)
            _ = κ * R.E.m * c₁ * g + (κ * R.E.m * c₀ + κ * R.E.m) := by ring
            _ ≤ _ := Nat.le_succ _
      _ < Ws := h2
  -- independence (R7f with the `η`-basis)
  have hmon : LinearIndependent F (fun a : R.kr.LowMono D × Fin (T + 1) × Fin R.E.m =>
      R.monoη D a.1 R.x * R.colGen (a.2.1 : ℕ) a.2.2) := by
    have h := linearIndependent_mul_colGen b (fun a => R.monoη D a R.x) T hindB
    have heq : (fun a : R.kr.LowMono D × Fin (T + 1) × Fin R.E.m =>
        R.monoη D a.1 R.x * R.colGen (a.2.1 : ℕ) a.2.2) = fun y =>
        R.monoη D y.1 R.x * (AlgKernelRel.thetaPow (F := F) (y.2.1 : ℕ) * (b y.2.2 : Ω F)) :=
      funext fun y => by rw [colGen, hη]
    rw [heq]
    exact h
  -- the coefficient survives
  have halg : ∀ c : B, IsAlgebraic (k F) (ιB c) := fun c =>
    ((hint _ c.2).tower_top (A := k F)).isAlgebraic
  have hsurv : ∃ᶠ n in atTop, R.Gη ιB P₀ n g 0 a₀ Ws ≠ 0 := by
    have := R.frequently_Gη_ne_zero ιB P₀ g bb a₀ (by exact hshape) hιinj halg
      ⟨(i₁, ⟨ℓ, by omega⟩), by exact hcoef⟩ (R.cond2η_fin hcond g)
    exact this
  -- the analytic inputs and the engine
  set d := R.dim (KernelRel.lowWts F D g Ws) D T
  obtain ⟨Y, hY, hXb⟩ := R.exists_approx_bounded d
  have hE : ∀ᶠ n in atTop, ∀ r ≤ d, ∀ i,
      ‖R.early n g r i‖ ≤ rho F ^ (-(((n + 1 - R.c0η d) * q F ^ (n + 1) : ℕ) : ℤ)) :=
    (eventually_ge_atTop (R.h₀ + R.c0η d + d)).mono fun n hn r hr i =>
      R.norm_earlyη_le i hr (by omega) (by omega)
  have hL : ∀ᶠ n in atTop, ∀ r ≤ d, ∀ i,
      ‖R.late n g r i‖ ≤ rho F ^ (-(((n + g + 1 - R.c0η d) * q F ^ (n + g + 1) : ℕ) : ℤ)) :=
    (eventually_ge_atTop (R.h₀ + R.c0η d + d)).mono fun n hn r hr i =>
      R.norm_lateη_le i hr (by omega) (by omega)
  exact R.false_of_engineη ιB P₀ hrel hPdeg co (fun c r => hco c r) hcdeg hHc hcbN le_rfl hWs
    hWsq hbig hmon hsurv (R.qtw_zero_ne_zeroη g) (fun r => R.colMulη_bounded D g r) hY hXb hE hL

end AlgKernelRelη

end

end Carlitz
