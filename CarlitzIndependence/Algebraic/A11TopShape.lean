module

public import CarlitzIndependence.Algebraic.A11Translate
public import CarlitzIndependence.Kernels.TopAdditive
public import CarlitzIndependence.Polynomial.AdditivePowers
public import CarlitzIndependence.Kernels.Weights

@[expose] public section

/-! # Top translation coefficient over an arbitrary coefficient ring (R4b, R4c, R5b, R5d)

Generic versions of `Kernels/TopAdditive`, `Kernels/TopShape`, `Kernels/HighWeight` for relations
with coefficients in any commutative ring `Rc` (used with `Rc = B`): the top translation
coefficient is additive (`aeval_transCoeffG_add`), has pure `p`-power monomials over a domain of
characteristic `p` (`topShapeG`), and its residue class gives a weight in `Γ_g` (`topResidueG`).
-/

namespace Carlitz

open Polynomial

noncomputable section

universe u

namespace TransG

variable {Rc : Type u} [CommRing Rc] {t : ℕ}

/-- The translation identity in any commutative `A`-algebra. -/
theorem aeval_add_sub_transG {S : Type*} [CommRing S] [Algebra Rc S] (y δ : Fin t → S)
    (p : MvPolynomial (Fin t) Rc) :
    MvPolynomial.aeval (fun i => y i + δ i) p - MvPolynomial.aeval y p =
      ∑ f ∈ transIdxG p, (∏ i, y i ^ f i) * MvPolynomial.aeval δ (transCoeffG p f) := by
  classical
  have hexp (m : Fin t → ℕ) : ∏ i, (y i + δ i) ^ m i - ∏ i, y i ^ m i =
      ∑ f ∈ (Fintype.piFinset fun i => Finset.range (m i + 1)).erase m,
        ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : S)) := by
    have h1 : ∏ i, (y i + δ i) ^ m i = ∑ f ∈ Fintype.piFinset fun i => Finset.range (m i + 1),
        ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : S)) := by
      simp_rw [add_pow]
      exact Finset.prod_univ_sum _ _
    have hm : m ∈ Fintype.piFinset fun i => Finset.range (m i + 1) := by
      simp [Fintype.mem_piFinset]
    rw [h1, ← Finset.add_sum_erase _ _ hm]
    simp
  have hprod (z : Fin t → S) (m : Fin t →₀ ℕ) : (m.prod fun i e => z i ^ e) = ∏ i, z i ^ m i :=
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
  have hL : MvPolynomial.aeval (fun i => y i + δ i) p - MvPolynomial.aeval y p =
      ∑ m ∈ p.support, ∑ f ∈ (Fintype.piFinset fun i => Finset.range (m i + 1)).erase ⇑m,
        algebraMap Rc S (p.coeff m) *
          ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : S)) := by
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.aeval_eq_eval₂Hom,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq',
      MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [← mul_sub, hexp, Finset.mul_sum]
  have hterm (f : Fin t → ℕ) (m : Fin t →₀ ℕ) :
      (∏ i, y i ^ f i) * (algebraMap Rc S ((∏ i, ((m i).choose (f i) : Rc)) * p.coeff m) *
        ∏ i, δ i ^ ((m - Finsupp.equivFunOnFinite.symm f) i)) =
      algebraMap Rc S (p.coeff m) *
        ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : S)) := by
    rw [map_mul, map_prod]
    simp only [map_natCast, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_equivFunOnFinite_symm,
      Finset.prod_mul_distrib]
    ring
  have hR : ∑ f ∈ transIdxG p, (∏ i, y i ^ f i) * MvPolynomial.aeval δ (transCoeffG p f) =
      ∑ f ∈ transIdxG p, ∑ m ∈ aboveG p f, algebraMap Rc S (p.coeff m) *
        ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : S)) := by
    apply Finset.sum_congr rfl
    intro f _
    rw [transCoeffG, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.aeval_monomial, hprod, hterm f m]
  rw [hL, hR]
  refine (Finset.sum_comm' ?_).symm
  intro f m
  simp only [transIdxG, aboveG, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase,
    Fintype.mem_piFinset, Finset.mem_range, MvPolynomial.mem_support_iff]
  constructor
  · rintro ⟨-, hm, hle, hne⟩
    exact ⟨⟨Ne.symm hne, fun i => Nat.lt_succ_of_le (hle i)⟩, hm⟩
  · rintro ⟨⟨hne, hlt⟩, hm⟩
    exact ⟨⟨m, hm, hlt⟩, hm, fun i => Nat.le_of_lt_succ (hlt i), Ne.symm hne⟩

/-- A top index of a nonzero translation coefficient lies in `transIdx`. -/
theorem mem_transIdxG_of_ne_zero' {p : MvPolynomial (Fin t) Rc} {f : Fin t → ℕ}
    (hf : transCoeffG p f ≠ 0) : f ∈ transIdxG p := by
  classical
  obtain ⟨m, hm⟩ : (aboveG p f).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hf (by rw [transCoeffG, h, Finset.sum_empty])
  obtain ⟨hms, hle, -⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_biUnion.mpr ⟨m, hms, Fintype.mem_piFinset.mpr fun i =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i))⟩

/-- Evaluating at constants commutes with `C`. -/
theorem aeval_C_compG {S : Type*} [CommRing S] [Algebra Rc S] (z : Fin t → S)
    (q : MvPolynomial (Fin t) Rc) :
    MvPolynomial.aeval (fun i => (MvPolynomial.C (z i) : MvPolynomial (Fin t) S)) q =
      MvPolynomial.C (MvPolynomial.aeval z q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha]

/-- Reading off the `X^{f*}`-coefficient of a translation expansion, `|f*|` maximal. -/
theorem coeff_transSumG {S : Type*} [CommRing S] [Algebra Rc S]
    (p : MvPolynomial (Fin t) Rc) (fs : Fin t → ℕ) (hne : transCoeffG p fs ≠ 0)
    (hmax : ∀ f, transCoeffG p f ≠ 0 → ∑ i, f i ≤ ∑ i, fs i) (w' z : Fin t → S) :
    (∑ f ∈ transIdxG p, (∏ i, (MvPolynomial.X i + MvPolynomial.C (w' i) :
        MvPolynomial (Fin t) S) ^ f i) *
        MvPolynomial.aeval (fun i => MvPolynomial.C (z i)) (transCoeffG p f)).coeff
      (Finsupp.equivFunOnFinite.symm fs) = MvPolynomial.aeval z (transCoeffG p fs) := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp_rw [aeval_C_compG, mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul,
    coeff_prod_X_add_C]
  rw [Finset.sum_eq_single fs]
  · simp [Fintype.mem_piFinset]
  · intro f _ hf
    by_cases hz : transCoeffG p f = 0
    · rw [hz, map_zero, zero_mul]
    · split_ifs with hbox
      swap
      · rw [mul_zero]
      exfalso
      have hle : ∀ i, fs i ≤ f i := fun i =>
        Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hbox i))
      have hlt : ∑ i, fs i < ∑ i, f i := by
        obtain ⟨j, hj⟩ : ∃ j, fs j ≠ f j := Function.ne_iff.mp (Ne.symm hf)
        exact Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hle j) hj⟩
      exact (not_le.mpr hlt) (hmax f hz)
  · intro h; exact absurd (mem_transIdxG_of_ne_zero p hne) h

/-- **, additivity**: the translation coefficient of maximal weight is additive. -/
theorem aeval_transCoeffG_add {S : Type*} [CommRing S] [Algebra Rc S]
    (p : MvPolynomial (Fin t) Rc) (fs : Fin t → ℕ) (hne : transCoeffG p fs ≠ 0)
    (hmax : ∀ f, transCoeffG p f ≠ 0 → ∑ i, f i ≤ ∑ i, fs i) (w v : Fin t → S) :
    MvPolynomial.aeval (fun i => w i + v i) (transCoeffG p fs) =
      MvPolynomial.aeval w (transCoeffG p fs) + MvPolynomial.aeval v (transCoeffG p fs) := by
  classical
  set e := Finsupp.equivFunOnFinite.symm fs
  let X : Fin t → MvPolynomial (Fin t) S := fun i => MvPolynomial.X i
  have h1 := aeval_add_sub_transG (fun i => X i + MvPolynomial.C 0)
    (fun i => MvPolynomial.C (w i + v i)) p
  have h2 := aeval_add_sub_transG (fun i => X i + MvPolynomial.C (w i))
    (fun i => MvPolynomial.C (v i)) p
  have h3 := aeval_add_sub_transG (fun i => X i + MvPolynomial.C 0)
    (fun i => MvPolynomial.C (w i)) p
  have c1 := congrArg (fun q : MvPolynomial (Fin t) S => q.coeff e) h1
  have c2 := congrArg (fun q : MvPolynomial (Fin t) S => q.coeff e) h2
  have c3 := congrArg (fun q : MvPolynomial (Fin t) S => q.coeff e) h3
  beta_reduce at c1 c2 c3
  rw [coeff_transSumG p fs hne hmax] at c1 c2 c3
  have e1 : (fun i => X i + MvPolynomial.C 0 + MvPolynomial.C (w i + v i)) =
      fun i => X i + MvPolynomial.C (w i) + MvPolynomial.C (v i) := by
    funext i; rw [map_add, map_zero]; ring
  have e2 : (fun i => X i + MvPolynomial.C 0 + MvPolynomial.C (w i)) =
      fun i => X i + MvPolynomial.C (w i) := by
    funext i; rw [map_zero, add_zero]
  rw [e1, MvPolynomial.coeff_sub] at c1
  rw [e2, MvPolynomial.coeff_sub] at c3
  rw [MvPolynomial.coeff_sub] at c2
  linear_combination -c1 + c2 + c3

/-- The `i`-th univariate restriction `G(0, …, Y, …, 0)`. -/
def restrG (G : MvPolynomial (Fin t) Rc) (i : Fin t) : Polynomial Rc :=
  MvPolynomial.aeval (fun j => if j = i then (X : Polynomial Rc) else 0) G

/-- Evaluating at `q e_i` is evaluating the restriction at `q`. -/
theorem aeval_ite_eq_restrG {S : Type*} [CommSemiring S] [Algebra Rc S]
    (G : MvPolynomial (Fin t) Rc) (i : Fin t) (q : S) :
    MvPolynomial.aeval (fun j => if j = i then q else 0) G = Polynomial.aeval q (restrG G i) := by
  have h := congrArg (fun φ => φ G) (MvPolynomial.comp_aeval
    (fun j => if j = i then (X : Polynomial Rc) else 0) (Polynomial.aeval (R := Rc) q))
  simp only [AlgHom.comp_apply] at h
  rw [restrG, h]
  congr 2
  funext j
  split_ifs <;> simp

/-- Coefficients of `p(X_i)` in several variables. -/
theorem coeff_aeval_XG (i : Fin t) (p : Polynomial Rc) (m : Fin t →₀ ℕ) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin t) Rc) p).coeff m =
      if m = Finsupp.single i (m i) then p.coeff (m i) else 0 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, coeff_add]
    split_ifs <;> simp
  | monomial n c =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, coeff_monomial_apply]
    by_cases h : Finsupp.single i n = m
    · subst h
      simp
    · have h1 : ¬ (m = Finsupp.single i (m i) ∧ n = m i) := by
        rintro ⟨h2, h3⟩
        exact h (by rw [h3]; exact h2.symm)
      split_ifs with h2 h3 <;> first | rfl | (exfalso; exact h (by rw [h3]; exact h2.symm))


/-- **R4c + R5d over `Rc`.** -/
theorem topShapeG [IsDomain Rc] (p : ℕ) [Fact p.Prime] [CharP Rc p] (P₀ : MvPolynomial (Fin t) Rc)
    (fs : Fin t → ℕ) (hne : transCoeffG P₀ fs ≠ 0)
    (hmax : ∀ f, transCoeffG P₀ f ≠ 0 → ∑ i, f i ≤ ∑ i, fs i) :
    ∀ m ∈ (transCoeffG P₀ fs).support, ∃ i k, m = Finsupp.single i (p ^ k) := by
  set G := transCoeffG P₀ fs
  have hadd : ∀ {S : Type u} [CommRing S] [Algebra Rc S] (w v : Fin t → S),
      MvPolynomial.aeval (w + v) G = MvPolynomial.aeval w G + MvPolynomial.aeval v G :=
    fun w v => aeval_transCoeffG_add P₀ fs hne hmax w v
  have hzero : ∀ {S : Type u} [CommRing S] [Algebra Rc S],
      MvPolynomial.aeval (0 : Fin t → S) G = 0 := by
    intro S _ _
    have h := hadd (0 : Fin t → S) 0
    rw [add_zero] at h
    linear_combination -h
  -- `G = ∑_i f_i(X_i)`
  have hdecomp : G = ∑ i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin t) Rc)
      (restrG G i) := by
    have hsum : ∀ s : Finset (Fin t), MvPolynomial.aeval
        (∑ i ∈ s, Pi.single i (MvPolynomial.X i : MvPolynomial (Fin t) Rc)) G =
        ∑ i ∈ s, MvPolynomial.aeval (Pi.single i (MvPolynomial.X i)) G := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact hzero
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
    have hX : (MvPolynomial.X : Fin t → MvPolynomial (Fin t) Rc) =
        ∑ i, Pi.single i (MvPolynomial.X i) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← MvPolynomial.aeval_X_left_apply G, hX]
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i _
    have hs : (Pi.single i (MvPolynomial.X i : MvPolynomial (Fin t) Rc)) =
        fun j => if j = i then MvPolynomial.X i else 0 := by
      funext j; simp [Pi.single_apply]
    rw [hs, aeval_ite_eq_restrG G i]
  -- `f_i` is formally additive
  have hfadd : ∀ i, IsAdditivePolynomial (restrG G i) := by
    intro i
    have h := hadd (S := Polynomial (Polynomial Rc))
      (fun j => if j = i then X else 0) (fun j => if j = i then C X else 0)
    have hwv : ((fun j => if j = i then (X : Polynomial (Polynomial Rc)) else 0) +
        fun j => if j = i then C X else 0) = fun j => if j = i then X + C X else 0 := by
      funext j; by_cases hj : j = i <;> simp [hj]
    rw [hwv] at h
    have key : Polynomial.aeval (X + C X : Polynomial (Polynomial Rc)) (restrG G i) =
        Polynomial.aeval (X : Polynomial (Polynomial Rc)) (restrG G i) +
          Polynomial.aeval (C X : Polynomial (Polynomial Rc)) (restrG G i) := by
      have h1 := aeval_ite_eq_restrG G i (X + C X : Polynomial (Polynomial Rc))
      have h2 := aeval_ite_eq_restrG G i (X : Polynomial (Polynomial Rc))
      have h3 := aeval_ite_eq_restrG G i (C X : Polynomial (Polynomial Rc))
      exact h1.symm.trans (h.trans (congrArg₂ (· + ·) h2 h3))
    unfold IsAdditivePolynomial
    have e1 : ∀ f : Polynomial Rc, Polynomial.aeval (X : Polynomial (Polynomial Rc)) f =
        f.map C := by
      intro f
      rw [Polynomial.aeval_def, ← eval₂_C_X (p := f.map C), eval₂_map]
      rfl
    have e2 : ∀ f : Polynomial Rc, Polynomial.aeval (C X : Polynomial (Polynomial Rc)) f =
        C f := by
      intro f
      rw [Polynomial.aeval_def]
      conv_rhs => rw [← eval₂_C_X (p := f)]
      rw [hom_eval₂]
      rfl
    have e3 : ∀ f : Polynomial Rc, taylor (X : Polynomial Rc) (f.map C) =
        Polynomial.aeval (X + C X : Polynomial (Polynomial Rc)) f := by
      intro f
      rw [taylor_apply, comp, eval₂_map, Polynomial.aeval_def]
      rfl
    rw [e3, key, e1, e2]
  -- conclusion
  intro m hm
  have hcoeff : G.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [hdecomp, MvPolynomial.coeff_sum] at hcoeff
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  rw [coeff_aeval_XG] at hi
  split_ifs at hi with hmi
  · obtain ⟨k, hk⟩ := (hfadd i).support_powers (mem_support_iff.mpr hi)
    exact ⟨i, k, by rw [hmi, hk]⟩
  · exact absurd rfl hi

/-- **R5b over `Rc`.** -/
theorem topResidueG {F : Type*} [Field F] [Fintype F] (p f D : ℕ) (P₀ : MvPolynomial (Fin t) Rc)
    (fs : Fin t → ℕ) (hp : 2 ≤ p) (hq : q F = p ^ f) (hD : P₀.totalDegree ≤ D)
    (hne : transCoeffG P₀ fs ≠ 0)
    (hshape : ∀ m ∈ (transCoeffG P₀ fs).support, ∃ i k, m = Finsupp.single i (p ^ k)) :
    ∃ b < f, ∃ (i : Fin t) (ℓ : ℕ),
      (transCoeffG P₀ fs).coeff (Finsupp.single i (p ^ b * q F ^ ℓ)) ≠ 0 ∧
        ∀ g > ℓ, p ^ b * q F ^ g ∈ wts F D g := by
  classical
  have hf : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · have : q F = 1 := by rw [hq, h, pow_zero]
      have := Fintype.one_lt_card (α := F)
      exact absurd ‹q F = 1› (by unfold q at *; omega)
    · exact h
  obtain ⟨m, hm⟩ := (MvPolynomial.ne_zero_iff.mp hne)
  have hmS : m ∈ (transCoeffG P₀ fs).support := MvPolynomial.mem_support_iff.mpr hm
  obtain ⟨i, k, rfl⟩ := hshape m hmS
  refine ⟨k % f, Nat.mod_lt _ (by omega), i, k / f, ?_, fun g hg => ?_⟩
  · have hk : p ^ k = p ^ (k % f) * q F ^ (k / f) := by
      rw [hq, ← pow_mul, ← pow_add, Nat.mod_add_div]
    rwa [← hk]
  · have hpk : p ^ k ≤ D := by
      have h1 := MvPolynomial.le_totalDegree hmS
      have h2 := (totalDegree_transCoeffG_le P₀ fs).trans hD
      have h3 : ((Finsupp.single i (p ^ k)).sum fun _ e => e) = p ^ k :=
        Finsupp.sum_single_index rfl
      omega
    have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (by omega)
    simp only [wts, Finset.mem_biUnion, Finset.mem_Icc]
    refine ⟨p ^ k, ⟨hpk1, hpk⟩, ?_⟩
    simp only [lev, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun _ => g - k / f, fun _ => ⟨Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hg),
      Nat.sub_le _ _⟩, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hk : p ^ k = p ^ (k % f) * q F ^ (k / f) := by
      rw [hq, ← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [hk, mul_assoc, ← pow_add, Nat.add_sub_cancel' hg.le]

end TransG

end

end Carlitz
