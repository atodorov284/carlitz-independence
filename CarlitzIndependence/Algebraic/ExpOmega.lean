module

public import CarlitzIndependence.Algebraic.AlgAnderson

@[expose] public section

/-! # Π1 on `Ω` · the Carlitz exponential `e_C = expΩ` as a function on `Ω`

`expΩ z = ∑_h z^{q^h}/D_h` (`hasSum_expΩ`) is defined for every `z ∈ Ω`. We prove:

* additivity and `F`-linearity (`expΩ_add`, `expΩ_smul`, `expΩAdd`);
* the functional equation `e_C(θ z) = θ e_C(z) + e_C(z)^q` (`expΩ_theta_mul`), from
  `D_{h+1} = [h+1] D_h^q`;
* the Carlitz polynomials `φ_a ∈ A[X]` (`carlitzPoly`, built from `φ_θ(X) = θX + X^q`) with
  `e_C(a z) = φ_a(e_C z)` (`expΩ_algebraMap_mul`), `deg φ_a = q^{deg a}` and leading coefficient
  that of `a` (`natDegree_carlitzPoly`, `leadingCoeff_carlitzPoly`), `φ_a(0) = 0`;
* division: if `e_C(b z)` is algebraic over a field `K ⊆ Ω` (`b ≠ 0`), so is `e_C(z)`
  (`isAlgebraic_expΩ_of_mul`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ


/-- The terms `z^{q^h}/D_h`. -/
def expTermΩ (z : Ω F) (h : ℕ) : Ω F :=
  z ^ (q F ^ h) * (algebraMap (A F) (Ω F) (D (Fq := F) h))⁻¹

theorem hasSum_expΩ (z : Ω F) : HasSum (expTermΩ z) (expΩ z) := by
  have := hasSum_algValue z 1 1 0
  simp only [add_zero] at this
  refine this.congr_fun fun h => ?_
  simp [seriesTerm, kernelTerm, expTermΩ, algebraMap_AΩ]

theorem pow_q_pow_add (z w : Ω F) (h : ℕ) : (z + w) ^ (q F ^ h) = z ^ (q F ^ h) + w ^ (q F ^ h) := by
  rw [← omegaFrobenius_apply, map_add, omegaFrobenius_apply, omegaFrobenius_apply]

theorem expΩ_add (z w : Ω F) : expΩ (z + w) = expΩ z + expΩ w := by
  refine (hasSum_expΩ (z + w)).unique ?_
  refine ((hasSum_expΩ z).add (hasSum_expΩ w)).congr_fun fun h => ?_
  simp only [expTermΩ, pow_q_pow_add, add_mul]

theorem expΩ_zero : expΩ (0 : Ω F) = 0 := by
  have := expΩ_add (0 : Ω F) 0
  simpa using this

/-- `e_C` as an additive map. -/
def expΩAdd : Ω F →+ Ω F where
  toFun := expΩ
  map_zero' := expΩ_zero
  map_add' := expΩ_add

theorem expΩ_smul (c : F) (z : Ω F) :
    expΩ (algebraMap (A F) (Ω F) (C c) * z) = algebraMap (A F) (Ω F) (C c) * expΩ z := by
  refine (hasSum_expΩ _).unique ?_
  refine ((hasSum_expΩ z).mul_left (algebraMap (A F) (Ω F) (C c))).congr_fun fun h => ?_
  have hc : (algebraMap (A F) (Ω F) (C c)) ^ (q F ^ h) = algebraMap (A F) (Ω F) (C c) := by
    rw [← map_pow, ← C_pow, show c ^ q F ^ h = c from FiniteField.pow_card_pow h c]
  simp only [expTermΩ, mul_pow, hc, mul_assoc]

theorem algebraMap_bracket (h : ℕ) :
    algebraMap (A F) (Ω F) (bracket F h) = thetaΩ ^ (q F ^ h) - thetaΩ := by
  simp [bracket, thetaΩ, map_sub, map_pow]

/-- **The functional equation** `e_C(θ z) = θ e_C(z) + e_C(z)^q`. -/
theorem expΩ_theta_mul (z : Ω F) :
    expΩ (thetaΩ * z) = thetaΩ * expΩ z + expΩ z ^ q F := by
  have hq : 1 < q F := Fintype.one_lt_card
  set t := expTermΩ z
  -- the shifted Frobenius sum
  set g : ℕ → Ω F := fun h => match h with
    | 0 => 0
    | h + 1 => t h ^ q F
  have hg : HasSum g (expΩ z ^ q F) := by
    have h1 := HasSum.pow_q (hasSum_expΩ z) 1
    simp only [pow_one] at h1
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa [g] using h1
  refine (hasSum_expΩ _).unique ?_
  refine (((hasSum_expΩ z).mul_left thetaΩ).add hg).congr_fun fun h => ?_
  rcases h with _ | h
  · simp [g, t, expTermΩ]
  · simp only [g, t, expTermΩ]
    have hD : algebraMap (A F) (Ω F) (D (Fq := F) h) ≠ 0 :=
      algebraMap_AΩ_ne_zero (D_ne_zero hq h)
    have hB : algebraMap (A F) (Ω F) (bracket F (h + 1)) ≠ 0 :=
      algebraMap_AΩ_ne_zero (bracket_ne_zero (h + 1) (Nat.one_lt_pow (by omega) hq))
    have hz : (z ^ q F ^ h) ^ q F = z ^ q F ^ (h + 1) := by rw [← pow_mul, pow_succ]
    rw [D_succ, map_mul, map_pow, mul_pow, mul_pow (z ^ q F ^ h), hz, inv_pow]
    rw [algebraMap_bracket] at hB ⊢
    field_simp
    ring

/-! ### Carlitz polynomials -/

/-- `φ_θ(P) = θ P + P^q` on `A[X]`. -/
def phiStep (P : Polynomial (A F)) : Polynomial (A F) := C (Polynomial.X : A F) * P + P ^ q F

/-- `φ_{θ^n}(X)`. -/
def phiIter (n : ℕ) : Polynomial (A F) := phiStep^[n] X

/-- The Carlitz polynomial `φ_a(X) = ∑_n a_n φ_{θ^n}(X)`. -/
def carlitzPoly (a : A F) : Polynomial (A F) :=
  ∑ n ∈ Finset.range (a.natDegree + 1), C (C (a.coeff n)) * phiIter n

theorem phiIter_succ (n : ℕ) : phiIter (F := F) (n + 1) = phiStep (phiIter n) := by
  rw [phiIter, Function.iterate_succ_apply']; rfl

theorem aeval_phiIter (z : Ω F) (n : ℕ) :
    aeval (expΩ z) (phiIter (F := F) n) = expΩ (thetaΩ ^ n * z) := by
  induction n with
  | zero => simp [phiIter]
  | succ n ih =>
    rw [phiIter_succ, phiStep, map_add, map_mul, map_pow, aeval_C, ih, pow_succ', mul_assoc,
      expΩ_theta_mul]
    rfl

/-- **`e_C(a z) = φ_a(e_C z)`.** -/
theorem expΩ_algebraMap_mul (a : A F) (z : Ω F) :
    expΩ (algebraMap (A F) (Ω F) a * z) = aeval (expΩ z) (carlitzPoly a) := by
  have ha : algebraMap (A F) (Ω F) a = ∑ n ∈ Finset.range (a.natDegree + 1),
      algebraMap (A F) (Ω F) (C (a.coeff n)) * thetaΩ ^ n := by
    conv_lhs => rw [a.as_sum_range' (a.natDegree + 1) (Nat.lt_succ_self _)]
    simp only [map_sum, thetaΩ]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
  rw [ha, Finset.sum_mul, carlitzPoly, map_sum]
  change expΩAdd _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul (aeval (expΩ z)), aeval_C, aeval_phiIter, mul_assoc]
  exact expΩ_smul _ _

theorem phiIter_monic (n : ℕ) :
    (phiIter (F := F) n).Monic ∧ (phiIter (F := F) n).natDegree = q F ^ n := by
  have hq : 1 < q F := Fintype.one_lt_card
  induction n with
  | zero => simp [phiIter]
  | succ n ih =>
    obtain ⟨hm, hd⟩ := ih
    have hpow : (phiIter (F := F) n ^ q F).Monic := hm.pow _
    have hdpow : (phiIter (F := F) n ^ q F).natDegree = q F ^ (n + 1) := by
      rw [hm.natDegree_pow, hd, pow_succ']
    have hlt : (C (Polynomial.X : A F) * phiIter n).degree < (phiIter (F := F) n ^ q F).degree :=
      degree_lt_degree (lt_of_le_of_lt (natDegree_C_mul_le _ _)
        (by rw [hd, hdpow]; exact Nat.pow_lt_pow_right hq (by omega)))
    rw [phiIter_succ, phiStep]
    exact ⟨hpow.add_of_right hlt, by rw [natDegree_add_eq_right_of_degree_lt hlt, hdpow]⟩

theorem coeff_carlitzPoly_top (a : A F) :
    (carlitzPoly a).coeff (q F ^ a.natDegree) = C a.leadingCoeff := by
  have hq : 1 < q F := Fintype.one_lt_card
  rw [carlitzPoly, finsetSum_coeff, Finset.sum_eq_single a.natDegree]
  · rw [coeff_C_mul, ← (phiIter_monic a.natDegree).2, (phiIter_monic _).1.coeff_natDegree,
      mul_one]
    rfl
  · intro n hn hne
    have hlt : n < a.natDegree := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hne
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := phiIter n), mul_zero]
    rw [(phiIter_monic n).2]
    exact Nat.pow_lt_pow_right hq hlt
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

theorem natDegree_carlitzPoly_le (a : A F) : (carlitzPoly a).natDegree ≤ q F ^ a.natDegree := by
  have hq : 1 < q F := Fintype.one_lt_card
  refine natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [(phiIter_monic n).2]
  exact Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

theorem natDegree_carlitzPoly {a : A F} (ha : a ≠ 0) :
    (carlitzPoly a).natDegree = q F ^ a.natDegree := by
  refine le_antisymm (natDegree_carlitzPoly_le a) (le_natDegree_of_ne_zero ?_)
  rw [coeff_carlitzPoly_top]
  exact C_ne_zero.mpr (leadingCoeff_ne_zero.mpr ha)

theorem leadingCoeff_carlitzPoly {a : A F} (ha : a ≠ 0) :
    (carlitzPoly a).leadingCoeff = C a.leadingCoeff := by
  rw [leadingCoeff, natDegree_carlitzPoly ha, coeff_carlitzPoly_top]

theorem carlitzPoly_ne_zero {a : A F} (ha : a ≠ 0) : carlitzPoly a ≠ 0 := fun h => by
  have := leadingCoeff_carlitzPoly ha
  rw [h, leadingCoeff_zero] at this
  exact leadingCoeff_ne_zero.mpr ha (C_eq_zero.mp this.symm)

/-- If `e_C(z) = 0` then `e_C(a z) = 0` for all `a ∈ A`. -/
theorem expΩ_algebraMap_mul_eq_zero (a : A F) {z : Ω F} (hz : expΩ z = 0) :
    expΩ (algebraMap (A F) (Ω F) a * z) = 0 := by
  rw [expΩ_algebraMap_mul, hz, ← expΩ_zero, ← expΩ_algebraMap_mul, mul_zero]

/-- **Division by `b`**: if `e_C(b z)` is algebraic over `K`, so is `e_C(z)`. -/
theorem isAlgebraic_expΩ_of_mul (K : IntermediateField (k F) (Ω F)) {b : A F} (hb : b ≠ 0)
    (z : Ω F) (h : IsAlgebraic K (expΩ (algebraMap (A F) (Ω F) b * z))) :
    IsAlgebraic K (expΩ z) := by
  set ψ : A F →+* K := (algebraMap (k F) K).comp (algebraMap (A F) (k F))
  have hψ : Function.Injective ψ :=
    (algebraMap (k F) K).injective.comp (IsFractionRing.injective (A F) (k F))
  have hq : 1 < q F := Fintype.one_lt_card
  refine IsAlgebraic.of_aeval ((carlitzPoly b).map ψ) ?_ ?_ ?_
  · rw [natDegree_map_eq_of_injective hψ, natDegree_carlitzPoly hb]
    exact (pow_pos (by omega) _).ne'
  · rw [leadingCoeff_map_of_injective hψ]
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ hψ).mpr
      (leadingCoeff_ne_zero.mpr (carlitzPoly_ne_zero hb)))
  · have : aeval (expΩ z) ((carlitzPoly b).map ψ) = aeval (expΩ z) (carlitzPoly b) := by
      rw [aeval_def, eval₂_map, aeval_def]
      rfl
    rwa [this, ← expΩ_algebraMap_mul]

end

end Carlitz
