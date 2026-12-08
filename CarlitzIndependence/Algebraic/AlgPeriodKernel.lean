module

public import CarlitzIndependence.Algebraic.AlgPeriodRelation

@[expose] public section

/-! # Π2 · `ker e_C = A · π̃`

With `ρ^{q-1} = -θ` and `π̃ = θρ/H` (so `‖π̃‖ = ‖θ‖ ‖ρ‖`, `‖ρ‖^{q-1} = ‖θ‖`):

* `norm_expΩ_sub_lt`: on the ball `‖u‖^{q-1} ≤ ‖θ‖` (i.e. `‖u‖ ≤ ‖ρ‖`),
  `‖e_C(u) - u‖ ≤ ‖u‖/‖θ‖ < ‖u‖`, since `‖u^{q^h}/D_h‖ = ‖u‖^{q^h}‖θ‖^{-h q^h}` and
  `s_h = (q^h - 1)/(q - 1) ≤ h q^h - 1`; hence `e_C` is injective on this ball (`expΩ_injOn`).
* `expΩ_torsion`: the `q^n` values `e_C(aπ̃/θ^n)`, `deg a < n`, are distinct roots of
  `φ_{θ^n}` (degree `q^n`), hence all of its roots.
* `expΩ_eq_zero_iff` (**the kernel of `e_C`**): `e_C(z) = 0 ⟺ z ∈ A π̃`. For `e_C(z) = 0`, take
  `n` with `‖z/θ^n‖ ≤ ‖ρ‖`; `e_C(z/θ^n)` is a `θ^n`-torsion point `e_C(aπ̃/θ^n)`, and injectivity
  on the ball gives `z = aπ̃`.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ


omit [Fintype F] in
theorem algebraMap_AΩ_inj : Function.Injective (algebraMap (A F) (Ω F)) :=
  (injective_iff_map_eq_zero _).mpr fun a ha => by
    by_contra h; exact algebraMap_AΩ_ne_zero h ha

theorem norm_ιH : ‖AlgKernelRel.ιK (H (F := F))‖ = 1 := by
  change ‖algebraMap (KInf F) (Ω F) H‖ = 1
  rw [norm_eq_rho_zpow_of_w_eq (C := 0) (by rw [w_H, WithZero.exp_zero]), zpow_zero]

/-- The ball `‖u‖^{q-1} ≤ ‖θ‖`. -/
def SmallΩ (u : Ω F) : Prop := ‖u‖ ^ (q F - 1) ≤ rho F

theorem sq_le (h : ℕ) (hh : 1 ≤ h) : sq (F := F) h ≤ h * q F ^ h - 1 := by
  have hq : 1 < q F := Fintype.one_lt_card
  have h1 := sq_mul (F := F) h
  have h2 : sq (F := F) h ≤ (q F - 1) * sq (F := F) h := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : q F ^ h ≤ h * q F ^ h := Nat.le_mul_of_pos_left _ hh
  omega

theorem norm_expTermΩ_le {u : Ω F} (hu : SmallΩ u) {h : ℕ} (hh : 1 ≤ h) :
    ‖expTermΩ u h‖ ≤ ‖u‖ / rho F := by
  have hq : 1 < q F := Fintype.one_lt_card
  have hρ1 : 1 ≤ rho F := (one_lt_rho (F := F)).le
  have hρ0 : 0 < rho F := rho_pos
  have hD : ‖algebraMap (A F) (Ω F) (D (Fq := F) h)‖ = rho F ^ (h * q F ^ h) := by
    rw [norm_algebraMap_A (D_ne_zero hq h), D_natDegree]; norm_cast
  rw [expTermΩ, norm_mul, norm_inv, norm_pow, hD]
  have hexp : q F ^ h = (q F - 1) * sq (F := F) h + 1 := by
    rw [sq_mul]; have := Nat.one_le_pow h _ (by omega : 0 < q F); omega
  have hsq := sq_le (F := F) h hh
  have hu' : ‖u‖ ^ q F ^ h ≤ ‖u‖ * rho F ^ (h * q F ^ h - 1) := by
    conv_lhs => rw [hexp, pow_succ, pow_mul]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (pow_le_pow_left₀ (by positivity) hu _).trans (pow_le_pow_right₀ hρ1 hsq)
  have hpos : 1 ≤ h * q F ^ h := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsplit : rho F ^ (h * q F ^ h) = rho F * rho F ^ (h * q F ^ h - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), hsplit]
  calc ‖u‖ ^ q F ^ h ≤ ‖u‖ * rho F ^ (h * q F ^ h - 1) := hu'
    _ = ‖u‖ / rho F * (rho F * rho F ^ (h * q F ^ h - 1)) := by
        field_simp

theorem norm_expΩ_sub_le {u : Ω F} (hu : SmallΩ u) : ‖expΩ u - u‖ ≤ ‖u‖ / rho F := by
  have h1 : HasSum (fun h => expTermΩ u (h + 1)) (expΩ u - u) := by
    have := (hasSum_nat_add_iff' 1).mpr (hasSum_expΩ u)
    simpa [expTermΩ] using this
  have hpart : ∀ n, ‖∑ i ∈ Finset.range n, expTermΩ u (i + 1)‖ ≤ ‖u‖ / rho F := fun n =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by have := rho_pos (F := F); positivity)
      fun i _ => norm_expTermΩ_le hu (by omega)
  exact le_of_tendsto' (continuous_norm.tendsto _ |>.comp h1.tendsto_sum_nat) hpart

theorem norm_expΩ_sub_lt {u : Ω F} (hu : SmallΩ u) (hu0 : u ≠ 0) : ‖expΩ u - u‖ < ‖u‖ :=
  (norm_expΩ_sub_le hu).trans_lt (div_lt_self (norm_pos_iff.mpr hu0) one_lt_rho)

theorem expΩ_sub (u v : Ω F) : expΩ (u - v) = expΩ u - expΩ v := by
  have := expΩ_add (u - v) v
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem smallΩ_sub {u v : Ω F} (hu : SmallΩ u) (hv : SmallΩ v) : SmallΩ (u - v) := by
  unfold SmallΩ at *
  have hle : ‖u - v‖ ≤ max ‖u‖ ‖v‖ := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max u (-v)).trans (by rw [norm_neg])
  rcases le_total ‖u‖ ‖v‖ with h | h
  · exact (pow_le_pow_left₀ (norm_nonneg _) (hle.trans (max_le h le_rfl)) _).trans hv
  · exact (pow_le_pow_left₀ (norm_nonneg _) (hle.trans (max_le le_rfl h)) _).trans hu

/-- **`e_C` is injective on the ball `‖u‖^{q-1} ≤ ‖θ‖`.** -/
theorem expΩ_injOn {u v : Ω F} (hu : SmallΩ u) (hv : SmallΩ v) (h : expΩ u = expΩ v) : u = v := by
  by_contra hne
  have hw := norm_expΩ_sub_lt (smallΩ_sub hu hv) (sub_ne_zero.mpr hne)
  rw [expΩ_sub, h, sub_self, zero_sub, norm_neg] at hw
  exact lt_irrefl _ hw

theorem norm_rho {ρ : Ω F} (hρ : ρ ^ (q F - 1) = -thetaΩ) : ‖ρ‖ ^ (q F - 1) = rho F := by
  rw [← norm_pow, hρ, norm_neg, norm_thetaΩ]

/-- Elements `a π̃ / θ^n` with `deg a < n` lie in the ball. -/
theorem smallΩ_mul_period {ρ : Ω F} (hρ : ρ ^ (q F - 1) = -thetaΩ) {n : ℕ} (hn : 1 ≤ n)
    (a : A F) (ha : a.natDegree < n) :
    SmallΩ (algebraMap (A F) (Ω F) a * (thetaΩ * ρ / AlgKernelRel.ιK (H (F := F))) /
      thetaΩ ^ n) := by
  have hρ0 : 0 < rho F := rho_pos
  have hθ : ‖thetaΩ (F := F)‖ = rho F := norm_thetaΩ
  have ha' := norm_algebraMap_A_le (F := F) a (C := n - 1) (by omega)
  have hb : ‖algebraMap (A F) (Ω F) a * (thetaΩ * ρ / AlgKernelRel.ιK (H (F := F))) /
      thetaΩ ^ n‖ ≤ ‖ρ‖ := by
    rw [norm_div, norm_mul, norm_div, norm_mul, norm_ιH, div_one, norm_pow, hθ]
    rw [div_le_iff₀ (by positivity)]
    calc ‖algebraMap (A F) (Ω F) a‖ * (rho F * ‖ρ‖) ≤ rho F ^ ((n - 1 : ℕ) : ℤ) * (rho F * ‖ρ‖) :=
          mul_le_mul_of_nonneg_right ha' (by positivity)
      _ = ‖ρ‖ * rho F ^ n := by
          rw [zpow_natCast, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn, mul_comm]
  unfold SmallΩ
  rw [← norm_rho hρ]
  exact pow_le_pow_left₀ (norm_nonneg _) hb _

/-- The `θ^n`-torsion: every root of `φ_{θ^n}` is `e_C(a π̃/θ^n)` with `deg a < n`. -/
theorem expΩ_torsion {ρ : Ω F} (hρ : ρ ^ (q F - 1) = -thetaΩ) {n : ℕ} (hn : 1 ≤ n) {w : Ω F}
    (hw : aeval w (carlitzPoly (X ^ n : A F)) = 0) :
    ∃ a : A F, a.natDegree < n ∧ w = expΩ (algebraMap (A F) (Ω F) a *
      (thetaΩ * ρ / AlgKernelRel.ιK (H (F := F))) / thetaΩ ^ n) := by
  classical
  set π := thetaΩ * ρ / AlgKernelRel.ιK (H (F := F))
  have hq : 1 < q F := Fintype.one_lt_card
  have hθ0 : thetaΩ (F := F) ≠ 0 := algebraMap_AΩ_ne_zero X_ne_zero
  set P := (carlitzPoly (X ^ n : A F)).map (algebraMap (A F) (Ω F))
  have hXn : (X ^ n : A F) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff algebraMap_AΩ_inj).mpr
    (carlitzPoly_ne_zero hXn)
  have hPdeg : P.natDegree = q F ^ n := by
    rw [natDegree_map_eq_of_injective algebraMap_AΩ_inj,
      natDegree_carlitzPoly hXn, natDegree_X_pow]
  -- the polynomials of degree `< n`
  let poly : (Fin n → F) → A F := fun c => ((degreeLTEquiv F n).symm c : degreeLT F n)
  have hpoly_inj : Function.Injective poly := fun c c' h =>
    (degreeLTEquiv F n).symm.injective (Subtype.ext h)
  have hpoly_deg : ∀ c, (poly c).natDegree < n := fun c => by
    have := (mem_degreeLT.mp ((degreeLTEquiv F n).symm c).2)
    by_cases h0 : poly c = 0
    · rw [h0, natDegree_zero]; omega
    · exact (natDegree_lt_iff_degree_lt h0).mpr this
  let g : (Fin n → F) → Ω F := fun c => expΩ (algebraMap (A F) (Ω F) (poly c) * π / thetaΩ ^ n)
  have hg_inj : Function.Injective g := fun c c' h => by
    have := expΩ_injOn (smallΩ_mul_period hρ hn _ (hpoly_deg c))
      (smallΩ_mul_period hρ hn _ (hpoly_deg c')) h
    have hπ0 : π ≠ 0 := by
      refine div_ne_zero (mul_ne_zero hθ0 ?_) ((_root_.map_ne_zero _).mpr H_ne_zero)
      rintro rfl
      rw [zero_pow (by omega), eq_comm, neg_eq_zero] at hρ
      exact hθ0 hρ
    rw [div_left_inj₀ (pow_ne_zero _ hθ0), mul_left_inj' hπ0] at this
    exact hpoly_inj (algebraMap_AΩ_inj this)
  have hroot : ∀ c, g c ∈ P.roots.toFinset := fun c => by
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, eval_map, ← aeval_def,
      ← expΩ_algebraMap_mul, map_pow]
    show expΩ (algebraMap (A F) (Ω F) X ^ n * _) = 0
    rw [← thetaΩ, mul_div_cancel₀ _ (pow_ne_zero _ hθ0)]
    exact expΩ_algebraMap_mul_eq_zero _ (expΩ_carlitzPeriod hρ)
  have himg : Finset.univ.image g = P.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy; exact hroot c
    · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
      calc P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' P
        _ = q F ^ n := hPdeg
        _ = Fintype.card F ^ n := rfl
  have hwP : w ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, eval_map, ← aeval_def]; exact hw
  rw [← himg] at hwP
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hwP
  exact ⟨poly c, hpoly_deg c, hc.symm⟩

/-- **The kernel of the Carlitz exponential: `ker e_C = A · π̃`**, `π̃ = θρ/H`. -/
theorem expΩ_eq_zero_iff {ρ : Ω F} (hρ : ρ ^ (q F - 1) = -thetaΩ) (z : Ω F) :
    expΩ z = 0 ↔ ∃ a : A F, z = algebraMap (A F) (Ω F) a *
      (thetaΩ * ρ / AlgKernelRel.ιK (H (F := F))) := by
  set π := thetaΩ * ρ / AlgKernelRel.ιK (H (F := F))
  constructor
  · intro hz
    have hθ0 : thetaΩ (F := F) ≠ 0 := algebraMap_AΩ_ne_zero X_ne_zero
    have hρ1 := one_lt_rho (F := F)
    have hρpos : 0 < ‖ρ‖ := by
      rw [norm_pos_iff]; rintro rfl
      have hq : 1 < q F := Fintype.one_lt_card
      rw [zero_pow (by omega), eq_comm, neg_eq_zero] at hρ
      exact hθ0 hρ
    -- choose `n` with `‖z/θ^n‖ ≤ ‖ρ‖`
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖z‖ / ‖ρ‖) hρ1
    set n' := n + 1
    have hsmall : SmallΩ (z / thetaΩ ^ n') := by
      unfold SmallΩ
      rw [← norm_rho hρ]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [norm_div, norm_pow, norm_thetaΩ, div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hρpos] at hn
      calc ‖z‖ ≤ rho F ^ n * ‖ρ‖ := hn.le
        _ ≤ ‖ρ‖ * rho F ^ n' := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1.le (by omega)) hρpos.le
    -- `e_C(z/θ^n')` is a `θ^n'`-torsion point
    have htor : aeval (expΩ (z / thetaΩ ^ n')) (carlitzPoly (X ^ n' : A F)) = 0 := by
      rw [← expΩ_algebraMap_mul, map_pow]
      show expΩ (algebraMap (A F) (Ω F) X ^ n' * _) = 0
      rw [← thetaΩ, mul_div_cancel₀ _ (pow_ne_zero _ hθ0)]
      exact hz
    obtain ⟨a, ha, hw⟩ := expΩ_torsion hρ (by omega) htor
    have := expΩ_injOn hsmall (smallΩ_mul_period hρ (by omega) a ha) hw
    refine ⟨a, ?_⟩
    rw [div_left_inj₀ (pow_ne_zero _ hθ0)] at this
    exact this
  · rintro ⟨a, rfl⟩
    exact expΩ_algebraMap_mul_eq_zero _ (expΩ_carlitzPeriod hρ)

end

end Carlitz
