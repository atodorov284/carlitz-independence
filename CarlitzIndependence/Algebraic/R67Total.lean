module

public import CarlitzIndependence.Algebraic.R67Extend
public import CarlitzIndependence.Algebraic.R67Frob
public import CarlitzIndependence.Algebraic.Complete
public import CarlitzIndependence.Algebraic.AlgCorollary15Prep
public import CarlitzIndependence.Algebraic.ExpOmega

@[expose] public section

/-! # Rem 6.7 (4) · Total Hasse derivatives of `e_C(α)` at separable `α`

For `α ∈ Ω` separable over `k` and the extension `Φ` of the Hasse series to `K = K_∞(α)`
(`exists_hasseExt`), `e_C(α) ∈ K` (`expΩ_mem_adjoin`: `K` is complete) and the total
hyperderivative `∂^{[s]} e_C(α) = coeff_s Φ(e_C(α))` differs from the coefficient hyperderivative
`e_C^{[s]}(α) = ∑_h α^{q^h} ∂^{[s]}(1/D_h)` by an element algebraic over `k` (`remark67`).

Proof. The coefficient maps `z ↦ coeff_s Φ(z)` are continuous on `K` (through the power basis,
`K_∞^d → Ω` is a closed embedding), so `coeff_s Φ(e_C(α)) = lim ∑_{h<n} coeff_s Φ(α^{q^h}/D_h)`.
With `y = Φ(α)`, `coeff_s Φ(α^{q^h}/D_h) = ∑_{a+b=s} coeff_a(y^{q^h}) ∂^{[b]}(1/D_h)`; for `q^h > s`
only `a = 0` survives (`coeff_pow_expChar_pow`), giving `α^{q^h} ∂^{[s]}(1/D_h)`; the finitely many
other terms are algebraic (coefficients of `y^n` and `∂^{[b]}(1/D_h) ∈ k`).
-/

namespace Carlitz

open Polynomial IntermediateField Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ

local instance ΩnormedSpace_R67 : NormedSpace (KInf F) (Ω F) :=
  spectralNorm.normedSpace (KInf F) (Ω F)

omit [Fintype F] in


omit [Fintype F] in
/-- `∂^{[s]}(1/P)` is algebraic over `k` (it lies in `k`). -/
theorem isAlgebraic_hasseTheta_inv (P : A F) (hP : P ≠ 0) (s : ℕ) :
    IsAlgebraic (k F) (algebraMap (KInf F) (Ω F) (hasseTheta s (polynomialMap P)⁻¹)) := by
  obtain ⟨Q, hQ⟩ := exists_hasseTheta_inv P hP s
  have : algebraMap (KInf F) (Ω F) (hasseTheta s (polynomialMap P)⁻¹) =
      algebraMap (k F) (Ω F) (algebraMap (A F) (k F) Q / algebraMap (A F) (k F) P ^ (s + 1)) := by
    rw [hQ]
    show _ = algebraMap (KInf F) (Ω F) (fractionMap (algebraMap (A F) (k F) Q /
      algebraMap (A F) (k F) P ^ (s + 1)))
    rw [map_div₀ (fractionMap (F := F)), map_pow (fractionMap (F := F)), fractionMap_algebraMap,
      fractionMap_algebraMap, map_div₀, map_pow]
  rw [this]
  exact isAlgebraic_algebraMap _

/-- `e_C(α) ∈ K_∞(α)`. -/
theorem expΩ_mem_adjoin (α : Ω F) (hα : IsIntegral (KInf F) α) : expΩ α ∈ (KInf F)⟮α⟯ := by
  set K := (KInf F)⟮α⟯
  have : FiniteDimensional (KInf F) K := IntermediateField.adjoin.finiteDimensional hα
  have hcl : IsClosed (K : Set (Ω F)) := (isComplete_of_finiteDimensional K).isClosed
  refine hcl.mem_of_tendsto (hasSum_expΩ α).tendsto_sum_nat (Eventually.of_forall fun n => ?_)
  refine sum_mem fun h _ => ?_
  refine mul_mem (pow_mem (mem_adjoin_simple_self _ _) _) (inv_mem ?_)
  rw [algebraMap_AΩ]
  exact K.algebraMap_mem _

/-- **Corollary 9**: for `α` separable over `k`, the total Hasse derivatives of `e_C(α)` (for
the extension `Φ` of `∂_θ` to `K_∞(α)`) differ from the coefficient hyperderivatives
`e_C^{[s]}(α)` by elements algebraic over `k`. -/
theorem remark67 {α : Ω F} (hsep : (minpoly (k F) α).Separable) :
    ∃ (Φ : (KInf F)⟮α⟯ →+* PowerSeries (KInf F)⟮α⟯) (he : expΩ α ∈ (KInf F)⟮α⟯),
      (∀ c, Φ (algebraMap (KInf F) (KInf F)⟮α⟯ c) =
        PowerSeries.map (algebraMap (KInf F) (KInf F)⟮α⟯) (hasseSeries c)) ∧
      PowerSeries.constantCoeff (Φ (AdjoinSimple.gen (KInf F) α)) = AdjoinSimple.gen (KInf F) α ∧
      ∀ s, IsAlgebraic (k F)
        (((PowerSeries.coeff s (Φ ⟨expΩ α, he⟩) : (KInf F)⟮α⟯) : Ω F) - hypExpΩ α s) := by
  classical
  set K := (KInf F)⟮α⟯
  set gen := AdjoinSimple.gen (KInf F) α
  obtain ⟨Φ, y, hΦc, hΦα, hcc, hyalg⟩ := exists_hasseExt hsep
  have hfint : IsIntegral (k F) α := by
    by_contra h
    have : minpoly (k F) α = 0 := minpoly.eq_zero h
    rw [this] at hsep
    exact not_separable_zero hsep
  have hαalg : IsAlgebraic (k F) α := hfint.isAlgebraic
  have hαK : IsIntegral (KInf F) α := hfint.tower_top
  have he := expΩ_mem_adjoin α hαK
  refine ⟨Φ, he, hΦc, by rw [hΦα, hcc], fun s => ?_⟩
  -- the coefficient of `Φ(z · c)`
  have hcoeff_mul : ∀ (c : KInf F) (z : K), ((PowerSeries.coeff s
      (Φ (z * algebraMap (KInf F) K c)) : K) : Ω F) = ∑ a ∈ Finset.range (s + 1),
        ((PowerSeries.coeff a (Φ z) : K) : Ω F) *
          algebraMap (KInf F) (Ω F) (hasseTheta (s - a) c) := by
    intro c z
    rw [map_mul, hΦc, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [PowerSeries.coeff_map, coeff_hasseSeries]
    rfl
  -- the terms `α^{q^h}/D_h` in `K`
  let tK : ℕ → K := fun h =>
    gen ^ (q F ^ h) * algebraMap (KInf F) K (polynomialMap (D (Fq := F) h))⁻¹
  have htK : ∀ h, ((tK h : K) : Ω F) = expTermΩ α h := by
    intro h
    simp only [tK, expTermΩ, algebraMap_AΩ]
    push_cast
    rw [map_inv₀]
    rfl
  set T : ℕ → Ω F := fun h => ((PowerSeries.coeff s (Φ (tK h)) : K) : Ω F)
  have hT : ∀ h, T h = ∑ a ∈ Finset.range (s + 1),
      ((PowerSeries.coeff a (y ^ (q F ^ h)) : K) : Ω F) *
        algebraMap (KInf F) (Ω F) (hasseTheta (s - a) (polynomialMap (D (Fq := F) h))⁻¹) := by
    intro h
    simp only [T, tK]
    rw [hcoeff_mul, map_pow, hΦα]
  -- the characteristic
  have hchar : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨fN, hpprime, hcard⟩ := FiniteField.card F (ringChar F)
  set p := ringChar F
  have hq : q F = p ^ (fN : ℕ) := hcard
  have : Fact p.Prime := ⟨hpprime⟩
  have : CharP K p := charP_of_injective_ringHom
    ((algebraMap (KInf F) K).comp (algebraMap F (KInf F))).injective p
  have hqh : ∀ h, q F ^ h = p ^ ((fN : ℕ) * h) := fun h => by rw [hq, ← pow_mul]
  -- the terms with `q^h > s`
  have hTbig : ∀ h, s < q F ^ h → T h = hypTerm α s h := by
    intro h hh
    rw [hT, Finset.sum_eq_single 0]
    · rw [hqh h, coeff_pow_expChar_pow p y _ 0 (by rw [← hqh h]; omega)]
      simp only [↓reduceIte]
      rw [hcc, ← hqh h, Nat.sub_zero]
      simp only [hypTerm]
      push_cast
      rfl
    · intro a ha ha0
      rw [hqh h, coeff_pow_expChar_pow p y _ a (by rw [← hqh h]; simp at ha; omega)]
      simp [ha0]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos s)) h0
  -- algebraicity of the differences
  have hDne : ∀ h, D (Fq := F) h ≠ 0 := D_ne_zero Fintype.one_lt_card
  have hTalg : ∀ h, T h - hypTerm α s h ∈ algebraicClosure (k F) (Ω F) := by
    intro h
    refine sub_mem ?_ ?_
    · rw [hT]
      exact sum_mem fun a _ => mul_mem (mem_algebraicClosure_iff.mpr (hyalg _ _))
        (mem_algebraicClosure_iff.mpr (isAlgebraic_hasseTheta_inv _ (hDne h) _))
    · exact mul_mem (pow_mem (mem_algebraicClosure_iff.mpr hαalg) _)
        (mem_algebraicClosure_iff.mpr (isAlgebraic_hasseTheta_inv _ (hDne h) _))
  -- continuity of `z ↦ coeff_s Φ(z)` through the power basis
  set pb := adjoin.powerBasis hαK
  let G : (Fin pb.dim → KInf F) → Ω F := fun c => ∑ i : Fin pb.dim, ∑ a ∈ Finset.range (s + 1),
      ((PowerSeries.coeff a (y ^ (i : ℕ)) : K) : Ω F) *
        algebraMap (KInf F) (Ω F) (hasseTheta (s - a) (c i))
  have hGcont : Continuous G := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => ?_
    exact continuous_const.mul ((continuous_algebraMap (KInf F) (Ω F)).comp
      ((continuous_hasseTheta (s - a)).comp (continuous_apply i)))
  have hG : ∀ z : K, ((PowerSeries.coeff s (Φ z) : K) : Ω F) = G (pb.basis.equivFun z) := by
    intro z
    conv_lhs => rw [← pb.basis.sum_equivFun z]
    rw [map_sum, map_sum]
    push_cast
    show _ = ∑ i : Fin pb.dim, _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_comm, PowerBasis.coe_basis, hcoeff_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_pow, show pb.gen = AdjoinSimple.gen (KInf F) α from rfl, hΦα]
  let ψ : (Fin pb.dim → KInf F) →ₗ[KInf F] Ω F :=
    K.val.toLinearMap ∘ₗ pb.basis.equivFun.symm.toLinearMap
  have hψ : LinearMap.ker ψ = ⊥ :=
    LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp pb.basis.equivFun.symm.injective)
  have hemb := LinearMap.isClosedEmbedding_of_injective hψ
  have hψz : ∀ z : K, ψ (pb.basis.equivFun z) = z := fun z => by
    show ((pb.basis.equivFun.symm (pb.basis.equivFun z) : K) : Ω F) = z
    rw [LinearEquiv.symm_apply_apply]
  -- the partial sums
  let SK : ℕ → K := fun n => ∑ h ∈ Finset.range n, tK h
  have hSK : ∀ n, ((SK n : K) : Ω F) = ∑ h ∈ Finset.range n, expTermΩ α h := fun n => by
    simp only [SK]
    push_cast
    exact Finset.sum_congr rfl fun h _ => htK h
  have hlim1 : Tendsto (fun n => ψ (pb.basis.equivFun (SK n))) atTop
      (𝓝 (ψ (pb.basis.equivFun ⟨expΩ α, he⟩))) := by
    simp only [hψz, hSK]
    exact (hasSum_expΩ α).tendsto_sum_nat
  have hlim2 : Tendsto (fun n => pb.basis.equivFun (SK n)) atTop
      (𝓝 (pb.basis.equivFun ⟨expΩ α, he⟩)) :=
    hemb.isInducing.tendsto_nhds_iff.mpr hlim1
  have hpart : ∀ n, G (pb.basis.equivFun (SK n)) = ∑ h ∈ Finset.range n, T h := fun n => by
    rw [← hG]
    simp only [SK, T, map_sum]
    push_cast
    rfl
  have hlim3 : Tendsto (fun n => ∑ h ∈ Finset.range n, T h) atTop
      (𝓝 ((PowerSeries.coeff s (Φ ⟨expΩ α, he⟩) : K) : Ω F)) := by
    rw [hG]
    have := (hGcont.tendsto _).comp hlim2
    simpa only [Function.comp_def, hpart] using this
  -- the second limit
  have hhyp : HasSum (hypTerm α s) (hypExpΩ α s) :=
    (hasSum_hypTerm α one_ne_zero (le_refl s)).summable.hasSum
  set R := ∑ h ∈ Finset.range (s + 1), (T h - hypTerm α s h)
  have hRn : ∀ n ≥ s + 1, ∑ h ∈ Finset.range n, (T h - hypTerm α s h) = R := by
    intro n hn
    rw [← Finset.sum_range_add_sum_Ico _ hn, add_eq_left]
    refine Finset.sum_eq_zero fun h hh => ?_
    have hh' := (Finset.mem_Ico.mp hh).1
    have : s < q F ^ h := lt_of_lt_of_le (by omega) (Nat.lt_pow_self Fintype.one_lt_card).le
    rw [hTbig h this, sub_self]
  have hlim4 : Tendsto (fun n => ∑ h ∈ Finset.range n, T h) atTop
      (𝓝 (hypExpΩ α s + R)) := by
    have e2 : Tendsto (fun n => ∑ h ∈ Finset.range n, (T h - hypTerm α s h)) atTop (𝓝 R) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨s + 1, fun n hn => (hRn n hn).symm⟩)
    refine (hhyp.tendsto_sum_nat.add e2).congr fun n => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ => by ring
  have heq := tendsto_nhds_unique hlim3 hlim4
  rw [heq, add_sub_cancel_left]
  exact mem_algebraicClosure_iff.mp (sum_mem fun h _ => hTalg h)

end

end Carlitz
