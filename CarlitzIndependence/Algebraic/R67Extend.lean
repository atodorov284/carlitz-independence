module

public import CarlitzIndependence.Algebraic.R67HasseK
public import CarlitzIndependence.Hyper.Exponential
public import CarlitzIndependence.Algebraic.Ambient
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

/-! # Rem 6.7 (2) · The Hasse series on `K_∞(α)` for separable `α`

For `α ∈ Ω` separable over `k`, the Hasse–Schmidt series `hasseSeries` of `∂_θ` on `K_∞` extends
to a ring hom `Φ: K_∞(α) → K_∞(α)⟦t⟧` (`exists_hasseExt`). The image `y = Φ(α)` is the Hensel root
of `f^{Φ}` (`f = minpoly_k α`) lifting `α`; it is constructed in `k(α)⟦t⟧` (Hensel's lemma for the
`t`-adically complete ring, `exists_hensel_root`), so its coefficients are algebraic over `k`.
Over `K_∞` the minimal polynomial `g` of `α` divides `f`, and the cofactor is a unit at `y` because
`α` is a simple root of `f`; hence `g^{Φ}(y) = 0` and `Φ` is `AdjoinRoot.lift`.
-/

namespace Carlitz

open Polynomial IntermediateField

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField

omit [Fintype F] in
theorem constantCoeff_eval_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* PowerSeries S)
    (ψ : R →+* S) (hφ : (PowerSeries.constantCoeff).comp φ = ψ) (p : Polynomial R)
    (y : PowerSeries S) :
    PowerSeries.constantCoeff ((p.map φ).eval y) = p.eval₂ ψ (PowerSeries.constantCoeff y) := by
  rw [eval_map, hom_eval₂, hφ]

omit [Fintype F] in
theorem isUnit_of_constantCoeff {S : Type*} [Field S] {x : PowerSeries S}
    (hx : PowerSeries.constantCoeff x ≠ 0) : IsUnit x :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hx)

omit [Fintype F] in
/-- **Hensel's lemma in `k(α)⟦t⟧`.** -/
theorem exists_hensel_root {α : Ω F} (hsep : (minpoly (k F) α).Separable) :
    ∃ y : PowerSeries (k F)⟮α⟯, PowerSeries.constantCoeff y = AdjoinSimple.gen (k F) α ∧
      ((minpoly (k F) α).map ((PowerSeries.map (algebraMap (k F) (k F)⟮α⟯)).comp hasseK)).IsRoot y := by
  classical
  set L0 := (k F)⟮α⟯
  set φ0 : k F →+* PowerSeries L0 := (PowerSeries.map (algebraMap (k F) L0)).comp hasseK
  have hφ0 : (PowerSeries.constantCoeff).comp φ0 = algebraMap (k F) L0 := by
    ext c
    simp only [φ0, RingHom.comp_apply]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_hasseK]
  set f := minpoly (k F) α
  have hfint : IsIntegral (k F) α := by
    by_contra h
    have : f = 0 := minpoly.eq_zero h
    rw [this] at hsep
    exact not_separable_zero hsep
  set gen := AdjoinSimple.gen (k F) α
  have hfgen : aeval gen f = 0 := aeval_gen_minpoly (k F) α
  set P := f.map φ0
  have hmon : P.Monic := (minpoly.monic hfint).map _
  set a₀ : PowerSeries L0 := PowerSeries.C gen
  have hcc : PowerSeries.constantCoeff a₀ = gen := PowerSeries.constantCoeff_C _
  have h1 : P.eval a₀ ∈ Ideal.span {(PowerSeries.X : PowerSeries L0)} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, constantCoeff_eval_map φ0 _ hφ0, hcc]
    exact hfgen
  have h2 : IsUnit (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries L0)})
      (P.derivative.eval a₀)) := by
    refine IsUnit.map _ (isUnit_of_constantCoeff ?_)
    rw [derivative_map, constantCoeff_eval_map φ0 _ hφ0, hcc]
    exact hsep.aeval_derivative_ne_zero hfgen
  obtain ⟨y, hy, hya⟩ := HenselianRing.is_henselian P hmon a₀ h1 h2
  refine ⟨y, ?_, hy⟩
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, hcc, sub_eq_zero] at hya
  exact hya

omit [Fintype F] in
theorem constantCoeff_comp_hasseSeries :
    (PowerSeries.constantCoeff).comp (hasseSeries (F := F)) = RingHom.id (KInf F) := by
  ext x
  simp only [RingHom.comp_apply, RingHom.id_apply]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hasseSeries, hasseTheta_zero]

omit [Fintype F] in
/-- **The extension of `hasseSeries` to `K_∞(α)`** for `α` separable over `k`, with
`Φ(α) = y` a power series whose coefficients are algebraic over `k` and whose constant term is
`α`. -/
theorem exists_hasseExt {α : Ω F} (hsep : (minpoly (k F) α).Separable) :
    ∃ (Φ : (KInf F)⟮α⟯ →+* PowerSeries (KInf F)⟮α⟯) (y : PowerSeries (KInf F)⟮α⟯),
      (∀ c, Φ (algebraMap (KInf F) (KInf F)⟮α⟯ c) =
        PowerSeries.map (algebraMap (KInf F) (KInf F)⟮α⟯) (hasseSeries c)) ∧
      Φ (AdjoinSimple.gen (KInf F) α) = y ∧
      PowerSeries.constantCoeff y = AdjoinSimple.gen (KInf F) α ∧
      ∀ n j, IsAlgebraic (k F) ((PowerSeries.coeff j (y ^ n) : (KInf F)⟮α⟯) : Ω F) := by
  classical
  set L0 := (k F)⟮α⟯
  set K := (KInf F)⟮α⟯
  obtain ⟨y0, hy0c, hy0⟩ := exists_hensel_root hsep
  set f := minpoly (k F) α
  have hfint : IsIntegral (k F) α := by
    by_contra h
    have : f = 0 := minpoly.eq_zero h
    rw [this] at hsep
    exact not_separable_zero hsep
  -- `k(α) ⊆ K_∞(α)`
  have hL0K : ∀ z ∈ L0, z ∈ K := by
    intro z hz
    have hle : L0 ≤ K.restrictScalars (k F) :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (IntermediateField.mem_adjoin_simple_self (KInf F) α))
    exact hle hz
  let ι0 : L0 →+* K :=
    { toFun := fun z => ⟨z, hL0K _ z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  set y : PowerSeries K := PowerSeries.map ι0 y0
  set Φ' : KInf F →+* PowerSeries K := (PowerSeries.map (algebraMap (KInf F) K)).comp hasseSeries
  have hΦ'cc : (PowerSeries.constantCoeff).comp Φ' = algebraMap (KInf F) K := by
    ext c
    simp only [Φ', RingHom.comp_apply]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_hasseSeries,
      hasseTheta_zero]
  -- compatibility on `k`
  set φ0 : k F →+* PowerSeries L0 := (PowerSeries.map (algebraMap (k F) L0)).comp hasseK
  have hcompat : Φ'.comp (kToKInf F).toRingHom = (PowerSeries.map ι0).comp φ0 := by
    ext c : 1
    refine PowerSeries.ext fun n => ?_
    simp only [Φ', φ0, RingHom.comp_apply, PowerSeries.coeff_map]
    have h := congrArg (PowerSeries.coeff n) (map_hasseK (F := F) c)
    rw [PowerSeries.coeff_map] at h
    rw [show (kToKInf F).toRingHom c = fractionMap (F := F) c from rfl, ← h]
    rfl
  -- the root over `K_∞`
  set g := minpoly (KInf F) α
  set f' : Polynomial (KInf F) := f.map (kToKInf F).toRingHom
  have hf'α : aeval α f' = 0 := by
    show aeval α (f.map (algebraMap (k F) (KInf F))) = 0
    rw [aeval_map_algebraMap]
    exact minpoly.aeval (k F) α
  have hgf : g ∣ f' := minpoly.dvd (KInf F) α hf'α
  obtain ⟨h, hfh⟩ := hgf
  have hf'sep : f'.Separable := hsep.map
  have hgα : aeval α g = 0 := minpoly.aeval (KInf F) α
  have hhα : aeval α h ≠ 0 := by
    intro h0
    have hd := hf'sep.aeval_derivative_ne_zero hf'α
    rw [hfh, derivative_mul, map_add, map_mul, map_mul, hgα, h0, mul_zero, zero_mul,
      add_zero] at hd
    exact hd rfl
  have hfy : (f'.map Φ').eval y = 0 := by
    rw [Polynomial.map_map, hcompat, ← Polynomial.map_map, eval_map, eval₂_at_apply]
    have : (f.map φ0).eval y0 = 0 := hy0
    rw [this, map_zero]
  have hccy : PowerSeries.constantCoeff y = AdjoinSimple.gen (KInf F) α := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hy0c]
    rfl
  have hhy : IsUnit ((h.map Φ').eval y) := by
    refine isUnit_of_constantCoeff ?_
    rw [constantCoeff_eval_map Φ' _ hΦ'cc, hccy]
    intro h0
    apply hhα
    have := congrArg K.val h0
    rw [map_zero] at this
    rw [← this]
    show _ = K.val (aeval (AdjoinSimple.gen (KInf F) α) h)
    rw [← aeval_algHom_apply]
    rfl
  have hroot : g.eval₂ Φ' y = 0 := by
    rw [← eval_map]
    rw [hfh, Polynomial.map_mul, eval_mul] at hfy
    exact (mul_eq_zero.mp hfy).resolve_right hhy.ne_zero
  have hαK : IsIntegral (KInf F) α := hfint.tower_top
  let e := adjoinRootEquivAdjoin (KInf F) hαK
  refine ⟨(AdjoinRoot.lift Φ' y hroot).comp e.symm.toRingHom, y, fun c => ?_, ?_, hccy, fun n j => ?_⟩
  · show AdjoinRoot.lift Φ' y hroot (e.symm (algebraMap (KInf F) K c)) = _
    rw [AlgEquiv.commutes]
    exact AdjoinRoot.lift_of _
  · show AdjoinRoot.lift Φ' y hroot (e.symm (AdjoinSimple.gen (KInf F) α)) = _
    rw [(AlgEquiv.symm_apply_eq e).mpr (adjoinRootEquivAdjoin_apply_root (KInf F) hαK).symm]
    exact AdjoinRoot.lift_root _
  · have hfd : FiniteDimensional (k F) L0 := IntermediateField.adjoin.finiteDimensional hfint
    rw [← map_pow, PowerSeries.coeff_map]
    exact (Algebra.IsAlgebraic.isAlgebraic (PowerSeries.coeff j (y0 ^ n))).algHom L0.val

end

end Carlitz
