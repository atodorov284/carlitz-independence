module

public import CarlitzIndependence.Algebraic.Conjugates
public import CarlitzIndependence.Algebraic.A11Corollary61
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

@[expose] public section

/-! # Conjugates over `Ω` are images under `k`-embeddings of `Ω`

`mem_aroots_iff_algHom`: for `x ∈ Ω` algebraic over `k`, the roots of `minpoly k x` in `Ω` are
exactly the `σ x`, `σ: Ω →ₐ[k] Ω`. This closes the gap recorded in `Conjugates.lean`.

Proof of the reverse direction: in `k̄ ⊆ Ω` (normal over `k`) there is `τ ∈ Gal(k̄/k)` with
`τ x = ρ`. Choose a transcendence basis `v` of `Ω` over `k̄`; on `k̄(v) ≅ Frac k̄[v]` the map
`P(v) ↦ P^τ(v)` is a `k`-embedding into `Ω` (`IsFractionRing.lift`, `reprField`), and `Ω` is
algebraic over `k̄(v)`, so it extends to `Ω` (`IsAlgClosed.surjective_domRestrict_of_isAlgebraic`).
-/

namespace Carlitz

open Polynomial IntermediateField

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- **The reverse direction**: every root of `minpoly k x` in `Ω` is `σ x` for a `k`-embedding
`σ: Ω → Ω`. -/
theorem exists_algHom_of_mem_aroots {x ρ : Ω F} (hx : IsAlgebraic (k F) x)
    (hρ : ρ ∈ (minpoly (k F) x).aroots (Ω F)) : ∃ σ : Ω F →ₐ[k F] Ω F, σ x = ρ := by
  classical
  have hraeval : aeval ρ (minpoly (k F) x) = 0 := (mem_aroots.mp hρ).2
  have hρalg : IsAlgebraic (k F) ρ := ⟨minpoly (k F) x, minpoly.ne_zero hx.isIntegral, hraeval⟩
  let x' : (kbarΩ F) := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  let ρ' : (kbarΩ F) := ⟨ρ, mem_algebraicClosure_iff.mpr hρalg⟩
  have hmin : minpoly (k F) x' = minpoly (k F) x :=
    (minpoly.algHom_eq (kbarΩ F).val Subtype.val_injective x').symm
  have hx'int : IsIntegral (k F) x' := (Algebra.IsAlgebraic.isAlgebraic x').isIntegral
  have hconj : IsConjRoot (k F) x' ρ' := by
    refine isConjRoot_of_aeval_eq_zero hx'int ?_
    apply Subtype.val_injective
    rw [hmin]
    show (kbarΩ F).val (aeval ρ' _) = (kbarΩ F).val 0
    rw [← aeval_algHom_apply, map_zero]
    exact hraeval
  have : IsAlgClosed (kbarΩ F) := IsAlgClosure.isAlgClosed (k F)
  have : Normal (k F) (kbarΩ F) := normal_iff.mpr fun y =>
    ⟨(Algebra.IsAlgebraic.isAlgebraic y).isIntegral, IsAlgClosed.splits _⟩
  obtain ⟨τ, hτ⟩ := hconj.symm.exists_algEquiv
  -- a transcendence basis of `Ω` over `k̄`
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (kbarΩ F) (Ω F)
  set v : s → Ω F := Subtype.val
  set L := IntermediateField.adjoin (kbarΩ F) (Set.range v)
  -- the embedding of `k̄(v)`
  let g : MvPolynomial s (kbarΩ F) →+* Ω F :=
    (MvPolynomial.aeval v).toRingHom.comp (MvPolynomial.map (τ : (kbarΩ F) →+* (kbarΩ F)))
  have hg : Function.Injective g :=
    (algebraicIndependent_iff_injective_aeval.mp hs.1).comp
      (MvPolynomial.map_injective _ τ.injective)
  let G : FractionRing (MvPolynomial s (kbarΩ F)) →+* Ω F := IsFractionRing.lift hg
  let f : L →+* Ω F := G.comp (hs.1.reprField : L →ₐ[(kbarΩ F)] _).toRingHom
  have hfK : ∀ a : (kbarΩ F), f (algebraMap (kbarΩ F) L a) = (τ a : Ω F) := by
    intro a
    have h1 : (hs.1.reprField : L →ₐ[(kbarΩ F)] _) (algebraMap (kbarΩ F) L a) =
        algebraMap (MvPolynomial s (kbarΩ F)) (FractionRing (MvPolynomial s (kbarΩ F))) (MvPolynomial.C a) := by
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply (kbarΩ F) (MvPolynomial s (kbarΩ F))]
      rfl
    simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, G,
      IsFractionRing.lift_algebraMap, g, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.aeval_C]
    rfl
  let f' : L →ₐ[k F] Ω F :=
    { f with
      commutes' := fun c => by
        have h := hfK (algebraMap (k F) (kbarΩ F) c)
        rw [AlgEquiv.commutes] at h
        rw [IsScalarTower.algebraMap_apply (k F) (kbarΩ F) L]
        exact h }
  have : IsScalarTower (k F) L (Ω F) := IsScalarTower.of_algebraMap_eq fun c => rfl
  have halgL : Algebra.IsAlgebraic L (Ω F) := by
    constructor
    intro a
    refine isAlgebraic_of_subalgebra_le (F := F) (Algebra.adjoin (kbarΩ F) (Set.range v)) L
      (fun y hy => ?_) (hs.isAlgebraic.isAlgebraic a)
    exact IntermediateField.algebra_adjoin_le_adjoin (kbarΩ F) (Set.range v) hy
  obtain ⟨σ, hσ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := k F) (L := L)
    (M := Ω F) (E := Ω F) f'
  refine ⟨σ, ?_⟩
  have hxL : x ∈ L := (algebraMap (kbarΩ F) L x').2
  have h1 := congrArg (fun φ : L →ₐ[k F] Ω F => φ ⟨x, hxL⟩) hσ
  simp only at h1
  have h2 : f' ⟨x, hxL⟩ = (τ x' : Ω F) := hfK x'
  rw [hτ] at h2
  exact h1.trans h2

/-- **A1b over `Ω`**: the roots of `minpoly k x` in `Ω` are exactly the images of `x` under
`k`-embeddings `Ω → Ω`. -/
theorem mem_aroots_iff_algHom {x ρ : Ω F} (hx : IsAlgebraic (k F) x) :
    ρ ∈ (minpoly (k F) x).aroots (Ω F) ↔ ∃ σ : Ω F →ₐ[k F] Ω F, σ x = ρ :=
  ⟨exists_algHom_of_mem_aroots hx, fun ⟨σ, hσ⟩ => mem_aroots_of_algHom hx σ hσ⟩

end

end Carlitz
