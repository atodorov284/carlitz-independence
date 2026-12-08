module

public import CarlitzIndependence.Algebraic.NormBound
public import Mathlib.FieldTheory.Extension
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.FieldTheory.Minpoly.IsConjRoot

@[expose] public section

/-! # Conjugates are images under embeddings

For `x: Ω` algebraic over `k`, a root `ρ` of `minpoly k x` in `Ω` is the image of `x` under a
`k`-embedding.  We prove:

* the forward direction for `Ω` itself (`mem_aroots_of_algHom`);
* the complete equivalence over the algebraic closure `k̄ = AlgebraicClosure (k F)`
  (`mem_aroots_iff_kbar`), which is the form used by the algebraic track;
* the reverse direction over `Ω` when `x` and `ρ` have the same minimal polynomial over `K_∞`
  (`mem_aroots_iff_of_minpoly_KInf_eq`), using that `Ω` is a normal extension of `K_∞`.

The unrestricted reverse direction over `Ω` is proved in
`ConjugatesOmega.mem_aroots_iff_algHom`, which extends the embedding through the
transcendence basis of `Ω / k̄`.

The second part proves that every `k`-embedding of `Ω` fixes `θ` and the image of `A`, and
commutes with the structure map from `k`.
-/

namespace Carlitz

open Polynomial IntermediateField

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

open scoped Carlitz

attribute [local instance] kInfNormedField ΩnormedField

/-- `Ω` is a normal extension of `K_∞`: it is algebraic and algebraically closed. -/
local instance normalΩKInf : Normal (KInf F) (Ω F) := by
  refine normal_iff.mpr fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩

/-- The algebraic closure `k̄` is algebraically closed and algebraic over `k`. -/
local instance kbarAlgClosed : IsAlgClosed (kbar F) :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure (k F)))

/-- The algebraic closure `k̄` is a normal extension of `k`. -/
local instance normalKbar : Normal (k F) (kbar F) := by
  refine normal_iff.mpr fun x => ⟨?_, IsAlgClosed.splits _⟩
  exact (Algebra.IsAlgebraic.isAlgebraic x).isIntegral

omit [Fintype F] in
/-- `k → K_∞` is injective. -/
theorem kToKInf_injective : Function.Injective (algebraMap (k F) (KInf F)) := by
  intro a b hab
  exact (algebraMap (k F) (Ω F)).injective (by
    simpa [IsScalarTower.algebraMap_eq] using
      congrArg (algebraMap (KInf F) (Ω F)) hab)

omit [Fintype F] in
/-- **A1b (forward).**  The image of an algebraic element under a `k`-embedding is a conjugate. -/
theorem mem_aroots_of_algHom {x ρ : Ω F} (hx : IsAlgebraic (k F) x)
    (σ : Ω F →ₐ[k F] Ω F) (hσ : σ x = ρ) :
    ρ ∈ (minpoly (k F) x).aroots (Ω F) := by
  subst hσ
  refine mem_aroots.mpr ⟨minpoly.ne_zero hx.isIntegral, ?_⟩
  rw [show aeval (σ x) (minpoly (k F) x) =
      σ (aeval x (minpoly (k F) x)) from
    congrArg (fun f => f (minpoly (k F) x)) (Polynomial.aeval_algHom σ x),
    minpoly.aeval, map_zero]

omit [Fintype F] in
/-- **A1b over `k̄`.**  Conjugates over `k` are exactly the images under `k`-automorphisms of the
algebraic closure. -/
theorem mem_aroots_iff_kbar {x : kbar F} (hx : IsAlgebraic (k F) x) (ρ : kbar F) :
    ρ ∈ (minpoly (k F) x).aroots (kbar F) ↔
      ∃ σ : kbar F ≃ₐ[k F] kbar F, σ x = ρ := by
  constructor
  · intro hρ
    have hroot : aeval ρ (minpoly (k F) x) = 0 := (mem_aroots.mp hρ).2
    have hconj : IsConjRoot (k F) x ρ :=
      (isConjRoot_iff_aeval_eq_zero hx.isIntegral).mpr hroot
    obtain ⟨σ, hσ⟩ := hconj.symm.exists_algEquiv
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, rfl⟩
    have hint : IsIntegral (k F) x := hx.isIntegral
    refine mem_aroots.mpr ⟨minpoly.ne_zero hint, ?_⟩
    rw [show aeval (σ x) (minpoly (k F) x) =
        σ (aeval x (minpoly (k F) x)) from
      congrArg (fun f => f (minpoly (k F) x)) (Polynomial.aeval_algHom σ.toAlgHom x),
      minpoly.aeval, map_zero]

omit [Fintype F] in
/-- **A1b (reverse, `K_∞`-conjugate case).**  If `x` and `ρ` have the same minimal polynomial
over `K_∞`, then `Ω` has a `K_∞`-automorphism carrying `x` to `ρ`.  This uses normality of
`Ω / K_∞`. -/
theorem exists_algEquiv_of_minpoly_KInf_eq {x ρ : Ω F}
    (h : minpoly (KInf F) x = minpoly (KInf F) ρ) :
    ∃ σ : Ω F ≃ₐ[KInf F] Ω F, σ x = ρ := by
  have hconj : IsConjRoot (KInf F) x ρ := isConjRoot_def.mpr h
  exact hconj.symm.exists_algEquiv

omit [Fintype F] in
/-- **A1b (reverse, `K_∞`-conjugate case), restricted to `k`.** -/
theorem exists_algHom_of_minpoly_KInf_eq {x ρ : Ω F}
    (h : minpoly (KInf F) x = minpoly (KInf F) ρ) :
    ∃ σ : Ω F →ₐ[k F] Ω F, σ x = ρ := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_of_minpoly_KInf_eq h
  exact ⟨(σ.restrictScalars (k F)).toAlgHom, hσ⟩

omit [Fintype F] in
/-- **A1b.**  Equivalence between being a conjugate over `k` and being the image of `x` under a
`k`-embedding of `Ω`, when the `K_∞`-minimal polynomials agree. -/
theorem mem_aroots_iff_of_minpoly_KInf_eq {x ρ : Ω F} (hx : IsAlgebraic (k F) x)
    (h : minpoly (KInf F) x = minpoly (KInf F) ρ) :
    ρ ∈ (minpoly (k F) x).aroots (Ω F) ↔
      ∃ σ : Ω F →ₐ[k F] Ω F, σ x = ρ := by
  constructor
  · intro hρ
    exact exists_algHom_of_minpoly_KInf_eq h
  · rintro ⟨σ, hσ⟩
    exact mem_aroots_of_algHom hx σ hσ

/-! ### Embeddings fix `k`, `θ` and the image of `A` -/

omit [Fintype F] in
/-- **A1b.**  Every `k`-embedding fixes `θ` (the generator `RatFunc.X` of `k`). -/
theorem algHom_theta (σ : Ω F →ₐ[k F] Ω F) :
    σ (kToΩ F (RatFunc.X : k F)) = kToΩ F (RatFunc.X : k F) := by
  change σ (algebraMap (k F) (Ω F) (RatFunc.X : k F)) =
    algebraMap (k F) (Ω F) (RatFunc.X : k F)
  exact σ.commutes _

omit [Fintype F] in
/-- **A1b.**  Every `k`-embedding fixes the image of `A`. -/
theorem algHomΩ_algebraMap_A (σ : Ω F →ₐ[k F] Ω F) (a : A F) :
    σ (kToΩ F (algebraMap (A F) (k F) a)) = kToΩ F (algebraMap (A F) (k F) a) := by
  change σ (algebraMap (k F) (Ω F) (algebraMap (A F) (k F) a)) =
    algebraMap (k F) (Ω F) (algebraMap (A F) (k F) a)
  exact σ.commutes _

omit [Fintype F] in
/-- **A1b.**  `k`-embeddings commute with the structure map from `k`. -/
theorem algHom_commutes (σ : Ω F →ₐ[k F] Ω F) (c : k F) :
    σ (algebraMap (k F) (Ω F) c) = algebraMap (k F) (Ω F) c :=
  σ.commutes c

end

end Carlitz
