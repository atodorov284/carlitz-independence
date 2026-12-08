module

public import CarlitzIndependence.Algebraic.R67Total
public import CarlitzIndependence.Algebraic.AlgCorollary15
public import CarlitzIndependence.Algebraic.AlgShift
public import Mathlib.Algebra.Polynomial.Identities

@[expose] public section

/-! # Rem 6.7 (5) · Uniqueness of the extension and Theorem 5 with total derivatives

* `hasseExt_unique`: a ring hom `K_∞(α) → K_∞(α)⟦t⟧` extending the Hasse series of `K_∞` with
  `Φ(α) ≡ α (mod t)` is unique (`α` is a simple root of its minimal polynomial over `K_∞`, and
  a root of `g^{Φ}` lifting a simple root is unique, by the Taylor expansion `binomExpansion`).
  So the total hyperderivatives `totalHypExp α s = coeff_s Φ(e_C(α))` are canonical.
* `totalHypExp_sub_isAlgebraic`: `∂^{[s]} e_C(α) - e_C^{[s]}(α)` is algebraic over `k`.
* `algebraicIndependent_totalHypExp_H`: Theorem 5 with the total hyperderivatives at
  separable, `k`-linearly independent arguments.
-/

namespace Carlitz

open Polynomial IntermediateField Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ

omit [Fintype F] in


omit [Fintype F] in
/-- **Uniqueness of the extension of the Hasse series to `K_∞(α)`.** -/
theorem hasseExt_unique {α : Ω F} (hsep : (minpoly (k F) α).Separable)
    (Φ₁ Φ₂ : (KInf F)⟮α⟯ →+* PowerSeries (KInf F)⟮α⟯)
    (h₁ : ∀ c, Φ₁ (algebraMap (KInf F) (KInf F)⟮α⟯ c) =
      PowerSeries.map (algebraMap (KInf F) (KInf F)⟮α⟯) (hasseSeries c))
    (h₂ : ∀ c, Φ₂ (algebraMap (KInf F) (KInf F)⟮α⟯ c) =
      PowerSeries.map (algebraMap (KInf F) (KInf F)⟮α⟯) (hasseSeries c))
    (hc₁ : PowerSeries.constantCoeff (Φ₁ (AdjoinSimple.gen (KInf F) α)) = AdjoinSimple.gen (KInf F) α)
    (hc₂ : PowerSeries.constantCoeff (Φ₂ (AdjoinSimple.gen (KInf F) α)) = AdjoinSimple.gen (KInf F) α) :
    Φ₁ = Φ₂ := by
  classical
  have hfint : IsIntegral (k F) α := by
    by_contra h
    have : minpoly (k F) α = 0 := minpoly.eq_zero h
    rw [this] at hsep
    exact not_separable_zero hsep
  have hαK : IsIntegral (KInf F) α := hfint.tower_top
  set g := minpoly (KInf F) α
  -- `g` is separable
  set f' : Polynomial (KInf F) := (minpoly (k F) α).map (kToKInf F).toRingHom
  have hf'α : aeval α f' = 0 := by
    show aeval α ((minpoly (k F) α).map (algebraMap (k F) (KInf F))) = 0
    rw [aeval_map_algebraMap]
    exact minpoly.aeval (k F) α
  have hgsep : g.Separable := (hsep.map).of_dvd (minpoly.dvd (KInf F) α hf'α)
  set Φ' : KInf F →+* PowerSeries (KInf F)⟮α⟯ := (PowerSeries.map (algebraMap (KInf F) (KInf F)⟮α⟯)).comp hasseSeries
  have hΦ'cc : (PowerSeries.constantCoeff).comp Φ' = algebraMap (KInf F) (KInf F)⟮α⟯ := by
    ext c
    simp only [Φ', RingHom.comp_apply]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_hasseSeries,
      hasseTheta_zero]
  have hgen : aeval (AdjoinSimple.gen (KInf F) α) g = 0 := aeval_gen_minpoly (KInf F) α
  -- both images of `α` are roots of `g^{Φ'}`
  have hroot : ∀ Φ : (KInf F)⟮α⟯ →+* PowerSeries (KInf F)⟮α⟯, (∀ c, Φ (algebraMap (KInf F) (KInf F)⟮α⟯ c) = Φ' c) →
      (g.map Φ').eval (Φ (AdjoinSimple.gen (KInf F) α)) = 0 := by
    intro Φ hΦ
    have hcomp : Φ.comp (algebraMap (KInf F) (KInf F)⟮α⟯) = Φ' := RingHom.ext hΦ
    have := congrArg Φ hgen
    rw [map_zero, aeval_def, hom_eval₂, hcomp] at this
    rw [eval_map]
    exact this
  set y₁ := Φ₁ (AdjoinSimple.gen (KInf F) α)
  set y₂ := Φ₂ (AdjoinSimple.gen (KInf F) α)
  have hy₁ := hroot Φ₁ h₁
  have hy₂ := hroot Φ₂ h₂
  -- uniqueness of the lift of a simple root
  have hy : y₁ = y₂ := by
    set G := g.map Φ'
    set d := y₂ - y₁
    obtain ⟨kk, hkk⟩ := binomExpansion G y₁ d
    rw [show y₁ + d = y₂ by simp [d], hy₂, hy₁, zero_add] at hkk
    have hfac : d * (G.derivative.eval y₁ + kk * d) = 0 := by linear_combination -hkk
    have hcd : PowerSeries.constantCoeff d = 0 := by simp [d, hc₁, hc₂]
    have hne : G.derivative.eval y₁ + kk * d ≠ 0 := by
      intro h0
      have := congrArg PowerSeries.constantCoeff h0
      rw [map_add, map_mul, hcd, mul_zero, add_zero, map_zero, derivative_map,
        constantCoeff_eval_map Φ' _ hΦ'cc, hc₁] at this
      exact hgsep.aeval_derivative_ne_zero hgen this
    have hd : d = 0 := (mul_eq_zero.mp hfac).resolve_right hne
    exact (sub_eq_zero.mp hd).symm
  -- the extension is determined by `Φ(α)`
  let e := adjoinRootEquivAdjoin (KInf F) hαK
  have hext : Φ₁.comp (e : AdjoinRoot g →+* (KInf F)⟮α⟯) = Φ₂.comp (e : AdjoinRoot g →+* (KInf F)⟮α⟯) := by
    refine Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_)
    · show Φ₁ (e (AdjoinRoot.of g a)) = Φ₂ (e (AdjoinRoot.of g a))
      rw [show AdjoinRoot.of g a = algebraMap (KInf F) (AdjoinRoot g) a from rfl,
        AlgEquiv.commutes, h₁, h₂]
    · show Φ₁ (e (AdjoinRoot.root g)) = Φ₂ (e (AdjoinRoot.root g))
      rw [adjoinRootEquivAdjoin_apply_root]
      exact hy
  ext1 z
  have := congrArg (fun φ => φ (e.symm z)) hext
  simpa using this

/-- The canonical total hyperderivatives `∂^{[s]} e_C(α)` at separable `α`. -/
def totalHypExp {α : Ω F} (hsep : (minpoly (k F) α).Separable) (s : ℕ) : Ω F :=
  (((PowerSeries.coeff s ((remark67 hsep).choose
    ⟨expΩ α, (remark67 hsep).choose_spec.choose⟩)) : (KInf F)⟮α⟯) : Ω F)

/-- **Corollary 9**: `∂^{[s]} e_C(α) - e_C^{[s]}(α)` is algebraic over `k`. -/
theorem totalHypExp_sub_isAlgebraic {α : Ω F} (hsep : (minpoly (k F) α).Separable) (s : ℕ) :
    IsAlgebraic (k F) (totalHypExp hsep s - hypExpΩ α s) :=
  (remark67 hsep).choose_spec.choose_spec.2.2 s

/-- The total hyperderivatives do not depend on the choice of the extension. -/
theorem totalHypExp_eq {α : Ω F} (hsep : (minpoly (k F) α).Separable)
    (Φ : (KInf F)⟮α⟯ →+* PowerSeries (KInf F)⟮α⟯)
    (hΦ : ∀ c, Φ (algebraMap (KInf F) (KInf F)⟮α⟯ c) =
      PowerSeries.map (algebraMap (KInf F) (KInf F)⟮α⟯) (hasseSeries c))
    (hc : PowerSeries.constantCoeff (Φ (AdjoinSimple.gen (KInf F) α)) = AdjoinSimple.gen (KInf F) α)
    (he : expΩ α ∈ (KInf F)⟮α⟯) (s : ℕ) :
    totalHypExp hsep s = ((PowerSeries.coeff s (Φ ⟨expΩ α, he⟩) : (KInf F)⟮α⟯) : Ω F) := by
  have hspec := (remark67 hsep).choose_spec.choose_spec
  rw [totalHypExp, hasseExt_unique hsep _ Φ hspec.1 hΦ hspec.2.1 hc]

/-- **Theorem 5 with total hyperderivatives** (Corollary 9): for `α_i` separable over `k`
and linearly independent over `k`, `π̃` (via `H`) and the `∂^{[s]} e_C(α_i)`, `s ≤ N`, are
algebraically independent over `k`. -/
theorem algebraicIndependent_totalHypExp_H {t : ℕ} (α : Fin t → Ω F)
    (hsep : ∀ i, (minpoly (k F) (α i)).Separable) (hind : LinearIndependent (k F) α) (N : ℕ) :
    AlgebraicIndependent (k F) (fun o : Option (Fin t × Fin (N + 1)) =>
      o.elim (AlgKernelRel.ιK (H (F := F))) (fun x => totalHypExp (hsep x.1) x.2)) := by
  classical
  have hint : ∀ i, IsIntegral (k F) (α i) := fun i => by
    by_contra h
    have h0 : minpoly (k F) (α i) = 0 := minpoly.eq_zero h
    have := hsep i
    rw [h0] at this
    exact not_separable_zero this
  have h0 := algebraicIndependent_hypExpΩ_H α hint hind N
  let c : Option (Fin t × Fin (N + 1)) → Ω F := fun o =>
    o.elim 0 (fun x => totalHypExp (hsep x.1) x.2 - hypExpΩ (α x.1) x.2)
  have hc : ∀ o, IsAlgebraic (k F) (c o) := by
    rintro (_ | x)
    · exact isAlgebraic_zero
    · exact totalHypExp_sub_isAlgebraic (hsep x.1) x.2
  have h1 := algebraicIndependent_add_of_isAlgebraic h0 hc
  convert h1 using 1
  funext o
  rcases o with _ | x
  · simp [c]
  · simp [c]

end

end Carlitz
