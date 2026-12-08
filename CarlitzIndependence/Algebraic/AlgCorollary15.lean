module

public import CarlitzIndependence.Algebraic.AlgCorollary15Prep

@[expose] public section

/-! # Theorem 5 at algebraic arguments

For `α_1, …, α_t ∈ Ω` algebraic over `k` and linearly independent over `k`, and every `N ≥ 0`,
the normalized period `H` (equivalently `π̃`) and the coefficient hyperderivatives
`e_C^{[s]}(α_i)`, `1 ≤ i ≤ t`, `0 ≤ s ≤ N` (`hypExpΩ`), are algebraically independent over `k`
(`algebraicIndependent_hypExpΩ_H`); that is, (1.10):
`trdeg_k k(π̃, e_C^{[s]}(α_i)) = 1 + t(N + 1)`.

Proof: with `0 ≠ a ∈ A` making the `aα_i` integral, Lemma 6.5 (`hypExpΩ_eq`) writes
`e_C^{[s]}(α_i) = S_{aα_i}(R_s/a(T)) + c_{i,s}` with `c_{i,s}` algebraic over `k`; condition (2)
for the family `S_{aα_i}(R_s/a(T))` follows from Lemmas 6.2 and 6.6 (`cond2Ω_hyper`); Theorem 1
and Theorem 2 at algebraic arguments give independence together with `H`; the algebraic
shifts `c_{i,s}` preserve it (`algebraicIndependent_add_of_isAlgebraic`).
-/

namespace Carlitz

open Polynomial Filter

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

theorem eval_hyperDen_aT_ne_zero {a : A F} (ha : a ≠ 0) (N : ℕ) :
    ∀ h ≥ N + 1, (hyperDen (F := F) N * aT a).eval (Tpow F h) ≠ 0 := by
  intro h hh
  rw [eval_mul, eval_aT_Tpow]
  refine mul_ne_zero ?_ (pow_ne_zero _ ha)
  have h0 : twist (F := F) 0 (hyperDen N) = hyperDen N := by
    ext j : 2
    simp [twist, polyFrobenius_apply]
  have := eval_twist_hyperDen_ne_zero (F := F) N 0 h (by omega)
  rwa [h0] at this

/-- **Theorem 5 at algebraic arguments.** The period `H` and the coefficient
hyperderivatives `e_C^{[s]}(α_i)` (`i ≤ t`, `s ≤ N`) are algebraically independent over `k`. -/
theorem algebraicIndependent_hypExpΩ_H {t : ℕ} (α : Fin t → Ω F)
    (hα : ∀ i, IsIntegral (k F) (α i)) (hind : LinearIndependent (k F) α) (N : ℕ) :
    AlgebraicIndependent (k F) (fun o : Option (Fin t × Fin (N + 1)) =>
      o.elim (AlgKernelRel.ιK (H (F := F))) (fun x => hypExpΩ (α x.1) x.2)) := by
  classical
  set L := IntermediateField.adjoin (k F) (Set.range α)
  have hfin : FiniteDimensional (k F) L :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by
      obtain ⟨i, rfl⟩ := hx; exact hα i)
  obtain ⟨a, ha, haint⟩ := exists_common_integral_multiple (F := F)
    (Finset.univ.image α) (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact (hα i).isAlgebraic)
  set β : Fin t → Ω F := fun i => algebraMap (A F) (Ω F) a * α i
  have hβint : ∀ i, IsIntegral (A F) (β i) := fun i =>
    haint (α i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hβL : ∀ i, β i ∈ L := fun i =>
    L.mul_mem (L.algebraMap_mem (algebraMap (A F) (k F) a))
      (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  choose c hc using fun i => exists_good (L := L) (hβint i) (hβL i)
  set cα := Finset.univ.sup c
  have hgood : ∀ i, Good L cα (β i) := fun i =>
    (hc i).mono (Finset.le_sup (f := c) (Finset.mem_univ i))
  -- index the family by `Fin m`
  set m := t * (N + 1)
  let e : Fin m ≃ Fin t × Fin (N + 1) := finProdFinEquiv.symm
  set Nk : Fin m → Polynomial (A F) := fun j => hyperNum N (e j).2
  set Q := hyperDen (F := F) N * aT a
  have hQ := eval_hyperDen_aT_ne_zero (F := F) ha N
  set y : Fin m → Ω F := fun j => algValue (β (e j).1) (Nk j) Q (N + 1)
  -- Theorems 1.1 and 1.2 at algebraic arguments
  have hx : ∀ P₀ : MvPolynomial (Fin m) (A F),
      MvPolynomial.eval₂ (algebraMap (A F) (Ω F)) y P₀ = 0 → P₀ = 0 := fun P₀ hP₀ =>
    eq_zero_of_relation_T11Ω Nk Q (N + 1) hQ (fun j => β (e j).1) L cα (fun j => hgood _)
      (cond2Ω_hyper α hind ha e) P₀ hP₀
  have hnoRel : ∀ P : Polynomial (MvPolynomial (Fin m) (A F)),
      P.eval₂ (MvPolynomial.eval₂Hom (algebraMap (A F) (Ω F)) y)
        (AlgKernelRel.ιK (H (F := F))) = 0 → P = 0 := fun P hP =>
    eq_zero_of_relation_T12Ω Nk Q (N + 1) hQ (fun j => β (e j).1) L cα (fun j => hgood _) hx
      (eval₂_H_ne_zero (F := F)) P hP
  have hy := algebraicIndependent_option_of_noRelΩ y _ hnoRel
  -- the algebraic shifts `c_{i,s}`
  set cs : Option (Fin m) → Ω F := fun o =>
    o.elim 0 (fun j => ∑ h ∈ Finset.range (N + 1), hypTerm (α (e j).1) (e j).2 h)
  have hcs : ∀ o, IsAlgebraic (k F) (cs o) := by
    rintro (_ | j)
    · exact isAlgebraic_zero
    · exact isAlgebraic_hypHead _ (hα _).isAlgebraic _ _
  have hz := algebraicIndependent_add_of_isAlgebraic hy hcs
  have hfun : ((fun o : Option (Fin m) => o.elim (AlgKernelRel.ιK (H (F := F))) y) + cs) =
      fun o => o.elim (AlgKernelRel.ιK (H (F := F))) (fun j => hypExpΩ (α (e j).1) (e j).2) := by
    funext o
    rcases o with _ | j
    · simp [cs]
    · simp only [Pi.add_apply, Option.elim, cs, y, Nk, Q, β]
      rw [hypExpΩ_eq (α (e j).1) ha (Nat.lt_succ_iff.mp (e j).2.isLt)]
  rw [hfun] at hz
  have := hz.comp (Equiv.optionCongr e.symm) (Equiv.injective _)
  convert this using 1
  funext o
  rcases o with _ | x <;> simp [Equiv.optionCongr]

end

end Carlitz
