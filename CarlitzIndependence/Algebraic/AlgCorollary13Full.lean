module

public import CarlitzIndependence.Algebraic.AlgTheoremT12
public import CarlitzIndependence.Kernels.Headline

@[expose] public section

/-! # Theorem 4 with the Carlitz period, at algebraic arguments

For `α_1, …, α_t ∈ Ω` algebraic over `k` and linearly independent over `k`, the values
`e_C(α_1), …, e_C(α_t)` and the normalized period `H` satisfy no nonzero polynomial relation over
`A` (`algebraicIndependent_expΩ_H`): Theorem 2 at the integral arguments `a α_i` with kernels
`1/a(T)`, Theorem 4 (`algebraicIndependent_expΩ`) and the transcendence of `H`
(`eval₂_H_ne_zero`). Equivalently `trdeg_k k(e_C(α_1), …, e_C(α_t), π̃) = t + 1`.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

/-- **Theorem 4 at algebraic arguments, with the period.** -/
theorem algebraicIndependent_expΩ_H {t : ℕ} (α : Fin t → Ω F) (hα : ∀ i, IsIntegral (k F) (α i))
    (hind : LinearIndependent (k F) α) (P : Polynomial (MvPolynomial (Fin t) (A F)))
    (hP : P.eval₂ (MvPolynomial.eval₂Hom (algebraMap (A F) (Ω F)) (fun i => expΩ (α i)))
      (AlgKernelRel.ιK (H (F := F))) = 0) : P = 0 := by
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
  have hval : (fun i => expΩ (α i)) = fun i => algValue (β i) 1 (aT a) 0 :=
    funext fun i => algValue_exp_eq (α i) ha
  rw [hval] at hP
  have hQ : ∀ h ≥ 0, (aT a).eval (Tpow F h) ≠ 0 := fun h _ => by
    rw [eval_aT_Tpow]; exact pow_ne_zero _ ha
  refine eq_zero_of_relation_T12Ω (fun _ => 1) (aT a) 0 hQ β L cα hgood (fun P₀ hP₀ => ?_)
    (eval₂_H_ne_zero (F := F)) P hP
  rw [← hval] at hP₀
  exact algebraicIndependent_expΩ α hα hind P₀ hP₀

end

end Carlitz
