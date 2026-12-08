module

public import CarlitzIndependence.Algebraic.AlgCorollary13Prep
public import CarlitzIndependence.Algebraic.Denominator
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

@[expose] public section

/-! # Theorem 4 at algebraic arguments

For `α_1, …, α_t ∈ Ω` algebraic over `k` and linearly independent over `k`, the Carlitz exponential
values `e_C(α_i) = ∑_h α_i^{q^h}/D_h` (`expΩ`) satisfy no nonzero polynomial relation over `A`
(`algebraicIndependent_expΩ_of_lemma62`), given for the `α_i` (`H62`).

Proof: `L = k(α_1, …, α_t)` is finite; choose `0 ≠ a ∈ A` with every `a α_i` integral and a
common Good height (`exists_good`); then `e_C(α_i) = S_{aα_i}(1/a(T))` (`algValue_exp_eq`), and
Theorem 1 at algebraic arguments applies, condition (2) coming from Lemma 6.2 (`cond2Ω_exp`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ


/-- **Theorem 4 at algebraic arguments, given Lemma 6.2.** -/
theorem algebraicIndependent_expΩ_of_lemma62 {t : ℕ} (α : Fin t → Ω F)
    (hα : ∀ i, IsIntegral (k F) (α i))
    (H62 : ∀ P : Fin t → Polynomial (A F), (∀ᶠ h in atTop, ∑ i, α i ^ (q F ^ h) *
      algebraMap (A F) (Ω F) ((P i).eval (Tpow F h)) = 0) → ∀ i, P i = 0)
    (P : MvPolynomial (Fin t) (A F))
    (hP : MvPolynomial.eval₂ (algebraMap (A F) (Ω F)) (fun i => expΩ (α i)) P = 0) : P = 0 := by
  classical
  -- the finite field `L = k(α)`
  set L := IntermediateField.adjoin (k F) (Set.range α)
  have hfin : FiniteDimensional (k F) L :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by
      obtain ⟨i, rfl⟩ := hx; exact hα i)
  -- a common integral multiple
  obtain ⟨a, ha, haint⟩ := exists_common_integral_multiple (F := F)
    (Finset.univ.image α) (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact (hα i).isAlgebraic)
  set β : Fin t → Ω F := fun i => algebraMap (A F) (Ω F) a * α i
  have hβint : ∀ i, IsIntegral (A F) (β i) := fun i =>
    haint (α i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hβL : ∀ i, β i ∈ L := fun i =>
    L.mul_mem (L.algebraMap_mem (algebraMap (A F) (k F) a))
      (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  -- a common Good height
  choose c hc using fun i => exists_good (L := L) (hβint i) (hβL i)
  set cα := Finset.univ.sup c
  have hgood : ∀ i, Good L cα (β i) := fun i =>
    (hc i).mono (Finset.le_sup (f := c) (Finset.mem_univ i))
  -- the values as kernel values at the integral arguments
  have hval : (fun i => expΩ (α i)) = fun i => algValue (β i) 1 (aT a) 0 :=
    funext fun i => algValue_exp_eq (α i) ha
  rw [hval] at hP
  have hQ : ∀ h ≥ 0, (aT a).eval (Tpow F h) ≠ 0 := fun h _ => by
    rw [eval_aT_Tpow]; exact pow_ne_zero _ ha
  exact eq_zero_of_relation_T11Ω (fun _ => 1) (aT a) 0 hQ β L cα hgood
    (cond2Ω_exp α ha H62) P hP

end

end Carlitz
