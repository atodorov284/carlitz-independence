module

public import CarlitzIndependence.Algebraic.AlgCorollary13Full

@[expose] public section

/-! # Algebraic shifts and the passage to `AlgebraicIndependent` in `Ω`

* `algebraicIndependent_add_of_isAlgebraic`: translating an algebraically independent family by
  algebraic elements keeps it algebraically independent (extend scalars to the algebraic closure,
  where the translation is an automorphism of the polynomial ring, then restrict back).
* `algebraicIndependent_option_of_noRelΩ`: "no nonzero relation over `A`" (the form of the
  main theorems at algebraic arguments) gives `AlgebraicIndependent (k F)` in `Ω`, with the
  extra index `none ↦ Hv` (clearing denominators).
-/

namespace Carlitz

open Polynomial

noncomputable section

/-- Translating an algebraically independent family by algebraic elements keeps it
algebraically independent. -/
theorem algebraicIndependent_add_of_isAlgebraic {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    {y c : ι → E} (hy : AlgebraicIndependent K y) (hc : ∀ i, IsAlgebraic K (c i)) :
    AlgebraicIndependent K (y + c) := by
  classical
  let S := algebraicClosure K E
  have hyS : AlgebraicIndependent S y := hy.extendScalars S
  let c' : ι → S := fun i => ⟨c i, mem_algebraicClosure_iff.mpr (hc i)⟩
  let sh : MvPolynomial ι S →ₐ[S] MvPolynomial ι S :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (c' i)
  let sh' : MvPolynomial ι S →ₐ[S] MvPolynomial ι S :=
    MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (c' i)
  have hinv : sh'.comp sh = AlgHom.id S _ :=
    MvPolynomial.algHom_ext fun i => by simp [sh, sh']
  have hshinj : Function.Injective sh := fun p p' hpp' => by
    have := congrArg sh' hpp'
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hinv] at this
  have heq : (MvPolynomial.aeval (y + c) : MvPolynomial ι S →ₐ[S] E) =
      (MvPolynomial.aeval y).comp sh :=
    MvPolynomial.algHom_ext fun i => by simp [sh, c']
  have hS : AlgebraicIndependent S (y + c) := by
    unfold AlgebraicIndependent
    rw [heq, AlgHom.coe_comp]
    exact Function.Injective.comp hyS hshinj
  exact hS.restrictScalars (algebraMap K S).injective

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] algebraAΩ


omit [Fintype F] in
theorem eval_optionEquivLeftΩ {ι : Type*} (x : ι → Ω F) (Hv : Ω F)
    (p : MvPolynomial (Option ι) (A F)) :
    (MvPolynomial.optionEquivLeft (A F) ι p).eval₂
        (MvPolynomial.eval₂Hom (algebraMap (A F) (Ω F)) x) Hv =
      MvPolynomial.eval₂ (algebraMap (A F) (Ω F)) (fun o => o.elim Hv x) p := by
  have h : (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (algebraMap (A F) (Ω F)) x)
      Hv).comp (MvPolynomial.optionEquivLeft (A F) ι).toAlgHom.toRingHom =
      MvPolynomial.eval₂Hom (algebraMap (A F) (Ω F)) (fun o => o.elim Hv x) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · rintro (_ | i) <;> simp
  exact congrArg (fun φ => φ p) h

omit [Fintype F] in
/-- **No relation over `A` ⇒ algebraic independence over `k`**, in `Ω`. -/
theorem algebraicIndependent_option_of_noRelΩ {ι : Type*} (x : ι → Ω F) (Hv : Ω F)
    (hind : ∀ P : Polynomial (MvPolynomial ι (A F)),
      P.eval₂ (MvPolynomial.eval₂Hom (algebraMap (A F) (Ω F)) x) Hv = 0 → P = 0) :
    AlgebraicIndependent (k F) (fun o : Option ι => o.elim Hv x) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (A F)) p.support
    (fun μ => p.coeff μ)
  choose e he using hb
  set pA : MvPolynomial (Option ι) (A F) :=
    ∑ μ ∈ p.support.attach, MvPolynomial.monomial μ.1 (e μ.1 μ.2)
  have hmap : MvPolynomial.map (algebraMap (A F) (k F)) pA =
      MvPolynomial.C (algebraMap (A F) (k F) b) * p := by
    rw [map_sum]
    conv_rhs => rw [p.as_sum, Finset.mul_sum, ← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro μ _
    rw [MvPolynomial.map_monomial, he μ.1 μ.2, MvPolynomial.C_mul_monomial, Algebra.smul_def,
      mul_comm]
  have heval : MvPolynomial.eval₂ (algebraMap (A F) (Ω F)) (fun o => o.elim Hv x) pA = 0 := by
    have h1 : MvPolynomial.aeval (fun o : Option ι => o.elim Hv x)
        (MvPolynomial.map (algebraMap (A F) (k F)) pA) = 0 := by
      rw [hmap, map_mul, hp, mul_zero]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h1
    convert h1 using 2
  have hA : pA = 0 := by
    have := hind _ (by rw [eval_optionEquivLeftΩ]; exact heval)
    exact (MvPolynomial.optionEquivLeft (A F) ι).injective (this.trans (map_zero _).symm)
  rw [hA, map_zero] at hmap
  have hb0 : algebraMap (A F) (k F) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (A F) (k F))).mpr (nonZeroDivisors.ne_zero b.2)
  exact ((mul_eq_zero.mp hmap.symm).resolve_left (fun h0 =>
    hb0 (MvPolynomial.C_eq_zero.mp h0)))

end

end Carlitz
