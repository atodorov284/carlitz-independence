module

public import CarlitzIndependence.Algebraic.A11Outer
public import CarlitzIndependence.Algebraic.A11Kernels
public import CarlitzIndependence.Algebraic.A11Order

@[expose] public section

/-! # Theorem 1, (2) ⇒ (1), for integral data

Let `α_i`, the kernel coefficients `c_{ij}` and the coefficients of a relation `P` be integral over
`A`. With `B = A[α, c, P]` (free over `A`, basis `b`), `L = k(α, c, P)` and
`N_{il} = ∑_j (b.repr c_{ij})_l T^j`, the values `x_i = ∑_j c_{ij} · algValue α_i T^j Q h₀` are the
values `∑_l b_l y_{il}` of an `AlgKernelRelη`, whose `η`-kernel sequences are
`α_i^{q^h} ∑_j c_{ij}^{q^r} K(T^j)` (`kernelSeqη`). Condition (2) over `k̄` then gives `P = 0` by
`eq_zero_of_relationη`.
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ


/-- **Theorem 1 (2) ⇒ (1) for integral data** (kernels `∑_j c_{ij} T^j / Q`). -/
theorem eq_zero_of_relation_kbar_int {t J : ℕ} (c : Fin t → Fin J → Ω F) (Q : Polynomial (A F))
    (h₀ : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (α : Fin t → Ω F)
    (hαint : ∀ i, IsIntegral (A F) (α i)) (hcint : ∀ i j, IsIntegral (A F) (c i j))
    (hcond : ∀ (s : Finset (Fin t × ℕ)) (d : Fin t × ℕ → Ω F), (∀ x, IsAlgebraic (k F) (d x)) →
      (∀ᶠ h in atTop, ∑ x ∈ s, d x * (α x.1 ^ (q F ^ h) * ∑ j : Fin J, c x.1 j ^ (q F ^ x.2) *
        algebraMap (KInf F) (Ω F) (kernelSequence (X ^ (j : ℕ)) Q x.2 h)) = 0) →
        ∀ x ∈ s, d x = 0)
    (P : MvPolynomial (Fin t) (Ω F)) (hPint : ∀ m, IsIntegral (A F) (P.coeff m))
    (hP : MvPolynomial.eval (fun i => ∑ j : Fin J, c i j * algValue (α i) (X ^ (j : ℕ)) Q h₀) P = 0) :
    P = 0 := by
  classical
  -- the order `B` and the field `L`
  set S : Finset (Ω F) := Finset.univ.image α ∪ Finset.univ.image (fun x : Fin t × Fin J => c x.1 x.2)
    ∪ P.support.image P.coeff with hSdef
  have hαS : ∀ i, α i ∈ S := fun i => by simp [S]
  have hcS : ∀ i j, c i j ∈ S := fun i j => by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have hPS : ∀ m, P.coeff m ∈ S ∨ P.coeff m = 0 := fun m => by
    by_cases hm : m ∈ P.support
    · left; simp only [S, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨m, hm, rfl⟩
    · right; exact MvPolynomial.notMem_support_iff.mp hm
  have hSint : ∀ x ∈ S, IsIntegral (A F) x := by
    intro x hx
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (⟨i, rfl⟩ | ⟨y, rfl⟩) | ⟨m, -, rfl⟩
    · exact hαint i
    · exact hcint _ _
    · exact hPint m
  set B := ordA S
  have := ordA_finite S hSint
  have := ordA_free S hSint
  let b : Module.Basis (Fin (Module.finrank (A F) B)) (A F) B := Module.finBasis (A F) B
  set L := IntermediateField.adjoin (k F) (S : Set (Ω F))
  have hfin : FiniteDimensional (k F) L :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hSint x hx).tower_top
  have hBL : ∀ x ∈ B, x ∈ L := by
    intro x hx
    have hle : B ≤ (L.toSubalgebra.restrictScalars (A F)) :=
      Algebra.adjoin_le fun y hy => IntermediateField.subset_adjoin (k F) _ hy
    exact hle hx
  have hint : ∀ x ∈ B, IsIntegral (A F) x := fun x hx =>
    (IsIntegral.of_finite (A F) (⟨x, hx⟩ : B)).map B.val
  have hmemB : ∀ x ∈ S, x ∈ B := fun x hx => Algebra.subset_adjoin hx
  -- the `η`-relation
  let E : EtaBasis L := EtaBasis.ofBasis B hBL hint b
  let cB : Fin t → Fin J → B := fun i j => ⟨c i j, hmemB _ (hcS i j)⟩
  choose cg hcg using fun i => exists_good (L := L) (hαint i)
    (IntermediateField.subset_adjoin (k F) _ (hαS i))
  let R : AlgKernelRelη F :=
    { t := t, L := L, finL := hfin, E := E,
      Nη := fun i l => ∑ j : Fin J, Polynomial.C (b.repr (cB i j) l) * X ^ (j : ℕ),
      Q := Q, h₀ := h₀, hQ := hQ, α := α, cα := Finset.univ.sup cg,
      hα := fun i => (hcg i).mono (Finset.le_sup (f := cg) (Finset.mem_univ i)) }
  -- the values
  have hRx : ∀ i, R.x i = ∑ j : Fin J, c i j * algValue (α i) (X ^ (j : ℕ)) Q h₀ := by
    intro i
    have hy : ∀ l, R.aux.x (R.comp i l) =
        ∑ j : Fin J, algebraMap (A F) (Ω F) (b.repr (cB i j) l) * algValue (α i) (X ^ (j : ℕ)) Q h₀ := by
      intro l
      have h1 : R.aux.x (R.comp i l) =
          algValue (R.aux.α (R.comp i l)) (R.aux.N (R.comp i l)) R.aux.Q R.aux.h₀ := by
        unfold AlgKernelRel.x AlgKernelRel.term algValue
        rfl
      have hQR : R.aux.Q = Q := rfl
      have hhR : R.aux.h₀ = h₀ := rfl
      have hαR : R.α i = α i := rfl
      have hNR : R.Nη i l = ∑ j : Fin J, Polynomial.C (b.repr (cB i j) l) * X ^ (j : ℕ) := rfl
      rw [h1, R.aux_α, R.aux_N, hQR, hhR, hαR, hNR]
      exact algValue_sum_C_mul Finset.univ (α i) (fun j => b.repr (cB i j) l)
        (fun j => X ^ (j : ℕ)) Q h₀
    rw [AlgKernelRelη.x]
    simp only [hy, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc := coe_eq_sum_repr B b (cB i j)
    rw [show ((cB i j : B) : Ω F) = c i j from rfl] at hc
    rw [hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    show (b l : Ω F) * _ = _
    ring
  -- the kernel sequences
  have hks : ∀ i r h, R.kernelSeqη i r h = α i ^ (q F ^ h) * ∑ j : Fin J, c i j ^ (q F ^ r) *
      algebraMap (KInf F) (Ω F) (kernelSequence (X ^ (j : ℕ)) Q r h) := by
    intro i r h
    rw [AlgKernelRelη.kernelSeqη]
    have hN : R.Nη i = fun l => ∑ j : Fin J, Polynomial.C (b.repr (cB i j) l) * X ^ (j : ℕ) := rfl
    simp only [hN, kernelSequence_sum_C_mul, map_sum, map_mul, map_pow, algebraMap_polynomialMap,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc := coe_eq_sum_repr B b (cB i j)
    rw [show ((cB i j : B) : Ω F) = c i j from rfl] at hc
    have hfr : ∀ u : Fin (Module.finrank (A F) B) → Ω F,
        (∑ l, u l) ^ (q F ^ r) = ∑ l, u l ^ (q F ^ r) := fun u => by
      simp only [← omegaFrobenius_apply (F := F) r, map_sum]
    rw [hc, hfr, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_pow]
    show (b l : Ω F) ^ (q F ^ r) * _ = _
    ring
  have hcondR : R.Cond2η := by
    intro s d hd hrel
    refine hcond s d hd ?_
    filter_upwards [hrel] with h hh
    rw [← hh]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hks]
  -- the relation over `B`
  let fB : (Fin t →₀ ℕ) → B := fun m =>
    if h : P.coeff m = 0 then 0 else ⟨P.coeff m, hmemB _ ((hPS m).resolve_right h)⟩
  have hfB : ∀ m, (fB m : Ω F) = P.coeff m := fun m => by
    by_cases h : P.coeff m = 0
    · simp [fB, h]
    · simp [fB, h]
  let PB : MvPolynomial (Fin t) B := ∑ m ∈ P.support, MvPolynomial.monomial m (fB m)
  have hmap : MvPolynomial.map B.val.toRingHom PB = P := by
    ext m
    rw [MvPolynomial.coeff_map]
    simp only [PB, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
      MvPolynomial.mem_support_iff]
    split_ifs with h
    · exact hfB m
    · push Not at h; rw [h, map_zero]
  have hPB : MvPolynomial.eval₂ B.val.toRingHom R.x PB = 0 := by
    rw [← MvPolynomial.eval_map, hmap]
    have hx : R.x = fun i => ∑ j : Fin J, c i j * algValue (α i) (X ^ (j : ℕ)) Q h₀ := funext hRx
    rw [hx]; exact hP
  have h0 := R.eq_zero_of_relationη B b (fun l => rfl) hBL hint
    (fun c r => C_pow_eq_twCη hBL hint b c r) hcondR PB hPB
  rw [← hmap, h0, map_zero]

end

end Carlitz
