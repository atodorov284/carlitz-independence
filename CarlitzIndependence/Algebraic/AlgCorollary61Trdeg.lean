module

public import CarlitzIndependence.Algebraic.AlgCorollary61

@[expose] public section

/-! # Corollary 7 at algebraic arguments: the transcendence degrees

* `trdeg_adjoin_eq_card_of_maximal` (general): if `x_i`, `i ∈ I`, are algebraically independent
  over `K` and every `x_j` is algebraic over `K[x_i: i ∈ I]`, then
  `trdeg_K K(x) = |I|` (the `x_i`, `i ∈ I`, form a transcendence basis; obtained from
  `exists_isTranscendenceBasis_between`, transporting only independence).
* `trdeg_eq_of_maximal_kIndep` / `trdeg_H_eq_of_maximal_kIndep` (Corollary 7): if `I` is
  kernel-independent of maximal size `d`, then `trdeg_k k(x_1, …, x_t) = d` and
  `trdeg_k k(π̃, x_1, …, x_t) = d + 1` (with `π̃` represented by `H`).
-/

namespace Carlitz

open Polynomial Filter
open scoped IntermediateField.algebraAdjoinAdjoin

noncomputable section

/-- **A maximal algebraically independent subfamily of generators is a transcendence basis.** -/
theorem trdeg_adjoin_eq_card_of_maximal {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    (x : ι → E) (I : Finset ι) (hind : AlgebraicIndependent K (fun i : I => x i))
    (halg : ∀ j, IsAlgebraic (Algebra.adjoin K (x '' (I : Set ι))) (x j)) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) = I.card := by
  classical
  set E' := IntermediateField.adjoin K (Set.range x)
  let x' : ι → E' := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let b : I → E' := fun i => x' i
  have hb : AlgebraicIndependent K b := AlgebraicIndependent.of_comp E'.val hind
  have hbinj : Function.Injective b := hb.injective
  set s : Set E' := Set.range b
  set t : Set E' := Set.range x'
  have hst : s ⊆ t := by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩
  have hs : AlgebraicIndepOn K id s := hb.to_subtype_range
  have himg : Subtype.val '' t = Set.range x := by
    rw [← Set.range_comp]; rfl
  have htop : IntermediateField.adjoin K t = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, himg, IntermediateField.lift_top]
  have : Algebra.IsAlgebraic (Algebra.adjoin K t) E' := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin K t := by rw [htop]; trivial
    exact isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin K t)
  obtain ⟨u, hsu, hut, hu⟩ := exists_isTranscendenceBasis_between s t hst hs
  have hus : u ⊆ s := by
    intro z hz
    by_contra hzs
    obtain ⟨j, rfl⟩ := hut hz
    let g : Option I → u := fun o => o.elim ⟨x' j, hz⟩ (fun i => ⟨b i, hsu ⟨i, rfl⟩⟩)
    have hg : Function.Injective g := by
      rintro (_ | i) (_ | i') h
      · rfl
      · exact absurd ⟨i', (congrArg Subtype.val h).symm⟩ hzs
      · exact absurd ⟨i, congrArg Subtype.val h⟩ hzs
      · exact congrArg some (hbinj (congrArg Subtype.val h))
    have h1 := (hu.1.comp g hg).map' (f := E'.val) Subtype.val_injective
    have h2 : AlgebraicIndependent K (fun o : Option I => o.elim (x j) (fun i : I => x i)) := by
      convert h1 using 1
      funext o
      rcases o with _ | i <;> rfl
    have h3 := (AlgebraicIndependent.option_iff.mp h2).2
    have hr : Set.range (fun i : I => x i) = x '' (I : Set ι) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    rw [hr] at h3
    exact h3 (halg j)
  have hus' : u = s := le_antisymm hus hsu
  rw [← hu.cardinalMk_eq_trdeg, hus']
  rw [Cardinal.mk_fintype, Set.card_range_of_injective hbinj, Fintype.card_coe]

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ

theorem isAlgebraic_algValue_of_maximal {t : ℕ} (N : Fin t → Polynomial (A F))
    (Q : Polynomial (A F)) (h₀ : ℕ) (α : Fin t → Ω F) (hα : ∀ i, IsAlgebraic (k F) (α i))
    {I : Finset (Fin t)} (hI : KIndep F N Q α I)
    (hmax : ∀ J : Finset (Fin t), KIndep F N Q α J → J.card ≤ I.card) (j : Fin t) :
    IsAlgebraic (Algebra.adjoin (k F)
        ((fun i => algValue (α i) (N i) Q h₀) '' (I : Set (Fin t))))
      (algValue (α j) (N j) Q h₀) := by
  classical
  by_cases hj : j ∈ I
  · exact isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨j, hj, rfl⟩⟩ :
      Algebra.adjoin (k F) ((fun i => algValue (α i) (N i) Q h₀) '' (I : Set (Fin t))))
  · have hdep : ¬ KIndep F N Q α (insert j I) := fun h => by
      have := hmax _ h
      rw [Finset.card_insert_of_notMem hj] at this
      omega
    exact IntermediateField.isAlgebraic_adjoin_iff.mp
      (isAlgebraic_of_not_kIndep_insert N Q h₀ α hα hI hdep)

/-- **Corollary 7 at algebraic arguments**: for a kernel-independent `I` of maximal size,
`trdeg_k k(x_1, …, x_t) = |I|`. -/
theorem trdeg_eq_of_maximal_kIndep {t : ℕ} (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F))
    (h₀ : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (α : Fin t → Ω F)
    (hα : ∀ i, IsIntegral (k F) (α i)) {I : Finset (Fin t)} (hI : KIndep F N Q α I)
    (hmax : ∀ J : Finset (Fin t), KIndep F N Q α J → J.card ≤ I.card) :
    Algebra.trdeg (k F) (IntermediateField.adjoin (k F)
      (Set.range fun i => algValue (α i) (N i) Q h₀)) = I.card := by
  have hind := (algebraicIndependent_of_kIndep N Q h₀ hQ α hα hI).comp _
    (Option.some_injective _)
  exact trdeg_adjoin_eq_card_of_maximal _ I hind
    (isAlgebraic_algValue_of_maximal N Q h₀ α (fun i => (hα i).isAlgebraic) hI hmax)

/-- **Corollary 7 with the period**: `trdeg_k k(π̃, x_1, …, x_t) = |I| + 1`
(`π̃` represented by `H`). -/
theorem trdeg_H_eq_of_maximal_kIndep {t : ℕ} (N : Fin t → Polynomial (A F))
    (Q : Polynomial (A F)) (h₀ : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (α : Fin t → Ω F)
    (hα : ∀ i, IsIntegral (k F) (α i)) {I : Finset (Fin t)} (hI : KIndep F N Q α I)
    (hmax : ∀ J : Finset (Fin t), KIndep F N Q α J → J.card ≤ I.card) :
    Algebra.trdeg (k F) (IntermediateField.adjoin (k F) (Set.range fun o : Option (Fin t) =>
      o.elim (AlgKernelRel.ιK (H (F := F))) fun i => algValue (α i) (N i) Q h₀)) =
      I.card + 1 := by
  classical
  set x : Fin t → Ω F := fun i => algValue (α i) (N i) Q h₀
  set xH : Option (Fin t) → Ω F := fun o => o.elim (AlgKernelRel.ιK (H (F := F))) x
  set I' : Finset (Option (Fin t)) := insert none (I.map Function.Embedding.some)
  have hcard : I'.card = I.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
  -- independence of `xH` on `I'`
  have hind0 := algebraicIndependent_of_kIndep N Q h₀ hQ α hα hI
  let g : I' → Option I := fun z => match z with
    | ⟨none, _⟩ => none
    | ⟨some i, hi⟩ => some ⟨i, by simpa [I'] using hi⟩
  have hg : Function.Injective g := by
    rintro ⟨_ | i, hi⟩ ⟨_ | i', hi'⟩ h <;> simp_all [g]
  have hind : AlgebraicIndependent (k F) (fun z : I' => xH z) := by
    convert hind0.comp g hg using 1
    funext z
    rcases z with ⟨_ | i, hi⟩ <;> rfl
  -- every generator is algebraic over `k[xH_i: i ∈ I']`
  have hle : Algebra.adjoin (k F) (x '' (I : Set (Fin t))) ≤
      Algebra.adjoin (k F) (xH '' (I' : Set (Option (Fin t)))) := by
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨some i, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_map_of_mem _ (Finset.mem_coe.mp hi))), rfl⟩
  have halg : ∀ o, IsAlgebraic (Algebra.adjoin (k F) (xH '' (I' : Set (Option (Fin t))))) (xH o) := by
    rintro (_ | j)
    · exact isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨none, by simp [I'], rfl⟩⟩ :
        Algebra.adjoin (k F) (xH '' (I' : Set (Option (Fin t)))))
    · exact (isAlgebraic_algValue_of_maximal N Q h₀ α (fun i => (hα i).isAlgebraic) hI hmax j
        ).tower_top_of_subalgebra_le hle
  rw [trdeg_adjoin_eq_card_of_maximal xH I' hind halg, hcard, Nat.cast_add, Nat.cast_one]

/-- A kernel-independent subfamily of maximal size exists. -/
theorem exists_maximal_kIndep {t : ℕ} (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F))
    (α : Fin t → Ω F) : ∃ I : Finset (Fin t), KIndep F N Q α I ∧
      ∀ J : Finset (Fin t), KIndep F N Q α J → J.card ≤ I.card := by
  classical
  have hne : (Finset.univ.powerset.filter (KIndep F N Q α)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,
      fun s d hs _ x hx => absurd (hs x hx) (Finset.notMem_empty _)⟩⟩
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_max_image _ Finset.card hne
  exact ⟨I, (Finset.mem_filter.mp hImem).2, fun J hJ =>
    hImax J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hJ⟩)⟩

/-- **Theorem 2 in full, at algebraic arguments**: `π̃` (via `H`) is transcendental over
the field `k(x_1, …, x_t)` generated by any finite family of values `x_i = S_{α_i}(N_i/Q)`, with
no independence assumption on the `x_i`. -/
theorem transcendental_H_adjoin_values {t : ℕ} (N : Fin t → Polynomial (A F))
    (Q : Polynomial (A F)) (h₀ : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (α : Fin t → Ω F)
    (hα : ∀ i, IsIntegral (k F) (α i)) :
    Transcendental (IntermediateField.adjoin (k F)
        (Set.range fun i => algValue (α i) (N i) Q h₀))
      (AlgKernelRel.ιK (H (F := F))) := by
  classical
  set x : Fin t → Ω F := fun i => algValue (α i) (N i) Q h₀
  set ιH := AlgKernelRel.ιK (H (F := F))
  obtain ⟨I, hI, hmax⟩ := exists_maximal_kIndep N Q α
  set K0 := IntermediateField.adjoin (k F) (x '' (I : Set (Fin t)))
  have halg : ∀ j, IsIntegral K0 (x j) := fun j =>
    (IntermediateField.isAlgebraic_adjoin_iff.mpr (isAlgebraic_algValue_of_maximal N Q h₀ α
      (fun i => (hα i).isAlgebraic) hI hmax j)).isIntegral
  set E' := IntermediateField.adjoin K0 (Set.range x)
  have hE' : Algebra.IsAlgebraic K0 E' :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨j, rfl⟩; exact halg j)
  -- `H` is transcendental over `k[x_i: i ∈ I]`
  have hind := algebraicIndependent_of_kIndep N Q h₀ hQ α hα hI
  have htr := (AlgebraicIndependent.option_iff.mp hind).2
  have hr : Set.range (fun i : I => x i) = x '' (I : Set (Fin t)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, i.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
  rw [hr] at htr
  intro halgH
  apply htr
  -- transfer: algebraic over `k(x)` ⇒ over `K0(x)` ⇒ over `K0`
  set E := IntermediateField.adjoin (k F) (Set.range x)
  have hle : ∀ z ∈ E, z ∈ E' := fun z hz => by
    have : E ≤ E'.restrictScalars (k F) :=
      IntermediateField.adjoin_le_iff.mpr (fun y hy => IntermediateField.subset_adjoin _ _ hy)
    exact this hz
  let ψ : E →+* E' :=
    { toFun := fun z => ⟨z, hle z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hψ : Function.Injective ψ := fun z z' h =>
    Subtype.ext (congrArg (fun w : E' => (w : Ω F)) h)
  obtain ⟨p, hp0, hp⟩ := halgH
  have h1 : IsAlgebraic E' ιH := by
    refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff hψ).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hp
  exact IntermediateField.isAlgebraic_adjoin_iff.mp (h1.restrictScalars K0)

end

end Carlitz
