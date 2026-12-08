module

public import CarlitzIndependence.Algebraic.A11Theorem11
public import CarlitzIndependence.Algebraic.AlgCorollary61Trdeg
public import CarlitzIndependence.Algebraic.AlgTheorem12Bar

@[expose] public section

/-! # Corollary 7 for kernels in `k̄(T)`

For `x_i = algValueΩ α_i N_i Q h₀` (`α_i ∈ k̄`, `N_i ∈ k̄[T]`, `Q ∈ A[T]`), let `I` be a subset of
maximal size on which the kernel sequences satisfy condition (2) over `k̄` (`KIndepBarΩOn`). Then

* `trdeg_k k(x_1, …, x_t) = |I|` (`trdeg_eq_of_maximal_kIndepBarΩ`),
* `trdeg_k k(π̃, x_1, …, x_t) = |I| + 1` (`trdeg_H_eq_of_maximal_kIndepBarΩ`, with `H` for `π̃`),
* a dependent family satisfies an affine `q`-linear relation `∑ d_{i,r} x_i^{q^r} = c` with
  `d_{i,r} ∈ k̄` not all zero and `c ∈ k̄` (`exists_affine_relationΩ`).

Condition (2) on `I` is equivalent to `k̄`-independence of `(x_i)_{i ∈ I}` (`kIndepBarΩOn_iff`, from
`algebraicIndependent_kbar_iffΩ`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ


variable (F) in
/-- Condition (2) over `k̄` for the subfamily indexed by `I`. -/
def KIndepBarΩOn {t : ℕ} (N : Fin t → Polynomial (Ω F)) (Q : Polynomial (A F)) (α : Fin t → Ω F)
    (I : Finset (Fin t)) : Prop :=
  ∀ (s : Finset (Fin t × ℕ)) (c : Fin t × ℕ → Ω F), (∀ x ∈ s, x.1 ∈ I) →
    (∀ x, IsAlgebraic (k F) (c x)) →
    (∀ᶠ h in atTop, ∑ x ∈ s, c x * kernelSeqΩ (α x.1) (N x.1) Q x.2 h = 0) → ∀ x ∈ s, c x = 0

/-- Condition (2) on `I` is condition (2) for the reindexed subfamily. -/
theorem kIndepBarΩOn_iff_reindex {t : ℕ} (N : Fin t → Polynomial (Ω F)) (Q : Polynomial (A F))
    (α : Fin t → Ω F) (I : Finset (Fin t)) :
    KIndepBarΩOn F N Q α I ↔ KIndepBarΩ F (fun j : Fin I.card => N (I.equivFin.symm j))
      Q (fun j => α (I.equivFin.symm j)) := by
  classical
  set e : Fin I.card ≃ I := I.equivFin.symm
  let ψ : Fin I.card × ℕ → Fin t × ℕ := fun z => ((e z.1 : Fin t), z.2)
  have hψ : Function.Injective ψ := by
    rintro ⟨j, r⟩ ⟨j', r'⟩ h
    simp only [ψ, Prod.mk.injEq] at h
    exact Prod.ext (e.injective (Subtype.ext h.1)) h.2
  constructor
  · intro hI s d hd hrel x hx
    let d' : Fin t × ℕ → Ω F := fun z => if hz : z.1 ∈ I then d (e.symm ⟨z.1, hz⟩, z.2) else 0
    have hd' : ∀ z, d' (ψ z) = d z := fun z => by simp [d', ψ]
    have := hI (s.image ψ) d' (fun z hz => by
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hz; exact (e w.1).2)
      (fun z => by
        by_cases hz : z.1 ∈ I
        · simp only [d', hz, ↓reduceDIte]; exact hd _
        · simp only [d', hz, ↓reduceDIte]; exact isAlgebraic_zero)
      (by
        filter_upwards [hrel] with h hh
        rw [Finset.sum_image (fun a _ b _ hab => hψ hab), ← hh]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hd' z])
      (ψ x) (Finset.mem_image_of_mem _ hx)
    rwa [hd'] at this
  · intro hK s d hsI hd hrel x hx
    have hsub : ∀ z ∈ s, z ∈ Set.range ψ := fun z hz =>
      ⟨(e.symm ⟨z.1, hsI z hz⟩, z.2), by simp [ψ]⟩
    have := hK (s.preimage ψ hψ.injOn) (fun z => d (ψ z)) (fun z => hd _) (by
        filter_upwards [hrel] with h hh
        rw [← hh, Finset.sum_preimage ψ s hψ.injOn (fun z => d z *
          kernelSeqΩ (α z.1) (N z.1) Q z.2 h)]
        intro z hz hzr
        exact absurd (hsub z hz) hzr)
    obtain ⟨w, hw⟩ := hsub x hx
    rw [← hw]
    exact this w (Finset.mem_preimage.mpr (hw ▸ hx))

/-- **Condition (2) on `I` ⇔ `k̄`-independence of `(x_i)_{i ∈ I}`.** -/
theorem kIndepBarΩOn_iff {t : ℕ} (N : Fin t → Polynomial (Ω F))
    (hN : ∀ i j, IsAlgebraic (k F) ((N i).coeff j)) (Q : Polynomial (A F)) (h₀ : ℕ)
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (α : Fin t → Ω F) (hα : ∀ i, IsAlgebraic (k F) (α i))
    (I : Finset (Fin t)) :
    KIndepBarΩOn F N Q α I ↔
      AlgebraicIndependent (kbarΩ F) (fun i : I => algValueΩ (α i) (N i) Q h₀) := by
  rw [kIndepBarΩOn_iff_reindex, ← algebraicIndependent_kbar_iffΩ _ (fun i j => hN _ j) Q h₀ hQ _
    (fun i => hα _)]
  set e : Fin I.card ≃ I := I.equivFin.symm
  constructor
  · intro h
    have := h.comp e.symm e.symm.injective
    convert this using 1
    funext i
    simp [e]
  · intro h
    exact h.comp e e.injective

omit [Fintype F] in
/-- An algebraic polynomial relation over a subalgebra is one over any field containing it. -/
theorem isAlgebraic_of_subalgebra_le {R K' : Type*} [CommRing R] [Algebra R (Ω F)] [Field K']
    [Algebra K' (Ω F)] (S : Subalgebra R (Ω F)) (K : IntermediateField K' (Ω F))
    (hSK : ∀ y ∈ S, y ∈ K) {z : Ω F} (hz : IsAlgebraic S z) : IsAlgebraic K z := by
  obtain ⟨p, hp0, hpz⟩ := hz
  refine isAlgebraic_of_coeff_mem K (p.map S.val) ?_ (fun n => ?_) ?_
  · exact fun h => hp0 (Polynomial.map_injective _ Subtype.val_injective (by rw [h, Polynomial.map_zero]))
  · rw [coeff_map]; exact hSK _ (p.coeff n).2
  · rw [eval_map]; exact hpz

/-- Every value outside a maximal `I` is algebraic over `k[x_i: i ∈ I]`. -/
theorem isAlgebraic_algValueΩ_of_maximal {t : ℕ} (N : Fin t → Polynomial (Ω F))
    (hN : ∀ i j, IsAlgebraic (k F) ((N i).coeff j)) (Q : Polynomial (A F)) (h₀ : ℕ)
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (α : Fin t → Ω F) (hα : ∀ i, IsAlgebraic (k F) (α i))
    {I : Finset (Fin t)} (hI : KIndepBarΩOn F N Q α I)
    (hmax : ∀ J : Finset (Fin t), KIndepBarΩOn F N Q α J → J.card ≤ I.card) (j : Fin t) :
    IsAlgebraic (Algebra.adjoin (k F)
        ((fun i => algValueΩ (α i) (N i) Q h₀) '' (I : Set (Fin t))))
      (algValueΩ (α j) (N j) Q h₀) := by
  classical
  set x : Fin t → Ω F := fun i => algValueΩ (α i) (N i) Q h₀
  by_cases hj : j ∈ I
  · exact isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨j, hj, rfl⟩⟩ :
      Algebra.adjoin (k F) (x '' (I : Set (Fin t))))
  -- `x_{I ∪ {j}}` is dependent over `k̄`, `x_I` is not
  have hdep : ¬ AlgebraicIndependent (kbarΩ F) (fun i : (insert j I : Finset (Fin t)) => x i) :=
    fun h => by
      have := hmax _ ((kIndepBarΩOn_iff N hN Q h₀ hQ α hα _).mpr h)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
  have hind := (kIndepBarΩOn_iff N hN Q h₀ hQ α hα I).mp hI
  -- `x_j` is algebraic over `k̄[x_I]`
  let g : Option I → (insert j I : Finset (Fin t)) := fun o =>
    o.elim ⟨j, Finset.mem_insert_self _ _⟩ fun i => ⟨i, Finset.mem_insert_of_mem i.2⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro (_ | ⟨i, hi⟩) (_ | ⟨i', hi'⟩) h <;> simp only [g, Option.elim, Subtype.mk.injEq] at h
      · rfl
      · exact absurd hi' (h ▸ hj)
      · exact absurd hi (h ▸ hj)
      · subst h; rfl
    · rintro ⟨i, hi⟩
      rcases Finset.mem_insert.mp hi with rfl | h
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨i, h⟩, rfl⟩
  have hbar : IsAlgebraic (Algebra.adjoin (kbarΩ F) (Set.range fun i : I => x i)) (x j) := by
    by_contra htr
    apply hdep
    have h2 : AlgebraicIndependent (kbarΩ F) (fun o : Option I => o.elim (x j) fun i => x i) :=
      AlgebraicIndependent.option_iff.mpr ⟨hind, htr⟩
    have h3 := h2.comp (Equiv.ofBijective g hg).symm (Equiv.injective _)
    convert h3 using 1
    funext z
    obtain ⟨o, rfl⟩ := hg.2 z
    rw [Function.comp_apply, Equiv.ofBijective_symm_apply_apply]
    rcases o with _ | i <;> rfl
  -- descend to `k(x_I)`
  set K0 := IntermediateField.adjoin (k F) (x '' (I : Set (Fin t)))
  set S : Set (Ω F) := (kbarΩ F : Set (Ω F)) ∪ x '' (I : Set (Fin t))
  have hle : ∀ y ∈ Algebra.adjoin (kbarΩ F) (Set.range fun i : I => x i),
      y ∈ IntermediateField.adjoin (k F) S := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, i.2, rfl⟩)
    | algebraMap r => exact IntermediateField.subset_adjoin _ _ (Or.inl r.2)
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  have h1 := isAlgebraic_of_subalgebra_le _ (IntermediateField.adjoin (k F) S) hle hbar
  have h2 : IsAlgebraic K0 (x j) := isAlgebraic_of_subset_algClosure K0 S (by
    rintro s (hs | ⟨i, hi, rfl⟩)
    · exact mem_algClosure_of_isAlgebraic_k K0 (mem_algebraicClosure_iff.mp hs)
    · exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap
        (⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, hi, rfl⟩⟩ : K0))) h1
  exact IntermediateField.isAlgebraic_adjoin_iff.mp h2

/-- A maximal subset for condition (2) over `k̄` exists. -/
theorem exists_maximal_kIndepBarΩ {t : ℕ} (N : Fin t → Polynomial (Ω F)) (Q : Polynomial (A F))
    (α : Fin t → Ω F) : ∃ I : Finset (Fin t), KIndepBarΩOn F N Q α I ∧
      ∀ J : Finset (Fin t), KIndepBarΩOn F N Q α J → J.card ≤ I.card := by
  classical
  have hne : (Finset.univ.powerset.filter (KIndepBarΩOn F N Q α)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,
      fun s d hs _ _ x hx => absurd (hs x hx) (Finset.notMem_empty _)⟩⟩
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_max_image _ Finset.card hne
  exact ⟨I, (Finset.mem_filter.mp hImem).2, fun J hJ =>
    hImax J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hJ⟩)⟩

/-- **Corollary 7 for kernels in `k̄(T)`**: `trdeg_k k(x_1, …, x_t) = |I|`. -/
theorem trdeg_eq_of_maximal_kIndepBarΩ {t : ℕ} (N : Fin t → Polynomial (Ω F))
    (hN : ∀ i j, IsAlgebraic (k F) ((N i).coeff j)) (Q : Polynomial (A F)) (h₀ : ℕ)
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (α : Fin t → Ω F) (hα : ∀ i, IsAlgebraic (k F) (α i))
    {I : Finset (Fin t)} (hI : KIndepBarΩOn F N Q α I)
    (hmax : ∀ J : Finset (Fin t), KIndepBarΩOn F N Q α J → J.card ≤ I.card) :
    Algebra.trdeg (k F) (IntermediateField.adjoin (k F)
      (Set.range fun i => algValueΩ (α i) (N i) Q h₀)) = I.card := by
  have hind := ((kIndepBarΩOn_iff N hN Q h₀ hQ α hα I).mp hI).restrictScalars
    (R := k F) (algebraMap (k F) (kbarΩ F)).injective
  exact trdeg_adjoin_eq_card_of_maximal _ I hind
    (isAlgebraic_algValueΩ_of_maximal N hN Q h₀ hQ α hα hI hmax)

/-- The values `algValueΩ` are factorial series values in the sense of. -/
theorem algValueΩ_mem_valuesBar {α : Ω F} (hα : IsAlgebraic (k F) α) {N : Polynomial (Ω F)}
    (hN : ∀ j, IsAlgebraic (k F) (N.coeff j)) {Q : Polynomial (A F)} {h₀ : ℕ}
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) :
    algValueΩ α N Q h₀ ∈ factorialSeriesValuesBar F := by
  set QΩ := Q.map (algebraMap (A F) (Ω F))
  have hQΩ : ∀ h, QΩ.eval (TΩ h) = algebraMap (A F) (Ω F) (Q.eval (Tpow F h)) := fun h => by
    rw [eval_map, TΩ, eval₂_at_apply]
  refine ⟨α, N, QΩ, h₀, hα, hN, fun n => ?_, fun h hh => ?_, ?_⟩
  · rw [coeff_map, IsScalarTower.algebraMap_apply (A F) (k F) (Ω F)]
    exact isAlgebraic_algebraMap _
  · rw [hQΩ]; exact algebraMap_AΩ_ne_zero (hQ h hh)
  · refine (hasSum_algValueΩ α N Q h₀).congr_fun fun h => ?_
    rw [hQΩ, map_mul]

/-- **Corollary 7 with the period, for kernels in `k̄(T)`**:
`trdeg_k k(π̃, x_1, …, x_t) = |I| + 1`. -/
theorem trdeg_H_eq_of_maximal_kIndepBarΩ {t : ℕ} (N : Fin t → Polynomial (Ω F))
    (hN : ∀ i j, IsAlgebraic (k F) ((N i).coeff j)) (Q : Polynomial (A F)) (h₀ : ℕ)
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (α : Fin t → Ω F) (hα : ∀ i, IsAlgebraic (k F) (α i))
    {I : Finset (Fin t)} (hI : KIndepBarΩOn F N Q α I)
    (hmax : ∀ J : Finset (Fin t), KIndepBarΩOn F N Q α J → J.card ≤ I.card) :
    Algebra.trdeg (k F) (IntermediateField.adjoin (k F) (Set.range fun o : Option (Fin t) =>
      o.elim (AlgKernelRel.ιK (H (F := F))) fun i => algValueΩ (α i) (N i) Q h₀)) =
      I.card + 1 := by
  classical
  set x : Fin t → Ω F := fun i => algValueΩ (α i) (N i) Q h₀
  set ιH := AlgKernelRel.ιK (H (F := F))
  set xH : Option (Fin t) → Ω F := fun o => o.elim ιH x
  set I' : Finset (Option (Fin t)) := insert none (I.map Function.Embedding.some)
  have hcard : I'.card = I.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
  -- `x_I` is independent over `k` and `H` is transcendental over `k[x_I]`
  have hindI := ((kIndepBarΩOn_iff N hN Q h₀ hQ α hα I).mp hI).restrictScalars
    (R := k F) (algebraMap (k F) (kbarΩ F)).injective
  have htr : Transcendental (Algebra.adjoin (k F) (Set.range fun i : I => x i)) ιH := by
    intro halg
    apply transcendental_H_factorialSeriesValuesBar (F := F)
    refine isAlgebraic_of_subalgebra_le _ _ (fun y hy => ?_) halg
    refine (Algebra.adjoin_le (S := (IntermediateField.adjoin (k F)
      (factorialSeriesValuesBar F)).toSubalgebra) ?_) hy
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin _ _
      (algValueΩ_mem_valuesBar (hα i) (hN i) hQ)
  have hind0 : AlgebraicIndependent (k F) (fun o : Option I => o.elim ιH fun i => x i) :=
    AlgebraicIndependent.option_iff.mpr ⟨hindI, htr⟩
  let g : I' → Option I := fun z => match z with
    | ⟨none, _⟩ => none
    | ⟨some i, hi⟩ => some ⟨i, by simpa [I'] using hi⟩
  have hg : Function.Injective g := by
    rintro ⟨_ | i, hi⟩ ⟨_ | i', hi'⟩ h <;> simp_all [g]
  have hind : AlgebraicIndependent (k F) (fun z : I' => xH z) := by
    convert hind0.comp g hg using 1
    funext z
    rcases z with ⟨_ | i, hi⟩ <;> rfl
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
    · exact (isAlgebraic_algValueΩ_of_maximal N hN Q h₀ hQ α hα hI hmax j
        ).tower_top_of_subalgebra_le hle
  rw [trdeg_adjoin_eq_card_of_maximal xH I' hind halg, hcard, Nat.cast_add, Nat.cast_one]

/-- **Corollary 7, last assertion, for kernels in `k̄(T)`**: a dependent family satisfies a
nontrivial affine `q`-linear relation with coefficients in `k̄`. -/
theorem exists_affine_relationΩ {t : ℕ} (N : Fin t → Polynomial (Ω F))
    (hN : ∀ i j, IsAlgebraic (k F) ((N i).coeff j)) (Q : Polynomial (A F)) (h₀ : ℕ)
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (α : Fin t → Ω F) (hα : ∀ i, IsAlgebraic (k F) (α i))
    (hdep : ¬ AlgebraicIndependent (kbarΩ F) (fun i => algValueΩ (α i) (N i) Q h₀)) :
    ∃ (s : Finset (Fin t × ℕ)) (d : Fin t × ℕ → Ω F), (∀ x, IsAlgebraic (k F) (d x)) ∧
      (∃ x ∈ s, d x ≠ 0) ∧
      IsAlgebraic (k F) (∑ x ∈ s, d x * algValueΩ (α x.1) (N x.1) Q h₀ ^ (q F ^ x.2)) := by
  rw [algebraicIndependent_kbar_iffΩ N hN Q h₀ hQ α hα] at hdep
  simp only [KIndepBarΩ, not_forall] at hdep
  obtain ⟨s, d, hd, hrel, x, hx, hx0⟩ := hdep
  exact ⟨s, d, hd, ⟨x, hx, hx0⟩, isAlgebraic_sum_of_kernel_relΩ N hN Q h₀ α hα s d hd hrel⟩

end

end Carlitz
