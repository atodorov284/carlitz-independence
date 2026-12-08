module

public import CarlitzIndependence.Algebraic.ExpOmega

@[expose] public section

/-! # Π3 · Corollary 8: a mixed case of the Denis–Schanuel conjecture

Let `ϖ ∈ Ω` be a period of `e_C` (`e_C(ϖ) = 0`) normalized against `H` by `ϖ · H = γ` with `γ`
algebraic over `k` and nonzero (the product normalization gives `γ = θρ`, `ρ^{q-1} = -θ`).
The statement takes `e_C(ϖ) = 0` as the hypothesis `hϖ`; for `π̃` it is `expΩ_carlitzPeriod`. For `u_i = α_i + c_i ϖ` with `α_i ∈ k̄`, `c_i ∈ k`, and
`r = dim_k span_k(α_1, …, α_t)`:

`trdeg_k k(u_1, …, u_t, e_C(u_1), …, e_C(u_t)) = r` if all `c_i = 0`, and `r + 1` otherwise
(`corollary64`).

Proof: `e_C(c ϖ)` is algebraic (`isAlgebraic_expΩ_smul_period`, via `φ_b`); a `k`-basis
`α_j` (`j ∈ κ`) of the span gives, with `H`, an algebraically independent family
`e_C(α_j)` (Theorem 4 with the period); every other `e_C(α_i)` is algebraic over these
(`φ_b(e_C(α_i)) = ∑ φ_{a_j}(e_C(α_j))`); if some `c_{i₀} ≠ 0`, `u_{i₀}` replaces `H`.
-/

namespace Carlitz

open Polynomial Filter
open scoped IntermediateField.algebraAdjoinAdjoin

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] kInfNormedField ΩnormedField algebraAΩ algebraFΩ


/-! ### Helpers on algebraic closures inside `Ω` -/

section Helpers

variable (K : IntermediateField (k F) (Ω F))

omit [Fintype F] in
theorem algebraMap_k_mem_algClosure (x : k F) :
    algebraMap (k F) (Ω F) x ∈ algebraicClosure K (Ω F) := by
  rw [IsScalarTower.algebraMap_apply (k F) K (Ω F)]
  exact (algebraicClosure K (Ω F)).algebraMap_mem _

omit [Fintype F] in
theorem algebraMap_A_mem_algClosure (x : A F) :
    algebraMap (A F) (Ω F) x ∈ algebraicClosure K (Ω F) := by
  rw [IsScalarTower.algebraMap_apply (A F) (k F) (Ω F)]
  exact algebraMap_k_mem_algClosure K _

omit [Fintype F] in
theorem mem_algClosure_of_isAlgebraic_k {x : Ω F} (hx : IsAlgebraic (k F) x) :
    x ∈ algebraicClosure K (Ω F) :=
  mem_algebraicClosure_iff.mpr (hx.tower_top K)

omit [Fintype F] in
theorem aeval_A_mem_algClosure (P : Polynomial (A F)) {y : Ω F}
    (hy : y ∈ algebraicClosure K (Ω F)) : aeval y P ∈ algebraicClosure K (Ω F) := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun n _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (algebraMap_A_mem_algClosure K _) (pow_mem hy _)

end Helpers

theorem expΩ_sum {ι : Type*} (s : Finset ι) (f : ι → Ω F) :
    expΩ (∑ i ∈ s, f i) = ∑ i ∈ s, expΩ (f i) :=
  map_sum (expΩAdd (F := F)) f s

/-- `e_C(c ϖ)` is algebraic over `k` for `c ∈ k` when `e_C(ϖ) = 0`. -/
theorem isAlgebraic_expΩ_smul_period {ϖ : Ω F} (hϖ : expΩ ϖ = 0) (c : k F) :
    IsAlgebraic (k F) (expΩ (algebraMap (k F) (Ω F) c * ϖ)) := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := A F) c
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hdk : algebraMap (A F) (k F) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (A F) (k F))).mpr hd0
  have h := isAlgebraic_expΩ_of_mul (⊥ : IntermediateField (k F) (Ω F)) hd0
    (algebraMap (k F) (Ω F) (algebraMap (A F) (k F) n / algebraMap (A F) (k F) d) * ϖ) (by
      have : algebraMap (A F) (Ω F) d *
          (algebraMap (k F) (Ω F) (algebraMap (A F) (k F) n / algebraMap (A F) (k F) d) * ϖ) =
          algebraMap (A F) (Ω F) n * ϖ := by
        rw [← mul_assoc, IsScalarTower.algebraMap_apply (A F) (k F) (Ω F) d, ← map_mul,
          mul_div_cancel₀ _ hdk, ← IsScalarTower.algebraMap_apply]
      rw [this, expΩ_algebraMap_mul_eq_zero _ hϖ]
      exact isAlgebraic_zero)
  have : Algebra.IsAlgebraic (k F) (⊥ : IntermediateField (k F) (Ω F)) :=
    Algebra.IsAlgebraic.of_finite _ _
  exact h.restrictScalars (k F)

open Classical in
/-- **Corollary 8** (with the period relation `e_C(ϖ) = 0` as a hypothesis). For
`u_i = α_i + c_i ϖ` (`α_i ∈ k̄`, `c_i ∈ k`) and `r = dim_k span_k(α_i)`,
`trdeg_k k(u_1, …, u_t, e_C(u_1), …, e_C(u_t))` is `r + 1` if some `c_i ≠ 0` and `r` otherwise. -/
theorem corollary64 {t : ℕ} (α : Fin t → Ω F) (hα : ∀ i, IsIntegral (k F) (α i))
    (c : Fin t → k F) {ϖ γ : Ω F} (hϖ : expΩ ϖ = 0) (hγ : IsAlgebraic (k F) γ)
    (hγ0 : γ ≠ 0) (hϖH : ϖ * AlgKernelRel.ιK (H (F := F)) = γ) :
    Algebra.trdeg (k F) (IntermediateField.adjoin (k F) (Set.range (Sum.elim
        (fun i => α i + algebraMap (k F) (Ω F) (c i) * ϖ)
        (fun i => expΩ (α i + algebraMap (k F) (Ω F) (c i) * ϖ))))) =
      ((Module.finrank (k F) (Submodule.span (k F) (Set.range α)) +
        if ∃ i, c i ≠ 0 then 1 else 0 : ℕ) : Cardinal) := by
  classical
  set u : Fin t → Ω F := fun i => α i + algebraMap (k F) (Ω F) (c i) * ϖ
  set X : Fin t ⊕ Fin t → Ω F := Sum.elim u (fun i => expΩ (u i))
  set ιH := AlgKernelRel.ιK (H (F := F))
  -- a `k`-basis of the span among the `α_i`
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' (k F) α
  have : Fintype κ := Fintype.ofInjective a ha
  have hr : Module.finrank (k F) (Submodule.span (k F) (Set.range α)) = Fintype.card κ := by
    rw [← hspan, finrank_span_eq_card hli]
  set m := Fintype.card κ
  let eκ : Fin m ≃ κ := (Fintype.equivFin κ).symm
  -- Theorem 4 with the period, for the basis
  have hind0 : AlgebraicIndependent (k F)
      (fun o : Option κ => o.elim ιH (fun j => expΩ (α (a j)))) := by
    have h13 := algebraicIndependent_option_of_noRelΩ (fun l : Fin m => expΩ (α (a (eκ l)))) ιH
      (fun P hP => algebraicIndependent_expΩ_H (fun l => α (a (eκ l))) (fun l => hα _)
        (hli.comp eκ eκ.injective) P hP)
    have := h13.comp (Equiv.optionCongr eκ.symm) (Equiv.injective _)
    convert this using 1
    funext o
    rcases o with _ | j
    · rfl
    · simp [Equiv.optionCongr, eκ]
  -- shifting by the algebraic `e_C(c_j ϖ)`
  have hshift : ∀ i, IsAlgebraic (k F) (expΩ (algebraMap (k F) (Ω F) (c i) * ϖ)) := fun i =>
    isAlgebraic_expΩ_smul_period hϖ (c i)
  have heu : ∀ i, expΩ (u i) = expΩ (α i) + expΩ (algebraMap (k F) (Ω F) (c i) * ϖ) :=
    fun i => expΩ_add _ _
  have hindy : AlgebraicIndependent (k F)
      (fun o : Option κ => o.elim ιH (fun j => expΩ (u (a j)))) := by
    have := algebraicIndependent_add_of_isAlgebraic hind0
      (c := fun o : Option κ => o.elim 0 (fun j => expΩ (algebraMap (k F) (Ω F) (c (a j)) * ϖ)))
      (by rintro (_ | j); exacts [isAlgebraic_zero, hshift _])
    convert this using 1
    funext o
    rcases o with _ | j
    · simp
    · simp [heu]
  -- every `e_C(u_i)` is algebraic over any field containing the `e_C(u_{a j})`
  have halgE : ∀ S : Set (Ω F), (∀ j, expΩ (u (a j)) ∈ S) → ∀ i,
      expΩ (u i) ∈ algebraicClosure (IntermediateField.adjoin (k F) S) (Ω F) := by
    intro S hS i
    set K := IntermediateField.adjoin (k F) S
    have hαj : ∀ j, expΩ (α (a j)) ∈ algebraicClosure K (Ω F) := fun j => by
      have h1 : expΩ (α (a j)) =
          expΩ (u (a j)) - expΩ (algebraMap (k F) (Ω F) (c (a j)) * ϖ) := by
        rw [heu]; ring
      rw [h1]
      refine sub_mem ?_ (mem_algClosure_of_isAlgebraic_k K (hshift _))
      exact mem_algebraicClosure_iff.mpr
        (isAlgebraic_algebraMap (⟨_, IntermediateField.subset_adjoin _ _ (hS j)⟩ : K))
    have hαi : α i ∈ Submodule.span (k F) (Set.range (α ∘ a)) := by
      rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (k F)).mp hαi
    obtain ⟨⟨b, hb⟩, hbint⟩ :=
      IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (A F)) (Finset.univ.image f)
    choose n hn using fun j : κ => hbint (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j))
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbα : algebraMap (A F) (Ω F) b * α i =
        ∑ j, algebraMap (A F) (Ω F) (n j) * α (a j) := by
      rw [← hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, ← mul_assoc, IsScalarTower.algebraMap_apply (A F) (k F) (Ω F) b,
        ← map_mul, IsScalarTower.algebraMap_apply (A F) (k F) (Ω F) (n j), hn j,
        Algebra.smul_def]
      rfl
    have hmem : expΩ (algebraMap (A F) (Ω F) b * α i) ∈ algebraicClosure K (Ω F) := by
      rw [hbα, expΩ_sum]
      refine sum_mem fun j _ => ?_
      rw [expΩ_algebraMap_mul]
      exact aeval_A_mem_algClosure K _ (hαj j)
    have hαi' := isAlgebraic_expΩ_of_mul K hb0 (α i) (mem_algebraicClosure_iff.mp hmem)
    rw [heu]
    exact add_mem (mem_algebraicClosure_iff.mpr hαi') (mem_algClosure_of_isAlgebraic_k K (hshift i))
  -- the basis indices `inr (a j)`
  set I0 : Finset (Fin t ⊕ Fin t) :=
    (Finset.univ.map ⟨a, ha⟩).map ⟨Sum.inr, Sum.inr_injective⟩
  have hmemI0 : ∀ z, z ∈ I0 ↔ ∃ j, Sum.inr (a j) = z := by
    intro z; simp [I0]
  have hcardI0 : I0.card = m := by simp [I0, m]
  have hI0S : ∀ (I : Finset (Fin t ⊕ Fin t)), I0 ⊆ I →
      ∀ j, expΩ (u (a j)) ∈ X '' (I : Set (Fin t ⊕ Fin t)) := fun I hI j =>
    ⟨Sum.inr (a j), hI ((hmemI0 _).mpr ⟨j, rfl⟩), rfl⟩
  let g0 : I0 → κ := fun z => ((hmemI0 z.1).mp z.2).choose
  have hg0 : ∀ z : I0, Sum.inr (a (g0 z)) = z.1 := fun z => ((hmemI0 z.1).mp z.2).choose_spec
  by_cases hc : ∃ i, c i ≠ 0
  · obtain ⟨i0, hi0⟩ := hc
    have hex : ∃ i, c i ≠ 0 := ⟨i0, hi0⟩
    simp only [hex, ↓reduceIte, hr]
    set I := insert (Sum.inl i0) I0
    have hnot : Sum.inl i0 ∉ I0 := fun h => by
      obtain ⟨j, hj⟩ := (hmemI0 _).mp h; exact Sum.inr_ne_inl hj
    have hcardI : I.card = m + 1 := by rw [Finset.card_insert_of_notMem hnot, hcardI0]
    -- `u_{i₀}` replaces `H`
    have hϖ0 : ϖ ≠ 0 := fun h => hγ0 (by rw [← hϖH, h, zero_mul])
    have hc0 : algebraMap (k F) (Ω F) (c i0) ≠ 0 := (_root_.map_ne_zero _).mpr hi0
    have hϖmem : ∀ K : IntermediateField (k F) (Ω F), u i0 ∈ algebraicClosure K (Ω F) →
        ϖ ∈ algebraicClosure K (Ω F) := fun K hu => by
      have : ϖ = (u i0 - α i0) / algebraMap (k F) (Ω F) (c i0) := by
        simp only [u]; field_simp; ring
      rw [this]
      exact div_mem (sub_mem hu (mem_algClosure_of_isAlgebraic_k K (hα i0).isAlgebraic))
        (algebraMap_k_mem_algClosure K _)
    have hindu : AlgebraicIndependent (k F)
        (fun o : Option κ => o.elim (u i0) (fun j => expΩ (u (a j)))) := by
      obtain ⟨hy, hHtr⟩ := AlgebraicIndependent.option_iff.mp hindy
      refine AlgebraicIndependent.option_iff.mpr ⟨hy, ?_⟩
      rw [← IntermediateField.transcendental_adjoin_iff] at hHtr ⊢
      intro halgu
      apply hHtr
      set K := IntermediateField.adjoin (k F) (Set.range fun j => expΩ (u (a j)))
      have hH : ιH = algebraMap (k F) (Ω F) (c i0) * γ / (u i0 - α i0) := by
        have : u i0 - α i0 = algebraMap (k F) (Ω F) (c i0) * ϖ := by simp [u]
        rw [this, ← hϖH]
        field_simp
      rw [← mem_algebraicClosure_iff, hH]
      exact div_mem (mul_mem (algebraMap_k_mem_algClosure K _) (mem_algClosure_of_isAlgebraic_k K hγ))
        (sub_mem (mem_algebraicClosure_iff.mpr halgu)
          (mem_algClosure_of_isAlgebraic_k K (hα i0).isAlgebraic))
    -- reindex to `I`
    let g : I → Option κ := fun z =>
      if h : z.1 ∈ I0 then some (g0 ⟨z.1, h⟩) else none
    have hg : Function.Injective g := by
      rintro ⟨z, hz⟩ ⟨z', hz'⟩ hzz
      simp only [g] at hzz
      split_ifs at hzz with h1 h2 h2
      · have := congrArg (fun j => (Sum.inr (a j) : Fin t ⊕ Fin t)) (Option.some_injective _ hzz)
        simp only [hg0] at this
        exact Subtype.ext this
      · refine Subtype.ext ?_
        show z = z'
        rcases Finset.mem_insert.mp hz with h | h
        · rcases Finset.mem_insert.mp hz' with h' | h'
          · exact h.trans h'.symm
          · exact absurd h' h2
        · exact absurd h h1
    have hXg : ∀ z : I, X z = Option.elim (g z) (u i0) (fun j => expΩ (u (a j))) := by
      rintro ⟨z, hz⟩
      simp only [g]
      split_ifs with h1
      · have h2 : Sum.inr (a (g0 ⟨z, h1⟩)) = z := hg0 ⟨z, h1⟩
        conv_lhs => rw [← h2]
        rfl
      · rcases Finset.mem_insert.mp hz with h | h
        · conv_lhs => rw [h]
          rfl
        · exact absurd h h1
    have hindI : AlgebraicIndependent (k F) (fun z : I => X z) := by
      convert hindu.comp g hg using 1
      funext z
      exact hXg z
    have halgI : ∀ z, IsAlgebraic (Algebra.adjoin (k F) (X '' (I : Set (Fin t ⊕ Fin t)))) (X z) := by
      intro z
      rw [← IntermediateField.isAlgebraic_adjoin_iff, ← mem_algebraicClosure_iff]
      set K := IntermediateField.adjoin (k F) (X '' (I : Set (Fin t ⊕ Fin t)))
      rcases z with i | i
      · have hu0 : u i0 ∈ algebraicClosure K (Ω F) :=
          mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨_, IntermediateField.subset_adjoin _ _
            ⟨Sum.inl i0, Finset.mem_insert_self _ _, rfl⟩⟩ : K))
        exact add_mem (mem_algClosure_of_isAlgebraic_k K (hα i).isAlgebraic)
          (mul_mem (algebraMap_k_mem_algClosure K _) (hϖmem K hu0))
      · exact halgE _ (hI0S I (Finset.subset_insert _ _)) i
    rw [trdeg_adjoin_eq_card_of_maximal X I hindI halgI, hcardI]
  · simp only [hc, ↓reduceIte, hr, add_zero]
    push Not at hc
    have hindI : AlgebraicIndependent (k F) (fun z : I0 => X z) := by
      convert (hindy.comp _ (Option.some_injective _)).comp g0 (fun z z' h => Subtype.ext (by
        rw [← hg0 z, ← hg0 z', h])) using 1
      funext z
      simp only [Function.comp_apply, Option.elim]
      have h2 : Sum.inr (a (g0 z)) = z.1 := hg0 z
      conv_lhs => rw [← h2]
      rfl
    have halgI : ∀ z, IsAlgebraic (Algebra.adjoin (k F) (X '' (I0 : Set (Fin t ⊕ Fin t)))) (X z) := by
      intro z
      rw [← IntermediateField.isAlgebraic_adjoin_iff, ← mem_algebraicClosure_iff]
      set K := IntermediateField.adjoin (k F) (X '' (I0 : Set (Fin t ⊕ Fin t)))
      rcases z with i | i
      · show u i ∈ _
        simp only [u, hc i, map_zero, zero_mul, add_zero]
        exact mem_algClosure_of_isAlgebraic_k K (hα i).isAlgebraic
      · exact halgE _ (hI0S I0 subset_rfl) i
    rw [trdeg_adjoin_eq_card_of_maximal X I0 hindI halgI, hcardI0]

end

end Carlitz
