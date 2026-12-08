module

public import CarlitzIndependence.Algebraic.AlgThetaPowers
public import Mathlib.FieldTheory.PurelyInseparable.Basic

@[expose] public section

/-! # High Frobenius powers of algebraic elements are separable

For `x ∈ Ω` integral over `k`, some `x^{p^n}` is separable over `k` (the algebraic closure of `k`
in `Ω` is purely inseparable over its separable closure), hence over `K∞`, and so are all higher
`p`-powers (`eventually_mem_sepKInf_pow`). Here `sepKInf = separableClosure K∞ Ω`; it contains
`K∞` and is closed under the field operations, so every finite expression in separable elements
and elements of `K∞` is separable — the hypothesis of `eq_zero_of_sum_theta_mul_powΩ`.
-/

namespace Carlitz

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

variable (F) in
/-- The separable closure of `K∞` in `Ω`. -/
abbrev sepKInf : IntermediateField (KInf F) (Ω F) := separableClosure (KInf F) (Ω F)

omit [Fintype F] in
theorem mem_sepKInf_iff {x : Ω F} : x ∈ sepKInf F ↔ IsSeparable (KInf F) x :=
  mem_separableClosure_iff

instance expChar_k : ExpChar (k F) (ringChar F) := by
  have : CharP F (ringChar F) := ringChar.charP F
  have : ExpChar F (ringChar F) := ExpChar.prime (CharP.char_is_prime F _)
  exact expChar_of_injective_algebraMap (algebraMap F (k F)).injective (ringChar F)

/-- Some `p`-power of an element algebraic over `k` is separable over `k`. -/
theorem exists_isSeparable_pow {x : Ω F} (hx : IsIntegral (k F) x) :
    ∃ n, IsSeparable (k F) (x ^ (ringChar F ^ n)) := by
  set E := algebraicClosure (k F) (Ω F)
  have hxE : x ∈ E := mem_algebraicClosure_iff'.mpr hx
  set y : E := ⟨x, hxE⟩
  have : ExpChar (separableClosure (k F) E) (ringChar F) :=
    expChar_of_injective_algebraMap (algebraMap (k F) (separableClosure (k F) E)).injective _
  obtain ⟨n, hn⟩ := IsPurelyInseparable.pow_mem (separableClosure (k F) E) (ringChar F) y
  refine ⟨n, ?_⟩
  obtain ⟨z, hz⟩ := hn
  have hsep : IsSeparable (k F) (y ^ (ringChar F ^ n)) := by
    rw [← hz]
    exact mem_separableClosure_iff.mp z.2
  have e : ((y ^ (ringChar F ^ n) : E) : Ω F) = x ^ (ringChar F ^ n) := by simp [y]
  unfold IsSeparable at hsep ⊢
  rwa [← e, ← IntermediateField.minpoly_eq]

/-- For `n` large, `x^{p^n}` lies in `sepKInf`. -/
theorem eventually_mem_sepKInf_pow {x : Ω F} (hx : IsIntegral (k F) x) :
    ∃ N, ∀ m ≥ N, x ^ (ringChar F ^ m) ∈ sepKInf F := by
  obtain ⟨n, hn⟩ := exists_isSeparable_pow hx
  have hK : x ^ (ringChar F ^ n) ∈ sepKInf F := mem_sepKInf_iff.mpr (hn.tower_top (KInf F))
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_mul]
  exact pow_mem hK _

/-- The arguments' high Frobenius powers: `α^{q^h}` is separable over `K∞` for `h` large. -/
theorem eventually_mem_sepKInf_qpow {x : Ω F} (hx : IsIntegral (k F) x) :
    ∃ N, ∀ h ≥ N, x ^ (q F ^ h) ∈ sepKInf F := by
  obtain ⟨N, hN⟩ := eventually_mem_sepKInf_pow hx
  obtain ⟨f, hp, hf⟩ := FiniteField.card F (ringChar F)
  refine ⟨N, fun h hh => ?_⟩
  have hq : q F = ringChar F ^ (f : ℕ) := hf
  rw [hq, ← pow_mul]
  exact hN _ (le_trans hh (Nat.le_mul_of_pos_left _ f.pos))

end

end Carlitz
