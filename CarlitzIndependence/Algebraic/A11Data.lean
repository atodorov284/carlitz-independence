module

public import CarlitzIndependence.Algebraic.A11Matrix

@[expose] public section

/-! # `η`-bases from `A`-bases of an order

For a subalgebra `B ⊆ L` integral over `A` with an `A`-basis `b` (`A11Order.ordA_free`),
`EtaBasis.ofBasis` is the `η`-basis `η_l = b_l` with structure constants `b.repr (b_l b_{l'})`
and `1 = ∑ (b.repr 1)_n b_n`. Every `c ∈ B` is `∑_l (b.repr c)_l η_l` (`coe_eq_sum_repr`), and
its twist is `C(c^{q^r}) = twCη E (b.repr c) r` (`C_pow_eq_twCη`).
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] algebraAΩ algebraFΩ

theorem algebraMap_twEval_C (r : ℕ) (a : A F) :
    algebraMap (A F) (Ω F) (twEval r (a.map (algebraMap F (A F)))) =
      algebraMap (A F) (Ω F) a ^ (q F ^ r) := by
  rw [algebraMap_twEval, Polynomial.map_map, ← twEvalΩ_aPoly]
  rfl

variable {L : IntermediateField (k F) (Ω F)} (B : Subalgebra (A F) (Ω F))

omit [Fintype F] in
theorem coe_eq_sum_repr {m : ℕ} (b : Module.Basis (Fin m) (A F) B) (c : B) :
    (c : Ω F) = ∑ l, algebraMap (A F) (Ω F) (b.repr c l) * (b l : Ω F) := by
  have h := congrArg B.val (b.sum_repr c)
  rw [map_sum] at h
  rw [show (c : Ω F) = B.val c from rfl, ← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, Algebra.smul_def]
  rfl

/-- Structure constants of `b`. -/
def cB {m : ℕ} (b : Module.Basis (Fin m) (A F) B) (l l' n : Fin m) : A F := b.repr (b l * b l') n

/-- Coordinates of `1`. -/
def eB {m : ℕ} (b : Module.Basis (Fin m) (A F) B) (n : Fin m) : A F := b.repr 1 n

/-- The degree bound for the structure constants. -/
def TcB {m : ℕ} (b : Module.Basis (Fin m) (A F) B) : ℕ :=
  (∑ l, ∑ l', ∑ n, (cB B b l l' n).natDegree) + ∑ n, (eB B b n).natDegree

omit [Fintype F] in
theorem cB_le {m : ℕ} (b : Module.Basis (Fin m) (A F) B) (l l' n : Fin m) :
    (cB B b l l' n).natDegree ≤ TcB B b := by
  have h1 : (cB B b l l' n).natDegree ≤ ∑ n, (cB B b l l' n).natDegree :=
    Finset.single_le_sum (f := fun n => (cB B b l l' n).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ n)
  have h2 : ∑ n, (cB B b l l' n).natDegree ≤ ∑ l', ∑ n, (cB B b l l' n).natDegree :=
    Finset.single_le_sum (f := fun l' => ∑ n, (cB B b l l' n).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ l')
  have h3 : ∑ l', ∑ n, (cB B b l l' n).natDegree ≤ ∑ l, ∑ l', ∑ n, (cB B b l l' n).natDegree :=
    Finset.single_le_sum (f := fun l => ∑ l', ∑ n, (cB B b l l' n).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  unfold TcB
  omega

omit [Fintype F] in
theorem eB_le {m : ℕ} (b : Module.Basis (Fin m) (A F) B) (n : Fin m) :
    (eB B b n).natDegree ≤ TcB B b := by
  have h1 : (eB B b n).natDegree ≤ ∑ n, (eB B b n).natDegree :=
    Finset.single_le_sum (f := fun n => (eB B b n).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ n)
  unfold TcB
  omega

/-- The `η`-basis of an `A`-basis of `B ⊆ L` (integral over `A`). -/
def EtaBasis.ofBasis (hBL : ∀ x ∈ B, x ∈ L) (hint : ∀ x ∈ B, IsIntegral (A F) x) {m : ℕ}
    (b : Module.Basis (Fin m) (A F) B) : EtaBasis L where
  m := m
  η := fun l => (b l : Ω F)
  Hη := Finset.univ.sup fun l => (exists_good (L := L) (hint _ (b l).2) (hBL _ (b l).2)).choose
  good := fun l => (exists_good (L := L) (hint _ (b l).2) (hBL _ (b l).2)).choose_spec.mono
    (Finset.le_sup (f := fun l => (exists_good (L := L) (hint _ (b l).2)
      (hBL _ (b l).2)).choose) (Finset.mem_univ l))
  c := cB B b
  hc := fun l l' => by
    have h := coe_eq_sum_repr B b (b l * b l')
    rwa [MulMemClass.coe_mul] at h
  e := eB B b
  he := by
    have h := coe_eq_sum_repr B b 1
    rwa [OneMemClass.coe_one] at h
  Tc := TcB B b
  hcdeg := cB_le B b
  hedeg := eB_le B b

variable {B}

/-- **The twist of an element of `B` in `η`-coordinates.** -/
theorem C_pow_eq_twCη (hBL : ∀ x ∈ B, x ∈ L) (hint : ∀ x ∈ B, IsIntegral (A F) x) {m : ℕ}
    (b : Module.Basis (Fin m) (A F) B) (c : B) (r : ℕ) :
    Polynomial.C ((c : Ω F) ^ (q F ^ r)) =
      twCη (EtaBasis.ofBasis B hBL hint b) (fun l => b.repr c l) r := by
  rw [twCη, coe_eq_sum_repr B b c, ← omegaFrobenius_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, omegaFrobenius_apply, omegaFrobenius_apply, ← C_mul, algebraMap_twEval_C, mul_comm]
  rfl

end

end Carlitz
