import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28385_aux

open PEqualNP.TensorRank
open scoped BigOperators

abbrev pack (d e : ℕ) : Fin d × Fin e ≃ Fin (d * e) := finProdFinEquiv
abbrev pair (n : ℕ) := (pack n n).symm

def cyclic (n : ℕ) (x y z : Fin (n*n)) : Prop :=
  (pair n x).2 = (pair n y).1 ∧ (pair n y).2 = (pair n z).1 ∧ (pair n z).2 = (pair n x).1

theorem mat_cyclic (R : Type) [CommSemiring R] (n : ℕ) (x y z : Fin (n*n)) :
    matMulTensor R n x y z = if x.val % n = y.val / n ∧ y.val % n = z.val / n ∧ z.val % n = x.val / n
      then 1 else 0 := rfl

def split (d e : ℕ) (x : Fin ((d*e)*(d*e))) : Fin (d*d) × Fin (e*e) :=
  let i := (pack d e).symm (pair (d*e) x).1
  let j := (pack d e).symm (pair (d*e) x).2
  (pack d d (i.1, j.1), pack e e (i.2, j.2))

theorem mat_split (R : Type) [CommSemiring R] (d e : ℕ) (x y z : Fin ((d*e)*(d*e))) :
    matMulTensor R (d*e) x y z =
      matMulTensor R d (split d e x).1 (split d e y).1 (split d e z).1 *
        matMulTensor R e (split d e x).2 (split d e y).2 (split d e z).2 := by
  classical
  have mat (n : ℕ) (a b c : Fin (n*n)) :
      matMulTensor R n a b c = if cyclic n a b c then 1 else 0 := by
    rw [mat_cyclic]
    simp only [cyclic, Fin.ext_iff]
    rfl
  have unpack_eq (i j : Fin (d*e)) : i = j ↔
      ((pack d e).symm i).1 = ((pack d e).symm j).1 ∧
      ((pack d e).symm i).2 = ((pack d e).symm j).2 := by
    rw [← Prod.ext_iff, (pack d e).symm.injective.eq_iff]
  have cond : cyclic (d*e) x y z ↔
      cyclic d (split d e x).1 (split d e y).1 (split d e z).1 ∧
      cyclic e (split d e x).2 (split d e y).2 (split d e z).2 := by
    unfold cyclic
    simp only [split, pair, Equiv.symm_apply_apply]
    rw [unpack_eq ((pack (d*e) (d*e)).symm x).2 ((pack (d*e) (d*e)).symm y).1,
      unpack_eq ((pack (d*e) (d*e)).symm y).2 ((pack (d*e) (d*e)).symm z).1,
      unpack_eq ((pack (d*e) (d*e)).symm z).2 ((pack (d*e) (d*e)).symm x).1]
    tauto
  rw [mat _ x y z, mat d, mat e]
  by_cases h₁ : cyclic d (split d e x).1 (split d e y).1 (split d e z).1 <;>
    by_cases h₂ : cyclic e (split d e x).2 (split d e y).2 (split d e z).2 <;>
    simp [cond, h₁, h₂]

theorem times (R : Type) [CommSemiring R] (d e p q : ℕ)
    (h : HasRankLE (matMulTensor R d) p) (k : HasRankLE (matMulTensor R e) q) :
    HasRankLE (matMulTensor R (d*e)) (p*q) := by
  obtain ⟨a, b, c, habc⟩ := h
  obtain ⟨u, v, w, huvw⟩ := k
  let f := (pack p q).symm
  let A (i : Fin (p*q)) (j : Fin ((d*e)*(d*e))) :=
    a (f i).1 (split d e j).1 * u (f i).2 (split d e j).2
  let B (i : Fin (p*q)) (j : Fin ((d*e)*(d*e))) :=
    b (f i).1 (split d e j).1 * v (f i).2 (split d e j).2
  let C (i : Fin (p*q)) (j : Fin ((d*e)*(d*e))) :=
    c (f i).1 (split d e j).1 * w (f i).2 (split d e j).2
  refine ⟨A, B, C, ?_⟩
  funext x y z
  let l (i : Fin p) := a i (split d e x).1 * b i (split d e y).1 * c i (split d e z).1
  let r (i : Fin q) := u i (split d e x).2 * v i (split d e y).2 * w i (split d e z).2
  have hl : (∑ i, l i) = matMulTensor R d (split d e x).1 (split d e y).1 (split d e z).1 :=
    congrFun (congrFun (congrFun habc _) _) _
  have hr : (∑ i, r i) = matMulTensor R e (split d e x).2 (split d e y).2 (split d e z).2 :=
    congrFun (congrFun (congrFun huvw _) _) _
  calc
    rankOneSum A B C x y z = ∑ i : Fin p × Fin q, l i.1 * r i.2 := by
      unfold rankOneSum
      apply Fintype.sum_equiv f
      intro i
      dsimp only [A, B, C, l, r]
      ac_rfl
    _ = (∑ i, l i) * (∑ i, r i) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = matMulTensor R (d*e) x y z := by rw [hl, hr, mat_split]

theorem one (R : Type) [CommSemiring R] : HasRankLE (matMulTensor R 1) 1 := by
  refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, ?_⟩
  funext x y z
  fin_cases x
  fin_cases y
  fin_cases z
  simp [rankOneSum, matMulTensor]

theorem power (R : Type) [CommSemiring R] (d p k : ℕ)
    (h : HasRankLE (matMulTensor R d) p) : HasRankLE (matMulTensor R (d^k)) (p^k) := by
  induction k with
  | zero => simpa using one R
  | succ k ih =>
    exact (congrArg₂ (fun x y => HasRankLE (matMulTensor R x) y)
      (pow_succ d k).symm (pow_succ p k).symm).mp (times R (d^k) d (p^k) p ih h)

def leftCoeff : Fin 7 → Fin (2*2) → ℤ :=
  ![![1,0,0,1], ![0,0,1,1], ![1,0,0,0], ![0,0,0,1], ![1,1,0,0], ![-1,0,1,0], ![0,1,0,-1]]
def rightCoeff : Fin 7 → Fin (2*2) → ℤ :=
  ![![1,0,0,1], ![1,0,0,0], ![0,1,0,-1], ![-1,0,1,0], ![0,0,0,1], ![1,1,0,0], ![0,0,1,1]]
def outCoeff : Fin 7 → Fin (2*2) → ℤ :=
  ![![1,0,0,1], ![0,1,0,-1], ![0,0,1,1], ![1,1,0,0], ![-1,0,1,0], ![0,0,0,1], ![1,0,0,0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem int_two : ∀ x y z : Fin (2*2),
    rankOneSum leftCoeff rightCoeff outCoeff x y z = matMulTensor ℤ 2 x y z := by decide +kernel

theorem two (R : Type) [CommRing R] : HasRankLE (matMulTensor R 2) 7 := by
  let f := Int.castRingHom R
  refine ⟨fun i j => f (leftCoeff i j), fun i j => f (rightCoeff i j), fun i j => f (outCoeff i j), ?_⟩
  funext x y z
  have eq := congrArg f (int_two x y z)
  rw [mat_cyclic R]
  rw [mat_cyclic ℤ] at eq
  unfold rankOneSum at eq ⊢
  push_cast at eq
  split_ifs at eq ⊢ <;> simpa only [map_sum, map_mul, map_one, map_zero] using eq

end PEqualNP.Outside.L_lib_28385_aux

theorem PEqualNP.Outside.L_lib_28385 :
    (∀ (R : Type) [CommSemiring R] (d e p q : ℕ),
    PEqualNP.TensorRank.HasRankLE (PEqualNP.TensorRank.matMulTensor R d) p →
    PEqualNP.TensorRank.HasRankLE (PEqualNP.TensorRank.matMulTensor R e) q →
    PEqualNP.TensorRank.HasRankLE (PEqualNP.TensorRank.matMulTensor R (d * e)) (p * q)) ∧
(∀ (R : Type) [CommSemiring R] (d p k : ℕ),
    PEqualNP.TensorRank.HasRankLE (PEqualNP.TensorRank.matMulTensor R d) p →
    PEqualNP.TensorRank.HasRankLE (PEqualNP.TensorRank.matMulTensor R (d ^ k)) (p ^ k)) ∧
(∀ (R : Type) [CommRing R] (k : ℕ),
    PEqualNP.TensorRank.HasRankLE (PEqualNP.TensorRank.matMulTensor R (2 ^ k)) (7 ^ k)) := by
  refine ⟨PEqualNP.Outside.L_lib_28385_aux.times, PEqualNP.Outside.L_lib_28385_aux.power, ?_⟩
  intro R _ k
  exact PEqualNP.Outside.L_lib_28385_aux.power R 2 7 k (PEqualNP.Outside.L_lib_28385_aux.two R)
