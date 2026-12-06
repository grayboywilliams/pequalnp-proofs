import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28386_aux

open PEqualNP.TensorRank

theorem rankOfFactors {K I J : Type} [CommRing K] [Nontrivial K] [Fintype J]
    {r : ℕ} (M : Matrix I J K) (u : Fin r → I → K) (v : Fin r → J → K)
    (h : ∀ i j, M i j = ∑ t : Fin r, u t i * v t j) : M.rank ≤ r := by
  let A : Matrix I (Fin r) K := Matrix.of fun i t => u t i
  let B : Matrix (Fin r) J K := Matrix.of fun t j => v t j
  have he : M = A * B := by
    ext i j
    simpa only [A,B,Matrix.mul_apply,Matrix.of_apply] using h i j
  rw [he]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using A.rank_le_card_width)

theorem flattens {K : Type} [CommRing K] [Nontrivial K] {a b c r : ℕ}
    {T : Tensor3 K a b c} (h : HasRankLE T r) :
    Matrix.rank (Matrix.of fun (i : Fin a) (p : Fin b × Fin c) => T i p.1 p.2) ≤ r ∧
    Matrix.rank (Matrix.of fun (j : Fin b) (p : Fin a × Fin c) => T p.1 j p.2) ≤ r ∧
    Matrix.rank (Matrix.of fun (k : Fin c) (p : Fin a × Fin b) => T p.1 p.2 k) ≤ r := by
  obtain ⟨u,v,w,rfl⟩ := h
  refine ⟨rankOfFactors _ u (fun t p => v t p.1 * w t p.2) ?_,
    rankOfFactors _ v (fun t p => u t p.1 * w t p.2) ?_,
    rankOfFactors _ w (fun t p => u t p.1 * v t p.2) ?_⟩
  · intro i p
    simp only [Matrix.of_apply,rankOneSum,mul_assoc]
  · intro j p
    simp only [Matrix.of_apply,rankOneSum]
    apply Finset.sum_congr rfl
    intro t _
    ring
  · intro k p
    simp only [Matrix.of_apply,rankOneSum]
    apply Finset.sum_congr rfl
    intro t _
    ring

theorem indexRank {R : Type} [CommSemiring R] {a b c a' b' c' r : ℕ}
    {T : Tensor3 R a b c} (f : Fin a' → Fin a) (g : Fin b' → Fin b) (h : Fin c' → Fin c)
    (hr : HasRankLE T r) :
    HasRankLE (fun i j k => T (f i) (g j) (h k)) r := by
  obtain ⟨u,v,w,rfl⟩ := hr
  exact ⟨fun t i => u t (f i),fun t j => v t (g j),fun t k => w t (h k),rfl⟩

theorem sumRank {R : Type} [CommSemiring R] {a b c r s : ℕ}
    {T T' : Tensor3 R a b c} (ht : HasRankLE T r) (ht' : HasRankLE T' s) :
    HasRankLE (fun i j k => T i j k + T' i j k) (r+s) := by
  obtain ⟨u,v,w,rfl⟩ := ht
  obtain ⟨u',v',w',rfl⟩ := ht'
  let U (t : Fin r ⊕ Fin s) := Sum.elim u u' t
  let V (t : Fin r ⊕ Fin s) := Sum.elim v v' t
  let W (t : Fin r ⊕ Fin s) := Sum.elim w w' t
  refine ⟨fun t => U (finSumFinEquiv.symm t),fun t => V (finSumFinEquiv.symm t),
    fun t => W (finSumFinEquiv.symm t),?_⟩
  funext i j k
  let G (t : Fin r ⊕ Fin s) := U t i * V t j * W t k
  change (∑ t : Fin (r+s), G (finSumFinEquiv.symm t)) =
    (∑ x : Fin r, G (Sum.inl x)) + (∑ y : Fin s, G (Sum.inr y))
  rw [Equiv.sum_comp finSumFinEquiv.symm G, Fintype.sum_sum_type]

theorem prodRank {R : Type} [CommSemiring R] {a b c a' b' c' r s : ℕ}
    {T : Tensor3 R a b c} {T' : Tensor3 R a' b' c'} (ht : HasRankLE T r)
    (ht' : HasRankLE T' s) :
    HasRankLE
      (fun (i : Fin (a*a')) (j : Fin (b*b')) (k : Fin (c*c')) =>
        T (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm k).1 *
        T' (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm k).2) (r*s) := by
  obtain ⟨u,v,w,rfl⟩ := ht
  obtain ⟨u',v',w',rfl⟩ := ht'
  let e : Fin r × Fin s ≃ Fin (r*s) := finProdFinEquiv
  let U (t : Fin r × Fin s) (i : Fin (a*a')) :=
    u t.1 (finProdFinEquiv.symm i).1 * u' t.2 (finProdFinEquiv.symm i).2
  let V (t : Fin r × Fin s) (j : Fin (b*b')) :=
    v t.1 (finProdFinEquiv.symm j).1 * v' t.2 (finProdFinEquiv.symm j).2
  let W (t : Fin r × Fin s) (k : Fin (c*c')) :=
    w t.1 (finProdFinEquiv.symm k).1 * w' t.2 (finProdFinEquiv.symm k).2
  refine ⟨fun t => U (e.symm t),fun t => V (e.symm t),fun t => W (e.symm t),?_⟩
  funext i j k
  let G (t : Fin r × Fin s) := U t i * V t j * W t k
  let A (t : Fin r) :=
    u t (finProdFinEquiv.symm i).1 * v t (finProdFinEquiv.symm j).1 * w t (finProdFinEquiv.symm k).1
  let B (t : Fin s) :=
    u' t (finProdFinEquiv.symm i).2 * v' t (finProdFinEquiv.symm j).2 * w' t (finProdFinEquiv.symm k).2
  change (∑ t : Fin (r*s), G (e.symm t)) = (∑ x, A x) * ∑ y, B y
  rw [Equiv.sum_comp e.symm G,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  dsimp [G,U,V,W,A,B]
  ring

theorem diagonalRank {K : Type} [CommRing K] [Nontrivial K] (n r : ℕ) :
    HasRankLE (fun (i j k : Fin n) => if i = j ∧ j = k then (1 : K) else 0) r ↔ n ≤ r := by
  let T (i j k : Fin n) : K := if i = j ∧ j = k then 1 else 0
  change HasRankLE T r ↔ n ≤ r
  constructor
  · intro h
    let M : Matrix (Fin n) (Fin n × Fin n) K := Matrix.of fun i p => T i p.1 p.2
    have hin : M.submatrix id (fun j : Fin n => (j,j)) = (1 : Matrix (Fin n) (Fin n) K) := by
      ext i j
      simp [M,T,Matrix.submatrix,Matrix.one_apply]
    have le := Matrix.rank_submatrix_le M id (fun j : Fin n => (j,j))
    rw [hin,Matrix.rank_one,Fintype.card_fin] at le
    exact le.trans (flattens h).1
  · intro h
    let δ (t i : Fin n) : K := if t = i then 1 else 0
    have hn : HasRankLE T n := by
      refine ⟨δ,δ,δ,?_⟩
      funext i j k
      by_cases hkj : k = j
      · subst k
        simp [rankOneSum,T,δ,ite_mul,mul_ite,eq_comm]
      · have hjk : j ≠ k := fun e => hkj e.symm
        simp [rankOneSum,T,δ,ite_mul,mul_ite,hkj,hjk]
    have hz : HasRankLE (fun (_ _ _ : Fin n) => (0 : K)) (r-n) :=
      ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,by funext i j k; simp [rankOneSum]⟩
    simpa only [add_zero,Nat.add_sub_of_le h] using sumRank hn hz

end PEqualNP.Outside.L_lib_28386_aux

theorem PEqualNP.Outside.L_lib_28386 :
    (∀ (K : Type) [CommRing K] [Nontrivial K] (a b c r : ℕ) (T : PEqualNP.TensorRank.Tensor3 K a b c),
    PEqualNP.TensorRank.HasRankLE T r →
    Matrix.rank (Matrix.of fun (i : Fin a) (p : Fin b × Fin c) => T i p.1 p.2) ≤ r ∧
    Matrix.rank (Matrix.of fun (j : Fin b) (p : Fin a × Fin c) => T p.1 j p.2) ≤ r ∧
    Matrix.rank (Matrix.of fun (k : Fin c) (p : Fin a × Fin b) => T p.1 p.2 k) ≤ r) ∧
(∀ (K : Type) [CommRing K] [Nontrivial K] (n r : ℕ),
    (PEqualNP.TensorRank.HasRankLE (fun (i j k : Fin n) => if i = j ∧ j = k then (1 : K) else 0) r ↔ n ≤ r)) ∧
(∀ (R : Type) [CommSemiring R] (a b c a' b' c' r : ℕ) (T : PEqualNP.TensorRank.Tensor3 R a b c)
    (f : Fin a' → Fin a) (g : Fin b' → Fin b) (h : Fin c' → Fin c),
    PEqualNP.TensorRank.HasRankLE T r →
    PEqualNP.TensorRank.HasRankLE (fun (i : Fin a') (j : Fin b') (k : Fin c') => T (f i) (g j) (h k)) r) ∧
(∀ (R : Type) [CommSemiring R] (a b c r s : ℕ) (T T' : PEqualNP.TensorRank.Tensor3 R a b c),
    PEqualNP.TensorRank.HasRankLE T r → PEqualNP.TensorRank.HasRankLE T' s →
    PEqualNP.TensorRank.HasRankLE (fun (i : Fin a) (j : Fin b) (k : Fin c) => T i j k + T' i j k) (r + s)) ∧
(∀ (R : Type) [CommSemiring R] (a b c a' b' c' r s : ℕ) (T : PEqualNP.TensorRank.Tensor3 R a b c)
    (T' : PEqualNP.TensorRank.Tensor3 R a' b' c'),
    PEqualNP.TensorRank.HasRankLE T r → PEqualNP.TensorRank.HasRankLE T' s →
    PEqualNP.TensorRank.HasRankLE
      (fun (i : Fin (a * a')) (j : Fin (b * b')) (k : Fin (c * c')) =>
        T (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm k).1 *
        T' (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm k).2) (r * s)) := by
  open PEqualNP.Outside.L_lib_28386_aux in
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro K _ _ a b c r T h
    exact flattens h
  · intro K _ _ n r
    exact diagonalRank n r
  · intro R _ a b c a' b' c' r T f g h hr
    exact indexRank f g h hr
  · intro R _ a b c r s T T' h h'
    exact sumRank h h'
  · intro R _ a b c a' b' c' r s T T' h h'
    exact prodRank h h'
