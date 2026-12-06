import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26096_aux

open scoped BigOperators

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def SameSign (A B : Mat n) :=
  ∀ i j, (A i j > 0 ↔ B i j > 0) ∧ (A i j < 0 ↔ B i j < 0)

def signedTerm (A : Mat n) (s : Equiv.Perm (Fin n)) : ℝ :=
  (Equiv.Perm.sign s : ℤ) * (∏ i, A (s i) i)

def weightPerm (A : Mat n) (s : Equiv.Perm (Fin n)) (t : ℝ) : Mat n :=
  fun i j => if i=s j then t*A i j else A i j

def hasOnlySigns (A : Mat n) :=
  ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1

lemma term_le (A : Mat n) (hA : hasOnlySigns A)
    (s p : Equiv.Perm (Fin n)) (t : ℝ) (ht : 1 ≤ t) (h : p ≠ s) :
    |signedTerm (weightPerm A s t) p| ≤ t^(n-1) := by
  classical
  have absA (i j : Fin n) : |A i j| ≤ 1 := by rcases hA i j with e | e | e <;> rw [e] <;> norm_num
  obtain ⟨j,hj⟩ : ∃ j, p j ≠ s j := by
    by_contra! hn
    exact h (Equiv.ext hn)
  have h1 : |(↑↑(Equiv.Perm.sign p) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]
  unfold signedTerm
  rw [abs_mul, h1, one_mul, Finset.abs_prod]
  calc
    ∏ i : Fin n, |weightPerm A s t (p i) i| ≤
        ∏ i : Fin n, (if i=j then 1 else t) := by
      refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg (weightPerm A s t (p i) i)) ?_
      intro i _
      by_cases e : i=j
      · subst i
        simp [weightPerm, hj, absA]
      · simp only [ite_eq_right e, weightPerm]
        split
        · rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ t)]
          simpa using mul_le_mul_of_nonneg_left (absA (p i) i) (by linarith : 0 ≤ t)
        · exact (absA _ _).trans ht
    _ = t^(n-1) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      simp only [ite_true, mul_one]
      calc
        ∏ i ∈ (Finset.univ.erase j), (if i=j then 1 else t) =
            ∏ _ ∈ (Finset.univ.erase j), t := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [ite_eq_right (Finset.mem_erase.mp hi).1]
        _ = t^(n-1) := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]

lemma term_main (A : Mat n) (s : Equiv.Perm (Fin n)) (t : ℝ) :
    signedTerm (weightPerm A s t) s = t^n * signedTerm A s := by
  simp only [signedTerm, weightPerm, ite_true, Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

lemma expand (A : Mat n) : A.det = ∑ s, signedTerm A s := by
  simp only [Matrix.det_apply',signedTerm]

lemma sign_values (A : Mat n) (hs : hasOnlySigns A) (p : Equiv.Perm (Fin n)) :
    signedTerm A p = 0 ∨ signedTerm A p = 1 ∨ signedTerm A p = -1 := by
  classical
  have hm (s : Finset (Fin n)) : (∏ i ∈ s, A (p i) i) = 0 ∨
      (∏ i ∈ s, A (p i) i) = 1 ∨ (∏ i ∈ s, A (p i) i) = -1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases hs (p a) a with hh | hh | hh <;> rcases ih with e | e | e <;> rw [hh,e] <;> norm_num
  unfold signedTerm
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e <;>
    rcases hm Finset.univ with f | f | f <;> simp [e,f]

lemma dominant (A : Mat n) (hs : hasOnlySigns A) (s : Equiv.Perm (Fin n))
    (hn : 0 < n) (u : ℝ) (hu : |u| = 1) (h : signedTerm A s = u) :
    ∃ B : Mat n, SameSign A B ∧ 0 < u * B.det := by
  classical
  let T : ℝ := (Finset.univ : Finset (Equiv.Perm (Fin n))).card + 2
  have hT : 1 ≤ T := by dsimp [T]; nlinarith [Nat.cast_nonneg (α := ℝ) (Finset.univ : Finset (Equiv.Perm (Fin n))).card]
  let B := weightPerm A s T
  refine ⟨B,?_,?_⟩
  · intro i j
    by_cases e : i=s j
    · change (A i j > 0 ↔ (if i=s j then T*A i j else _) > 0) ∧
        (A i j < 0 ↔ (if i=s j then T*A i j else _) < 0)
      rw [ite_eq_left e]
      constructor <;> constructor <;> intro hh <;> nlinarith [hT]
    · simp [B,weightPerm,e]
  · have he : B.det = signedTerm B s +
        ∑ p ∈ (Finset.univ.erase s), signedTerm B p := by
      rw [expand, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    have hest : |∑ p ∈ (Finset.univ.erase s), signedTerm B p| ≤
        ((Finset.univ.erase s : Finset (Equiv.Perm (Fin n))).card : ℝ) * T^(n-1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ ∈ (Finset.univ.erase s), T^(n-1) := by
          apply Finset.sum_le_sum
          intro p hp
          exact term_le A hs s p T hT (Finset.mem_erase.mp hp).1
        _ = _ := by simp
    have hsz : ((Finset.univ.erase s : Finset (Equiv.Perm (Fin n))).card : ℝ) < T := by
      have hh : (Finset.univ.erase s : Finset (Equiv.Perm (Fin n))).card ≤
          (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_le_card (Finset.erase_subset _ _)
      have hh' : ((Finset.univ.erase s : Finset (Equiv.Perm (Fin n))).card : ℝ) ≤
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).card : ℝ) := by exact_mod_cast hh
      change ((Finset.univ.erase s).card : ℝ) <
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).card : ℝ)+2
      linarith
    have hp : 0 < T^(n-1) := by positivity
    have hpow : T^n = T^(n-1) * T := by
      conv_lhs => rw [show n = n-1+1 by omega]
      rw [pow_succ]
    have mainE : signedTerm B s = T^n * u := by rw [term_main,h]
    rw [he,mainE,hpow]
    have hneg := abs_le.mp hest
    rcases (abs_eq (show 0 ≤ (1:ℝ) by norm_num)).mp hu with he | he <;>
      rw [he] <;> nlinarith [mul_lt_mul_of_pos_right hsz hp]

def WeightRigid (A : Mat n) :=
  ∀ B : Mat n, SameSign A B → B.det ≠ 0

lemma sign_rigid (A : Mat n) (hs : hasOnlySigns A) (hn : 0<n)
    (rigid : WeightRigid A) :
    (∃ s : Equiv.Perm (Fin n), signedTerm A s ≠ 0) ∧
    ∀ s t : Equiv.Perm (Fin n), signedTerm A s ≠ 0 → signedTerm A t ≠ 0 →
      signedTerm A s = signedTerm A t := by
  classical
  have R := rigid A (by intro i j; simp)
  constructor
  · by_contra! hz
    apply R
    rw [expand]
    simp [hz]
  · intro s t hs₀ ht₀
    by_contra D
    have ha : |signedTerm A s|=1 := by
      rcases sign_values A hs s with e | e | e
      · contradiction
      · simp [e]
      · simp [e]
    have hb : |signedTerm A t|=1 := by
      rcases sign_values A hs t with e | e | e
      · contradiction
      · simp [e]
      · simp [e]
    have posneg (s t : Equiv.Perm (Fin n)) (ha : signedTerm A s = 1) (hb : signedTerm A t = -1) :
        False := by
      obtain ⟨B,hB,BD⟩ := dominant A hs s hn 1 (by norm_num) ha
      obtain ⟨C,hC,CD⟩ := dominant A hs t hn (-1) (by norm_num) hb
      let M (u : ℝ) : Mat n := fun i j => (1-u)*C i j + u*B i j
      have hcont : Continuous (fun u => (M u).det) := by
        simp only [expand]
        unfold signedTerm M
        fun_prop
      have m0 : M 0 = C := by ext i j; simp [M]
      have m1 : M 1 = B := by ext i j; simp [M]
      have z : (0:ℝ) ∈ Set.Icc (M 0).det (M 1).det :=
        ⟨by rw [m0]; linarith, by rw [m1]; linarith⟩
      obtain ⟨v,hv,eq⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
        hcont.continuousOn z
      refine rigid _ (fun i j => ?_) eq
      obtain ⟨h0,h1⟩ := hv
      have hzero (X : Mat n) (hx : SameSign A X) (e : A i j = 0) : X i j = 0 := by
        obtain ⟨pos,neg⟩ := hx i j
        rw [e] at pos neg
        exact le_antisymm (not_lt.mp (pos.not.mp (lt_irrefl _)))
          (not_lt.mp (neg.not.mp (lt_irrefl _)))
      rcases hs i j with h | h | h
      · simp [h,M,hzero B hB h,hzero C hC h]
      · have p := (hB i j).1.mp (by linarith)
        have q := (hC i j).1.mp (by linarith)
        have z : 0 < M v i j := by
          change 0 < (1-v)*C i j+v*B i j
          by_cases hv : v=0
          · simpa [hv] using q
          · have a := mul_nonneg (sub_nonneg.mpr h1) q.le
            have b := mul_pos (lt_of_le_of_ne h0 (Ne.symm hv)) p
            linarith
        rw [h]
        constructor <;> constructor <;> intro he <;> linarith
      · have p := (hB i j).2.mp (by linarith)
        have q := (hC i j).2.mp (by linarith)
        have z : M v i j < 0 := by
          change (1-v)*C i j+v*B i j < 0
          by_cases hv : v=0
          · simpa [hv] using q
          · have a := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) q.le
            have b := mul_neg_of_pos_of_neg (lt_of_le_of_ne h0 (Ne.symm hv)) p
            linarith
        rw [h]
        constructor <;> constructor <;> intro he <;> linarith
    rcases sign_values A hs s with e | e | e <;>
      rcases sign_values A hs t with f | f | f
    all_goals first | contradiction | exact D (e.trans f.symm) | exact posneg s t e f | exact posneg t s f e

lemma nz_iff (A B : Mat n) (h : SameSign A B) (i j : Fin n) :
    A i j ≠ 0 ↔ B i j ≠ 0 := by
  have H := h i j
  exact (ne_iff_lt_or_gt).trans ((or_congr H.2 H.1).trans ne_iff_lt_or_gt.symm)

lemma pos_mul (A B : Mat n) (h : SameSign A B) (i j : Fin n) (e : A i j ≠ 0) :
    0 < A i j * B i j := by
  rcases lt_or_gt_of_ne e with h₁ | h₁
  · exact mul_pos_of_neg_of_neg h₁ ((h i j).2.mp h₁)
  · exact mul_pos h₁ ((h i j).1.mp h₁)

lemma rigidity (A : Mat n)
    (has : ∃ s : Equiv.Perm (Fin n), signedTerm A s ≠ 0)
    (sign : ∀ s t : Equiv.Perm (Fin n), signedTerm A s ≠ 0 → signedTerm A t ≠ 0 →
        signedTerm A s = signedTerm A t) : WeightRigid A := by
  classical
  intro B hB
  obtain ⟨r,hr⟩ := has
  let q := signedTerm A r
  have hq : q ≠ 0 := hr
  have prodSign (s : Equiv.Perm (Fin n)) : signedTerm A s = 0 ↔ signedTerm B s = 0 := by
    have hu : ((Equiv.Perm.sign s : ℤ) : ℝ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [h]
    simp only [signedTerm, mul_eq_zero, hu, false_or, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,not_not.mp ((nz_iff A B hB (s i) i).not.mp (not_not.mpr he))⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,not_not.mp ((nz_iff A B hB (s i) i).not.mpr (not_not.mpr he))⟩
  have ppos (s : Equiv.Perm (Fin n)) (hn : signedTerm A s ≠ 0) :
      0 < q * signedTerm B s := by
    have ee : q = signedTerm A s := sign r s hr hn
    rw [ee, signedTerm,signedTerm]
    have u2 : ((Equiv.Perm.sign s : ℤ) : ℝ) * (Equiv.Perm.sign s : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [h]
    have he :
        ((Equiv.Perm.sign s : ℤ) : ℝ) * (∏ i, A (s i) i) *
          (↑↑(Equiv.Perm.sign s) * ∏ i, B (s i) i) =
          (∏ i, A (s i) i) * ∏ i, B (s i) i := by
      calc
        _ = (((Equiv.Perm.sign s : ℤ) : ℝ) * (Equiv.Perm.sign s : ℤ)) *
              ((∏ i, A (s i) i) * (∏ i, B (s i) i)) := by ring
        _ = _ := by rw [u2,one_mul]
    rw [he,← Finset.prod_mul_distrib]
    apply Finset.prod_pos
    intro i hi
    apply pos_mul A B hB
    intro hz
    apply hn
    have zz : (∏ j, A (s j) j) = 0 := Finset.prod_eq_zero hi hz
    simp [signedTerm,zz]
  have sumPos : 0 < ∑ s, q * signedTerm B s := by
    apply Finset.sum_pos'
    · intro s _
      by_cases hs : signedTerm A s=0
      · rw [(prodSign s).mp hs,mul_zero]
      · exact (ppos s hs).le
    · exact ⟨r,Finset.mem_univ _,ppos r hr⟩
  rw [← Finset.mul_sum,← expand] at sumPos
  exact fun e => by simp [e] at sumPos

def Mix (A : Mat n) (b : Fin n → Bool) (i : Fin n) :=
  ∃ j k : Fin n, A i j ≠ 0 ∧ A i k ≠ 0 ∧
    (b j != decide (A i j < 0)) ≠ (b k != decide (A i k < 0))

def CriticalNAE (A : Mat n) :=
  (¬ ∃ b : Fin n → Bool, ∀ i, Mix A b i) ∧
  ∀ i : Fin n, ∃ b : Fin n → Bool, ∀ j, j ≠ i → Mix A b j

noncomputable def neighbours (A : Mat n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.biUnion fun i => Finset.univ.filter (fun j => A i j ≠ 0)

def StrictHall (A : Mat n) :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → S.card < (neighbours A S).card

lemma memNeighbours (A : Mat n) (S : Finset (Fin n)) (j : Fin n) :
    j ∈ neighbours A S ↔ ∃ i ∈ S, A i j ≠ 0 := by simp [neighbours]

lemma mixed_supported (A : Mat n) (b c : Fin n → Bool) (i : Fin n)
    (h : ∀ j, A i j ≠ 0 → b j = c j) :
    Mix A b i → Mix A c i := by
  rintro ⟨j,k,hj,hk,hn⟩
  exact ⟨j,k,hj,hk,by rwa [← h j hj,← h k hk]⟩

lemma vec_zero (B : Mat n) (x : Fin n → ℝ) (i : Fin n)
    (hx : (B.mulVec x) i = 0) (j : Fin n) (h : B i j * x j ≠ 0) :
    ∃ p q : Fin n, B i p * x p > 0 ∧ B i q * x q < 0 := by
  have hs : ∑ k, B i k * x k = 0 := hx
  have go {g : Fin n → ℝ} (hs : ∑ k, g k = 0) (h₁ : g j ≠ 0) :
      ∃ p : Fin n, 0 < g p := by
    by_contra! h
    have hh : g j < 0 := lt_of_le_of_ne (h j) h₁
    have hle : ∑ k ∈ Finset.univ.erase j, g k ≤ 0 :=
      Finset.sum_nonpos fun k _ => h k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
    linarith
  obtain ⟨p,hp⟩ := go hs h
  have hneg : ∑ k, -(B i k * x k) = 0 := by rw [Finset.sum_neg_distrib,hs,neg_zero]
  obtain ⟨q,hq⟩ := go hneg (by simpa using h)
  exact ⟨p,q,hp,by linarith⟩

lemma sign_product (a b x : ℝ) (h : (a > 0 ↔ b > 0) ∧ (a < 0 ↔ b < 0))
    (hb : b*x ≠ 0) :
    (decide (0 < x) != decide (a < 0)) = decide (0 < b*x) := by
  have hb' : b ≠ 0 := fun z => hb (by simp [z])
  have hx' : x ≠ 0 := fun z => hb (by simp [z])
  rcases lt_or_gt_of_ne hb' with hn | hp <;> rcases lt_or_gt_of_ne hx' with xn | xp
  · simp [(h.2.mpr hn),not_lt.mpr xn.le,mul_pos_of_neg_of_neg hn xn]
  · simp [(h.2.mpr hn),xp,not_lt.mpr (mul_neg_of_neg_of_pos hn xp).le]
  · simp [not_lt.mpr (h.1.mpr hp).le,not_lt.mpr xn.le,not_lt.mpr (mul_neg_of_pos_of_neg hp xn).le]
  · simp [not_lt.mpr (h.1.mpr hp).le,xp,mul_pos hp xp]

lemma kernel_mixing (A B : Mat n) (same : SameSign A B)
    {x : Fin n → ℝ} (hzero : B.mulVec x = 0) (i : Fin n)
    (touch : ∃ j, A i j ≠ 0 ∧ x j ≠ 0) :
    ∃ p q : Fin n, A i p ≠ 0 ∧ A i q ≠ 0 ∧ x p ≠ 0 ∧ x q ≠ 0 ∧
      ((decide (0 < x p) : Bool) != decide (A i p < 0)) ≠
        ((decide (0 < x q) : Bool) != decide (A i q < 0)) := by
  obtain ⟨j,hj,hx⟩ := touch
  have hz : B.mulVec x i = 0 := congrFun hzero i
  obtain ⟨p,q,hp,hq⟩ := vec_zero B x i hz j (mul_ne_zero ((nz_iff A B same i j).mp hj) hx)
  have ep := ne_of_gt hp
  have eq := ne_of_lt hq
  refine ⟨p,q,(nz_iff A B same i p).mpr (left_ne_zero_of_mul ep),
    (nz_iff A B same i q).mpr (left_ne_zero_of_mul eq),
    right_ne_zero_of_mul ep,right_ne_zero_of_mul eq,?_⟩
  rw [sign_product _ _ _ (same i p) ep,sign_product _ _ _ (same i q) eq]
  simp [hp,not_lt.mpr hq.le]

lemma critical_regular (A : Mat n) (coverage : ∀ j, ∃ i, A i j ≠ 0)
    (H : CriticalNAE A) : WeightRigid A := by
  classical
  intro B same zero
  have ni : ¬ Function.Injective B.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, zero]
    simp
  obtain ⟨v,w,eq,hn⟩ := Function.not_injective_iff.mp ni
  let x := v-w
  have xnz : x ≠ 0 := fun z => hn (sub_eq_zero.mp z)
  have hx : B.mulVec x = 0 := by rw [show x=v-w from rfl,Matrix.mulVec_sub,eq,sub_self]
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact xnz (funext h)
  obtain ⟨i,hi⟩ := coverage j
  obtain ⟨b,bs⟩ := H.2 i
  let z (k : Fin n) : Bool := if x k=0 then b k else decide (0 < x k)
  apply H.1
  refine ⟨z,?_⟩
  intro r
  by_cases h : ∃ k, A r k ≠ 0 ∧ x k ≠ 0
  · obtain ⟨p,q,hp,hq,ep,eq,ne⟩ := kernel_mixing A B same hx r h
    exact ⟨p,q,hp,hq,by simpa [z,ep,eq] using ne⟩
  · push Not at h
    refine mixed_supported A b z r (fun k hk => by simp [z,h k hk]) (bs r ?_)
    intro e
    subst r
    exact hj (h j hi)

lemma proper_subformula (A : Mat n) (S : Finset (Fin n))
    (strict : ∀ T ⊆ S, T.Nonempty → T.card < (neighbours A T).card) :
    ∃ b : Fin n → Bool, ∀ i ∈ S, Mix A b i := by
  classical
  have hall : ∀ T : Finset S, T.card ≤
      (T.biUnion (fun i : S => Finset.univ.filter (fun j => A i.val j ≠ 0))).card := by
    intro T
    by_cases emp : T.Nonempty
    · let U := T.image Subtype.val
      have ec : U.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hh := strict U (by intro i hi; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi; exact j.property) (emp.image _)
      have same : neighbours A U = T.biUnion (fun i : S =>
          Finset.univ.filter (fun j => A i.val j ≠ 0)) := by
        ext v; simp [U,neighbours]
      rw [same] at hh
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp emp]
  obtain ⟨m,hinj,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun i : S => Finset.univ.filter (fun j => A i.val j ≠ 0))).mp hall
  have hmn (i : S) : A i.val (m i) ≠ 0 := (Finset.mem_filter.mp (hm i)).2
  let assigned := (Finset.univ : Finset S).image m
  let edges (j k : Fin n) : Prop := ∃ i : S, m i=j ∧ A i.val k ≠ 0
  let reachable (j : Fin n) : Prop :=
    ∃ v : Fin n, v ∉ assigned ∧ Relation.ReflTransGen edges j v
  have reach (i : S) : reachable (m i) := by
    by_contra h
    let T : Finset S := Finset.univ.filter (fun r : S => ¬ reachable (m r))
    let U := T.image Subtype.val
    have non : T.Nonempty := ⟨i,by simp [T,h]⟩
    have hsU : U ⊆ S := by
      intro k hk; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk; exact j.property
    have hbound : neighbours A U ⊆ T.image m := by
      intro k hk
      obtain ⟨u,hu,hU⟩ := (memNeighbours A U k).mp hk
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu
      have hn : ¬ reachable (m r) := (Finset.mem_filter.mp hr).2
      have hnr : ¬ reachable k := by
        rintro ⟨j,hj,path⟩
        exact hn ⟨j,hj,Relation.ReflTransGen.head ⟨r,rfl,hU⟩ path⟩
      have hka : k ∈ assigned := by
        by_contra hf
        exact hnr ⟨k,hf,.refl⟩
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hka
      exact Finset.mem_image.mpr ⟨s,by simp [T,hnr],rfl⟩
    have lt := strict U hsU (non.image _)
    have le := Finset.card_le_card hbound
    rw [Finset.card_image_of_injective _ hinj] at le
    have ec : U.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
    omega
  let pathLen (t : ℕ) (j : Fin n) : Prop :=
    ∃ p : List (Fin n), p.length=t ∧
      (j::p).IsChain edges ∧ (p.getLastD j) ∉ assigned
  have path_exists (j : Fin n) (hj : reachable j) : ∃ t, pathLen t j := by
    obtain ⟨k,hk,r⟩ := hj
    have H (k : Fin n) (r : Relation.ReflTransGen edges j k) :
        ∃ p : List (Fin n), (j::p).IsChain edges ∧ (p.getLastD j)=k := by
      induction r with
      | refl => exact ⟨[],by simp,by simp⟩
      | @tail a b walk e ih =>
        obtain ⟨p,hp,he⟩ := ih
        have H : (j::(p++[b])).IsChain edges := by
          rw [← List.cons_append,List.isChain_append]
          refine ⟨hp,by simp,?_⟩
          intro x hx y hy
          have ex : x=a := by
            rw [← he]
            have hOpt : (j::p).getLast? = some x := by simpa using hx
            rw [List.getLast?_cons] at hOpt
            simpa only [List.getLastD_eq_getLast?] using (Option.some_inj.mp hOpt).symm
          have ey : b=y := by simpa using hy
          rwa [ex,←ey]
        exact ⟨p++[b],H,by simp⟩
    obtain ⟨p,hp,he⟩ := H k r
    exact ⟨p.length,p,rfl,hp,by rwa [he]⟩
  let good (j : Fin n) := ∃ t, pathLen t j
  let dist (j : Fin n) := if h : good j then Nat.find h else 0
  have down (i : S) : ∃ k, A i.val k ≠ 0 ∧ dist k < dist (m i) := by
    have ex : good (m i) := path_exists _ (reach i)
    obtain ⟨p,hp,hchain,he⟩ := Nat.find_spec ex
    have hdist : dist (m i)=Nat.find ex := by simp only [dist,dite_eq_left ex]
    cases p with
    | nil => exact False.elim (he (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    | cons k l =>
      have hpair : edges (m i) k ∧ (k::l).IsChain edges := List.isChain_cons_cons.mp hchain
      obtain ⟨r,hr,hk⟩ := hpair.1
      have rr := hinj hr
      subst r
      have e : pathLen l.length k := by
        refine ⟨l,rfl,hpair.2,?_⟩
        cases l with
        | nil => simpa using he
        | cons a l =>
          have nonempty : a::l ≠ [] := by simp
          have hOpt := List.getLast?_eq_some_getLast nonempty
          simpa only [List.getLastD_eq_getLast?, List.getLast?_cons_cons, hOpt,Option.getD_some] using he
      have hkGood : good k := ⟨_,e⟩
      have ll := Nat.find_min' hkGood e
      refine ⟨k,hk,?_⟩
      rw [hdist]
      simp only [dist,dite_eq_left hkGood]
      simp only [List.length_cons] at hp
      omega
  let next (i : S) := (down i).choose
  have hn (i : S) : A i.val (next i) ≠ 0 ∧ dist (next i) < dist (m i) := (down i).choose_spec
  let define (j : Fin n) (rec : ∀ k, dist k < dist j → Bool) : Bool :=
    if h : ∃ i : S, m i=j then
      let i := h.choose
      have hi : dist (next i) < dist j := h.choose_spec ▸ (hn i).2
      let a := rec (next i) hi
      (a != decide (A i.val (next i) < 0)) == decide (A i.val j < 0)
    else false
  let b := (measure dist).wf.fix define
  refine ⟨b,?_⟩
  intro i hi
  let u : S := ⟨i,hi⟩
  refine ⟨m u,next u,hmn u,(hn u).1,?_⟩
  have hex : ∃ k : S, m k=m u := ⟨u,rfl⟩
  have hx : hex.choose = u := hinj hex.choose_spec
  have hb : b (m u) = ((b (next u) != decide (A i (next u) < 0)) ==
      decide (A i (m u) < 0)) := by
    have eq : b (m u) = define (m u) (fun k _ => b k) :=
      WellFounded.fix_eq ((measure dist).wf) define (m u)
    calc
      _ = _ := eq
      _ = _ := by
        change (if h : ∃ i : S, m i=m u then
          ((b (next h.choose) != decide (A h.choose.val (next h.choose) < 0)) ==
            decide (A h.choose.val (m u)<0)) else false) = _
        rw [dite_eq_left hex]
        change ((b (next hex.choose) != decide (A hex.choose.val (next hex.choose) < 0)) ==
          decide (A hex.choose.val (m u)<0)) = _
        rw [hx]
  rw [hb]
  cases b (next u) <;> cases (decide (A i (next u) < 0)) <;>
    cases (decide (A i (m u) < 0)) <;> decide

lemma extend_mix (A : Mat n) (b : Fin n → Bool) (i : Fin n)
    (h : Mix A b i) (s : ℝ) (_hs : s>0) :
    ∃ c : Fin n → ℝ,
      (∀ j, (A i j > 0 ↔ c j > 0) ∧ (A i j < 0 ↔ c j < 0)) ∧
      ∑ j, c j * (if b j then s else -s) = 0 := by
  classical
  let csgn j := if A i j = 0 then (0:ℝ) else if A i j < 0 then -1 else 1
  let sg (j : Fin n) := if b j then (1:ℝ) else -1
  let f j := csgn j * sg j
  have two : ∃ p q, 0 < f p ∧ f q < 0 := by
    obtain ⟨p,q,hp,hq,hh⟩ := h
    have hsg (j : Fin n) (hn : A i j≠0) :
        f j = if (b j != decide (A i j < 0)) then 1 else -1 := by
      by_cases e : A i j < 0 <;> cases hB : b j <;> simp [f,csgn,sg,hn,e,hB]
    cases hp' : (b p != decide (A i p < 0)) <;> cases hq' : (b q != decide (A i q < 0))
    · rw [hp',hq'] at hh; exact False.elim (hh rfl)
    · exact ⟨q,p,by rw [hsg q hq,hq']; norm_num,by rw [hsg p hp,hp']; norm_num⟩
    · exact ⟨p,q,by rw [hsg p hp,hp']; norm_num,by rw [hsg q hq,hq']; norm_num⟩
    · rw [hp',hq'] at hh; exact False.elim (hh rfl)
  let pos := ∑ j, max (f j) 0
  let neg := ∑ j, max (-f j) 0
  have pp : 0 < pos := by
    obtain ⟨p,q,hp,hq⟩ := two
    apply Finset.sum_pos' (fun i _ => le_max_right _ _)
    exact ⟨p,Finset.mem_univ _,hp.trans_le (le_max_left _ _)⟩
  have np : 0 < neg := by
    obtain ⟨p,q,hp,hq⟩ := two
    apply Finset.sum_pos' (fun i _ => le_max_right _ _)
    exact ⟨q,Finset.mem_univ _,(neg_pos.mpr hq).trans_le (le_max_left _ _)⟩
  let weight j := if f j > 0 then neg else pos
  have hw (j : Fin n) : 0 < weight j := by
    dsimp [weight]; split <;> assumption
  refine ⟨fun j => weight j * csgn j,?_,?_⟩
  · intro j
    rcases lt_trichotomy (A i j) 0 with e | e | e
    · have e' : A i j≠0 := ne_of_lt e
      simp [csgn,e,e',neg_lt_zero.mpr (hw j),not_lt.mpr (hw j).le,
        not_lt.mpr e.le]
    · simp [e,csgn]
    · have e' : A i j≠0 := ne_of_gt e
      simp [csgn,e,e',hw j,not_lt.mpr e.le,not_lt.mpr (hw j).le]
  · have tf (j : Fin n) : (if b j then s else -s)=s * sg j := by
      cases hb : b j <;> simp [sg,hb]
    have hsplit (j : Fin n) : weight j * f j =
        neg * max (f j) 0 - pos * max (-f j) 0 := by
      by_cases v : 0 < f j
      · simp [weight,v,max_eq_left v.le,max_eq_right (neg_nonpos.mpr v.le)]
      · simp [weight,v,max_eq_right (not_lt.mp v),max_eq_left (neg_nonneg.mpr (not_lt.mp v))]
    calc
      _ = ∑ j, s * (weight j * f j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [tf]
        change weight j * csgn j * (s * sg j) = s * (weight j * (csgn j * sg j))
        ring
      _ = s * (neg * pos - pos * neg) := by
        simp only [hsplit,← Finset.mul_sum, Finset.sum_sub_distrib, pos, neg]
      _ = 0 := by ring

lemma no_good_of_regular (A : Mat n) (hn : 0 < n) (reg : WeightRigid A) :
    ¬ ∃ b : Fin n → Bool, ∀ i, Mix A b i := by
  classical
  rintro ⟨b,h⟩
  have one := fun i => extend_mix A b i (h i) 1 (by norm_num)
  choose R hR eq using one
  let B : Mat n := R
  let x : Fin n → ℝ := fun i => if b i then 1 else -1
  have he : B.mulVec x = 0 := by
    funext i
    exact eq i
  have Bnz := reg B hR
  have inj : Function.Injective B.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr Bnz))
  have e : x = 0 := inj (he.trans (Matrix.mulVec_zero B).symm)
  let i : Fin n := ⟨0,hn⟩
  have hh : x i = 0 := congrFun e i
  cases hb : b i <;> simp [x,hb] at hh

lemma critical_hall (A : Mat n) (coverage : ∀ j, ∃ i, A i j ≠ 0)
    (H : CriticalNAE A) : StrictHall A := by
  classical
  intro S hS proper
  by_contra! hsmall
  let V := neighbours A S
  obtain ⟨r,hr⟩ : ∃ i : Fin n, i ∉ S := by
    by_contra! h
    exact proper (Finset.eq_univ_of_forall h)
  obtain ⟨b,hb⟩ := H.2 r
  have rows : ∀ i : Fin n, ∃ B : Fin n → ℝ,
      (∀ j, (A i j > 0 ↔ B j > 0) ∧ (A i j < 0 ↔ B j < 0)) ∧
      (i ∈ S → ∑ j, B j * (if b j then 1 else -1) = 0) := by
    intro i
    by_cases hii : i ∈ S
    · obtain ⟨c,hc,eq⟩ := extend_mix A b i (hb i (fun e => hr (e ▸ hii))) 1 (by norm_num)
      exact ⟨c,hc,fun _ => eq⟩
    · exact ⟨A i,by intro; simp,fun h => (hii h).elim⟩
  choose B hB sum0 using rows
  let B₀ : Mat n := B
  have detN := critical_regular A coverage H B₀ hB
  have existsMatch : ∃ p : Equiv.Perm (Fin n), signedTerm B₀ p ≠ 0 := by
    by_contra! nz
    apply detN
    rw [expand]
    simp [nz]
  obtain ⟨s,hs⟩ := existsMatch
  let matchRow : Fin n → Fin n := s.symm
  have matchNZ (i : Fin n) : B i (matchRow i) ≠ 0 := by
    intro hz
    apply hs
    have ez : (∏ j, B₀ (s j) j)=0 := by
      apply Finset.prod_eq_zero (i := matchRow i) (Finset.mem_univ _)
      simpa [matchRow] using hz
    simp [signedTerm,ez]
  have ms : S.image matchRow ⊆ V := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact (memNeighbours A S _).mpr ⟨i,hi,(nz_iff A B hB _ _).mpr (matchNZ i)⟩
  have same : S.image matchRow = V := by
    apply Finset.eq_of_subset_of_card_le ms
    rw [Finset.card_image_of_injective _ s.symm.injective]
    exact hsmall
  have re (j : Fin n) : s j∈S ↔ j∈V := by
    constructor
    · intro h
      exact ms (Finset.mem_image.mpr ⟨s j,h,by simp [matchRow]⟩)
    · intro h
      obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp (same.symm ▸ h)
      have he : i=s j := by simpa [matchRow] using congrArg s eq
      simpa [←he] using hi
  let K : Matrix V V ℝ := fun i j => B (s i.val) j.val
  let x : V → ℝ := fun j => if b j.val then 1 else -1
  have Kzero : K.mulVec x = 0 := by
    funext i
    change ∑ j : V, B (s i.val) j.val * x j = 0
    have full := sum0 (s i.val) ((re _).mpr i.property)
    rw [← full]
    have z (j : Fin n) (h : j∉V) : B (s i.val) j=0 := by
      by_contra hh
      exact h ((memNeighbours A S _).mpr
        ⟨s i.val,(re _).mpr i.property,(nz_iff A B hB _ _).mpr hh⟩)
    calc
      _ = ∑ j ∈ V, (B (s i.val) j * if b j then 1 else -1) := by
        exact (Finset.sum_subtype V (p := fun j => j∈V)
          (fun _ => Iff.rfl) (fun j => B (s i.val) j * if b j then 1 else -1)).symm
      _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by rw [z j hj,zero_mul])
  have Ksing : K.det = 0 := by
    by_contra e
    have hinj : Function.Injective K.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr e))
    have eq : x=0 := hinj (Kzero.trans (Matrix.mulVec_zero K).symm)
    obtain ⟨i,hi⟩ := hS
    have bnd := ms (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    have cv : x ⟨matchRow i,bnd⟩ = 0 := congrFun eq _
    cases h : b (matchRow i) <;> simp [x,h] at cv
  have Msing : (Matrix.submatrix B₀ s id).det = 0 := by
    let v := (Finset.univ : Finset (Fin n)) \ V
    let e : V ⊕ v ≃ Fin n :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i => if h : i∈V then Sum.inl ⟨i,h⟩ else
          Sum.inr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩
        left_inv := by
          rintro (i|i)
          · simp [i.property]
          · simp [(Finset.mem_sdiff.mp i.property).2]
        right_inv := by intro i; by_cases h : i∈V <;> simp [h] }
    have z : ∀ i : V, ∀ j : v, B (s i.val) j.val = 0 := by
      intro i j
      by_contra hh
      exact (Finset.mem_sdiff.mp j.property).2 ((memNeighbours A S j.val).mpr
        ⟨s i.val,(re _).mpr i.property,(nz_iff A B hB _ _).mpr hh⟩)
    let M := B₀.submatrix s id
    let U := M.submatrix e e
    let BL : Matrix v V ℝ := fun i j => B (s i.val) j.val
    let BR : Matrix v v ℝ := fun i j => B (s i.val) j.val
    have hBlock : U = Matrix.fromBlocks K 0 BL BR := by
      ext (i|i) (j|j)
      · rfl
      · exact z i j
      · rfl
      · rfl
    have dU : U.det = 0 := by rw [hBlock, Matrix.det_fromBlocks_zero₁₂, Ksing,zero_mul]
    simpa only [U,Matrix.det_submatrix_equiv_self] using dU
  have q := Matrix.det_permute s B₀
  rw [Msing] at q
  apply detN
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simpa [h,eq_comm] using q

lemma pattern_iff (A : Mat n) (hs : hasOnlySigns A) (hn : 0<n)
    (coverage : ∀ j, ∃ i, A i j ≠ 0) :
    CriticalNAE A ↔ StrictHall A ∧
      (∃ s : Equiv.Perm (Fin n), signedTerm A s ≠ 0) ∧
      ∀ s t : Equiv.Perm (Fin n), signedTerm A s ≠ 0 → signedTerm A t ≠ 0 →
        signedTerm A s = signedTerm A t := by
  classical
  constructor
  · intro H
    exact ⟨critical_hall A coverage H, sign_rigid A hs hn (critical_regular A coverage H)⟩
  · rintro ⟨hS,he,hsigns⟩
    refine ⟨no_good_of_regular A hn (rigidity A he hsigns), ?_⟩
    intro i
    let S : Finset (Fin n) := Finset.univ.erase i
    have proper : ∀ T ⊆ S, T.Nonempty → T.card < (neighbours A T).card := by
      intro T hT hNe
      apply hS T hNe
      intro e
      exact (Finset.notMem_erase i _) (hT (e ▸ Finset.mem_univ i))
    obtain ⟨b,hb⟩ := proper_subformula A S proper
    exact ⟨b,fun j hj => hb j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)⟩

def len (C : List (List ℕ)) (c : ℕ) := (C.getD c []).length
def lit (C : List (List ℕ)) (c p : ℕ) := (C.getD c []).getD p 0
def nae (C : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) :=
  ∃ p < len C c, ∃ q < len C c,
    (A (lit C c p / 2) != (lit C c p % 2 == 1)) ≠
      (A (lit C c q / 2) != (lit C c q % 2 == 1))
def vars (C : List (List ℕ)) (S : Finset ℕ) :=
  S.biUnion (fun c => (Finset.range (len C c)).image (fun p => lit C c p / 2))
def entry (C : List (List ℕ)) (c v : ℕ) : ℤ :=
  ∑ p ∈ Finset.range (len C c),
    if lit C c p / 2 = v then (if lit C c p % 2 = 0 then (1:ℤ) else -1) else 0
def term (C : List (List ℕ)) (s : Equiv.Perm (Fin n)) : ℤ :=
  ∏ i, entry C i.val (s i).val

def matrix (C : List (List ℕ)) (n : ℕ) : Mat n :=
  fun i j => entry C i.val j.val

def Valid (C : List (List ℕ)) :=
  ∀ c < C.length, ∀ p < len C c,
    lit C c p / 2 < C.length ∧ ∀ q < p, lit C c q/2 ≠ lit C c p/2

lemma entry_at {C : List (List ℕ)} (h : Valid C) {c p : ℕ}
    (hc : c < C.length) (hp : p < len C c) :
    entry C c (lit C c p/2) = if lit C c p%2=0 then 1 else -1 := by
  classical
  have u (q : ℕ) (hq : q < len C c) (hq' : q ≠ p) :
      lit C c q/2 ≠ lit C c p/2 := by
    rcases lt_or_gt_of_ne hq' with lt | gt
    · exact (h c hc p hp).2 q lt
    · exact ((h c hc q hq).2 p gt).symm
  unfold entry
  rw [Finset.sum_eq_single p]
  · simp
  · intro q hq hq'
    simp only [ite_eq_right (u q (Finset.mem_range.mp hq) hq')]
  · simp [hp]

lemma support {C : List (List ℕ)} (h : Valid C) {c v : ℕ} (hc : c < C.length) :
    entry C c v ≠ 0 ↔ ∃ p < len C c, lit C c p/2=v := by
  classical
  constructor
  · intro nz
    by_contra! h0
    apply nz
    unfold entry
    apply Finset.sum_eq_zero
    intro p hp
    exact ite_eq_right (h0 p (Finset.mem_range.mp hp))
  · rintro ⟨p,hp,rfl⟩
    rw [entry_at h hc hp]
    split <;> norm_num

lemma matrixSigns {C : List (List ℕ)} (h : Valid C) : hasOnlySigns (matrix C C.length) := by
  intro i j
  by_cases hz : entry C i.val j.val = 0
  · exact Or.inl (by change (entry C i.val j.val : ℝ)=0; simp [hz])
  · obtain ⟨p,hp,hj⟩ := (support h i.isLt).mp hz
    apply Or.inr
    change ((entry C i.val j.val : ℤ) : ℝ) = 1 ∨ ((entry C i.val j.val : ℤ) : ℝ) = -1
    rw [←hj,entry_at h i.isLt hp]
    split <;> norm_num

lemma lit_reflect (C : List (List ℕ)) (h : Valid C) (c : Fin C.length)
    (p : ℕ) (hp : p < len C c.val) :
    decide (matrix C C.length c ⟨lit C c.val p/2,(h _ c.isLt _ hp).1⟩ < 0) =
      (lit C c.val p%2==1) := by
  have ht : lit C c.val p%2=0 ∨ lit C c.val p%2=1 := by omega
  change decide ((entry C c.val (lit C c.val p/2) : ℝ) < 0) = _
  rw [entry_at h c.isLt hp]
  rcases ht with ht | ht <;> simp [ht]

lemma fullMix (C : List (List ℕ)) (h : Valid C) (A : ℕ → Bool) (i : Fin C.length) :
    Mix (matrix C C.length) (fun j => A j.val) i ↔ nae C A i.val := by
  classical
  constructor
  · rintro ⟨j,k,hj,hk,hh⟩
    have hn (r : Fin C.length) (ne : matrix C C.length i r ≠ 0) :
        entry C i.val r.val ≠ 0 := fun hz => ne (by change (entry C i.val r.val : ℝ)=0; simp [hz])
    obtain ⟨p,hp,hpj⟩ := (support h i.isLt).mp (hn j hj)
    obtain ⟨q,hq,hqk⟩ := (support h i.isLt).mp (hn k hk)
    have jEq : j = ⟨lit C i.val p/2,(h _ i.isLt _ hp).1⟩ := Fin.ext hpj.symm
    have kEq : k = ⟨lit C i.val q/2,(h _ i.isLt _ hq).1⟩ := Fin.ext hqk.symm
    rw [jEq,kEq,lit_reflect C h i p hp,lit_reflect C h i q hq] at hh
    exact ⟨p,hp,q,hq,hh⟩
  · rintro ⟨p,hp,q,hq,hne⟩
    refine ⟨⟨_,(h _ i.isLt _ hp).1⟩,⟨_,(h _ i.isLt _ hq).1⟩,?_⟩
    constructor
    · change (entry C i.val (lit C i.val p/2) : ℝ) ≠ 0
      exact_mod_cast ((support h i.isLt).mpr ⟨p,hp,rfl⟩)
    constructor
    · change (entry C i.val (lit C i.val q/2) : ℝ) ≠ 0
      exact_mod_cast ((support h i.isLt).mpr ⟨q,hq,rfl⟩)
    rw [lit_reflect C h i p hp,lit_reflect C h i q hq]
    exact hne

lemma crit_reflect (C : List (List ℕ)) (h : Valid C) :
    CriticalNAE (matrix C C.length) ↔
      (¬ ∃ A : ℕ → Bool, ∀ c < C.length, nae C A c) ∧
        (∀ c < C.length, ∃ A : ℕ → Bool, ∀ d < C.length, d ≠ c → nae C A d) := by
  classical
  let expand (b : Fin C.length → Bool) (j : ℕ) := if hj : j < C.length then b ⟨j,hj⟩ else false
  have norm (b : Fin C.length → Bool) : (fun i : Fin C.length => expand b i.val) = b := by
    ext i
    simp [expand,i.isLt]
  constructor
  · rintro ⟨bad,tiny⟩
    constructor
    · rintro ⟨A,hA⟩
      exact bad ⟨fun j => A j.val, fun c => (fullMix C h A c).mpr (hA c.val c.isLt)⟩
    · intro c hc
      obtain ⟨b,hb⟩ := tiny ⟨c,hc⟩
      refine ⟨expand b,fun d hd ne => (fullMix C h (expand b) ⟨d,hd⟩).mp ?_⟩
      rw [norm b]
      exact hb ⟨d,hd⟩ (fun e => ne (congrArg Fin.val e))
  · rintro ⟨bad,tiny⟩
    constructor
    · rintro ⟨b,hb⟩
      apply bad
      refine ⟨expand b,fun c hc => (fullMix C h (expand b) ⟨c,hc⟩).mp ?_⟩
      rw [norm b]
      exact hb ⟨c,hc⟩
    · intro c
      obtain ⟨A,hA⟩ := tiny c.val c.isLt
      exact ⟨fun j => A j.val,fun d hd => (fullMix C h A d).mpr
        (hA d.val d.isLt fun eq => hd (Fin.ext eq))⟩

lemma prop_hall (C : List (List ℕ)) (h : Valid C) :
    StrictHall (matrix C C.length) ↔
      ∀ S : Finset ℕ, S ⊆ Finset.range C.length → S.Nonempty →
        S ≠ Finset.range C.length → S.card < (vars C S).card := by
  classical
  let co : Fin C.length ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have same (T : Finset (Fin C.length)) :
      (neighbours (matrix C C.length) T).map co = vars C (T.map co) := by
    ext v
    simp only [Finset.mem_map,memNeighbours,vars,Finset.mem_biUnion,Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨j,⟨i,hi,hij⟩,rfl⟩
      have ne : entry C i.val j.val ≠ 0 := fun hz => hij (by change (entry C i.val j.val:ℝ)=0; simp [hz])
      exact ⟨i.val,⟨i,hi,rfl⟩,(support h i.isLt).mp ne⟩
    · rintro ⟨i,⟨k,hk,rfl⟩,p,hp,rfl⟩
      refine ⟨⟨_,(h _ k.isLt _ hp).1⟩, ⟨k,hk,?_⟩,rfl⟩
      change (entry C k.val (lit C k.val p/2):ℝ) ≠ 0
      exact_mod_cast ((support h k.isLt).mpr ⟨p,hp,rfl⟩)
  have hallEq (T : Finset (Fin C.length)) :
      (neighbours (matrix C C.length) T).card = (vars C (T.map co)).card := by
    rw [←same,Finset.card_map]
  have univEq : (Finset.univ : Finset (Fin C.length)).map co = Finset.range C.length := by
    ext v
    simp [co, Finset.mem_map,Finset.mem_range]
    exact ⟨fun ⟨j,eq⟩ => eq ▸ j.isLt,fun hv => ⟨⟨v,hv⟩,rfl⟩⟩
  constructor
  · intro Hall S hSub hNe proper
    let T : Finset (Fin C.length) := Finset.univ.filter fun i => i.val ∈ S
    have ht : T.map co = S := by
      ext v
      simp only [T,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨a,ha,rfl⟩; exact ha
      · intro hv; exact ⟨⟨v,Finset.mem_range.mp (hSub hv)⟩,hv,rfl⟩
    have z := Hall T (by obtain ⟨v,hv⟩ := hNe; exact ⟨⟨v,Finset.mem_range.mp (hSub hv)⟩,by simp [T,hv]⟩)
      (fun eq => proper (ht.symm.trans (eq ▸ univEq)))
    rw [hallEq,ht] at z
    simpa [←ht] using z
  · intro H T hNe hProper
    have le : T.map co ⊆ Finset.range C.length := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_range.mpr i.isLt
    have pr : T.map co ≠ Finset.range C.length :=
      fun he => hProper (Finset.map_injective co (he.trans univEq.symm))
    have z := H (T.map co) le hNe.map pr
    rw [←hallEq,Finset.card_map] at z
    exact z

lemma signed_reflect (C : List (List ℕ)) (s : Equiv.Perm (Fin C.length)) :
    signedTerm (matrix C C.length) s =
      (((Equiv.Perm.sign s.symm : ℤ) * term C s.symm : ℤ) : ℝ) := by
  classical
  have eq : Equiv.Perm.sign s.symm = Equiv.Perm.sign s := Equiv.Perm.sign_inv s
  simp only [signedTerm, term, Int.cast_mul,Int.cast_prod,matrix,eq]
  congr 1
  exact (Fintype.prod_equiv s (fun i => (entry C (s i).val i.val : ℝ))
    (fun j => (entry C j.val (s.symm j).val : ℝ)) (by intro i; simp))

lemma exist_reflect (C : List (List ℕ)) :
    (∃ s : Equiv.Perm (Fin C.length), signedTerm (matrix C C.length) s ≠ 0) ↔
      (∃ s : Equiv.Perm (Fin C.length), term C s ≠ 0) := by
  have non (s : Equiv.Perm (Fin C.length)) :
      signedTerm (matrix C C.length) s ≠ 0 ↔ term C s.symm ≠ 0 := by
    rw [signed_reflect,ne_eq,Int.cast_eq_zero,mul_eq_zero]
    simp
  constructor
  · rintro ⟨s,h⟩; exact ⟨s.symm,(non s).mp h⟩
  · rintro ⟨s,h⟩; exact ⟨s.symm,(non s.symm).mpr h⟩

lemma signs_reflect (C : List (List ℕ)) :
    (∀ s t : Equiv.Perm (Fin C.length), signedTerm (matrix C C.length) s ≠ 0 →
      signedTerm (matrix C C.length) t ≠ 0 →
      signedTerm (matrix C C.length) s = signedTerm (matrix C C.length) t) ↔
    (∀ s t : Equiv.Perm (Fin C.length), term C s ≠ 0 → term C t ≠ 0 →
      ((Equiv.Perm.sign s : ℤˣ) : ℤ) * term C s =
        ((Equiv.Perm.sign t : ℤˣ) : ℤ) * term C t) := by
  have non (s : Equiv.Perm (Fin C.length)) :
      signedTerm (matrix C C.length) s ≠ 0 ↔ term C s.symm ≠ 0 := by
    rw [signed_reflect,ne_eq,Int.cast_eq_zero,mul_eq_zero]
    simp
  constructor
  · intro H s t hs ht
    have r := H s.symm t.symm ((non s.symm).mpr hs) ((non t.symm).mpr ht)
    rw [signed_reflect,signed_reflect] at r
    exact_mod_cast r
  · intro H s t hs ht
    rw [signed_reflect,signed_reflect]
    exact_mod_cast H s.symm t.symm ((non s).mp hs) ((non t).mp ht)

theorem formal_characterization (C : List (List ℕ)) (h : Valid C)
    (occ : ∀ v < C.length, ∃ c < C.length, ∃ p < len C c, lit C c p/2=v)
    (hn : 0 < C.length) :
    (((¬ ∃ A : ℕ → Bool, ∀ c < C.length, nae C A c) ∧
      (∀ c < C.length, ∃ A : ℕ → Bool, ∀ d < C.length, d ≠ c → nae C A d)) ↔
     ((∀ S : Finset ℕ, S ⊆ Finset.range C.length → S.Nonempty → S ≠ Finset.range C.length →
       S.card < (vars C S).card) ∧
      (∃ s : Equiv.Perm (Fin C.length), term C s ≠ 0) ∧
      (∀ s t : Equiv.Perm (Fin C.length), term C s ≠ 0 → term C t ≠ 0 →
        ((Equiv.Perm.sign s : ℤˣ) : ℤ) * term C s =
          ((Equiv.Perm.sign t : ℤˣ) : ℤ) * term C t))) := by
  have covering (j : Fin C.length) : ∃ i : Fin C.length, matrix C C.length i j ≠ 0 := by
    obtain ⟨c,hc,p,hp,hEq⟩ := occ j.val j.isLt
    refine ⟨⟨c,hc⟩,?_⟩
    change (entry C c j.val : ℝ) ≠ 0
    exact_mod_cast ((support h hc).mpr ⟨p,hp,hEq⟩)
  exact (crit_reflect C h).symm.trans ((pattern_iff _ (matrixSigns h) hn covering).trans
    (and_congr (prop_hall C h) (and_congr (exist_reflect C) (signs_reflect C))))

end PEqualNP.Outside.L_lib_26096_aux

theorem PEqualNP.Outside.L_lib_26096 :
    ∀ (Cl : List (List ℕ)) (n : ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let vars : Finset ℕ → Finset ℕ := fun S => S.biUnion (fun c => (Finset.range (len c)).image (fun p => lit c p / 2))
  let a : ℕ → ℕ → ℤ := fun c v =>
    ∑ p ∈ Finset.range (len c), (if lit c p / 2 = v then (if lit c p % 2 = 0 then (1 : ℤ) else -1) else 0)
  let term : Equiv.Perm (Fin n) → ℤ := fun s => ∏ i : Fin n, a i.val (s i).val
  (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → (lit c p / 2 < n ∧ (∀ q : ℕ, q < p → lit c q / 2 ≠ lit c p / 2))) →
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) →
  n = m →
  0 < n →
  (((¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) ∧
    (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d)) ↔
   ((∀ S : Finset ℕ, S ⊆ Finset.range m → S.Nonempty → S ≠ Finset.range m → S.card < (vars S).card) ∧
    (∃ s : Equiv.Perm (Fin n), term s ≠ 0) ∧
    (∀ s t : Equiv.Perm (Fin n), term s ≠ 0 → term t ≠ 0 →
       ((Equiv.Perm.sign s : ℤˣ) : ℤ) * term s = ((Equiv.Perm.sign t : ℤˣ) : ℤ) * term t))) := by
  intro Cl n
  dsimp only
  intro h occ eq hn
  subst n
  exact PEqualNP.Outside.L_lib_26096_aux.formal_characterization Cl h occ hn
