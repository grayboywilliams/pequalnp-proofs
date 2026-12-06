import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25602_aux

open Finset

def fc (L j : ℕ) : ℕ := 2^(L/2+j)+2^(L/2-j)
def bc (B j : ℕ) : ℕ := 2^(B+1+j)+2^(B-j)
def pq (j : ℕ) := j*(j+1)

theorem full_diff {B j : ℕ} (h : j < B) :
    (fc (2*B) (j+1):ℤ)-(fc (2*B) j:ℤ) = (2:ℤ)^(B+j)-(2:ℤ)^(B-j-1) := by
  unfold fc
  push_cast
  rw [show 2*B/2=B by omega,show B+(j+1)=B+j+1 by omega,pow_succ,
    show B-(j+1)=B-j-1 by omega]
  conv_lhs => arg 2; arg 2; rw [show B-j=B-j-1+1 by omega,pow_succ]
  ring

theorem erased_diff {B j : ℕ} (h : j < B) :
    (bc B (j+1):ℤ)-(bc B j:ℤ) = (2:ℤ)^(B+1+j)-(2:ℤ)^(B-j-1) := by
  unfold bc
  push_cast
  rw [show B+1+(j+1)=B+1+j+1 by omega,pow_succ,
    show B-(j+1)=B-j-1 by omega]
  conv_lhs => arg 2; arg 2; rw [show B-j=B-j-1+1 by omega,pow_succ]
  ring

theorem increasing {B : ℕ} {f : ℕ → ℝ} (h : ∀ i, i+1 < B → f i<f (i+1)) :
    StrictMonoOn f (Set.Iio B) := by
  intro i hi j hj hij
  change j < B at hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · subst i; exact h j hj
    · exact (ih (by omega) (by omega)).trans (h j hj)

theorem decreasing {B : ℕ} {f : ℕ → ℝ} (h : ∀ i < B,f (i+1)<f i) :
    StrictAntiOn f (Set.Iic B) := by
  intro i hi j hj hij
  change j≤B at hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · subst i; exact h j (by omega)
    · exact (h j (by omega)).trans (ih (by omega) (by omega))

theorem secant {B : ℕ} (F Q : ℕ → ℝ) (C : ℝ) (a : ℕ) (haB : a≤B)
    (hLo : ∀ i < a, F (i+1)-F i < C*(Q (i+1)-Q i))
    (hHi : ∀ i < B, a ≤ i → C*(Q (i+1)-Q i) < F (i+1)-F i)
    (j : ℕ) (hj : j ≤ B) :
    C*(Q j-Q a) ≤ F j-F a ∧ (C*(Q j-Q a)=F j-F a ↔ j=a) := by
  let g (i : ℕ) := F i-C*Q i
  have hL : ∀ i < a, g (i+1)<g i := by
    intro i hi
    have h := hLo i hi
    dsimp [g]
    linarith only [h,mul_sub C (Q (i+1)) (Q i)]
  have hU : ∀ i < B, a ≤ i → g i<g (i+1) := by
    intro i hi h
    have he := hHi i hi h
    dsimp [g]
    linarith only [he,mul_sub C (Q (i+1)) (Q i)]
  have gt : j≠a → g a<g j := by
    intro hne
    rcases lt_or_gt_of_ne hne with h|h
    · have hh : ∀ i < a, g a<g i := by
        intro i hi
        have hdec : StrictAntiOn g (Set.Iic a) :=
          decreasing hL
        exact hdec (show i≤a from hi.le) (show a≤a from le_rfl) hi
      exact hh j h
    · have hh : ∀ i, a < i → i ≤ B → g a<g i := by
        intro i
        induction i with
        | zero => omega
        | succ i ih =>
          intro hi hiB
          by_cases he : a=i
          · subst i
            exact hU a (by omega) le_rfl
          · exact (ih (by omega) (by omega)).trans (hU i (by omega) (by omega))
      exact hh j h hj
  by_cases he : j=a
  · subst j
    simp
  · have hh := gt he
    have h' : C*(Q j-Q a)<F j-F a := by
      dsimp [g] at hh
      linarith only [hh,mul_sub C (Q j) (Q a)]
    exact ⟨h'.le,iff_of_false h'.ne he⟩

theorem slope_full {B j : ℕ} (h : j+1 < B) :
    ((fc (2*B) (j+1):ℝ)-(fc (2*B) j:ℝ))/(2*j+1) <
    ((fc (2*B) (j+2):ℝ)-(fc (2*B) (j+1):ℝ))/(2*(j+1)+1) := by
  have h₀ : j < B := by omega
  have l : (fc (2*B) (j+1):ℝ)-(fc (2*B) j:ℝ) = (2:ℝ)^(B+j)-(2:ℝ)^(B-j-1) := by
    exact_mod_cast full_diff h₀
  have r : (fc (2*B) (j+2):ℝ)-(fc (2*B) (j+1):ℝ) =
      (2:ℝ)^(B+(j+1))-(2:ℝ)^(B-(j+1)-1) := by exact_mod_cast full_diff h
  rw [l,r,show B+(j+1)=B+j+1 by omega,pow_succ,
    show B-j-1=(B-(j+1)-1)+1 by omega,pow_succ]
  let X := (2:ℝ)^(B+j)
  let Y := (2:ℝ)^(B-(j+1)-1)
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  push_cast
  change (X-Y*2)*(2*((j:ℝ)+1)+1)<(X*2-Y)*(2*(j:ℝ)+1)
  have hX : 0<X := by positivity
  have hY : 0<Y := by positivity
  by_cases hj : j=0
  · have hXY : X = 4*Y := by
      dsimp [X,Y]
      rw [show B+j=(B-(j+1)-1)+2 by omega,pow_add]
      norm_num [mul_comm]
    norm_num [hj,hXY]
    linarith only [hY]
  · have hj' : (1:ℝ)≤j := by exact_mod_cast (show 1≤j by omega)
    have hZ : 0 ≤ ((2:ℝ)*j-1)*X := mul_nonneg (by linarith) hX.le
    have hY' : 0 < ((2:ℝ)*j+5)*Y := mul_pos (by positivity) hY
    nlinarith only [hZ,hY']

theorem slope_erase {B j : ℕ} (h : j+1 < B) :
    ((bc B (j+1):ℝ)-(bc B j:ℝ))/(2*(j+1)) <
    ((bc B (j+2):ℝ)-(bc B (j+1):ℝ))/(2*(j+2)) := by
  have h₀ : j < B := by omega
  have l : (bc B (j+1):ℝ)-(bc B j:ℝ) = (2:ℝ)^(B+1+j)-(2:ℝ)^(B-j-1) := by
    exact_mod_cast erased_diff h₀
  have r : (bc B (j+2):ℝ)-(bc B (j+1):ℝ) =
      (2:ℝ)^(B+1+(j+1))-(2:ℝ)^(B-(j+1)-1) := by exact_mod_cast erased_diff h
  rw [l,r,show B+1+(j+1)=B+1+j+1 by omega,pow_succ,
    show B-j-1=(B-(j+1)-1)+1 by omega,pow_succ]
  let X := (2:ℝ)^(B+1+j)
  let Y := (2:ℝ)^(B-(j+1)-1)
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  push_cast
  change (X-Y*2)*(2*((j:ℝ)+2))<(X*2-Y)*(2*((j:ℝ)+1))
  have hX : 0≤(j:ℝ)*X := by positivity
  have hY : 0<Y := by positivity
  have hY' : 0≤(j:ℝ)*Y := by positivity
  nlinarith only [hX,hY,hY']

theorem full_math {B a : ℕ} (ha : 0<a) (hab : a < B) :
    ∃ C : ℝ, ∀ j ≤ B,
      C*((j:ℝ)^2-(a:ℝ)^2) ≤ (fc (2*B) j:ℝ)-(fc (2*B) a:ℝ) ∧
      (C*((j:ℝ)^2-(a:ℝ)^2) = (fc (2*B) j:ℝ)-(fc (2*B) a:ℝ) ↔ j=a) := by
  let F (j : ℕ) : ℝ := fc (2*B) j
  let Q (j : ℕ) := (j:ℝ)^2
  let slope (j : ℕ) := (F (j+1)-F j)/(Q (j+1)-Q j)
  have hQ (j : ℕ) : Q (j+1)-Q j=2*(j:ℝ)+1 := by simp [Q]; ring
  have hInc : StrictMonoOn slope (Set.Iio B) := by
    apply increasing
    intro j hj
    unfold slope
    rw [hQ,hQ]
    simpa [F] using slope_full (B:=B) hj
  let C := (slope (a-1)+slope a)/2
  have hAS : slope (a-1)<slope a := hInc (show a-1 < B by omega) hab (by omega)
  refine ⟨C,secant F Q C a hab.le ?_ ?_⟩
  · intro j hj
    apply (div_lt_iff₀ (show 0<Q (j+1)-Q j by rw [hQ]; positivity)).mp
    change slope j < C
    have hj' : slope j ≤ slope (a-1) := hInc.monotoneOn (hj.trans hab) (show a-1 < B by omega) (by omega)
    dsimp [C]
    linarith
  · intro j hj hja
    apply (lt_div_iff₀ (show 0<Q (j+1)-Q j by rw [hQ]; positivity)).mp
    change C<slope j
    have hj' : slope a ≤ slope j := hInc.monotoneOn hab hj hja
    dsimp [C]
    linarith

theorem erase_math {B a : ℕ} (ha : a < B) :
    ∃ C : ℝ, ∀ j ≤ B,
      C*((pq j:ℝ)-(pq a:ℝ)) ≤ (bc B j:ℝ)-(bc B a:ℝ) ∧
      (C*((pq j:ℝ)-(pq a:ℝ)) = (bc B j:ℝ)-(bc B a:ℝ) ↔ j=a ∨ j=a+1) := by
  let F (j : ℕ) : ℝ := bc B j
  let Q (j : ℕ) : ℝ := pq j
  let slope (j : ℕ) := (F (j+1)-F j)/(Q (j+1)-Q j)
  have hQ (j : ℕ) : Q (j+1)-Q j=2*((j:ℝ)+1) := by simp [Q,pq]; ring
  have hInc : StrictMonoOn slope (Set.Iio B) := by
    apply increasing
    intro j hj
    unfold slope
    rw [hQ,hQ]
    simpa [F,Nat.cast_add,add_assoc,show (1:ℝ)+1=2 by norm_num] using slope_erase (B:=B) hj
  let C := slope a
  let g (j : ℕ) := F j-C*Q j
  have haeq : g a=g (a+1) := by
    have h := div_mul_cancel₀ (F (a+1)-F a) (show Q (a+1)-Q a≠0 by rw [hQ]; positivity)
    change C*(Q (a+1)-Q a)=_ at h
    dsimp [g]
    linarith only [h,mul_sub C (Q (a+1)) (Q a)]
  have hL (j : ℕ) (hj : j < a) : g (j+1)<g j := by
    have h := (div_lt_iff₀ (show 0<Q (j+1)-Q j by rw [hQ]; positivity)).mp
      (hInc (hj.trans ha) ha hj)
    dsimp [g]
    linarith only [h,mul_sub C (Q (j+1)) (Q j)]
  have hU (j : ℕ) (hj : j < B) (ha' : a < j) : g j<g (j+1) := by
    have h := (lt_div_iff₀ (show 0<Q (j+1)-Q j by rw [hQ]; positivity)).mp (hInc ha hj ha')
    dsimp [g]
    linarith only [h,mul_sub C (Q (j+1)) (Q j)]
  refine ⟨C,fun j hj => ?_⟩
  have hgt (he : j≠a ∧ j≠a+1) : g a<g j := by
    by_cases hj' : j<a
    · have hdec : StrictAntiOn g (Set.Iic a) := decreasing hL
      exact hdec (show j≤a from hj'.le) (show a≤a from le_rfl) hj'
    · have hh : ∀ i, a+1 < i → i ≤ B → g (a+1)<g i := by
        intro i
        induction i with
        | zero => omega
        | succ i ih =>
          intro hi hiB
          by_cases h : i=a+1
          · subst i
            exact hU _ (by omega) (by omega)
          · exact (ih (by omega) (by omega)).trans (hU _ (by omega) (by omega))
      exact lt_of_eq_of_lt haeq (hh j (by omega) hj)
  by_cases he : j=a ∨ j=a+1
  · have hEq : g a=g j := by rcases he with rfl|rfl; exact rfl; exact haeq
    have hE : C*(Q j-Q a)=F j-F a := by
      dsimp [g] at hEq
      linarith only [hEq,mul_sub C (Q j) (Q a)]
    exact ⟨hE.le,iff_of_true hE he⟩
  · have ht := hgt (by simpa only [not_or] using he)
    have hE : C*(Q j-Q a)<F j-F a := by
      dsimp [g] at ht
      linarith only [ht,mul_sub C (Q j) (Q a)]
    exact ⟨hE.le,iff_of_false hE.ne he⟩

abbrev Bit := ZMod 2
abbrev Addr (n : ℕ) := Finset (Fin n)
abbrev Vec (n : ℕ) := Fin n → Bit

def sign (x : Bit) : ℤ := if x=0 then 1 else -1
theorem sign_mul : ∀ a b, sign (a+b)=sign a*sign b := by decide +kernel
theorem sign_sq : ∀ a, sign a ^ 2 = 1 := by decide +kernel
theorem sign_vals : ∀ a, sign a=1 ∨ sign a=-1 := by decide +kernel
theorem bit_cancel : ∀ a b : Bit, a+b=0 ↔ a=b := by decide +kernel

def bits {n : ℕ} (a : Addr n) : Vec n := fun i => if i∈a then 1 else 0
def subsetOf {n : ℕ} (f : Vec n) : Addr n := univ.filter (fun i => f i=1)

theorem bits_subset {n : ℕ} (f : Vec n) : bits (subsetOf f)=f := by
  funext i
  have he : ∀ b : Bit, (if b=1 then 1 else 0)=b := by decide +kernel
  simpa [bits,subsetOf] using he (f i)

theorem subset_bits {n : ℕ} (a : Addr n) : subsetOf (bits a)=a := by
  ext i
  by_cases h : i∈a <;> simp [bits,subsetOf,h]

def bitEquiv (n : ℕ) : Addr n ≃ Vec n :=
  ⟨bits,subsetOf,subset_bits,bits_subset⟩

theorem addr_card (n : ℕ) : Fintype.card (Addr n)=2^n := by
  rw [Fintype.card_congr (bitEquiv n),Fintype.card_fun,Fintype.card_fin]
  simp

def dot {n : ℕ} (a b : Vec n) : Bit := ∑ i, a i*b i

theorem dot_add {n : ℕ} (a b c : Vec n) : dot (a+b) c=dot a c+dot b c := by
  simp [dot,add_mul,sum_add_distrib]

theorem dot_sym {n : ℕ} (a b : Vec n) : dot a b=dot b a := by
  simp only [dot,mul_comm]

theorem dot_zero {n : ℕ} (a : Vec n) : dot a 0=0 := by simp [dot]

theorem inter_dot {n : ℕ} (a b : Addr n) :
    dot (bits a) (bits b)=((a∩b).card:Bit) := by
  have h :
      (∑ i : Fin n, if i∈a∩b then (1:Bit) else 0) = ((a∩b).card:Bit) := by
    rw [sum_boole,Finset.filter_mem_eq_inter,univ_inter]
  rw [←h]
  apply sum_congr rfl
  intro i _
  by_cases ha : i∈a <;> by_cases hb : i∈b <;> simp [bits,ha,hb]

theorem cast_parity (n : ℕ) : (n:Bit)= (if n%2=1 then 1 else 0) := by
  have he : (n:Bit)=((n%2:ℕ):Bit) := (ZMod.natCast_mod n 2).symm
  rw [he]
  have hb : n%2<2 := Nat.mod_lt _ (by decide)
  interval_cases hx : n%2 <;> simp [hx]

def phase {n : ℕ} (a b : Addr n) : ℤ := sign (dot (bits a) (bits b))

theorem phase_sq {n : ℕ} (a b : Addr n) : phase a b ^ 2=1 := sign_sq _
theorem phase_vals {n : ℕ} (a b : Addr n) : phase a b=1 ∨ phase a b=-1 := sign_vals _

theorem moment_zero {n : ℕ} (w : Vec n) (hw : w≠0) :
    ∑ x : Vec n, sign (dot w x)=0 := by
  obtain ⟨i,hi⟩ : ∃ i, w i≠0 := by
    by_contra! h
    exact hw (funext h)
  let b : Vec n := Pi.single i 1
  have hb : dot w b=1 := by
    unfold dot b
    rw [sum_eq_single i]
    · simp
      have h : ∀ z : Bit, z≠0 → z=1 := by decide +kernel
      exact h _ hi
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  let T : Vec n ≃ Vec n := Equiv.addRight b
  have hs := Equiv.sum_comp T (fun x => sign (dot w x))
  change (∑ x : Vec n, sign (dot w (x+b)))=(∑ x : Vec n, sign (dot w x)) at hs
  have hh (x : Vec n) : dot w (x+b)=dot w x+1 :=
    calc
      _ = dot (x+b) w := dot_sym _ _
      _ = dot x w+dot b w := dot_add .. 
      _ = _ := by rw [dot_sym x w,dot_sym b w,hb]
  simp only [hh,sign_mul,show sign 1=(-1:ℤ) by decide, mul_neg, mul_one, sum_neg_distrib] at hs
  linarith

theorem orth {n : ℕ} (a b : Addr n) :
    (∑ u : Addr n,phase a u*phase b u)=(if a=b then (2:ℤ)^n else 0) := by
  classical
  simp only [phase,←sign_mul,←dot_add]
  rw [←Equiv.sum_comp (bitEquiv n).symm]
  simp only [bitEquiv,Equiv.coe_fn_symm_mk,bits_subset]
  by_cases h : a=b
  · subst b
    have he : bits a+bits a=0 := by
      funext i
      have hh : ∀ x : Bit, x+x=0 := by decide +kernel
      exact hh _
    rw [he,if_pos rfl]
    simp [dot,sign,Fintype.card_fun]
  · rw [if_neg h]
    apply moment_zero
    intro he
    have hc : bits a=bits b := funext (fun i => (bit_cancel _ _).mp (congrFun he i))
    exact h ((bitEquiv n).injective hc)

def walsh {n : ℕ} (w : Addr n → ℤ) (u : Addr n) := ∑ a, w a*phase a u

theorem parseval {n : ℕ} (w : Addr n → ℤ) :
    (∑ u, walsh w u ^ 2)=(2:ℤ)^n*∑ a,(w a)^2 := by
  classical
  calc
    _ = ∑ u : Addr n, ∑ a : Addr n, ∑ b : Addr n, (w a*w b)*(phase a u*phase b u) := by
      apply sum_congr rfl
      intro u _
      rw [walsh,pow_two,sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      exact sum_congr rfl (fun b _ => by ring)
    _ = ∑ a : Addr n, ∑ b : Addr n, (w a*w b)*(if a=b then (2:ℤ)^n else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [←mul_sum,orth]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      rw [sum_eq_single a]
      · simp [pow_two,mul_comm]
      · intro b _ h
        simp [Ne.symm h]
      · simp

noncomputable def dist {n : ℕ} (Z P : Finset (Addr n)) (u : Addr n) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (Z.filter (fun x => decide (x∈P) ≠ decide ((x∩u).card % 2=1))).card

noncomputable def weight {n : ℕ} (P : Finset (Addr n)) (a : Addr n) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  sign (if a∈P then 1 else 0)

noncomputable def corr {n : ℕ} (Z P : Finset (Addr n)) (u : Addr n) :=
  ∑ a∈Z, weight P a * phase a u

theorem signs_dist (p q : Prop) [Decidable p] [Decidable q]
    [Decidable (decide p ≠ decide q)] :
    sign (if p then 1 else 0)*sign (if q then 1 else 0) =
      1-2*(if decide p ≠ decide q then (1:ℤ) else 0) := by
  by_cases hp : p <;> by_cases hq : q <;>
    simp only [hp,hq,if_true,if_false,decide_true,decide_false] <;> norm_num [sign]

theorem signs_dist' (p q : Prop) (dp dp' : Decidable p) (dq dq' : Decidable q)
    (de : Decidable (@decide p dp' ≠ @decide q dq')) :
    sign (@ite Bit p dp 1 0)*sign (@ite Bit q dq 1 0) =
      1-2*(@ite ℤ (@decide p dp' ≠ @decide q dq') de 1 0) := by
  cases Subsingleton.elim dp dp'
  cases Subsingleton.elim dq dq'
  exact @signs_dist p q dp dq de

theorem inter_match {n : ℕ} (a b : Addr n) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
     a∩b) = a∩b := by
  let f (d : DecidableEq (Fin n)) :=
    letI : DecidableEq (Fin n) := d
    a∩b
  exact congrArg f (Subsingleton.elim
    (fun i j : Fin n => Classical.propDecidable (i=j)) (inferInstance : DecidableEq (Fin n)))

theorem corr_dist {n : ℕ} (Z P : Finset (Addr n)) (u : Addr n) :
    corr Z P u = (Z.card:ℤ)-2*(dist Z P u:ℤ) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have h (a : Addr n) : weight P a*phase a u =
      1-2*(if decide (a∈P) ≠ decide ((a∩u).card % 2=1) then (1:ℤ) else 0) := by
    unfold weight phase
    rw [inter_dot,cast_parity]
    simp only [inter_match]
    apply signs_dist'
  unfold corr
  simp_rw [h,Finset.sum_sub_distrib,←mul_sum,←sum_filter]
  simp [dist]

theorem weight_sq {n : ℕ} (P : Finset (Addr n)) (x : Addr n) : weight P x^2=1 := sign_sq _

theorem parseval_corr {n : ℕ} (Z P : Finset (Addr n)) :
    (∑ u, corr Z P u ^ 2)=(2:ℤ)^n*(Z.card:ℤ) := by
  classical
  let w (x : Addr n) := if x∈Z then weight P x else 0
  have h (u : Addr n) : corr Z P u=walsh w u := by
    unfold corr walsh w
    simp_rw [ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [h,parseval]
  congr 1
  simp_rw [w,ite_pow,weight_sq,zero_pow (by decide : 2≠0),←sum_filter,filter_mem_eq_inter,univ_inter]
  simp

def halfIndex (h : ℕ) : Fin h ⊕ Fin h ≃ Fin (2*h) :=
  finSumFinEquiv.trans (finCongr (by omega))

def halves (h : ℕ) : Vec (2*h) ≃ Vec h × Vec h :=
  (Equiv.arrowCongr (halfIndex h).symm (Equiv.refl Bit)).trans
    (Equiv.sumArrowEquivProdArrow (Fin h) (Fin h) Bit)

theorem dot_halves {h : ℕ} (x u : Vec (2*h)) :
    dot x u = dot (halves h x).1 (halves h u).1 + dot (halves h x).2 (halves h u).2 := by
  unfold dot
  rw [←Equiv.sum_comp (halfIndex h),Fintype.sum_sum_type]
  rfl

noncomputable def bent (h : ℕ) : Finset (Addr (2*h)) :=
  univ.filter (fun a => dot (halves h (bits a)).1 (halves h (bits a)).2=1)

theorem bit_one_cases : ∀ q : Bit, q=0 ∨ q=1 := by decide +kernel
theorem bit_double : ∀ q : Bit, q+q=0 := by decide +kernel

theorem bent_corr (h : ℕ) (u : Addr (2*h)) :
    corr univ (bent h) u ^ 2=((2:ℤ)^h)^2 := by
  let U := (halves h (bits u)).1
  let V := (halves h (bits u)).2
  let E := (bitEquiv (2*h)).trans (halves h)
  have w (a : Addr (2*h)) : weight (bent h) a = sign (dot (E a).1 (E a).2) := by
    unfold weight
    rw [show a∈bent h ↔ dot (E a).1 (E a).2=1 by simp [bent,E,bitEquiv]]
    rcases bit_one_cases (dot (E a).1 (E a).2) with h₀|h₁
    · rw [h₀,if_neg (by decide : (0:Bit)≠1)]
    · rw [h₁,if_pos rfl]
  have ph (a : Addr (2*h)) : phase a u = sign (dot (E a).1 U+dot (E a).2 V) := by
    change sign (dot (bits a) (bits u))=_
    rw [dot_halves]
    rfl
  have he : corr univ (bent h) u = sign (dot V U)*(2:ℤ)^h := by
    unfold corr
    simp_rw [w,ph,←sign_mul]
    rw [←Equiv.sum_comp E.symm,Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    have hh (x y : Vec h) :
        sign (dot x y+(dot x U+dot y V)) = sign (dot x U)*sign (dot (x+V) y) := by
      rw [←sign_mul,dot_add,dot_sym V y]
      congr 1
      abel
    simp_rw [hh,←mul_sum]
    rw [sum_eq_single V]
    · have hz : V+V=0 := by
        funext i
        exact bit_double _
      rw [hz]
      simp [dot,sign,Fintype.card_fun]
    · intro x _ hx
      have hn : x+V≠0 := by
        intro he
        exact hx (funext fun i => (bit_cancel _ _).mp (congrFun he i))
      have he := moment_zero (x+V) hn
      exact (congrArg (sign (dot x U) * ·) he).trans (mul_zero _)
    · simp
  rw [he,mul_pow,sign_sq,one_mul]

theorem sum_affine {A : Type} [Fintype A] (F Q : A → ℝ) (C B : ℝ)
    (h : ∀ x, B+C*Q x≤F x) :
    (Fintype.card A:ℝ)*B+C*(∑ x,Q x) ≤ ∑ x,F x ∧
    ((∑ x,F x) = (Fintype.card A:ℝ)*B+C*(∑ x,Q x) ↔ ∀ x, F x=B+C*Q x) := by
  classical
  have hsum : (∑ x : A, (B+C*Q x))=(Fintype.card A:ℝ)*B+C*(∑ x,Q x) := by
    rw [sum_add_distrib,←mul_sum]
    simp
  rw [←hsum]
  refine ⟨sum_le_sum (fun x _ => h x),?_⟩
  constructor
  · intro he x
    by_contra hn
    have hlt : B+C*Q x<F x := lt_of_le_of_ne (h x) (Ne.symm hn)
    exact (ne_of_lt (sum_lt_sum (fun x _ => h x) ⟨x,mem_univ x,hlt⟩)) he.symm
  · intro h
    exact sum_congr rfl (fun x _ => h x)

noncomputable def cost {n : ℕ} (Z P : Finset (Addr n)) :=
  ∑ u : Addr n, (2^(dist Z P u)+2^(Z.card-dist Z P u) : ℕ)

theorem dist_match {n : ℕ} (Z P : Finset (Addr n)) (u : Addr n) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    (Z.filter (fun x => decide (x∈P) ≠ decide ((x∩u).card % 2=1))).card=dist Z P u := by
  rfl

theorem erase_match {n : ℕ} (s : Finset (Addr n)) (a : Addr n) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
     s.erase a) = s.erase a := by
  change @Finset.erase (Addr n) (fun a b => Classical.propDecidable (a=b)) s a=s.erase a
  congr 1
  exact Subsingleton.elim _ _

theorem insert_match {n : ℕ} (s : Finset (Addr n)) (a : Addr n) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
     insert a s) = insert a s := by
  let f (d : DecidableEq (Addr n)) :=
    letI : DecidableEq (Addr n) := d
    insert a s
  exact congrArg f (Subsingleton.elim
    (fun i j : Addr n => Classical.propDecidable (i=j)) (inferInstance : DecidableEq (Addr n)))

def pc (L a : ℕ) := (2^((L+a)/2)+2^((L-a)/2) : ℕ)
def full (N S : ℕ) := N*pc N S
def erased (N S : ℕ) :=
  (S*(S+1)/2)*pc (N-1) (S-1)+(S*(S-1)/2)*pc (N-1) (S+1)

noncomputable def Flat {n : ℕ} (N S : ℕ) (P : Finset (Addr n)) :=
  ∀ u : Addr n, 2*dist univ P u=N-S ∨ 2*dist univ P u=N+S

theorem abs_sq (a : ℤ) : (a.natAbs:ℤ)^2=a^2 := by
  rcases Int.natAbs_eq a with h|h <;> nlinarith only [congrArg (· ^ (2:ℕ)) h]

theorem abs_nat (a b : ℕ) : (a:ℤ).natAbs=b ↔ a=b := by simp

theorem abs_case (a : ℤ) (b : ℕ) : a.natAbs=b ↔ a=(b:ℤ) ∨ a=-(b:ℤ) := by
  constructor
  · intro h
    rcases Int.natAbs_eq a with h₁|h₁
    · left
      exact h₁.trans (congrArg Int.ofNat h)
    · right
      exact h₁.trans (congrArg (fun n : ℕ => -(n:ℤ)) h)
  · rintro (h|h) <;> simp [h]

theorem flat_abs {n : ℕ} (S : ℕ) (hS : S≤2^n) (P : Finset (Addr n)) :
    Flat (2^n) S P ↔ ∀ u, (corr univ P u).natAbs=S := by
  have hN : (univ : Finset (Addr n)).card=2^n := by simp [addr_card]
  constructor
  · intro h u
    have hc := corr_dist univ P u
    rw [hN] at hc
    specialize h u
    apply (abs_case _ _).mpr
    rcases h with h|h
    · left
      omega
    · right
      omega
  · intro h u
    have hc := corr_dist univ P u
    rw [hN] at hc
    rcases (abs_case _ _).mp (h u) with h₁|h₁
    · left; omega
    · right; omega

theorem dBound {n : ℕ} (Z P : Finset (Addr n)) (u : Addr n) : dist Z P u≤Z.card := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  unfold dist; exact card_filter_le _ _

theorem point_full {n B : ℕ} (Z P : Finset (Addr n)) (u : Addr n) (hZ : Z.card=2*B) :
    ∃ j≤B, (corr Z P u).natAbs=2*j ∧
      (2^(dist Z P u)+2^(Z.card-dist Z P u) : ℕ)=fc (2*B) j := by
  let d := dist Z P u
  have hD : d≤2*B := (dBound _ _ _).trans_eq hZ
  have hC := corr_dist Z P u
  rw [hZ] at hC
  change corr Z P u=(↑(2*B):ℤ)-2*(d:ℤ) at hC
  by_cases h : d≤B
  · refine ⟨B-d,by omega,?_,?_⟩
    · apply (abs_case _ _).mpr
      left
      omega
    · change (2^d+2^(Z.card-d) : ℕ)=_
      rw [fc,hZ,show 2*B/2+(B-d)=2*B-d by omega,show 2*B/2-(B-d)=d by omega,add_comm]
  · refine ⟨d-B,by omega,?_,?_⟩
    · apply (abs_case _ _).mpr
      right
      omega
    · change (2^d+2^(Z.card-d) : ℕ)=_
      rw [fc,hZ,show 2*B/2+(d-B)=d by omega,show 2*B/2-(d-B)=2*B-d by omega]

theorem point_erase {n B : ℕ} (Z P : Finset (Addr n)) (u : Addr n) (hZ : Z.card=2*B+1) :
    ∃ j≤B, (corr Z P u).natAbs=2*j+1 ∧
      (2^(dist Z P u)+2^(Z.card-dist Z P u) : ℕ)=bc B j := by
  let d := dist Z P u
  have hD : d≤2*B+1 := (dBound _ _ _).trans_eq hZ
  have hC := corr_dist Z P u
  rw [hZ] at hC
  change corr Z P u=(↑(2*B+1):ℤ)-2*(d:ℤ) at hC
  by_cases h : d≤B
  · refine ⟨B-d,by omega,?_,?_⟩
    · apply (abs_case _ _).mpr
      left
      omega
    · change (2^d+2^(Z.card-d) : ℕ)=_
      rw [bc,hZ,show B+1+(B-d)=2*B+1-d by omega,show B-(B-d)=d by omega,add_comm]
  · refine ⟨d-(B+1),by omega,?_,?_⟩
    · apply (abs_case _ _).mpr
      right
      omega
    · change (2^d+2^(Z.card-d) : ℕ)=_
      rw [bc,hZ,show B+1+(d-(B+1))=d by omega,show B-(d-(B+1))=2*B+1-d by omega]

noncomputable def J {n : ℕ} (Z P : Finset (Addr n)) (u : Addr n) := (corr Z P u).natAbs/2

theorem point_fullJ {n B : ℕ} (Z P : Finset (Addr n)) (u : Addr n) (hZ : Z.card=2*B) :
    J Z P u≤B ∧ (corr Z P u).natAbs=2*J Z P u ∧
      (2^(dist Z P u)+2^(Z.card-dist Z P u) : ℕ)=fc (2*B) (J Z P u) := by
  obtain ⟨j,hj,ha,hc⟩ := point_full Z P u hZ
  have he : J Z P u=j := by unfold J; rw [ha]; omega
  rw [he]
  exact ⟨hj,ha,hc⟩

theorem point_eraseJ {n B : ℕ} (Z P : Finset (Addr n)) (u : Addr n) (hZ : Z.card=2*B+1) :
    J Z P u≤B ∧ (corr Z P u).natAbs=2*J Z P u+1 ∧
      (2^(dist Z P u)+2^(Z.card-dist Z P u) : ℕ)=bc B (J Z P u) := by
  obtain ⟨j,hj,ha,hc⟩ := point_erase Z P u hZ
  have he : J Z P u=j := by unfold J; rw [ha]; omega
  rw [he]
  exact ⟨hj,ha,hc⟩

theorem full_opt {n N B a : ℕ} (hN : N=2^n) (hB : 2*B=N)
    (ha : 0<a) (hab : a < B) (hs : N=(2*a)^2) (P : Finset (Addr n)) :
    full N (2*a)≤cost univ P ∧ (cost univ P=full N (2*a) ↔ Flat N (2*a) P) := by
  classical
  have hK : Fintype.card (Addr n)=N := (addr_card n).trans hN.symm
  have hZ : (univ : Finset (Addr n)).card=2*B := by rw [card_univ,hK,hB]
  let j (u : Addr n) := J univ P u
  have hj (u : Addr n) := point_fullJ univ P u hZ
  have hS : (∑ u : Addr n,(j u:ℤ)^2)=(N:ℤ)*(a:ℤ)^2 := by
    have h := parseval_corr (univ : Finset (Addr n)) P
    have he (u : Addr n) : corr univ P u ^ 2 = 4*(j u:ℤ)^2 := by
      rw [←abs_sq,(hj u).2.1]
      push_cast
      ring
    simp_rw [he,←mul_sum,card_univ,hK] at h
    have hNum : (2:ℤ)^n=(N:ℤ) := by exact_mod_cast hN.symm
    rw [hNum] at h
    have hS : (N:ℤ)=(2*(a:ℤ))^2 := by exact_mod_cast hs
    nlinarith only [h,congrArg ((N:ℤ)*·) hS]
  have hSr : (∑ u : Addr n,(j u:ℝ)^2)=(N:ℝ)*(a:ℝ)^2 := by exact_mod_cast hS
  obtain ⟨C,hC⟩ := full_math ha hab
  let F (u : Addr n) : ℝ := fc (2*B) (j u)
  let Q (u : Addr n) : ℝ := (j u:ℝ)^2
  let b : ℝ := (fc (2*B) a:ℝ)-C*(a:ℝ)^2
  have hp (u : Addr n) := hC (j u) (hj u).1
  have he (u : Addr n) : F u=b+C*Q u ↔ j u=a := by
    rw [←(hp u).2]
    dsimp [F,b,Q]
    constructor <;> intro h <;> linarith only [h,mul_sub C ((j u:ℝ)^2) ((a:ℝ)^2)]
  have hm (u : Addr n) : b+C*Q u≤F u := by
    have h := (hp u).1
    dsimp [F,b,Q]
    linarith only [h,mul_sub C ((j u:ℝ)^2) ((a:ℝ)^2)]
  have hsum := sum_affine F Q C b hm
  have hb : (Fintype.card (Addr n):ℝ)*b+C*(∑ u,Q u)=(full N (2*a):ℝ) := by
    change (Fintype.card (Addr n):ℝ)*b+C*(∑ u : Addr n,(j u:ℝ)^2)=_
    rw [hK,hSr]
    have hPc : pc N (2*a)=fc (2*B) a := by
      unfold pc fc
      rw [←hB,show (2*B+2*a)/2=2*B/2+a by omega,show (2*B-2*a)/2=2*B/2-a by omega]
    simp only [full,hPc,Nat.cast_mul,b]
    ring
  have hc : (cost (univ : Finset (Addr n)) P:ℝ)=∑ u,F u := by
    simp only [cost,Nat.cast_sum]
    exact sum_congr rfl (fun u _ => congrArg (fun x : ℕ => (x:ℝ)) (hj u).2.2)
  rw [hb,←hc] at hsum
  refine ⟨by exact_mod_cast hsum.1,?_⟩
  have hSlo : 2*a≤2^n := by rw [←hN,←hB]; omega
  have hf : Flat N (2*a) P ↔ ∀ u, (corr (univ : Finset (Addr n)) P u).natAbs=2*a := by
    rw [hN]
    exact flat_abs _ hSlo P
  rw [hf]
  constructor
  · intro h u
    have hh : (cost (univ : Finset (Addr n)) P:ℝ)=(full N (2*a):ℝ) := by exact_mod_cast h
    have hEq := (he u).mp (hsum.2.mp hh u)
    have hMag : (corr (univ : Finset (Addr n)) P u).natAbs=2*j u := (hj u).2.1
    rw [hMag]
    exact congrArg (2*·) hEq
  · intro h
    have hEq (u : Addr n) : j u=a := by
      have hu := ((hj u).2.1).symm.trans (h u)
      change 2*j u=2*a at hu
      omega
    have hh := hsum.2.mpr (fun u => (he u).mpr (hEq u))
    exact_mod_cast hh

def EraseMag {n : ℕ} (e : Addr n) (S : ℕ) (P : Finset (Addr n)) : Prop :=
  ∀ u : Addr n, (corr (univ.erase e) P u).natAbs=S-1 ∨
    (corr (univ.erase e) P u).natAbs=S+1

set_option maxHeartbeats 750000 in
theorem erase_opt {n N B a : ℕ} (hN : N=2^n) (hB : 2*B+2=N)
    (hab : a < B) (hs : N=(2*a+2)^2) (e : Addr n) (P : Finset (Addr n)) :
    erased N (2*a+2)≤cost (univ.erase e) P ∧
      (cost (univ.erase e) P=erased N (2*a+2) ↔ EraseMag e (2*a+2) P) := by
  classical
  let S := 2*a+2
  let Z : Finset (Addr n) := univ.erase e
  have hK : Fintype.card (Addr n)=N := (addr_card n).trans hN.symm
  have hZ : Z.card=2*B+1 := by
    unfold Z
    rw [card_erase_of_mem (mem_univ e),card_univ,hK,←hB]
    omega
  let j (u : Addr n) := J Z P u
  have hj (u : Addr n) := point_eraseJ Z P u hZ
  have hSr : (∑ u : Addr n,(pq (j u):ℝ))=(N:ℝ)*((N:ℝ)-2)/4 := by
    have hh : 4*(∑ u : Addr n,(pq (j u):ℤ))=(N:ℤ)*((N:ℤ)-2) := by
      have h := parseval_corr Z P
      have he (u : Addr n) : corr Z P u ^ 2 = 4*(pq (j u):ℤ)+1 := by
        rw [←abs_sq,(hj u).2.1]
        unfold pq
        push_cast
        ring
      simp_rw [he,sum_add_distrib,←mul_sum] at h
      have hNum : (2:ℤ)^n=(N:ℤ) := by exact_mod_cast hN.symm
      rw [sum_const,nsmul_eq_mul,mul_one,card_univ,hK,hNum,hZ] at h
      have hZ' : (N:ℤ)=2*(B:ℤ)+2 := by exact_mod_cast hB.symm
      push_cast at h
      nlinarith only [h,congrArg ((N:ℤ)*·) hZ']
    have h : 4*(∑ u : Addr n,(pq (j u):ℝ))=(N:ℝ)*((N:ℝ)-2) := by exact_mod_cast hh
    linarith
  obtain ⟨C,hC⟩ := erase_math hab
  let F (u : Addr n) : ℝ := bc B (j u)
  let Q (u : Addr n) : ℝ := pq (j u)
  let b : ℝ := (bc B a:ℝ)-C*(pq a:ℝ)
  have hp (u : Addr n) := hC (j u) (hj u).1
  have he (u : Addr n) : F u=b+C*Q u ↔ j u=a ∨ j u=a+1 := by
    rw [←(hp u).2]
    dsimp [F,b,Q]
    constructor <;> intro h <;> linarith only [h,mul_sub C (pq (j u):ℝ) (pq a:ℝ)]
  have hm (u : Addr n) : b+C*Q u≤F u := by
    have h := (hp u).1
    dsimp [F,b,Q]
    linarith only [h,mul_sub C (pq (j u):ℝ) (pq a:ℝ)]
  have hsum := sum_affine F Q C b hm
  let p := S*(S+1)/2
  let q := S*(S-1)/2
  have hp2 : 2*p=S*(S+1) := by
    dsimp [p,S]
    rw [show (2*a+2)*(2*a+2+1)=2*((a+1)*(2*a+2+1)) by ring]
    omega
  have hq2 : 2*q=S*(S-1) := by
    dsimp [q,S]
    rw [show (2*a+2)*(2*a+1)=2*((a+1)*(2*a+1)) by ring]
    omega
  have hhq : p+q=N := by
    have hq2' := hq2
    dsimp [S] at hp2 hq2'
    nlinarith only [hs,hp2,hq2']
  have hQ : (p:ℝ)*(pq a:ℝ)+(q:ℝ)*(pq (a+1):ℝ)=(N:ℝ)*((N:ℝ)-2)/4 := by
    have ha' : (S:ℝ)=2*(a:ℝ)+2 := by exact_mod_cast (show S=2*a+2 from rfl)
    have hp' : 2*(p:ℝ)=(S:ℝ)*((S:ℝ)+1) := by exact_mod_cast hp2
    have hq' : 2*(q:ℝ)=(S:ℝ)*((S:ℝ)-1) := by
      have hS : 1≤S := by dsimp [S]; omega
      exact_mod_cast hq2
    have hN' : (N:ℝ)=(S:ℝ)^2 := by exact_mod_cast hs
    have eq₁ : (pq a:ℝ)=(a:ℝ)*((a:ℝ)+1) := by simp [pq]
    have eq₂ : (pq (a+1):ℝ)=((a:ℝ)+1)*((a:ℝ)+2) := by simp [pq,add_assoc]
    rw [eq₁,eq₂,show (p:ℝ)=(S:ℝ)*((S:ℝ)+1)/2 by linarith,
      show (q:ℝ)=(S:ℝ)*((S:ℝ)-1)/2 by linarith,hN',ha']
    ring
  have hb : (Fintype.card (Addr n):ℝ)*b+C*(∑ u,Q u)=(erased N S:ℝ) := by
    change (Fintype.card (Addr n):ℝ)*b+C*(∑ u : Addr n,(pq (j u):ℝ))=_
    rw [hK,hSr,←hQ]
    have hl : pc (N-1) (S-1)=bc B a := by
      unfold pc bc S
      congr 2 <;> omega
    have hr : pc (N-1) (S+1)=bc B (a+1) := by
      unfold pc bc S
      congr 2 <;> omega
    have hBase : (bc B a:ℝ)=b+C*(pq a:ℝ) := by dsimp [b]; ring
    have hNext : (bc B (a+1):ℝ)=b+C*(pq (a+1):ℝ) := by
      have hx := (hC (a+1) (by omega)).2.mpr (.inr rfl)
      dsimp [b]
      linarith only [hx,mul_sub C (pq (a+1):ℝ) (pq a:ℝ)]
    rw [erased,hl,hr]
    rw [←hhq]
    change ((↑(p+q):ℝ)*b+C*((p:ℝ)*(pq a:ℝ)+(q:ℝ)*(pq (a+1):ℝ)))=
      (↑(p*bc B a+q*bc B (a+1)):ℝ)
    push_cast
    rw [hBase,hNext]
    ring
  have hc : (cost Z P:ℝ)=∑ u,F u := by
    simp only [cost,Nat.cast_sum]
    exact sum_congr rfl (fun u _ => congrArg (fun x : ℕ => (x:ℝ)) (hj u).2.2)
  rw [hb,←hc] at hsum
  refine ⟨by exact_mod_cast hsum.1,?_⟩
  change cost Z P=erased N S ↔ _
  constructor
  · intro h u
    have hh : (cost Z P:ℝ)=(erased N S:ℝ) := by exact_mod_cast h
    change (corr Z P u).natAbs=S-1 ∨ (corr Z P u).natAbs=S+1
    have hMag : (corr Z P u).natAbs=2*j u+1 := (hj u).2.1
    rw [hMag]
    rcases (he u).mp (hsum.2.mp hh u) with hh|hh <;> change j u=_ at hh <;> dsimp [S] <;> omega
  · intro h
    have hh := hsum.2.mpr (fun u => (he u).mpr (by
      have hu := h u
      change (corr Z P u).natAbs=S-1 ∨ (corr Z P u).natAbs=S+1 at hu
      have hMag : (corr Z P u).natAbs=2*j u+1 := (hj u).2.1
      rw [hMag] at hu
      dsimp [S] at hu
      omega))
    exact_mod_cast hh

theorem corr_agree {n : ℕ} {Z P Q : Finset (Addr n)} (u : Addr n)
    (h : ∀ x∈Z, x∈P ↔ x∈Q) : corr Z P u = corr Z Q u := by
  unfold corr
  refine sum_congr rfl (fun x hx => ?_)
  unfold weight
  rw [propext (h x hx)]

theorem corr_completions {n : ℕ} (e : Addr n) (P : Finset (Addr n)) (u : Addr n) :
    corr univ (P.erase e) u=corr (univ.erase e) P u+phase e u ∧
    corr univ (insert e P) u=corr (univ.erase e) P u-phase e u := by
  classical
  have hZ (X : Finset (Addr n)) : corr univ X u=corr (univ.erase e) X u+weight X e*phase e u :=
    (sum_erase_add _ _ (mem_univ e)).symm
  have hEr := corr_agree u (Z:=univ.erase e) (P:=P.erase e) (Q:=P)
    (fun x hx => by simp [mem_erase,(mem_erase.mp hx).1])
  have hIn := corr_agree u (Z:=univ.erase e) (P:=insert e P) (Q:=P)
    (fun x hx => by simp [(mem_erase.mp hx).1])
  constructor
  · rw [hZ,hEr]
    simp [weight,sign]
  · rw [hZ,hIn]
    simp [weight,sign]
    ring

theorem corr_point {S : ℕ} (hs : 2≤S) {a b : ℤ} (hb : b=1 ∨ b=-1) :
    (a.natAbs=S-1 ∨ a.natAbs=S+1) ↔
      ((a+b).natAbs=S ∧ (a-b).natAbs≠S) ∨ ((a-b).natAbs=S ∧ (a+b).natAbs≠S) := by
  rcases hb with rfl|rfl <;> simp only [abs_case,Nat.cast_add,Nat.cast_one,Int.natCast_sub (by omega : 1≤S)] <;> omega

theorem phase_sym {n : ℕ} (a b : Addr n) : phase a b=phase b a :=
  congrArg sign (dot_sym _ _)

theorem phase_empty {n : ℕ} (a : Addr n) : phase a ∅=1 := by
  have h : bits (∅ : Addr n)=0 := by funext i; simp [bits]
  simp [phase,h,dot_zero,sign]

theorem weight_phase_diff (w p : ℤ) (hw : w=1 ∨ w=-1) (hp : p=1 ∨ p=-1) :
    w*p-w-(p-1)=4*(if w=-1 ∧ p=-1 then 1 else 0) := by
  rcases hw with rfl|rfl <;> rcases hp with rfl|rfl <;> norm_num

theorem corr_mod4 {n : ℕ} (hn : 2≤n) (e : Addr n) (P : Finset (Addr n)) (u : Addr n) :
    (corr (univ.erase e) P u*phase e u - corr (univ.erase e) P ∅*phase e ∅) % 4=0 := by
  classical
  let Z := (univ : Finset (Addr n)).erase e
  let w := weight P
  let p (x : Addr n) := phase x u*phase e u
  let q (x : Addr n) : ℤ := if w x=-1 ∧ p x=-1 then 1 else 0
  have hD (x : Addr n) : w x*p x - w x - (p x-1)=4*q x := by
    apply weight_phase_diff _ _ (sign_vals _)
    dsimp [p]
    rcases phase_vals x u with hx|hx <;> rcases phase_vals e u with hy|hy <;>
      rw [hx,hy] <;> norm_num
  have hPow : (2:ℤ)^n=4*(2:ℤ)^(n-2) := by
    conv_lhs => rw [show n=2+(n-2) by omega,pow_add]
    norm_num
  have hS : (∑ x∈Z,p x)=(if u=∅ then (2:ℤ)^n else 0)-1 := by
    have he := sum_erase_add (univ : Finset (Addr n)) p (mem_univ e)
    have hpe : p e=1 := by simpa [p,pow_two] using phase_sq e u
    have ht : (∑ x : Addr n,p x)=(if u=∅ then (2:ℤ)^n else 0) := by
      calc
        _ = ∑ x : Addr n,phase u x*phase (∅ : Addr n) x*(phase e u) := by
          apply sum_congr rfl
          intro x _
          unfold p
          rw [phase_sym x u,phase_sym (∅ : Addr n) x,phase_empty,mul_one]
        _ = _ := by
          rw [←sum_mul,orth]
          by_cases h : u=∅
          · simp [h,phase_empty]
          · simp [h]
    rw [hpe,ht] at he
    exact eq_sub_of_add_eq he
  have hZ : (Z.card:ℤ)=(2:ℤ)^n-1 := by
    have hC : Z.card=2^n-1 := by
      unfold Z
      rw [card_erase_of_mem (mem_univ e),card_univ,addr_card]
    rw [hC,Int.natCast_sub (Nat.one_le_of_lt (pow_pos (by decide : 0<(2:ℕ)) n))]
    push_cast
    rfl
  have hW : corr Z P u*phase e u=∑ x∈Z,w x*p x := by
    unfold corr
    rw [sum_mul]
    simp only [p,w,mul_assoc]
  have h0 : corr Z P ∅*phase e ∅=∑ x∈Z,w x := by
    simp [corr,w,phase_empty]
  have hsum := sum_congr rfl (fun x (_ : x∈Z) => hD x)
  simp_rw [sum_sub_distrib] at hsum
  rw [←mul_sum,sum_const,nsmul_eq_mul,mul_one,hS,hZ] at hsum
  change (corr Z P u*phase e u - corr Z P ∅*phase e ∅) % 4=0
  rw [hW,h0]
  by_cases hu : u=∅
  · rw [if_pos hu] at hsum
    omega
  · rw [if_neg hu,hPow] at hsum
    omega

theorem oriented_case {S : ℕ} {a b : ℤ} (hb : b=1 ∨ b=-1) :
    (((a+b).natAbs=S) ↔ ((a*b+1).natAbs=S)) ∧
    (((a-b).natAbs=S) ↔ ((a*b-1).natAbs=S)) := by
  rcases hb with rfl|rfl
  · simp
  · have e₁ : a*(-1)+1=-(a+(-1)) := by ring
    have e₂ : a*(-1)-1=-(a-(-1)) := by ring
    rw [e₁,e₂,Int.natAbs_neg,Int.natAbs_neg]
    exact ⟨Iff.rfl,Iff.rfl⟩

theorem residue_of_flat {S : ℕ} (hEven : S%2=0) (a : ℤ) (c : ℤ) (h : (a+c).natAbs=S) :
    (a+c-(S:ℤ)) % 4=0 := by
  have hE : (S:ℤ) % 2=0 := by exact_mod_cast hEven
  rcases (abs_case _ _).mp h with eq|eq <;> omega

set_option maxHeartbeats 750000 in
theorem complete {n S : ℕ} (hn : 2≤n) (hs : 2≤S) (hEven : S%2=0) (hS : 2^n=S^2) (e : Addr n) (P : Finset (Addr n)) :
    (EraseMag e S P ↔ Flat (2^n) S (P.erase e) ∨ Flat (2^n) S (insert e P)) ∧
      ¬(Flat (2^n) S (P.erase e) ∧ Flat (2^n) S (insert e P)) := by
  classical
  have hSl : S≤2^n := by rw [hS]; nlinarith
  rw [flat_abs _ hSl,flat_abs _ hSl]
  let A (u : Addr n) := corr (univ.erase e) P u
  let b (u : Addr n) := phase e u
  have ef (u : Addr n) := corr_completions e P u
  simp_rw [(fun u => (ef u).1),(fun u => (ef u).2)]
  change (EraseMag e S P ↔ (∀ u : Addr n,(A u+b u).natAbs=S) ∨
    (∀ u : Addr n,(A u-b u).natAbs=S)) ∧
      ¬((∀ u : Addr n,(A u+b u).natAbs=S) ∧ (∀ u : Addr n,(A u-b u).natAbs=S))
  have point (u : Addr n) := corr_point (a:=A u) (b:=b u) hs (phase_vals e u)
  constructor
  · constructor
    · intro h
      have ht (u : Addr n) : (A u+b u).natAbs=S ∨ (A u-b u).natAbs=S := by
        obtain h'|h' := (point u).mp (h u)
        · exact .inl h'.1
        · exact .inr h'.1
      let D (u : Addr n) : ℤ := A u*b u
      have hMod (u : Addr n) : (D u - D (∅ : Addr n)) % 4 = 0 := by
        exact corr_mod4 hn e P u
      have orient (u : Addr n) := oriented_case (S:=S) (a:=A u) (b:=b u) (phase_vals e u)
      rcases ht ∅ with h₀|h₀
      · left
        intro u
        rcases ht u with h₁|h₁
        · exact h₁
        · have hh₀ : (D ∅+1).natAbs=S := (orient ∅).1.mp h₀
          have hh₁ : (D u+(-1)).natAbs=S := by
            rw [←sub_eq_add_neg]
            exact (orient u).2.mp h₁
          have hQ₀ := residue_of_flat hEven (D ∅) 1 hh₀
          have hQ₁ := residue_of_flat hEven (D u) (-1) hh₁
          have hz := hMod u
          omega
      · right
        intro u
        rcases ht u with h₁|h₁
        · have hh₀ : (D ∅+(-1)).natAbs=S := by
            rw [←sub_eq_add_neg]
            exact (orient ∅).2.mp h₀
          have hh₁ : (D u+1).natAbs=S := (orient u).1.mp h₁
          have hQ₀ := residue_of_flat hEven (D ∅) (-1) hh₀
          have hQ₁ := residue_of_flat hEven (D u) 1 hh₁
          have hz := hMod u
          omega
        · exact h₁
    · intro h u
      rcases h with h|h
      · exact (point u).mpr (.inl ⟨h u,by
          intro he
          have h₁ := (abs_case _ _).mp (h u)
          have h₂ := (abs_case _ _).mp he
          rcases phase_vals e u with hb|hb <;> change b u=_ at hb <;> omega⟩)
      · exact (point u).mpr (.inr ⟨h u,by
          intro he
          have h₁ := (abs_case _ _).mp (h u)
          have h₂ := (abs_case _ _).mp he
          rcases phase_vals e u with hb|hb <;> change b u=_ at hb <;> omega⟩)
  · rintro ⟨h₁,h₂⟩
    have h₁' := (abs_case _ _).mp (h₁ ∅)
    have h₂' := (abs_case _ _).mp (h₂ ∅)
    rcases phase_vals e (∅ : Addr n) with hb|hb <;> change b ∅=_ at hb <;> omega

theorem sq_abs_eq (x : ℤ) (s : ℕ) (h : x^2=(s:ℤ)^2) : x.natAbs=s := by
  have he := abs_sq x
  have h₁ : (0:ℤ)≤(x.natAbs:ℤ) := by positivity
  have h₂ : (0:ℤ)≤(s:ℤ) := by positivity
  have hE : (x.natAbs:ℤ)=(s:ℤ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans h) with e|e
    · exact e
    · omega
  exact_mod_cast hE

theorem report (h : ℕ) (hh : 0<h) :
    let n := 2*h
    let N := 2^n
    let s := 2^h
    (∃ P : Finset (Addr n), Flat N s P) ∧
    (∀ P : Finset (Addr n), full N s≤cost univ P ∧ (cost univ P=full N s ↔ Flat N s P)) ∧
    ∀ e : Addr n,
      (∃ P : Finset (Addr n), cost (univ.erase e) P=erased N s) ∧
      ∀ P : Finset (Addr n), erased N s≤cost (univ.erase e) P ∧
        (cost (univ.erase e) P=erased N s ↔ Flat N s (P.erase e) ∨ Flat N s (insert e P)) ∧
        ¬(Flat N s (P.erase e) ∧ Flat N s (insert e P)) := by
  dsimp only
  let n := 2*h
  let N := 2^n
  let s := 2^h
  let a := 2^(h-1)
  let B := N/2
  have hs : s=2*a := by
    unfold s a
    conv_lhs => rw [show h=h-1+1 by omega,pow_succ]
    ring
  have hn : 2 ≤ n := by dsimp [n]; omega
  have ha : 0<a := by dsimp [a]; positivity
  have h₂ : 2 ≤ s := by omega
  have hSq : N=s^2 := by unfold N n s; rw [Nat.mul_comm 2 h,pow_mul]
  have hEven : s%2=0 := by omega
  have hB : 2*B=N := by
    have hN : N%2=0 := by
      rw [hSq,hs,pow_two,show 2*a*(2*a)=2*(2*a*a) by ring]
      omega
    dsimp [B]
    omega
  have hsB : s≤N := by rw [hSq]; nlinarith
  have haB : a<B := by
    rw [hs,pow_two] at hSq
    nlinarith
  have hShape : Flat N s (bent h) := by
    apply (flat_abs s hsB _).mpr
    intro u
    apply sq_abs_eq
    simpa only [s,Nat.cast_pow,Nat.cast_ofNat] using bent_corr h u
  refine ⟨⟨bent h,hShape⟩,?_,?_⟩
  · intro P
    change full N s≤cost univ P ∧ (cost univ P=full N s ↔ Flat N s P)
    rw [hs]
    exact full_opt (n:=n) (N:=N) rfl hB ha haB (hSq.trans (congrArg (· ^ (2:ℕ)) hs)) P
  · intro e
    let b := a-1
    have hbs : 2*b+2=s := by unfold b; omega
    have hB' : 2*(B-1)+2=N := by omega
    have hbb : b<B-1 := by unfold b; omega
    have opt (P : Finset (Addr n)) := erase_opt (B:=B-1) (a:=b) (n:=n) (N:=N) rfl hB' hbb
      (by rw [hbs]; exact hSq) e P
    have opt' (P : Finset (Addr n)) : erased N s≤cost (univ.erase e) P ∧
        (cost (univ.erase e) P=erased N s ↔ EraseMag e s P) := by
      have h := opt P
      rw [hbs] at h
      exact h
    have comp (P : Finset (Addr n)) := complete hn h₂ hEven hSq e P
    refine ⟨?_,fun P => ⟨(opt' P).1,(opt' P).2.trans (comp P).1,(comp P).2⟩⟩
    refine ⟨bent h,(opt' _).2.mpr ((comp _).1.mpr ?_)⟩
    by_cases he : e∈bent h
    · right
      rw [insert_eq_of_mem he]
      exact hShape
    · left
      rw [erase_eq_of_notMem he]
      exact hShape

end PEqualNP.Outside.L_lib_25602_aux

theorem PEqualNP.Outside.L_lib_25602 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ h : Nat, 0 < h →
let A := Finset (Fin (2*h))
  let N := 2^(2*h)
  let s := 2^h
  let all : Finset A := Finset.univ
  let dist := fun (Z P : Finset A) (u : A) =>
  (Z.filter (fun x => decide (x ∈ P) ≠ decide ((x ∩ u).card % 2 = 1))).card
  let cost := fun (Z P : Finset A) =>
  ∑ u : A, (2^(dist Z P u) + 2^(Z.card - dist Z P u) : Nat)
  let pairCost := fun (L a : Nat) => (2^((L+a)/2) + 2^((L-a)/2) : Nat)
  let full := N * pairCost N s
  let erased := (s*(s+1)/2) * pairCost (N-1) (s-1) +
  (s*(s-1)/2) * pairCost (N-1) (s+1)
  let flat := fun (P : Finset A) => ∀ u : A,
  2 * dist all P u = N-s ∨ 2 * dist all P u = N+s
  (∃ P : Finset A, flat P) ∧
(∀ P : Finset A, full ≤ cost all P ∧ (cost all P = full ↔ flat P)) ∧
∀ e : A,
  let Z := all.erase e
  (∃ P : Finset A, cost Z P = erased) ∧
  ∀ P : Finset A, erased ≤ cost Z P ∧
    (cost Z P = erased ↔ flat (P.erase e) ∨ flat (insert e P)) ∧
    ¬(flat (P.erase e) ∧ flat (insert e P)) := by
  dsimp only
  intro h hh
  have hRep := PEqualNP.Outside.L_lib_25602_aux.report h hh
  simp only [PEqualNP.Outside.L_lib_25602_aux.dist_match]
  simp only [PEqualNP.Outside.L_lib_25602_aux.erase_match,PEqualNP.Outside.L_lib_25602_aux.insert_match]
  simpa only [PEqualNP.Outside.L_lib_25602_aux.full,PEqualNP.Outside.L_lib_25602_aux.erased,
    PEqualNP.Outside.L_lib_25602_aux.pc,PEqualNP.Outside.L_lib_25602_aux.Flat,PEqualNP.Outside.L_lib_25602_aux.cost]
    using hRep
