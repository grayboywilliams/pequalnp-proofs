import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1897_aux

open scoped Classical

abbrev V (r : Nat) := Sum Bool (Fin r)
abbrev Mask (r : Nat) := Finset (V r)
abbrev Probe (r : Nat) := Mask r × Mask r
abbrev u {r : Nat} : V r := Sum.inl false
abbrev v {r : Nat} : V r := Sum.inl true

noncomputable def pair {r : Nat} (a c : V r) (X : Mask r) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if (a∈X ↔ c∈X) then 2 else 1

noncomputable def mass {r : Nat} (on : Bool) (X : Mask r) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (if on=true then pair u v X else 1)*∏ i : Fin r,pair u (.inr i) X*pair v (.inr i) X

noncomputable def wt {r : Nat} (on : Bool) (q : Probe r) (X : Mask r) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if q.1⊆X ∧ Disjoint q.2 X then mass on X else 0

noncomputable def P {r : Nat} (on : Bool) (q : Probe r) (X : Mask r) : ℚ :=
  (wt on q X : ℚ)/((∑ Y : Mask r,wt on q Y : Nat) : ℚ)

def Legal {r : Nat} (b : Nat) (q : Probe r) : Prop :=
  letI : ∀ A : Prop, Decidable A := Classical.propDecidable
  Disjoint q.1 q.2 ∧ (q.1∪q.2).card≤b

theorem legal_normal {r : Nat} (b : Nat) (q : Probe r) :
    Legal b q ↔ Disjoint q.1 q.2 ∧ (q.1∪q.2).card≤b := by
  have he : (letI : ∀ A : Prop, Decidable A := Classical.propDecidable
      q.1∪q.2) = q.1∪q.2 := by
    ext X
    simp only [Finset.mem_union]
  unfold Legal
  rw [he]

def xx (r j : Nat) : ℚ := ((5:ℚ)/4)^(r-j)/2^j

noncomputable def diff {r : Nat} (on : Bool) (q : Probe r) : ℚ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∑ X ∈ (Finset.univ : Finset (Mask r)).filter (fun X => ¬(u∈X ↔ v∈X)),P on q X

noncomputable def tv {r : Nat} (q : Probe r) : ℚ :=
  (∑ X : Mask r, |P false q X-P true q X|)/2

noncomputable def probe (r b j : Nat) : Probe r :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (if 0 < b then {u} else ∅, ((Finset.univ : Finset (Fin r)).filter
    (fun i => i.val < j)).image (fun i => (Sum.inr i : V r)))

abbrev Same {r : Nat} (X : Mask r) : Prop := u∈X ↔ v∈X

noncomputable def E {r : Nat} (q : Probe r) : ℚ :=
  ∑ X ∈ (Finset.univ : Finset (Mask r)).filter Same,(wt false q X : ℚ)

noncomputable def D {r : Nat} (q : Probe r) : ℚ :=
  ∑ X ∈ (Finset.univ : Finset (Mask r)).filter (fun X => ¬Same X),(wt false q X : ℚ)

theorem pair_pos {r : Nat} (a c : V r) (X : Mask r) : 0 < pair a c X := by
  unfold pair
  split <;> omega

theorem mass_pos {r : Nat} (on : Bool) (X : Mask r) : 0 < mass on X := by
  unfold mass
  apply Nat.mul_pos
  · split
    · exact pair_pos _ _ _
    · omega
  · exact Finset.prod_pos fun i _ => Nat.mul_pos (pair_pos _ _ _) (pair_pos _ _ _)

theorem wt_off {r : Nat} (q : Probe r) (X : Mask r) :
    wt true q X=(if Same X then 2 else 1)*wt false q X := by
  classical
  by_cases h : q.1⊆X ∧ Disjoint q.2 X
  · unfold wt mass pair
    rw [if_pos h,if_pos h]
    simp only [Bool.false_eq_true,ite_false,ite_true,one_mul]
    all_goals
      by_cases he : Same X
      · rw [if_pos he,if_pos he]
      · rw [if_neg he,if_neg he]
  · unfold wt
    rw [if_neg h,if_neg h,mul_zero]

theorem ED_nonneg {r : Nat} (q : Probe r) : 0≤E q ∧ 0≤D q := by
  constructor
  · unfold E; positivity
  · unfold D; positivity

theorem sum_off {r : Nat} (q : Probe r) :
    ((∑ X : Mask r,wt false q X : Nat) : ℚ)=E q+D q := by
  classical
  rw [Nat.cast_sum,E,D,Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  by_cases h : Same X
  · rw [if_pos h,if_neg (show ¬¬Same X from not_not_intro h),add_zero]
  · rw [if_neg h,if_pos h,zero_add]

theorem sum_on {r : Nat} (q : Probe r) :
    ((∑ X : Mask r,wt true q X : Nat) : ℚ)=2*E q+D q := by
  classical
  rw [Nat.cast_sum,E,D,Finset.mul_sum,Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  rw [wt_off,Nat.cast_mul]
  by_cases h : Same X
  · simp only [if_pos h,if_neg (show ¬¬Same X from not_not_intro h),add_zero,Nat.cast_ofNat]
  · simp only [if_neg h,if_pos h,zero_mul,zero_add,Nat.cast_one,one_mul]

theorem sum_pos {r : Nat} (q : Probe r) (h : Disjoint q.1 q.2) : 0<E q+D q := by
  rw [←sum_off]
  exact_mod_cast (lt_of_lt_of_le (show 0<wt false q q.1 by
    rw [wt,if_pos ⟨Finset.Subset.rfl,h.symm⟩]
    exact mass_pos _ _) (Finset.single_le_sum (fun X _ => Nat.zero_le (wt false q X)) (Finset.mem_univ q.1)))

theorem diff_eq {r : Nat} (q : Probe r) : diff false q=D q/(E q+D q) ∧
    diff true q=D q/(2*E q+D q) := by
  classical
  have hpoint (X : Mask r) (h : ¬Same X) : wt true q X=wt false q X := by
    rw [wt_off,if_neg h,one_mul]
  have hSet : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
      (Finset.univ : Finset (Mask r)).filter (fun X => ¬(u∈X ↔ v∈X))) =
      (Finset.univ : Finset (Mask r)).filter (fun X => ¬Same X) := by
    ext X
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Same]
  constructor
  · unfold diff P
    rw [hSet]
    simp only [sum_off]
    rw [←Finset.sum_div]
    rfl
  · unfold diff P
    rw [hSet,sum_on]
    calc
      _ = ∑ X ∈ (Finset.univ : Finset (Mask r)).filter (fun X => ¬Same X),
          (wt false q X:ℚ)/(2*E q+D q) := by
        apply Finset.sum_congr rfl
        intro X hX
        have hX' : ¬Same X := (Finset.mem_filter.mp hX).2
        rw [hpoint X hX']
      _ = _ := by rw [←Finset.sum_div]; rfl

set_option maxHeartbeats 500000 in
theorem tv_eq {r : Nat} (q : Probe r) (hLegal : Disjoint q.1 q.2) :
    tv q=diff false q-diff true q := by
  classical
  obtain ⟨hE,hD⟩ := ED_nonneg q
  have h0 := sum_pos q hLegal
  have h1 : 0<2*E q+D q := by linarith
  have hMem (X : Mask r) :
      P false q X=(wt false q X : ℚ)/(E q+D q) := by rw [P,sum_off]
  have hNew (X : Mask r) :
      P true q X=(if Same X then 2 else 1)*(wt false q X : ℚ)/(2*E q+D q) := by
    rw [P,sum_on,wt_off,Nat.cast_mul]
    split <;> simp
  have hDE (X : Mask r) (he : Same X) : P false q X≤P true q X := by
    rw [hMem,hNew,if_pos he,div_le_div_iff₀ h0 h1]
    have hX : (0:ℚ)≤wt false q X := by positivity
    nlinarith [mul_nonneg hX hD]
  have hDD (X : Mask r) (he : ¬Same X) : P true q X≤P false q X := by
    rw [hMem,hNew,if_neg he,one_mul,div_le_div_iff₀ h1 h0]
    have hX : (0:ℚ)≤wt false q X := by positivity
    nlinarith [mul_nonneg hX hE]
  let f (X : Mask r) := |P false q X-P true q X|
  let U := (Finset.univ : Finset (Mask r)).filter Same
  have hU : Uᶜ=(Finset.univ : Finset (Mask r)).filter (fun X => ¬Same X) := by
    ext X
    simp [U]
  have hS : (∑ X ∈ U,f X)=2*E q/(2*E q+D q)-E q/(E q+D q) := by
    have he : (∑ X ∈ U,f X)=∑ X ∈ U,(2*(wt false q X:ℚ)/(2*E q+D q) -
      (wt false q X:ℚ)/(E q+D q)) := by
      apply Finset.sum_congr rfl
      intro X hX
      have ht : Same X := (Finset.mem_filter.mp hX).2
      change |P false q X-P true q X|=_
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hDE X ht)),hNew,hMem,if_pos ht]
    rw [he,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.sum_div,←Finset.mul_sum]
    rfl
  have hT : (∑ X ∈ Uᶜ,f X)=D q/(E q+D q)-D q/(2*E q+D q) := by
    rw [hU]
    have he : (∑ X ∈ Uᶜ,f X)=∑ X ∈ Uᶜ,((wt false q X:ℚ)/(E q+D q) -
      (wt false q X:ℚ)/(2*E q+D q)) := by
      apply Finset.sum_congr rfl
      intro X hX
      rw [hU] at hX
      have ht : ¬Same X := (Finset.mem_filter.mp hX).2
      change |P false q X-P true q X|=_
      rw [abs_of_nonneg (sub_nonneg.mpr (hDD X ht)),hNew,hMem,if_neg ht,one_mul]
    rw [←hU,he,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.sum_div,hU]
    rfl
  unfold tv
  change (∑ X,f X)/2=_
  rw [←Finset.sum_add_sum_compl U f,hS,hT,(diff_eq q).1,(diff_eq q).2]
  field_simp [h0.ne',h1.ne'] <;> ring

def delta (t : ℚ) := t/((1+t)*(1+2*t))

theorem ratio_formula {r : Nat} (q : Probe r) (hq : Disjoint q.1 q.2)
    (hd : 0<D q) (x : ℚ) (h : E q=x*D q) :
    diff false q=1/(1+x) ∧ diff true q=1/(1+2*x) ∧ tv q=delta x := by
  have he := (ED_nonneg q).1
  have hx : 0≤x := nonneg_of_mul_nonneg_left (h ▸ he) hd
  have h1 : 0<1+x := by linarith
  have h2 : 0<1+2*x := by linarith
  have h3 : x*D q+D q=(1+x)*D q := by ring
  have h4 : 2*(x*D q)+D q=(1+2*x)*D q := by ring
  rw [(diff_eq q).1,(diff_eq q).2,tv_eq q hq,(diff_eq q).1,(diff_eq q).2,h]
  rw [h3,h4]
  refine ⟨?_,?_,?_⟩
  · field_simp [hd.ne',h1.ne']
  · field_simp [hd.ne',h2.ne']
  · unfold delta
    field_simp [hd.ne',h1.ne',h2.ne'] <;> ring

theorem tv_trivial {r : Nat} (q : Probe r) (hq : Disjoint q.1 q.2)
    (h : E q=0 ∨ D q=0) : tv q=0 := by
  rw [tv_eq q hq,(diff_eq q).1,(diff_eq q).2]
  rcases h with h|h <;> simp [h]

theorem xx_pos (r j : Nat) : 0<xx r j := by unfold xx; positivity

theorem xx_next (r j : Nat) (h : j<r) : xx r j=(5/2)*xx r (j+1) := by
  unfold xx
  rw [show r-j=r-(j+1)+1 by omega,pow_succ,pow_succ]
  field_simp
  ring

theorem xx_antitone (r : Nat) {i j : Nat} (h : i≤j) (hj : j≤r) : xx r j≤xx r i := by
  induction h with
  | refl => rfl
  | @step j hij ih =>
    have hp := xx_pos r (j+1)
    have he := xx_next r j (by omega)
    exact le_trans (by rw [he]; linarith) (ih (by omega))

theorem delta_small (z : ℚ) (h : 0≤z) : 2*delta z≤1 := by
  unfold delta
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg z]

theorem delta_bound (z a : ℚ) (h : 1≤a) (hz : a≤z) : 2*a*delta z≤1 := by
  have hn : 0≤z := by linarith
  unfold delta
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hz)]

theorem delta_mono_tail (a z : ℚ) (ha : 1≤a) (hz : a≤z) : delta z≤delta a := by
  have ha' : 0≤a := by linarith
  have hz' : 0≤z := ha'.trans hz
  have hza : 0≤(z-a)*(2*a*z-1) := by
    apply mul_nonneg (sub_nonneg.mpr hz)
    nlinarith [mul_nonneg (show 0≤a-1 by linarith) (show 0≤z-1 by linarith)]
  unfold delta
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)

theorem delta_middle (z : ℚ) (h0 : 2/5≤z) (h1 : z≤1) : 1/7≤delta z := by
  have hn : 0≤z := by linarith
  unfold delta
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg (show 0≤z-2/5 by linarith) (show 0≤16/5-2*z by linarith)]

def select {r : Nat} (a c : Bool) (p : Fin r → Bool) : V r → Bool
  | .inl false => a
  | .inl true => c
  | .inr i => p i

noncomputable def make {r : Nat} (a c : Bool) (p : Fin r → Bool) : Mask r :=
  Finset.univ.filter fun z => select a c p z=true

theorem make_mem {r : Nat} (a c : Bool) (p : Fin r → Bool) (z : V r) :
    z∈make a c p ↔ select a c p z=true := by simp [make]

noncomputable def maskEquiv (r : Nat) : ((Bool×Bool) × (Fin r → Bool)) ≃ Mask r := by
  classical
  refine ⟨fun p => make p.1.1 p.1.2 p.2,
    fun X => ((decide (u∈X),decide (v∈X)),fun i => decide (Sum.inr i∈X)),?_,?_⟩
  · rintro ⟨⟨a,c⟩,p⟩
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
    · change decide (u∈make a c p)=a
      cases a <;> simp [make_mem,select]
    · change decide (v∈make a c p)=c
      cases c <;> simp [make_mem,select]
    · change decide (Sum.inr i∈make a c p)=p i
      cases h : p i <;> simp [make_mem,select,h]
  · intro X
    ext z
    rw [make_mem]
    rcases z with b|i
    · cases b <;> simp [select]
    · simp [select]

def allowed {r : Nat} (q : Probe r) (a : V r) (d : Bool) : Prop :=
  (a∈q.1 → d=true) ∧ (a∈q.2 → d=false)

theorem allowed_make {r : Nat} (q : Probe r) (a c : Bool) (p : Fin r → Bool) :
    q.1⊆make a c p ∧ Disjoint q.2 (make a c p) ↔
    allowed q u a ∧ allowed q v c ∧ ∀ i, allowed q (.inr i) (p i) := by
  have he : Disjoint q.2 (make a c p) ↔
      ∀ z∈q.2,select a c p z=false := by
    rw [Finset.disjoint_left]
    simp only [make_mem,Bool.not_eq_true]
  rw [he,Finset.subset_iff]
  constructor
  · intro ⟨h₁,h₂⟩
    exact ⟨⟨fun h => (make_mem _ _ _ _).mp (h₁ h),h₂ _⟩,
      ⟨fun h => (make_mem _ _ _ _).mp (h₁ h),h₂ _⟩,
      fun i => ⟨fun h => (make_mem _ _ _ _).mp (h₁ h),h₂ _⟩⟩
  · rintro ⟨hU,hV,hP⟩
    have hh (z : V r) : allowed q z (select a c p z) := by
      rcases z with b|i
      · cases b
        · exact hU
        · exact hV
      · exact hP i
    exact ⟨fun {z} h => (make_mem _ _ _ _).mpr ((hh z).1 h),fun z hz => (hh z).2 hz⟩

def arm (a b : Bool) : ℚ := if a=b then 2 else 1

theorem pair_make {r : Nat} (a c : Bool) (p : Fin r → Bool) (i j : V r) :
    (pair i j (make a c p) : ℚ)=arm (select a c p i) (select a c p j) := by
  unfold pair arm
  simp only [make_mem]
  cases select a c p i <;> cases select a c p j <;> simp

noncomputable def pageWeight {r : Nat} (q : Probe r) (i : Fin r) (a c d : Bool) : ℚ :=
  if allowed q (.inr i) d then arm a d*arm c d else 0

noncomputable def poles {r : Nat} (q : Probe r) (a c : Bool) : ℚ :=
  if allowed q u a ∧ allowed q v c then
    ∏ i : Fin r, ∑ d : Bool,pageWeight q i a c d else 0

theorem pole_sum {r : Nat} (q : Probe r) (a c : Bool) :
    (∑ p : Fin r → Bool,(wt false q (make a c p) : ℚ))=poles q a c := by
  classical
  have he (p : Fin r→Bool) :
      (wt false q (make a c p) : ℚ) = if allowed q u a ∧ allowed q v c then
        ∏ i : Fin r,pageWeight q i a c (p i) else 0 := by
    unfold wt
    by_cases h : allowed q u a ∧ allowed q v c
    · rw [if_pos h]
      by_cases hp : ∀ i : Fin r, allowed q (.inr i) (p i)
      · rw [if_pos ((allowed_make _ _ _ _).mpr ⟨h.1,h.2,hp⟩)]
        simp [mass,pageWeight,hp,pair_make,select]
      · have hl : ¬(q.1⊆make a c p ∧ Disjoint q.2 (make a c p)) :=
          fun h => hp ((allowed_make _ _ _ _).mp h).2.2
        rw [if_neg hl]
        push Not at hp
        obtain ⟨i,hi⟩ := hp
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pageWeight,hi]),Nat.cast_zero]
    · rw [if_neg h,if_neg (fun he => h ⟨((allowed_make _ _ _ _).mp he).1,((allowed_make _ _ _ _).mp he).2.1⟩)]
      rfl
  simp_rw [he]
  unfold poles
  by_cases h : allowed q u a ∧ allowed q v c
  · simp only [if_pos h]
    exact (Fintype.prod_sum (fun i d => pageWeight q i a c d)).symm
  · simp [h]

theorem ED_poles {r : Nat} (q : Probe r) :
    E q=poles q false false+poles q true true ∧
      D q=poles q false true+poles q true false := by
  classical
  have hX (want : Bool) :
      (∑ X : Mask r, if (if want then Same X else ¬Same X) then (wt false q X:ℚ) else 0) =
        ∑ p : (Bool×Bool)×(Fin r→Bool), if (if want then p.1.1=p.1.2 else p.1.1≠p.1.2)
          then (wt false q (make p.1.1 p.1.2 p.2):ℚ) else 0 := by
    apply (Fintype.sum_equiv (maskEquiv r) _ _ _).symm
    rintro ⟨⟨a,c⟩,p⟩
    change (if (if want then a=c else a≠c) then (wt false q (make a c p):ℚ) else 0)=
      if (if want then Same (make a c p) else ¬Same (make a c p)) then (wt false q (make a c p):ℚ) else 0
    cases want <;> cases a <;> cases c <;> simp [Same,make_mem,select]
  constructor
  · unfold E
    rw [Finset.sum_filter]
    have h := hX true
    simp only [ite_true] at h
    rw [h]
    simp [Fintype.sum_prod_type,Fintype.sum_bool,pole_sum,add_comm]
  · unfold D
    rw [Finset.sum_filter]
    have h := hX false
    simp only [Bool.false_eq_true,ite_false] at h
    rw [h]
    simp [Fintype.sum_prod_type,Fintype.sum_bool,pole_sum,add_comm]

noncomputable def posPages {r : Nat} (q : Probe r) : Finset (Fin r) :=
  Finset.univ.filter (fun i => Sum.inr i∈q.1)

noncomputable def negPages {r : Nat} (q : Probe r) : Finset (Fin r) :=
  Finset.univ.filter (fun i => Sum.inr i∈q.2)

noncomputable def fixedPages {r : Nat} (q : Probe r) := posPages q∪negPages q

abbrev fixed {r : Nat} (q : Probe r) (a : V r) : Prop := a∈q.1 ∨ a∈q.2

theorem count_fixed {r : Nat} (q : Probe r) :
    (q.1∪q.2).card=(fixedPages q).card+(if fixed q u then 1 else 0)+(if fixed q v then 1 else 0) := by
  classical
  let S : Finset (V r) := (fixedPages q).image Sum.inr
  let A := if fixed q u then ({u}:Finset (V r)) else ∅
  let B := if fixed q v then ({v}:Finset (V r)) else ∅
  have hS (e : V r) : e∈S ↔ ∃ i : Fin r, e=Sum.inr i ∧ fixed q (.inr i) := by
    simp [S,fixedPages,posPages,negPages,fixed,Finset.mem_image,eq_comm,and_comm]
  have hA (e : V r) : e∈A ↔ e=u ∧ fixed q u := by
    by_cases h : fixed q u <;> simp [A,h]
  have hB (e : V r) : e∈B ↔ e=v ∧ fixed q v := by
    by_cases h : fixed q v <;> simp [B,h]
  have hEq : q.1∪q.2=(S∪A)∪B := by
    ext e
    rcases e with b|i
    · cases b <;> simp [hS,hA,hB,fixed]
    · simp [hS,hA,hB,fixed]
  have hSA : Disjoint S A := by
    apply Finset.disjoint_left.mpr
    intro e hs ha
    obtain ⟨i,rfl,_⟩ := (hS e).mp hs
    exact Sum.inr_ne_inl ((hA _).mp ha).1
  have hSB : Disjoint (S∪A) B := by
    apply Finset.disjoint_left.mpr
    intro e ha hb
    obtain ⟨rfl,_⟩ := (hB e).mp hb
    rcases Finset.mem_union.mp ha with hs|ha
    · obtain ⟨i,hi,_⟩ := (hS _).mp hs
      exact Sum.inl_ne_inr hi
    · exact Bool.noConfusion (Sum.inl.inj ((hA _).mp ha).1)
  rw [hEq,Finset.card_union_of_disjoint hSB,Finset.card_union_of_disjoint hSA]
  rw [show S.card=(fixedPages q).card from Finset.card_image_of_injective _ Sum.inr_injective]
  by_cases a : fixed q u <;> by_cases b : fixed q v <;> simp [A,B,a,b]

theorem fixed_card {r : Nat} (q : Probe r) (hq : Disjoint q.1 q.2) :
    (fixedPages q).card=(posPages q).card+(negPages q).card := by
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact (Finset.disjoint_left.mp hq) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

theorem prod_by_card {α : Type} [Fintype α] [DecidableEq α] (A B : Finset α) (hAB : Disjoint A B) (a b c : ℚ) :
    (∏ i : α, if i∈A then a else if i∈B then b else c)=
      a^A.card*b^B.card*c^(Fintype.card α-(A∪B).card) := by
  classical
  have hh (i : α) : (if i∈A then a else if i∈B then b else c)=
      (if i∈A then a else 1)*(if i∈B then b else 1)*(if i∈(A∪B)ᶜ then c else 1) := by
    by_cases ha : i∈A <;> by_cases hb : i∈B
    · exact ((Finset.disjoint_left.mp hAB) ha hb).elim
    all_goals simp [ha,hb]
  simp_rw [hh]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_mem_eq,Finset.prod_const,Finset.card_compl]

theorem page_sum {r : Nat} (q : Probe r) (hq : Disjoint q.1 q.2) (i : Fin r) (a c : Bool) :
    (∑ d : Bool,pageWeight q i a c d)=
      if i∈posPages q then (if a=c then if a then 4 else 1 else 2)
      else if i∈negPages q then (if a=c then if a then 1 else 4 else 2)
      else if a=c then 5 else 4 := by
  classical
  by_cases hp : (Sum.inr i : V r)∈q.1
  · have hn : (Sum.inr i : V r)∉q.2 := fun h => (Finset.disjoint_left.mp hq) hp h
    cases a <;> cases c <;> norm_num [pageWeight,allowed,arm,Fintype.sum_bool,posPages,negPages,hp,hn]
  · by_cases hn : (Sum.inr i : V r)∈q.2
    · cases a <;> cases c <;> norm_num [pageWeight,allowed,arm,Fintype.sum_bool,posPages,negPages,hp,hn]
    · cases a <;> cases c <;> norm_num [pageWeight,allowed,arm,Fintype.sum_bool,posPages,negPages,hp,hn]

theorem poles_formula {r : Nat} (q : Probe r) (hq : Disjoint q.1 q.2) (a c : Bool) :
    poles q a c =
    if allowed q u a ∧ allowed q v c then
      (if a=c then if a then 4 else 1 else 2)^(posPages q).card*
        (if a=c then if a then 1 else 4 else 2)^(negPages q).card*
        (if a=c then 5 else 4)^(r-(fixedPages q).card)
    else 0 := by
  have hd : Disjoint (posPages q) (negPages q) := by
    apply Finset.disjoint_left.mpr
    intro i ha hb
    exact (Finset.disjoint_left.mp hq) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  unfold poles
  simp_rw [page_sum q hq]
  split
  · simpa only [Fintype.card_fin,fixedPages] using
      prod_by_card (posPages q) (negPages q) hd
        (if a=c then if a then 4 else 1 else 2)
        (if a=c then if a then 1 else 4 else 2) (if a=c then 5 else 4)
  · rfl

noncomputable def sameWt {r : Nat} (q : Probe r) (a : Bool) : ℚ :=
  (if a then 4 else 1)^(posPages q).card*(if a then 1 else 4)^(negPages q).card*
    5^(r-(fixedPages q).card)

noncomputable def diffWt {r : Nat} (q : Probe r) : ℚ :=
  2^(fixedPages q).card*4^(r-(fixedPages q).card)

theorem poles_same {r : Nat} (q : Probe r) (hq : Disjoint q.1 q.2) (a : Bool) :
    poles q a a=if allowed q u a ∧ allowed q v a then sameWt q a else 0 := by
  rw [poles_formula q hq]
  cases a <;> simp [sameWt]

theorem poles_diff {r : Nat} (q : Probe r) (hq : Disjoint q.1 q.2) (a c : Bool) (ha : a≠c) :
    poles q a c=if allowed q u a ∧ allowed q v c then diffWt q else 0 := by
  rw [poles_formula q hq]
  simp only [ha,ite_false,diffWt,fixed_card q hq,pow_add]

theorem free_allowed {r : Nat} (q : Probe r) (a : V r) (h : ¬fixed q a) (d : Bool) :
    allowed q a d := ⟨fun he => (h (Or.inl he)).elim,fun he => (h (Or.inr he)).elim⟩

theorem fixed_allowed {r : Nat} (q : Probe r) (hq : Disjoint q.1 q.2) (a : V r) (h : fixed q a) :
    ∃ b, ∀ d, allowed q a d ↔ d=b := by
  rcases h with h|h
  · have hn : a∉q.2 := fun he => Finset.disjoint_left.mp hq h he
    exact ⟨true,fun b => by simp [allowed,h,hn]⟩
  · have hn : a∉q.1 := fun he => Finset.disjoint_left.mp hq he h
    exact ⟨false,fun b => by simp [allowed,h,hn]⟩

theorem totals {r : Nat} (q : Probe r) (hq : Disjoint q.1 q.2) :
    let EU := fun b : Bool => if allowed q u b ∧ allowed q v b then sameWt q b else 0
    let DU := fun b : Bool => if allowed q u b ∧ allowed q v (!b) then diffWt q else 0
    E q=EU false+EU true ∧ D q=DU false+DU true := by
  obtain ⟨hE,hD⟩ := ED_poles q
  constructor
  · rw [hE,poles_same q hq,poles_same q hq]
  · rw [hD,poles_diff q hq false true (by simp),poles_diff q hq true false (by simp)]
    rfl

theorem xx_times (r j : Nat) : xx r j*(2^j*4^(r-j))=5^(r-j) := by
  unfold xx
  rw [div_pow]
  have h2 : (2:ℚ)^j≠0 := by positivity
  have h4 : (4:ℚ)^(r-j)≠0 := by positivity
  field_simp

theorem same_floor {r : Nat} (q : Probe r) (a : Bool) : 5^(r-(fixedPages q).card) ≤ sameWt q a := by
  cases a <;> simp only [sameWt,ite_false,ite_true,Bool.false_eq_true,one_pow,one_mul,mul_one]
  · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

theorem same_both {r : Nat} (q : Probe r) (hq : Disjoint q.1 q.2) :
    sameWt q false+sameWt q true≥2*2^(fixedPages q).card*5^(r-(fixedPages q).card) := by
  let a := (posPages q).card
  let b := (negPages q).card
  let f := r-(fixedPages q).card
  have he (j : Nat) : (4:ℚ)^j=((2:ℚ)^j)^2 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have hh : 2*(2:ℚ)^(fixedPages q).card≤(4:ℚ)^a+(4:ℚ)^b := by
    rw [fixed_card q hq,pow_add,he,he]
    change 2*((2:ℚ)^a*2^b)≤_
    nlinarith [sq_nonneg ((2:ℚ)^a-2^b)]
  have hn : (0:ℚ)≤5^f := by positivity
  have hE : sameWt q false+sameWt q true=(4^b+4^a)*5^f := by
    simp [sameWt,a,b,f]
    ring
  rw [hE]
  exact mul_le_mul_of_nonneg_right (by simpa [add_comm] using hh) hn

set_option maxHeartbeats 500000 in
theorem ratio_lower {r b : Nat} (q : Probe r) (hq : Legal b q) :
    E q=0 ∨ D q=0 ∨ xx r (min r (b-1))*D q≤E q := by
  classical
  let k := min r (b-1)
  let j := (fixedPages q).card
  have hJ : j≤r := by simpa [j] using Finset.card_le_univ (fixedPages q)
  have hk : k≤r := min_le_left _ _
  have hCnt := count_fixed q
  have hB : (q.1∪q.2).card≤b := ((legal_normal b q).mp hq).2
  have ht := totals q hq.1
  have hWd : diffWt q=2^j*4^(r-j) := rfl
  have hWdPos : 0<diffWt q := by rw [hWd]; positivity
  have hX : xx r j*diffWt q=5^(r-j) := by rw [hWd,xx_times]
  have hOne (h : j+1≤b) (a : Bool) : xx r k*diffWt q ≤ sameWt q a := by
    have hK : j≤k := le_min hJ (by omega)
    calc
      _ ≤ xx r j*diffWt q := mul_le_mul_of_nonneg_right (xx_antitone r hK hk) hWdPos.le
      _ ≤ _ := by rw [hX]; exact same_floor q a
  by_cases hU : fixed q u <;> by_cases hV : fixed q v
  · obtain ⟨a,ha⟩ := fixed_allowed q hq.1 u hU
    obtain ⟨c,hc⟩ := fixed_allowed q hq.1 v hV
    dsimp only at ht
    cases a <;> cases c <;>
      simp only [ha,hc,Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false,
        eq_self,and_true,true_and,false_and,and_false,ite_true,ite_false,zero_add,add_zero] at ht
    · exact Or.inr (Or.inl ht.2)
    · exact Or.inl ht.1
    · exact Or.inl ht.1
    · exact Or.inr (Or.inl ht.2)
  · obtain ⟨a,ha⟩ := fixed_allowed q hq.1 u hU
    have hc : (q.1∪q.2).card=j+1 := by simpa [hU,hV] using hCnt
    have hb' : j+1≤b := hc ▸ hB
    have hV' : ∀ d, allowed q v d := free_allowed q v hV
    have he : E q=sameWt q a := by cases a <;> simpa [ha,hV'] using ht.1
    have hd : D q=diffWt q := by cases a <;> simpa [ha,hV'] using ht.2
    exact Or.inr (Or.inr (by rw [he,hd]; exact hOne hb' a))
  · obtain ⟨a,ha⟩ := fixed_allowed q hq.1 v hV
    have hc : (q.1∪q.2).card=j+1 := by simpa [hU,hV] using hCnt
    have hb' : j+1≤b := hc ▸ hB
    have hU' : ∀ d, allowed q u d := free_allowed q u hU
    have he : E q=sameWt q a := by cases a <;> simpa [ha,hU'] using ht.1
    have hd : D q=diffWt q := by cases a <;> simpa [ha,hU'] using ht.2
    exact Or.inr (Or.inr (by rw [he,hd]; exact hOne hb' a))
  · have hU' : ∀ d, allowed q u d := free_allowed q u hU
    have hV' : ∀ d, allowed q v d := free_allowed q v hV
    have he : E q=sameWt q false+sameWt q true := by simpa [hU',hV'] using ht.1
    have hd : D q=2*diffWt q := by simpa [hU',hV',two_mul] using ht.2
    have hc : (q.1∪q.2).card=j := by simpa [hU,hV] using hCnt
    have hPageB : j≤b := hc ▸ hB
    right; right
    change xx r k*D q≤E q
    by_cases hK : j≤k
    · have hp := mul_le_mul_of_nonneg_right (xx_antitone r hK hk) hWdPos.le
      rw [hX] at hp
      have hr₀ := same_floor q false
      have hr₁ := same_floor q true
      rw [he,hd]
      change 5^(r-j) ≤ sameWt q false at hr₀
      change 5^(r-j) ≤ sameWt q true at hr₁
      calc
        _ = 2*(xx r k*diffWt q) := by ring
        _ ≤ _ := by linarith
    · have hJk : j=k+1 := by
        have : j≤k+1 := by
          dsimp [k]
          rcases le_total r (b-1) with h|h
          · rw [min_eq_left h]; omega
          · rw [min_eq_right h]; omega
        omega
      have hXR : xx r k=(5/2)*xx r j := by rw [hJk,←xx_next r k (by omega)]
      by_cases h0 : k=0
      · have hJ1 : j=1 := by omega
        have hPN : (posPages q).card+(negPages q).card=1 := by
          rw [←fixed_card q hq.1]; exact hJ1
        have hE5 : E q=5*5^(r-j) := by
          rw [he]
          have he' : (posPages q).card=0 ∧ (negPages q).card=1 ∨
            (posPages q).card=1 ∧ (negPages q).card=0 := by omega
          rcases he' with ⟨a,c⟩|⟨a,c⟩ <;> simp [sameWt,a,c,j] <;> ring
        rw [hXR,hd,hE5]
        calc
          _ = 5*(xx r j*diffWt q) := by ring
          _ ≤ _ := by rw [hX]
      · have hP : (5/2:ℚ)≤2^j := by
          have hP' : (2:ℚ)^2≤2^j := pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at hP'
          linarith
        have hSame := same_both q hq.1
        change sameWt q false+sameWt q true≥2*2^j*5^(r-j) at hSame
        rw [hXR,hd,he]
        calc
          _ = 2*(5/2)*(xx r j*diffWt q) := by ring
          _ ≤ _ := by
            rw [hX]
            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by norm_num)) (by positivity)).trans hSame

theorem probe_pins (r b j : Nat) (hj : j≤r) :
    let q := probe r b j
    q.1=(if 0 < b then {u} else ∅) ∧
      (∀ z∈q.2, ∃ i : Fin r, z=Sum.inr i ∧ i.val<j) ∧
      (posPages q)=∅ ∧ (negPages q).card=j ∧
      (fixedPages q).card=j ∧ Disjoint q.1 q.2 := by
  classical
  dsimp only
  have h1 (a : V r) : a∈(probe r b j).1 ↔ a=u ∧ 0 < b := by
    by_cases h : 0 < b <;> simp [probe,h]
  have h2 (a : V r) : a∈(probe r b j).2 ↔ ∃ i : Fin r,a=Sum.inr i ∧ i.val<j := by
    simp only [probe,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun ⟨i,hi,he⟩ => ⟨i,he.symm,hi⟩,fun ⟨i,he,hi⟩ => ⟨i,hi,he.symm⟩⟩
  have hP : posPages (probe r b j)=∅ := by
    ext i
    simp [posPages,h1]
  have hN : negPages (probe r b j)=(Finset.univ : Finset (Fin r)).filter (fun i => i.val<j) := by
    ext i
    simp [negPages,h2]
  have hc : (negPages (probe r b j)).card=j := by
    rw [hN,←Fintype.card_coe]
    let e : Fin j ≃ {i : Fin r // i∈(Finset.univ : Finset (Fin r)).filter (fun i => i.val<j)} :=
      { toFun := fun i => ⟨i.castLE hj,by simp [i.isLt]⟩
        invFun := fun a => ⟨a.val.val,(Finset.mem_filter.mp a.property).2⟩
        left_inv := fun i => Fin.ext rfl
        right_inv := fun a => Subtype.ext (Fin.ext rfl) }
    exact (Fintype.card_congr e.symm).trans (Fintype.card_fin j)
  have hf : (fixedPages (probe r b j)).card=j := by
    rw [fixedPages,hP,Finset.empty_union,hc]
  have hd : Disjoint (probe r b j).1 (probe r b j).2 := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨rfl,_⟩ := (h1 a).mp ha
    obtain ⟨i,h,_⟩ := (h2 u).mp hb
    exact Sum.inl_ne_inr h
  refine ⟨?_,fun z hz => (h2 z).mp hz,hP,hc,hf,hd⟩
  by_cases h : 0 < b <;> simp [probe,h]

theorem probe_spec (r b j : Nat) (hj : j ≤ min r (b-1)) :
    Legal b (probe r b j) ∧
      diff false (probe r b j)=1/(1+xx r j) ∧
      diff true (probe r b j)=1/(1+2*xx r j) ∧ tv (probe r b j)=delta (xx r j) := by
  classical
  let q := probe r b j
  have hJ : j≤r := hj.trans (min_le_left _ _)
  have hB : j≤b-1 := hj.trans (min_le_right _ _)
  obtain ⟨hP,hNeg,hE,hN,hF,hDis⟩ := probe_pins r b j hJ
  change q.1=_ at hP
  change ∀ z∈q.2, _ at hNeg
  change posPages q=∅ at hE
  change (negPages q).card=j at hN
  change (fixedPages q).card=j at hF
  change Disjoint q.1 q.2 at hDis
  have hnu : u∉q.2 := fun h => by obtain ⟨_,he,_⟩ := hNeg _ h; exact Sum.inl_ne_inr he
  have hnv : v∉q.2 := fun h => by obtain ⟨_,he,_⟩ := hNeg _ h; exact Sum.inl_ne_inr he
  have ht := totals q hDis
  have hDW : diffWt q=2^j*4^(r-j) := by rw [diffWt,hF]
  have hEW : sameWt q true=5^(r-j) := by simp [sameWt,hE,hN,hF]
  have hCard := count_fixed q
  by_cases hb : 0 < b
  · have hQ : q.1={u} := by rw [hP,if_pos hb]
    have hU (a : Bool) : allowed q u a ↔ a=true := by simp [allowed,hQ,hnu]
    have hV (a : Bool) : allowed q v a := by simp [allowed,hQ,hnv]
    have hfU : fixed q u := Or.inl (hQ.symm ▸ Finset.mem_singleton_self _)
    have hfV : ¬fixed q v := by simp [fixed,hQ,hnv]
    have hDL : D q=diffWt q := by simpa [hU,hV] using ht.2
    have hEL : E q=sameWt q true := by simpa [hU,hV] using ht.1
    have hLegal : Legal b q := by
      apply (legal_normal b q).mpr
      refine ⟨hDis,?_⟩
      rw [hCard,hF,if_pos hfU,if_neg hfV]
      omega
    exact ⟨hLegal,ratio_formula q hDis (by rw [hDL,hDW]; positivity) _ (by rw [hEL,hEW,hDL,hDW,xx_times])⟩
  · have hb0 : b=0 := by omega
    have hj0 : j=0 := by omega
    have hQ : q.1=∅ := by rw [hP,if_neg hb]
    have hfU : ¬fixed q u := by simp [fixed,hQ,hnu]
    have hfV : ¬fixed q v := by simp [fixed,hQ,hnv]
    have hU := free_allowed q u hfU
    have hV := free_allowed q v hfV
    have hDL : D q=2*diffWt q := by simpa [hU,hV,two_mul] using ht.2
    have hEL : E q=2*5^(r-j) := by
      have hf : sameWt q false=5^(r-j) := by simp [sameWt,hE,hN,hF,hj0]
      simpa [hU,hV,hEW,hf,two_mul] using ht.1
    have hLegal : Legal b q := by
      apply (legal_normal b q).mpr
      refine ⟨hDis,?_⟩
      rw [hCard,hF,if_neg hfU,if_neg hfV]
      omega
    refine ⟨hLegal,ratio_formula q hDis (by rw [hDL,hDW]; positivity) _ ?_⟩
    rw [hEL,hDL,hDW]
    calc
      _ = 2*(xx r j*(2^j*4^(r-j))) := by rw [xx_times]
      _ = _ := by ring

theorem possible_delta {r b : Nat} (q : Probe r) (hq : Legal b q) :
    tv q=0 ∨ ∃ z : ℚ, xx r (min r (b-1))≤z ∧ tv q=delta z := by
  rcases ratio_lower q hq with he|hd|h
  · exact Or.inl (tv_trivial q hq.1 (Or.inl he))
  · exact Or.inl (tv_trivial q hq.1 (Or.inr hd))
  · by_cases hf : D q=0
    · exact Or.inl (tv_trivial q hq.1 (Or.inr hf))
    have hd : 0<D q := lt_of_le_of_ne (ED_nonneg q).2 (Ne.symm hf)
    exact Or.inr ⟨E q/D q,(le_div_iff₀ hd).mpr h,
      (ratio_formula q hq.1 hd _ (by field_simp)).2.2⟩

theorem book_result (r b : Nat) :
    let k := min r (b-1)
    (∀ q : Probe r, Legal b q → tv q=diff false q-diff true q ∧ 2*max 1 (xx r k)*tv q≤1) ∧
    (∀ j≤k,Legal b (probe r b j) ∧ diff false (probe r b j)=1/(1+xx r j) ∧
      diff true (probe r b j)=1/(1+2*xx r j)) ∧
    (1≤xx r k → ∀ q : Probe r,Legal b q → tv q≤tv (probe r b k)) ∧
    (xx r k<1 → ∃ j≤k,2/5≤xx r j ∧ xx r j≤1 ∧ 1/7≤tv (probe r b j)) := by
  classical
  dsimp only
  let k := min r (b-1)
  have hk : k≤r := min_le_left _ _
  refine ⟨?_,?_,?_,?_⟩
  · intro q hq
    refine ⟨tv_eq q hq.1,?_⟩
    rcases possible_delta q hq with h|⟨x,hx,ht⟩
    · simp [h]
    rw [ht]
    rcases le_total 1 (xx r k) with h|h
    · rw [max_eq_right h]
      exact delta_bound x _ h hx
    · rw [max_eq_left h, mul_one]
      exact delta_small _ ((xx_pos r k).le.trans hx)
  · intro j hj
    obtain ⟨a,c,d,_⟩ := probe_spec r b j hj
    exact ⟨a,c,d⟩
  · intro h q hq
    rw [(probe_spec r b k le_rfl).2.2.2]
    rcases possible_delta q hq with he|⟨x,hx,ht⟩
    · rw [he,delta]
      have hp := xx_pos r k
      positivity
    · rw [ht]
      exact delta_mono_tail _ _ h hx
  · intro h
    have he : ∃ j : Nat,j≤k ∧ xx r j≤1 := ⟨k,le_rfl,h.le⟩
    let j := Nat.find he
    have hj : j≤k ∧ xx r j≤1 := Nat.find_spec he
    have hm : (2:ℚ)/5≤xx r j := by
      cases hJ : Nat.find he with
      | zero =>
        change 2/5≤xx r (Nat.find he)
        rw [hJ,xx,pow_zero,div_one]
        exact (by norm_num : (2:ℚ)/5≤1).trans (one_le_pow₀ (by norm_num))
      | succ i =>
        have hP : i<j := by dsimp [j]; rw [hJ]; omega
        have hN := Nat.find_min he hP
        have hW : 1<xx r i := lt_of_not_ge (fun hc => hN ⟨by omega,hc⟩)
        have hx := xx_next r i (hP.trans_le (hj.1.trans hk))
        change 2/5≤xx r (Nat.find he)
        rw [hJ]
        linarith
    refine ⟨j,hj.1,hm,hj.2,?_⟩
    rw [(probe_spec r b j hj.1).2.2.2]
    exact delta_middle _ hm hj.2


noncomputable section
theorem sum_trace_succ {M : Type} [Fintype M] (n : ℕ) (f : (Fin (n+1) → M) → ℚ) :
    ∑ t, f t = ∑ a : M, ∑ t : Fin n → M, f (Fin.cons a t) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n+1) => M)
  calc
    ∑ t, f t = ∑ z : M × (Fin n → M), f (e z) := (Equiv.sum_comp e f).symm
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

def outcome {M Q : Type} (P : Q → M → ℚ) (n : ℕ)
    (f : Fin n → (Fin n → M) → Q) (t : Fin n → M) : ℚ :=
  ∏ i, P (f i t) (t i)

theorem sum_outcome_pow {M Q : Type} [Fintype M] (P : Q → M → ℚ) (c : ℚ)
    [Nonempty M]
    (hs : ∀ q, ∑ a : M, P q a = c)
    (n : ℕ) (f : Fin n → (Fin n → M) → Q)
    (hf : ∀ (i : Fin n) (s t : Fin n → M),
      (∀ j : Fin n, j < i → s j = t j) → f i s = f i t) :
    ∑ t : Fin n → M, outcome P n f t = c^n := by
  classical
  induction n with
  | zero => simp [outcome]
  | succ n ih =>
      let a₀ : M := Classical.choice inferInstance
      rw [sum_trace_succ]
      let g := fun (a : M) (i : Fin n) (t : Fin n → M) => f i.succ (Fin.cons a t)
      let q₀ := f 0 (fun _ => a₀)
      have h₀ (t : Fin (n+1) → M) : f 0 t = q₀ := hf 0 _ _ (by simp)
      have htail (a : M) : ∑ t : Fin n → M, outcome P n (g a) t = c^n := by
        apply ih
        intro i s t h
        apply hf
        intro j hj
        cases j using Fin.cases with
        | zero => simp
        | succ k =>
          simp only [Fin.cons_succ]
          exact h k (by simpa using hj)
      calc
        (∑ a : M, ∑ t : Fin n → M, outcome P (n+1) f (Fin.cons a t)) =
            ∑ a : M, P q₀ a * (∑ t : Fin n → M, outcome P n (g a) t) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          rw [outcome, Fin.prod_univ_succ, Fin.cons_zero, h₀]
          simp [outcome, g]
        _ = c^(n+1) := by rw [pow_succ']; simp [htail, ← Finset.sum_mul, hs]

theorem sum_fibers {A M : Type} [Fintype A] [DecidableEq M] [Fintype M]
    (s : Finset A) (π : A → M) (w : A → ℚ) :
    (∑ a : M, (s.filter (fun x => π x = a)).sum w) = s.sum w := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [Finset.sum_ite_eq]

theorem sum_fixed {M : Type} [Fintype M] [Nonempty M] (g : M → ℚ) (n : ℕ) :
    (∑ t : Fin n → M, ∏ i, g (t i)) = (∑ a : M, g a)^n :=
  sum_outcome_pow (fun (_ : Unit) => g) (∑ a, g a) (fun _ => rfl)
    n (fun _ _ => ()) (fun _ _ _ _ => rfl)

theorem overlap {M : Type} [Fintype M] (a b : M → ℚ)
    (ha : ∑ x : M, a x = 1) (hb : ∑ x : M, b x = 1) :
    (∑ x : M, |a x - b x|)/2 = 1 - ∑ x : M, min (a x) (b x) := by
  have he (x : M) : |a x - b x| = a x + b x - 2 * min (a x) (b x) := by
    rcases le_total (a x) (b x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb]
  ring


abbrev Causal {M Q : Type} {n : ℕ} (f : Fin n→(Fin n→M)→Q) : Prop :=
  ∀ i s t, (∀ j : Fin n,j < i→s j=t j) → f i s=f i t

set_option maxHeartbeats 600000 in
theorem common_mass {M Q : Type} [Fintype M] [Nonempty M]
    (μ ν : Q→M→ℚ) (L : Q→Prop) (c : ℚ) (hc : 0 ≤ c)
    (hn : ∀ q,L q→∀ x,0 ≤ μ q x ∧ 0 ≤ ν q x)
    (hs : ∀ q,L q→c ≤ ∑ x,min (μ q x) (ν q x))
    (n : ℕ) (f : Fin n→(Fin n→M)→Q) (hf : Causal f) (hL : ∀ i t,L (f i t)) :
    c^n ≤ ∑ t,min (outcome μ n f t) (outcome ν n f t) := by
  let G (q : Q) (a : M) := min (μ q a) (ν q a)
  have hG (q : Q) (h : L q) (a : M) : 0 ≤ G q a := le_min (hn q h a).1 (hn q h a).2
  have compare (t : Fin n→M) : outcome G n f t ≤ min (outcome μ n f t) (outcome ν n f t) := by
    apply le_min <;> apply Finset.prod_le_prod₀ (fun i _=>hG _ (hL i t) _)
    · exact fun _ _=>min_le_left _ _
    · exact fun _ _=>min_le_right _ _
  refine le_trans ?_ (Finset.sum_le_sum fun t _=>compare t)
  clear compare
  induction n with
  | zero => simp [outcome]
  | succ n ih =>
    let a₀ : M := Classical.choice inferInstance
    rw [sum_trace_succ,pow_succ']
    let g (a : M) (i : Fin n) (t : Fin n→M) := f i.succ (Fin.cons a t)
    let q₀ := f 0 (fun _=>a₀)
    have h₀ (t : Fin (n+1)→M) : f 0 t=q₀ := hf 0 _ _ (by simp)
    have htail (a : M) : c^n ≤ ∑ t,outcome G n (g a) t := by
      apply ih
      · intro i s t he
        apply hf
        intro j hj
        cases j using Fin.cases with
        | zero => simp
        | succ k => exact he k (by simpa using hj)
      · intro i t
        exact hL _ _
    calc
      c*c^n ≤ (∑ a : M,G q₀ a)*c^n := mul_le_mul_of_nonneg_right (hs q₀ (hL _ _)) (pow_nonneg hc _)
      _ = ∑ a : M,G q₀ a*c^n := by rw [Finset.sum_mul]
      _ ≤ ∑ a : M,G q₀ a*(∑ t,outcome G n (g a) t) :=
        Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (htail a) (hG q₀ (hL _ _) a))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        symm
        rw [outcome,Fin.prod_univ_succ,Fin.cons_zero,h₀]
        simp only [outcome,g,Fin.cons_succ]

theorem legal_mass {r b : ℕ} (on : Bool) (q : Probe r) (hq : Legal b q) : ∑ x,P on q x=1 := by
  have hC : (∑ x:Mask r,(wt on q x:ℚ))=((∑ x:Mask r,wt on q x : ℕ):ℚ) := by norm_cast
  have hp : (0:ℚ)<∑ x,(wt on q x:ℚ) := by
    rw [hC]
    cases on
    · rw [sum_off]
      exact sum_pos q hq.1
    · rw [sum_on]
      have h := sum_pos q hq.1
      have hh := (ED_nonneg q).1
      linarith
  unfold P
  rw [←Finset.sum_div,hC,div_self]
  exact (hC ▸ hp).ne'

theorem legal_nonneg {r : ℕ} (on : Bool) (q : Probe r) (x : Mask r) : 0 ≤ P on q x := by
  unfold P
  positivity

theorem sum_outcome_legal {M Q : Type} [Fintype M] [Nonempty M] (μ : Q→M→ℚ) (L : Q→Prop)
    (hs : ∀ q,L q→∑ a,μ q a=1)
    (n : ℕ) (f : Fin n→(Fin n→M)→Q) (hf : Causal f) (hl : ∀ i t,L (f i t)) :
    ∑ t,outcome μ n f t=1 := by
  by_cases h : ∃ q,L q
  · obtain ⟨q,hq⟩ := h
    let ν (q' : Q) := if L q' then μ q' else μ q
    have he : ∀ t,outcome ν n f t=outcome μ n f t := by
      intro t
      unfold outcome
      apply Finset.prod_congr rfl
      intro i _
      simp [ν,hl i t]
    simp_rw [←he]
    have H : ∀ q,∑ a,ν q a=1 := by
      intro q'
      by_cases hl : L q'
      · simpa [ν,hl] using hs q' hl
      · simpa [ν,hl] using hs q hq
    simpa using sum_outcome_pow ν 1 H n f hf
  · have he : n=0 := by
      by_contra hn
      have hi : 0 < n := Nat.pos_of_ne_zero hn
      let t : Fin n→M := fun _=>Classical.choice inferInstance
      exact h ⟨f ⟨0,hi⟩ t,hl _ t⟩
    subst n
    simp [outcome]

theorem bernoulli_bound (d : ℚ) (h : 0 ≤ d) (h' : d ≤ 1) (n : ℕ) : 1-(1-d)^n ≤ n*d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have hp : (1-d)^n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hg : (1-d)^n*d ≤ d := by nlinarith
    linarith

def bookScale (r b : ℕ) := max 1 (xx r (min r (b-1)))

theorem book_scale_pos (r b : ℕ) : 0 < bookScale r b := zero_lt_one.trans_le (le_max_left _ _)

theorem adaptive_book (r b n : ℕ) (f : Fin n→(Fin n→Mask r)→Probe r)
    (hf : Causal f) (hl : ∀ i t,Legal b (f i t)) :
    2*bookScale r b*((∑ t,|outcome (P false) n f t-outcome (P true) n f t|)/2) ≤ n := by
  let B := bookScale r b
  have hB : 0 < 2*B := by have := book_scale_pos r b; positivity
  let d := 1/(2*B)
  have hd : 0 ≤ d := by positivity
  have hd1 : d ≤ 1 := (div_le_iff₀ hB).2 (by
    have ha : 1 ≤ B := le_max_left _ _
    linarith)
  have hs (q : Probe r) (hq : Legal b q) : 1-d ≤ ∑ a,min (P false q a) (P true q a) := by
    have he := (book_result r b).1 q hq
    have ht : tv q ≤ d := (le_div_iff₀ hB).2 (by simpa [B,bookScale,mul_comm] using he.2)
    have h := overlap (P false q) (P true q) (legal_mass false q hq) (legal_mass true q hq)
    change tv q=_ at h
    linarith
  have hO := common_mass (P false) (P true) (Legal b) (1-d) (by linarith)
    (fun q h a=>⟨legal_nonneg _ _ _,legal_nonneg _ _ _⟩) hs n f hf hl
  have h := overlap (outcome (P false) n f) (outcome (P true) n f)
    (sum_outcome_legal _ (Legal b) (legal_mass _) n f hf hl)
    (sum_outcome_legal _ (Legal b) (legal_mass _) n f hf hl)
  have ht : (∑ t,|outcome (P false) n f t-outcome (P true) n f t|)/2 ≤ n*d := by
    rw [h]
    exact (sub_le_sub_left hO _).trans (bernoulli_bound d hd hd1 n)
  change 2*B*_ ≤ _
  have hm := mul_le_mul_of_nonneg_left ht hB.le
  have he : (2*B)*((n:ℚ)*d)=n := by
    have hB0 : B≠0 := (book_scale_pos r b).ne'
    dsimp only [d]
    field_simp [hB0]
  exact hm.trans_eq he

section Independent

variable {A : Type} [Fintype A]

def sample {n : ℕ} (p : A→ℚ) (x : Fin n→A) : ℚ := ∏ i,p (x i)

def indic (B : A→Prop) (x : A) : ℚ := if B x then 1 else 0

def draws {n : ℕ} (B : A→Prop) (x : Fin n→A) : ℕ :=
  (Finset.univ.filter (fun i=>B (x i))).card

theorem draws_sum {n : ℕ} (B : A→Prop) (x : Fin n→A) :
    (draws B x : ℚ)=∑ i,indic B (x i) := by
  unfold draws indic
  rw [Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem draws_add {n : ℕ} (B : A→Prop) (a : A) (x : Fin n→A) :
    (draws B (Fin.cons a x) : ℚ)=indic B a + (draws B x:ℚ) := by
  let f (i : Fin (n+1)) := indic B (Fin.cons (α:=fun _=>A) a x i)
  rw [draws_sum]
  change (∑ i,f i)=_
  rw [Fin.sum_univ_succ f]
  simp only [f,Fin.cons_zero,Fin.cons_succ,draws_sum]

def chance (p : A→ℚ) (B : A→Prop) : ℚ := ∑ a,p a*indic B a

theorem chance_mass (p : A→ℚ) (B : A→Prop) : chance p B=(Finset.univ.filter B).sum p := by
  rw [chance,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : B a <;> simp [indic,h]

theorem chance_range (p : A→ℚ) (hp : ∀ a,0 ≤ p a) (hn : ∑ a,p a=1) (B : A→Prop) :
    0 ≤ chance p B ∧ chance p B ≤ 1 := by
  rw [chance_mass]
  exact ⟨Finset.sum_nonneg (fun a _=>hp a),
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a _ _=>hp a)).trans_eq hn⟩

theorem indic_var (p : A→ℚ) (hp : ∑ a,p a=1) (B : A→Prop) :
    (∑ a,p a*(indic B a-chance p B))=0 ∧
      (∑ a,p a*(indic B a-chance p B)^2)=chance p B*(1-chance p B) := by
  let d := chance p B
  have he : ∑ a,p a*indic B a=d := rfl
  have hh (a : A) : indic B a^2=indic B a := by unfold indic; split <;> norm_num
  constructor
  · simp only [mul_sub,Finset.sum_sub_distrib,he,←Finset.sum_mul,hp,one_mul,sub_self]
    exact sub_self _
  · calc
      _ = ∑ a,(p a*indic B a - (p a*indic B a)*(2*d) + p a*d^2) := by
        apply Finset.sum_congr rfl
        intro a _
        change p a*(indic B a-d)^2=p a*indic B a-(p a*indic B a)*(2*d)+p a*d^2
        linear_combination p a * hh a
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.sum_mul,he,hp]
        change d-d*(2*d)+1*d^2=d*(1-d)
        ring

def centered {n : ℕ} (p : A→ℚ) (B : A→Prop) (x : Fin n→A) :=
  (draws B x : ℚ)-(n:ℚ)*chance p B

theorem centered_cons {n : ℕ} (p : A→ℚ) (B : A→Prop) (a : A) (x : Fin n→A) :
    centered p B (Fin.cons a x)=centered p B x+(indic B a-chance p B) := by
  unfold centered
  rw [draws_add,Nat.cast_succ]
  ring

theorem sample_cons {n : ℕ} (p : A→ℚ) (a : A) (x : Fin n→A) :
    sample p (Fin.cons a x)=p a*sample p x := by
  let f (i : Fin (n+1)) := p (Fin.cons (α:=fun _=>A) a x i)
  unfold sample
  change (∏ i,f i)=_
  rw [Fin.prod_univ_succ f]
  simp only [f,Fin.cons_zero,Fin.cons_succ]

theorem centered_moments [Nonempty A] (p : A→ℚ) (hp : ∑ a,p a=1) (B : A→Prop) (n : ℕ) :
    (∑ x : Fin n→A,sample p x*centered p B x)=0 ∧
      (∑ x : Fin n→A,sample p x*(centered p B x)^2)=(n:ℚ)*chance p B*(1-chance p B) := by
  let d := chance p B
  have I := indic_var p hp B
  induction n with
  | zero => simp [sample,centered,draws]
  | succ n ih =>
    have hN : (∑ x : Fin n→A,sample p x)=1 := by
      simpa [sample,hp] using sum_fixed p n
    constructor
    · rw [sum_trace_succ]
      have h (a : A) :
          (∑ x : Fin n→A,sample p (Fin.cons a x)*centered p B (Fin.cons a x))=
            p a*(indic B a-d) := by
        calc
          _ = ∑ x : Fin n→A,p a*(sample p x*centered p B x + sample p x*(indic B a-d)) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [sample_cons,centered_cons]
            dsimp only [d]
            ring
          _ = _ := by rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul,ih.1,hN,zero_add,one_mul]
      rw [Finset.sum_congr rfl (fun a _=>h a)]
      exact I.1
    · rw [sum_trace_succ]
      have expand (a : A) (x : Fin n→A) :
          sample p (Fin.cons a x)*centered p B (Fin.cons a x)^2 =
            p a*(sample p x*(centered p B x)^2+
              (sample p x*centered p B x)*(2*(indic B a-d))+
              sample p x*(indic B a-d)^2) := by
        rw [sample_cons,centered_cons]
        change _=_
        dsimp only [d]
        ring
      have h (a : A) : (∑ x : Fin n→A,sample p (Fin.cons a x)*centered p B (Fin.cons a x)^2)=
          p a*((n:ℚ)*d*(1-d)+(indic B a-d)^2) := by
        rw [Finset.sum_congr rfl (fun x _=>expand a x),←Finset.mul_sum,
          Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,ih.1,ih.2,hN]
        simp [d]
      rw [Finset.sum_congr rfl (fun a _=>h a)]
      simp only [mul_add,Finset.sum_add_distrib]
      rw [←Finset.sum_mul,hp,one_mul]
      have hI : (∑ a,p a*(indic B a-d)^2)=d*(1-d) := I.2
      rw [hI,Nat.cast_succ]
      unfold d
      ring

theorem sample_nonneg {n : ℕ} (p : A→ℚ) (hp : ∀ a,0 ≤ p a) (x : Fin n→A) :
    0 ≤ sample p x := Finset.prod_nonneg (fun _ _=>hp _)

theorem dev_prob [Nonempty A] (n : ℕ) (p : A→ℚ) (hp : ∀ a,0 ≤ p a) (hn : ∑ a,p a=1)
    (B : A→Prop) (E : Finset (Fin n→A)) (t : ℚ)
    (he : ∀ x ∈ E,t^2 ≤ (centered p B x)^2) :
    t^2*E.sum (sample p) ≤ (n:ℚ)*chance p B*(1-chance p B) := by
  rw [←(centered_moments p hn B n).2,Finset.mul_sum]
  calc
    _ ≤ ∑ x ∈ E,sample p x*(centered p B x)^2 :=
      Finset.sum_le_sum (fun x hx=>by
        rw [mul_comm (t^2)]
        exact mul_le_mul_of_nonneg_left (he x hx) (sample_nonneg p hp x))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _=>
      mul_nonneg (sample_nonneg p hp x) (sq_nonneg _))

theorem missing_complement [Nonempty A] (n : ℕ) (p : A→ℚ) (hn : ∑ a,p a=1)
    (F N : Finset (Fin n→A)) (hc : ∀ x,x ∈ N↔x ∉ F) (h : N.sum (sample p) ≤ 1/4) :
    3/4 ≤ F.sum (sample p) := by
  have all : (∑ x : Fin n→A,sample p x)=1 := by simpa [sample,hn] using sum_fixed p n
  have hd : Disjoint F N := Finset.disjoint_left.mpr (fun x hx hx'=>(hc x).1 hx' hx)
  have hU : F∪N=Finset.univ := by
    ext x
    simp only [Finset.mem_union,hc,Finset.mem_univ,iff_true]
    exact em _
  have hh := Finset.sum_union (f:=sample p) hd
  rw [hU,all] at hh
  linarith

end Independent

theorem rounded_cut (n : ℕ) (p₀ p₁ : ℚ) (h₀ : 0 ≤ p₀) (h₁ : 0 ≤ p₁)
    (hg : 6 ≤ (n:ℚ)*(p₀-p₁)) :
    ∃ c : ℕ, (n:ℚ)*p₁+(n:ℚ)*(p₀-p₁)/3 ≤ c ∧
      (c:ℚ) ≤ (n:ℚ)*p₀-(n:ℚ)*(p₀-p₁)/3 := by
  let mid := (n:ℚ)*(p₀+p₁)/2
  have hmid : 0 ≤ mid := by positivity
  refine ⟨⌈mid⌉₊,?_,?_⟩
  · have he := Nat.le_ceil mid
    dsimp only [mid] at he
    nlinarith
  · have he : (⌈mid⌉₊:ℚ) < mid+1 := Nat.ceil_lt_add_one hmid
    dsimp only [mid] at he
    nlinarith

theorem prob_stats (t B : ℚ) (hB : 1 ≤ B) (ht : 2/5 ≤ t) (htB : t ≤ B)
    (p₀ p₁ : ℚ) (e₀ : p₀=1/(1+t)) (e₁ : p₁=1/(1+2*t)) :
    1/(7*B) ≤ p₀-p₁ ∧
      p₀*(1-p₀) ≤ 18*B*(p₀-p₁)^2 ∧ p₁*(1-p₁) ≤ 18*B*(p₀-p₁)^2 := by
  have hp : 0 < 1+t := by linarith
  have hq : 0 < 1+2*t := by linarith
  have hT : 0 < t := by linarith
  let delta' := p₀-p₁
  have hDelta : delta'=delta t := by
    unfold delta' delta
    rw [e₀,e₁]
    field_simp
    <;> ring
  have hV0 : p₀*(1-p₀)=(delta')^2*(1+2*t)^2/t := by
    rw [e₀,hDelta,delta]
    field_simp
    <;> ring
  have hV1 : p₁*(1-p₁)=(delta')^2*(2*(1+t)^2)/t := by
    rw [e₁,hDelta,delta]
    field_simp
    <;> ring
  change 1/(7*B) ≤ delta' ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · have hscale : 0 < 7*B := by linarith
    rw [hDelta]
    by_cases ht' : t ≤ 1
    · have he : 1/(7*B) ≤ (1:ℚ)/7 := by
        apply (div_le_div_iff₀ hscale (show (0:ℚ) < 7 by norm_num)).2
        linarith
      exact he.trans (delta_middle _ ht ht')
    · have hT1 : 1 ≤ t := by linarith
      have hp₁ : 1+t ≤ 2*t := by linarith
      have hq₁ : 1+2*t ≤ 3*t := by linarith
      rw [delta,div_le_div_iff₀ hscale (mul_pos hp hq)]
      calc
        1*((1+t)*(1+2*t)) ≤ (2*t)*(3*t) := by simpa using mul_le_mul hp₁ hq₁ hq.le (by linarith)
        _ = t*(6*t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hT.le
  · rw [hV0]
    have bound : (1+2*t)^2/t ≤ 18*B := by
      apply (div_le_iff₀ hT).2
      have he : 1 ≤ (5/2)*t := by linarith
      have hmul : t*t ≤ B*t := mul_le_mul_of_nonneg_right htB hT.le
      have hb : t ≤ B*t := by nlinarith [mul_nonneg hT.le (show 0 ≤ B-1 by linarith)]
      nlinarith
    calc
      _ = (delta')^2*((1+2*t)^2/t) := by ring
      _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left bound (sq_nonneg delta')
  · rw [hV1]
    have bound : 2*(1+t)^2/t ≤ 18*B := by
      apply (div_le_iff₀ hT).2
      have he : 2 ≤ 5*t := by linarith
      have hmul : t*t ≤ B*t := mul_le_mul_of_nonneg_right htB hT.le
      have hb : t ≤ B*t := by nlinarith [mul_nonneg hT.le (show 0 ≤ B-1 by linarith)]
      nlinarith
    calc
      _ = (delta')^2*(2*(1+t)^2/t) := by ring
      _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left bound (sq_nonneg delta')

set_option maxHeartbeats 600000 in
theorem use_probe {r b n : ℕ} (q : Probe r) (hq : Legal b q) (t : ℚ)
    (ht : 2/5 ≤ t) (hb : t ≤ bookScale r b)
    (h0 : diff false q=1/(1+t)) (h1 : diff true q=1/(1+2*t))
    (hsize : 648*bookScale r b ≤ (n:ℚ)) :
    ∃ c : ℕ,
      3/4 ≤ (Finset.univ.filter (fun s : Fin n→Mask r=>c ≤ draws (fun X=>¬Same X) s)).sum (sample (P false q)) ∧
      3/4 ≤ (Finset.univ.filter (fun s : Fin n→Mask r=>¬c ≤ draws (fun X=>¬Same X) s)).sum (sample (P true q)) := by
  let B := bookScale r b
  let E (x : Mask r) := ¬Same x
  let p₀ := chance (P false q) E
  let p₁ := chance (P true q) E
  have er (on : Bool) : chance (P on q) E=diff on q := chance_mass _ _
  have e₀ : p₀=1/(1+t) := (er false).trans h0
  have e₁ : p₁=1/(1+2*t) := (er true).trans h1
  have hb1 : 1 ≤ B := le_max_left _ _
  obtain ⟨hG,hV0,hV1⟩ := prob_stats t B hb1 ht hb p₀ p₁ e₀ e₁
  have hn : (0:ℚ) < n := by linarith
  have hB : 0 < B := book_scale_pos r b
  have hd : 0 < p₀-p₁ := (by positivity : 0 < 1/(7*B)).trans_le hG
  have p0 : 0 ≤ p₀ := (chance_range _ (legal_nonneg _ _) (legal_mass false q hq) E).1
  have p1 : 0 ≤ p₁ := (chance_range _ (legal_nonneg _ _) (legal_mass true q hq) E).1
  have hGap : 6 ≤ (n:ℚ)*(p₀-p₁) := by
    have H := mul_le_mul_of_nonneg_left hG hn.le
    have h : (6:ℚ) ≤ (n:ℚ)/(7*B) := (le_div_iff₀ (by positivity)).2 (by linarith)
    simpa only [mul_one_div] using h.trans (by simpa only [mul_one_div] using H)
  obtain ⟨c,hc₀,hc₁⟩ := rounded_cut n p₀ p₁ p0 p1 hGap
  let d := (n:ℚ)*(p₀-p₁)/3
  have hd0 : 0 < d := by positivity
  let F (x : Fin n→Mask r) := c ≤ draws E x
  let yes : Finset (Fin n→Mask r) := Finset.univ.filter (fun s=>c ≤ draws (fun X=>¬Same X) s)
  let no : Finset (Fin n→Mask r) := Finset.univ.filter (fun s=>¬c ≤ draws (fun X=>¬Same X) s)
  have hyes (x : Fin n→Mask r) : x ∈ yes↔F x := by simp only [yes,Finset.mem_filter,Finset.mem_univ,true_and]; rfl
  have hno (x : Fin n→Mask r) : x ∈ no↔¬F x := by simp only [no,Finset.mem_filter,Finset.mem_univ,true_and]; rfl
  have bnd (p : ℚ) (hp : p*(1-p) ≤ 18*B*(p₀-p₁)^2) :
      (n:ℚ)*p*(1-p) ≤ d^2*(1/4) := by
    calc
      _ = (n:ℚ)*(p*(1-p)) := by ring
      _ ≤ (n:ℚ)*(18*B*(p₀-p₁)^2) := mul_le_mul_of_nonneg_left hp hn.le
      _ = (18*B)*((n:ℚ)*(p₀-p₁)^2) := by ring
      _ ≤ ((n:ℚ)/36)*((n:ℚ)*(p₀-p₁)^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by dsimp only [d]; ring
  have a0 : d^2*no.sum (sample (P false q)) ≤ d^2*(1/4) := by
    apply (dev_prob n _ (legal_nonneg _ _) (legal_mass false q hq) E _ d ?_).trans (bnd p₀ hV0)
    intro x hx
    have hh : (draws E x : ℚ) ≤ c := by
      exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge ((hno x).1 hx)))
    have he : centered (P false q) E x ≤ -d := by
      change (draws E x:ℚ)-(n:ℚ)*p₀ ≤ -d
      dsimp only [d]
      linarith
    nlinarith [mul_nonneg (show 0 ≤ -centered (P false q) E x-d by linarith)
      (show 0 ≤ -centered (P false q) E x+d by linarith)]
  have a1 : d^2*yes.sum (sample (P true q)) ≤ d^2*(1/4) := by
    apply (dev_prob n _ (legal_nonneg _ _) (legal_mass true q hq) E _ d ?_).trans (bnd p₁ hV1)
    intro x hx
    have hh : (c:ℚ) ≤ draws E x := by exact_mod_cast (hyes x).1 hx
    have he : d ≤ centered (P true q) E x := by
      change d ≤ (draws E x:ℚ)-(n:ℚ)*p₁
      dsimp only [d]
      linarith
    nlinarith [mul_nonneg (show 0 ≤ centered (P true q) E x-d by linarith)
      (show 0 ≤ centered (P true q) E x+d by linarith)]
  have hx := (le_of_mul_le_mul_left a0 (by positivity : 0 < d^2))
  have hy := (le_of_mul_le_mul_left a1 (by positivity : 0 < d^2))
  refine ⟨c,?_⟩
  change 3/4 ≤ yes.sum (sample (P false q)) ∧ 3/4 ≤ no.sum (sample (P true q))
  exact ⟨missing_complement n _ (legal_mass false q hq) yes no (fun x=>(hno x).trans (not_congr (hyes x).symm)) hx,
    missing_complement n _ (legal_mass true q hq) no yes
      (fun x=>(hyes x).trans (not_not.symm.trans (not_congr (hno x).symm))) hy⟩

theorem test_book (r b n : ℕ) (h : 648*bookScale r b ≤ (n:ℚ)) :
    ∃ q : Probe r,Legal b q ∧ ∃ c : ℕ,
      3/4 ≤ (Finset.univ.filter (fun s : Fin n→Mask r=>c ≤ draws (fun X=>¬Same X) s)).sum (sample (P false q)) ∧
      3/4 ≤ (Finset.univ.filter (fun s : Fin n→Mask r=>¬c ≤ draws (fun X=>¬Same X) s)).sum (sample (P true q)) := by
  let k := min r (b-1)
  have hj : ∃ j ≤ k,2/5 ≤ xx r j ∧ xx r j ≤ bookScale r b := by
    by_cases hx : 1 ≤ xx r k
    · exact ⟨k,le_rfl,(by norm_num : (2:ℚ)/5 ≤ 1).trans hx,le_max_right _ _⟩
    · obtain ⟨j,hj,hlo,hhi,_⟩ := (book_result r b).2.2.2 (lt_of_not_ge hx)
      exact ⟨j,hj,hlo,hhi.trans (le_max_left _ _)⟩
  obtain ⟨j,hj,hlo,hhi⟩ := hj
  obtain ⟨hl,h0,h1⟩ := (book_result r b).2.1 j hj
  exact ⟨probe r b j,hl,use_probe _ hl _ hlo hhi h0 h1 h⟩

set_option maxHeartbeats 450000 in

theorem finish1897 :
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (r b : Nat),
  let V := Sum Bool (Fin r)
  let Mask := Finset V
  let Probe := Mask × Mask
  let u : V := Sum.inl false
  let v : V := Sum.inl true
  let pair : V → V → Mask → Nat := fun a c X => if (a ∈ X ↔ c ∈ X) then 2 else 1
  let mass : Bool → Mask → Nat := fun on X =>
    (if on = true then pair u v X else 1) * (Finset.univ : Finset (Fin r)).prod
      (fun i => pair u (Sum.inr i) X * pair v (Sum.inr i) X)
  let wt : Bool → Probe → Mask → Nat := fun on q X =>
    if q.1 ⊆ X ∧ Disjoint q.2 X then mass on X else 0
  let P : Bool → Probe → Mask → ℚ := fun on q X =>
    (wt on q X : ℚ) / ((Finset.univ.sum (wt on q) : Nat) : ℚ)
  let legal := fun q : Probe => Disjoint q.1 q.2 ∧ (q.1 ∪ q.2).card ≤ b
  let k := min r (b-1)
  let x := fun j : Nat => ((5 : ℚ)/4)^(r-j) / 2^j
  let scale := max 1 (x k)
  ∀ n : Nat,
  let Trace := Fin n → Mask
  let Policy := Fin n → Trace → Probe
  let causal := fun f : Policy => ∀ (i : Fin n) (s t : Trace),
    (∀ j : Fin n, j < i → s j = t j) → f i s = f i t
  let law : Bool → Policy → Trace → ℚ := fun on f s =>
    (Finset.univ : Finset (Fin n)).prod (fun i => P on (f i s) (s i))
  (∀ f : Policy, causal f → (∀ i s, legal (f i s)) →
    let tv := ((Finset.univ : Finset Trace).sum (fun s => abs (law false f s - law true f s))) / 2
    2 * scale * tv ≤ (n : ℚ)) ∧
  (648 * scale ≤ (n : ℚ) → ∃ q : Probe, legal q ∧ ∃ c : Nat,
    let saysAbsent := fun s : Trace =>
      c ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => ¬(u ∈ s i ↔ v ∈ s i))).card
    3/4 ≤ ((Finset.univ : Finset Trace).filter saysAbsent).sum (law false (fun _ _ => q)) ∧
    3/4 ≤ ((Finset.univ : Finset Trace).filter (fun s => ¬saysAbsent s)).sum
      (law true (fun _ _ => q))) := by
  intro r b V Mask Probe u v pair' mass' wt' P' legal k x scale n Trace Policy causal law
  have hPair (a c : V) (S : Mask) : pair' a c S=pair a c S := rfl
  have hMass (on : Bool) (S : Mask) : mass' on S=mass on S := by
    unfold mass' mass
    apply congrArg₂ (· * ·)
    · by_cases h : on=true
      · simpa only [h,ite_true] using hPair u v S
      · simp only [h,Bool.false_eq_true,ite_false]
    · apply Finset.prod_congr rfl
      intro i _
      exact congrArg₂ (· * ·) (hPair u (.inr i) S) (hPair v (.inr i) S)
  have hWt (on : Bool) (q : Probe) (S : Mask) : wt' on q S=wt on q S := by
    unfold wt' wt
    by_cases h : q.1 ⊆ S ∧ Disjoint q.2 S
    · simpa only [h,true_and,ite_true] using hMass on S
    · simp only [h,ite_false]
  have hP (on : Bool) (q : Probe) (S : Mask) : P' on q S=P on q S := by
    unfold P' P
    apply congrArg₂ (· / ·)
    · exact congrArg (fun j : ℕ => (j : ℚ)) (hWt on q S)
    · apply congrArg (fun j : ℕ => (j : ℚ))
      apply Finset.sum_congr
      · ext S
        simp only [Finset.mem_univ]
      · intro S _
        exact hWt on q S
  have hLaw (on : Bool) (f : Policy) (s : Trace) : law on f s=outcome (P on) n f s := by
    unfold law outcome
    exact Finset.prod_congr rfl (fun i _=>hP on (f i s) (s i))
  have hScale : scale=bookScale r b := rfl
  have hLegal (q : Probe) : legal q↔Legal b q := Iff.rfl
  refine ⟨?_,?_⟩
  · intro f hf hLegal' tv
    have hTV : tv=((∑ s : Trace,|outcome (P false) n f s-outcome (P true) n f s|)/2) := by
      unfold tv
      apply congrArg (fun t : ℚ => t/2)
      apply Finset.sum_congr
      · ext s
        simp only [Finset.mem_univ]
      · intro s _
        exact congrArg abs (congrArg₂ (· - ·) (hLaw false f s) (hLaw true f s))
    exact (congrArg₂ (fun B t : ℚ => 2*B*t) hScale hTV).le.trans
      (adaptive_book r b n f hf (fun i s=>(hLegal _).1 (hLegal' i s)))
  · intro h
    rw [hScale] at h
    obtain ⟨q,hq,c,h0,h1⟩ := test_book r b n h
    refine ⟨q,(hLegal q).2 hq,c,?_⟩
    intro saysAbsent
    have hT (s : Trace) : saysAbsent s↔c ≤ draws (fun S=>¬Same S) s := by
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      have he : ((Finset.univ : Finset (Fin n)).filter (fun i=>¬(u ∈ s i↔v ∈ s i))).card=
          draws (fun S=>¬Same S) s := by
        unfold draws
        apply congrArg Finset.card
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] <;> rfl
      change c ≤ _↔_
      exact Iff.of_eq (congrArg (fun j : ℕ => c ≤ j) he)
    have hSample (on : Bool) (s : Trace) : sample (P on q) s=law on (fun _ _=>q) s := by
      unfold sample law
      exact Finset.prod_congr rfl (fun i _=>(hP on q (s i)).symm)
    constructor
    · refine h0.trans_eq ?_
      apply Finset.sum_congr
      · ext s
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact (hT s).symm
      · intro s _
        exact hSample false s
    · refine h1.trans_eq ?_
      apply Finset.sum_congr
      · ext s
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact not_congr (hT s).symm
      · intro s _
        exact hSample true s

end
end PEqualNP.Outside.L_lib_1897_aux


theorem PEqualNP.Outside.L_lib_1897 :
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (r b : Nat),
  let V := Sum Bool (Fin r)
  let Mask := Finset V
  let Probe := Mask × Mask
  let u : V := Sum.inl false
  let v : V := Sum.inl true
  let pair : V → V → Mask → Nat := fun a c X => if (a ∈ X ↔ c ∈ X) then 2 else 1
  let mass : Bool → Mask → Nat := fun on X =>
    (if on = true then pair u v X else 1) * (Finset.univ : Finset (Fin r)).prod
      (fun i => pair u (Sum.inr i) X * pair v (Sum.inr i) X)
  let wt : Bool → Probe → Mask → Nat := fun on q X =>
    if q.1 ⊆ X ∧ Disjoint q.2 X then mass on X else 0
  let P : Bool → Probe → Mask → ℚ := fun on q X =>
    (wt on q X : ℚ) / ((Finset.univ.sum (wt on q) : Nat) : ℚ)
  let legal := fun q : Probe => Disjoint q.1 q.2 ∧ (q.1 ∪ q.2).card ≤ b
  let k := min r (b-1)
  let x := fun j : Nat => ((5 : ℚ)/4)^(r-j) / 2^j
  let scale := max 1 (x k)
  ∀ n : Nat,
  let Trace := Fin n → Mask
  let Policy := Fin n → Trace → Probe
  let causal := fun f : Policy => ∀ (i : Fin n) (s t : Trace),
    (∀ j : Fin n, j < i → s j = t j) → f i s = f i t
  let law : Bool → Policy → Trace → ℚ := fun on f s =>
    (Finset.univ : Finset (Fin n)).prod (fun i => P on (f i s) (s i))
  (∀ f : Policy, causal f → (∀ i s, legal (f i s)) →
    let tv := ((Finset.univ : Finset Trace).sum (fun s => abs (law false f s - law true f s))) / 2
    2 * scale * tv ≤ (n : ℚ)) ∧
  (648 * scale ≤ (n : ℚ) → ∃ q : Probe, legal q ∧ ∃ c : Nat,
    let saysAbsent := fun s : Trace =>
      c ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => ¬(u ∈ s i ↔ v ∈ s i))).card
    3/4 ≤ ((Finset.univ : Finset Trace).filter saysAbsent).sum (law false (fun _ _ => q)) ∧
    3/4 ≤ ((Finset.univ : Finset Trace).filter (fun s => ¬saysAbsent s)).sum
      (law true (fun _ _ => q))) := by
  exact PEqualNP.Outside.L_lib_1897_aux.finish1897
