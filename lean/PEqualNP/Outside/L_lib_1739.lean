import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1739_aux

open Finset
open scoped BigOperators

noncomputable def pickSet {α : Type*} [Fintype α] (P : α → Prop) : Finset α :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  univ.filter P

theorem mem_pick {α : Type*} [Fintype α] {P : α → Prop} {x : α} :
    x∈pickSet P ↔ P x := by simp [pickSet]

theorem transport_card {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) (he : ∀ a, P a ↔ Q (e a)) :
    (pickSet P).card=(pickSet Q).card := by
  apply card_bij (fun a _ => e a)
  · exact fun a ha => mem_pick.mpr ((he a).mp (mem_pick.mp ha))
  · exact fun _ _ _ _ h => e.injective h
  · intro b hb
    refine ⟨e.symm b,mem_pick.mpr ((he _).mpr ?_),e.apply_symm_apply b⟩
    simpa only [Equiv.apply_symm_apply] using mem_pick.mp hb

def Ideal {α : Type*} (r : α → α → Prop) (X : Finset α) :=
  ∀ i j, r i j → j∈X → i∈X

abbrev V (n : ℕ) := Fin n
abbrev Mask (p : ℕ) := Finset (Fin p)

def Cover {n : ℕ} (E : Finset (V n × V n)) (X : Finset (V n)) :=
  ∀ e∈E, e.1∈X ∨ e.2∈X

def Minimum {n : ℕ} (E : Finset (V n×V n)) (w : V n → ℕ) (X : Finset (V n)) :=
  Cover E X ∧ ∀ T, Cover E T → X.sum w≤T.sum w

noncomputable def Host (p : ℕ) (a : Fin p → ℕ) (m : Mask p → ℕ) (cap : Option ℕ) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ (n : ℕ) (G : Finset (V n × V n)) (s : V p → V n) (w : V n → ℕ) (shore : Finset (V n)),
    cap.elim True (fun t => n≤t) ∧ Function.Injective s ∧
    (∀ i, w (s i)=a i ∧ s i∈shore) ∧
    (∀ e∈G, e.1 < e.2 ∧ (e.1∈shore ↔ e.2∉shore)) ∧
    ∀ X : Mask p,
      (univ.filter (fun C : Finset (V n) =>
        Cover G C ∧ univ.filter (fun i => s i∉C)=X ∧
        ∀ T, Cover G T → C.sum w≤T.sum w)).card=m X

section lattice

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Family (α : Type*) := Finset (Finset α)
def Closed (F : Family α) :=
  (∀ A∈F, ∀ B∈F, A∪B∈F) ∧ ∀ A∈F, ∀ B∈F, A∩B∈F

noncomputable def meetAll (A : Family α) : Finset α :=
  pickSet (fun a => ∀ X∈A, a∈X)
def joinAll (A : Family α) : Finset α := A.biUnion id

theorem mem_meet {A : Family α} {a : α} :
    a∈meetAll A ↔ ∀ X∈A, a∈X := mem_pick

theorem mem_join {A : Family α} {a : α} :
    a∈joinAll A ↔ ∃ X∈A, a∈X := mem_biUnion

theorem meet_inside {F A : Family α} (hF : Closed F) (hA : A⊆F) (hne : A.Nonempty) :
    meetAll A∈F := by
  induction A using Finset.induction_on with
  | empty => simp at hne
  | insert X A hXA ih =>
    by_cases hA' : A.Nonempty
    · have h : meetAll (insert X A)=X∩meetAll A := by
        ext a
        simp only [mem_meet,mem_insert,or_imp,forall_and,forall_eq,mem_inter]
      rw [h]
      exact hF.2 X (hA (mem_insert_self ..)) _ (ih (fun a ha => hA (mem_insert_of_mem ha)) hA')
    · have h : A=∅ := by simpa using hA'
      subst A
      have he : meetAll ({X} : Family α)=X := by ext a; simp [mem_meet]
      rw [insert_empty_eq,he]
      exact hA (mem_insert_self ..)

theorem join_inside {F A : Family α} (hF : Closed F) (hA : A⊆F) (hne : A.Nonempty) :
    joinAll A∈F := by
  induction A using Finset.induction_on with
  | empty => simp at hne
  | insert X A hXA ih =>
    by_cases hA' : A.Nonempty
    · have h : joinAll (insert X A)=X∪joinAll A := by
        ext a
        simp only [mem_join,mem_insert,mem_union]
        constructor
        · rintro ⟨j,rfl|hj,h⟩
          · exact Or.inl h
          · exact Or.inr ⟨j,hj,h⟩
        · rintro (h|⟨j,hj,h⟩)
          · exact ⟨X,Or.inl rfl,h⟩
          · exact ⟨j,Or.inr hj,h⟩
      rw [h]
      exact hF.1 X (hA (mem_insert_self ..)) _ (ih (fun a ha => hA (mem_insert_of_mem ha)) hA')
    · have h : A=∅ := by simpa using hA'
      subst A
      have he : joinAll ({X} : Family α)=X := by ext a; simp [mem_join]
      rw [insert_empty_eq,he]
      exact hA (mem_insert_self ..)

def pattern (F : Family α) (i : α) : Family α := F.filter (fun X => i∈X)

theorem mem_pattern {F : Family α} {i : α} {X : Finset α} :
    X∈pattern F i ↔ X∈F ∧ i∈X := mem_filter

def patterns (F : Family α) : Finset (Family α) :=
  (univ.image (pattern F)).filter (fun A => A.Nonempty ∧ A≠F)

theorem mem_patterns {F : Family α} {A : Family α} :
    A∈patterns F ↔ (∃ i, pattern F i=A) ∧ A.Nonempty ∧ A≠F := by
  simp [patterns]

theorem pattern_sub (F : Family α) (i : α) : pattern F i⊆F :=
  fun _ h => (mem_pattern.mp h).1

theorem pattern_class {F : Family α} (i : α) :
    pattern F i=∅ ∨ pattern F i=F ∨ pattern F i∈patterns F := by
  by_cases h : (pattern F i).Nonempty
  · by_cases e : pattern F i=F
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (mem_patterns.mpr ⟨⟨i,rfl⟩,h,e⟩))
  · exact Or.inl (by simpa using h)

theorem member_forced {F : Family α} {i : α} {X : Finset α} (hX : X∈F)
    (h : pattern F i=F) : i∈X :=
  (mem_pattern.mp (h.symm ▸ hX)).2

theorem pattern_generator {F : Family α} (A : Family α) (hA : A∈patterns F) (X : Finset α) (hX : X∈F) :
    X∈A ↔ meetAll A⊆X := by
  obtain ⟨⟨a,ha⟩,_,_⟩ := mem_patterns.mp hA
  refine ⟨fun h i hi => (mem_meet.mp hi) X h,?_⟩
  intro h
  have h0 : a∈meetAll A := mem_meet.mpr fun Y hY => (mem_pattern.mp (ha.symm ▸ hY)).2
  rw [← ha]
  exact mem_pattern.mpr ⟨hX,h h0⟩

theorem pattern_card {F : Family α} (hF : Closed F) (hf : F.Nonempty) :
    (patterns F).card≤F.card-1 := by
  have hB := meet_inside hF Subset.rfl hf
  let B := F.erase (meetAll F)
  have f (A : patterns F) : meetAll A.val∈B := by
    obtain ⟨⟨i,hi⟩,hn,hne⟩ := mem_patterns.mp A.prop
    have hAv : A.val⊆F := hi ▸ pattern_sub F i
    have hM : meetAll A.val∈F := meet_inside hF hAv hn
    apply mem_erase.mpr
    refine ⟨fun h => hne ?_,hM⟩
    apply Subset.antisymm hAv
    intro X hX
    apply (pattern_generator A.val A.prop X hX).mpr
    rw [h]
    exact fun i hi => mem_meet.mp hi X hX
  let enc (A : patterns F) : B := ⟨meetAll A.val,f A⟩
  have hTo : Function.Injective enc := by
    intro A A' he
    apply Subtype.ext
    have hs : meetAll A.val=meetAll A'.val := congrArg (fun i : B => i.val) he
    have H (A : patterns F) : A.val⊆F := by
      obtain ⟨⟨i,hi⟩,_,_⟩ := mem_patterns.mp A.prop
      exact hi ▸ pattern_sub F i
    apply Subset.antisymm
    · intro X hX
      exact (pattern_generator A'.val A'.prop X (H A hX)).mpr
        (hs ▸ (pattern_generator A.val A.prop X (H A hX)).mp hX)
    · intro X hX
      exact (pattern_generator A.val A.prop X (H A' hX)).mpr
        (hs.symm ▸ (pattern_generator A'.val A'.prop X (H A' hX)).mp hX)
  have H := Fintype.card_le_of_injective enc hTo
  simpa only [Fintype.card_coe,B,card_erase_of_mem hB] using H

def PatternIdeal (F : Family α) (I : Finset (Family α)) :=
  I⊆patterns F ∧ ∀ P∈I, ∀ Q∈patterns F, P⊆Q → Q∈I

def project (F : Family α) (X : Finset α) :=
  (patterns F).filter (fun A => X∈A)

theorem mem_project {F : Family α} {X : Finset α} {A : Family α} :
    A∈project F X ↔ A∈patterns F ∧ X∈A := mem_filter

theorem project_ideal (F : Family α) (X : Finset α) : PatternIdeal F (project F X) :=
  ⟨fun _ h => (mem_project.mp h).1,fun _ hp _ hq hs => mem_project.mpr ⟨hq,hs (mem_project.mp hp).2⟩⟩

theorem project_inj {F : Family α} {X Y : Finset α} (hX : X∈F) (hY : Y∈F)
    (h : project F X=project F Y) : X=Y := by
  ext i
  rcases pattern_class (F:=F) i with he|he|he
  · have no (A : Finset α) (hA : A∈F) : i∉A := fun ha =>
      Finset.notMem_empty A (he ▸ mem_pattern.mpr ⟨hA,ha⟩)
    exact iff_of_false (no _ hX) (no _ hY)
  · exact iff_of_true (member_forced hX he) (member_forced hY he)
  · have yes (A : Finset α) (hA : A∈F) : i∈A ↔ pattern F i∈project F A := by
      rw [mem_project,mem_pattern]
      simp [he,hA]
    rw [yes X hX,yes Y hY,h]

theorem project_onto {F : Family α} (hF : Closed F) (hFn : F.Nonempty)
    (I : Finset (Family α)) (hI : PatternIdeal F I) :
    ∃ X∈F, project F X=I := by
  classical
  let Z := meetAll F
  let X := Z∪I.biUnion meetAll
  have hZ : Z∈F := meet_inside hF Subset.rfl hFn
  have hX : X∈F := by
    change Z∪I.biUnion meetAll∈F
    have hsub := hI.1
    clear hI
    induction I using Finset.induction_on with
    | empty => simpa using hZ
    | insert A I ha ih =>
      have hA := hsub (mem_insert_self ..)
      obtain ⟨⟨a,hr⟩,hn,_⟩ := mem_patterns.mp hA
      have hM : meetAll A∈F := meet_inside hF (hr ▸ pattern_sub F a) hn
      rw [biUnion_insert,← union_left_comm]
      exact hF.1 _ hM _ (ih (fun a ha => hsub (mem_insert_of_mem ha)))
  refine ⟨X,hX,?_⟩
  ext A
  constructor
  · intro ha
    obtain ⟨hA,hX'⟩ := mem_project.mp ha
    obtain ⟨⟨i,hi⟩,_,hne⟩ := mem_patterns.mp hA
    have hs : i∈X := (mem_pattern.mp (hi.symm ▸ hX')).2
    have hn : i∉Z := by
      intro hZ'
      apply hne
      rw [← hi]
      exact Subset.antisymm (pattern_sub _ _) (fun Y hY =>
        mem_pattern.mpr ⟨hY,mem_meet.mp hZ' Y hY⟩)
    have he : i∈I.biUnion meetAll := (mem_union.mp hs).resolve_left hn
    obtain ⟨P,hP,hiP⟩ := mem_biUnion.mp he
    have hPS : P⊆A := by
      intro Y hY
      rw [← hi]
      have hp := hI.1 hP
      obtain ⟨⟨j,hj⟩,_,_⟩ := mem_patterns.mp hp
      have hY' : Y∈F := (hj ▸ pattern_sub F j) hY
      exact mem_pattern.mpr ⟨hY',mem_meet.mp hiP Y hY⟩
    exact hI.2 P hP A hA hPS
  · intro ha
    have hA := hI.1 ha
    refine mem_project.mpr ⟨hA,?_⟩
    apply (pattern_generator A hA X hX).mpr
    exact fun i hi => mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨A,ha,hi⟩))

noncomputable def mask {p : ℕ} (s : Fin p → α) (X : Finset α) : Mask p :=
  pickSet (fun i => s i∈X)

theorem mem_mask {p : ℕ} {s : Fin p → α} {X : Finset α} {i : Fin p} :
    i∈mask s X ↔ s i∈X := mem_pick

noncomputable def fiber {p : ℕ} (F : Family α) (s : Fin p → α) (A : Mask p) :=
  F.filter (fun X => mask s X=A)

theorem mem_fiber {p : ℕ} {F : Family α} {s : Fin p → α} {A : Mask p} {X : Finset α} :
    X∈fiber F s A ↔ X∈F ∧ mask s X=A := mem_filter

theorem fiber_closed {p : ℕ} {F : Family α} (hF : Closed F) (s : Fin p → α) (A : Mask p) :
    Closed (fiber F s A) := by
  have hw (X : Finset α) (hX : X∈fiber F s A) (i : Fin p) : s i∈X ↔ i∈A := by
    rw [← (mem_fiber.mp hX).2,mem_mask]
  constructor <;> intro X hX Y hY <;> apply mem_fiber.mpr <;>
    refine ⟨?_,by ext i; simp only [mem_mask,mem_union,mem_inter,hw X hX,hw Y hY,or_self,and_self]⟩
  · exact hF.1 X (mem_fiber.mp hX).1 Y (mem_fiber.mp hY).1
  · exact hF.2 X (mem_fiber.mp hX).1 Y (mem_fiber.mp hY).1

noncomputable def localize (B : Family α) (Y : Finset α) := (Y∪meetAll B)∩joinAll B

theorem local_in {p : ℕ} {F : Family α} (hF : Closed F) (s : Fin p → α) (A : Mask p)
    (hB : (fiber F s A).Nonempty) {Y : Finset α} (hY : Y∈F) :
    localize (fiber F s A) Y∈fiber F s A := by
  let B := fiber F s A
  have hSub : B⊆F := fun _ h => (mem_fiber.mp h).1
  have hM := meet_inside (fiber_closed hF s A) Subset.rfl hB
  have hJ := join_inside (fiber_closed hF s A) Subset.rfl hB
  refine mem_fiber.mpr ⟨hF.2 _ (hF.1 _ hY _ (hSub hM)) _ (hSub hJ),?_⟩
  have hh (Z : Finset α) (h : Z∈B) (i : Fin p) :
      s i∈Z ↔ i∈A := by rw [← (mem_fiber.mp h).2,mem_mask]
  ext i
  rw [mem_mask,localize,mem_inter,mem_union,hh _ hM i,hh _ hJ i]
  tauto

theorem pattern_local {F B : Family α} (P : Family α) {i : α} (hi : pattern F i=P)
    (hBF : B⊆F) (hPos : (P∩B).Nonempty) (hNeg : (B\P).Nonempty)
    {Y : Finset α} (hY : Y∈F) (hLocal : localize B Y∈F) :
    localize B Y∈P ↔ Y∈P := by
  obtain ⟨A,hA⟩ := hPos
  obtain ⟨D,hD⟩ := hNeg
  have h1 : i∈joinAll B := mem_join.mpr ⟨A,(mem_inter.mp hA).2,
    (mem_pattern.mp (hi.symm ▸ (mem_inter.mp hA).1)).2⟩
  have h2 : i∉meetAll B := by
    intro h
    have h' := mem_meet.mp h D (mem_sdiff.mp hD).1
    exact (mem_sdiff.mp hD).2 (hi ▸ mem_pattern.mpr ⟨hBF (mem_sdiff.mp hD).1,h'⟩)
  have he : i∈localize B Y ↔ i∈Y := by
    simp only [localize,mem_inter,mem_union,h1,h2,or_false,and_true]
  rw [← hi,mem_pattern,mem_pattern,he]
  simp only [hY,hLocal,true_and]

end lattice

section host_decode

variable {n : ℕ}

def toggle (S X : Finset (V n)) := (S\X)∪(X\S)

theorem toggle_mem (S X : Finset (V n)) (a : V n) (h : a∈S) :
    a∈toggle S X ↔ a∉X := by simp [toggle,h]
theorem toggle_out (S X : Finset (V n)) (a : V n) (h : a∉S) :
    a∈toggle S X ↔ a∈X := by simp [toggle,h]

def toggle_equiv (S : Finset (V n)) : Finset (V n) ≃ Finset (V n) where
  toFun := toggle S
  invFun := toggle S
  left_inv := by
    intro X
    ext a
    by_cases h : a∈S
    · simp [toggle_mem,h]
    · simp [toggle_out,h]
  right_inv := by
    intro X
    ext a
    by_cases h : a∈S
    · simp [toggle_mem,h]
    · simp [toggle_out,h]

theorem toggle_sum (S X Y : Finset (V n)) (w : V n → ℕ) :
    (toggle S (X∪Y)).sum w+(toggle S (X∩Y)).sum w=(toggle S X).sum w+(toggle S Y).sum w := by
  classical
  have H (A : Finset (V n)) : A.sum w=∑ i : V n, if i∈A then w i else 0 := by
    rw [← sum_filter]
    congr 1
    ext i
    simp
  simp only [H,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases ha : a∈S <;> by_cases hx : a∈X <;> by_cases hy : a∈Y <;>
    simp [toggle_mem,toggle_out,ha,hx,hy]

def Implices (E : Finset (V n × V n)) (S X : Finset (V n)) :=
  ∀ e∈E, (e.1∈S → e.1∈X → e.2∈X) ∧ (e.2∈S → e.2∈X → e.1∈X)

theorem switch_cover (E : Finset (V n×V n)) (S X : Finset (V n))
    (hS : ∀ e∈E, e.1∈S ↔ e.2∉S) : Cover E (toggle S X) ↔ Implices E S X := by
  constructor
  · intro h e he
    constructor
    · intro heS hx
      have h₂ := (hS e he).mp heS
      have H := h e he
      rw [toggle_mem S X _ heS,toggle_out S X _ h₂] at H
      exact H.resolve_left (not_not_intro hx)
    · intro heS hx
      have h₁ : e.1∉S := fun hh => (hS e he).mp hh heS
      have H := h e he
      rw [toggle_out S X _ h₁,toggle_mem S X _ heS] at H
      exact H.resolve_right (not_not_intro hx)
  · intro h e he
    by_cases heS : e.1∈S
    · have h₂ := (hS e he).mp heS
      rw [toggle_mem S X _ heS,toggle_out S X _ h₂]
      by_cases hx : e.1∈X
      · exact Or.inr ((h e he).1 heS hx)
      · exact Or.inl hx
    · have h₂ : e.2∈S := Classical.not_not.mp (fun h => heS ((hS e he).mpr h))
      rw [toggle_out S X _ heS,toggle_mem S X _ h₂]
      by_cases hx : e.2∈X
      · exact Or.inl ((h e he).2 h₂ hx)
      · exact Or.inr hx

theorem switch_closed (E : Finset (V n×V n)) (S X Y : Finset (V n))
    (hS : ∀ e∈E, e.1∈S ↔ e.2∉S) (hX : Cover E (toggle S X)) (hY : Cover E (toggle S Y)) :
    Cover E (toggle S (X∪Y)) ∧ Cover E (toggle S (X∩Y)) := by
  have hX := (switch_cover E S X hS).mp hX
  have hY := (switch_cover E S Y hS).mp hY
  constructor
  · apply (switch_cover E S (X∪Y) hS).mpr
    intro e he
    have hx := hX e he
    have hy := hY e he
    simp only [mem_union]
    tauto
  · apply (switch_cover E S (X∩Y) hS).mpr
    intro e he
    have hx := hX e he
    have hy := hY e he
    simp only [mem_inter]
    tauto

noncomputable def cover_family (E : Finset (V n×V n)) (S : Finset (V n)) (w : V n → ℕ) :=
  pickSet (fun X => Minimum E w (toggle S X))

theorem family_closed (E : Finset (V n×V n)) (S : Finset (V n)) (w : V n → ℕ)
    (hS : ∀ e∈E, e.1∈S ↔ e.2∉S) : Closed (cover_family E S w) := by
  have step (X Y : Finset (V n)) (hX : Minimum E w (toggle S X)) (hY : Minimum E w (toggle S Y)) :
      Minimum E w (toggle S (X∪Y)) ∧ Minimum E w (toggle S (X∩Y)) := by
    obtain ⟨hU,hI⟩ := switch_closed E S X Y hS hX.1 hY.1
    have hEq := toggle_sum S X Y w
    have h1 := hX.2 _ hU
    have h2 := hY.2 _ hI
    have hu : (toggle S (X∪Y)).sum w=(toggle S X).sum w := by omega
    have hi : (toggle S (X∩Y)).sum w=(toggle S Y).sum w := by omega
    exact ⟨⟨hU,fun Z hz => hu ▸ hX.2 Z hz⟩,⟨hI,fun Z hz => hi ▸ hY.2 Z hz⟩⟩
  constructor
  · intro X hx Y hy
    have hX : Minimum E w (toggle S X) := (mem_pick (P:=fun Z => Minimum E w (toggle S Z))).mp hx
    have hY : Minimum E w (toggle S Y) := (mem_pick (P:=fun Z => Minimum E w (toggle S Z))).mp hy
    exact (mem_pick (P:=fun Z => Minimum E w (toggle S Z))).mpr (step X Y hX hY).1
  · intro X hx Y hy
    have hX : Minimum E w (toggle S X) := (mem_pick (P:=fun Z => Minimum E w (toggle S Z))).mp hx
    have hY : Minimum E w (toggle S Y) := (mem_pick (P:=fun Z => Minimum E w (toggle S Z))).mp hy
    exact (mem_pick (P:=fun Z => Minimum E w (toggle S Z))).mpr (step X Y hX hY).2

theorem fiber_card_from_host {p n : ℕ} (s : Fin p → V n) (E : Finset (V n×V n))
    (w : V n → ℕ) (S : Finset (V n)) (hs : ∀ i, s i∈S) (X : Mask p) :
    (fiber (cover_family E S w) s X).card =
      (pickSet (fun C : Finset (V n) =>
        Cover E C ∧ pickSet (fun i => s i∉C)=X ∧ ∀ T, Cover E T → C.sum w≤T.sum w)).card := by
  have eq (Y : Finset (V n)) : mask s Y=pickSet (fun i => s i∉toggle S Y) := by
    ext i
    rw [mem_mask,mem_pick,toggle_mem _ _ _ (hs i),not_not]
  have h (Y : Finset (V n)) : Y∈fiber (cover_family E S w) s X ↔
      Cover E (toggle S Y) ∧ pickSet (fun i => s i∉toggle S Y)=X ∧
        ∀ T, Cover E T → (toggle S Y).sum w≤T.sum w := by
    simp only [mem_fiber,cover_family,mem_pick,eq,Minimum]
    tauto
  change (fiber (cover_family E S w) s X).card=_
  rw [show fiber (cover_family E S w) s X=pickSet (fun Y => Y∈fiber (cover_family E S w) s X) by
    ext A; simp only [mem_pick]]
  exact transport_card (toggle_equiv S) _ _ h

end host_decode

section compression

variable {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
variable {F : Family α} {s : Fin p → α} {r : Fin p → Fin p → Prop}

abbrev Ptn (α : Type*) := Finset (Finset α)
noncomputable def vp (F : Family α) (s : Fin p → α) (i : Fin p) := pattern F (s i)

def Support (F : Family α) (s : Fin p → α) (r : Fin p → Fin p → Prop) :=
  ∀ X : Mask p, (fiber F s X).Nonempty ↔ Ideal r X

def Hits (r : Fin p → Fin p → Prop) (Q : Finset (Mask p)) :=
  ∀ A B : Mask p, (∀ i∈A, ∀ j∈B, r i j) → ∃ X∈Q, A⊆X ∧ Disjoint B X

noncomputable def visible (F : Family α) (s : Fin p → α) : Finset (Ptn α) :=
  univ.image (vp F s)
noncomputable def hidden (F : Family α) (s : Fin p → α) : Finset (Ptn α) :=
  patterns F\visible F s

theorem vp_live (hs : Support F s r) (i : Fin p) : vp F s i∈patterns F := by
  have lo : (fiber F s ∅).Nonempty := (hs ∅).mpr (by simp [Ideal])
  have hi : (fiber F s univ).Nonempty := (hs univ).mpr (by simp [Ideal])
  obtain ⟨A,hA⟩ := lo
  obtain ⟨B,hB⟩ := hi
  have hM : s i∈B := mem_mask.mp ((mem_fiber.mp hB).2.symm ▸ mem_univ i)
  have hN : s i∉A := fun h => notMem_empty i ((mem_fiber.mp hA).2 ▸ mem_mask.mpr h)
  refine mem_patterns.mpr ⟨⟨s i,rfl⟩,⟨B,mem_pattern.mpr ⟨(mem_fiber.mp hB).1,hM⟩⟩,?_⟩
  exact fun h => hN (member_forced (mem_fiber.mp hA).1 h)

theorem vp_rel (hs : Support F s r) (ht : ∀ i j k, r i j → r j k → r i k) (i j : Fin p) :
    vp F s j⊆vp F s i ↔ i=j ∨ r i j := by
  constructor
  · intro he
    let X := pickSet (fun i => i=j ∨ r i j)
    have hX : Ideal r X := by
      intro a b hR hb
      rcases mem_pick.mp hb with rfl|h
      · exact mem_pick.mpr (Or.inr hR)
      · exact mem_pick.mpr (Or.inr (ht _ _ _ hR h))
    obtain ⟨A,hA⟩ := (hs X).mpr hX
    have hu : s j∈A := mem_mask.mp ((mem_fiber.mp hA).2.symm ▸ mem_pick.mpr (Or.inl rfl))
    have hv := (mem_pattern.mp (he (mem_pattern.mpr ⟨(mem_fiber.mp hA).1,hu⟩))).2
    have hmem : i∈mask s A := mem_mask.mpr hv
    rw [(mem_fiber.mp hA).2] at hmem
    exact (mem_pick (P:=fun i => i=j ∨ r i j)).mp hmem
  · rintro (rfl|he)
    · exact Subset.rfl
    · intro X hX
      obtain ⟨hF,hj⟩ := mem_pattern.mp hX
      have h : Ideal r (mask s X) :=
        (hs (mask s X)).mp ⟨X,mem_fiber.mpr ⟨hF,rfl⟩⟩
      exact mem_pattern.mpr ⟨hF,mem_mask.mp (h i j he (mem_mask.mpr hj))⟩

theorem vp_inj (hs : Support F s r) (ht : ∀ i j k, r i j → r j k → r i k) (hr : ∀ i, ¬r i i) :
    Function.Injective (vp F s) := by
  intro i j he
  have hL := (vp_rel hs ht i j).mp he.symm.le
  have hR := (vp_rel hs ht j i).mp he.le
  rcases hL with h|h
  · exact h
  · rcases hR with e|e
    · exact e.symm
    · exact (hr i (ht _ _ _ h e)).elim

def closure (F : Family α) (A : Finset (Ptn α)) : Finset (Ptn α) :=
  (patterns F).filter (fun P => ∃ J∈A, J⊆P)

theorem mem_closure {A : Finset (Ptn α)} {P : Ptn α} :
    P∈closure F A ↔ P∈patterns F ∧ ∃ J∈A, J⊆P := mem_filter

theorem closed_ideal (A : Finset (Ptn α)) : PatternIdeal F (closure F A) :=
  ⟨fun _ he => (mem_closure.mp he).1,fun P hp Q hq hPS =>
    mem_closure.mpr ⟨hq,by obtain ⟨J,hJ,h⟩ := (mem_closure.mp hp).2; exact ⟨J,hJ,h.trans hPS⟩⟩⟩

noncomputable def freeOn (F : Family α) (s : Fin p → α) (X : Mask p) :=
  (patterns F).filter (fun P => (P∩fiber F s X).Nonempty ∧ (fiber F s X\P).Nonempty)

theorem mem_free {X : Mask p} {P : Ptn α} :
    P∈freeOn F s X ↔ P∈patterns F ∧ (P∩fiber F s X).Nonempty ∧ (fiber F s X\P).Nonempty :=
  mem_filter

theorem sample_hits (hF : Closed F) (hs : Support F s r) (ht : ∀ i j k, r i j → r j k → r i k)
    (Q : Finset (Mask p)) (hQ : ∀ X∈Q, Ideal r X) (hH : Hits r Q)
    (P : Ptn α) (hP : P∈hidden F s) :
    ∃ X∈Q, P∈freeOn F s X := by
  classical
  let A := pickSet (fun i => P⊆vp F s i)
  let B := pickSet (fun i => vp F s i⊆P)
  have hPn := (mem_sdiff.mp hP).1
  have hAB (i : Fin p) (hi : i∈A) (j : Fin p) (hj : j∈B) : r i j := by
    have hp : P⊆vp F s i := (mem_pick (P:=fun i => P⊆vp F s i)).mp hi
    have hq : vp F s j⊆P := (mem_pick (P:=fun j => vp F s j⊆P)).mp hj
    rcases (vp_rel hs ht i j).mp (hq.trans hp) with h|h
    · subst j
      have he : vp F s i=P := Subset.antisymm hq hp
      exact ((mem_sdiff.mp hP).2 (mem_image.mpr ⟨i,mem_univ _,he⟩)).elim
    · exact h
  obtain ⟨X,hX,hA,hD⟩ := hH A B hAB
  have hne := (hs X).mpr (hQ X hX)
  have hf : F.Nonempty := by
    obtain ⟨Y,hY⟩ := hne
    exact ⟨Y,(mem_fiber.mp hY).1⟩
  let J := X.image (vp F s)
  let I₀ := closure F J
  let I₁ := closure F (insert P J)
  have hNeg : P∉I₀ := by
    intro he
    obtain ⟨_,hm,hsp⟩ := (mem_closure.mp he).2
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact disjoint_left.mp hD (mem_pick.mpr hsp) hi
  have hPos : P∈I₁ := mem_closure.mpr ⟨hPn,P,mem_insert_self ..,Subset.rfl⟩
  have keep₀ (i : Fin p) : vp F s i∈I₀ ↔ i∈X := by
    constructor
    · intro h
      obtain ⟨_,hm,he⟩ := (mem_closure.mp h).2
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      rcases (vp_rel hs ht i j).mp he with rfl | hr
      · exact hj
      · exact hQ _ hX _ _ hr hj
    · intro hi
      exact mem_closure.mpr ⟨vp_live hs i,_,mem_image.mpr ⟨i,hi,rfl⟩,Subset.rfl⟩
  have keep₁ (i : Fin p) : vp F s i∈I₁ ↔ i∈X := by
    constructor
    · intro h
      obtain ⟨T,hT,hS⟩ := (mem_closure.mp h).2
      rcases mem_insert.mp hT with rfl|hE
      · exact hA (mem_pick.mpr hS)
      · exact (keep₀ i).mp (mem_closure.mpr ⟨vp_live hs i,T,hE,hS⟩)
    · intro h
      obtain ⟨J,hJ,hI⟩ := (mem_closure.mp ((keep₀ i).mpr h)).2
      exact mem_closure.mpr ⟨vp_live hs i,J,mem_insert_of_mem hJ,hI⟩
  have pick (I : Finset (Ptn α)) (hI : PatternIdeal F I)
      (keep : ∀ i, vp F s i∈I ↔ i∈X) : ∃ Y∈fiber F s X, project F Y=I := by
    obtain ⟨Y,hY,hJ⟩ := project_onto hF hf I hI
    refine ⟨Y,mem_fiber.mpr ⟨hY,?_⟩,hJ⟩
    ext i
    have he : i∈mask s Y ↔ vp F s i∈project F Y := by
      rw [mem_mask,mem_project,vp,mem_pattern]
      simp [hY,show pattern F (s i)∈patterns F from vp_live hs i]
    rw [he,hJ,keep]
  obtain ⟨Y₀,hY₀,hJ₀⟩ := pick I₀ (closed_ideal J) keep₀
  obtain ⟨Y₁,hY₁,hJ₁⟩ := pick I₁ (closed_ideal (insert P J)) keep₁
  have hE₀ : Y₀∉P := fun he => hNeg (hJ₀ ▸ mem_project.mpr ⟨hPn,he⟩)
  have hE₁ : Y₁∈P := (mem_project.mp (hJ₁.symm ▸ hPos)).2
  exact ⟨X,hX,mem_free.mpr ⟨hPn,⟨Y₁,mem_inter.mpr ⟨hE₁,hY₁⟩⟩,⟨Y₀,mem_sdiff.mpr ⟨hY₀,hE₀⟩⟩⟩⟩

theorem free_card (hF : Closed F) (X : Mask p) (hB : (fiber F s X).Nonempty) :
    (freeOn F s X).card≤(fiber F s X).card-1 := by
  let B := fiber F s X
  have hBF : B⊆F := fun _ h => (mem_fiber.mp h).1
  have inpat (A : freeOn F s X) : A.val∩B∈patterns B := by
    obtain ⟨hA,hP,hN⟩ := mem_free.mp A.prop
    obtain ⟨⟨i,hI⟩,_,_⟩ := mem_patterns.mp hA
    have hE : pattern B i=A.val∩B := by
      ext Y
      rw [mem_pattern,mem_inter,← hI,mem_pattern]
      exact ⟨fun h => ⟨⟨hBF h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
    refine mem_patterns.mpr ⟨⟨i,hE⟩,hP,?_⟩
    intro he
    obtain ⟨Y,hY⟩ := hN
    have hB' : Y∈B := (mem_sdiff.mp hY).1
    have hT : Y∈A.val∩B := he.symm ▸ hB'
    exact (mem_sdiff.mp hY).2 (mem_inter.mp hT).1
  let f (A : freeOn F s X) : patterns B := ⟨A.val∩B,inpat A⟩
  have inj : Function.Injective f := by
    intro A C he
    have hEq : A.val∩B=C.val∩B := congrArg (fun i : patterns B => i.val) he
    have hL (A : freeOn F s X) (Y : Finset α) (hY : Y∈F) :
        localize B Y∈A.val ↔ Y∈A.val := by
      obtain ⟨hA,hP,hN⟩ := mem_free.mp A.prop
      obtain ⟨⟨i,hI⟩,_,_⟩ := mem_patterns.mp hA
      exact pattern_local A.val hI hBF hP hN hY (hBF (local_in hF s X hB hY))
    have hSub (A : freeOn F s X) : A.val⊆F := by
      obtain ⟨⟨i,hi⟩,_,_⟩ := mem_patterns.mp (mem_free.mp A.prop).1
      exact hi ▸ pattern_sub F i
    apply Subtype.ext
    apply Subset.antisymm
    · intro Y hY
      obtain hF' := hSub A hY
      have hM : localize B Y∈A.val∩B := mem_inter.mpr ⟨(hL A Y hF').mpr hY,local_in hF s X hB hF'⟩
      exact (hL C Y hF').mp (mem_inter.mp (hEq ▸ hM)).1
    · intro Y hY
      obtain hF' := hSub C hY
      have hM : localize B Y∈C.val∩B := mem_inter.mpr ⟨(hL C Y hF').mpr hY,local_in hF s X hB hF'⟩
      exact (hL A Y hF').mp (mem_inter.mp (hEq.symm ▸ hM)).1
  have c := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at c
  exact c.trans (pattern_card (fiber_closed hF s X) hB)

theorem hidden_count (hF : Closed F) (hs : Support F s r) (ht : ∀ i j k, r i j → r j k → r i k)
    (Q : Finset (Mask p)) (hQ : ∀ X∈Q, Ideal r X) (hHit : Hits r Q) :
    (hidden F s).card≤∑ X∈Q, ((fiber F s X).card-1) := by
  have hh : hidden F s⊆Q.biUnion (freeOn F s) := by
    intro a ha
    obtain ⟨X,hX,h⟩ := sample_hits hF hs ht Q hQ hHit a ha
    exact mem_biUnion.mpr ⟨X,hX,h⟩
  exact (card_le_card hh).trans ((card_biUnion_le).trans
    (sum_le_sum (fun X hX => free_card hF X ((hs X).mpr (hQ X hX)))))

theorem patterns_count (hF : Closed F) (hs : Support F s r) (ht : ∀ i j k, r i j → r j k → r i k)
    (Q : Finset (Mask p)) (hQ : ∀ X∈Q, Ideal r X) (hHit : Hits r Q) :
    (patterns F).card≤p+∑ X∈Q, ((fiber F s X).card-1) := by
  have hv : visible F s⊆patterns F := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact vp_live hs i
  have e := card_sdiff_add_card_eq_card hv
  have hm : (visible F s).card≤p := by
    simpa [visible] using card_image_le (s:=(univ : Finset (Fin p))) (f:=vp F s)
  have hn := hidden_count hF hs ht Q hQ hHit
  change (hidden F s).card+(visible F s).card=(patterns F).card at e
  omega

noncomputable def hiddenOf (F : Family α) (s : Fin p → α) (Y : Finset α) :=
  project F Y∩hidden F s
noncomputable def choices (F : Family α) (s : Fin p → α) :=
  F.image (hiddenOf F s)

noncomputable def lo (F : Family α) (s : Fin p → α) (A : Finset (Ptn α)) : Mask p :=
  pickSet (fun i => ∃ P∈A, P⊆vp F s i)
noncomputable def hi (F : Family α) (s : Fin p → α) (A : Finset (Ptn α)) : Mask p :=
  pickSet (fun i => ∀ P∈hidden F s, vp F s i⊆P → P∈A)

theorem vp_at (hs : Support F s r) {Y : Finset α} (hY : Y∈F) (i : Fin p) :
    vp F s i∈project F Y ↔ i∈mask s Y := by
  rw [mem_project,vp,mem_pattern,mem_mask]
  have hh := vp_live hs i
  exact ⟨fun h => h.2.2,fun h => ⟨hh,hY,h⟩⟩

theorem interval_for (hs : Support F s r) {Y : Finset α} (hY : Y∈F) :
    lo F s (hiddenOf F s Y)⊆mask s Y ∧ mask s Y⊆hi F s (hiddenOf F s Y) := by
  have hJ := project_ideal F Y
  constructor
  · intro i hi
    obtain ⟨P,hP,hS⟩ := mem_pick.mp hi
    exact (vp_at hs hY i).mp (hJ.2 _ (mem_inter.mp hP).1 _ (vp_live hs i) hS)
  · intro i hi
    apply mem_pick.mpr
    intro P hP hS
    exact mem_inter.mpr ⟨hJ.2 _ ((vp_at hs hY i).mpr hi) _ (mem_sdiff.mp hP).1 hS,hP⟩

theorem interval_rebuild (hF : Closed F) (hs : Support F s r)
    (ht : ∀ i j k, r i j → r j k → r i k) (hr : ∀ i, ¬r i i)
    {X : Mask p} (hX : Ideal r X) {A : Finset (Ptn α)} (hA : A∈choices F s)
    (ha : lo F s A⊆X) (hb : X⊆hi F s A) :
    ∃ Y∈fiber F s X, hiddenOf F s Y=A := by
  classical
  obtain ⟨Z,hZ,eqZ⟩ := mem_image.mp hA
  let I := A∪X.image (vp F s)
  have sub : A⊆hidden F s := fun _ h => (mem_inter.mp (eqZ.symm ▸ h)).2
  have hJ : PatternIdeal F I := by
    constructor
    · intro P hP
      rcases mem_union.mp hP with hP|hP
      · exact (mem_sdiff.mp (sub hP)).1
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hP
        exact vp_live hs i
    · intro P hP Q hQ hPQ
      by_cases v : Q∈visible F s
      · obtain ⟨i,_,rfl⟩ := mem_image.mp v
        apply mem_union.mpr
        apply Or.inr
        refine mem_image.mpr ⟨i,?_,rfl⟩
        rcases mem_union.mp hP with h|h
        · exact ha (mem_pick.mpr ⟨P,h,hPQ⟩)
        · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
          rcases (vp_rel hs ht i j).mp hPQ with rfl|he
          · exact hj
          · exact hX i j he hj
      · have hH : Q∈hidden F s := mem_sdiff.mpr ⟨hQ,v⟩
        apply mem_union.mpr
        apply Or.inl
        rcases mem_union.mp hP with h|h
        · have hP' : P∈hiddenOf F s Z := eqZ.symm ▸ h
          have he : Q∈hiddenOf F s Z :=
            mem_inter.mpr ⟨(project_ideal F Z).2 P (mem_inter.mp hP').1 Q hQ hPQ,hH⟩
          exact eqZ ▸ he
        · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
          exact (mem_pick.mp (hb hj)) Q hH hPQ
  obtain ⟨Y,hY,he⟩ := project_onto hF ⟨Z,hZ⟩ I hJ
  have hM : mask s Y=X := by
    ext i
    rw [← vp_at hs hY i,he,mem_union]
    have hN : vp F s i∉A := fun h => (mem_sdiff.mp (sub h)).2
      (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    rw [or_iff_right hN]
    constructor
    · intro h
      obtain ⟨j,hj,hE⟩ := mem_image.mp h
      exact (vp_inj hs ht hr hE) ▸ hj
    · exact fun h => mem_image.mpr ⟨i,h,rfl⟩
  refine ⟨Y,mem_fiber.mpr ⟨hY,hM⟩,?_⟩
  unfold hiddenOf
  rw [he]
  ext P
  constructor
  · rintro h
    obtain ⟨ha,hb⟩ := mem_inter.mp h
    rcases mem_union.mp ha with h|h
    · exact h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ((mem_sdiff.mp hb).2 (mem_image.mpr ⟨i,mem_univ _,rfl⟩)).elim
  · exact fun h => mem_inter.mpr ⟨mem_union.mpr (Or.inl h),sub h⟩

theorem hidden_and_visible_inj (hs : Support F s r) {Y Z : Finset α} (hY : Y∈F) (hZ : Z∈F)
    (hmask : mask s Y=mask s Z) (hhid : hiddenOf F s Y=hiddenOf F s Z) : Y=Z := by
  apply project_inj hY hZ
  ext P
  by_cases h : P∈visible F s
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [vp_at hs hY i,vp_at hs hZ i,hmask]
  · have go (A : Finset α) :
      P∈project F A ↔ P∈hiddenOf F s A := by
      exact ⟨fun hp => mem_inter.mpr ⟨hp,mem_sdiff.mpr ⟨(mem_project.mp hp).1,h⟩⟩,
        fun hp => (mem_inter.mp hp).1⟩
    rw [go Y,go Z,hhid]

theorem interval_card (hF : Closed F) (hs : Support F s r)
    (ht : ∀ i j k, r i j → r j k → r i k) (hr : ∀ i, ¬r i i)
    (X : Mask p) (hX : Ideal r X) :
    (fiber F s X).card=((choices F s).filter (fun A => lo F s A⊆X ∧ X⊆hi F s A)).card := by
  classical
  apply card_bij (fun Y _ => hiddenOf F s Y)
  · intro Y hY
    obtain ⟨hF,hM⟩ := mem_fiber.mp hY
    refine mem_filter.mpr ⟨mem_image.mpr ⟨Y,hF,rfl⟩,?_⟩
    exact hM ▸ interval_for hs hF
  · intro Y hY Z hZ he
    obtain ⟨hY,hM⟩ := mem_fiber.mp hY
    obtain ⟨hZ,hN⟩ := mem_fiber.mp hZ
    exact hidden_and_visible_inj hs hY hZ (hM.trans hN.symm) he
  · intro A hA
    obtain ⟨hM,hL,hH⟩ := mem_filter.mp hA
    obtain ⟨Y,hY,he⟩ := interval_rebuild hF hs ht hr hX hM hL hH
    exact ⟨Y,hY,he⟩

theorem choices_bound (hF : Closed F) (hs : Support F s r) (ht : ∀ i j k, r i j → r j k → r i k)
    (Q : Finset (Mask p)) (hQ : ∀ X∈Q, Ideal r X) (hH : Hits r Q) :
    (choices F s).card≤Q.prod (fun X => (fiber F s X).card) := by
  classical
  have of_y (A : ↥(choices F s)) : ∃ Y∈F, hiddenOf F s Y=A.val := mem_image.mp A.prop
  choose y hy hAY using of_y
  have hNe (X : Q) : (fiber F s X.val).Nonempty := (hs _).mpr (hQ _ X.prop)
  let f (A : ↥(choices F s)) (X : Q) : ↥(fiber F s X.val) :=
    ⟨localize (fiber F s X.val) (y A),local_in hF s X.val (hNe X) (hy A)⟩
  have hf : Function.Injective f := by
    intro A B h
    have H (P : Ptn α) (hP : P∈hidden F s) : y A∈P ↔ y B∈P := by
      obtain ⟨X,hX,hFree⟩ := sample_hits hF hs ht Q hQ hH P hP
      obtain ⟨hPT,hP₁,hP₂⟩ := mem_free.mp hFree
      obtain ⟨⟨i,hi⟩,_,_⟩ := mem_patterns.mp hPT
      let z : Q := ⟨X,hX⟩
      have hEq : localize (fiber F s X) (y A)=localize (fiber F s X) (y B) :=
        congrArg (fun a : ↥(fiber F s X) => a.val) (congrFun h z)
      have hh : fiber F s X⊆F := fun _ hx => (mem_fiber.mp hx).1
      have e (A : ↥(choices F s)) : localize (fiber F s X) (y A)∈P ↔ y A∈P :=
        pattern_local P hi hh hP₁ hP₂ (hy A) (hh (f A z).prop)
      rw [← e A,← e B,hEq]
    apply Subtype.ext
    rw [← hAY A,← hAY B]
    ext P
    by_cases hP : P∈hidden F s
    · have hM := (mem_sdiff.mp hP).1
      simp only [hiddenOf,mem_inter,mem_project,hM,hP,true_and,and_true]
      exact H P hP
    · simp [hiddenOf,hP]
  have C := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe,Fintype.card_pi] at C
  change (choices F s).card≤∏ i∈Q.attach,(fiber F s i.val).card at C
  rwa [Finset.prod_attach Q (fun X => (fiber F s X).card)] at C

theorem interval_repr (hF : Closed F) (hs : Support F s r)
    (ht : ∀ i j k, r i j → r j k → r i k) (hr : ∀ i, ¬r i i)
    (Q : Finset (Mask p)) (hQ : ∀ X∈Q, Ideal r X) (hH : Hits r Q) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ t : ℕ, ∃ l h : Fin t → Mask p,
      t≤Q.prod (fun X => (fiber F s X).card) ∧ (∀ j, l j⊆h j) ∧
      ∀ X, (fiber F s X).card =
        if Ideal r X then (pickSet (fun j => l j⊆X ∧ X⊆h j)).card else 0 := by
  classical
  let C := choices F s
  let e : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let l (j : Fin C.card) := lo F s (e j).val
  let h (j : Fin C.card) := hi F s (e j).val
  refine ⟨C.card,l,h,choices_bound hF hs ht Q hQ hH,?_,?_⟩
  · intro j
    obtain ⟨Y,hY,h⟩ := mem_image.mp (e j).prop
    have g := interval_for hs hY
    have h' : lo F s (e j).val⊆hi F s (e j).val := h ▸ g.1.trans g.2
    exact h'
  · intro X
    by_cases hx : Ideal r X
    · rw [ite_eq_left hx,interval_card hF hs ht hr X hx]
      let T : Finset C := pickSet (fun A : C => lo F s A.val⊆X ∧ X⊆hi F s A.val)
      have c : T.card=((choices F s).filter (fun A => lo F s A⊆X ∧ X⊆hi F s A)).card := by
        apply card_bij (fun A _ => A.val)
        · exact fun A hA => mem_filter.mpr ⟨A.prop,
            (mem_pick (P:=fun A : C => lo F s A.val⊆X ∧ X⊆hi F s A.val)).mp hA⟩
        · exact fun _ _ _ _ h => Subtype.ext h
        · intro A hA
          obtain ⟨hC,hA⟩ := mem_filter.mp hA
          exact ⟨⟨A,hC⟩,mem_pick.mpr hA,rfl⟩
      rw [← c]
      exact (transport_card e _ _ (fun _ => Iff.rfl)).symm
    · rw [ite_eq_right hx]
      apply card_eq_zero.mpr
      by_contra h
      exact hx ((hs X).mp (nonempty_iff_ne_empty.mpr h))

end compression

section encode

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev k (α : Type*) [Fintype α] := Fintype.card α
abbrev PairV (α : Type*) [Fintype α] := Fin (k α+k α)
noncomputable def labels (α : Type*) [Fintype α] : α⊕α ≃ PairV α :=
  (Equiv.sumCongr (Fintype.equivFin α) (Fintype.equivFin α)).trans finSumFinEquiv
noncomputable def left (a : α) : PairV α := labels α (.inl a)
noncomputable def right (a : α) : PairV α := labels α (.inr a)
noncomputable def bank (α : Type*) [Fintype α] : Finset (PairV α) := univ.image (@left α _)
noncomputable def price (w : α → ℕ) (a : PairV α) := Sum.elim w w ((labels α).symm a)

theorem left_inj : Function.Injective (@left α _) := fun _ _ h => Sum.inl.inj ((labels α).injective h)
theorem right_inj : Function.Injective (@right α _) := fun _ _ h => Sum.inr.inj ((labels α).injective h)
theorem separate (a b : α) : left a≠right b := by
  intro h
  have he : (Sum.inl a : α⊕α)=Sum.inr b := (labels α).injective h
  contradiction

theorem left_mem (a : α) : left a∈bank α := mem_image.mpr ⟨a,mem_univ _,rfl⟩
theorem right_out (a : α) : right a∉bank α := by
  intro h
  obtain ⟨j,_,he⟩ := mem_image.mp h
  exact separate j a he

theorem lr_lt (a b : α) : left a < right b := by
  change (Fin.castAdd (k α) (Fintype.equivFin α a)).val <
    (Fin.natAdd (k α) (Fintype.equivFin α b)).val
  simp only [Fin.val_castAdd,Fin.val_natAdd]
  exact (Fintype.equivFin α a).isLt.trans_le (Nat.le_add_right _ _)

theorem left_price (w : α → ℕ) (a : α) : price w (left a)=w a := by
  simp [price,left,Equiv.symm_apply_apply]
theorem right_price (w : α → ℕ) (a : α) : price w (right a)=w a := by
  simp [price,right,Equiv.symm_apply_apply]

noncomputable def wiring (r : α → α → Prop) : Finset (PairV α × PairV α) :=
  (pickSet (fun t : α×α => t.1=t.2 ∨ r t.2 t.1)).image (fun t => (left t.1,right t.2))

theorem pair_edge (r : α → α → Prop) (a : α) : (left a,right a)∈wiring r :=
  mem_image.mpr ⟨(a,a),mem_pick.mpr (Or.inl rfl),rfl⟩
theorem implication_edge (r : α → α → Prop) {a b : α} (h : r b a) : (left a,right b)∈wiring r :=
  mem_image.mpr ⟨(a,b),mem_pick.mpr (Or.inr h),rfl⟩

noncomputable def pack (I : Finset α) : Finset (PairV α) :=
  pickSet (fun c => (((labels α).symm c).elim (fun a => a∉I) (fun a => a∈I)))
theorem left_pack (I : Finset α) (a : α) : left a∈pack I ↔ a∉I := by
  simp only [pack,mem_pick,left,Equiv.symm_apply_apply,Sum.elim_inl]
theorem right_pack (I : Finset α) (a : α) : right a∈pack I ↔ a∈I := by
  simp only [pack,mem_pick,right,Equiv.symm_apply_apply,Sum.elim_inr]

noncomputable def unpack (X : Finset (PairV α)) : Finset α := pickSet (fun a => right a∈X)
theorem unpack_pack (I : Finset α) : unpack (pack I)=I := by
  ext a
  rw [unpack,mem_pick,right_pack]

def Exactly (X : Finset (PairV α)) := ∀ a : α, left a∈X ↔ right a∉X

theorem pack_exact (I : Finset α) : Exactly (pack I) := by
  intro a
  rw [left_pack,right_pack]

theorem pack_unpack (X : Finset (PairV α)) (hX : Exactly X) : pack (unpack X)=X := by
  ext v
  obtain ⟨a,rfl⟩ := (labels α).surjective v
  cases a with
  | inl a =>
    change left a∈pack (unpack X) ↔ left a∈X
    rw [left_pack,unpack,mem_pick,hX]
  | inr a =>
    change right a∈pack (unpack X) ↔ right a∈X
    rw [right_pack,unpack,mem_pick]

theorem packed_cover (r : α → α → Prop) (I : Finset α) :
    Cover (wiring r) (pack I) ↔ Ideal r I := by
  constructor
  · intro h a b hr hb
    have he := h _ (implication_edge r hr)
    change left b∈pack I ∨ right a∈pack I at he
    rw [left_pack,right_pack] at he
    exact he.resolve_left (not_not_intro hb)
  · intro h e he
    obtain ⟨⟨b,a⟩,hh,rfl⟩ := mem_image.mp he
    change left b∈pack I ∨ right a∈pack I
    rw [left_pack,right_pack]
    by_cases hb : b∈I
    · rcases mem_pick.mp hh with he | he
      · change b=a at he
        exact Or.inr (he ▸ hb)
      · exact Or.inr (h a b he hb)
    · exact Or.inl hb

theorem pack_price (X : Finset (PairV α)) (w : α → ℕ) :
    X.sum (price w)=∑ a : α, ((if left a∈X then w a else 0)+(if right a∈X then w a else 0)) := by
  classical
  let g (a : PairV α) := if a∈X then price w a else 0
  have he : X.sum (price w)=∑ a : PairV α, g a := by
    simp [g,← sum_filter]
  rw [he,← Fintype.sum_equiv (labels α) (g ∘ labels α) g (fun _ => rfl),
    Fintype.sum_sum_type,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  change (if left a∈X then price w (left a) else 0)+(if right a∈X then price w (right a) else 0)=_
  rw [left_price,right_price]

theorem price_exact (X : Finset (PairV α)) (w : α → ℕ) (hX : Exactly X) :
    X.sum (price w)=∑ a : α, w a := by
  rw [pack_price]
  apply sum_congr rfl
  intro a _
  by_cases h : right a∈X <;> simp [h,hX a]

theorem least_if_exact (r : α → α → Prop) (w : α → ℕ) (X : Finset (PairV α))
    (hX : Cover (wiring r) X) (h : Exactly X) : Minimum (wiring r) (price w) X := by
  classical
  refine ⟨hX,?_⟩
  intro Y hY
  rw [price_exact X w h,pack_price]
  apply sum_le_sum
  intro a _
  have ha := hY _ (pair_edge r a)
  rcases ha with ha | ha <;> simp [ha]

theorem must_exact (r : α → α → Prop) (w : α → ℕ) (hw : ∀ a,0 < w a) (X : Finset (PairV α))
    (hX : Minimum (wiring r) (price w) X) : Exactly X := by
  classical
  have h0 : Ideal r (∅ : Finset α) := by simp [Ideal]
  have hMin := hX.2 _ ((packed_cover r ∅).mpr h0)
  rw [price_exact _ _ (pack_exact _),pack_price] at hMin
  have hge (a : α) : w a≤(if left a∈X then w a else 0)+(if right a∈X then w a else 0) := by
    rcases hX.1 _ (pair_edge r a) with ha|ha <;> simp [ha]
  intro a
  constructor
  · intro hl hr
    have hlt : w a < (if left a∈X then w a else 0)+(if right a∈X then w a else 0) := by
      simp [hl,hr,hw a]
    have hSum := sum_lt_sum (fun a (_ : a∈univ) => hge a) ⟨a,mem_univ _,hlt⟩
    exact (not_lt_of_ge hMin) hSum
  · intro hr
    exact (hX.1 _ (pair_edge r a)).resolve_right hr

noncomputable def ideal_table {p : ℕ} (r : α → α → Prop) (v : Fin p → α) (X : Mask p) :=
  (pickSet (fun I : Finset α => Ideal r I ∧ mask v I=X)).card

theorem make_host {p : ℕ} (r : α → α → Prop) (v : Fin p → α) (hv : Function.Injective v)
    (w : α → ℕ) (hw : ∀ a,0 < w a) (M : ℕ) (hB : k α+k α≤M)
    (m : Mask p → ℕ) (hm : ∀ X, ideal_table r v X=m X) :
    Host p (w ∘ v) m (some M) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s (i : Fin p) := left (v i)
  refine ⟨k α+k α,wiring r,s,price w,bank α,hB,left_inj.comp hv,?_,?_,?_⟩
  · intro i
    exact ⟨left_price w (v i),left_mem (v i)⟩
  · intro e he
    simp only [wiring,Finset.mem_image] at he
    obtain ⟨⟨a,b⟩,_,rfl⟩ := he
    exact ⟨lr_lt a b,iff_of_true (left_mem a) (right_out b)⟩
  · intro X
    rw [← hm X]
    unfold ideal_table
    symm
    apply card_bij (fun I _ => pack I)
    · intro I hI
      obtain ⟨hI,hX⟩ := mem_pick.mp hI
      have hC := (packed_cover r I).mpr hI
      have hO := (least_if_exact r w (pack I) hC (pack_exact I)).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,hC,?_,hO⟩
      rw [← hX]
      ext i
      rw [mem_filter,mem_mask]
      simp [s,left_pack]
    · intro I _ J _ he
      exact (unpack_pack I).symm.trans ((congrArg unpack he).trans (unpack_pack J))
    · intro A hA
      obtain ⟨_,hC,hX,hM⟩ := mem_filter.mp hA
      have hMin : Minimum (wiring r) (price w) A := ⟨hC,hM⟩
      have e := pack_unpack A (must_exact r w hw A hMin)
      refine ⟨unpack A,mem_pick.mpr ⟨(packed_cover r _).mp (e.symm ▸ hC),?_⟩,e⟩
      rw [← hX,← e]
      ext i
      rw [mem_filter,mem_mask,unpack,mem_pick]
      simp [s,left_pack,right_pack]

theorem priced_host {p : ℕ} (r : α → α → Prop) (v : Fin p → α) (hv : Function.Injective v)
    (a : Fin p → ℕ) (ha : ∀ i,0 < a i) (M : ℕ) (hB : k α+k α≤M)
    (m : Mask p → ℕ) (hm : ∀ X, ideal_table r v X=m X) :
    Host p a m (some M) := by
  classical
  let w (j : α) := if h : ∃ i, v i=j then a h.choose else 1
  have hw (j : α) : 0 < w j := by
    by_cases h : ∃ i, v i=j
    · simpa [w,h] using ha h.choose
    · simp [w,h]
  have ht : w ∘ v=a := by
    funext i
    let h : ∃ j, v j=v i := ⟨i,rfl⟩
    change w (v i)=a i
    rw [show w (v i)=a h.choose from dite_eq_left h,hv h.choose_spec]
  rw [← ht]
  exact make_host r v hv w hw M hB m hm

theorem forget_cap {p M : ℕ} {a : Fin p → ℕ} {m : Mask p → ℕ}
    (h : Host p a m (some M)) : Host p a m none := by
  obtain ⟨n,G,s,w,S,_,h⟩ := h
  exact ⟨n,G,s,w,S,trivial,h⟩

end encode

section realization

variable {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
variable {F : Family α} {s : Fin p → α} {r : Fin p → Fin p → Prop}

noncomputable def visible_port (hs : Support F s r) (i : Fin p) : patterns F :=
  ⟨vp F s i,vp_live hs i⟩
def pattern_order (A B : ↥(patterns F)) := B.val⊆A.val

theorem table_rebuild (hF : Closed F) (hs : Support F s r) (X : Mask p) :
    ideal_table pattern_order (visible_port hs) X=(fiber F s X).card := by
  classical
  have hNe : F.Nonempty := by
    obtain ⟨Y,hY⟩ := (hs ∅).mpr (by simp [Ideal])
    exact ⟨Y,(mem_fiber.mp hY).1⟩
  symm
  unfold ideal_table
  let enc (Y : Finset α) : Finset ↥(patterns F) := pickSet (fun P => P.val∈project F Y)
  have enc_mem (Y : Finset α) (P : ↥(patterns F)) : P∈enc Y ↔ P.val∈project F Y := mem_pick
  have go (Y : Finset α) (hY : Y∈F) : mask (visible_port hs) (enc Y)=mask s Y := by
    ext i
    rw [mem_mask,enc_mem]
    exact vp_at hs hY i
  apply card_bij (fun Y _ => enc Y)
  · intro Y hY
    obtain ⟨hy,hm⟩ := mem_fiber.mp hY
    apply mem_pick.mpr
    refine ⟨?_,(go Y hy).trans hm⟩
    intro A B hR hb
    exact (enc_mem _ _).mpr ((project_ideal F Y).2 _ ((enc_mem _ _).mp hb) _ A.prop hR)
  · intro Y hY Z hZ he
    apply project_inj (mem_fiber.mp hY).1 (mem_fiber.mp hZ).1
    ext P
    constructor
    · intro hP
      let A : ↥(patterns F) := ⟨P,(mem_project.mp hP).1⟩
      exact (enc_mem Z A).mp (he ▸ (enc_mem Y A).mpr hP)
    · intro hP
      let A : ↥(patterns F) := ⟨P,(mem_project.mp hP).1⟩
      exact (enc_mem Y A).mp (he.symm ▸ (enc_mem Z A).mpr hP)
  · intro T hT
    obtain ⟨hI,hX⟩ := mem_pick.mp hT
    let I := T.image Subtype.val
    have hPI : PatternIdeal F I := by
      constructor
      · intro P hP
        obtain ⟨A,hA,rfl⟩ := mem_image.mp hP
        exact A.prop
      · intro P hp Q hQ hR
        obtain ⟨A,hA,rfl⟩ := mem_image.mp hp
        let B : ↥(patterns F) := ⟨Q,hQ⟩
        exact mem_image.mpr ⟨B,hI B A hR hA,rfl⟩
    obtain ⟨Y,hY,hJ⟩ := project_onto hF hNe I hPI
    have eq : enc Y=T := by
      ext A
      rw [enc_mem,hJ,mem_image]
      exact ⟨fun ⟨B,hB,h⟩ => (Subtype.ext h : B=A) ▸ hB,fun h => ⟨A,h,rfl⟩⟩
    refine ⟨Y,mem_fiber.mpr ⟨hY,?_⟩,eq⟩
    rw [← go Y hY,eq,hX]

theorem compression_main {p : ℕ} (a : Fin p → ℕ) (ha : ∀ i,0 < a i)
    (r : Fin p → Fin p → Prop) (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k)
    (Q : Finset (Mask p)) (m : Mask p → ℕ) (hQ : ∀ X∈Q, Ideal r X) (hHits : Hits r Q)
    (hm : Host p a m none) (hMs : ∀ X,0 < m X ↔ Ideal r X) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Host p a m (some (2*(p+Q.sum (fun X => m X-1)))) ∧
      ∃ n : ℕ, ∃ l h : Fin n → Mask p, n≤Q.prod m ∧
        (∀ j, l j⊆h j) ∧
        ∀ X, m X=if Ideal r X then (pickSet (fun j => l j⊆X ∧ X⊆h j)).card else 0 := by
  classical
  obtain ⟨n,E,s,w,S,_,hs,hport,hE,hM⟩ := hm
  let F := cover_family E S w
  have hCount (X : Mask p) : (fiber F s X).card=m X :=
    (fiber_card_from_host s E w S (fun i => (hport i).2) X).trans (hM X)
  have hFs : Support F s r := by
    intro X
    rw [← card_pos,hCount,hMs]
  have hF : Closed F := family_closed E S w (fun e he => (hE e he).2)
  have hC := patterns_count hF hFs ht Q hQ hHits
  have hB : Fintype.card ↥(patterns F)+Fintype.card ↥(patterns F)≤2*(p+Q.sum (fun X => m X-1)) := by
    simp only [Fintype.card_coe]
    simp only [hCount] at hC
    omega
  have hV : Function.Injective (visible_port hFs) := fun _ _ e =>
    vp_inj hFs ht hr (congrArg Subtype.val e)
  refine ⟨priced_host pattern_order (visible_port hFs) hV a ha _ hB m (fun X =>
    (table_rebuild hF hFs X).trans (hCount X)),?_⟩
  obtain ⟨k,l,h,hK,hLH,hAll⟩ := interval_repr hF hFs ht hr Q hQ hHits
  refine ⟨k,l,h,?_,hLH,?_⟩
  · simpa only [hCount] using hK
  · intro X
    exact (hCount X).symm.trans (hAll X)

end realization

section extremal

abbrev Labels (p a b : ℕ) := Fin p ⊕ (Fin a ⊕ Fin b)

def initial_segment (a : ℕ) (l : Fin (a+1)) : Finset (Fin a) :=
  univ.filter (fun i => i.val < l.val)

theorem prefix_mem {a : ℕ} (l : Fin (a+1)) (i : Fin a) :
    i∈initial_segment a l ↔ i.val < l.val := by simp [initial_segment]

theorem prefix_inj (a : ℕ) : Function.Injective (initial_segment a) := by
  intro i j h
  apply Fin.ext
  by_contra hn
  rcases lt_or_gt_of_ne hn with h₁|h₂
  · let t : Fin a := ⟨i.val,by have := j.isLt; omega⟩
    have hh := (prefix_mem j t).mpr h₁
    rw [← h] at hh
    exact (Nat.lt_irrefl _ ((prefix_mem i t).mp hh)).elim
  · let t : Fin a := ⟨j.val,by have := i.isLt; omega⟩
    have hh := (prefix_mem i t).mpr h₂
    rw [h] at hh
    exact (Nat.lt_irrefl _ ((prefix_mem j t).mp hh)).elim

theorem prefix_zero (a : ℕ) : initial_segment a 0=∅ := by ext i; simp [prefix_mem]
theorem prefix_full (a : ℕ) : initial_segment a (Fin.last a)=univ := by ext i; simp [prefix_mem,i.isLt]

theorem prefix_onto (a : ℕ) (U : Finset (Fin a)) (hU : ∀ i j, i≤j → j∈U → i∈U) :
    ∃ l : Fin (a+1), initial_segment a l=U := by
  by_cases h : U.Nonempty
  · let j := U.max' h
    let l : Fin (a+1) := ⟨j.val+1,by have := j.isLt; omega⟩
    refine ⟨l,?_⟩
    ext i
    rw [prefix_mem]
    change i.val<j.val+1 ↔ i∈U
    exact ⟨fun hi => hU i j (Nat.le_of_lt_succ hi) (U.max'_mem h),
      fun hi => Nat.lt_succ_of_le (U.le_max' i hi)⟩
  · have e : U=∅ := by simpa using h
    exact ⟨0,(prefix_zero a).trans e.symm⟩

def extRel {p a b : ℕ} (zero one : Fin p) : Labels p a b → Labels p a b → Prop
  | .inr (.inl h), .inr (.inl j) => h≤j
  | .inr (.inr h), .inr (.inr j) => h≤j
  | .inr (.inl _), .inl j => j=zero
  | .inl i, .inr (.inr _) => i=one
  | _,_ => False

noncomputable def extSet {p a b : ℕ} (X : Mask p) (l : Fin (a+1)) (h : Fin (b+1)) :
    Finset (Labels p a b) :=
  pickSet (fun t => t.elim (fun i => i∈X) (Sum.elim (fun i => i∈initial_segment a l) (fun i => i∈initial_segment b h)))

theorem extSet_vis {p a b : ℕ} (X : Mask p) (l : Fin (a+1)) (h : Fin (b+1)) (i : Fin p) :
    Sum.inl i∈extSet X l h ↔ i∈X := mem_pick
theorem extSet_lo {p a b : ℕ} (X : Mask p) (l : Fin (a+1)) (h : Fin (b+1)) (i : Fin a) :
    Sum.inr (Sum.inl i)∈extSet X l h ↔ i∈initial_segment a l := mem_pick
theorem extSet_hi {p a b : ℕ} (X : Mask p) (l : Fin (a+1)) (h : Fin (b+1)) (i : Fin b) :
    Sum.inr (Sum.inr i)∈extSet X l h ↔ i∈initial_segment b h := mem_pick

theorem extSet_ok {p a b : ℕ} (zero one : Fin p) (X : Mask p) (l : Fin (a+1)) (h : Fin (b+1))
    (hl : zero∈X → l=Fin.last a) (hh : one∉X → h=0) :
    Ideal (extRel zero one) (extSet X l h) := by
  intro i j e hj
  rcases i with i|i <;> rcases j with j|j
  · exact e.elim
  · rcases j with j|j
    · exact e.elim
    · change i=one at e
      subst i
      apply (extSet_vis _ _ _ _).mpr
      by_contra he
      have H := (extSet_hi _ _ _ _).mp hj
      rw [hh he,prefix_zero] at H
      simp at H
  · rcases i with i|i
    · change j=zero at e
      subst j
      apply (extSet_lo _ _ _ _).mpr
      rw [hl ((extSet_vis _ _ _ _).mp hj),prefix_full]
      exact mem_univ _
    · exact e.elim
  · rcases i with i|i <;> rcases j with j|j
    · apply (extSet_lo _ _ _ _).mpr
      exact (prefix_mem _ _).mpr (lt_of_le_of_lt e
        ((prefix_mem _ _).mp ((extSet_lo _ _ _ _).mp hj)))
    · exact e.elim
    · exact e.elim
    · apply (extSet_hi _ _ _ _).mpr
      exact (prefix_mem _ _).mpr (lt_of_le_of_lt e
        ((prefix_mem _ _).mp ((extSet_hi _ _ _ _).mp hj)))

theorem ext_table {p : ℕ} (a b : ℕ) (zero one : Fin p) (X : Mask p) :
    ideal_table (extRel (a:=a) (b:=b) zero one) (@Sum.inl (Fin p) (Fin a⊕Fin b)) X =
      (if zero∈X then 1 else a+1)*(if one∈X then b+1 else 1) := by
  classical
  let A : Finset (Fin (a+1)) := if zero∈X then {Fin.last a} else univ
  let B : Finset (Fin (b+1)) := if one∈X then univ else {0}
  have hA : A.card=(if zero∈X then 1 else a+1) := by by_cases h : zero∈X <;> simp [A,h]
  have hB : B.card=(if one∈X then b+1 else 1) := by by_cases h : one∈X <;> simp [B,h]
  rw [← hA,← hB,← card_product]
  symm
  unfold ideal_table
  apply card_bij (fun j _ => extSet X j.1 j.2)
  · intro j hj
    obtain ⟨hLA,hHB⟩ := mem_product.mp hj
    apply mem_pick.mpr
    refine ⟨extSet_ok zero one X j.1 j.2 ?_ ?_,?_⟩
    · intro hl
      simpa [A,hl] using hLA
    · intro hh
      simpa [B,hh] using hHB
    · ext i
      rw [mem_mask,extSet_vis]
  · intro j _ j' _ he
    apply Prod.ext
    · apply prefix_inj
      ext i
      rw [← extSet_lo X j.1 j.2 i,← extSet_lo X j'.1 j'.2 i,he]
    · apply prefix_inj
      ext i
      rw [← extSet_hi X j.1 j.2 i,← extSet_hi X j'.1 j'.2 i,he]
  · intro I hI
    obtain ⟨hI,hX⟩ := mem_pick.mp hI
    let L := pickSet (fun i : Fin a => Sum.inr (Sum.inl i)∈I)
    let R := pickSet (fun i : Fin b => Sum.inr (Sum.inr i)∈I)
    have hL (i j : Fin a) (he : i≤j) (hj : j∈L) : i∈L := by
      have hJ := (mem_pick (P:=fun i : Fin a => Sum.inr (Sum.inl i)∈I)).mp hj
      exact (mem_pick (P:=fun i : Fin a => Sum.inr (Sum.inl i)∈I)).mpr
        (hI (.inr (.inl i)) (.inr (.inl j)) he hJ)
    have hR (i j : Fin b) (he : i≤j) (hj : j∈R) : i∈R := by
      have hJ := (mem_pick (P:=fun i : Fin b => Sum.inr (Sum.inr i)∈I)).mp hj
      exact (mem_pick (P:=fun i : Fin b => Sum.inr (Sum.inr i)∈I)).mpr
        (hI (.inr (.inr i)) (.inr (.inr j)) he hJ)
    obtain ⟨l,hEL⟩ := prefix_onto a L hL
    obtain ⟨h,hER⟩ := prefix_onto b R hR
    have eq : extSet X l h=I := by
      ext i
      rcases i with i|i
      · rw [extSet_vis,← hX,mem_mask]
      · rcases i with i|i
        · rw [extSet_lo,hEL,mem_pick]
        · rw [extSet_hi,hER,mem_pick]
    refine ⟨(l,h),mem_product.mpr ⟨?_,?_⟩,eq⟩
    · by_cases hz : zero∈X
      · simp only [A,hz,ite_true,mem_singleton]
        apply prefix_inj a
        rw [hEL,prefix_full]
        ext i
        rw [mem_pick]
        have he : Sum.inl zero∈I := mem_mask.mp (hX.symm ▸ hz)
        exact iff_of_true (hI (.inr (.inl i)) (.inl zero) rfl he) (mem_univ _)
      · simp [A,hz]
    · by_cases ho : one∈X
      · simp [B,ho]
      · simp only [B,ho,ite_false,mem_singleton]
        apply prefix_inj b
        rw [hER,prefix_zero]
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hi' := (mem_pick (P:=fun i : Fin b => Sum.inr (Sum.inr i)∈I)).mp hi
        have h := hI (.inl one) (.inr (.inr i)) rfl hi'
        have ho' : one∈mask Sum.inl I := mem_mask.mpr h
        exact ho (hX ▸ ho')

theorem extremes {p : ℕ} (a : Fin p → ℕ) (ha : ∀ i,0 < a i) (hp : 2≤p) (u v : ℕ)
    (hu : 0<u) (hv : 0<v) :
    ∃ m : Mask p → ℕ, Host p a m none ∧ (∀ X,0 < m X) ∧
      m ∅=u ∧ m univ=v ∧ (∀ X,m X≤u*v) ∧ ∃ X,m X=u*v := by
  classical
  let z : Fin p := ⟨0,by omega⟩
  let o : Fin p := ⟨1,by omega⟩
  have hne : z≠o := fun he => (by decide : (0 : ℕ)≠1) (congrArg Fin.val he)
  let m (X : Mask p) := (if z∈X then 1 else u)*(if o∈X then v else 1)
  let rel : Labels p (u-1) (v-1) → Labels p (u-1) (v-1) → Prop := extRel z o
  have hM (X : Mask p) : ideal_table rel Sum.inl X=m X := by
    rw [show rel=extRel z o from rfl,ext_table]
    dsimp only [m]
    rw [Nat.sub_add_cancel hu,Nat.sub_add_cancel hv]
  have hHost : Host p a m none := forget_cap (priced_host rel Sum.inl Sum.inl_injective a ha _ le_rfl m hM)
  refine ⟨m,hHost,?_,?_,?_,?_,?_⟩
  · intro X
    dsimp only [m]
    split <;> split <;> simp [hu,hv,Nat.mul_pos]
  · simp [m]
  · simp [m]
  · intro X
    dsimp only [m]
    apply Nat.mul_le_mul <;> split <;> omega
  · exact ⟨{o},by simp [m,hne]⟩

end extremal

end PEqualNP.Outside.L_lib_1739_aux

set_option maxHeartbeats 500000 in
theorem PEqualNP.Outside.L_lib_1739 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p : Nat) (a : Fin p → Nat), (∀ i, 0 < a i) →
let V := Fin p
  let Mask := Finset V
  let host := fun (m : Mask → Nat) (cap : Option Nat) =>
  ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : V → Fin n)
    (w : Fin n → Nat) (shore : Finset (Fin n)),
    cap.elim True (fun t => n ≤ t) ∧ Function.Injective s ∧
    (∀ i, w (s i) = a i ∧ s i ∈ shore) ∧
    (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ shore ↔ e.2 ∉ shore)) ∧
    ∀ X : Mask,
      let cover := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      (Finset.univ.filter (fun C : Finset (Fin n) =>
        cover C ∧ Finset.univ.filter (fun i => s i ∉ C) = X ∧
        ∀ T, cover T → C.sum w ≤ T.sum w)).card = m X
  let ideal := fun (r : V → V → Prop) (X : Mask) =>
  ∀ i j : V, r i j → j ∈ X → i ∈ X
  let hits := fun (r : V → V → Prop) (Q : Finset Mask) =>
  ∀ A B : Mask, (∀ i ∈ A, ∀ j ∈ B, r i j) → ∃ X ∈ Q, A ⊆ X ∧ Disjoint B X
  (∀ r : V → V → Prop, (∀ i, ¬ r i i) →
(∀ i j t, r i j → r j t → r i t) →
∀ (Q : Finset Mask) (m : Mask → Nat), (∀ X ∈ Q, ideal r X) → hits r Q →
host m none → (∀ X, 0 < m X ↔ ideal r X) →
let extra := Q.sum (fun X => m X - 1)
let bound := Q.prod m
host m (some (2*(p+extra))) ∧
∃ (n : Nat) (lo hi : Fin n → Mask), n ≤ bound ∧
  (∀ j, lo j ⊆ hi j) ∧
  (∀ X, m X = if ideal r X then
    (Finset.univ.filter (fun j => lo j ⊆ X ∧ X ⊆ hi j)).card else 0)) ∧
(2 ≤ p → ∀ u v : Nat, 0 < u → 0 < v →
  ∃ m : Mask → Nat, host m none ∧ (∀ X, 0 < m X) ∧
    m ∅ = u ∧ m Finset.univ = v ∧
    (∀ X, m X ≤ u*v) ∧ ∃ X, m X = u*v) := by
  open PEqualNP.Outside.L_lib_1739_aux in
  intro p a ha
  dsimp only
  exact ⟨fun r hr ht Q m hQ hHits hHost hSupp => compression_main a ha r hr ht Q m hQ hHits hHost hSupp,
    extremes a ha⟩
