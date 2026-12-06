import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31117_aux
def base : List (List ℕ) := [[3, 4], [10, 11], [25, 26], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [1, 2, 9], [1, 2], [2, 11, 12], [0, 12, 13], [2, 13, 14], [0, 14, 15], [2, 15, 16], [0, 16, 17], [2, 17, 18], [0, 18, 19], [2, 19, 20], [0, 20, 21], [2, 21, 22], [0, 22, 23], [2, 23, 24], [0, 2, 24], [0, 2], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 32, 33], [1, 33, 34], [0, 34, 35], [0, 1, 35], [0, 1]]
def n : ℕ := 36
def s : ℕ := 7
def t : ℕ := 26

theorem completionFalse {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim


abbrev Cnf := List (List ℕ)

def litval (a : ℕ → Bool) (l : ℕ) : Bool := a (l / 2) != (l % 2 == 1)

def negLit (l : ℕ) : ℕ := if l % 2 = 0 then l + 1 else l - 1

theorem negates (a : ℕ → Bool) (l : ℕ) : litval a (negLit l) = !(litval a l) := by
  unfold negLit litval
  have hp := Nat.mod_lt l (by decide : 0 < 2)
  by_cases h : l % 2 = 0
  · have hd : (l+1)/2 = l/2 := by omega
    have hm : (l+1)%2 = 1 := by omega
    rw [ite_eq_left h, hd, hm, h]
    cases a (l/2) <;> rfl
  · have hd : (l-1)/2 = l/2 := by omega
    have hm : (l-1)%2 = 0 := by omega
    have hm' : l%2 = 1 := by omega
    rw [ite_eq_right h, hd, hm, hm']
    cases a (l/2) <;> rfl

def Sat (a : ℕ → Bool) (C : List ℕ) : Prop := ∃ p∈C, litval a p = true

def falseKnown (a : ℕ → Bool) (m : ℕ) : Prop :=
  ∀ p : ℕ, m.testBit p = true → litval a p = false

def mark (m p : ℕ) : ℕ := m ||| (1 <<< p)

theorem mark_spec (m p q : ℕ) : (mark m p).testBit q = true ↔ m.testBit q = true ∨ q = p := by
  have hs : (1 : ℕ) <<< p = 2 ^ p := by simp [Nat.shiftLeft_eq]
  simp only [mark, hs, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> rintro (h | h)
  · exact Or.inl h
  · exact Or.inr h.symm
  · exact Or.inl h
  · exact Or.inr h.symm

theorem mark_known {a : ℕ → Bool} {m p : ℕ} (hm : falseKnown a m)
    (hp : litval a p = false) : falseKnown a (mark m p) := by
  intro q hq
  rcases (mark_spec m p q).mp hq with hh | rfl
  · exact hm q hh
  · exact hp

theorem start_false {a : ℕ → Bool} (C : List ℕ) (h : ¬ Sat a C) :
    falseKnown a (C.foldl mark 0) := by
  have start : falseKnown a 0 := by simp [falseKnown]
  suffices H : ∀ (L : List ℕ) (m : ℕ), falseKnown a m →
      (∀ p∈L, litval a p = false) → falseKnown a (L.foldl mark m) by
    apply H C 0 start
    intro p hp
    exact completionFalse (fun htrue => h ⟨p,hp,htrue⟩)
  intro L
  induction L with
  | nil => simp
  | cons p L ih =>
    intro m hm hL
    apply ih (mark m p) (mark_known hm (hL p (by simp)))
    exact fun u hu => hL u (List.mem_cons_of_mem _ hu)

abbrev Tape := ℕ → List ℕ

def clause (F : Tape) (i : ℕ) : List ℕ := F i

def steps (F : Tape) (cut : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => false
  | [(i,_)], m => decide (i < cut) && (clause F i).all (m.testBit)
  | (i,p) :: t, m =>
    decide (i < cut) && (clause F i).all (fun l => (l == p) || m.testBit l) &&
      steps F cut t (mark m (negLit p))

theorem steps_sound (F : Tape) (cut : ℕ) (a : ℕ → Bool)
    (hF : ∀ i < cut, Sat a (clause F i)) (hints : List (ℕ × ℕ)) (m : ℕ)
    (hm : falseKnown a m) (h : steps F cut hints m = true) : False := by
  induction hints generalizing m with
  | nil => simp [steps] at h
  | cons e rest ih =>
    rcases e with ⟨i,p⟩
    cases rest with
    | nil =>
      simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨l,hl,ht⟩ := hF i h.1
      have hf := hm _ (List.all_eq_true.mp h.2 l hl)
      exact Bool.false_ne_true (hf.symm.trans ht)
    | cons e t =>
      simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨l,hl,ht⟩ := hF i h.1.1
      have ch := List.all_eq_true.mp h.1.2 l hl
      simp only [Bool.or_eq_true, beq_iff_eq] at ch
      rcases ch with rfl | hf
      · have hn : litval a (negLit l) = false := by rw [negates, ht]; rfl
        exact ih _ (mark_known hm hn) h.2
      · exact Bool.false_ne_true ((hm _ hf).symm.trans ht)

theorem rup (F : Tape) (a : ℕ → Bool) (cut : ℕ) (hints : List (ℕ × ℕ))
    (hF : ∀ i < cut, Sat a (clause F i)) (h : steps F cut hints ((clause F cut).foldl mark 0) = true) :
    Sat a (clause F cut) := by
  classical
  by_contra hn
  exact steps_sound F cut a hF hints _ (start_false _ hn) h


abbrev Extends (M : List (List ℕ)) :=
  ∀ v : ℕ, v < n → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

abbrev Win (M : List (List ℕ)) :=
  ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
    (∀ i : ℕ, (p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def options (v : ℕ) : List ℕ :=
  (List.range n).filter (fun w => decide (w ≠ v ∧ w ∉ base.getD v []))

def deficient (v : ℕ) : Bool := decide (v < n ∧ (base.getD v []).toFinset.card < 3)

def assignment (pick : ℕ → ℕ) (x : ℕ) : Bool := pick (x / n) == x % n

def arcLit (v w : ℕ) : ℕ := 2 * (n * v + w)

theorem evalPos (pick : ℕ → ℕ) {v w : ℕ} (hw : w < n) :
    litval (assignment pick) (arcLit v w) = (pick v == w) := by
  have a : (n * v + w) / n = v := by unfold n at *; omega
  have b : (n * v + w) % n = w := by unfold n at *; omega
  unfold litval arcLit assignment
  have c : 2 * (n * v + w) / 2 = n * v + w := by omega
  have d : 2 * (n * v + w) % 2 = 0 := by omega
  simp [a, b, c, d]

theorem evalNeg (pick : ℕ → ℕ) {v w : ℕ} (hw : w < n) :
    litval (assignment pick) (arcLit v w + 1) = !(pick v == w) := by
  have e : negLit (arcLit v w) = arcLit v w + 1 := by
    have h : arcLit v w % 2 = 0 := by unfold arcLit; omega
    simp [negLit, h]
  rw [← e, negates, evalPos pick hw]

theorem optionBound {v w : ℕ} (hw : w ∈ options v) : w < n :=
  List.mem_range.mp (List.mem_filter.mp hw).1

theorem existsExtra (M : List (List ℕ)) (hM : Extends M) {v : ℕ}
    (h : deficient v = true) : ∃ w ∈ options v, w ∈ M.getD v [] := by
  classical
  obtain ⟨hv, low⟩ : v < n ∧ (base.getD v []).toFinset.card < 3 := of_decide_eq_true h
  have legal := hM v hv
  by_contra missing
  have inc : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    by_contra noBase
    obtain ⟨lt, neq⟩ := legal.2.1 w hw
    have allowed : w ∈ options v := List.mem_filter.mpr
      ⟨List.mem_range.mpr lt, decide_eq_true ⟨neq, noBase⟩⟩
    exact missing ⟨w, allowed, hw⟩
  have big := legal.2.2
  have le := Finset.card_le_card inc
  omega

def SoundPick (M : List (List ℕ)) (pick : ℕ → ℕ) : Prop :=
  ∀ v, deficient v = true → pick v ∈ options v ∧ pick v ∈ M.getD v []

theorem chooseExtra (M : List (List ℕ)) (hM : Extends M) :
    ∃ pick : ℕ → ℕ, SoundPick M pick := by
  classical
  have all (v : ℕ) : ∃ w, deficient v = true → w ∈ options v ∧ w ∈ M.getD v [] := by
    by_cases h : deficient v = true
    · obtain ⟨w, hw, hm⟩ := existsExtra M hM h
      exact ⟨w, fun _ => ⟨hw,hm⟩⟩
    · exact ⟨0, fun e => (h e).elim⟩
  exact ⟨fun v => Classical.choose (all v), fun v => Classical.choose_spec (all v)⟩

theorem chain (M : List (List ℕ)) (P : List ℕ) (a : ℕ) (ha : a ∈ P)
    (next : ∀ v ∈ P, ∃ w ∈ P, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p i ∈ P) ∧ (∀ i, p (i+1) ∈ M.getD (p i) []) := by
  let f (x : {v : ℕ // v ∈ P}) : {v : ℕ // v ∈ P} :=
    ⟨Classical.choose (next x.val x.prop), (Classical.choose_spec (next x.val x.prop)).1⟩
  let p : ℕ → {v : ℕ // v ∈ P} := fun i => Nat.rec ⟨a,ha⟩ (fun _ x => f x) i
  refine ⟨fun i => (p i).val, rfl, fun i => (p i).prop, ?_⟩
  intro i
  exact (Classical.choose_spec (next (p i).val (p i).prop)).2

def baseHits (c v : ℕ) : Bool :=
  (base.getD v []).any (fun w => c.testBit w == c.testBit v)

def colorOK (c : ℕ) : Bool :=
  (c.testBit s && !c.testBit t) &&
    (List.range n).all (fun v => baseHits c v || deficient v)

def blocker (c : ℕ) : List ℕ :=
  (List.range n).flatMap (fun v => if baseHits c v then [] else
    ((options v).filter (fun w => c.testBit w != c.testBit v)).map (arcLit v))

theorem covering (M : List (List ℕ)) (hM : Extends M) (pick : ℕ → ℕ) (selected : SoundPick M pick)
    {c : ℕ} (ok : colorOK c = true) (outside : ¬ Sat (assignment pick) (blocker c)) : Win M := by
  classical
  obtain ⟨starts, all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hS, hT⟩ := Bool.and_eq_true_iff.mp starts
  have step (v : ℕ) (hv : v < n) :
      ∃ w, w < n ∧ c.testBit w = c.testBit v ∧ w ∈ M.getD v [] := by
    by_cases baseYes : baseHits c v = true
    · obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp baseYes
      have edge := (hM v hv).1 w hw
      exact ⟨w, ((hM v hv).2.1 w edge).1, beq_iff_eq.mp hc, edge⟩
    · have hb : baseHits c v = false := completionFalse baseYes
      have axes := List.all_eq_true.mp all v (List.mem_range.mpr hv)
      have hd : deficient v = true := by simpa only [hb, Bool.false_or] using axes
      obtain ⟨possible, edge⟩ := selected v hd
      have lt := optionBound possible
      refine ⟨pick v, lt, ?_, edge⟩
      by_contra different
      apply outside
      refine ⟨arcLit v (pick v), ?_, ?_⟩
      · unfold blocker
        apply List.mem_flatMap.mpr
        refine ⟨v, List.mem_range.mpr hv, ?_⟩
        simp only [hb, Bool.false_eq_true, ite_false]
        exact List.mem_map.mpr ⟨pick v,
          List.mem_filter.mpr ⟨possible, bne_iff_ne.mpr different⟩, rfl⟩
      · rw [evalPos pick lt]
        exact beq_iff_eq.mpr rfl
  let P := (List.range n).filter c.testBit
  let Q := (List.range n).filter (fun v => !c.testBit v)
  have sMem : s ∈ P := List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hS⟩
  have tMem : t ∈ Q := List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hT⟩
  obtain ⟨p, hP, pin, pe⟩ := chain M P s sMem (by
    intro v hv
    obtain ⟨hvn, color⟩ := List.mem_filter.mp hv
    obtain ⟨w, hw, eq, e⟩ := step v (List.mem_range.mp hvn)
    exact ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hw, eq.trans color⟩, e⟩)
  obtain ⟨q, hQ, qin, qe⟩ := chain M Q t tMem (by
    intro v hv
    obtain ⟨hvn, color⟩ := List.mem_filter.mp hv
    obtain ⟨w, hw, eq, e⟩ := step v (List.mem_range.mp hvn)
    exact ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hw, by rw [eq]; exact color⟩, e⟩)
  refine ⟨p,q,hP,hQ,fun i => ⟨pe i, qe i⟩, ?_⟩
  intro i j eq
  have h1 : c.testBit (p i) = true := (List.mem_filter.mp (pin i)).2
  have h2 : (!c.testBit (q j)) = true := (List.mem_filter.mp (qin j)).2
  rw [← eq, h1] at h2
  contradiction

abbrev Key := ℕ × ℕ × ℕ × ℕ

def keyEntry : Key → List ℕ
  | (0,v,_,_) => (options v).map (arcLit v)
  | (1,v,a,b) => [arcLit v a+1, arcLit v b+1]
  | (2,c,_,_) => blocker c
  | _ => []

def keyOK : Key → Bool
  | (0,v,_,_) => deficient v
  | (1,_,a,b) => decide (a < n ∧ b < n ∧ a ≠ b)
  | (2,c,_,_) => colorOK c
  | _ => false

theorem inputSound (M : List (List ℕ)) (hM : Extends M) (pick : ℕ → ℕ)
    (selected : SoundPick M pick) (noWin : ¬ Win M) (k : Key)
    (ok : keyOK k = true) : Sat (assignment pick) (keyEntry k) := by
  classical
  rcases k with ⟨tag,v,a,b⟩
  cases tag with
  | zero =>
    obtain ⟨p, _⟩ := selected v ok
    refine ⟨arcLit v (pick v), List.mem_map.mpr ⟨pick v,p,rfl⟩, ?_⟩
    rw [evalPos pick (optionBound p)]
    exact beq_iff_eq.mpr rfl
  | succ tag =>
    cases tag with
    | zero =>
      obtain ⟨ha,hb,diff⟩ : a < n ∧ b < n ∧ a ≠ b := of_decide_eq_true ok
      by_cases h : pick v = a
      · refine ⟨arcLit v b+1, by simp [keyEntry], ?_⟩
        rw [evalNeg pick hb, beq_eq_false_iff_ne.mpr (fun e => diff (h.symm.trans e))]
        rfl
      · refine ⟨arcLit v a+1, by simp [keyEntry], ?_⟩
        rw [evalNeg pick ha, beq_eq_false_iff_ne.mpr h]
        rfl
    | succ tag =>
      cases tag with
      | zero =>
        change Sat (assignment pick) (blocker v)
        by_contra hn
        exact noWin (covering M hM pick selected ok hn)
      | succ tag => simp [keyOK] at ok

def seedCheck (k : Key) (C : List ℕ) : Bool := keyOK k && decide (keyEntry k = C)

def replayCheck (F : Tape) (H : ℕ → List (ℕ × ℕ)) (j : ℕ) : Bool :=
  steps F j (H j) ((F j).foldl mark 0)

theorem replayChecked (M : List (List ℕ)) (hM : Extends M)
    (F : Tape) (K : ℕ → Key) (H : ℕ → List (ℕ × ℕ)) (initial root : ℕ)
    (inputs : ∀ j < initial, seedCheck (K j) (F j) = true)
    (derived : ∀ j, initial ≤ j → j ≤ root → replayCheck F H j = true)
    (last : F root = []) : Win M := by
  classical
  by_contra noWin
  obtain ⟨pick, selected⟩ := chooseExtra M hM
  have all (j : ℕ) (bound : j ≤ root) : Sat (assignment pick) (F j) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases first : j < initial
      · obtain ⟨legal, same⟩ := Bool.and_eq_true_iff.mp (inputs j first)
        rw [← of_decide_eq_true same]
        exact inputSound M hM pick selected noWin _ legal
      · exact rup F (assignment pick) j (H j) (fun i hi => ih i hi (hi.le.trans bound))
          (derived j (Nat.le_of_not_lt first) bound)
  have h := all root le_rfl
  rw [last] at h
  simp [Sat] at h


def rowsAtPart0 : Array (List ℕ) := #[
  [655, 669],
  [655, 671],
  [655, 673],
  [655, 675],
  [655, 677],
  [655, 679],
  [655, 681],
  [655, 683],
  [655, 685],
  [655, 687],
  [655, 689],
  [655, 691],
  [655, 693],
  [655, 695],
  [655, 697],
  [655, 701],
  [655, 705],
  [655, 709],
  [659, 669],
  [659, 671]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [659, 673],
  [659, 675],
  [659, 677],
  [659, 679],
  [659, 681],
  [659, 683],
  [659, 685],
  [659, 687],
  [659, 689],
  [659, 691],
  [659, 693],
  [659, 695],
  [659, 697],
  [659, 701],
  [659, 705],
  [659, 709],
  [663, 669],
  [663, 671],
  [663, 673],
  [663, 675]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [663, 677],
  [663, 679],
  [663, 681],
  [663, 683],
  [663, 685],
  [663, 687],
  [663, 689],
  [663, 691],
  [663, 693],
  [663, 695],
  [663, 697],
  [663, 701],
  [663, 705],
  [663, 709],
  [669, 671],
  [669, 673],
  [669, 675],
  [669, 679],
  [669, 683],
  [669, 687]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [669, 689],
  [669, 691],
  [669, 693],
  [669, 695],
  [669, 697],
  [669, 699],
  [669, 701],
  [669, 703],
  [669, 705],
  [669, 707],
  [669, 709],
  [669, 711],
  [669, 715],
  [669, 719],
  [671, 677],
  [671, 679],
  [671, 681],
  [671, 683],
  [671, 685],
  [671, 687]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [671, 689],
  [671, 691],
  [671, 693],
  [671, 695],
  [671, 699],
  [671, 703],
  [671, 705],
  [671, 707],
  [671, 709],
  [671, 711],
  [671, 715],
  [671, 719],
  [673, 679],
  [673, 683],
  [673, 687],
  [673, 689],
  [673, 691],
  [673, 693],
  [673, 695],
  [673, 699]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [673, 701],
  [673, 703],
  [673, 705],
  [673, 707],
  [673, 709],
  [673, 711],
  [673, 715],
  [673, 719],
  [675, 677],
  [675, 679],
  [675, 681],
  [675, 685],
  [675, 699],
  [675, 701],
  [675, 703],
  [675, 705],
  [675, 707],
  [675, 709],
  [675, 711],
  [675, 715]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [675, 719],
  [677, 679],
  [677, 683],
  [677, 687],
  [677, 689],
  [677, 691],
  [677, 693],
  [677, 695],
  [677, 697],
  [677, 699],
  [677, 701],
  [677, 703],
  [677, 705],
  [677, 707],
  [677, 709],
  [677, 711],
  [677, 715],
  [677, 719],
  [679, 681],
  [679, 683]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [679, 685],
  [679, 687],
  [679, 689],
  [679, 691],
  [679, 693],
  [679, 695],
  [679, 697],
  [679, 699],
  [679, 701],
  [679, 703],
  [679, 705],
  [679, 707],
  [679, 709],
  [679, 711],
  [679, 715],
  [679, 719],
  [681, 683],
  [681, 687],
  [681, 689],
  [681, 691]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [681, 693],
  [681, 695],
  [681, 697],
  [681, 699],
  [681, 701],
  [681, 703],
  [681, 705],
  [681, 707],
  [681, 709],
  [681, 711],
  [681, 715],
  [681, 719],
  [683, 685],
  [683, 687],
  [683, 689],
  [683, 691],
  [683, 693],
  [683, 695],
  [683, 697],
  [683, 699]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [683, 701],
  [683, 703],
  [683, 705],
  [683, 707],
  [683, 709],
  [683, 711],
  [683, 715],
  [683, 719],
  [685, 687],
  [685, 689],
  [685, 691],
  [685, 693],
  [685, 695],
  [685, 697],
  [685, 699],
  [685, 701],
  [685, 703],
  [685, 705],
  [685, 707],
  [685, 709]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [685, 711],
  [685, 715],
  [685, 719],
  [687, 689],
  [687, 691],
  [687, 693],
  [687, 695],
  [687, 697],
  [687, 699],
  [687, 701],
  [687, 703],
  [687, 705],
  [687, 707],
  [687, 709],
  [687, 711],
  [687, 715],
  [687, 719],
  [689, 691],
  [689, 695],
  [689, 697]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [689, 699],
  [689, 701],
  [689, 703],
  [689, 705],
  [689, 707],
  [689, 709],
  [689, 711],
  [689, 715],
  [689, 719],
  [691, 693],
  [691, 695],
  [691, 697],
  [691, 699],
  [691, 701],
  [691, 703],
  [691, 705],
  [691, 707],
  [691, 709],
  [691, 711],
  [691, 715]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [691, 719],
  [693, 695],
  [693, 699],
  [693, 701],
  [693, 703],
  [693, 705],
  [693, 707],
  [693, 709],
  [693, 711],
  [693, 715],
  [693, 719],
  [695, 697],
  [695, 699],
  [695, 701],
  [695, 703],
  [695, 705],
  [695, 707],
  [695, 709],
  [695, 711],
  [695, 715]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [695, 719],
  [697, 699],
  [697, 703],
  [697, 705],
  [697, 707],
  [697, 709],
  [697, 711],
  [697, 715],
  [697, 719],
  [699, 701],
  [699, 705],
  [699, 709],
  [701, 703],
  [701, 707],
  [701, 711],
  [701, 715],
  [701, 719],
  [703, 705],
  [703, 709],
  [705, 707]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [705, 711],
  [705, 715],
  [705, 719],
  [707, 709],
  [709, 711],
  [709, 715],
  [709, 719],
  [654, 658, 662, 668, 670, 672, 674, 676, 678, 680, 682, 684, 686, 688, 690, 692, 694, 696, 698, 702, 706, 710, 714, 718],
  [668, 670, 672, 674, 676, 678, 680, 682, 684, 686, 688, 690, 692, 694, 696, 700, 704, 708],
  [654, 658, 662, 668, 672, 674, 676, 678, 680, 682, 684, 686, 688, 690, 692, 694, 698, 702, 706, 710, 714, 718],
  [654, 658, 662, 668, 670, 672, 676, 678, 680, 682, 684, 686, 688, 690, 692, 696, 698, 702, 706, 710, 714, 718],
  [654, 658, 662, 668, 676, 678, 680, 682, 684, 686, 688, 690, 694, 698, 702, 706, 710, 714, 718],
  [654, 658, 662, 668, 670, 672, 676, 678, 680, 682, 684, 686, 688, 692, 694, 696, 698, 702, 706, 710, 714, 718],
  [654, 658, 662, 668, 670, 672, 676, 678, 680, 682, 684, 686, 690, 694, 698, 702, 706, 710, 714, 718],
  [654, 658, 662, 668, 670, 672, 676, 678, 680, 682, 684, 688, 690, 692, 694, 696, 698, 702, 706, 710, 714, 718],
  [654, 658, 662, 668, 670, 672, 676, 678, 680, 682, 686, 690, 694, 698, 702, 706, 710, 714, 718],
  [654, 658, 662, 668, 670, 672, 676, 678, 680, 684, 686, 688, 690, 692, 694, 696, 698, 702, 706, 710, 714, 718],
  [654, 658, 662, 670, 674, 678, 682, 686, 690, 694, 698, 702, 706, 710, 714, 718],
  [654, 658, 662, 668, 670, 672, 674, 676, 680, 682, 684, 686, 688, 690, 692, 694, 696, 698, 702, 706, 710, 714, 718],
  [670, 672, 678, 682, 686, 690, 694, 698, 702, 706, 710, 714, 718, 674, 676, 680, 684, 688, 692, 696, 700, 704, 708]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [672, 674, 676, 678, 680, 682, 684, 686, 688, 690, 692, 694, 698, 702, 706, 710, 714, 718, 696, 700, 704, 708],
  [673, 676, 678, 680, 682, 684, 686, 688, 690, 694, 698, 702, 706, 710, 714, 718],
  [676, 678, 680, 682, 684, 686, 688, 690, 694, 698, 702, 706, 710, 714, 718, 692, 696, 700, 704, 708],
  [678, 680, 686, 690, 694, 698, 702, 706, 710, 714, 718, 682, 684, 688, 692, 696, 700, 704, 708],
  [680, 682, 684, 686, 688, 690, 692, 694, 696, 698, 702, 706, 710, 714, 718, 700, 704, 708],
  [682, 684, 690, 694, 698, 702, 706, 710, 714, 718, 686, 688, 692, 696, 700, 704, 708],
  [684, 686, 688, 690, 692, 694, 696, 698, 702, 706, 710, 714, 718, 700, 704, 708],
  [686, 688, 694, 698, 702, 706, 710, 714, 718, 690, 692, 696, 700, 704, 708],
  [688, 690, 692, 694, 696, 698, 702, 706, 710, 714, 718, 700, 704, 708],
  [690, 692, 698, 702, 706, 710, 714, 718, 694, 696, 700, 704, 708],
  [692, 694, 696, 698, 702, 706, 710, 714, 718, 700, 704, 708],
  [694, 696, 702, 706, 710, 714, 718, 698, 700, 704, 708],
  [696, 698, 702, 706, 710, 714, 718, 700, 704, 708],
  [698, 700, 706, 710, 714, 718, 702, 704, 708],
  [700, 702, 708, 706, 710, 714, 718, 704],
  [702, 704, 710, 714, 718, 708, 706],
  [704, 706, 710, 714, 718, 708],
  [706, 708, 714, 718, 710],
  [708, 710, 718, 714],
  [710, 714, 718]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [711],
  [689],
  [715],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 9, 3, 10),
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 3, 13),
  (1, 9, 3, 14),
  (1, 9, 3, 15),
  (1, 9, 3, 16),
  (1, 9, 3, 17),
  (1, 9, 3, 18),
  (1, 9, 3, 19),
  (1, 9, 3, 20),
  (1, 9, 3, 21),
  (1, 9, 3, 22),
  (1, 9, 3, 23),
  (1, 9, 3, 24),
  (1, 9, 3, 26),
  (1, 9, 3, 28),
  (1, 9, 3, 30),
  (1, 9, 5, 10),
  (1, 9, 5, 11)
]

def keysAtPart1 : Array (Key) := #[
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 5, 14),
  (1, 9, 5, 15),
  (1, 9, 5, 16),
  (1, 9, 5, 17),
  (1, 9, 5, 18),
  (1, 9, 5, 19),
  (1, 9, 5, 20),
  (1, 9, 5, 21),
  (1, 9, 5, 22),
  (1, 9, 5, 23),
  (1, 9, 5, 24),
  (1, 9, 5, 26),
  (1, 9, 5, 28),
  (1, 9, 5, 30),
  (1, 9, 7, 10),
  (1, 9, 7, 11),
  (1, 9, 7, 12),
  (1, 9, 7, 13)
]

def keysAtPart2 : Array (Key) := #[
  (1, 9, 7, 14),
  (1, 9, 7, 15),
  (1, 9, 7, 16),
  (1, 9, 7, 17),
  (1, 9, 7, 18),
  (1, 9, 7, 19),
  (1, 9, 7, 20),
  (1, 9, 7, 21),
  (1, 9, 7, 22),
  (1, 9, 7, 23),
  (1, 9, 7, 24),
  (1, 9, 7, 26),
  (1, 9, 7, 28),
  (1, 9, 7, 30),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 10, 15),
  (1, 9, 10, 17),
  (1, 9, 10, 19)
]

def keysAtPart3 : Array (Key) := #[
  (1, 9, 10, 20),
  (1, 9, 10, 21),
  (1, 9, 10, 22),
  (1, 9, 10, 23),
  (1, 9, 10, 24),
  (1, 9, 10, 25),
  (1, 9, 10, 26),
  (1, 9, 10, 27),
  (1, 9, 10, 28),
  (1, 9, 10, 29),
  (1, 9, 10, 30),
  (1, 9, 10, 31),
  (1, 9, 10, 33),
  (1, 9, 10, 35),
  (1, 9, 11, 14),
  (1, 9, 11, 15),
  (1, 9, 11, 16),
  (1, 9, 11, 17),
  (1, 9, 11, 18),
  (1, 9, 11, 19)
]

def keysAtPart4 : Array (Key) := #[
  (1, 9, 11, 20),
  (1, 9, 11, 21),
  (1, 9, 11, 22),
  (1, 9, 11, 23),
  (1, 9, 11, 25),
  (1, 9, 11, 27),
  (1, 9, 11, 28),
  (1, 9, 11, 29),
  (1, 9, 11, 30),
  (1, 9, 11, 31),
  (1, 9, 11, 33),
  (1, 9, 11, 35),
  (1, 9, 12, 15),
  (1, 9, 12, 17),
  (1, 9, 12, 19),
  (1, 9, 12, 20),
  (1, 9, 12, 21),
  (1, 9, 12, 22),
  (1, 9, 12, 23),
  (1, 9, 12, 25)
]

def keysAtPart5 : Array (Key) := #[
  (1, 9, 12, 26),
  (1, 9, 12, 27),
  (1, 9, 12, 28),
  (1, 9, 12, 29),
  (1, 9, 12, 30),
  (1, 9, 12, 31),
  (1, 9, 12, 33),
  (1, 9, 12, 35),
  (1, 9, 13, 14),
  (1, 9, 13, 15),
  (1, 9, 13, 16),
  (1, 9, 13, 18),
  (1, 9, 13, 25),
  (1, 9, 13, 26),
  (1, 9, 13, 27),
  (1, 9, 13, 28),
  (1, 9, 13, 29),
  (1, 9, 13, 30),
  (1, 9, 13, 31),
  (1, 9, 13, 33)
]

def keysAtPart6 : Array (Key) := #[
  (1, 9, 13, 35),
  (1, 9, 14, 15),
  (1, 9, 14, 17),
  (1, 9, 14, 19),
  (1, 9, 14, 20),
  (1, 9, 14, 21),
  (1, 9, 14, 22),
  (1, 9, 14, 23),
  (1, 9, 14, 24),
  (1, 9, 14, 25),
  (1, 9, 14, 26),
  (1, 9, 14, 27),
  (1, 9, 14, 28),
  (1, 9, 14, 29),
  (1, 9, 14, 30),
  (1, 9, 14, 31),
  (1, 9, 14, 33),
  (1, 9, 14, 35),
  (1, 9, 15, 16),
  (1, 9, 15, 17)
]

def keysAtPart7 : Array (Key) := #[
  (1, 9, 15, 18),
  (1, 9, 15, 19),
  (1, 9, 15, 20),
  (1, 9, 15, 21),
  (1, 9, 15, 22),
  (1, 9, 15, 23),
  (1, 9, 15, 24),
  (1, 9, 15, 25),
  (1, 9, 15, 26),
  (1, 9, 15, 27),
  (1, 9, 15, 28),
  (1, 9, 15, 29),
  (1, 9, 15, 30),
  (1, 9, 15, 31),
  (1, 9, 15, 33),
  (1, 9, 15, 35),
  (1, 9, 16, 17),
  (1, 9, 16, 19),
  (1, 9, 16, 20),
  (1, 9, 16, 21)
]

def keysAtPart8 : Array (Key) := #[
  (1, 9, 16, 22),
  (1, 9, 16, 23),
  (1, 9, 16, 24),
  (1, 9, 16, 25),
  (1, 9, 16, 26),
  (1, 9, 16, 27),
  (1, 9, 16, 28),
  (1, 9, 16, 29),
  (1, 9, 16, 30),
  (1, 9, 16, 31),
  (1, 9, 16, 33),
  (1, 9, 16, 35),
  (1, 9, 17, 18),
  (1, 9, 17, 19),
  (1, 9, 17, 20),
  (1, 9, 17, 21),
  (1, 9, 17, 22),
  (1, 9, 17, 23),
  (1, 9, 17, 24),
  (1, 9, 17, 25)
]

def keysAtPart9 : Array (Key) := #[
  (1, 9, 17, 26),
  (1, 9, 17, 27),
  (1, 9, 17, 28),
  (1, 9, 17, 29),
  (1, 9, 17, 30),
  (1, 9, 17, 31),
  (1, 9, 17, 33),
  (1, 9, 17, 35),
  (1, 9, 18, 19),
  (1, 9, 18, 20),
  (1, 9, 18, 21),
  (1, 9, 18, 22),
  (1, 9, 18, 23),
  (1, 9, 18, 24),
  (1, 9, 18, 25),
  (1, 9, 18, 26),
  (1, 9, 18, 27),
  (1, 9, 18, 28),
  (1, 9, 18, 29),
  (1, 9, 18, 30)
]

def keysAtPart10 : Array (Key) := #[
  (1, 9, 18, 31),
  (1, 9, 18, 33),
  (1, 9, 18, 35),
  (1, 9, 19, 20),
  (1, 9, 19, 21),
  (1, 9, 19, 22),
  (1, 9, 19, 23),
  (1, 9, 19, 24),
  (1, 9, 19, 25),
  (1, 9, 19, 26),
  (1, 9, 19, 27),
  (1, 9, 19, 28),
  (1, 9, 19, 29),
  (1, 9, 19, 30),
  (1, 9, 19, 31),
  (1, 9, 19, 33),
  (1, 9, 19, 35),
  (1, 9, 20, 21),
  (1, 9, 20, 23),
  (1, 9, 20, 24)
]

def keysAtPart11 : Array (Key) := #[
  (1, 9, 20, 25),
  (1, 9, 20, 26),
  (1, 9, 20, 27),
  (1, 9, 20, 28),
  (1, 9, 20, 29),
  (1, 9, 20, 30),
  (1, 9, 20, 31),
  (1, 9, 20, 33),
  (1, 9, 20, 35),
  (1, 9, 21, 22),
  (1, 9, 21, 23),
  (1, 9, 21, 24),
  (1, 9, 21, 25),
  (1, 9, 21, 26),
  (1, 9, 21, 27),
  (1, 9, 21, 28),
  (1, 9, 21, 29),
  (1, 9, 21, 30),
  (1, 9, 21, 31),
  (1, 9, 21, 33)
]

def keysAtPart12 : Array (Key) := #[
  (1, 9, 21, 35),
  (1, 9, 22, 23),
  (1, 9, 22, 25),
  (1, 9, 22, 26),
  (1, 9, 22, 27),
  (1, 9, 22, 28),
  (1, 9, 22, 29),
  (1, 9, 22, 30),
  (1, 9, 22, 31),
  (1, 9, 22, 33),
  (1, 9, 22, 35),
  (1, 9, 23, 24),
  (1, 9, 23, 25),
  (1, 9, 23, 26),
  (1, 9, 23, 27),
  (1, 9, 23, 28),
  (1, 9, 23, 29),
  (1, 9, 23, 30),
  (1, 9, 23, 31),
  (1, 9, 23, 33)
]

def keysAtPart13 : Array (Key) := #[
  (1, 9, 23, 35),
  (1, 9, 24, 25),
  (1, 9, 24, 27),
  (1, 9, 24, 28),
  (1, 9, 24, 29),
  (1, 9, 24, 30),
  (1, 9, 24, 31),
  (1, 9, 24, 33),
  (1, 9, 24, 35),
  (1, 9, 25, 26),
  (1, 9, 25, 28),
  (1, 9, 25, 30),
  (1, 9, 26, 27),
  (1, 9, 26, 29),
  (1, 9, 26, 31),
  (1, 9, 26, 33),
  (1, 9, 26, 35),
  (1, 9, 27, 28),
  (1, 9, 27, 30),
  (1, 9, 28, 29)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 28, 31),
  (1, 9, 28, 33),
  (1, 9, 28, 35),
  (1, 9, 29, 30),
  (1, 9, 30, 31),
  (1, 9, 30, 33),
  (1, 9, 30, 35),
  (2, 45835353262, 0, 0),
  (2, 67276637177, 0, 0),
  (2, 45818573998, 0, 0),
  (2, 45826956462, 0, 0),
  (2, 45814367406, 0, 0),
  (2, 45833247918, 0, 0),
  (2, 45813324974, 0, 0),
  (2, 45834820782, 0, 0),
  (2, 45813062830, 0, 0),
  (2, 45835213998, 0, 0),
  (2, 45812983982, 0, 0),
  (2, 45835320494, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 220 then (if i < 180 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))) else (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(288, 668), (0, 655), (18, 659), (36, 663), (297, 0)],
  [(299, 670), (1, 655), (19, 659), (37, 663), (54, 669), (289, 0)],
  [(2, 655), (20, 659), (38, 663), (55, 669), (291, 0)],
  [(301, 673), (300, 674), (3, 655), (21, 659), (39, 663), (56, 669), (291, 0)],
  [(302, 676), (4, 655), (22, 659), (40, 663), (74, 671), (108, 675), (297, 0)],
  [(303, 678), (5, 655), (23, 659), (41, 663), (57, 669), (75, 671), (92, 673), (109, 675), (121, 677), (298, 0)],
  [(304, 680), (6, 655), (24, 659), (42, 663), (76, 671), (110, 675), (138, 679), (297, 0)],
  [(305, 682), (7, 655), (25, 659), (43, 663), (58, 669), (77, 671), (93, 673), (122, 677), (139, 679), (156, 681), (296, 0)],
  [(306, 684), (8, 655), (26, 659), (44, 663), (78, 671), (111, 675), (140, 679), (172, 683), (297, 0)],
  [(307, 686), (9, 655), (27, 659), (45, 663), (59, 669), (79, 671), (94, 673), (123, 677), (141, 679), (157, 681), (173, 683), (188, 685), (294, 0)],
  [(308, 688), (10, 655), (28, 659), (46, 663), (60, 669), (80, 671), (95, 673), (124, 677), (142, 679), (158, 681), (174, 683), (203, 687), (295, 0)],
  [(309, 690), (11, 655), (29, 659), (47, 663), (61, 669), (81, 671), (96, 673), (125, 677), (143, 679), (159, 681), (175, 683), (190, 685), (204, 687), (217, 689), (292, 0)],
  [(310, 692), (12, 655), (30, 659), (48, 663), (62, 669), (82, 671), (97, 673), (126, 677), (144, 679), (160, 681), (176, 683), (191, 685), (205, 687), (229, 691), (293, 0)],
  [(311, 694), (13, 655), (31, 659), (49, 663), (63, 669), (83, 671), (98, 673), (127, 677), (145, 679), (161, 681), (177, 683), (192, 685), (206, 687), (218, 689), (230, 691), (241, 693), (290, 0)],
  [(312, 696), (14, 655), (32, 659), (50, 663), (64, 669), (128, 677), (146, 679), (162, 681), (178, 683), (193, 685), (207, 687), (219, 689), (231, 691), (251, 695), (291, 0)],
  [(313, 698), (65, 669), (84, 671), (99, 673), (112, 675), (129, 677), (147, 679), (163, 681), (179, 683), (194, 685), (208, 687), (220, 689), (232, 691), (242, 693), (252, 695), (261, 697), (288, 0)],
  [(314, 700), (15, 655), (33, 659), (51, 663), (66, 669), (100, 673), (113, 675), (130, 677), (148, 679), (164, 681), (180, 683), (195, 685), (209, 687), (221, 689), (233, 691), (243, 693), (253, 695), (269, 699), (289, 0)],
  [(315, 702), (67, 669), (85, 671), (101, 673), (114, 675), (131, 677), (149, 679), (165, 681), (181, 683), (196, 685), (210, 687), (222, 689), (234, 691), (244, 693), (254, 695), (262, 697), (272, 701), (288, 0)],
  [(316, 704), (16, 655), (34, 659), (52, 663), (68, 669), (86, 671), (102, 673), (115, 675), (132, 677), (150, 679), (166, 681), (182, 683), (197, 685), (211, 687), (223, 689), (235, 691), (245, 693), (255, 695), (263, 697), (270, 699), (277, 703), (287, 0)],
  [(317, 706), (69, 669), (87, 671), (103, 673), (116, 675), (133, 677), (151, 679), (167, 681), (183, 683), (198, 685), (212, 687), (224, 689), (236, 691), (246, 693), (256, 695), (264, 697), (273, 701), (279, 705), (288, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(318, 708), (17, 655), (35, 659), (53, 663), (70, 669), (88, 671), (104, 673), (117, 675), (134, 677), (152, 679), (168, 681), (184, 683), (199, 685), (213, 687), (225, 689), (237, 691), (247, 693), (257, 695), (265, 697), (271, 699), (278, 703), (283, 707), (287, 0)],
  [(71, 669), (89, 671), (105, 673), (118, 675), (135, 677), (153, 679), (169, 681), (185, 683), (200, 685), (214, 687), (226, 689), (238, 691), (248, 693), (258, 695), (266, 697), (274, 701), (280, 705), (284, 709), (288, 0)],
  [(320, 711), (10, 655), (28, 659), (46, 663), (60, 669), (80, 671), (95, 673), (124, 677), (142, 679), (158, 681), (174, 683), (189, 685), (203, 687), (217, 691), (218, 695), (220, 699), (222, 703), (224, 707), (227, 715), (228, 719), (293, 0)],
  [(321, 689), (72, 669), (90, 671), (106, 673), (119, 675), (136, 677), (154, 679), (170, 681), (186, 683), (201, 685), (215, 687), (239, 691), (249, 693), (259, 695), (267, 697), (275, 701), (281, 705), (285, 709), (288, 0)],
  [(320, 711), (321, 689), (322, 715), (319, 718), (73, 669), (91, 671), (107, 673), (120, 675), (137, 677), (155, 679), (171, 681), (187, 683), (202, 685), (216, 687), (240, 691), (250, 693), (260, 695), (268, 697), (276, 701), (282, 705), (286, 709), (288, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 319 then hintsAtPart0[i-299]?.getD [] else hintsAtPart1[i-319]?.getD [])

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (299+i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk0 : (List.range' 0 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk16 : (List.range' 16 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk32 : (List.range' 32 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk48 : (List.range' 48 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk64 : (List.range' 64 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk80 : (List.range' 80 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk96 : (List.range' 96 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk112 : (List.range' 112 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk128 : (List.range' 128 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk144 : (List.range' 144 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk160 : (List.range' 160 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk176 : (List.range' 176 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk192 : (List.range' 192 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk208 : (List.range' 208 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk224 : (List.range' 224 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk240 : (List.range' 240 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk256 : (List.range' 256 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk272 : (List.range' 272 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk288 : (List.range' 288 11).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 299) : testSeed i = true := by
  have partition : List.range 299 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 11) := by decide +kernel
  have all : (List.range 299).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk24 : (List.range' 24 1).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 25) : testRup i = true := by
  have partition : List.range 25 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 1) := by decide +kernel
  have all : (List.range 25).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 299 323 allSeeds
  · intro j lo hi
    have check := allRup (j-299) (by omega)
    have e : 299+(j-299) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31117_aux

theorem PEqualNP.Outside.L_lib_31117 :
    let N : List (List ℕ) := [[3, 4], [10, 11], [25, 26], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [1, 2, 9], [1, 2], [2, 11, 12], [0, 12, 13], [2, 13, 14], [0, 14, 15], [2, 15, 16], [0, 16, 17], [2, 17, 18], [0, 18, 19], [2, 19, 20], [0, 20, 21], [2, 21, 22], [0, 22, 23], [2, 23, 24], [0, 2, 24], [0, 2], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 32, 33], [1, 33, 34], [0, 34, 35], [0, 1, 35], [0, 1]]
    ∀ M : List (List ℕ), M.length = 36 →
      (∀ v : ℕ, v < 36 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 26 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31117_aux.verified M hM
