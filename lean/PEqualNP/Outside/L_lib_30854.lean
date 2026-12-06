import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30854_aux
def base : List (List ℕ) := [[3, 7], [5, 14], [0, 6], [4, 9], [5, 12], [6, 15], [0, 17], [3, 8], [3, 4], [4, 10], [5, 11], [4, 5], [5, 13], [1, 6], [5, 6], [6, 16], [0, 2], [0, 18], [3, 19], [0, 20], [0, 3]]
def n : ℕ := 21
def s : ℕ := 1
def t : ℕ := 2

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
  [3, 5],
  [3, 9],
  [3, 13],
  [3, 17],
  [3, 19],
  [3, 25],
  [3, 27],
  [3, 35],
  [3, 37],
  [5, 11],
  [5, 19],
  [5, 21],
  [5, 29],
  [5, 31],
  [5, 33],
  [5, 41],
  [9, 11],
  [9, 19],
  [9, 21],
  [9, 29]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [9, 31],
  [9, 33],
  [9, 41],
  [11, 13],
  [11, 17],
  [11, 19],
  [11, 25],
  [11, 27],
  [11, 35],
  [11, 37],
  [13, 19],
  [13, 21],
  [13, 23],
  [13, 29],
  [13, 31],
  [13, 33],
  [13, 39],
  [13, 41],
  [17, 19],
  [17, 21]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [17, 29],
  [17, 31],
  [17, 33],
  [17, 41],
  [19, 21],
  [19, 25],
  [19, 27],
  [19, 29],
  [19, 31],
  [19, 35],
  [19, 37],
  [19, 41],
  [21, 25],
  [21, 27],
  [21, 35],
  [21, 37],
  [25, 29],
  [25, 31],
  [25, 33],
  [25, 41]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [27, 29],
  [27, 31],
  [27, 33],
  [27, 41],
  [29, 35],
  [29, 37],
  [31, 35],
  [31, 37],
  [33, 35],
  [33, 37],
  [35, 41],
  [37, 41],
  [127, 129],
  [127, 131],
  [127, 139],
  [127, 151],
  [127, 153],
  [127, 155],
  [127, 161],
  [127, 163]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [127, 165],
  [127, 167],
  [129, 131],
  [129, 137],
  [129, 139],
  [129, 141],
  [129, 143],
  [129, 147],
  [129, 149],
  [129, 151],
  [129, 153],
  [129, 157],
  [129, 159],
  [129, 165],
  [129, 167],
  [131, 137],
  [131, 141],
  [131, 143],
  [131, 147],
  [131, 149]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [131, 155],
  [131, 157],
  [131, 159],
  [137, 139],
  [137, 149],
  [137, 151],
  [137, 153],
  [137, 155],
  [137, 161],
  [137, 163],
  [137, 165],
  [137, 167],
  [139, 141],
  [139, 143],
  [139, 147],
  [139, 149],
  [139, 155],
  [139, 157],
  [139, 159],
  [141, 151]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [141, 153],
  [141, 155],
  [141, 161],
  [141, 163],
  [141, 165],
  [141, 167],
  [143, 151],
  [143, 153],
  [143, 155],
  [143, 161],
  [143, 163],
  [143, 165],
  [143, 167],
  [147, 151],
  [147, 153],
  [147, 159],
  [147, 161],
  [147, 163],
  [147, 165],
  [147, 167]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [149, 151],
  [149, 153],
  [149, 155],
  [149, 157],
  [149, 159],
  [149, 161],
  [149, 163],
  [149, 165],
  [149, 167],
  [151, 155],
  [151, 157],
  [151, 159],
  [153, 155],
  [153, 157],
  [153, 159],
  [155, 157],
  [155, 159],
  [155, 161],
  [155, 163],
  [155, 165]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [155, 167],
  [157, 161],
  [157, 163],
  [157, 165],
  [157, 167],
  [159, 161],
  [159, 163],
  [159, 165],
  [159, 167],
  [169, 171],
  [169, 175],
  [169, 181],
  [169, 187],
  [169, 189],
  [169, 195],
  [169, 197],
  [169, 203],
  [169, 205],
  [171, 173],
  [171, 183]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [171, 185],
  [171, 189],
  [171, 199],
  [171, 201],
  [171, 207],
  [171, 209],
  [173, 195],
  [173, 209],
  [175, 183],
  [175, 185],
  [175, 199],
  [175, 201],
  [175, 207],
  [175, 209],
  [181, 183],
  [181, 185],
  [181, 199],
  [181, 201],
  [181, 207],
  [181, 209]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [183, 187],
  [183, 189],
  [183, 195],
  [183, 197],
  [183, 203],
  [183, 205],
  [185, 187],
  [185, 189],
  [185, 195],
  [185, 197],
  [185, 203],
  [185, 205],
  [187, 199],
  [187, 201],
  [187, 207],
  [187, 209],
  [189, 195],
  [189, 197],
  [189, 199],
  [189, 201]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [189, 207],
  [189, 209],
  [195, 199],
  [195, 201],
  [195, 207],
  [195, 209],
  [197, 199],
  [197, 201],
  [197, 207],
  [197, 209],
  [199, 203],
  [199, 205],
  [201, 203],
  [201, 205],
  [203, 207],
  [203, 209],
  [205, 207],
  [205, 209],
  [211, 217],
  [211, 229]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [211, 231],
  [211, 233],
  [211, 245],
  [211, 247],
  [211, 251],
  [213, 215],
  [213, 227],
  [215, 217],
  [215, 229],
  [215, 231],
  [215, 233],
  [215, 235],
  [215, 237],
  [215, 239],
  [215, 243],
  [215, 245],
  [215, 247],
  [215, 251],
  [217, 219],
  [217, 225]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [217, 227],
  [217, 233],
  [217, 235],
  [217, 237],
  [217, 243],
  [219, 229],
  [219, 231],
  [219, 233],
  [219, 245],
  [219, 247],
  [219, 251],
  [225, 229],
  [225, 231],
  [225, 233],
  [225, 245],
  [225, 247],
  [225, 251],
  [227, 229],
  [227, 231],
  [227, 233]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [227, 239],
  [227, 245],
  [227, 247],
  [227, 251],
  [229, 233],
  [229, 235],
  [229, 237],
  [229, 243],
  [231, 233],
  [231, 235],
  [231, 237],
  [231, 243],
  [233, 235],
  [233, 237],
  [233, 243],
  [233, 245],
  [233, 247],
  [233, 249],
  [233, 251],
  [235, 245]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [235, 247],
  [235, 251],
  [237, 245],
  [237, 247],
  [237, 251],
  [243, 245],
  [243, 247],
  [243, 251],
  [297, 299],
  [297, 303],
  [297, 305],
  [297, 307],
  [297, 319],
  [297, 321],
  [297, 325],
  [297, 327],
  [297, 329],
  [297, 331],
  [299, 313],
  [299, 315]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [299, 323],
  [303, 305],
  [303, 313],
  [303, 315],
  [303, 323],
  [303, 325],
  [303, 327],
  [303, 335],
  [305, 307],
  [305, 315],
  [305, 317],
  [305, 319],
  [305, 321],
  [305, 323],
  [305, 329],
  [305, 331],
  [307, 313],
  [307, 315],
  [307, 323],
  [307, 325]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [307, 327],
  [307, 335],
  [313, 319],
  [313, 321],
  [313, 329],
  [313, 331],
  [315, 319],
  [315, 321],
  [315, 325],
  [315, 327],
  [315, 329],
  [315, 331],
  [317, 325],
  [317, 327],
  [317, 331],
  [317, 333],
  [317, 335],
  [319, 323],
  [319, 325],
  [319, 327]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [319, 335],
  [321, 323],
  [321, 325],
  [321, 327],
  [321, 335],
  [323, 325],
  [323, 327],
  [323, 329],
  [323, 331],
  [325, 329],
  [325, 331],
  [327, 329],
  [327, 331],
  [329, 335],
  [331, 335],
  [337, 339],
  [337, 349],
  [337, 357],
  [337, 359],
  [337, 363]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [337, 365],
  [337, 367],
  [337, 371],
  [337, 373],
  [339, 341],
  [339, 349],
  [339, 359],
  [339, 361],
  [339, 363],
  [339, 371],
  [339, 373],
  [339, 377],
  [341, 347],
  [341, 355],
  [341, 357],
  [341, 359],
  [341, 361],
  [341, 365],
  [341, 367],
  [341, 369]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [347, 349],
  [347, 357],
  [347, 359],
  [347, 363],
  [347, 365],
  [347, 371],
  [347, 373],
  [347, 377],
  [349, 355],
  [349, 357],
  [349, 359],
  [349, 361],
  [349, 363],
  [349, 365],
  [349, 367],
  [349, 369],
  [349, 377],
  [355, 359],
  [355, 361],
  [355, 363]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [355, 371],
  [355, 373],
  [357, 361],
  [357, 363],
  [357, 369],
  [357, 371],
  [357, 373],
  [357, 377],
  [359, 361],
  [359, 363],
  [359, 365],
  [359, 369],
  [359, 371],
  [359, 373],
  [359, 377],
  [361, 363],
  [361, 365],
  [361, 371],
  [361, 373],
  [361, 377]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [363, 365],
  [363, 367],
  [363, 369],
  [363, 371],
  [363, 373],
  [363, 377],
  [365, 369],
  [365, 371],
  [365, 373],
  [365, 377],
  [367, 371],
  [367, 373],
  [367, 377],
  [369, 371],
  [369, 373],
  [371, 377],
  [373, 377],
  [379, 381],
  [379, 383],
  [379, 391]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [379, 403],
  [379, 405],
  [379, 413],
  [379, 415],
  [379, 417],
  [379, 419],
  [381, 383],
  [381, 389],
  [381, 393],
  [381, 395],
  [381, 401],
  [381, 409],
  [381, 411],
  [383, 389],
  [383, 391],
  [383, 393],
  [383, 395],
  [383, 401],
  [383, 403],
  [383, 405]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [383, 407],
  [383, 409],
  [383, 411],
  [383, 417],
  [383, 419],
  [389, 391],
  [389, 401],
  [389, 403],
  [389, 405],
  [389, 413],
  [389, 415],
  [389, 417],
  [389, 419],
  [391, 393],
  [391, 395],
  [391, 401],
  [391, 409],
  [391, 411],
  [393, 401],
  [393, 403]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [393, 405],
  [393, 407],
  [393, 413],
  [393, 415],
  [393, 417],
  [393, 419],
  [395, 401],
  [395, 403],
  [395, 405],
  [395, 407],
  [395, 413],
  [395, 415],
  [395, 417],
  [395, 419],
  [401, 403],
  [401, 405],
  [401, 407],
  [401, 409],
  [401, 413],
  [401, 415]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [401, 417],
  [401, 419],
  [403, 409],
  [403, 411],
  [405, 409],
  [405, 411],
  [409, 413],
  [409, 415],
  [409, 417],
  [409, 419],
  [411, 413],
  [411, 415],
  [411, 417],
  [411, 419],
  [463, 465],
  [463, 469],
  [463, 475],
  [463, 477],
  [463, 479],
  [463, 481]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [463, 483],
  [463, 487],
  [463, 489],
  [463, 491],
  [463, 493],
  [463, 497],
  [463, 499],
  [463, 501],
  [463, 503],
  [465, 467],
  [465, 477],
  [465, 479],
  [465, 487],
  [465, 493],
  [465, 495],
  [467, 475],
  [467, 483],
  [467, 489],
  [467, 491],
  [467, 493]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [467, 495],
  [467, 497],
  [467, 501],
  [469, 477],
  [469, 479],
  [469, 495],
  [475, 477],
  [475, 479],
  [475, 493],
  [475, 495],
  [477, 481],
  [477, 483],
  [477, 487],
  [477, 489],
  [477, 491],
  [477, 493],
  [477, 495],
  [477, 497],
  [477, 499],
  [477, 501]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [477, 503],
  [479, 481],
  [479, 483],
  [479, 487],
  [479, 489],
  [479, 491],
  [479, 493],
  [479, 495],
  [479, 497],
  [479, 499],
  [479, 501],
  [479, 503],
  [481, 495],
  [483, 493],
  [483, 495],
  [487, 491],
  [487, 493],
  [487, 495],
  [489, 493],
  [489, 495]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [491, 493],
  [491, 495],
  [493, 495],
  [493, 497],
  [493, 501],
  [495, 497],
  [495, 499],
  [495, 501],
  [495, 503],
  [631, 637],
  [631, 649],
  [631, 651],
  [631, 653],
  [631, 665],
  [631, 667],
  [631, 669],
  [631, 671],
  [633, 635],
  [635, 637],
  [635, 649]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [635, 651],
  [635, 653],
  [635, 657],
  [635, 659],
  [635, 665],
  [635, 667],
  [635, 669],
  [635, 671],
  [637, 639],
  [637, 645],
  [637, 647],
  [637, 653],
  [637, 655],
  [637, 657],
  [639, 649],
  [639, 651],
  [639, 665],
  [639, 667],
  [639, 669],
  [639, 671]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [645, 649],
  [645, 651],
  [645, 653],
  [645, 665],
  [645, 667],
  [645, 669],
  [645, 671],
  [647, 649],
  [647, 651],
  [647, 653],
  [647, 665],
  [647, 667],
  [647, 669],
  [647, 671],
  [649, 655],
  [649, 657],
  [651, 653],
  [651, 655],
  [651, 657],
  [653, 655]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [653, 657],
  [653, 665],
  [653, 667],
  [653, 669],
  [653, 671],
  [655, 665],
  [655, 667],
  [655, 669],
  [655, 671],
  [657, 665],
  [657, 667],
  [657, 669],
  [657, 671],
  [679, 685],
  [679, 695],
  [679, 699],
  [681, 685],
  [681, 687],
  [681, 689],
  [681, 695]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [681, 699],
  [681, 707],
  [681, 709],
  [681, 711],
  [683, 685],
  [683, 699],
  [685, 687],
  [685, 689],
  [685, 691],
  [685, 693],
  [685, 695],
  [685, 697],
  [685, 703],
  [685, 707],
  [687, 689],
  [687, 695],
  [687, 697],
  [687, 699],
  [687, 707],
  [687, 709]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [687, 711],
  [689, 695],
  [689, 697],
  [689, 699],
  [689, 703],
  [689, 707],
  [689, 709],
  [689, 711],
  [691, 699],
  [693, 699],
  [695, 697],
  [695, 699],
  [695, 701],
  [695, 707],
  [695, 709],
  [695, 711],
  [695, 713],
  [697, 699],
  [697, 707],
  [697, 709]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [697, 711],
  [699, 703],
  [699, 707],
  [699, 709],
  [699, 711],
  [699, 713],
  [707, 711],
  [843, 845],
  [843, 859],
  [843, 861],
  [843, 873],
  [845, 849],
  [845, 851],
  [845, 855],
  [845, 857],
  [845, 859],
  [845, 861],
  [845, 863],
  [845, 865],
  [845, 867]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [845, 869],
  [845, 871],
  [845, 873],
  [849, 855],
  [849, 859],
  [849, 861],
  [849, 873],
  [851, 855],
  [851, 857],
  [851, 859],
  [851, 861],
  [851, 863],
  [851, 873],
  [855, 857],
  [855, 859],
  [855, 861],
  [855, 863],
  [855, 867],
  [855, 871],
  [855, 873]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [857, 859],
  [857, 861],
  [857, 871],
  [857, 873],
  [859, 861],
  [859, 863],
  [859, 867],
  [859, 869],
  [859, 871],
  [859, 873],
  [861, 863],
  [861, 867],
  [861, 869],
  [861, 871],
  [861, 873],
  [863, 871],
  [863, 873],
  [865, 873],
  [867, 873],
  [869, 873]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [871, 873],
  [4, 8, 12, 16, 18, 24, 26, 34, 36],
  [678, 680, 684, 686, 688, 696, 698, 700, 706, 708, 710, 712],
  [338, 346, 348, 354, 356, 358, 360, 362, 364, 366, 370, 372],
  [296, 302, 306, 312, 314, 316, 318, 320, 322, 328, 330],
  [340, 348, 354, 356, 358, 360, 362, 364, 370, 372],
  [844, 850, 854, 858, 860, 870, 872],
  [170, 174, 180, 186, 188, 194, 196, 202, 204],
  [126, 128, 136, 140, 142, 146, 148, 154, 156, 158],
  [298, 302, 306, 318, 320, 328, 330],
  [630, 634, 638, 644, 646, 652, 654, 656],
  [210, 214, 218, 224, 226, 232, 234, 236, 242],
  [210, 214, 216, 218, 224, 226, 234, 236, 242, 244, 246, 248, 250],
  [340, 348, 358, 360, 362, 370, 372],
  [4, 8, 12, 16, 24, 26, 34, 36],
  [168, 172, 182, 184, 198, 200, 206, 338, 348, 354, 356, 358, 362, 364, 370, 372, 376],
  [338, 348, 354, 360, 362, 364, 370, 372, 376],
  [168, 170, 182, 184, 194, 196, 198, 200, 206, 208, 340, 348, 354, 356, 358, 370, 372],
  [168, 170, 182, 184, 188, 194, 198, 200, 206, 208, 340, 348, 354, 358, 364, 370, 372],
  [680, 684, 686, 688, 694, 696, 698, 706]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [296, 304, 312, 314, 322, 324, 326, 330, 332, 334, 680, 684, 686, 694, 696, 698, 706],
  [2, 10, 18, 20, 28, 30, 32, 40, 680, 684, 688, 694, 696, 698, 706, 708, 710],
  [680, 684, 686, 688, 694, 696, 698, 710],
  [338, 346, 354, 356, 358, 360, 364, 366, 368, 370, 372, 376, 684, 686, 688, 698, 710],
  [338, 346, 354, 356, 358, 364, 366, 376, 630, 634, 644, 646, 654, 656, 664, 666, 668],
  [2, 8, 10, 16, 18, 20, 22, 24, 28, 30, 32, 34, 36, 38, 40, 684, 698],
  [464, 474, 486, 488, 490, 492, 496, 498, 500, 502, 844, 854, 856, 858, 860, 862, 872],
  [126, 130, 136, 140, 142, 146, 148, 156, 158, 164, 166],
  [378, 380, 388, 392, 394, 400, 402, 406, 408, 410, 416, 418],
  [378, 382, 388, 392, 394, 400, 408, 410],
  [462, 464, 476, 478, 486, 488, 490, 492, 634, 636, 648, 650, 652, 664, 666, 668, 670],
  [462, 466, 476, 478, 486, 492, 494],
  [634, 664, 666, 668, 670, 842, 848, 850, 854, 856, 858, 860, 862, 864, 866, 868, 870],
  [844, 850, 858, 860, 870, 872],
  [130, 138, 150, 152, 160, 162, 164, 166, 842, 850, 854, 856, 860, 862, 868, 870, 872],
  [214, 216, 228, 230, 232, 244, 246, 250, 462, 464, 476, 478, 486, 488, 490, 494, 500],
  [212, 216, 228, 230, 232, 234, 236, 238, 244, 246, 250, 462, 466, 476, 478, 494, 500],
  [382, 390, 400, 402, 404, 412, 414, 416, 418, 842, 850, 854, 856, 858, 868, 870, 872],
  [338, 346, 354, 356, 358, 360, 362, 364, 366, 368, 376, 684, 686, 688, 706, 708, 710],
  [462, 466, 476, 478, 486, 492, 632, 636, 648, 650, 652, 656, 658, 664, 666, 668, 670, 680, 682, 686, 688, 696, 702]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [128, 138, 146, 148, 150, 152, 154, 160, 162, 164, 166, 844, 850, 854, 856, 870, 872],
  [464, 486, 488, 490, 492, 494, 678, 684, 686, 688, 690, 692, 694, 706, 708, 710, 712],
  [632, 656, 658, 664, 666, 668, 670, 678, 680, 682, 686, 688, 690, 692, 694, 696, 702, 844, 848, 850, 854, 856, 858, 860, 862, 864, 870],
  [296, 304, 312, 314, 316, 322, 324, 326, 334, 680, 684, 686, 696, 698, 706, 708, 710],
  [462, 464, 476, 478, 490, 492, 494],
  [128, 136, 138, 146, 150, 152, 154, 156, 160, 162, 164, 166, 464, 474, 480, 482, 486, 488, 490, 492, 496, 498, 500, 502, 844, 854, 856, 862, 872],
  [336, 338, 346, 354, 364, 366, 368, 462, 464, 468, 480, 490, 492, 494, 842, 848, 850, 858, 868, 870, 872],
  [380, 388, 390, 392, 394, 402, 404, 406, 408, 412, 414, 416, 418, 464, 474, 476, 478, 482, 486, 488, 490, 492, 496, 498, 500, 502, 844, 858, 862, 872],
  [487],
  [201],
  [707],
  [373, 346, 366, 684, 686, 688, 708, 360, 710],
  [369, 362, 372, 356, 354, 358, 360, 364],
  [355],
  [360, 370, 372, 348, 362, 358],
  [183],
  [168, 184, 348, 198, 370, 206, 372, 358, 362, 194, 170, 196],
  [169],
  [207],
  [189, 370, 348, 372, 358, 362]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [185],
  [199],
  [710, 688, 686, 684, 368, 356, 338, 358, 366, 364, 362, 376, 360, 346],
  [688, 684, 686, 368, 356, 338, 358, 366, 364, 362, 376, 360, 346],
  [313],
  [209],
  [377],
  [845, 842, 152, 138, 130, 164, 166, 160, 850, 854, 162, 150],
  [3],
  [687, 28, 18, 30, 32, 40, 10, 20],
  [372, 370, 360, 348, 362, 340],
  [373, 684, 686, 710, 708, 688],
  [21],
  [35, 687],
  [29],
  [16, 4, 18, 698, 24, 34, 36, 8, 26, 684],
  [17, 687],
  [41, 684, 698],
  [27, 687],
  [31, 684, 698]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [37, 687],
  [11, 684, 698],
  [687, 18],
  [362, 348, 372, 360, 370],
  [217],
  [501],
  [231],
  [494, 490, 462, 476, 478, 232, 234, 236, 238, 244, 246, 250, 228, 212],
  [363, 698, 686, 710, 688, 684],
  [349, 688, 684, 686],
  [360, 362, 684, 686, 688, 372],
  [361],
  [326, 324, 696, 694, 680, 698, 322, 330, 334, 296, 684, 304, 686, 314, 708, 710],
  [327],
  [695],
  [325],
  [305],
  [681],
  [635, 492, 478, 686, 466, 462, 476, 682, 688, 696, 702],
  [671]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [647, 490, 476, 478, 462, 492, 488, 634, 464, 652],
  [665],
  [465],
  [655, 488, 478, 476, 492, 634, 462, 490, 652],
  [667],
  [491],
  [639, 634, 478, 476, 492, 462, 652],
  [651],
  [631, 492, 462, 476, 478, 634, 652],
  [637],
  [645, 492, 462, 476, 634, 652, 478],
  [492, 654, 462, 476, 634, 652, 478, 638, 630],
  [243, 232, 488, 494, 246, 476, 462, 478],
  [251],
  [225, 214, 488, 494, 232, 462, 478, 476],
  [229],
  [234, 210, 232, 236, 462, 476, 478, 242, 214, 224, 218, 494],
  [235, 494, 488, 232, 476, 462, 478, 214],
  [245, 234, 232, 462, 476, 478, 242, 214, 224, 494],
  [494, 242, 462, 476, 478, 232, 214, 224, 488]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [634, 652, 478, 476, 488, 462, 492],
  [698, 688, 686, 684],
  [297],
  [323],
  [687],
  [131],
  [463, 854, 858, 872, 844, 860, 856, 862],
  [495, 854, 858, 862, 872, 844, 860, 856],
  [403],
  [483],
  [381],
  [407, 378, 410, 388, 408, 382, 400],
  [475],
  [489],
  [497],
  [405],
  [871, 856, 498, 858, 502, 872, 854, 492],
  [861, 870, 390, 382, 414, 400, 416, 412, 854, 856, 858, 418, 872],
  [850, 870, 390, 382, 414, 400, 416, 412, 854, 856, 858, 418, 872],
  [857]
]

def rowsAtPart46 : Array (List ℕ) := #[
  [419],
  [417, 378, 388, 410, 408, 382, 400],
  [378, 410, 388, 408, 382, 400, 870, 850, 390, 854, 858, 412, 872],
  [379, 412, 382, 400, 850, 390, 854, 858, 870, 872],
  [412, 388, 382, 400, 850, 390, 854, 858, 872, 870, 408],
  [388, 408, 382, 400, 850, 390, 854, 858, 872, 870],
  [389, 390, 382, 400, 850, 870, 854, 858, 872],
  [390, 854, 382, 400, 850, 870, 858, 872],
  [391],
  [347],
  [139],
  [315],
  [235, 462, 476, 494, 478],
  [243, 478, 494, 476, 462],
  [214, 232, 462, 478, 476, 494],
  [232, 462, 478, 494, 476],
  [233],
  [851, 492, 498, 502],
  [383, 844, 476, 478, 492, 502, 498, 858, 862, 872],
  [844, 854, 476, 478, 492, 502, 858, 872, 498]
]

def rowsAtPart47 : Array (List ℕ) := #[
  [167],
  [141, 870, 860, 872, 854, 842, 850, 862, 868],
  [153],
  [159, 146, 872, 154, 148, 854, 850, 844, 870, 128],
  [151],
  [479, 154, 136, 146, 164, 872, 128, 156, 862, 160, 854, 162, 844],
  [156, 126, 146, 164, 872, 854, 844, 148, 850, 140, 158, 136],
  [477, 858, 872, 860, 862, 854, 844],
  [871],
  [157, 164, 872, 146, 854, 850, 844],
  [161, 148, 164, 872, 854, 844, 850, 140, 146, 158],
  [129],
  [127, 850, 872, 146, 164, 148, 160, 844, 854],
  [850, 158, 872, 146, 164, 148, 160, 844, 156, 136, 854],
  [851],
  [159, 872, 854, 844],
  [160, 164, 872, 146, 854, 148, 844],
  [164, 148, 844, 872, 854, 146],
  [148, 146, 844, 872, 854],
  [860, 862, 872, 160, 164, 162, 854, 844]
]

def rowsAtPart48 : Array (List ℕ) := #[
  [503],
  [463, 476, 478, 854, 844, 872, 146, 164],
  [476, 478, 854, 844, 872, 146, 164],
  [863],
  [146, 164, 872, 854, 844],
  [373, 492, 872, 858, 462, 468, 494, 842, 848, 480, 868],
  [337],
  [371, 468, 858, 492, 462, 494, 842, 848, 480, 868, 872],
  [369],
  [469],
  [349, 848, 858, 462, 494, 492, 364, 872, 480, 868, 842],
  [861, 372, 858, 462, 494, 492, 364, 480, 872, 370],
  [372, 370, 858, 462, 494, 492, 364, 480, 872],
  [849],
  [845, 480, 462, 494, 492, 364, 858, 872],
  [480, 492, 462, 494, 858, 364, 872],
  [481],
  [493],
  [365],
  [164, 872, 860, 854, 844]
]

def rowsAtPart49 : Array (List ℕ) := #[
  [872, 494, 462],
  [165],
  [635, 688, 844, 858, 860, 682, 692, 678, 702, 696, 690, 854, 864],
  [634, 842, 854, 858, 860, 864, 866, 868],
  [703],
  [867],
  [688, 462, 684],
  [335],
  [684, 462],
  [873, 682, 688, 692, 678, 696, 690],
  [858, 860, 634, 872],
  [860, 872, 634],
  [462, 476],
  [685, 873],
  [688, 873],
  [873],
  [147, 845],
  [163],
  [854, 146],
  [855]
]

def rowsAtPart50 : Array (List ℕ) := #[
  [463],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 500 then (if i < 240 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])))) else (if i < 360 then (if i < 300 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD [])) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))) else (if i < 420 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD [])) else (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []))))) else (if i < 760 then (if i < 620 then (if i < 560 then (if i < 520 then rowsAtPart25[i-500]?.getD [] else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])) else (if i < 580 then rowsAtPart28[i-560]?.getD [] else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD []))) else (if i < 680 then (if i < 640 then rowsAtPart31[i-620]?.getD [] else (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD [])) else (if i < 720 then (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD []) else (if i < 740 then rowsAtPart36[i-720]?.getD [] else rowsAtPart37[i-740]?.getD [])))) else (if i < 880 then (if i < 820 then (if i < 780 then rowsAtPart38[i-760]?.getD [] else (if i < 800 then rowsAtPart39[i-780]?.getD [] else rowsAtPart40[i-800]?.getD [])) else (if i < 840 then rowsAtPart41[i-820]?.getD [] else (if i < 860 then rowsAtPart42[i-840]?.getD [] else rowsAtPart43[i-860]?.getD []))) else (if i < 940 then (if i < 900 then rowsAtPart44[i-880]?.getD [] else (if i < 920 then rowsAtPart45[i-900]?.getD [] else rowsAtPart46[i-920]?.getD [])) else (if i < 980 then (if i < 960 then rowsAtPart47[i-940]?.getD [] else rowsAtPart48[i-960]?.getD []) else (if i < 1000 then rowsAtPart49[i-980]?.getD [] else rowsAtPart50[i-1000]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 1, 2),
  (1, 0, 1, 4),
  (1, 0, 1, 6),
  (1, 0, 1, 8),
  (1, 0, 1, 9),
  (1, 0, 1, 12),
  (1, 0, 1, 13),
  (1, 0, 1, 17),
  (1, 0, 1, 18),
  (1, 0, 2, 5),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 14),
  (1, 0, 2, 15),
  (1, 0, 2, 16),
  (1, 0, 2, 20),
  (1, 0, 4, 5),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 14)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 4, 15),
  (1, 0, 4, 16),
  (1, 0, 4, 20),
  (1, 0, 5, 6),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 12),
  (1, 0, 5, 13),
  (1, 0, 5, 17),
  (1, 0, 5, 18),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 6, 14),
  (1, 0, 6, 15),
  (1, 0, 6, 16),
  (1, 0, 6, 19),
  (1, 0, 6, 20),
  (1, 0, 8, 9),
  (1, 0, 8, 10)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 8, 14),
  (1, 0, 8, 15),
  (1, 0, 8, 16),
  (1, 0, 8, 20),
  (1, 0, 9, 10),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 9, 14),
  (1, 0, 9, 15),
  (1, 0, 9, 17),
  (1, 0, 9, 18),
  (1, 0, 9, 20),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 10, 17),
  (1, 0, 10, 18),
  (1, 0, 12, 14),
  (1, 0, 12, 15),
  (1, 0, 12, 16),
  (1, 0, 12, 20)
]

def keysAtPart3 : Array (Key) := #[
  (1, 0, 13, 14),
  (1, 0, 13, 15),
  (1, 0, 13, 16),
  (1, 0, 13, 20),
  (1, 0, 14, 17),
  (1, 0, 14, 18),
  (1, 0, 15, 17),
  (1, 0, 15, 18),
  (1, 0, 16, 17),
  (1, 0, 16, 18),
  (1, 0, 17, 20),
  (1, 0, 18, 20),
  (1, 3, 0, 1),
  (1, 3, 0, 2),
  (1, 3, 0, 6),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 14),
  (1, 3, 0, 17),
  (1, 3, 0, 18)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 0, 19),
  (1, 3, 0, 20),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 6),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 10),
  (1, 3, 1, 11),
  (1, 3, 1, 12),
  (1, 3, 1, 13),
  (1, 3, 1, 15),
  (1, 3, 1, 16),
  (1, 3, 1, 19),
  (1, 3, 1, 20),
  (1, 3, 2, 5),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 10),
  (1, 3, 2, 11)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 2, 14),
  (1, 3, 2, 15),
  (1, 3, 2, 16),
  (1, 3, 5, 6),
  (1, 3, 5, 11),
  (1, 3, 5, 12),
  (1, 3, 5, 13),
  (1, 3, 5, 14),
  (1, 3, 5, 17),
  (1, 3, 5, 18),
  (1, 3, 5, 19),
  (1, 3, 5, 20),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 10),
  (1, 3, 6, 11),
  (1, 3, 6, 14),
  (1, 3, 6, 15),
  (1, 3, 6, 16),
  (1, 3, 7, 12)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 7, 17),
  (1, 3, 7, 18),
  (1, 3, 7, 19),
  (1, 3, 7, 20),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 8, 14),
  (1, 3, 8, 17),
  (1, 3, 8, 18),
  (1, 3, 8, 19),
  (1, 3, 8, 20),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 10, 16),
  (1, 3, 10, 17),
  (1, 3, 10, 18),
  (1, 3, 10, 19),
  (1, 3, 10, 20)
]

def keysAtPart7 : Array (Key) := #[
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 3, 11, 14),
  (1, 3, 11, 15),
  (1, 3, 11, 16),
  (1, 3, 11, 17),
  (1, 3, 11, 18),
  (1, 3, 11, 19),
  (1, 3, 11, 20),
  (1, 3, 12, 14),
  (1, 3, 12, 15),
  (1, 3, 12, 16),
  (1, 3, 13, 14),
  (1, 3, 13, 15),
  (1, 3, 13, 16),
  (1, 3, 14, 15),
  (1, 3, 14, 16),
  (1, 3, 14, 17),
  (1, 3, 14, 18),
  (1, 3, 14, 19)
]

def keysAtPart8 : Array (Key) := #[
  (1, 3, 14, 20),
  (1, 3, 15, 17),
  (1, 3, 15, 18),
  (1, 3, 15, 19),
  (1, 3, 15, 20),
  (1, 3, 16, 17),
  (1, 3, 16, 18),
  (1, 3, 16, 19),
  (1, 3, 16, 20),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 9),
  (1, 4, 0, 10),
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 0, 17),
  (1, 4, 0, 18),
  (1, 4, 1, 2),
  (1, 4, 1, 7)
]

def keysAtPart9 : Array (Key) := #[
  (1, 4, 1, 8),
  (1, 4, 1, 10),
  (1, 4, 1, 15),
  (1, 4, 1, 16),
  (1, 4, 1, 19),
  (1, 4, 1, 20),
  (1, 4, 2, 13),
  (1, 4, 2, 20),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 15),
  (1, 4, 3, 16),
  (1, 4, 3, 19),
  (1, 4, 3, 20),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 15),
  (1, 4, 6, 16),
  (1, 4, 6, 19),
  (1, 4, 6, 20)
]

def keysAtPart10 : Array (Key) := #[
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 7, 17),
  (1, 4, 7, 18),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 13),
  (1, 4, 8, 14),
  (1, 4, 8, 17),
  (1, 4, 8, 18),
  (1, 4, 9, 15),
  (1, 4, 9, 16),
  (1, 4, 9, 19),
  (1, 4, 9, 20),
  (1, 4, 10, 13),
  (1, 4, 10, 14),
  (1, 4, 10, 15),
  (1, 4, 10, 16)
]

def keysAtPart11 : Array (Key) := #[
  (1, 4, 10, 19),
  (1, 4, 10, 20),
  (1, 4, 13, 15),
  (1, 4, 13, 16),
  (1, 4, 13, 19),
  (1, 4, 13, 20),
  (1, 4, 14, 15),
  (1, 4, 14, 16),
  (1, 4, 14, 19),
  (1, 4, 14, 20),
  (1, 4, 15, 17),
  (1, 4, 15, 18),
  (1, 4, 16, 17),
  (1, 4, 16, 18),
  (1, 4, 17, 19),
  (1, 4, 17, 20),
  (1, 4, 18, 19),
  (1, 4, 18, 20),
  (1, 5, 0, 3),
  (1, 5, 0, 9)
]

def keysAtPart12 : Array (Key) := #[
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 17),
  (1, 5, 0, 18),
  (1, 5, 0, 20),
  (1, 5, 1, 2),
  (1, 5, 1, 8),
  (1, 5, 2, 3),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 2, 16),
  (1, 5, 2, 17),
  (1, 5, 2, 18),
  (1, 5, 2, 20),
  (1, 5, 3, 4),
  (1, 5, 3, 7)
]

def keysAtPart13 : Array (Key) := #[
  (1, 5, 3, 8),
  (1, 5, 3, 11),
  (1, 5, 3, 12),
  (1, 5, 3, 13),
  (1, 5, 3, 16),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 17),
  (1, 5, 4, 18),
  (1, 5, 4, 20),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 7, 17),
  (1, 5, 7, 18),
  (1, 5, 7, 20),
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 11)
]

def keysAtPart14 : Array (Key) := #[
  (1, 5, 8, 14),
  (1, 5, 8, 17),
  (1, 5, 8, 18),
  (1, 5, 8, 20),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 16),
  (1, 5, 10, 11),
  (1, 5, 10, 12),
  (1, 5, 10, 13),
  (1, 5, 10, 16),
  (1, 5, 11, 12),
  (1, 5, 11, 13),
  (1, 5, 11, 16),
  (1, 5, 11, 17),
  (1, 5, 11, 18),
  (1, 5, 11, 19),
  (1, 5, 11, 20),
  (1, 5, 12, 17)
]

def keysAtPart15 : Array (Key) := #[
  (1, 5, 12, 18),
  (1, 5, 12, 20),
  (1, 5, 13, 17),
  (1, 5, 13, 18),
  (1, 5, 13, 20),
  (1, 5, 16, 17),
  (1, 5, 16, 18),
  (1, 5, 16, 20),
  (1, 7, 1, 2),
  (1, 7, 1, 4),
  (1, 7, 1, 5),
  (1, 7, 1, 6),
  (1, 7, 1, 12),
  (1, 7, 1, 13),
  (1, 7, 1, 15),
  (1, 7, 1, 16),
  (1, 7, 1, 17),
  (1, 7, 1, 18),
  (1, 7, 2, 9),
  (1, 7, 2, 10)
]

def keysAtPart16 : Array (Key) := #[
  (1, 7, 2, 14),
  (1, 7, 4, 5),
  (1, 7, 4, 9),
  (1, 7, 4, 10),
  (1, 7, 4, 14),
  (1, 7, 4, 15),
  (1, 7, 4, 16),
  (1, 7, 4, 20),
  (1, 7, 5, 6),
  (1, 7, 5, 10),
  (1, 7, 5, 11),
  (1, 7, 5, 12),
  (1, 7, 5, 13),
  (1, 7, 5, 14),
  (1, 7, 5, 17),
  (1, 7, 5, 18),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 6, 14),
  (1, 7, 6, 15)
]

def keysAtPart17 : Array (Key) := #[
  (1, 7, 6, 16),
  (1, 7, 6, 20),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 9, 17),
  (1, 7, 9, 18),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 10, 15),
  (1, 7, 10, 16),
  (1, 7, 10, 17),
  (1, 7, 10, 18),
  (1, 7, 11, 15),
  (1, 7, 11, 16),
  (1, 7, 11, 18),
  (1, 7, 11, 19),
  (1, 7, 11, 20),
  (1, 7, 12, 14),
  (1, 7, 12, 15),
  (1, 7, 12, 16)
]

def keysAtPart18 : Array (Key) := #[
  (1, 7, 12, 20),
  (1, 7, 13, 14),
  (1, 7, 13, 15),
  (1, 7, 13, 16),
  (1, 7, 13, 20),
  (1, 7, 14, 15),
  (1, 7, 14, 16),
  (1, 7, 14, 17),
  (1, 7, 14, 18),
  (1, 7, 15, 17),
  (1, 7, 15, 18),
  (1, 7, 16, 17),
  (1, 7, 16, 18),
  (1, 7, 17, 20),
  (1, 7, 18, 20),
  (1, 8, 0, 1),
  (1, 8, 0, 6),
  (1, 8, 0, 10),
  (1, 8, 0, 11),
  (1, 8, 0, 13)
]

def keysAtPart19 : Array (Key) := #[
  (1, 8, 0, 14),
  (1, 8, 0, 15),
  (1, 8, 0, 17),
  (1, 8, 0, 18),
  (1, 8, 1, 2),
  (1, 8, 1, 6),
  (1, 8, 1, 11),
  (1, 8, 1, 12),
  (1, 8, 1, 13),
  (1, 8, 1, 17),
  (1, 8, 1, 18),
  (1, 8, 1, 20),
  (1, 8, 2, 5),
  (1, 8, 2, 9),
  (1, 8, 2, 10),
  (1, 8, 2, 11),
  (1, 8, 2, 12),
  (1, 8, 2, 14),
  (1, 8, 2, 15),
  (1, 8, 2, 16)
]

def keysAtPart20 : Array (Key) := #[
  (1, 8, 5, 6),
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 5, 13),
  (1, 8, 5, 14),
  (1, 8, 5, 17),
  (1, 8, 5, 18),
  (1, 8, 5, 20),
  (1, 8, 6, 9),
  (1, 8, 6, 10),
  (1, 8, 6, 11),
  (1, 8, 6, 12),
  (1, 8, 6, 13),
  (1, 8, 6, 14),
  (1, 8, 6, 15),
  (1, 8, 6, 16),
  (1, 8, 6, 20),
  (1, 8, 9, 11),
  (1, 8, 9, 12),
  (1, 8, 9, 13)
]

def keysAtPart21 : Array (Key) := #[
  (1, 8, 9, 17),
  (1, 8, 9, 18),
  (1, 8, 10, 12),
  (1, 8, 10, 13),
  (1, 8, 10, 16),
  (1, 8, 10, 17),
  (1, 8, 10, 18),
  (1, 8, 10, 20),
  (1, 8, 11, 12),
  (1, 8, 11, 13),
  (1, 8, 11, 14),
  (1, 8, 11, 16),
  (1, 8, 11, 17),
  (1, 8, 11, 18),
  (1, 8, 11, 20),
  (1, 8, 12, 13),
  (1, 8, 12, 14),
  (1, 8, 12, 17),
  (1, 8, 12, 18),
  (1, 8, 12, 20)
]

def keysAtPart22 : Array (Key) := #[
  (1, 8, 13, 14),
  (1, 8, 13, 15),
  (1, 8, 13, 16),
  (1, 8, 13, 17),
  (1, 8, 13, 18),
  (1, 8, 13, 20),
  (1, 8, 14, 16),
  (1, 8, 14, 17),
  (1, 8, 14, 18),
  (1, 8, 14, 20),
  (1, 8, 15, 17),
  (1, 8, 15, 18),
  (1, 8, 15, 20),
  (1, 8, 16, 17),
  (1, 8, 16, 18),
  (1, 8, 17, 20),
  (1, 8, 18, 20),
  (1, 9, 0, 1),
  (1, 9, 0, 2),
  (1, 9, 0, 6)
]

def keysAtPart23 : Array (Key) := #[
  (1, 9, 0, 12),
  (1, 9, 0, 13),
  (1, 9, 0, 17),
  (1, 9, 0, 18),
  (1, 9, 0, 19),
  (1, 9, 0, 20),
  (1, 9, 1, 2),
  (1, 9, 1, 5),
  (1, 9, 1, 7),
  (1, 9, 1, 8),
  (1, 9, 1, 11),
  (1, 9, 1, 15),
  (1, 9, 1, 16),
  (1, 9, 2, 5),
  (1, 9, 2, 6),
  (1, 9, 2, 7),
  (1, 9, 2, 8),
  (1, 9, 2, 11),
  (1, 9, 2, 12),
  (1, 9, 2, 13)
]

def keysAtPart24 : Array (Key) := #[
  (1, 9, 2, 14),
  (1, 9, 2, 15),
  (1, 9, 2, 16),
  (1, 9, 2, 19),
  (1, 9, 2, 20),
  (1, 9, 5, 6),
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 5, 17),
  (1, 9, 5, 18),
  (1, 9, 5, 19),
  (1, 9, 5, 20),
  (1, 9, 6, 7),
  (1, 9, 6, 8),
  (1, 9, 6, 11),
  (1, 9, 6, 15),
  (1, 9, 6, 16),
  (1, 9, 7, 11),
  (1, 9, 7, 12)
]

def keysAtPart25 : Array (Key) := #[
  (1, 9, 7, 13),
  (1, 9, 7, 14),
  (1, 9, 7, 17),
  (1, 9, 7, 18),
  (1, 9, 7, 19),
  (1, 9, 7, 20),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 8, 17),
  (1, 9, 8, 18),
  (1, 9, 8, 19),
  (1, 9, 8, 20),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 11, 15),
  (1, 9, 11, 17),
  (1, 9, 11, 18)
]

def keysAtPart26 : Array (Key) := #[
  (1, 9, 11, 19),
  (1, 9, 11, 20),
  (1, 9, 12, 15),
  (1, 9, 12, 16),
  (1, 9, 13, 15),
  (1, 9, 13, 16),
  (1, 9, 15, 17),
  (1, 9, 15, 18),
  (1, 9, 15, 19),
  (1, 9, 15, 20),
  (1, 9, 16, 17),
  (1, 9, 16, 18),
  (1, 9, 16, 19),
  (1, 9, 16, 20),
  (1, 11, 0, 1),
  (1, 11, 0, 3),
  (1, 11, 0, 6),
  (1, 11, 0, 7),
  (1, 11, 0, 8),
  (1, 11, 0, 9)
]

def keysAtPart27 : Array (Key) := #[
  (1, 11, 0, 10),
  (1, 11, 0, 12),
  (1, 11, 0, 13),
  (1, 11, 0, 14),
  (1, 11, 0, 15),
  (1, 11, 0, 17),
  (1, 11, 0, 18),
  (1, 11, 0, 19),
  (1, 11, 0, 20),
  (1, 11, 1, 2),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 12),
  (1, 11, 1, 15),
  (1, 11, 1, 16),
  (1, 11, 2, 6),
  (1, 11, 2, 10),
  (1, 11, 2, 13),
  (1, 11, 2, 14),
  (1, 11, 2, 15)
]

def keysAtPart28 : Array (Key) := #[
  (1, 11, 2, 16),
  (1, 11, 2, 17),
  (1, 11, 2, 19),
  (1, 11, 3, 7),
  (1, 11, 3, 8),
  (1, 11, 3, 16),
  (1, 11, 6, 7),
  (1, 11, 6, 8),
  (1, 11, 6, 15),
  (1, 11, 6, 16),
  (1, 11, 7, 9),
  (1, 11, 7, 10),
  (1, 11, 7, 12),
  (1, 11, 7, 13),
  (1, 11, 7, 14),
  (1, 11, 7, 15),
  (1, 11, 7, 16),
  (1, 11, 7, 17),
  (1, 11, 7, 18),
  (1, 11, 7, 19)
]

def keysAtPart29 : Array (Key) := #[
  (1, 11, 7, 20),
  (1, 11, 8, 9),
  (1, 11, 8, 10),
  (1, 11, 8, 12),
  (1, 11, 8, 13),
  (1, 11, 8, 14),
  (1, 11, 8, 15),
  (1, 11, 8, 16),
  (1, 11, 8, 17),
  (1, 11, 8, 18),
  (1, 11, 8, 19),
  (1, 11, 8, 20),
  (1, 11, 9, 16),
  (1, 11, 10, 15),
  (1, 11, 10, 16),
  (1, 11, 12, 14),
  (1, 11, 12, 15),
  (1, 11, 12, 16),
  (1, 11, 13, 15),
  (1, 11, 13, 16)
]

def keysAtPart30 : Array (Key) := #[
  (1, 11, 14, 15),
  (1, 11, 14, 16),
  (1, 11, 15, 16),
  (1, 11, 15, 17),
  (1, 11, 15, 19),
  (1, 11, 16, 17),
  (1, 11, 16, 18),
  (1, 11, 16, 19),
  (1, 11, 16, 20),
  (1, 15, 0, 3),
  (1, 15, 0, 9),
  (1, 15, 0, 10),
  (1, 15, 0, 11),
  (1, 15, 0, 17),
  (1, 15, 0, 18),
  (1, 15, 0, 19),
  (1, 15, 0, 20),
  (1, 15, 1, 2),
  (1, 15, 2, 3),
  (1, 15, 2, 9)
]

def keysAtPart31 : Array (Key) := #[
  (1, 15, 2, 10),
  (1, 15, 2, 11),
  (1, 15, 2, 13),
  (1, 15, 2, 14),
  (1, 15, 2, 17),
  (1, 15, 2, 18),
  (1, 15, 2, 19),
  (1, 15, 2, 20),
  (1, 15, 3, 4),
  (1, 15, 3, 7),
  (1, 15, 3, 8),
  (1, 15, 3, 11),
  (1, 15, 3, 12),
  (1, 15, 3, 13),
  (1, 15, 4, 9),
  (1, 15, 4, 10),
  (1, 15, 4, 17),
  (1, 15, 4, 18),
  (1, 15, 4, 19),
  (1, 15, 4, 20)
]

def keysAtPart32 : Array (Key) := #[
  (1, 15, 7, 9),
  (1, 15, 7, 10),
  (1, 15, 7, 11),
  (1, 15, 7, 17),
  (1, 15, 7, 18),
  (1, 15, 7, 19),
  (1, 15, 7, 20),
  (1, 15, 8, 9),
  (1, 15, 8, 10),
  (1, 15, 8, 11),
  (1, 15, 8, 17),
  (1, 15, 8, 18),
  (1, 15, 8, 19),
  (1, 15, 8, 20),
  (1, 15, 9, 12),
  (1, 15, 9, 13),
  (1, 15, 10, 11),
  (1, 15, 10, 12),
  (1, 15, 10, 13),
  (1, 15, 11, 12)
]

def keysAtPart33 : Array (Key) := #[
  (1, 15, 11, 13),
  (1, 15, 11, 17),
  (1, 15, 11, 18),
  (1, 15, 11, 19),
  (1, 15, 11, 20),
  (1, 15, 12, 17),
  (1, 15, 12, 18),
  (1, 15, 12, 19),
  (1, 15, 12, 20),
  (1, 15, 13, 17),
  (1, 15, 13, 18),
  (1, 15, 13, 19),
  (1, 15, 13, 20),
  (1, 16, 3, 6),
  (1, 16, 3, 11),
  (1, 16, 3, 13),
  (1, 16, 4, 6),
  (1, 16, 4, 7),
  (1, 16, 4, 8),
  (1, 16, 4, 11)
]

def keysAtPart34 : Array (Key) := #[
  (1, 16, 4, 13),
  (1, 16, 4, 17),
  (1, 16, 4, 18),
  (1, 16, 4, 19),
  (1, 16, 5, 6),
  (1, 16, 5, 13),
  (1, 16, 6, 7),
  (1, 16, 6, 8),
  (1, 16, 6, 9),
  (1, 16, 6, 10),
  (1, 16, 6, 11),
  (1, 16, 6, 12),
  (1, 16, 6, 15),
  (1, 16, 6, 17),
  (1, 16, 7, 8),
  (1, 16, 7, 11),
  (1, 16, 7, 12),
  (1, 16, 7, 13),
  (1, 16, 7, 17),
  (1, 16, 7, 18)
]

def keysAtPart35 : Array (Key) := #[
  (1, 16, 7, 19),
  (1, 16, 8, 11),
  (1, 16, 8, 12),
  (1, 16, 8, 13),
  (1, 16, 8, 15),
  (1, 16, 8, 17),
  (1, 16, 8, 18),
  (1, 16, 8, 19),
  (1, 16, 9, 13),
  (1, 16, 10, 13),
  (1, 16, 11, 12),
  (1, 16, 11, 13),
  (1, 16, 11, 14),
  (1, 16, 11, 17),
  (1, 16, 11, 18),
  (1, 16, 11, 19),
  (1, 16, 11, 20),
  (1, 16, 12, 13),
  (1, 16, 12, 17),
  (1, 16, 12, 18)
]

def keysAtPart36 : Array (Key) := #[
  (1, 16, 12, 19),
  (1, 16, 13, 15),
  (1, 16, 13, 17),
  (1, 16, 13, 18),
  (1, 16, 13, 19),
  (1, 16, 13, 20),
  (1, 16, 17, 19),
  (1, 20, 1, 2),
  (1, 20, 1, 9),
  (1, 20, 1, 10),
  (1, 20, 1, 16),
  (1, 20, 2, 4),
  (1, 20, 2, 5),
  (1, 20, 2, 7),
  (1, 20, 2, 8),
  (1, 20, 2, 9),
  (1, 20, 2, 10),
  (1, 20, 2, 11),
  (1, 20, 2, 12),
  (1, 20, 2, 13)
]

def keysAtPart37 : Array (Key) := #[
  (1, 20, 2, 14),
  (1, 20, 2, 15),
  (1, 20, 2, 16),
  (1, 20, 4, 7),
  (1, 20, 4, 9),
  (1, 20, 4, 10),
  (1, 20, 4, 16),
  (1, 20, 5, 7),
  (1, 20, 5, 8),
  (1, 20, 5, 9),
  (1, 20, 5, 10),
  (1, 20, 5, 11),
  (1, 20, 5, 16),
  (1, 20, 7, 8),
  (1, 20, 7, 9),
  (1, 20, 7, 10),
  (1, 20, 7, 11),
  (1, 20, 7, 13),
  (1, 20, 7, 15),
  (1, 20, 7, 16)
]

def keysAtPart38 : Array (Key) := #[
  (1, 20, 8, 9),
  (1, 20, 8, 10),
  (1, 20, 8, 15),
  (1, 20, 8, 16),
  (1, 20, 9, 10),
  (1, 20, 9, 11),
  (1, 20, 9, 13),
  (1, 20, 9, 14),
  (1, 20, 9, 15),
  (1, 20, 9, 16),
  (1, 20, 10, 11),
  (1, 20, 10, 13),
  (1, 20, 10, 14),
  (1, 20, 10, 15),
  (1, 20, 10, 16),
  (1, 20, 11, 15),
  (1, 20, 11, 16),
  (1, 20, 12, 16),
  (1, 20, 13, 16),
  (1, 20, 14, 16)
]

def keysAtPart39 : Array (Key) := #[
  (1, 20, 15, 16),
  (2, 1690659, 0, 0),
  (2, 101922, 0, 0),
  (2, 458362, 0, 0),
  (2, 425818, 0, 0),
  (2, 1671587, 0, 0),
  (2, 1997138, 0, 0),
  (2, 423530, 0, 0),
  (2, 118707, 0, 0),
  (2, 1691299, 0, 0),
  (2, 2016810, 0, 0),
  (2, 1984042, 0, 0),
  (2, 20002, 0, 0),
  (2, 1689507, 0, 0),
  (2, 1691171, 0, 0),
  (2, 1470042, 0, 0),
  (2, 1471066, 0, 0),
  (2, 1700259, 0, 0),
  (2, 1684899, 0, 0),
  (2, 1951274, 0, 0)
]

def keysAtPart40 : Array (Key) := #[
  (2, 1951530, 0, 0),
  (2, 1164970, 0, 0),
  (2, 1558058, 0, 0),
  (2, 1564218, 0, 0),
  (2, 1101370, 0, 0),
  (2, 2088890, 0, 0),
  (2, 2027634, 0, 0),
  (2, 421962, 0, 0),
  (2, 1695155, 0, 0),
  (2, 1995338, 0, 0),
  (2, 61875, 0, 0),
  (2, 1994314, 0, 0),
  (2, 65467, 0, 0),
  (2, 1997266, 0, 0),
  (2, 118187, 0, 0),
  (2, 618931, 0, 0),
  (2, 1506890, 0, 0),
  (2, 115627, 0, 0),
  (2, 1179194, 0, 0),
  (2, 2059850, 0, 0)
]

def keysAtPart41 : Array (Key) := #[
  (2, 1998418, 0, 0),
  (2, 127026, 0, 0),
  (2, 2056258, 0, 0),
  (2, 1167146, 0, 0),
  (2, 115123, 0, 0),
  (2, 2029170, 0, 0),
  (2, 115259, 0, 0),
  (2, 2029042, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 420 then (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 360 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0))) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)))))) else (if i < 620 then (if i < 520 then (if i < 460 then (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)) else (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0)))) else (if i < 560 then (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0)) else (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else keysAtPart30[i-600]?.getD (3,0,0,0))))) else (if i < 720 then (if i < 660 then (if i < 640 then keysAtPart31[i-620]?.getD (3,0,0,0) else keysAtPart32[i-640]?.getD (3,0,0,0)) else (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else (if i < 700 then keysAtPart34[i-680]?.getD (3,0,0,0) else keysAtPart35[i-700]?.getD (3,0,0,0)))) else (if i < 780 then (if i < 740 then keysAtPart36[i-720]?.getD (3,0,0,0) else (if i < 760 then keysAtPart37[i-740]?.getD (3,0,0,0) else keysAtPart38[i-760]?.getD (3,0,0,0))) else (if i < 800 then keysAtPart39[i-780]?.getD (3,0,0,0) else (if i < 820 then keysAtPart40[i-800]?.getD (3,0,0,0) else keysAtPart41[i-820]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(541, 463), (552, 465), (572, 477), (583, 479), (595, 491), (596, 493), (597, 495), (824, 0)],
  [(183, 171), (191, 175), (197, 181), (213, 187), (219, 189), (223, 195), (227, 197), (232, 203), (233, 205), (787, 0)],
  [(681, 681), (693, 685), (698, 687), (705, 689), (713, 695), (718, 697), (722, 699), (726, 711), (802, 0)],
  [(830, 707), (390, 339), (421, 355), (426, 357), (433, 359), (444, 363), (448, 365), (454, 369), (456, 377), (818, 0)],
  [(399, 341), (415, 349), (453, 371), (785, 0)],
  [(393, 341), (408, 349), (417, 359), (418, 361), (419, 363), (420, 371), (421, 373), (793, 0)],
  [(833, 355), (793, 340), (384, 339), (392, 347), (394, 357), (397, 365), (398, 367), (783, 0)],
  [(179, 171), (188, 175), (194, 181), (200, 187), (201, 189), (202, 195), (203, 197), (204, 203), (205, 205), (787, 0)],
  [(829, 201), (833, 355), (835, 183), (834, 360), (387, 339), (396, 341), (422, 357), (436, 365), (439, 377), (797, 208), (795, 172), (187, 0)],
  [(169, 171), (170, 175), (171, 181), (172, 187), (173, 189), (174, 195), (175, 197), (176, 203), (177, 205), (787, 0)],
  [(184, 171), (192, 175), (198, 181), (214, 187), (220, 189), (224, 195), (228, 197), (234, 203), (236, 205), (787, 0)],
  [(837, 169), (838, 207), (181, 171), (207, 185), (216, 195), (217, 197), (218, 199), (836, 0)],
  [(180, 171), (189, 175), (195, 181), (206, 187), (207, 189), (208, 195), (209, 197), (210, 203), (211, 205), (787, 0)],
  [(182, 171), (190, 175), (196, 181), (212, 187), (218, 189), (222, 195), (226, 197), (230, 203), (231, 205), (787, 0)],
  [(830, 707), (833, 355), (818, 708), (682, 681), (714, 695), (719, 697), (723, 699), (799, 0)],
  [(830, 707), (842, 710), (683, 681), (715, 695), (720, 697), (724, 699), (799, 0)],
  [(318, 299), (322, 303), (336, 307), (342, 319), (343, 321), (344, 329), (345, 331), (789, 0)],
  [(185, 171), (193, 175), (199, 181), (215, 187), (221, 189), (225, 195), (229, 197), (235, 203), (237, 205), (787, 0)],
  [(833, 355), (391, 339), (407, 347), (416, 349), (427, 357), (434, 359), (439, 361), (445, 363), (449, 365), (452, 367), (455, 371), (456, 373), (783, 0)],
  [(734, 857), (736, 861), (737, 863), (740, 869), (741, 871), (742, 873), (814, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(0, 5), (1, 9), (2, 13), (3, 17), (4, 19), (5, 25), (6, 27), (7, 35), (8, 37), (781, 0)],
  [(830, 707), (848, 3), (677, 681), (686, 685), (694, 689), (695, 695), (696, 697), (697, 699), (699, 709), (700, 711), (801, 0)],
  [(833, 355), (846, 377), (834, 358), (386, 339), (430, 365), (796, 0)],
  [(406, 347), (438, 361), (451, 367), (831, 0)],
  [(11, 5), (18, 9), (31, 13), (39, 17), (44, 19), (52, 25), (53, 27), (54, 35), (55, 37), (781, 0)],
  [(852, 21), (28, 11), (49, 19), (64, 29), (66, 31), (68, 33), (70, 41), (849, 0)],
  [(12, 5), (19, 9), (33, 13), (40, 17), (47, 19), (56, 25), (60, 27), (64, 35), (65, 37), (781, 0)],
  [(848, 3), (852, 21), (854, 29), (781, 12), (23, 11), (32, 23), (34, 31), (35, 33), (36, 39), (37, 41), (805, 0)],
  [(852, 21), (854, 29), (24, 11), (38, 19), (41, 31), (42, 33), (43, 41), (849, 0)],
  [(15, 5), (22, 9), (37, 13), (43, 17), (51, 19), (59, 25), (63, 27), (70, 35), (71, 37), (781, 0)],
  [(852, 21), (854, 29), (27, 11), (46, 19), (61, 31), (62, 33), (63, 41), (849, 0)],
  [(13, 5), (20, 9), (34, 13), (41, 17), (48, 19), (57, 25), (61, 27), (66, 35), (67, 37), (781, 0)],
  [(852, 21), (854, 29), (29, 11), (50, 19), (67, 31), (69, 33), (71, 41), (849, 0)],
  [(9, 5), (16, 9), (23, 13), (24, 17), (25, 19), (26, 25), (27, 27), (28, 35), (29, 37), (781, 0)],
  [(830, 707), (848, 3), (852, 21), (854, 29), (677, 681), (686, 685), (694, 689), (695, 695), (696, 697), (697, 699), (699, 709), (700, 711), (853, 35), (856, 17), (858, 27), (860, 37), (857, 41), (859, 31), (861, 11), (801, 32), (14, 5), (21, 9), (58, 25), (855, 0)],
  [(834, 358), (850, 340), (395, 0)],
  [(238, 211), (247, 215), (258, 219), (259, 225), (260, 227), (261, 233), (262, 235), (263, 237), (264, 243), (791, 0)],
  [(828, 487), (547, 463), (562, 467), (579, 477), (590, 479), (604, 493), (607, 495), (811, 0)],
  [(240, 211), (249, 215), (266, 219), (272, 225), (278, 227), (288, 233), (289, 235), (290, 237), (291, 243), (791, 0)],
  [(864, 217), (865, 501), (866, 231), (816, 466), (549, 465), (559, 493), (824, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(833, 355), (846, 377), (388, 339), (403, 347), (423, 357), (429, 359), (435, 361), (440, 365), (441, 367), (442, 369), (443, 371), (444, 373), (803, 0)],
  [(846, 377), (385, 339), (400, 347), (409, 357), (410, 359), (411, 361), (412, 363), (413, 365), (414, 367), (415, 369), (843, 0)],
  [(846, 377), (869, 349), (863, 370), (389, 339), (405, 347), (425, 357), (432, 359), (447, 365), (450, 367), (453, 369), (843, 0)],
  [(829, 201), (833, 355), (835, 183), (837, 169), (838, 207), (840, 185), (841, 199), (845, 209), (846, 377), (387, 339), (396, 341), (411, 349), (422, 357), (428, 359), (435, 363), (436, 365), (437, 371), (438, 373), (795, 172), (839, 189), (178, 171), (186, 195), (798, 0)],
  [(830, 707), (844, 313), (800, 332), (823, 316), (355, 0)],
  [(844, 313), (315, 297), (326, 303), (340, 307), (349, 315), (353, 317), (359, 319), (363, 321), (366, 323), (371, 329), (372, 331), (784, 0)],
  [(830, 707), (674, 679), (679, 681), (690, 685), (695, 687), (701, 689), (710, 697), (711, 699), (712, 701), (714, 709), (715, 711), (716, 713), (782, 0)],
  [(844, 313), (314, 297), (325, 303), (339, 307), (348, 315), (352, 317), (358, 319), (362, 321), (365, 323), (369, 329), (370, 331), (784, 0)],
  [(844, 313), (310, 297), (321, 303), (328, 307), (329, 315), (330, 317), (331, 319), (332, 321), (333, 323), (334, 329), (335, 331), (784, 0)],
  [(871, 361), (676, 685), (677, 687), (678, 689), (680, 699), (682, 709), (683, 711), (851, 373), (868, 363), (870, 0)],
  [(828, 487), (877, 681), (617, 633), (618, 637), (619, 649), (620, 651), (621, 653), (622, 657), (623, 659), (624, 665), (625, 667), (626, 669), (627, 671), (819, 0)],
  [(616, 631), (627, 635), (639, 639), (646, 645), (653, 647), (664, 653), (668, 655), (672, 657), (790, 0)],
  [(828, 487), (879, 671), (630, 637), (647, 649), (648, 651), (650, 665), (651, 667), (652, 669), (810, 0)],
  [(613, 631), (624, 635), (636, 639), (643, 645), (650, 647), (661, 653), (665, 655), (669, 657), (790, 0)],
  [(828, 487), (534, 463), (549, 467), (550, 477), (551, 479), (553, 493), (554, 495), (811, 0)],
  [(828, 487), (879, 671), (881, 665), (882, 465), (632, 637), (654, 649), (657, 651), (666, 667), (667, 669), (810, 0)],
  [(614, 631), (625, 635), (637, 639), (644, 645), (651, 647), (662, 653), (666, 655), (670, 657), (790, 0)],
  [(828, 487), (543, 463), (558, 467), (574, 477), (585, 479), (600, 493), (601, 495), (811, 0)],
  [(828, 487), (879, 671), (881, 665), (882, 465), (884, 667), (885, 491), (628, 637), (634, 649), (635, 651), (638, 669), (824, 494), (810, 488), (599, 0)],
  [(611, 631), (620, 635), (635, 639), (641, 645), (648, 647), (656, 653), (657, 655), (658, 657), (790, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(828, 487), (879, 671), (881, 665), (882, 465), (884, 667), (885, 491), (887, 651), (609, 637), (610, 649), (615, 669), (824, 494), (810, 488), (599, 0)],
  [(609, 631), (618, 635), (628, 639), (629, 645), (630, 647), (631, 653), (632, 655), (633, 657), (790, 0)],
  [(828, 487), (879, 671), (881, 665), (882, 465), (884, 667), (885, 491), (887, 651), (889, 637), (640, 649), (645, 669), (824, 494), (810, 488), (599, 0)],
  [(828, 487), (879, 671), (881, 665), (882, 465), (884, 667), (885, 491), (887, 651), (889, 637), (890, 645), (824, 494), (599, 489), (880, 647), (790, 656), (655, 649), (671, 669), (810, 0)],
  [(828, 487), (864, 217), (865, 501), (866, 231), (882, 465), (885, 491), (254, 215), (287, 229), (305, 245), (307, 251), (815, 0)],
  [(244, 211), (257, 215), (270, 219), (276, 225), (283, 227), (298, 233), (301, 235), (304, 237), (307, 243), (791, 0)],
  [(828, 487), (864, 217), (865, 501), (866, 231), (882, 465), (885, 491), (893, 251), (271, 229), (274, 245), (275, 247), (815, 0)],
  [(239, 211), (248, 215), (265, 219), (271, 225), (277, 227), (284, 233), (285, 235), (286, 237), (287, 243), (791, 0)],
  [(885, 491), (893, 251), (895, 229), (791, 226), (246, 213), (280, 239), (281, 245), (282, 247), (867, 0)],
  [(828, 487), (864, 217), (865, 501), (866, 231), (882, 465), (885, 491), (893, 251), (895, 229), (299, 245), (300, 247), (815, 0)],
  [(242, 211), (268, 219), (302, 237), (896, 0)],
  [(828, 487), (864, 217), (865, 501), (866, 231), (882, 465), (885, 491), (893, 251), (895, 229), (897, 235), (898, 245), (815, 246), (243, 211), (269, 219), (303, 237), (896, 0)],
  [(885, 491), (886, 639), (888, 631), (883, 655), (891, 0)],
  [(830, 707), (871, 361), (874, 695), (877, 681), (799, 696), (719, 709), (720, 711), (851, 373), (868, 363), (870, 0)],
  [(308, 299), (309, 303), (311, 307), (312, 319), (313, 321), (316, 329), (317, 331), (789, 0)],
  [(320, 299), (324, 303), (338, 307), (357, 319), (361, 321), (367, 329), (368, 331), (789, 0)],
  [(853, 35), (856, 17), (858, 27), (860, 37), (862, 18), (10, 5), (17, 9), (30, 13), (45, 25), (794, 0)],
  [(73, 127), (82, 129), (95, 137), (96, 141), (97, 143), (98, 147), (99, 149), (100, 155), (101, 157), (102, 159), (788, 0)],
  [(828, 487), (865, 501), (882, 465), (885, 491), (536, 475), (542, 489), (544, 493), (545, 497), (546, 499), (548, 503), (806, 0)],
  [(828, 487), (865, 501), (882, 465), (885, 491), (569, 475), (599, 489), (602, 493), (605, 497), (606, 499), (608, 503), (806, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(460, 379), (478, 383), (487, 389), (499, 393), (507, 395), (514, 401), (522, 409), (523, 411), (809, 0)],
  [(828, 487), (540, 463), (556, 467), (571, 477), (582, 479), (593, 493), (594, 495), (811, 0)],
  [(457, 379), (466, 383), (467, 389), (468, 393), (469, 395), (470, 401), (471, 409), (472, 411), (809, 0)],
  [(501, 393), (509, 395), (809, 0)],
  [(828, 487), (536, 463), (555, 467), (566, 477), (567, 479), (568, 493), (569, 495), (811, 0)],
  [(828, 487), (542, 463), (557, 467), (573, 477), (584, 479), (598, 493), (599, 495), (811, 0)],
  [(828, 487), (545, 463), (561, 467), (577, 477), (588, 479), (603, 493), (605, 495), (811, 0)],
  [(461, 379), (479, 383), (488, 389), (500, 393), (508, 395), (515, 401), (524, 409), (525, 411), (809, 0)],
  [(828, 487), (865, 501), (882, 465), (885, 491), (912, 475), (913, 489), (914, 497), (741, 845), (773, 861), (775, 863), (806, 0)],
  [(908, 403), (915, 405), (729, 843), (750, 851), (772, 869), (817, 0)],
  [(908, 403), (915, 405), (917, 861), (786, 844), (727, 843), (740, 869), (817, 0)],
  [(734, 845), (748, 851), (753, 855), (760, 859), (761, 861), (762, 871), (763, 873), (786, 0)],
  [(465, 379), (484, 383), (492, 389), (505, 393), (513, 395), (521, 401), (529, 409), (533, 411), (809, 0)],
  [(504, 393), (512, 395), (809, 0)],
  [(908, 403), (910, 381), (919, 857), (920, 419), (911, 407), (921, 417), (918, 414), (503, 393), (511, 395), (808, 0)],
  [(919, 857), (920, 419), (463, 415), (464, 417), (918, 0)],
  [(919, 857), (920, 419), (923, 379), (922, 410), (531, 415), (532, 417), (918, 0)],
  [(924, 412), (462, 379), (502, 393), (510, 395), (530, 411), (809, 0)],
  [(919, 857), (920, 419), (489, 413), (490, 415), (491, 417), (918, 0)],
  [(919, 857), (920, 419), (926, 389), (925, 408), (526, 413), (527, 415), (528, 417), (918, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(459, 379), (474, 383), (485, 389), (493, 393), (494, 395), (495, 401), (496, 409), (497, 411), (809, 0)],
  [(833, 355), (871, 361), (392, 341), (400, 349), (401, 357), (402, 359), (403, 363), (404, 365), (405, 371), (406, 373), (785, 0)],
  [(74, 127), (84, 129), (103, 137), (112, 141), (113, 143), (114, 147), (115, 149), (116, 155), (117, 157), (118, 159), (788, 0)],
  [(319, 299), (323, 303), (337, 307), (346, 319), (347, 321), (350, 329), (351, 331), (789, 0)],
  [(913, 489), (251, 215), (292, 233), (897, 0)],
  [(913, 489), (294, 233), (306, 247), (892, 0)],
  [(913, 489), (933, 243), (894, 225), (899, 0)],
  [(885, 491), (893, 251), (895, 229), (932, 235), (934, 214), (245, 213), (252, 237), (253, 239), (255, 245), (256, 247), (867, 0)],
  [(864, 217), (893, 251), (241, 211), (250, 215), (267, 219), (273, 225), (279, 227), (292, 235), (293, 237), (294, 243), (295, 245), (296, 247), (297, 249), (792, 0)],
  [(828, 487), (865, 501), (882, 465), (885, 491), (912, 475), (913, 489), (914, 497), (919, 857), (732, 845), (747, 855), (749, 859), (750, 861), (751, 863), (752, 873), (806, 0)],
  [(908, 403), (910, 381), (920, 419), (458, 379), (473, 389), (475, 393), (476, 395), (477, 401), (480, 407), (481, 409), (482, 411), (483, 417), (808, 0)],
  [(828, 487), (865, 501), (882, 465), (885, 491), (908, 403), (909, 483), (910, 381), (912, 475), (913, 489), (914, 497), (915, 405), (919, 857), (920, 419), (928, 391), (937, 851), (916, 871), (786, 860), (770, 863), (938, 383), (927, 400), (486, 389), (498, 393), (506, 395), (516, 407), (517, 409), (518, 413), (519, 415), (520, 417), (827, 0)],
  [(81, 127), (94, 129), (111, 137), (125, 141), (132, 143), (139, 147), (148, 149), (160, 155), (164, 157), (168, 159), (788, 0)],
  [(905, 131), (919, 857), (930, 139), (940, 167), (119, 151), (120, 153), (122, 161), (123, 163), (124, 165), (814, 0)],
  [(76, 127), (90, 129), (106, 137), (120, 141), (127, 143), (134, 147), (141, 149), (152, 155), (153, 157), (154, 159), (788, 0)],
  [(919, 857), (930, 139), (940, 167), (942, 153), (151, 151), (165, 161), (166, 163), (167, 165), (820, 0)],
  [(75, 127), (89, 129), (105, 137), (119, 141), (126, 143), (133, 147), (140, 149), (149, 155), (150, 157), (151, 159), (788, 0)],
  [(828, 487), (865, 501), (882, 465), (885, 491), (909, 483), (912, 475), (913, 489), (914, 497), (919, 857), (930, 139), (940, 167), (942, 153), (944, 151), (581, 481), (586, 493), (589, 499), (591, 503), (825, 0)],
  [(828, 487), (865, 501), (882, 465), (885, 491), (905, 131), (912, 475), (913, 489), (914, 497), (919, 857), (930, 139), (936, 233), (940, 167), (942, 153), (944, 151), (807, 142), (86, 129), (128, 155), (129, 161), (130, 163), (820, 870), (768, 859), (773, 861), (775, 863), (906, 463), (907, 495), (945, 479), (935, 476), (575, 493), (578, 499), (580, 503), (806, 0)],
  [(828, 487), (865, 501), (882, 465), (885, 491), (912, 475), (913, 489), (914, 497), (919, 857), (575, 493), (578, 499), (580, 503), (806, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(828, 487), (865, 501), (882, 465), (885, 491), (912, 475), (913, 489), (914, 497), (919, 857), (936, 233), (741, 845), (758, 855), (768, 859), (773, 861), (775, 863), (780, 873), (906, 463), (907, 495), (947, 477), (935, 478), (586, 493), (589, 499), (591, 503), (806, 0)],
  [(919, 857), (930, 139), (940, 167), (942, 153), (944, 151), (948, 871), (91, 129), (143, 149), (155, 155), (161, 161), (162, 163), (820, 0)],
  [(78, 127), (108, 137), (161, 157), (946, 0)],
  [(905, 131), (940, 167), (72, 127), (83, 137), (85, 141), (86, 143), (87, 147), (88, 149), (91, 157), (92, 159), (93, 165), (807, 0)],
  [(919, 857), (930, 139), (940, 167), (942, 153), (944, 151), (948, 871), (951, 129), (77, 155), (79, 163), (820, 0)],
  [(919, 857), (930, 139), (940, 167), (942, 153), (944, 151), (948, 871), (951, 129), (952, 127), (946, 140), (121, 155), (123, 163), (820, 0)],
  [(828, 487), (865, 501), (882, 465), (885, 491), (912, 475), (913, 489), (914, 497), (919, 857), (936, 233), (732, 845), (747, 855), (749, 859), (750, 861), (751, 863), (752, 873), (906, 463), (907, 495), (947, 477), (935, 478), (586, 493), (589, 499), (591, 503), (806, 0)],
  [(948, 871), (951, 129), (954, 851), (135, 147), (144, 149), (156, 155), (943, 0)],
  [(919, 857), (930, 139), (940, 167), (942, 153), (944, 151), (948, 871), (951, 129), (954, 851), (955, 159), (949, 157), (953, 136), (107, 155), (109, 163), (820, 0)],
  [(954, 851), (955, 159), (956, 160), (122, 141), (950, 0)],
  [(951, 129), (955, 159), (957, 164), (80, 127), (110, 137), (124, 141), (131, 143), (159, 155), (163, 157), (788, 0)],
  [(905, 131), (919, 857), (930, 139), (940, 167), (942, 153), (944, 151), (948, 871), (954, 851), (786, 858), (728, 843), (767, 869), (814, 0)],
  [(936, 233), (548, 463), (580, 477), (591, 479), (608, 495), (935, 0)],
  [(828, 487), (865, 501), (882, 465), (885, 491), (909, 483), (912, 475), (913, 489), (914, 497), (919, 857), (930, 139), (940, 167), (942, 153), (944, 151), (951, 129), (954, 851), (960, 503), (539, 481), (544, 493), (546, 499), (958, 148), (949, 157), (939, 858), (104, 137), (142, 155), (145, 161), (146, 163), (765, 863), (825, 0)],
  [(828, 487), (865, 501), (882, 465), (885, 491), (909, 483), (912, 475), (913, 489), (914, 497), (919, 857), (930, 139), (936, 233), (940, 167), (942, 153), (944, 151), (951, 129), (954, 851), (960, 503), (958, 148), (961, 463), (949, 157), (104, 137), (142, 155), (145, 161), (146, 163), (935, 494), (592, 481), (602, 493), (606, 499), (825, 862), (939, 858), (765, 0)],
  [(948, 871), (954, 851), (737, 845), (756, 855), (765, 859), (770, 861), (776, 873), (786, 0)],
  [(828, 487), (865, 501), (882, 465), (885, 491), (909, 483), (912, 475), (913, 489), (914, 497), (919, 857), (930, 139), (940, 167), (942, 153), (944, 151), (951, 129), (954, 851), (960, 503), (963, 863), (957, 148), (949, 157), (104, 137), (142, 155), (145, 161), (146, 163), (945, 479), (962, 476), (570, 481), (575, 493), (578, 499), (825, 0)],
  [(833, 355), (882, 465), (885, 491), (929, 347), (948, 871), (954, 851), (383, 337), (390, 339), (448, 365), (451, 367), (454, 369), (826, 0)],
  [(833, 355), (871, 361), (929, 347), (375, 339), (376, 349), (377, 357), (378, 359), (379, 363), (380, 365), (381, 367), (382, 371), (383, 373), (783, 0)],
  [(833, 355), (882, 465), (885, 491), (929, 347), (948, 871), (954, 851), (966, 337), (389, 339), (447, 365), (450, 367), (453, 369), (826, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(833, 355), (871, 361), (424, 357), (431, 359), (442, 363), (446, 365), (454, 373), (832, 0)],
  [(936, 233), (535, 463), (563, 477), (564, 479), (565, 495), (935, 0)],
  [(833, 355), (882, 465), (885, 491), (929, 347), (948, 871), (954, 851), (966, 337), (968, 369), (969, 469), (385, 339), (414, 367), (826, 0)],
  [(833, 355), (871, 361), (882, 465), (885, 491), (929, 347), (948, 871), (954, 851), (966, 337), (968, 369), (969, 469), (729, 843), (745, 849), (772, 869), (970, 349), (863, 362), (388, 339), (441, 367), (826, 0)],
  [(833, 355), (871, 361), (882, 465), (885, 491), (929, 347), (948, 871), (954, 851), (966, 337), (968, 369), (969, 469), (971, 861), (813, 844), (727, 843), (731, 849), (740, 869), (970, 349), (863, 362), (388, 339), (441, 367), (826, 0)],
  [(948, 871), (954, 851), (731, 845), (743, 855), (744, 859), (745, 861), (746, 873), (786, 0)],
  [(969, 469), (973, 849), (727, 843), (740, 869), (965, 373), (967, 371), (972, 0)],
  [(948, 871), (954, 851), (969, 469), (973, 849), (974, 845), (813, 860), (729, 843), (772, 869), (965, 373), (967, 371), (971, 0)],
  [(936, 233), (539, 463), (570, 477), (581, 479), (592, 495), (935, 0)],
  [(936, 233), (544, 463), (575, 477), (586, 479), (602, 495), (935, 0)],
  [(871, 361), (397, 341), (413, 349), (430, 359), (440, 363), (447, 371), (448, 373), (793, 0)],
  [(963, 863), (964, 146), (136, 161), (137, 163), (959, 0)],
  [(976, 481), (977, 493), (978, 365), (975, 858), (735, 845), (754, 855), (764, 861), (979, 164), (138, 147), (147, 149), (958, 0)],
  [(951, 129), (80, 127), (110, 137), (124, 141), (131, 143), (138, 147), (147, 149), (159, 155), (163, 157), (167, 159), (788, 0)],
  [(874, 695), (877, 681), (879, 671), (881, 665), (884, 667), (904, 687), (919, 857), (948, 871), (954, 851), (963, 863), (973, 849), (617, 633), (622, 657), (623, 659), (626, 669), (822, 0)],
  [(879, 671), (881, 665), (884, 667), (919, 857), (948, 871), (954, 851), (963, 863), (973, 849), (812, 668), (615, 631), (638, 639), (645, 645), (652, 647), (663, 653), (667, 655), (671, 657), (790, 0)],
  [(904, 687), (692, 685), (704, 689), (721, 699), (901, 0)],
  [(948, 871), (954, 851), (739, 845), (757, 855), (766, 859), (771, 861), (778, 873), (786, 0)],
  [(828, 487), (830, 707), (833, 355), (846, 377), (871, 361), (874, 695), (881, 665), (882, 465), (884, 667), (885, 491), (904, 687), (913, 489), (929, 347), (977, 493), (978, 365), (984, 703), (901, 698), (675, 679), (685, 683), (708, 691), (709, 693), (717, 697), (723, 709), (724, 711), (725, 713), (851, 373), (821, 494), (870, 362), (560, 467), (576, 477), (587, 479), (388, 339), (423, 357), (429, 359), (441, 367), (878, 635), (900, 652), (612, 631), (642, 645), (649, 647), (659, 655), (660, 657), (663, 669), (804, 0)],
  [(844, 313), (902, 297), (903, 323), (931, 315), (327, 303), (341, 307), (356, 317), (360, 319), (364, 321), (373, 329), (374, 331), (784, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(830, 707), (844, 313), (873, 327), (874, 695), (875, 325), (876, 305), (877, 681), (902, 297), (903, 323), (904, 687), (931, 315), (987, 335), (986, 688), (702, 697), (703, 699), (706, 709), (707, 711), (823, 316), (872, 330), (354, 0)],
  [(984, 703), (985, 867), (730, 843), (742, 845), (759, 855), (769, 859), (774, 861), (777, 865), (779, 869), (982, 635), (983, 0)],
  [(948, 871), (954, 851), (985, 867), (813, 844), (727, 843), (733, 855), (738, 865), (740, 869), (983, 0)],
  [(981, 165), (990, 858), (735, 845), (754, 855), (979, 0)],
  [(904, 687), (960, 503), (977, 493), (984, 703), (988, 684), (673, 679), (684, 683), (687, 689), (688, 691), (689, 693), (691, 697), (989, 873), (980, 494), (560, 467), (587, 479), (606, 499), (878, 635), (991, 860), (736, 845), (755, 855), (764, 859), (939, 0)],
  [(673, 679), (684, 683), (687, 689), (688, 691), (689, 693), (691, 697), (989, 0)],
  [(874, 695), (877, 681), (879, 671), (881, 665), (884, 667), (904, 687), (919, 857), (948, 871), (954, 851), (963, 863), (973, 849), (984, 703), (985, 867), (730, 843), (742, 845), (759, 855), (769, 859), (774, 861), (777, 865), (779, 869), (993, 685), (983, 634), (901, 698), (617, 633), (622, 657), (623, 659), (626, 669), (675, 679), (685, 683), (708, 691), (709, 693), (717, 697), (822, 0)],
  [(830, 707), (844, 313), (873, 327), (874, 695), (875, 325), (876, 305), (877, 681), (902, 297), (903, 323), (904, 687), (931, 315), (987, 335), (993, 685), (994, 688), (702, 697), (703, 699), (706, 709), (707, 711), (823, 316), (872, 330), (354, 0)],
  [(905, 131), (930, 139), (940, 167), (942, 153), (944, 151), (954, 851), (981, 165), (136, 161), (137, 163), (727, 843), (733, 855), (847, 0)],
  [(951, 129), (79, 127), (109, 137), (123, 141), (130, 143), (137, 147), (146, 149), (158, 155), (162, 157), (166, 159), (788, 0)],
  [(905, 131), (930, 139), (940, 167), (942, 153), (944, 151), (948, 871), (951, 129), (954, 851), (963, 863), (981, 165), (995, 873), (997, 163), (964, 844), (727, 843), (736, 861), (740, 869), (847, 160), (941, 141), (78, 127), (108, 137), (129, 143), (145, 149), (157, 155), (161, 157), (165, 159), (788, 0)],
  [(948, 871), (954, 851), (995, 873), (733, 845), (754, 859), (755, 861), (813, 0)],
  [(960, 503), (963, 863), (977, 493), (981, 165), (995, 873), (997, 163), (999, 855), (537, 477), (538, 479), (546, 499), (998, 146), (136, 161), (996, 845), (939, 858), (959, 860), (764, 0)],
  [(995, 873), (1000, 463), (980, 494), (992, 476), (576, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 908 then (if i < 868 then (if i < 848 then hintsAtPart0[i-828]?.getD [] else hintsAtPart1[i-848]?.getD []) else (if i < 888 then hintsAtPart2[i-868]?.getD [] else hintsAtPart3[i-888]?.getD [])) else (if i < 948 then (if i < 928 then hintsAtPart4[i-908]?.getD [] else hintsAtPart5[i-928]?.getD []) else (if i < 968 then hintsAtPart6[i-948]?.getD [] else (if i < 988 then hintsAtPart7[i-968]?.getD [] else hintsAtPart8[i-988]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (828+i)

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
theorem allSeedsChunk288 : (List.range' 288 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk304 : (List.range' 304 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk320 : (List.range' 320 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk336 : (List.range' 336 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk352 : (List.range' 352 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk368 : (List.range' 368 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk384 : (List.range' 384 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk400 : (List.range' 400 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk416 : (List.range' 416 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk432 : (List.range' 432 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk448 : (List.range' 448 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk464 : (List.range' 464 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk480 : (List.range' 480 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk496 : (List.range' 496 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk512 : (List.range' 512 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk528 : (List.range' 528 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk544 : (List.range' 544 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk560 : (List.range' 560 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk576 : (List.range' 576 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk592 : (List.range' 592 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk608 : (List.range' 608 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk624 : (List.range' 624 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk640 : (List.range' 640 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk656 : (List.range' 656 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk672 : (List.range' 672 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk688 : (List.range' 688 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk704 : (List.range' 704 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk720 : (List.range' 720 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk736 : (List.range' 736 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk752 : (List.range' 752 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk768 : (List.range' 768 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk784 : (List.range' 784 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk800 : (List.range' 800 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk816 : (List.range' 816 12).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 828) : testSeed i = true := by
  have partition : List.range 828 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 16) ++ (List.range' 752 16) ++ (List.range' 768 16) ++ (List.range' 784 16) ++ (List.range' 800 16) ++ (List.range' 816 12) := by decide +kernel
  have all : (List.range 828).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720, allSeedsChunk736, allSeedsChunk752, allSeedsChunk768, allSeedsChunk784, allSeedsChunk800, allSeedsChunk816]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk24 : (List.range' 24 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk36 : (List.range' 36 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk48 : (List.range' 48 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk60 : (List.range' 60 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk72 : (List.range' 72 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk84 : (List.range' 84 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk96 : (List.range' 96 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk108 : (List.range' 108 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk120 : (List.range' 120 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk132 : (List.range' 132 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk144 : (List.range' 144 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk156 : (List.range' 156 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk168 : (List.range' 168 6).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 174) : testRup i = true := by
  have partition : List.range 174 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 6) := by decide +kernel
  have all : (List.range 174).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 828 1001 allSeeds
  · intro j lo hi
    have check := allRup (j-828) (by omega)
    have e : 828+(j-828) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30854_aux

theorem PEqualNP.Outside.L_lib_30854 :
    let N : List (List ℕ) := [[3, 7], [5, 14], [0, 6], [4, 9], [5, 12], [6, 15], [0, 17], [3, 8], [3, 4], [4, 10], [5, 11], [4, 5], [5, 13], [1, 6], [5, 6], [6, 16], [0, 2], [0, 18], [3, 19], [0, 20], [0, 3]]
    ∀ M : List (List ℕ), M.length = 21 →
      (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30854_aux.verified M hM
