import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30808_aux
def base : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [0, 18], [0, 1]]
def n : ℕ := 19
def s : ℕ := 0
def t : ℕ := 9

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
  [39, 47],
  [39, 49],
  [39, 51],
  [39, 53],
  [39, 55],
  [39, 57],
  [39, 59],
  [39, 61],
  [39, 63],
  [39, 65],
  [39, 67],
  [39, 71],
  [39, 75],
  [47, 61],
  [47, 65],
  [47, 69],
  [47, 73],
  [49, 61],
  [49, 65],
  [49, 69]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [49, 73],
  [51, 61],
  [51, 65],
  [51, 69],
  [51, 73],
  [53, 61],
  [53, 65],
  [53, 69],
  [53, 73],
  [55, 61],
  [55, 65],
  [55, 69],
  [55, 73],
  [57, 61],
  [57, 65],
  [57, 69],
  [57, 73],
  [59, 61],
  [59, 65],
  [59, 69]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [59, 73],
  [61, 63],
  [61, 67],
  [61, 69],
  [61, 71],
  [61, 73],
  [61, 75],
  [63, 65],
  [63, 69],
  [63, 73],
  [65, 67],
  [65, 69],
  [65, 71],
  [65, 73],
  [65, 75],
  [67, 69],
  [67, 73],
  [69, 71],
  [69, 75],
  [71, 73]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [73, 75],
  [115, 117],
  [115, 127],
  [115, 129],
  [115, 131],
  [115, 133],
  [115, 135],
  [115, 137],
  [115, 139],
  [115, 141],
  [115, 143],
  [115, 145],
  [115, 147],
  [115, 149],
  [115, 151],
  [117, 119],
  [117, 137],
  [117, 141],
  [117, 145],
  [117, 149]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [119, 127],
  [119, 129],
  [119, 131],
  [119, 133],
  [119, 135],
  [119, 137],
  [119, 139],
  [119, 141],
  [119, 143],
  [119, 145],
  [119, 147],
  [119, 149],
  [119, 151],
  [127, 137],
  [127, 139],
  [127, 141],
  [127, 145],
  [127, 149],
  [129, 137],
  [129, 139]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [129, 141],
  [129, 145],
  [129, 149],
  [131, 137],
  [131, 139],
  [131, 141],
  [131, 145],
  [131, 149],
  [133, 137],
  [133, 141],
  [133, 145],
  [133, 149],
  [135, 137],
  [135, 141],
  [135, 145],
  [135, 149],
  [137, 139],
  [137, 143],
  [137, 145],
  [137, 147]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [137, 149],
  [137, 151],
  [139, 141],
  [139, 145],
  [139, 149],
  [141, 143],
  [141, 147],
  [141, 149],
  [141, 151],
  [143, 145],
  [143, 149],
  [145, 147],
  [145, 149],
  [145, 151],
  [147, 149],
  [149, 151],
  [191, 193],
  [191, 197],
  [191, 207],
  [191, 209]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [191, 211],
  [191, 213],
  [191, 215],
  [191, 217],
  [191, 219],
  [191, 221],
  [191, 223],
  [191, 225],
  [191, 227],
  [193, 195],
  [193, 199],
  [193, 213],
  [193, 217],
  [193, 221],
  [193, 225],
  [195, 197],
  [195, 207],
  [195, 209],
  [195, 211],
  [195, 213]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [195, 215],
  [195, 217],
  [195, 219],
  [195, 221],
  [195, 223],
  [195, 225],
  [195, 227],
  [197, 199],
  [197, 207],
  [197, 213],
  [197, 217],
  [197, 221],
  [197, 225],
  [199, 207],
  [199, 209],
  [199, 211],
  [199, 213],
  [199, 215],
  [199, 217],
  [199, 219]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [199, 221],
  [199, 223],
  [199, 225],
  [199, 227],
  [207, 213],
  [207, 217],
  [207, 221],
  [207, 225],
  [209, 213],
  [209, 217],
  [209, 221],
  [209, 225],
  [211, 213],
  [211, 217],
  [211, 221],
  [211, 225],
  [213, 215],
  [213, 219],
  [213, 221],
  [213, 223]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [213, 225],
  [213, 227],
  [215, 217],
  [215, 221],
  [215, 225],
  [217, 219],
  [217, 223],
  [217, 225],
  [217, 227],
  [219, 221],
  [219, 225],
  [221, 223],
  [221, 225],
  [221, 227],
  [223, 225],
  [225, 227],
  [269, 271],
  [269, 275],
  [269, 279],
  [269, 287]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [269, 289],
  [269, 291],
  [269, 293],
  [269, 295],
  [269, 297],
  [269, 299],
  [269, 301],
  [271, 273],
  [271, 277],
  [271, 287],
  [271, 289],
  [271, 291],
  [271, 293],
  [271, 295],
  [271, 297],
  [271, 299],
  [271, 303],
  [273, 275],
  [273, 279],
  [273, 289]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [273, 293],
  [273, 297],
  [273, 301],
  [275, 277],
  [275, 287],
  [275, 289],
  [275, 291],
  [275, 293],
  [275, 295],
  [275, 297],
  [275, 299],
  [275, 303],
  [277, 279],
  [277, 289],
  [277, 293],
  [277, 297],
  [277, 301],
  [279, 287],
  [279, 291],
  [279, 295]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [279, 299],
  [279, 303],
  [287, 289],
  [287, 293],
  [287, 297],
  [287, 301],
  [287, 303],
  [289, 291],
  [289, 295],
  [289, 299],
  [289, 301],
  [289, 303],
  [291, 293],
  [291, 297],
  [291, 301],
  [293, 295],
  [293, 299],
  [293, 301],
  [293, 303],
  [295, 297]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [295, 301],
  [297, 299],
  [297, 301],
  [297, 303],
  [299, 301],
  [301, 303],
  [307, 319],
  [307, 327],
  [307, 329],
  [307, 331],
  [307, 333],
  [307, 335],
  [307, 337],
  [307, 339],
  [307, 341],
  [311, 319],
  [311, 327],
  [311, 329],
  [311, 331],
  [311, 333]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [311, 335],
  [311, 337],
  [311, 339],
  [311, 341],
  [315, 327],
  [315, 329],
  [315, 331],
  [315, 333],
  [315, 335],
  [315, 337],
  [315, 339],
  [315, 341],
  [319, 327],
  [319, 329],
  [319, 331],
  [319, 333],
  [319, 335],
  [319, 337],
  [319, 339],
  [319, 341]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [327, 333],
  [327, 337],
  [327, 341],
  [329, 333],
  [329, 337],
  [329, 341],
  [331, 333],
  [331, 337],
  [331, 341],
  [333, 335],
  [333, 339],
  [335, 337],
  [335, 341],
  [337, 339],
  [339, 341],
  [381, 383],
  [381, 387],
  [381, 391],
  [381, 395],
  [381, 399]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [381, 407],
  [381, 409],
  [381, 413],
  [381, 417],
  [383, 385],
  [383, 389],
  [383, 393],
  [383, 397],
  [383, 399],
  [383, 407],
  [383, 411],
  [383, 415],
  [385, 387],
  [385, 391],
  [385, 395],
  [385, 399],
  [385, 409],
  [385, 413],
  [385, 417],
  [387, 389]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [387, 393],
  [387, 397],
  [387, 399],
  [387, 407],
  [387, 411],
  [387, 415],
  [389, 391],
  [389, 395],
  [389, 399],
  [389, 407],
  [389, 409],
  [389, 413],
  [389, 417],
  [391, 393],
  [391, 397],
  [391, 407],
  [391, 409],
  [391, 411],
  [391, 415],
  [393, 395]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [393, 399],
  [393, 407],
  [393, 409],
  [393, 413],
  [393, 417],
  [395, 397],
  [395, 407],
  [395, 409],
  [395, 411],
  [395, 415],
  [397, 399],
  [397, 407],
  [397, 409],
  [397, 413],
  [397, 417],
  [399, 407],
  [399, 409],
  [399, 411],
  [399, 415],
  [407, 409]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [407, 413],
  [407, 417],
  [409, 411],
  [409, 415],
  [409, 417],
  [411, 413],
  [411, 417],
  [413, 415],
  [413, 417],
  [415, 417],
  [457, 459],
  [457, 463],
  [457, 467],
  [457, 471],
  [457, 475],
  [457, 479],
  [457, 487],
  [457, 489],
  [457, 491],
  [457, 493]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [459, 461],
  [459, 463],
  [459, 465],
  [459, 469],
  [459, 473],
  [459, 487],
  [459, 489],
  [459, 491],
  [459, 493],
  [461, 463],
  [461, 467],
  [461, 471],
  [461, 475],
  [461, 479],
  [461, 491],
  [463, 465],
  [463, 469],
  [463, 473],
  [463, 479],
  [463, 487]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [463, 489],
  [463, 491],
  [463, 493],
  [465, 467],
  [465, 471],
  [465, 475],
  [465, 479],
  [465, 487],
  [465, 489],
  [465, 491],
  [465, 493],
  [467, 469],
  [467, 473],
  [467, 487],
  [467, 489],
  [467, 491],
  [467, 493],
  [469, 471],
  [469, 475],
  [469, 479]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [471, 473],
  [471, 487],
  [471, 489],
  [471, 491],
  [471, 493],
  [473, 475],
  [473, 479],
  [473, 487],
  [473, 489],
  [473, 491],
  [473, 493],
  [475, 477],
  [475, 487],
  [475, 489],
  [475, 491],
  [475, 493],
  [479, 487],
  [479, 489],
  [479, 491],
  [479, 493]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [487, 493],
  [489, 493],
  [533, 535],
  [533, 539],
  [533, 543],
  [533, 547],
  [533, 551],
  [533, 555],
  [533, 559],
  [533, 569],
  [535, 537],
  [535, 541],
  [535, 545],
  [535, 549],
  [535, 553],
  [535, 555],
  [535, 557],
  [535, 567],
  [535, 569],
  [537, 539]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [537, 543],
  [537, 547],
  [537, 551],
  [537, 555],
  [537, 559],
  [537, 569],
  [539, 541],
  [539, 545],
  [539, 549],
  [539, 553],
  [539, 555],
  [539, 557],
  [539, 567],
  [539, 569],
  [541, 543],
  [541, 547],
  [541, 551],
  [541, 555],
  [541, 559],
  [541, 569]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [543, 545],
  [543, 549],
  [543, 553],
  [543, 555],
  [543, 557],
  [543, 567],
  [543, 569],
  [545, 547],
  [545, 551],
  [545, 555],
  [545, 559],
  [545, 569],
  [547, 549],
  [547, 553],
  [547, 557],
  [547, 567],
  [547, 569],
  [549, 551],
  [549, 555],
  [549, 559]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [549, 569],
  [551, 553],
  [551, 557],
  [551, 567],
  [551, 569],
  [553, 555],
  [553, 559],
  [553, 569],
  [555, 557],
  [555, 567],
  [555, 569],
  [557, 559],
  [557, 569],
  [559, 567],
  [559, 569],
  [567, 569],
  [609, 611],
  [609, 615],
  [609, 619],
  [609, 623]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [609, 627],
  [609, 631],
  [609, 635],
  [609, 639],
  [611, 613],
  [611, 617],
  [611, 621],
  [611, 625],
  [611, 629],
  [611, 633],
  [613, 615],
  [613, 619],
  [613, 623],
  [613, 627],
  [613, 631],
  [613, 635],
  [613, 639],
  [615, 617],
  [615, 619],
  [615, 621]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [615, 625],
  [615, 629],
  [615, 633],
  [615, 637],
  [617, 619],
  [617, 623],
  [617, 627],
  [617, 631],
  [617, 635],
  [617, 639],
  [619, 621],
  [619, 625],
  [619, 629],
  [619, 633],
  [621, 623],
  [621, 627],
  [621, 631],
  [621, 635],
  [621, 639],
  [623, 625]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [623, 629],
  [623, 633],
  [625, 627],
  [625, 631],
  [625, 635],
  [625, 639],
  [627, 629],
  [627, 633],
  [629, 631],
  [629, 635],
  [629, 639],
  [631, 633],
  [633, 635],
  [633, 639],
  [649, 651],
  [649, 655],
  [649, 659],
  [649, 663],
  [649, 667],
  [649, 671]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [649, 675],
  [649, 679],
  [651, 653],
  [651, 657],
  [651, 661],
  [651, 663],
  [651, 667],
  [651, 671],
  [651, 675],
  [651, 679],
  [653, 655],
  [653, 659],
  [653, 663],
  [653, 667],
  [653, 671],
  [653, 675],
  [653, 679],
  [655, 657],
  [655, 661],
  [655, 663]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [655, 667],
  [655, 671],
  [655, 675],
  [655, 679],
  [657, 659],
  [657, 663],
  [657, 667],
  [657, 671],
  [657, 675],
  [657, 679],
  [659, 661],
  [659, 663],
  [659, 667],
  [659, 671],
  [659, 675],
  [659, 679],
  [661, 663],
  [661, 667],
  [661, 671],
  [661, 675]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [661, 679],
  [663, 667],
  [663, 671],
  [663, 675],
  [663, 679],
  [689, 707],
  [689, 711],
  [689, 715],
  [689, 719],
  [691, 707],
  [691, 711],
  [691, 715],
  [691, 719],
  [693, 707],
  [693, 711],
  [693, 715],
  [693, 719],
  [695, 707],
  [695, 711],
  [695, 715]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [695, 719],
  [697, 707],
  [697, 711],
  [697, 715],
  [697, 719],
  [699, 707],
  [699, 711],
  [699, 715],
  [699, 719],
  [701, 707],
  [701, 711],
  [701, 715],
  [701, 719],
  [650, 654, 658, 662, 666, 670, 674, 678],
  [610, 614, 618, 622, 626, 630, 634, 638],
  [458, 462, 466, 470, 474, 478, 486, 488, 490, 492],
  [534, 538, 542, 546, 550, 554, 558, 566, 568],
  [114, 118, 192, 196, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 226],
  [270, 274, 278, 286, 288, 290, 292, 294, 296, 298, 300, 648, 652, 656, 660],
  [46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 70, 74, 714, 718]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [38, 116, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150],
  [38, 72, 116, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 150],
  [458, 462, 466, 470, 474, 478, 492, 532, 536, 540, 544, 548, 552, 556, 566],
  [534, 538, 542, 546, 550, 554, 558, 568],
  [534, 538, 542, 546, 550, 554, 558, 608, 612, 616, 620, 624, 628, 632, 636],
  [458, 462, 466, 470, 474, 478, 486, 488, 608, 612, 616, 620, 624, 628, 632],
  [390, 394, 398, 456, 458, 460, 462, 464, 468, 472, 476, 486, 488, 490, 492],
  [326, 328, 330, 332, 334, 336, 338, 340, 688, 690, 692, 694, 696, 698, 700],
  [306, 310, 314, 318, 340, 380, 384, 388, 392, 396, 406, 408, 410, 412, 414],
  [318, 380, 382, 384, 386, 388, 390, 392, 396, 406, 408, 410, 412, 414, 416],
  [190, 194, 198, 206, 306, 310, 314, 326, 328, 330, 332, 334, 336, 338, 340],
  [114, 118, 136, 140, 144, 148, 192, 196, 206, 208, 210, 214, 218, 222, 226],
  [314, 318, 326, 328, 456, 458, 460, 462, 464, 468, 472, 486, 488, 490, 492],
  [38, 64, 68, 72, 116, 126, 128, 130, 132, 134, 136, 138, 142, 146, 150],
  [310, 314, 318, 328, 456, 458, 460, 464, 468, 472, 478, 486, 488, 490, 492],
  [318, 326, 328, 330, 332, 532, 534, 536, 538, 540, 542, 544, 548, 566, 568],
  [114, 118, 126, 128, 130, 306, 310, 326, 328, 330, 332, 334, 336, 338, 340],
  [270, 274, 278, 286, 288, 292, 296, 300, 648, 652, 656, 660, 670, 674, 678],
  [326, 328, 330, 332, 334, 336, 338, 648, 650, 652, 654, 656, 658, 660, 662],
  [382, 386, 390, 394, 398, 406, 408, 412, 416]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [306, 310, 314, 318, 328, 332, 336, 340],
  [190, 194, 198, 224, 268, 272, 276, 286, 288, 290, 292, 294, 296, 298, 302],
  [114, 118, 148, 192, 196, 206, 208, 210, 212, 214, 216, 218, 220, 222, 226],
  [470, 474, 478, 488, 608, 610, 612, 614, 616, 618, 620, 624, 628, 632, 638],
  [306, 310, 314, 318, 326, 328, 330, 332, 532, 536, 540, 544, 548, 566, 568],
  [306, 310, 314, 318, 336, 340, 380, 384, 388, 392, 396, 406, 408, 410, 414],
  [306, 310, 314, 318, 326, 328, 456, 460, 464, 468, 472, 486, 488, 490, 492],
  [288, 292, 296, 300, 648, 650, 652, 654, 656, 658, 660, 666, 670, 674, 678],
  [270, 274, 278, 288, 292, 296, 300, 648, 652, 656, 660, 666, 670, 674, 678],
  [314, 318, 326, 328, 330, 332, 334, 336, 338, 340, 688, 690, 692, 696, 700],
  [190, 194, 198, 212, 216, 220, 224, 268, 272, 276, 286, 290, 294, 298, 302],
  [46, 48, 50, 52, 54, 56, 58, 62, 66, 70, 74, 706, 710, 714, 718],
  [382, 386, 390, 394, 398, 408, 412, 416],
  [306, 310, 314, 318, 332, 336, 340, 380, 384, 388, 392, 396, 406, 410, 414],
  [114, 118, 140, 144, 148, 192, 196, 206, 208, 210, 212, 214, 218, 222, 226],
  [38, 60, 64, 68, 72, 116, 126, 128, 130, 132, 134, 138, 142, 146, 150],
  [127, 192, 196, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 226],
  [115, 38],
  [298, 296, 288, 290, 292, 294, 286, 648, 652, 656, 660, 190, 212, 216, 220, 224, 194, 198, 272, 268, 276],
  [69, 714, 718]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [417, 340, 306, 318, 314, 310],
  [611, 620, 458, 474, 462, 486, 488, 466, 478, 470],
  [625],
  [638, 626, 488, 470, 474, 610, 618, 614, 622, 634, 478],
  [639, 474, 470, 462, 486, 488, 466, 478, 458],
  [633],
  [535, 540, 458, 474, 462, 492, 466, 478, 470, 544, 552, 556],
  [566, 532, 554, 568, 470, 458, 474, 462, 492, 466, 478, 540, 544, 536, 552, 556, 542],
  [567],
  [615, 554, 534, 546, 550, 558, 538, 542],
  [620, 616, 470, 474, 614, 478, 462, 458, 466, 486, 612, 488, 608],
  [621, 488, 470, 474, 478],
  [619, 488, 462, 458, 470, 466, 478, 474, 486],
  [609],
  [552, 536, 470, 458, 474, 462, 492, 466, 478, 554, 556, 540, 544, 532, 542],
  [553],
  [541],
  [617, 488, 470, 474, 478],
  [614, 488, 470, 474, 478, 458, 466, 486, 462],
  [389]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [395, 314, 318, 310, 306, 340, 336],
  [393],
  [391, 336, 318, 310, 314, 340, 306, 408],
  [381],
  [463, 314, 328, 306, 318, 310, 326],
  [473],
  [412, 398, 306, 318, 408, 310, 340, 416, 394, 390, 382, 314],
  [413, 340, 306, 318, 310, 314, 408, 336],
  [397],
  [399, 390, 318, 408, 416, 412, 382],
  [390, 340, 318, 412, 382, 306, 310, 408, 314],
  [457],
  [459, 490, 306, 318, 328, 326, 486, 314, 310, 488, 492],
  [465],
  [467, 326, 318, 314, 306, 486, 490, 310, 488, 328, 492],
  [461, 462, 492, 458, 488, 490, 486, 466],
  [341, 458, 492, 488, 490, 486, 306, 318, 314, 310],
  [408, 468, 462, 490, 458, 460, 476, 486, 488, 492, 318, 314, 310, 306, 336],
  [478, 470, 306, 314, 310, 462, 490, 458, 460, 486, 488, 492, 466, 318],
  [409, 336, 306, 314, 340, 318, 332, 310]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [329],
  [490, 486, 488, 492, 318, 306, 314, 310, 326, 460],
  [486, 488, 492, 318, 306, 314, 310, 326, 460],
  [555, 568, 318, 310, 314, 330, 326, 332, 532, 306],
  [569, 542, 492, 470, 474, 478, 466, 458, 554, 532, 462],
  [537],
  [545],
  [139, 332, 340, 326, 338, 306, 310, 330, 336, 334],
  [679, 656, 330, 334, 336, 338, 326, 652, 648, 332, 660],
  [659, 656, 288, 292, 296, 300, 648, 652, 274, 660, 278, 678, 270],
  [675, 656, 330, 334, 336, 338, 326, 652, 648, 332, 658, 660],
  [656, 660, 330, 334, 336, 338, 326, 652, 648, 332, 278, 286, 288, 292, 296, 300, 274, 270],
  [657],
  [339],
  [335],
  [532, 568, 318, 310, 314, 330, 326, 332, 306],
  [568, 318, 310, 314, 330, 326, 332, 306],
  [487, 556, 542, 532, 554],
  [475, 318, 306, 314, 326, 310],
  [489, 556, 542, 532, 554]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [492, 488, 486, 310, 318, 306, 314, 326],
  [318, 306, 310, 314, 332, 336],
  [493],
  [197, 326, 332, 340, 306, 310, 314, 330, 336],
  [195, 38, 138],
  [38, 206, 326, 332, 198, 306, 310, 314, 330, 336, 340],
  [206, 38, 326, 332, 306, 310, 314, 330, 336, 340],
  [119, 38],
  [271, 190, 216, 212, 220, 224, 194, 198],
  [649, 319],
  [679, 336, 326, 330, 332],
  [293, 190, 216, 212, 220, 224, 194, 198],
  [303, 652, 660, 336, 648, 332, 330, 326],
  [691, 48, 66, 56, 58, 46, 50, 54, 70, 74, 62, 52],
  [217, 326, 332, 340, 306, 310, 314, 330, 336],
  [301, 212, 216, 220, 224, 194, 198, 190],
  [661],
  [653],
  [331],
  [297, 212, 216, 190, 220, 224, 194, 198]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [715, 340, 336, 332, 326],
  [39, 340, 336, 332, 326],
  [719, 340, 336, 332, 326],
  [269, 648],
  [299, 286, 336, 332, 306, 310, 314],
  [275, 190, 216, 648, 198, 194, 212, 220, 224],
  [288, 286, 216, 190, 298, 212, 220, 224, 194, 198, 648, 332, 336, 326],
  [286, 306, 336, 332, 310, 314],
  [663, 274, 288, 278, 300, 270, 296, 292],
  [667, 326, 336, 332],
  [306, 314, 332, 310, 336],
  [278, 270, 332, 648, 662, 336, 288, 300, 326, 296, 292, 274],
  [73, 714, 718],
  [149, 72, 38],
  [199, 148, 118, 114],
  [649],
  [191, 206, 118, 114, 148, 216, 212, 220],
  [569, 470, 478, 474, 466, 458, 462],
  [557],
  [533]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [327],
  [333, 486, 488],
  [306, 486, 310, 488, 314],
  [286, 288, 336, 332, 220, 216, 212, 194, 198, 224, 190],
  [288, 212, 336, 220, 216, 332, 194, 198, 224, 190],
  [212, 216, 194, 224, 220, 198, 190, 336, 332],
  [75, 150, 146, 138, 134, 128, 130, 126, 142, 132, 116],
  [71, 150, 146, 138, 134, 128, 130, 126, 142, 132, 116],
  [65, 710, 706, 718, 714],
  [710, 706, 714, 718, 38, 138, 134, 128, 130, 126, 132, 116, 142, 146, 150],
  [213, 136, 118, 148, 144, 114, 140],
  [193, 332, 336],
  [197, 332, 336],
  [225, 148, 118, 114],
  [206, 220, 118, 114, 212, 216, 148, 336, 332],
  [220, 216, 212, 336, 332, 118, 114, 148],
  [707, 332, 336, 340, 318, 314],
  [141, 710, 718, 38, 706, 714],
  [710, 206, 718, 38, 706, 192, 196, 212, 714, 210, 226, 222, 214, 208, 218],
  [711, 332, 336, 340, 318, 314]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [209, 332, 336],
  [221, 718, 38, 706, 714, 710],
  [212, 718, 38, 706, 710, 714, 336, 332],
  [147, 213],
  [137, 714, 718, 38, 706, 710],
  [486, 488, 310, 314],
  [487],
  [714, 38, 718, 706, 710, 213],
  [336, 332, 690, 698, 692, 700, 696, 694, 688],
  [333],
  [489],
  [314],
  [707, 220, 190, 206, 214, 210],
  [213],
  [711],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 440 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 160 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])) else (if i < 180 then rowsAtPart8[i-160]?.getD [] else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])))) else (if i < 320 then (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []))) else (if i < 380 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []))))) else (if i < 660 then (if i < 540 then (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []))) else (if i < 600 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD [])) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD [])))) else (if i < 760 then (if i < 700 then (if i < 680 then rowsAtPart33[i-660]?.getD [] else rowsAtPart34[i-680]?.getD []) else (if i < 720 then rowsAtPart35[i-700]?.getD [] else (if i < 740 then rowsAtPart36[i-720]?.getD [] else rowsAtPart37[i-740]?.getD []))) else (if i < 820 then (if i < 780 then rowsAtPart38[i-760]?.getD [] else (if i < 800 then rowsAtPart39[i-780]?.getD [] else rowsAtPart40[i-800]?.getD [])) else (if i < 840 then rowsAtPart41[i-820]?.getD [] else (if i < 860 then rowsAtPart42[i-840]?.getD [] else rowsAtPart43[i-860]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 0, 16),
  (1, 1, 0, 18),
  (1, 1, 4, 11),
  (1, 1, 4, 13),
  (1, 1, 4, 15),
  (1, 1, 4, 17),
  (1, 1, 5, 11),
  (1, 1, 5, 13),
  (1, 1, 5, 15)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 5, 17),
  (1, 1, 6, 11),
  (1, 1, 6, 13),
  (1, 1, 6, 15),
  (1, 1, 6, 17),
  (1, 1, 7, 11),
  (1, 1, 7, 13),
  (1, 1, 7, 15),
  (1, 1, 7, 17),
  (1, 1, 8, 11),
  (1, 1, 8, 13),
  (1, 1, 8, 15),
  (1, 1, 8, 17),
  (1, 1, 9, 11),
  (1, 1, 9, 13),
  (1, 1, 9, 15),
  (1, 1, 9, 17),
  (1, 1, 10, 11),
  (1, 1, 10, 13),
  (1, 1, 10, 15)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 10, 17),
  (1, 1, 11, 12),
  (1, 1, 11, 14),
  (1, 1, 11, 15),
  (1, 1, 11, 16),
  (1, 1, 11, 17),
  (1, 1, 11, 18),
  (1, 1, 12, 13),
  (1, 1, 12, 15),
  (1, 1, 12, 17),
  (1, 1, 13, 14),
  (1, 1, 13, 15),
  (1, 1, 13, 16),
  (1, 1, 13, 17),
  (1, 1, 13, 18),
  (1, 1, 14, 15),
  (1, 1, 14, 17),
  (1, 1, 15, 16),
  (1, 1, 15, 18),
  (1, 1, 16, 17)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 17, 18),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 14),
  (1, 3, 0, 15),
  (1, 3, 0, 16),
  (1, 3, 0, 17),
  (1, 3, 0, 18),
  (1, 3, 1, 2),
  (1, 3, 1, 11),
  (1, 3, 1, 13),
  (1, 3, 1, 15),
  (1, 3, 1, 17)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 2, 15),
  (1, 3, 2, 16),
  (1, 3, 2, 17),
  (1, 3, 2, 18),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 6, 15),
  (1, 3, 6, 17),
  (1, 3, 7, 11),
  (1, 3, 7, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 7, 13),
  (1, 3, 7, 15),
  (1, 3, 7, 17),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 8, 15),
  (1, 3, 8, 17),
  (1, 3, 9, 11),
  (1, 3, 9, 13),
  (1, 3, 9, 15),
  (1, 3, 9, 17),
  (1, 3, 10, 11),
  (1, 3, 10, 13),
  (1, 3, 10, 15),
  (1, 3, 10, 17),
  (1, 3, 11, 12),
  (1, 3, 11, 14),
  (1, 3, 11, 15),
  (1, 3, 11, 16)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 11, 17),
  (1, 3, 11, 18),
  (1, 3, 12, 13),
  (1, 3, 12, 15),
  (1, 3, 12, 17),
  (1, 3, 13, 14),
  (1, 3, 13, 16),
  (1, 3, 13, 17),
  (1, 3, 13, 18),
  (1, 3, 14, 15),
  (1, 3, 14, 17),
  (1, 3, 15, 16),
  (1, 3, 15, 17),
  (1, 3, 15, 18),
  (1, 3, 16, 17),
  (1, 3, 17, 18),
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 8),
  (1, 5, 0, 9)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 12),
  (1, 5, 0, 13),
  (1, 5, 0, 14),
  (1, 5, 0, 15),
  (1, 5, 0, 16),
  (1, 5, 0, 17),
  (1, 5, 0, 18),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 11),
  (1, 5, 1, 13),
  (1, 5, 1, 15),
  (1, 5, 1, 17),
  (1, 5, 2, 3),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 2, 15),
  (1, 5, 2, 16),
  (1, 5, 2, 17),
  (1, 5, 2, 18),
  (1, 5, 3, 4),
  (1, 5, 3, 8),
  (1, 5, 3, 11),
  (1, 5, 3, 13),
  (1, 5, 3, 15),
  (1, 5, 3, 17),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 14)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 4, 15),
  (1, 5, 4, 16),
  (1, 5, 4, 17),
  (1, 5, 4, 18),
  (1, 5, 8, 11),
  (1, 5, 8, 13),
  (1, 5, 8, 15),
  (1, 5, 8, 17),
  (1, 5, 9, 11),
  (1, 5, 9, 13),
  (1, 5, 9, 15),
  (1, 5, 9, 17),
  (1, 5, 10, 11),
  (1, 5, 10, 13),
  (1, 5, 10, 15),
  (1, 5, 10, 17),
  (1, 5, 11, 12),
  (1, 5, 11, 14),
  (1, 5, 11, 15),
  (1, 5, 11, 16)
]

def keysAtPart10 : Array (Key) := #[
  (1, 5, 11, 17),
  (1, 5, 11, 18),
  (1, 5, 12, 13),
  (1, 5, 12, 15),
  (1, 5, 12, 17),
  (1, 5, 13, 14),
  (1, 5, 13, 16),
  (1, 5, 13, 17),
  (1, 5, 13, 18),
  (1, 5, 14, 15),
  (1, 5, 14, 17),
  (1, 5, 15, 16),
  (1, 5, 15, 17),
  (1, 5, 15, 18),
  (1, 5, 16, 17),
  (1, 5, 17, 18),
  (1, 7, 1, 2),
  (1, 7, 1, 4),
  (1, 7, 1, 6),
  (1, 7, 1, 10)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 1, 11),
  (1, 7, 1, 12),
  (1, 7, 1, 13),
  (1, 7, 1, 14),
  (1, 7, 1, 15),
  (1, 7, 1, 16),
  (1, 7, 1, 17),
  (1, 7, 2, 3),
  (1, 7, 2, 5),
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 2, 14),
  (1, 7, 2, 15),
  (1, 7, 2, 16),
  (1, 7, 2, 18),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 11)
]

def keysAtPart12 : Array (Key) := #[
  (1, 7, 3, 13),
  (1, 7, 3, 15),
  (1, 7, 3, 17),
  (1, 7, 4, 5),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 4, 14),
  (1, 7, 4, 15),
  (1, 7, 4, 16),
  (1, 7, 4, 18),
  (1, 7, 5, 6),
  (1, 7, 5, 11),
  (1, 7, 5, 13),
  (1, 7, 5, 15),
  (1, 7, 5, 17),
  (1, 7, 6, 10),
  (1, 7, 6, 12),
  (1, 7, 6, 14)
]

def keysAtPart13 : Array (Key) := #[
  (1, 7, 6, 16),
  (1, 7, 6, 18),
  (1, 7, 10, 11),
  (1, 7, 10, 13),
  (1, 7, 10, 15),
  (1, 7, 10, 17),
  (1, 7, 10, 18),
  (1, 7, 11, 12),
  (1, 7, 11, 14),
  (1, 7, 11, 16),
  (1, 7, 11, 17),
  (1, 7, 11, 18),
  (1, 7, 12, 13),
  (1, 7, 12, 15),
  (1, 7, 12, 17),
  (1, 7, 13, 14),
  (1, 7, 13, 16),
  (1, 7, 13, 17),
  (1, 7, 13, 18),
  (1, 7, 14, 15)
]

def keysAtPart14 : Array (Key) := #[
  (1, 7, 14, 17),
  (1, 7, 15, 16),
  (1, 7, 15, 17),
  (1, 7, 15, 18),
  (1, 7, 16, 17),
  (1, 7, 17, 18),
  (1, 8, 1, 7),
  (1, 8, 1, 11),
  (1, 8, 1, 12),
  (1, 8, 1, 13),
  (1, 8, 1, 14),
  (1, 8, 1, 15),
  (1, 8, 1, 16),
  (1, 8, 1, 17),
  (1, 8, 1, 18),
  (1, 8, 3, 7),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 3, 14)
]

def keysAtPart15 : Array (Key) := #[
  (1, 8, 3, 15),
  (1, 8, 3, 16),
  (1, 8, 3, 17),
  (1, 8, 3, 18),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 5, 14),
  (1, 8, 5, 15),
  (1, 8, 5, 16),
  (1, 8, 5, 17),
  (1, 8, 5, 18),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 7, 14),
  (1, 8, 7, 15),
  (1, 8, 7, 16),
  (1, 8, 7, 17),
  (1, 8, 7, 18)
]

def keysAtPart16 : Array (Key) := #[
  (1, 8, 11, 14),
  (1, 8, 11, 16),
  (1, 8, 11, 18),
  (1, 8, 12, 14),
  (1, 8, 12, 16),
  (1, 8, 12, 18),
  (1, 8, 13, 14),
  (1, 8, 13, 16),
  (1, 8, 13, 18),
  (1, 8, 14, 15),
  (1, 8, 14, 17),
  (1, 8, 15, 16),
  (1, 8, 15, 18),
  (1, 8, 16, 17),
  (1, 8, 17, 18),
  (1, 10, 0, 1),
  (1, 10, 0, 3),
  (1, 10, 0, 5),
  (1, 10, 0, 7),
  (1, 10, 0, 9)
]

def keysAtPart17 : Array (Key) := #[
  (1, 10, 0, 13),
  (1, 10, 0, 14),
  (1, 10, 0, 16),
  (1, 10, 0, 18),
  (1, 10, 1, 2),
  (1, 10, 1, 4),
  (1, 10, 1, 6),
  (1, 10, 1, 8),
  (1, 10, 1, 9),
  (1, 10, 1, 13),
  (1, 10, 1, 15),
  (1, 10, 1, 17),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 14),
  (1, 10, 2, 16),
  (1, 10, 2, 18),
  (1, 10, 3, 4)
]

def keysAtPart18 : Array (Key) := #[
  (1, 10, 3, 6),
  (1, 10, 3, 8),
  (1, 10, 3, 9),
  (1, 10, 3, 13),
  (1, 10, 3, 15),
  (1, 10, 3, 17),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 4, 13),
  (1, 10, 4, 14),
  (1, 10, 4, 16),
  (1, 10, 4, 18),
  (1, 10, 5, 6),
  (1, 10, 5, 8),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 5, 15),
  (1, 10, 5, 17),
  (1, 10, 6, 7)
]

def keysAtPart19 : Array (Key) := #[
  (1, 10, 6, 9),
  (1, 10, 6, 13),
  (1, 10, 6, 14),
  (1, 10, 6, 16),
  (1, 10, 6, 18),
  (1, 10, 7, 8),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 15),
  (1, 10, 7, 17),
  (1, 10, 8, 9),
  (1, 10, 8, 13),
  (1, 10, 8, 14),
  (1, 10, 8, 16),
  (1, 10, 8, 18),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 9, 15),
  (1, 10, 9, 17),
  (1, 10, 13, 14)
]

def keysAtPart20 : Array (Key) := #[
  (1, 10, 13, 16),
  (1, 10, 13, 18),
  (1, 10, 14, 15),
  (1, 10, 14, 17),
  (1, 10, 14, 18),
  (1, 10, 15, 16),
  (1, 10, 15, 18),
  (1, 10, 16, 17),
  (1, 10, 16, 18),
  (1, 10, 17, 18),
  (1, 12, 0, 1),
  (1, 12, 0, 3),
  (1, 12, 0, 5),
  (1, 12, 0, 7),
  (1, 12, 0, 9),
  (1, 12, 0, 11),
  (1, 12, 0, 15),
  (1, 12, 0, 16),
  (1, 12, 0, 17),
  (1, 12, 0, 18)
]

def keysAtPart21 : Array (Key) := #[
  (1, 12, 1, 2),
  (1, 12, 1, 3),
  (1, 12, 1, 4),
  (1, 12, 1, 6),
  (1, 12, 1, 8),
  (1, 12, 1, 15),
  (1, 12, 1, 16),
  (1, 12, 1, 17),
  (1, 12, 1, 18),
  (1, 12, 2, 3),
  (1, 12, 2, 5),
  (1, 12, 2, 7),
  (1, 12, 2, 9),
  (1, 12, 2, 11),
  (1, 12, 2, 17),
  (1, 12, 3, 4),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 11),
  (1, 12, 3, 15)
]

def keysAtPart22 : Array (Key) := #[
  (1, 12, 3, 16),
  (1, 12, 3, 17),
  (1, 12, 3, 18),
  (1, 12, 4, 5),
  (1, 12, 4, 7),
  (1, 12, 4, 9),
  (1, 12, 4, 11),
  (1, 12, 4, 15),
  (1, 12, 4, 16),
  (1, 12, 4, 17),
  (1, 12, 4, 18),
  (1, 12, 5, 6),
  (1, 12, 5, 8),
  (1, 12, 5, 15),
  (1, 12, 5, 16),
  (1, 12, 5, 17),
  (1, 12, 5, 18),
  (1, 12, 6, 7),
  (1, 12, 6, 9),
  (1, 12, 6, 11)
]

def keysAtPart23 : Array (Key) := #[
  (1, 12, 7, 8),
  (1, 12, 7, 15),
  (1, 12, 7, 16),
  (1, 12, 7, 17),
  (1, 12, 7, 18),
  (1, 12, 8, 9),
  (1, 12, 8, 11),
  (1, 12, 8, 15),
  (1, 12, 8, 16),
  (1, 12, 8, 17),
  (1, 12, 8, 18),
  (1, 12, 9, 10),
  (1, 12, 9, 15),
  (1, 12, 9, 16),
  (1, 12, 9, 17),
  (1, 12, 9, 18),
  (1, 12, 11, 15),
  (1, 12, 11, 16),
  (1, 12, 11, 17),
  (1, 12, 11, 18)
]

def keysAtPart24 : Array (Key) := #[
  (1, 12, 15, 18),
  (1, 12, 16, 18),
  (1, 14, 0, 1),
  (1, 14, 0, 3),
  (1, 14, 0, 5),
  (1, 14, 0, 7),
  (1, 14, 0, 9),
  (1, 14, 0, 11),
  (1, 14, 0, 13),
  (1, 14, 0, 18),
  (1, 14, 1, 2),
  (1, 14, 1, 4),
  (1, 14, 1, 6),
  (1, 14, 1, 8),
  (1, 14, 1, 10),
  (1, 14, 1, 11),
  (1, 14, 1, 12),
  (1, 14, 1, 17),
  (1, 14, 1, 18),
  (1, 14, 2, 3)
]

def keysAtPart25 : Array (Key) := #[
  (1, 14, 2, 5),
  (1, 14, 2, 7),
  (1, 14, 2, 9),
  (1, 14, 2, 11),
  (1, 14, 2, 13),
  (1, 14, 2, 18),
  (1, 14, 3, 4),
  (1, 14, 3, 6),
  (1, 14, 3, 8),
  (1, 14, 3, 10),
  (1, 14, 3, 11),
  (1, 14, 3, 12),
  (1, 14, 3, 17),
  (1, 14, 3, 18),
  (1, 14, 4, 5),
  (1, 14, 4, 7),
  (1, 14, 4, 9),
  (1, 14, 4, 11),
  (1, 14, 4, 13),
  (1, 14, 4, 18)
]

def keysAtPart26 : Array (Key) := #[
  (1, 14, 5, 6),
  (1, 14, 5, 8),
  (1, 14, 5, 10),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 5, 17),
  (1, 14, 5, 18),
  (1, 14, 6, 7),
  (1, 14, 6, 9),
  (1, 14, 6, 11),
  (1, 14, 6, 13),
  (1, 14, 6, 18),
  (1, 14, 7, 8),
  (1, 14, 7, 10),
  (1, 14, 7, 12),
  (1, 14, 7, 17),
  (1, 14, 7, 18),
  (1, 14, 8, 9),
  (1, 14, 8, 11),
  (1, 14, 8, 13)
]

def keysAtPart27 : Array (Key) := #[
  (1, 14, 8, 18),
  (1, 14, 9, 10),
  (1, 14, 9, 12),
  (1, 14, 9, 17),
  (1, 14, 9, 18),
  (1, 14, 10, 11),
  (1, 14, 10, 13),
  (1, 14, 10, 18),
  (1, 14, 11, 12),
  (1, 14, 11, 17),
  (1, 14, 11, 18),
  (1, 14, 12, 13),
  (1, 14, 12, 18),
  (1, 14, 13, 17),
  (1, 14, 13, 18),
  (1, 14, 17, 18),
  (1, 16, 0, 1),
  (1, 16, 0, 3),
  (1, 16, 0, 5),
  (1, 16, 0, 7)
]

def keysAtPart28 : Array (Key) := #[
  (1, 16, 0, 9),
  (1, 16, 0, 11),
  (1, 16, 0, 13),
  (1, 16, 0, 15),
  (1, 16, 1, 2),
  (1, 16, 1, 4),
  (1, 16, 1, 6),
  (1, 16, 1, 8),
  (1, 16, 1, 10),
  (1, 16, 1, 12),
  (1, 16, 2, 3),
  (1, 16, 2, 5),
  (1, 16, 2, 7),
  (1, 16, 2, 9),
  (1, 16, 2, 11),
  (1, 16, 2, 13),
  (1, 16, 2, 15),
  (1, 16, 3, 4),
  (1, 16, 3, 5),
  (1, 16, 3, 6)
]

def keysAtPart29 : Array (Key) := #[
  (1, 16, 3, 8),
  (1, 16, 3, 10),
  (1, 16, 3, 12),
  (1, 16, 3, 14),
  (1, 16, 4, 5),
  (1, 16, 4, 7),
  (1, 16, 4, 9),
  (1, 16, 4, 11),
  (1, 16, 4, 13),
  (1, 16, 4, 15),
  (1, 16, 5, 6),
  (1, 16, 5, 8),
  (1, 16, 5, 10),
  (1, 16, 5, 12),
  (1, 16, 6, 7),
  (1, 16, 6, 9),
  (1, 16, 6, 11),
  (1, 16, 6, 13),
  (1, 16, 6, 15),
  (1, 16, 7, 8)
]

def keysAtPart30 : Array (Key) := #[
  (1, 16, 7, 10),
  (1, 16, 7, 12),
  (1, 16, 8, 9),
  (1, 16, 8, 11),
  (1, 16, 8, 13),
  (1, 16, 8, 15),
  (1, 16, 9, 10),
  (1, 16, 9, 12),
  (1, 16, 10, 11),
  (1, 16, 10, 13),
  (1, 16, 10, 15),
  (1, 16, 11, 12),
  (1, 16, 12, 13),
  (1, 16, 12, 15),
  (1, 17, 1, 2),
  (1, 17, 1, 4),
  (1, 17, 1, 6),
  (1, 17, 1, 8),
  (1, 17, 1, 10),
  (1, 17, 1, 12)
]

def keysAtPart31 : Array (Key) := #[
  (1, 17, 1, 14),
  (1, 17, 1, 16),
  (1, 17, 2, 3),
  (1, 17, 2, 5),
  (1, 17, 2, 7),
  (1, 17, 2, 8),
  (1, 17, 2, 10),
  (1, 17, 2, 12),
  (1, 17, 2, 14),
  (1, 17, 2, 16),
  (1, 17, 3, 4),
  (1, 17, 3, 6),
  (1, 17, 3, 8),
  (1, 17, 3, 10),
  (1, 17, 3, 12),
  (1, 17, 3, 14),
  (1, 17, 3, 16),
  (1, 17, 4, 5),
  (1, 17, 4, 7),
  (1, 17, 4, 8)
]

def keysAtPart32 : Array (Key) := #[
  (1, 17, 4, 10),
  (1, 17, 4, 12),
  (1, 17, 4, 14),
  (1, 17, 4, 16),
  (1, 17, 5, 6),
  (1, 17, 5, 8),
  (1, 17, 5, 10),
  (1, 17, 5, 12),
  (1, 17, 5, 14),
  (1, 17, 5, 16),
  (1, 17, 6, 7),
  (1, 17, 6, 8),
  (1, 17, 6, 10),
  (1, 17, 6, 12),
  (1, 17, 6, 14),
  (1, 17, 6, 16),
  (1, 17, 7, 8),
  (1, 17, 7, 10),
  (1, 17, 7, 12),
  (1, 17, 7, 14)
]

def keysAtPart33 : Array (Key) := #[
  (1, 17, 7, 16),
  (1, 17, 8, 10),
  (1, 17, 8, 12),
  (1, 17, 8, 14),
  (1, 17, 8, 16),
  (1, 18, 2, 11),
  (1, 18, 2, 13),
  (1, 18, 2, 15),
  (1, 18, 2, 17),
  (1, 18, 3, 11),
  (1, 18, 3, 13),
  (1, 18, 3, 15),
  (1, 18, 3, 17),
  (1, 18, 4, 11),
  (1, 18, 4, 13),
  (1, 18, 4, 15),
  (1, 18, 4, 17),
  (1, 18, 5, 11),
  (1, 18, 5, 13),
  (1, 18, 5, 15)
]

def keysAtPart34 : Array (Key) := #[
  (1, 18, 5, 17),
  (1, 18, 6, 11),
  (1, 18, 6, 13),
  (1, 18, 6, 15),
  (1, 18, 6, 17),
  (1, 18, 7, 11),
  (1, 18, 7, 13),
  (1, 18, 7, 15),
  (1, 18, 7, 17),
  (1, 18, 8, 11),
  (1, 18, 8, 13),
  (1, 18, 8, 15),
  (1, 18, 8, 17),
  (2, 349525, 0, 0),
  (2, 87381, 0, 0),
  (2, 5461, 0, 0),
  (2, 21845, 0, 0),
  (2, 53, 0, 0),
  (2, 262315, 0, 0),
  (2, 163843, 0, 0)
]

def keysAtPart35 : Array (Key) := #[
  (2, 13, 0, 0),
  (2, 131085, 0, 0),
  (2, 234837, 0, 0),
  (2, 152917, 0, 0),
  (2, 415061, 0, 0),
  (2, 398677, 0, 0),
  (2, 517471, 0, 0),
  (2, 511, 0, 0),
  (2, 260437, 0, 0),
  (2, 522623, 0, 0),
  (2, 469, 0, 0),
  (2, 174133, 0, 0),
  (2, 516447, 0, 0),
  (2, 172045, 0, 0),
  (2, 518487, 0, 0),
  (2, 491903, 0, 0),
  (2, 501, 0, 0),
  (2, 348331, 0, 0),
  (2, 262655, 0, 0),
  (2, 165205, 0, 0)
]

def keysAtPart36 : Array (Key) := #[
  (2, 174421, 0, 0),
  (2, 131285, 0, 0),
  (2, 131125, 0, 0),
  (2, 431487, 0, 0),
  (2, 491861, 0, 0),
  (2, 194901, 0, 0),
  (2, 516437, 0, 0),
  (2, 349439, 0, 0),
  (2, 349355, 0, 0),
  (2, 351, 0, 0),
  (2, 174293, 0, 0),
  (2, 174083, 0, 0),
  (2, 173397, 0, 0),
  (2, 178517, 0, 0),
  (2, 172085, 0, 0),
  (2, 174093, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 260 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))) else (if i < 300 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))) else (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))))) else (if i < 640 then (if i < 580 then (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0)) else (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else keysAtPart31[i-620]?.getD (3,0,0,0)))) else (if i < 680 then (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else keysAtPart33[i-660]?.getD (3,0,0,0)) else (if i < 700 then keysAtPart34[i-680]?.getD (3,0,0,0) else (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else keysAtPart36[i-720]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(62, 115), (80, 119), (697, 0)],
  [(61, 117), (62, 127), (63, 129), (64, 131), (65, 133), (66, 135), (67, 137), (68, 139), (69, 141), (70, 143), (71, 145), (72, 147), (73, 149), (74, 151), (700, 0)],
  [(721, 302), (236, 271), (251, 275), (261, 279), (285, 301), (698, 0)],
  [(15, 47), (19, 49), (23, 51), (27, 53), (31, 55), (35, 57), (39, 59), (43, 61), (48, 63), (51, 65), (55, 67), (57, 71), (58, 75), (699, 0)],
  [(343, 381), (358, 385), (372, 389), (384, 393), (394, 397), (401, 407), (404, 409), (406, 411), (408, 413), (409, 415), (708, 0)],
  [(556, 609), (564, 613), (565, 617), (567, 625), (568, 629), (569, 633), (705, 0)],
  [(567, 611), (580, 615), (591, 619), (599, 623), (602, 627), (603, 631), (604, 635), (605, 639), (694, 0)],
  [(742, 625), (694, 630), (561, 609), (574, 613), (587, 617), (596, 621), (608, 629), (611, 633), (723, 0)],
  [(742, 625), (563, 609), (576, 613), (589, 617), (598, 621), (610, 629), (613, 633), (705, 0)],
  [(569, 611), (582, 615), (593, 619), (601, 623), (607, 627), (611, 631), (612, 635), (613, 639), (694, 0)],
  [(482, 533), (490, 537), (493, 549), (497, 567), (702, 0)],
  [(702, 548), (746, 535), (508, 539), (532, 547), (537, 551), (539, 559), (696, 0)],
  [(497, 535), (512, 539), (525, 543), (535, 547), (543, 551), (549, 555), (553, 559), (555, 569), (703, 0)],
  [(742, 625), (745, 633), (557, 609), (570, 613), (577, 617), (579, 621), (581, 629), (583, 637), (704, 0)],
  [(742, 625), (745, 633), (741, 611), (744, 639), (705, 628), (592, 619), (600, 623), (606, 627), (609, 635), (743, 0)],
  [(566, 611), (579, 615), (590, 619), (594, 623), (595, 627), (596, 631), (597, 635), (598, 639), (694, 0)],
  [(558, 609), (571, 613), (578, 615), (584, 617), (590, 621), (750, 0)],
  [(556, 611), (557, 615), (558, 619), (559, 623), (560, 627), (561, 631), (562, 635), (563, 639), (694, 0)],
  [(748, 567), (702, 548), (747, 568), (540, 0)],
  [(748, 567), (494, 535), (509, 539), (522, 543), (533, 547), (541, 551), (545, 555), (546, 559), (547, 569), (696, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(748, 567), (491, 535), (506, 539), (514, 543), (515, 547), (516, 551), (517, 555), (518, 559), (519, 569), (696, 0)],
  [(565, 611), (577, 615), (584, 619), (585, 623), (586, 627), (587, 631), (588, 635), (589, 639), (694, 0)],
  [(753, 609), (751, 621), (757, 617), (744, 639), (752, 619), (741, 611), (750, 612), (572, 623), (573, 627), (575, 635), (743, 0)],
  [(345, 383), (359, 387), (366, 391), (367, 395), (368, 399), (369, 407), (370, 409), (371, 413), (372, 417), (719, 0)],
  [(759, 389), (338, 381), (354, 385), (379, 393), (385, 397), (386, 407), (387, 409), (388, 411), (389, 415), (725, 0)],
  [(346, 383), (360, 387), (373, 391), (379, 395), (380, 399), (381, 407), (382, 409), (383, 413), (384, 417), (719, 0)],
  [(759, 389), (761, 393), (337, 381), (353, 385), (374, 397), (375, 407), (377, 411), (378, 415), (725, 0)],
  [(335, 383), (336, 387), (337, 391), (338, 395), (339, 399), (340, 407), (341, 409), (342, 413), (343, 417), (719, 0)],
  [(411, 457), (421, 459), (429, 461), (435, 465), (436, 469), (437, 473), (438, 479), (439, 487), (440, 489), (441, 491), (442, 493), (714, 0)],
  [(424, 459), (437, 463), (452, 467), (460, 471), (465, 475), (466, 479), (467, 487), (468, 489), (469, 491), (470, 493), (695, 0)],
  [(759, 389), (761, 393), (763, 381), (732, 386), (352, 385), (361, 397), (363, 407), (364, 411), (365, 415), (708, 0)],
  [(759, 389), (761, 393), (763, 381), (357, 385), (393, 397), (400, 407), (405, 411), (407, 415), (725, 0)],
  [(347, 383), (361, 387), (374, 391), (385, 395), (390, 399), (391, 407), (392, 409), (393, 413), (394, 417), (719, 0)],
  [(759, 389), (761, 393), (763, 381), (768, 397), (355, 385), (362, 387), (395, 407), (397, 411), (398, 415), (709, 0)],
  [(759, 389), (761, 393), (763, 381), (768, 397), (740, 417), (769, 399), (766, 394), (354, 385), (386, 407), (388, 411), (389, 415), (708, 0)],
  [(410, 459), (411, 463), (412, 467), (413, 471), (414, 475), (415, 479), (416, 487), (417, 489), (418, 491), (419, 493), (695, 0)],
  [(765, 473), (771, 457), (420, 461), (422, 465), (423, 469), (726, 0)],
  [(422, 459), (435, 463), (443, 467), (444, 471), (445, 475), (446, 479), (447, 487), (448, 489), (449, 491), (450, 493), (695, 0)],
  [(765, 473), (771, 457), (773, 465), (430, 461), (451, 469), (726, 0)],
  [(431, 471), (432, 475), (433, 479), (695, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(765, 473), (771, 457), (773, 465), (322, 327), (325, 329), (764, 463), (774, 467), (775, 461), (712, 468), (457, 471), (458, 475), (459, 479), (695, 0)],
  [(765, 473), (771, 457), (773, 465), (776, 341), (760, 395), (762, 391), (767, 413), (706, 398), (770, 382), (348, 0)],
  [(765, 473), (771, 457), (773, 465), (695, 474), (776, 341), (458, 469), (471, 477), (714, 328), (324, 337), (760, 395), (777, 408), (376, 391), (396, 399), (706, 0)],
  [(759, 389), (761, 393), (763, 381), (768, 397), (356, 385), (399, 407), (402, 411), (403, 415), (733, 0)],
  [(759, 389), (761, 393), (763, 381), (768, 397), (288, 307), (297, 311), (305, 315), (313, 319), (323, 333), (324, 337), (325, 341), (779, 409), (762, 391), (767, 413), (770, 382), (344, 385), (349, 407), (350, 411), (351, 415), (708, 0)],
  [(765, 473), (771, 457), (773, 465), (780, 329), (726, 468), (764, 463), (772, 459), (774, 467), (457, 471), (459, 479), (778, 0)],
  [(742, 625), (745, 633), (753, 609), (780, 329), (781, 490), (764, 463), (427, 459), (455, 467), (463, 471), (474, 475), (478, 479), (751, 621), (757, 617), (758, 614), (570, 613), (581, 629), (705, 0)],
  [(748, 567), (756, 541), (780, 329), (495, 535), (503, 537), (510, 539), (523, 543), (529, 545), (538, 549), (715, 0)],
  [(755, 553), (756, 541), (505, 537), (531, 545), (552, 557), (754, 0)],
  [(748, 567), (490, 535), (499, 539), (500, 543), (501, 547), (502, 551), (503, 555), (504, 559), (505, 569), (696, 0)],
  [(748, 567), (492, 535), (507, 539), (520, 543), (527, 547), (528, 551), (529, 555), (530, 559), (531, 569), (696, 0)],
  [(780, 329), (68, 115), (86, 119), (94, 127), (99, 129), (104, 131), (716, 0)],
  [(780, 329), (629, 651), (643, 655), (655, 659), (664, 663), (718, 0)],
  [(652, 667), (653, 671), (654, 675), (728, 0)],
  [(780, 329), (628, 651), (642, 655), (663, 663), (718, 0)],
  [(780, 329), (788, 679), (789, 659), (790, 675), (717, 670), (627, 651), (641, 655), (662, 663), (718, 0)],
  [(623, 651), (637, 655), (644, 659), (645, 663), (646, 667), (647, 671), (648, 675), (649, 679), (693, 0)],
  [(780, 329), (293, 307), (302, 311), (310, 315), (318, 319), (330, 333), (333, 337), (334, 341), (720, 0)],
  [(780, 329), (291, 307), (300, 311), (308, 315), (316, 319), (329, 333), (331, 337), (332, 341), (720, 0)],
  [(748, 567), (756, 541), (780, 329), (785, 537), (786, 545), (783, 555), (724, 548), (493, 535), (508, 539), (521, 543), (532, 547), (537, 551), (539, 559), (696, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(748, 567), (795, 532), (482, 535), (483, 539), (484, 543), (485, 547), (486, 551), (487, 555), (488, 559), (696, 0)],
  [(755, 553), (756, 541), (785, 537), (786, 545), (425, 459), (439, 463), (453, 467), (461, 471), (472, 475), (476, 479), (480, 493), (754, 0)],
  [(432, 461), (472, 487), (473, 489), (475, 493), (782, 0)],
  [(755, 553), (756, 541), (785, 537), (786, 545), (426, 459), (440, 463), (454, 467), (462, 471), (473, 475), (477, 479), (481, 493), (754, 0)],
  [(780, 329), (782, 460), (764, 463), (420, 459), (430, 467), (434, 491), (775, 0)],
  [(780, 329), (720, 340), (322, 327), (328, 331), (764, 463), (798, 475), (796, 568), (489, 533), (498, 535), (513, 539), (526, 543), (536, 547), (544, 551), (550, 555), (552, 557), (554, 559), (797, 487), (799, 489), (749, 615), (800, 492), (428, 459), (456, 467), (464, 471), (479, 479), (758, 0)],
  [(742, 625), (745, 633), (753, 609), (428, 459), (442, 463), (456, 467), (464, 471), (475, 475), (479, 479), (480, 487), (481, 489), (751, 621), (757, 617), (758, 614), (570, 613), (581, 629), (705, 0)],
  [(780, 329), (793, 339), (794, 335), (137, 191), (155, 195), (167, 199), (168, 207), (710, 0)],
  [(149, 193), (155, 197), (156, 207), (157, 209), (158, 211), (159, 213), (160, 215), (161, 217), (162, 219), (163, 221), (164, 223), (165, 225), (166, 227), (737, 115), (736, 127), (697, 118), (75, 117), (81, 129), (82, 131), (83, 133), (84, 135), (85, 137), (87, 141), (88, 143), (89, 145), (90, 147), (91, 149), (92, 151), (700, 0)],
  [(780, 329), (793, 339), (794, 335), (737, 115), (803, 197), (787, 139), (804, 195), (710, 190), (136, 193), (139, 209), (140, 211), (141, 213), (142, 215), (143, 217), (144, 219), (145, 221), (146, 223), (147, 225), (148, 227), (697, 118), (736, 127), (75, 117), (81, 129), (82, 131), (83, 133), (84, 135), (85, 137), (87, 141), (88, 143), (89, 145), (90, 147), (91, 149), (92, 151), (700, 0)],
  [(793, 339), (794, 335), (737, 115), (803, 197), (805, 198), (787, 139), (150, 193), (174, 209), (175, 211), (176, 213), (177, 215), (178, 217), (179, 219), (180, 221), (181, 223), (182, 225), (183, 227), (697, 118), (736, 127), (75, 117), (81, 129), (82, 131), (83, 133), (84, 135), (85, 137), (87, 141), (88, 143), (89, 145), (90, 147), (91, 149), (92, 151), (700, 0)],
  [(75, 117), (80, 127), (81, 129), (82, 131), (83, 133), (84, 135), (85, 137), (86, 139), (87, 141), (88, 143), (89, 145), (90, 147), (91, 149), (92, 151), (700, 0)],
  [(216, 269), (227, 273), (228, 277), (229, 287), (230, 289), (231, 291), (232, 293), (233, 295), (234, 297), (235, 299), (236, 303), (721, 0)],
  [(614, 651), (615, 655), (616, 659), (617, 663), (618, 667), (619, 671), (620, 675), (621, 679), (693, 0)],
  [(792, 657), (793, 339), (794, 335), (621, 649), (636, 653), (660, 661), (788, 0)],
  [(222, 269), (240, 273), (254, 277), (263, 287), (272, 291), (275, 295), (276, 299), (278, 303), (730, 0)],
  [(792, 657), (793, 339), (794, 335), (236, 271), (251, 275), (261, 279), (266, 287), (271, 289), (278, 293), (283, 297), (285, 301), (791, 0)],
  [(669, 707), (670, 711), (671, 715), (672, 719), (731, 0)],
  [(780, 329), (793, 339), (794, 335), (143, 191), (161, 195), (178, 199), (185, 207), (710, 0)],
  [(226, 269), (242, 273), (256, 277), (265, 287), (270, 289), (274, 291), (277, 293), (280, 295), (282, 297), (284, 299), (285, 303), (721, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(624, 651), (638, 655), (650, 659), (656, 663), (657, 667), (658, 671), (659, 675), (660, 679), (693, 0)],
  [(622, 651), (630, 655), (631, 659), (632, 663), (633, 667), (634, 671), (635, 675), (636, 679), (693, 0)],
  [(289, 307), (298, 311), (306, 315), (314, 319), (326, 333), (327, 337), (801, 0)],
  [(224, 269), (241, 273), (255, 277), (264, 287), (273, 291), (279, 295), (281, 299), (283, 303), (730, 0)],
  [(780, 329), (793, 339), (794, 335), (818, 331), (667, 689), (671, 691), (675, 693), (679, 695), (683, 697), (687, 699), (691, 701), (707, 0)],
  [(780, 329), (793, 339), (794, 335), (818, 331), (0, 47), (1, 49), (2, 51), (3, 53), (4, 55), (5, 57), (6, 59), (7, 61), (8, 63), (9, 65), (10, 67), (11, 71), (12, 75), (820, 715), (813, 691), (699, 718), (668, 689), (676, 693), (680, 695), (684, 697), (688, 699), (692, 701), (707, 0)],
  [(780, 329), (793, 339), (794, 335), (818, 331), (668, 689), (672, 691), (676, 693), (680, 695), (684, 697), (688, 699), (692, 701), (707, 0)],
  [(792, 657), (816, 661), (817, 653), (216, 271), (217, 275), (218, 279), (219, 287), (220, 289), (221, 291), (222, 293), (223, 295), (224, 297), (225, 299), (226, 301), (698, 0)],
  [(792, 657), (793, 339), (794, 335), (816, 661), (817, 653), (818, 331), (235, 271), (250, 275), (260, 279), (269, 289), (276, 293), (281, 297), (284, 301), (801, 318), (312, 327), (809, 649), (791, 0)],
  [(792, 657), (816, 661), (817, 653), (217, 269), (237, 273), (243, 277), (244, 287), (245, 289), (246, 291), (247, 293), (248, 295), (249, 297), (250, 299), (738, 0)],
  [(792, 657), (793, 339), (794, 335), (816, 661), (817, 653), (818, 331), (808, 271), (811, 293), (815, 301), (819, 297), (823, 269), (825, 275), (812, 303), (791, 278), (238, 273), (252, 277), (258, 291), (259, 295), (721, 0)],
  [(793, 339), (794, 335), (816, 661), (817, 653), (818, 331), (801, 318), (824, 299), (312, 327), (319, 341), (809, 649), (787, 139), (814, 217), (821, 39), (812, 303), (823, 269), (804, 195), (806, 206), (138, 191), (173, 199), (184, 213), (186, 221), (187, 225), (826, 288), (239, 273), (253, 277), (267, 291), (268, 295), (730, 0)],
  [(792, 657), (816, 661), (817, 653), (617, 649), (625, 651), (639, 655), (651, 659), (661, 667), (662, 671), (663, 675), (664, 679), (727, 0)],
  [(780, 329), (792, 657), (793, 339), (794, 335), (816, 661), (817, 653), (818, 331), (618, 649), (626, 651), (640, 655), (652, 659), (661, 663), (718, 0)],
  [(780, 329), (792, 657), (793, 339), (794, 335), (816, 661), (817, 653), (818, 331), (801, 318), (827, 286), (312, 327), (809, 649), (229, 271), (244, 275), (257, 279), (262, 289), (263, 293), (264, 297), (265, 301), (810, 679), (829, 667), (828, 663), (789, 659), (790, 675), (728, 670), (627, 651), (641, 655), (718, 0)],
  [(780, 329), (792, 657), (793, 339), (794, 335), (816, 661), (817, 653), (818, 331), (829, 667), (788, 679), (789, 659), (790, 675), (728, 670), (627, 651), (641, 655), (718, 0)],
  [(16, 47), (20, 49), (24, 51), (28, 53), (32, 55), (36, 57), (40, 59), (45, 61), (49, 63), (53, 65), (56, 67), (59, 71), (60, 75), (699, 0)],
  [(79, 117), (97, 127), (102, 129), (107, 131), (111, 133), (115, 135), (120, 137), (124, 139), (127, 141), (130, 143), (132, 145), (134, 147), (135, 151), (701, 0)],
  [(150, 193), (167, 197), (173, 207), (174, 209), (175, 211), (176, 213), (177, 215), (178, 217), (179, 219), (180, 221), (181, 223), (183, 227), (722, 0)],
  [(614, 651), (615, 655), (616, 659), (617, 663), (618, 667), (619, 671), (620, 675), (621, 679), (693, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(136, 193), (137, 197), (139, 209), (140, 211), (142, 215), (144, 219), (146, 223), (148, 227), (722, 0)],
  [(802, 493), (489, 533), (526, 543), (550, 555), (784, 0)],
  [(748, 567), (496, 535), (511, 539), (524, 543), (534, 547), (542, 551), (548, 555), (551, 559), (552, 569), (696, 0)],
  [(748, 567), (482, 535), (483, 539), (484, 543), (485, 547), (486, 551), (487, 555), (488, 559), (489, 569), (696, 0)],
  [(287, 307), (296, 311), (304, 315), (312, 319), (320, 333), (321, 337), (801, 0)],
  [(802, 493), (840, 327), (290, 307), (299, 311), (307, 315), (315, 319), (800, 0)],
  [(802, 493), (840, 327), (841, 333), (800, 318), (830, 336), (317, 0)],
  [(792, 657), (793, 339), (794, 335), (816, 661), (817, 653), (818, 331), (835, 649), (840, 327), (808, 271), (811, 293), (815, 301), (819, 297), (825, 275), (826, 298), (791, 278), (260, 0)],
  [(835, 649), (840, 327), (808, 271), (811, 293), (815, 301), (819, 297), (843, 286), (825, 275), (257, 279), (828, 663), (831, 0)],
  [(816, 661), (817, 653), (818, 331), (835, 649), (840, 327), (844, 288), (823, 269), (812, 303), (239, 273), (253, 277), (262, 287), (267, 291), (268, 295), (269, 299), (730, 0)],
  [(12, 39), (46, 61), (54, 65), (58, 69), (60, 73), (735, 0)],
  [(11, 39), (44, 61), (52, 65), (57, 69), (59, 73), (735, 0)],
  [(14, 47), (18, 49), (22, 51), (26, 53), (30, 55), (34, 57), (38, 59), (47, 63), (50, 67), (52, 71), (54, 75), (731, 0)],
  [(739, 69), (832, 73), (848, 65), (846, 75), (847, 71), (735, 60), (13, 47), (17, 49), (21, 51), (25, 53), (29, 55), (33, 57), (37, 59), (41, 63), (42, 67), (731, 0)],
  [(151, 193), (169, 197), (184, 207), (188, 209), (192, 211), (196, 215), (197, 219), (199, 223), (201, 227), (711, 0)],
  [(136, 191), (149, 195), (150, 199), (151, 213), (152, 217), (153, 221), (154, 225), (845, 0)],
  [(137, 191), (155, 195), (167, 199), (169, 213), (170, 217), (171, 221), (172, 225), (845, 0)],
  [(154, 193), (172, 197), (187, 207), (191, 209), (195, 211), (200, 213), (204, 215), (207, 217), (210, 219), (212, 221), (214, 223), (215, 227), (722, 0)],
  [(834, 199), (836, 191), (853, 225), (851, 193), (852, 197), (845, 194), (157, 209), (158, 211), (160, 215), (162, 219), (164, 223), (166, 227), (697, 0)],
  [(834, 199), (853, 225), (854, 206), (138, 191), (156, 195), (845, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(780, 329), (793, 339), (794, 335), (818, 331), (840, 327), (665, 689), (669, 691), (673, 693), (681, 697), (689, 701), (729, 0)],
  [(77, 117), (95, 127), (100, 129), (105, 131), (109, 133), (113, 135), (122, 139), (125, 143), (126, 147), (128, 151), (849, 0)],
  [(737, 115), (807, 119), (739, 69), (832, 73), (848, 65), (857, 141), (833, 149), (734, 144), (78, 117), (96, 127), (101, 129), (106, 131), (110, 133), (114, 135), (118, 137), (123, 139), (129, 143), (131, 147), (133, 151), (713, 0)],
  [(780, 329), (793, 339), (794, 335), (818, 331), (840, 327), (666, 689), (670, 691), (674, 693), (682, 697), (690, 701), (729, 0)],
  [(139, 191), (157, 195), (174, 199), (188, 213), (189, 217), (190, 221), (191, 225), (845, 0)],
  [(153, 193), (171, 197), (186, 207), (190, 209), (194, 211), (198, 213), (203, 215), (209, 219), (211, 223), (213, 227), (858, 0)],
  [(737, 115), (807, 119), (832, 73), (861, 221), (851, 193), (852, 197), (860, 209), (833, 149), (855, 216), (185, 207), (193, 211), (202, 215), (205, 219), (206, 223), (208, 227), (858, 0)],
  [(72, 115), (90, 119), (119, 137), (126, 141), (131, 145), (134, 149), (850, 0)],
  [(76, 117), (93, 127), (98, 129), (103, 131), (108, 133), (112, 135), (116, 139), (117, 143), (119, 147), (121, 151), (849, 0)],
  [(840, 327), (841, 333), (842, 306), (286, 319), (292, 337), (294, 341), (820, 715), (821, 39), (822, 719), (856, 707), (859, 711), (737, 115), (807, 119), (739, 69), (832, 73), (848, 65), (857, 141), (862, 212), (864, 137), (833, 149), (863, 147), (850, 144), (78, 117), (96, 127), (101, 129), (106, 131), (110, 133), (114, 135), (123, 139), (129, 143), (133, 151), (713, 0)],
  [(748, 567), (755, 553), (756, 541), (785, 537), (786, 545), (802, 493), (838, 557), (839, 533), (425, 459), (439, 463), (453, 467), (461, 471), (472, 475), (476, 479), (702, 548), (837, 569), (521, 543), (538, 555), (747, 0)],
  [(737, 115), (807, 119), (739, 69), (832, 73), (848, 65), (857, 141), (864, 137), (151, 193), (169, 197), (184, 207), (188, 209), (192, 211), (196, 215), (197, 219), (199, 223), (201, 227), (863, 147), (833, 149), (711, 144), (78, 117), (96, 127), (101, 129), (106, 131), (110, 133), (114, 135), (123, 139), (129, 143), (133, 151), (713, 0)],
  [(780, 329), (793, 339), (794, 335), (818, 331), (840, 327), (707, 340), (294, 307), (303, 311), (311, 315), (830, 0)],
  [(748, 567), (755, 553), (756, 541), (780, 329), (785, 537), (786, 545), (802, 493), (838, 557), (839, 533), (840, 327), (866, 487), (290, 307), (299, 311), (307, 315), (315, 319), (841, 488), (764, 463), (798, 475), (426, 459), (454, 467), (462, 471), (477, 479), (702, 548), (837, 569), (521, 543), (538, 555), (747, 0)],
  [(748, 567), (755, 553), (756, 541), (785, 537), (786, 545), (802, 493), (838, 557), (839, 533), (426, 459), (440, 463), (454, 467), (462, 471), (473, 475), (477, 479), (702, 548), (837, 569), (521, 543), (538, 555), (747, 0)],
  [(840, 327), (866, 487), (869, 333), (870, 489), (865, 310), (295, 319), (301, 337), (303, 341), (820, 715), (821, 39), (822, 719), (856, 707), (859, 711), (862, 212), (867, 0)],
  [(869, 333), (871, 314), (665, 689), (669, 691), (673, 693), (677, 695), (681, 697), (685, 699), (689, 701), (309, 337), (868, 0)],
  [(780, 329), (793, 339), (794, 335), (818, 331), (840, 327), (869, 333), (871, 314), (141, 191), (184, 207), (192, 211), (196, 215), (198, 221), (309, 337), (311, 341), (872, 707), (820, 715), (821, 39), (822, 719), (867, 710), (666, 689), (670, 691), (674, 693), (678, 695), (682, 697), (686, 699), (690, 701), (707, 0)],
  [(869, 333), (871, 314), (666, 689), (670, 691), (674, 693), (678, 695), (682, 697), (686, 699), (690, 701), (309, 337), (868, 0)],
  [(780, 329), (793, 339), (794, 335), (818, 331), (840, 327), (869, 333), (871, 314), (873, 213), (874, 711), (309, 337), (311, 341), (820, 715), (821, 39), (822, 719), (862, 706), (665, 689), (669, 691), (673, 693), (677, 695), (681, 697), (685, 699), (689, 701), (707, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 796 then (if i < 756 then hintsAtPart0[i-736]?.getD [] else (if i < 776 then hintsAtPart1[i-756]?.getD [] else hintsAtPart2[i-776]?.getD [])) else (if i < 836 then (if i < 816 then hintsAtPart3[i-796]?.getD [] else hintsAtPart4[i-816]?.getD []) else (if i < 856 then hintsAtPart5[i-836]?.getD [] else hintsAtPart6[i-856]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (736+i)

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
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 736) : testSeed i = true := by
  have partition : List.range 736 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) := by decide +kernel
  have all : (List.range 736).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720]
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
theorem allRupChunk132 : (List.range' 132 8).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 140) : testRup i = true := by
  have partition : List.range 140 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 8) := by decide +kernel
  have all : (List.range 140).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 736 875 allSeeds
  · intro j lo hi
    have check := allRup (j-736) (by omega)
    have e : 736+(j-736) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30808_aux

theorem PEqualNP.Outside.L_lib_30808 :
    let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [0, 18], [0, 1]]
    ∀ M : List (List ℕ), M.length = 19 →
      (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30808_aux.verified M hM
