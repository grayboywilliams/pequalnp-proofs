import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31103_aux
def base : List (List ℕ) := [[3, 4], [0, 2], [7, 8], [1, 4, 5], [2, 5, 6], [1, 2, 6], [1, 2], [0, 8, 9], [1, 9, 10], [0, 10, 11], [1, 11, 12], [0, 12, 13], [1, 13, 14], [0, 14, 15], [1, 15, 16], [0, 16, 17], [1, 17, 18], [0, 18, 19], [1, 19, 20], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [0, 1, 31], [0, 1]]
def n : ℕ := 32
def s : ℕ := 19
def t : ℕ := 31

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
  [71, 73],
  [71, 79],
  [71, 103],
  [73, 75],
  [73, 79],
  [73, 103],
  [73, 105],
  [73, 107],
  [73, 109],
  [73, 111],
  [73, 113],
  [73, 115],
  [73, 125],
  [75, 79],
  [75, 103],
  [75, 105],
  [75, 107],
  [75, 109],
  [75, 111],
  [75, 113]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [75, 115],
  [75, 125],
  [77, 79],
  [77, 103],
  [79, 83],
  [79, 85],
  [79, 87],
  [79, 89],
  [79, 91],
  [79, 93],
  [79, 95],
  [79, 97],
  [79, 99],
  [79, 101],
  [79, 103],
  [79, 105],
  [79, 107],
  [79, 109],
  [79, 111],
  [79, 113]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [79, 115],
  [79, 117],
  [79, 119],
  [79, 121],
  [79, 123],
  [79, 125],
  [79, 127],
  [81, 103],
  [83, 103],
  [85, 103],
  [87, 103],
  [89, 103],
  [91, 103],
  [93, 103],
  [95, 103],
  [97, 103],
  [99, 103],
  [103, 107],
  [103, 109],
  [103, 111]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [103, 113],
  [103, 115],
  [103, 117],
  [103, 119],
  [103, 121],
  [103, 123],
  [103, 125],
  [103, 127],
  [105, 115],
  [107, 115],
  [109, 115],
  [111, 115],
  [115, 125],
  [129, 131],
  [129, 149],
  [129, 151],
  [129, 153],
  [129, 155],
  [129, 157],
  [129, 159]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [129, 161],
  [129, 163],
  [129, 165],
  [129, 171],
  [129, 183],
  [129, 187],
  [131, 135],
  [131, 139],
  [131, 141],
  [131, 147],
  [131, 175],
  [131, 177],
  [131, 179],
  [131, 191],
  [135, 141],
  [135, 147],
  [135, 149],
  [135, 151],
  [135, 153],
  [135, 155]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [135, 157],
  [135, 159],
  [135, 161],
  [135, 163],
  [135, 165],
  [135, 171],
  [135, 175],
  [135, 179],
  [135, 183],
  [135, 187],
  [135, 191],
  [139, 149],
  [139, 151],
  [139, 153],
  [139, 155],
  [139, 157],
  [139, 159],
  [139, 161],
  [139, 163],
  [139, 165]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [139, 171],
  [139, 183],
  [139, 187],
  [141, 149],
  [141, 153],
  [141, 157],
  [141, 161],
  [141, 165],
  [141, 167],
  [141, 169],
  [141, 177],
  [141, 179],
  [141, 181],
  [141, 183],
  [141, 185],
  [141, 187],
  [141, 189],
  [147, 149],
  [147, 153],
  [147, 157]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [147, 161],
  [147, 165],
  [147, 179],
  [147, 181],
  [147, 183],
  [147, 185],
  [147, 187],
  [147, 189],
  [149, 153],
  [149, 157],
  [149, 165],
  [149, 177],
  [149, 179],
  [149, 181],
  [149, 183],
  [149, 185],
  [149, 187],
  [149, 189],
  [149, 191],
  [151, 177]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [151, 179],
  [151, 181],
  [151, 183],
  [151, 185],
  [151, 189],
  [153, 159],
  [153, 161],
  [153, 163],
  [153, 169],
  [153, 171],
  [153, 173],
  [153, 175],
  [153, 177],
  [153, 179],
  [153, 181],
  [153, 183],
  [153, 185],
  [153, 191],
  [155, 177],
  [155, 179]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [155, 181],
  [155, 183],
  [155, 185],
  [155, 189],
  [157, 175],
  [157, 177],
  [157, 179],
  [157, 181],
  [157, 183],
  [157, 185],
  [157, 187],
  [157, 189],
  [157, 191],
  [159, 177],
  [159, 179],
  [159, 181],
  [159, 183],
  [159, 185],
  [159, 187],
  [159, 189]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [161, 177],
  [161, 179],
  [161, 181],
  [161, 183],
  [161, 185],
  [161, 187],
  [161, 189],
  [161, 191],
  [163, 177],
  [163, 179],
  [163, 181],
  [163, 183],
  [163, 185],
  [163, 187],
  [163, 189],
  [165, 177],
  [165, 179],
  [165, 181],
  [165, 183],
  [165, 185]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [165, 187],
  [165, 189],
  [165, 191],
  [167, 191],
  [169, 183],
  [169, 187],
  [169, 191],
  [171, 177],
  [171, 181],
  [171, 183],
  [171, 185],
  [171, 187],
  [171, 189],
  [173, 183],
  [173, 187],
  [175, 181],
  [175, 183],
  [175, 185],
  [175, 187],
  [175, 189]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [177, 183],
  [177, 187],
  [177, 191],
  [179, 181],
  [179, 183],
  [179, 185],
  [179, 187],
  [179, 189],
  [179, 191],
  [181, 187],
  [181, 191],
  [183, 185],
  [183, 187],
  [183, 189],
  [183, 191],
  [185, 187],
  [185, 191],
  [187, 189],
  [187, 191],
  [189, 191]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [391, 393],
  [391, 399],
  [391, 419],
  [391, 421],
  [391, 425],
  [391, 427],
  [391, 443],
  [391, 445],
  [393, 395],
  [393, 401],
  [393, 405],
  [393, 409],
  [393, 413],
  [393, 417],
  [393, 429],
  [393, 433],
  [393, 437],
  [393, 439],
  [393, 441],
  [393, 447]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [395, 409],
  [399, 405],
  [399, 409],
  [399, 413],
  [399, 417],
  [399, 429],
  [399, 433],
  [399, 437],
  [399, 439],
  [399, 441],
  [399, 447],
  [401, 405],
  [401, 407],
  [401, 409],
  [401, 411],
  [401, 413],
  [401, 415],
  [401, 417],
  [401, 419],
  [401, 421]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [401, 423],
  [401, 425],
  [401, 427],
  [401, 429],
  [401, 437],
  [401, 439],
  [401, 441],
  [401, 443],
  [401, 445],
  [401, 447],
  [403, 417],
  [405, 417],
  [405, 419],
  [405, 421],
  [405, 425],
  [405, 427],
  [405, 443],
  [405, 445],
  [407, 417],
  [409, 417]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [409, 419],
  [409, 421],
  [409, 425],
  [409, 427],
  [409, 437],
  [409, 439],
  [409, 441],
  [409, 443],
  [409, 445],
  [409, 447],
  [411, 437],
  [411, 439],
  [411, 441],
  [411, 447],
  [413, 419],
  [413, 421],
  [413, 425],
  [413, 427],
  [413, 437],
  [413, 439]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [413, 441],
  [413, 443],
  [413, 445],
  [413, 447],
  [415, 437],
  [415, 439],
  [415, 441],
  [415, 447],
  [417, 421],
  [417, 423],
  [417, 425],
  [417, 427],
  [417, 433],
  [417, 435],
  [417, 437],
  [417, 439],
  [417, 441],
  [417, 443],
  [417, 445],
  [419, 429]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [419, 433],
  [419, 437],
  [419, 439],
  [419, 441],
  [419, 443],
  [419, 447],
  [421, 429],
  [421, 433],
  [421, 437],
  [421, 441],
  [421, 447],
  [423, 437],
  [423, 439],
  [423, 441],
  [423, 447],
  [425, 429],
  [425, 433],
  [425, 437],
  [425, 439],
  [425, 441]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [425, 447],
  [427, 429],
  [427, 433],
  [427, 437],
  [427, 441],
  [427, 447],
  [429, 437],
  [429, 439],
  [429, 441],
  [429, 443],
  [429, 445],
  [429, 447],
  [433, 443],
  [433, 445],
  [437, 445],
  [439, 445],
  [441, 445],
  [445, 447],
  [70, 74, 78, 102, 104, 106, 108, 110, 112, 114],
  [72, 78, 102, 104, 106, 108, 110, 112, 114]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [72, 74, 78, 102, 104, 106, 108, 110],
  [72, 74, 78, 102, 114],
  [70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126],
  [394, 400, 416, 418, 420, 436, 438, 440, 442, 444, 446],
  [392, 400, 416, 418, 420, 436, 438, 440, 442, 444, 446],
  [72, 74, 102, 104, 106, 108, 110, 112, 114, 130, 134, 140, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 180, 182, 184, 186, 188, 190],
  [72, 74, 76, 82, 86, 90, 94, 98, 106, 108, 110, 126, 130, 134, 148, 152, 156, 160, 164, 166, 168, 176, 178, 180, 182, 184, 186, 188],
  [72, 74, 86, 88, 90, 102, 124, 130, 134, 140, 146, 148, 156, 158, 160, 162, 164, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 190],
  [72, 74, 82, 84, 86, 88, 90, 94, 96, 98, 102, 104, 106, 108, 110, 112, 114, 130, 134, 140, 156, 164, 180, 182, 184, 186, 188, 190],
  [72, 74, 102, 114, 116, 118, 130, 134, 140, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 168, 170, 172, 174, 176, 184, 186, 188, 190],
  [72, 74, 86, 88, 90, 102, 122, 130, 134, 140, 146, 148, 156, 158, 160, 162, 164, 168, 170, 172, 174, 176, 178, 180, 182, 184, 188, 190],
  [72, 74, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 130, 134, 140, 146, 148, 180, 182, 184, 186, 188, 190],
  [128, 134, 138, 140, 146, 174, 176, 178, 190, 392, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 436, 438, 440, 442, 444],
  [392, 398, 400, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 444],
  [390, 400, 404, 408, 412, 416, 428, 432, 436, 440, 446],
  [392, 398, 400, 402, 404, 406, 408, 420, 422, 424, 432, 434, 436, 438, 440, 442, 444],
  [70, 72, 74, 102, 104, 108, 112, 116, 120, 124, 130, 140, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 170, 174, 178, 182, 186, 190],
  [78, 102, 104, 106, 108, 110, 112, 114],
  [102, 104, 108, 112, 116, 120, 124, 130, 140, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 170, 174, 178, 182, 186, 190, 106, 110, 114],
  [103, 106, 96, 94, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [106, 108, 96, 94, 110, 112, 114, 116, 118, 120, 122, 124, 126, 130, 140, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 170, 174, 178, 182, 186, 190],
  [115, 72, 74, 102, 124, 130, 140, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 170, 174, 178, 182, 186, 190],
  [72, 74, 102, 124, 130, 140, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 170, 174, 178, 182, 186, 190],
  [74, 102, 106, 124, 130, 140, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 170, 174, 178, 182, 186, 190],
  [102, 124, 130, 140, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 170, 174, 178, 182, 186, 190, 106],
  [102, 124, 130, 140, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 170, 174, 178, 182, 186, 190],
  [124, 130, 94, 96, 140, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 170, 174, 178, 182, 186, 190],
  [125],
  [79, 72, 134, 106, 130, 74, 148, 152, 156, 160, 164, 166, 168, 176, 178, 180, 182, 184, 186, 188],
  [72, 106, 134, 130, 74, 148, 152, 156, 160, 164, 166, 168, 176, 178, 180, 182, 184, 186, 188, 102],
  [73],
  [78, 114, 106, 108, 110, 102],
  [153, 130, 106, 108, 110, 114, 102, 156, 164, 182, 186],
  [191, 188, 74, 148, 106, 156, 160, 164, 152, 134, 178, 180, 182, 184, 186, 130, 102],
  [188, 134, 148, 106, 156, 160, 164, 130, 178, 180, 182, 184, 186, 102, 108, 110, 114],
  [189, 130, 110, 106, 112, 114, 116, 118, 120, 122, 126, 94, 96, 108, 148, 152, 156, 160, 164, 178, 182, 186],
  [181, 140, 110, 106, 112, 114, 116, 118, 120, 122, 126, 94, 96, 130, 148, 190, 152, 108, 156, 160, 164, 178, 182, 186],
  [175, 180, 106, 156, 160, 164, 130, 178, 182, 148, 186, 102, 108, 110, 114],
  [135, 140, 102, 148, 156, 160, 164, 178, 182, 186, 130, 152, 190, 74, 174],
  [140, 190, 148, 156, 160, 164, 178, 182, 186, 130, 102, 106, 108, 110, 114]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [141, 130, 106, 156, 160, 164, 148, 178, 182, 186, 102, 108, 110, 114],
  [130, 160, 106, 156, 148, 164, 178, 182, 186, 102, 108, 110, 114],
  [427, 440, 408, 412, 416, 428, 436, 404],
  [447, 440, 140, 146, 174, 176, 178, 190, 128, 134, 404, 408, 412, 416, 418, 420, 428, 436, 438, 138],
  [392, 422, 140, 146, 174, 176, 178, 190, 128, 134, 404, 408, 412, 138, 416, 418, 420, 428, 436, 438, 440, 442, 444],
  [393, 444, 418, 420, 436, 438, 440, 442, 416, 446],
  [444, 442, 146, 174, 176, 178, 190, 128, 134, 404, 408, 412, 138, 416, 418, 420, 428, 436, 438, 440, 140],
  [442, 440, 408, 412, 416, 418, 420, 428, 436, 404, 146, 174, 176, 178, 190, 128, 134, 138, 438, 140],
  [440, 438, 412, 416, 418, 420, 428, 436, 404, 146, 174, 176, 178, 190, 128, 134, 138, 408, 140],
  [441, 428, 412, 416, 418, 420, 408],
  [427],
  [425, 400, 436, 438, 444, 420, 440, 418, 416],
  [399, 400, 436, 438, 444, 420, 440, 418, 416],
  [442, 400, 392, 408, 420, 436, 438, 440, 444, 416, 418],
  [129, 176, 140, 174, 178, 146, 134, 190],
  [176, 146, 140, 174, 178, 190, 134, 436, 442, 404, 408, 412, 416, 418, 420, 428, 444, 438, 440],
  [103],
  [146, 174, 190, 140, 74, 178, 134, 436, 442, 404, 408, 412, 416, 418, 420, 428, 444, 438, 440],
  [147, 114, 106, 108, 110],
  [161, 186, 108, 110, 114, 130, 156, 164, 182, 106]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [186, 182, 108, 110, 114, 130, 156, 164, 106, 178],
  [182, 164, 156, 130, 178, 108, 110, 114, 106],
  [164, 130, 156, 114, 178, 108, 110, 106],
  [130, 156, 108, 110, 114, 106, 178],
  [405, 408, 442, 420, 436, 438, 440, 444, 416, 418],
  [393, 418, 420, 436, 438, 440, 442, 416, 444],
  [409, 418, 436, 438, 444, 420, 440, 416, 442],
  [131, 146, 140, 190, 178, 134, 436, 416, 418, 420, 444, 438, 440, 442],
  [75],
  [107],
  [178, 190, 436, 442, 134, 140, 416, 418, 420, 114, 444, 438, 440],
  [191],
  [115],
  [418, 420, 416, 442, 436, 440, 178, 134, 131, 438],
  [420, 438, 436, 442, 440, 416, 178, 134, 131],
  [421],
  [439],
  [393],
  [135],
  [130, 178]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [440, 436, 416, 178],
  [441],
  [178, 416],
  [179],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 240 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])))) else (if i < 360 then (if i < 300 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD [])) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))) else (if i < 420 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD [])) else (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 3, 4),
  (1, 1, 3, 7),
  (1, 1, 3, 19),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 19),
  (1, 1, 4, 20),
  (1, 1, 4, 21),
  (1, 1, 4, 22),
  (1, 1, 4, 23),
  (1, 1, 4, 24),
  (1, 1, 4, 25),
  (1, 1, 4, 30),
  (1, 1, 5, 7),
  (1, 1, 5, 19),
  (1, 1, 5, 20),
  (1, 1, 5, 21),
  (1, 1, 5, 22),
  (1, 1, 5, 23),
  (1, 1, 5, 24)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 5, 25),
  (1, 1, 5, 30),
  (1, 1, 6, 7),
  (1, 1, 6, 19),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 7, 15),
  (1, 1, 7, 16),
  (1, 1, 7, 17),
  (1, 1, 7, 18),
  (1, 1, 7, 19),
  (1, 1, 7, 20),
  (1, 1, 7, 21),
  (1, 1, 7, 22),
  (1, 1, 7, 23),
  (1, 1, 7, 24)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 7, 25),
  (1, 1, 7, 26),
  (1, 1, 7, 27),
  (1, 1, 7, 28),
  (1, 1, 7, 29),
  (1, 1, 7, 30),
  (1, 1, 7, 31),
  (1, 1, 8, 19),
  (1, 1, 9, 19),
  (1, 1, 10, 19),
  (1, 1, 11, 19),
  (1, 1, 12, 19),
  (1, 1, 13, 19),
  (1, 1, 14, 19),
  (1, 1, 15, 19),
  (1, 1, 16, 19),
  (1, 1, 17, 19),
  (1, 1, 19, 21),
  (1, 1, 19, 22),
  (1, 1, 19, 23)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 19, 24),
  (1, 1, 19, 25),
  (1, 1, 19, 26),
  (1, 1, 19, 27),
  (1, 1, 19, 28),
  (1, 1, 19, 29),
  (1, 1, 19, 30),
  (1, 1, 19, 31),
  (1, 1, 20, 25),
  (1, 1, 21, 25),
  (1, 1, 22, 25),
  (1, 1, 23, 25),
  (1, 1, 25, 30),
  (1, 2, 0, 1),
  (1, 2, 0, 10),
  (1, 2, 0, 11),
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 0, 14),
  (1, 2, 0, 15)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 0, 16),
  (1, 2, 0, 17),
  (1, 2, 0, 18),
  (1, 2, 0, 21),
  (1, 2, 0, 27),
  (1, 2, 0, 29),
  (1, 2, 1, 3),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 9),
  (1, 2, 1, 23),
  (1, 2, 1, 24),
  (1, 2, 1, 25),
  (1, 2, 1, 31),
  (1, 2, 3, 6),
  (1, 2, 3, 9),
  (1, 2, 3, 10),
  (1, 2, 3, 11),
  (1, 2, 3, 12),
  (1, 2, 3, 13)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 3, 14),
  (1, 2, 3, 15),
  (1, 2, 3, 16),
  (1, 2, 3, 17),
  (1, 2, 3, 18),
  (1, 2, 3, 21),
  (1, 2, 3, 23),
  (1, 2, 3, 25),
  (1, 2, 3, 27),
  (1, 2, 3, 29),
  (1, 2, 3, 31),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 5, 15),
  (1, 2, 5, 16),
  (1, 2, 5, 17),
  (1, 2, 5, 18)
]

def keysAtPart6 : Array (Key) := #[
  (1, 2, 5, 21),
  (1, 2, 5, 27),
  (1, 2, 5, 29),
  (1, 2, 6, 10),
  (1, 2, 6, 12),
  (1, 2, 6, 14),
  (1, 2, 6, 16),
  (1, 2, 6, 18),
  (1, 2, 6, 19),
  (1, 2, 6, 20),
  (1, 2, 6, 24),
  (1, 2, 6, 25),
  (1, 2, 6, 26),
  (1, 2, 6, 27),
  (1, 2, 6, 28),
  (1, 2, 6, 29),
  (1, 2, 6, 30),
  (1, 2, 9, 10),
  (1, 2, 9, 12),
  (1, 2, 9, 14)
]

def keysAtPart7 : Array (Key) := #[
  (1, 2, 9, 16),
  (1, 2, 9, 18),
  (1, 2, 9, 25),
  (1, 2, 9, 26),
  (1, 2, 9, 27),
  (1, 2, 9, 28),
  (1, 2, 9, 29),
  (1, 2, 9, 30),
  (1, 2, 10, 12),
  (1, 2, 10, 14),
  (1, 2, 10, 18),
  (1, 2, 10, 24),
  (1, 2, 10, 25),
  (1, 2, 10, 26),
  (1, 2, 10, 27),
  (1, 2, 10, 28),
  (1, 2, 10, 29),
  (1, 2, 10, 30),
  (1, 2, 10, 31),
  (1, 2, 11, 24)
]

def keysAtPart8 : Array (Key) := #[
  (1, 2, 11, 25),
  (1, 2, 11, 26),
  (1, 2, 11, 27),
  (1, 2, 11, 28),
  (1, 2, 11, 30),
  (1, 2, 12, 15),
  (1, 2, 12, 16),
  (1, 2, 12, 17),
  (1, 2, 12, 20),
  (1, 2, 12, 21),
  (1, 2, 12, 22),
  (1, 2, 12, 23),
  (1, 2, 12, 24),
  (1, 2, 12, 25),
  (1, 2, 12, 26),
  (1, 2, 12, 27),
  (1, 2, 12, 28),
  (1, 2, 12, 31),
  (1, 2, 13, 24),
  (1, 2, 13, 25)
]

def keysAtPart9 : Array (Key) := #[
  (1, 2, 13, 26),
  (1, 2, 13, 27),
  (1, 2, 13, 28),
  (1, 2, 13, 30),
  (1, 2, 14, 23),
  (1, 2, 14, 24),
  (1, 2, 14, 25),
  (1, 2, 14, 26),
  (1, 2, 14, 27),
  (1, 2, 14, 28),
  (1, 2, 14, 29),
  (1, 2, 14, 30),
  (1, 2, 14, 31),
  (1, 2, 15, 24),
  (1, 2, 15, 25),
  (1, 2, 15, 26),
  (1, 2, 15, 27),
  (1, 2, 15, 28),
  (1, 2, 15, 29),
  (1, 2, 15, 30)
]

def keysAtPart10 : Array (Key) := #[
  (1, 2, 16, 24),
  (1, 2, 16, 25),
  (1, 2, 16, 26),
  (1, 2, 16, 27),
  (1, 2, 16, 28),
  (1, 2, 16, 29),
  (1, 2, 16, 30),
  (1, 2, 16, 31),
  (1, 2, 17, 24),
  (1, 2, 17, 25),
  (1, 2, 17, 26),
  (1, 2, 17, 27),
  (1, 2, 17, 28),
  (1, 2, 17, 29),
  (1, 2, 17, 30),
  (1, 2, 18, 24),
  (1, 2, 18, 25),
  (1, 2, 18, 26),
  (1, 2, 18, 27),
  (1, 2, 18, 28)
]

def keysAtPart11 : Array (Key) := #[
  (1, 2, 18, 29),
  (1, 2, 18, 30),
  (1, 2, 18, 31),
  (1, 2, 19, 31),
  (1, 2, 20, 27),
  (1, 2, 20, 29),
  (1, 2, 20, 31),
  (1, 2, 21, 24),
  (1, 2, 21, 26),
  (1, 2, 21, 27),
  (1, 2, 21, 28),
  (1, 2, 21, 29),
  (1, 2, 21, 30),
  (1, 2, 22, 27),
  (1, 2, 22, 29),
  (1, 2, 23, 26),
  (1, 2, 23, 27),
  (1, 2, 23, 28),
  (1, 2, 23, 29),
  (1, 2, 23, 30)
]

def keysAtPart12 : Array (Key) := #[
  (1, 2, 24, 27),
  (1, 2, 24, 29),
  (1, 2, 24, 31),
  (1, 2, 25, 26),
  (1, 2, 25, 27),
  (1, 2, 25, 28),
  (1, 2, 25, 29),
  (1, 2, 25, 30),
  (1, 2, 25, 31),
  (1, 2, 26, 29),
  (1, 2, 26, 31),
  (1, 2, 27, 28),
  (1, 2, 27, 29),
  (1, 2, 27, 30),
  (1, 2, 27, 31),
  (1, 2, 28, 29),
  (1, 2, 28, 31),
  (1, 2, 29, 30),
  (1, 2, 29, 31),
  (1, 2, 30, 31)
]

def keysAtPart13 : Array (Key) := #[
  (1, 6, 3, 4),
  (1, 6, 3, 7),
  (1, 6, 3, 17),
  (1, 6, 3, 18),
  (1, 6, 3, 20),
  (1, 6, 3, 21),
  (1, 6, 3, 29),
  (1, 6, 3, 30),
  (1, 6, 4, 5),
  (1, 6, 4, 8),
  (1, 6, 4, 10),
  (1, 6, 4, 12),
  (1, 6, 4, 14),
  (1, 6, 4, 16),
  (1, 6, 4, 22),
  (1, 6, 4, 24),
  (1, 6, 4, 26),
  (1, 6, 4, 27),
  (1, 6, 4, 28),
  (1, 6, 4, 31)
]

def keysAtPart14 : Array (Key) := #[
  (1, 6, 5, 12),
  (1, 6, 7, 10),
  (1, 6, 7, 12),
  (1, 6, 7, 14),
  (1, 6, 7, 16),
  (1, 6, 7, 22),
  (1, 6, 7, 24),
  (1, 6, 7, 26),
  (1, 6, 7, 27),
  (1, 6, 7, 28),
  (1, 6, 7, 31),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 8, 14),
  (1, 6, 8, 15),
  (1, 6, 8, 16),
  (1, 6, 8, 17),
  (1, 6, 8, 18)
]

def keysAtPart15 : Array (Key) := #[
  (1, 6, 8, 19),
  (1, 6, 8, 20),
  (1, 6, 8, 21),
  (1, 6, 8, 22),
  (1, 6, 8, 26),
  (1, 6, 8, 27),
  (1, 6, 8, 28),
  (1, 6, 8, 29),
  (1, 6, 8, 30),
  (1, 6, 8, 31),
  (1, 6, 9, 16),
  (1, 6, 10, 16),
  (1, 6, 10, 17),
  (1, 6, 10, 18),
  (1, 6, 10, 20),
  (1, 6, 10, 21),
  (1, 6, 10, 29),
  (1, 6, 10, 30),
  (1, 6, 11, 16),
  (1, 6, 12, 16)
]

def keysAtPart16 : Array (Key) := #[
  (1, 6, 12, 17),
  (1, 6, 12, 18),
  (1, 6, 12, 20),
  (1, 6, 12, 21),
  (1, 6, 12, 26),
  (1, 6, 12, 27),
  (1, 6, 12, 28),
  (1, 6, 12, 29),
  (1, 6, 12, 30),
  (1, 6, 12, 31),
  (1, 6, 13, 26),
  (1, 6, 13, 27),
  (1, 6, 13, 28),
  (1, 6, 13, 31),
  (1, 6, 14, 17),
  (1, 6, 14, 18),
  (1, 6, 14, 20),
  (1, 6, 14, 21),
  (1, 6, 14, 26),
  (1, 6, 14, 27)
]

def keysAtPart17 : Array (Key) := #[
  (1, 6, 14, 28),
  (1, 6, 14, 29),
  (1, 6, 14, 30),
  (1, 6, 14, 31),
  (1, 6, 15, 26),
  (1, 6, 15, 27),
  (1, 6, 15, 28),
  (1, 6, 15, 31),
  (1, 6, 16, 18),
  (1, 6, 16, 19),
  (1, 6, 16, 20),
  (1, 6, 16, 21),
  (1, 6, 16, 24),
  (1, 6, 16, 25),
  (1, 6, 16, 26),
  (1, 6, 16, 27),
  (1, 6, 16, 28),
  (1, 6, 16, 29),
  (1, 6, 16, 30),
  (1, 6, 17, 22)
]

def keysAtPart18 : Array (Key) := #[
  (1, 6, 17, 24),
  (1, 6, 17, 26),
  (1, 6, 17, 27),
  (1, 6, 17, 28),
  (1, 6, 17, 29),
  (1, 6, 17, 31),
  (1, 6, 18, 22),
  (1, 6, 18, 24),
  (1, 6, 18, 26),
  (1, 6, 18, 28),
  (1, 6, 18, 31),
  (1, 6, 19, 26),
  (1, 6, 19, 27),
  (1, 6, 19, 28),
  (1, 6, 19, 31),
  (1, 6, 20, 22),
  (1, 6, 20, 24),
  (1, 6, 20, 26),
  (1, 6, 20, 27),
  (1, 6, 20, 28)
]

def keysAtPart19 : Array (Key) := #[
  (1, 6, 20, 31),
  (1, 6, 21, 22),
  (1, 6, 21, 24),
  (1, 6, 21, 26),
  (1, 6, 21, 28),
  (1, 6, 21, 31),
  (1, 6, 22, 26),
  (1, 6, 22, 27),
  (1, 6, 22, 28),
  (1, 6, 22, 29),
  (1, 6, 22, 30),
  (1, 6, 22, 31),
  (1, 6, 24, 29),
  (1, 6, 24, 30),
  (1, 6, 26, 30),
  (1, 6, 27, 30),
  (1, 6, 28, 30),
  (1, 6, 30, 31),
  (2, 66584749, 0, 0),
  (2, 66584725, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 16253109, 0, 0),
  (2, 34078901, 0, 0),
  (2, 1835010, 0, 0),
  (2, 66649817, 0, 0),
  (2, 66649833, 0, 0),
  (2, 66584629, 0, 0),
  (2, 2132628874, 0, 0),
  (2, 1074280501, 0, 0),
  (2, 66829877, 0, 0),
  (2, 235405365, 0, 0),
  (2, 537409589, 0, 0),
  (2, 67106869, 0, 0),
  (2, 2088762390, 0, 0),
  (2, 1082126742, 0, 0),
  (2, 1790880497, 0, 0),
  (2, 2132549526, 0, 0),
  (2, 1431830589, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 360 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0))) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(399, 72), (0, 71), (3, 75), (398, 0)],
  [(417, 78), (1, 71), (4, 73), (13, 75), (416, 0)],
  [(2, 71), (5, 73), (14, 75), (23, 77), (34, 79), (47, 81), (48, 83), (49, 85), (50, 87), (51, 89), (52, 91), (53, 93), (56, 99), (402, 0)],
  [(419, 103), (418, 104), (6, 73), (15, 75), (35, 79), (401, 0)],
  [(40, 79), (68, 105), (69, 107), (70, 109), (71, 111), (400, 0)],
  [(421, 115), (401, 78), (1, 71), (35, 105), (37, 109), (39, 113), (41, 117), (43, 121), (416, 0)],
  [(422, 72), (0, 71), (4, 79), (6, 105), (8, 109), (9, 111), (10, 113), (11, 115), (398, 0)],
  [(423, 74), (3, 73), (13, 79), (15, 105), (17, 109), (18, 111), (19, 113), (20, 115), (399, 0)],
  [(424, 106), (7, 73), (16, 75), (422, 0)],
  [(425, 102), (2, 71), (5, 73), (14, 75), (23, 77), (34, 79), (47, 81), (48, 83), (49, 85), (50, 87), (51, 89), (52, 91), (53, 93), (56, 99), (57, 107), (58, 109), (59, 111), (60, 113), (61, 115), (62, 117), (63, 119), (64, 121), (65, 123), (67, 127), (402, 0)],
  [(12, 73), (21, 75), (45, 79), (66, 103), (72, 115), (401, 0)],
  [(22, 77), (24, 83), (26, 87), (28, 91), (30, 95), (32, 99), (37, 109), (38, 111), (46, 127), (406, 0)],
  [(428, 79), (401, 114), (68, 105), (70, 109), (71, 111), (400, 0)],
  [(0, 71), (3, 75), (4, 79), (5, 103), (6, 105), (7, 107), (8, 109), (9, 111), (10, 113), (11, 115), (398, 0)],
  [(430, 73), (401, 74), (15, 105), (19, 113), (399, 0)],
  [(427, 125), (430, 73), (98, 135), (124, 141), (138, 147), (148, 149), (165, 159), (166, 161), (167, 163), (168, 169), (169, 171), (170, 173), (171, 175), (172, 177), (173, 179), (174, 181), (176, 185), (177, 191), (431, 78), (13, 75), (26, 87), (27, 89), (28, 91), (407, 0)],
  [(430, 73), (223, 167), (226, 169), (242, 177), (429, 0)],
  [(430, 73), (431, 78), (432, 153), (13, 75), (22, 77), (24, 83), (25, 85), (26, 87), (27, 89), (28, 91), (30, 95), (31, 97), (32, 99), (35, 105), (39, 113), (46, 127), (433, 191), (408, 140), (128, 167), (129, 169), (130, 177), (406, 0)],
  [(427, 125), (136, 141), (147, 147), (164, 151), (183, 155), (199, 159), (214, 163), (232, 171), (239, 175), (259, 191), (420, 0)],
  [(427, 125), (143, 147), (161, 151), (180, 155), (195, 159), (210, 163), (228, 171), (235, 175), (420, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(106, 135), (237, 185), (239, 189), (434, 0)],
  [(427, 125), (430, 73), (95, 147), (97, 151), (99, 155), (101, 159), (103, 163), (105, 171), (422, 0)],
  [(427, 125), (430, 73), (431, 78), (432, 153), (1, 71), (13, 75), (24, 83), (25, 85), (26, 87), (27, 89), (28, 91), (30, 95), (31, 97), (32, 99), (35, 105), (39, 113), (41, 117), (42, 119), (43, 121), (44, 123), (46, 127), (435, 189), (436, 181), (437, 175), (438, 135), (408, 184), (145, 147), (163, 151), (182, 155), (197, 159), (212, 163), (230, 171), (416, 0)],
  [(94, 135), (132, 181), (134, 185), (136, 189), (434, 0)],
  [(430, 73), (431, 78), (432, 153), (440, 141), (13, 75), (22, 77), (24, 83), (26, 87), (28, 91), (30, 95), (31, 97), (32, 99), (39, 113), (41, 117), (42, 119), (43, 121), (44, 123), (46, 127), (439, 190), (435, 189), (110, 135), (223, 167), (226, 169), (242, 177), (250, 181), (256, 185), (406, 0)],
  [(265, 391), (302, 401), (382, 433), (385, 447), (414, 0)],
  [(279, 393), (290, 399), (309, 401), (333, 411), (347, 415), (374, 423), (380, 425), (385, 427), (397, 445), (413, 0)],
  [(442, 427), (443, 447), (404, 400), (292, 407), (294, 411), (296, 415), (301, 425), (412, 0)],
  [(268, 395), (269, 401), (403, 0)],
  [(443, 447), (445, 393), (404, 400), (444, 422), (300, 0)],
  [(443, 447), (446, 444), (267, 391), (308, 401), (393, 433), (414, 0)],
  [(443, 447), (447, 442), (266, 391), (307, 401), (392, 433), (414, 0)],
  [(278, 393), (289, 399), (306, 401), (332, 411), (346, 415), (373, 423), (379, 425), (384, 427), (396, 445), (413, 0)],
  [(315, 405), (323, 409), (337, 413), (351, 417), (381, 429), (383, 437), (384, 441), (442, 0)],
  [(264, 391), (314, 405), (322, 409), (336, 413), (375, 429), (376, 433), (380, 447), (414, 0)],
  [(261, 391), (281, 405), (282, 409), (283, 413), (285, 429), (286, 433), (290, 447), (414, 0)],
  [(450, 427), (404, 446), (451, 425), (452, 399), (333, 411), (343, 413), (347, 415), (374, 423), (391, 429), (413, 0)],
  [(427, 125), (73, 131), (74, 149), (75, 151), (76, 153), (77, 155), (78, 157), (79, 159), (80, 161), (81, 163), (82, 165), (83, 171), (84, 183), (85, 187), (425, 102), (54, 95), (55, 97), (426, 0)],
  [(427, 125), (454, 129), (446, 138), (87, 131), (111, 149), (112, 151), (113, 153), (114, 155), (115, 157), (116, 159), (117, 161), (118, 163), (119, 165), (120, 171), (121, 183), (122, 187), (425, 102), (54, 95), (55, 97), (426, 0)],
  [(427, 125), (430, 73), (2, 71), (14, 75), (23, 77), (34, 79), (47, 81), (48, 83), (49, 85), (50, 87), (51, 89), (52, 91), (53, 93), (54, 95), (55, 97), (56, 99), (57, 107), (58, 109), (59, 111), (60, 113), (61, 115), (62, 117), (63, 119), (64, 121), (65, 123), (67, 127), (402, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(427, 125), (430, 73), (456, 103), (455, 176), (91, 131), (151, 149), (159, 151), (172, 153), (178, 155), (185, 157), (193, 159), (200, 161), (208, 163), (215, 165), (227, 171), (240, 183), (241, 187), (422, 0)],
  [(456, 103), (89, 131), (137, 149), (139, 157), (140, 161), (141, 165), (142, 179), (144, 183), (146, 187), (441, 0)],
  [(430, 73), (456, 103), (102, 135), (126, 141), (202, 181), (204, 185), (206, 189), (207, 191), (431, 78), (13, 75), (24, 83), (25, 85), (26, 87), (27, 89), (28, 91), (30, 95), (31, 97), (32, 99), (35, 105), (39, 113), (408, 0)],
  [(430, 73), (456, 103), (459, 161), (431, 78), (441, 148), (13, 75), (24, 83), (25, 85), (26, 87), (27, 89), (28, 91), (30, 95), (31, 97), (32, 99), (35, 105), (39, 113), (96, 135), (123, 141), (153, 181), (155, 185), (157, 189), (158, 191), (408, 0)],
  [(430, 73), (456, 103), (458, 147), (460, 186), (431, 78), (109, 135), (135, 141), (156, 149), (198, 159), (205, 161), (213, 163), (225, 169), (231, 171), (234, 173), (238, 175), (241, 177), (249, 181), (255, 185), (257, 189), (258, 191), (13, 75), (26, 87), (27, 89), (28, 91), (44, 123), (410, 0)],
  [(430, 73), (456, 103), (458, 147), (461, 182), (431, 78), (108, 135), (133, 141), (154, 149), (162, 151), (175, 153), (181, 155), (196, 159), (203, 161), (211, 163), (224, 169), (229, 171), (233, 173), (236, 175), (240, 177), (251, 185), (252, 187), (253, 189), (254, 191), (13, 75), (41, 117), (42, 119), (409, 0)],
  [(430, 73), (456, 103), (458, 147), (462, 164), (431, 78), (104, 135), (127, 141), (150, 149), (217, 181), (218, 183), (219, 185), (220, 187), (221, 189), (222, 191), (13, 75), (26, 87), (27, 89), (28, 91), (29, 93), (30, 95), (31, 97), (32, 99), (33, 101), (35, 105), (39, 113), (411, 0)],
  [(270, 393), (291, 401), (453, 0)],
  [(279, 447), (445, 0)],
  [(280, 395), (293, 401), (329, 447), (403, 0)],
  [(73, 129), (87, 139), (90, 175), (91, 177), (465, 393), (466, 409), (453, 400), (464, 405), (295, 413), (303, 429), (446, 0)],
  [(456, 103), (13, 79), (16, 107), (17, 109), (18, 111), (20, 115), (431, 0)],
  [(430, 73), (456, 103), (468, 75), (36, 79), (69, 115), (401, 0)],
  [(430, 73), (456, 103), (468, 75), (469, 107), (465, 393), (466, 409), (401, 78), (453, 400), (464, 405), (37, 109), (38, 111), (295, 413), (303, 429), (458, 147), (457, 174), (467, 131), (184, 157), (463, 0)],
  [(430, 73), (456, 103), (468, 75), (469, 107), (93, 131), (110, 135), (158, 149), (177, 153), (192, 157), (207, 161), (222, 165), (223, 167), (226, 169), (242, 177), (248, 179), (250, 181), (254, 183), (256, 185), (258, 187), (259, 189), (429, 0)],
  [(430, 73), (456, 103), (468, 75), (469, 107), (40, 79), (68, 105), (70, 109), (71, 111), (400, 0)],
  [(471, 191), (472, 115), (73, 129), (87, 139), (88, 141), (89, 147), (90, 175), (91, 177), (470, 444), (317, 405), (328, 409), (342, 413), (390, 429), (447, 0)],
  [(473, 418), (262, 391), (298, 401), (312, 405), (320, 409), (334, 413), (359, 429), (360, 433), (365, 447), (414, 0)],
  [(263, 391), (299, 401), (313, 405), (321, 409), (335, 413), (348, 417), (366, 429), (367, 433), (368, 437), (369, 441), (370, 447), (414, 0)],
  [(450, 427), (475, 421), (277, 393), (288, 399), (305, 401), (325, 409), (331, 411), (339, 413), (345, 415), (355, 417), (362, 419), (372, 423), (378, 425), (387, 429), (395, 445), (413, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(260, 391), (269, 401), (270, 405), (271, 409), (272, 413), (273, 417), (274, 429), (275, 433), (276, 437), (278, 441), (279, 447), (414, 0)],
  [(427, 125), (430, 73), (456, 103), (468, 75), (471, 191), (86, 131), (94, 141), (95, 147), (96, 149), (97, 151), (98, 153), (99, 155), (100, 157), (101, 159), (102, 161), (103, 163), (104, 165), (105, 171), (106, 175), (107, 179), (108, 183), (109, 187), (422, 0)],
  [(430, 73), (456, 103), (468, 75), (469, 107), (471, 191), (472, 115), (478, 135), (401, 78), (26, 87), (27, 89), (28, 91), (29, 93), (30, 95), (31, 97), (32, 99), (33, 101), (35, 105), (37, 109), (38, 111), (39, 113), (458, 147), (463, 156), (125, 141), (149, 149), (187, 181), (188, 183), (189, 185), (190, 187), (191, 189), (411, 0)],
  [(471, 191), (475, 421), (476, 439), (478, 135), (479, 130), (73, 129), (87, 139), (88, 141), (89, 147), (90, 175), (91, 177), (474, 442), (316, 405), (327, 409), (341, 413), (364, 419), (389, 429), (448, 0)],
  [(475, 421), (326, 409), (340, 413), (356, 417), (363, 419), (388, 429), (449, 0)],
  [(450, 427), (475, 421), (477, 393), (481, 441), (480, 436), (287, 399), (304, 401), (324, 409), (330, 411), (338, 413), (344, 415), (361, 419), (371, 423), (377, 425), (386, 429), (394, 445), (413, 0)],
  [(430, 73), (456, 103), (468, 75), (469, 107), (471, 191), (472, 115), (478, 135), (92, 131), (131, 141), (142, 147), (152, 149), (160, 151), (173, 153), (179, 155), (186, 157), (194, 159), (201, 161), (209, 163), (216, 165), (243, 181), (244, 183), (245, 185), (246, 187), (247, 189), (401, 78), (35, 105), (37, 109), (38, 111), (39, 113), (405, 0)],
  [(475, 421), (476, 439), (477, 393), (481, 441), (483, 179), (482, 416), (284, 399), (297, 401), (310, 403), (311, 405), (318, 407), (319, 409), (349, 423), (350, 425), (352, 433), (353, 435), (354, 437), (357, 443), (358, 445), (415, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 457 then (if i < 437 then hintsAtPart0[i-417]?.getD [] else hintsAtPart1[i-437]?.getD []) else (if i < 477 then hintsAtPart2[i-457]?.getD [] else hintsAtPart3[i-477]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (417+i)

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
theorem allSeedsChunk416 : (List.range' 416 1).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 417) : testSeed i = true := by
  have partition : List.range 417 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 1) := by decide +kernel
  have all : (List.range 417).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416]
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
theorem allRupChunk60 : (List.range' 60 8).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 68) : testRup i = true := by
  have partition : List.range 68 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 8) := by decide +kernel
  have all : (List.range 68).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 417 484 allSeeds
  · intro j lo hi
    have check := allRup (j-417) (by omega)
    have e : 417+(j-417) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31103_aux

theorem PEqualNP.Outside.L_lib_31103 :
    let N : List (List ℕ) := [[3, 4], [0, 2], [7, 8], [1, 4, 5], [2, 5, 6], [1, 2, 6], [1, 2], [0, 8, 9], [1, 9, 10], [0, 10, 11], [1, 11, 12], [0, 12, 13], [1, 13, 14], [0, 14, 15], [1, 15, 16], [0, 16, 17], [1, 17, 18], [0, 18, 19], [1, 19, 20], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [0, 1, 31], [0, 1]]
    ∀ M : List (List ℕ), M.length = 32 →
      (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 19 ∧ q 0 = 31 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31103_aux.verified M hM
