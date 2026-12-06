import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31195_aux
def base : List (List ℕ) := [[1, 3], [2, 7], [0, 25], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 2], [0, 1]]
def n : ℕ := 26
def s : ℕ := 6
def t : ℕ := 10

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
  [5, 15],
  [5, 17],
  [5, 19],
  [5, 21],
  [5, 23],
  [5, 25],
  [5, 27],
  [5, 29],
  [5, 31],
  [5, 33],
  [5, 35],
  [5, 37],
  [5, 39],
  [5, 41],
  [5, 43],
  [5, 45],
  [5, 47],
  [5, 49],
  [9, 13],
  [9, 15]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [9, 17],
  [9, 19],
  [9, 21],
  [9, 23],
  [9, 25],
  [9, 27],
  [9, 29],
  [9, 31],
  [9, 33],
  [9, 35],
  [9, 37],
  [9, 39],
  [9, 41],
  [9, 43],
  [9, 45],
  [9, 47],
  [9, 49],
  [9, 51],
  [11, 13],
  [11, 15]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [11, 17],
  [11, 19],
  [11, 21],
  [11, 23],
  [11, 25],
  [11, 27],
  [11, 29],
  [11, 31],
  [11, 33],
  [11, 35],
  [11, 37],
  [11, 39],
  [11, 41],
  [11, 43],
  [11, 45],
  [11, 47],
  [11, 49],
  [11, 51],
  [13, 15],
  [13, 17]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [13, 19],
  [13, 21],
  [13, 23],
  [13, 25],
  [13, 27],
  [13, 29],
  [13, 31],
  [13, 33],
  [13, 35],
  [13, 37],
  [13, 39],
  [13, 41],
  [13, 43],
  [13, 45],
  [13, 47],
  [13, 49],
  [15, 21],
  [15, 35],
  [15, 47],
  [15, 51]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [17, 51],
  [19, 51],
  [21, 51],
  [23, 51],
  [25, 51],
  [27, 51],
  [29, 51],
  [31, 51],
  [33, 51],
  [35, 51],
  [37, 51],
  [39, 51],
  [41, 51],
  [43, 51],
  [45, 51],
  [47, 51],
  [49, 51],
  [53, 65],
  [53, 103],
  [59, 65]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [59, 103],
  [61, 65],
  [61, 103],
  [65, 69],
  [65, 71],
  [65, 73],
  [65, 75],
  [65, 77],
  [65, 79],
  [65, 81],
  [65, 83],
  [65, 85],
  [65, 87],
  [65, 89],
  [65, 91],
  [65, 93],
  [65, 95],
  [65, 97],
  [65, 99],
  [65, 101]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [69, 103],
  [71, 103],
  [73, 103],
  [75, 103],
  [77, 103],
  [79, 103],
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
  [101, 103],
  [107, 111],
  [107, 113],
  [107, 115]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [107, 117],
  [107, 123],
  [107, 125],
  [107, 127],
  [107, 129],
  [107, 131],
  [107, 133],
  [107, 135],
  [107, 137],
  [107, 139],
  [107, 141],
  [107, 143],
  [107, 145],
  [107, 147],
  [107, 149],
  [107, 151],
  [107, 153],
  [111, 115],
  [111, 117],
  [111, 119]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [111, 121],
  [111, 123],
  [111, 139],
  [111, 143],
  [111, 153],
  [113, 115],
  [113, 119],
  [113, 121],
  [113, 123],
  [113, 139],
  [113, 143],
  [113, 153],
  [115, 123],
  [115, 125],
  [115, 127],
  [115, 129],
  [115, 133],
  [115, 135],
  [115, 137],
  [115, 139]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [115, 141],
  [115, 143],
  [115, 145],
  [115, 147],
  [115, 149],
  [115, 151],
  [115, 153],
  [117, 119],
  [117, 121],
  [117, 123],
  [117, 125],
  [117, 127],
  [117, 129],
  [117, 133],
  [117, 135],
  [117, 137],
  [117, 139],
  [117, 141],
  [117, 143],
  [117, 145]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [117, 147],
  [117, 149],
  [117, 151],
  [117, 153],
  [119, 123],
  [119, 125],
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
  [119, 153]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [121, 123],
  [121, 125],
  [121, 127],
  [121, 129],
  [121, 131],
  [121, 133],
  [121, 135],
  [121, 137],
  [121, 139],
  [121, 141],
  [121, 143],
  [121, 145],
  [121, 147],
  [121, 149],
  [121, 151],
  [121, 153],
  [161, 167],
  [161, 171],
  [161, 173],
  [161, 175]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [161, 177],
  [161, 179],
  [161, 181],
  [161, 183],
  [161, 185],
  [161, 187],
  [161, 189],
  [161, 191],
  [161, 193],
  [161, 195],
  [161, 197],
  [161, 199],
  [161, 201],
  [161, 203],
  [161, 205],
  [167, 169],
  [167, 171],
  [167, 173],
  [167, 175],
  [167, 177]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [167, 179],
  [167, 181],
  [167, 183],
  [167, 185],
  [167, 187],
  [167, 189],
  [167, 191],
  [167, 193],
  [167, 195],
  [167, 197],
  [167, 199],
  [167, 201],
  [167, 203],
  [167, 205],
  [167, 207],
  [169, 171],
  [169, 173],
  [169, 175],
  [169, 177],
  [169, 179]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [169, 181],
  [169, 183],
  [169, 185],
  [169, 187],
  [169, 189],
  [169, 191],
  [169, 193],
  [169, 195],
  [169, 197],
  [169, 199],
  [169, 201],
  [169, 203],
  [169, 205],
  [171, 173],
  [171, 175],
  [171, 187],
  [171, 203],
  [171, 207],
  [173, 207],
  [175, 207]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [177, 207],
  [179, 207],
  [181, 207],
  [183, 207],
  [185, 207],
  [187, 207],
  [189, 207],
  [191, 207],
  [193, 207],
  [195, 207],
  [197, 207],
  [199, 207],
  [201, 207],
  [203, 207],
  [205, 207],
  [209, 211],
  [209, 221],
  [209, 223],
  [209, 227],
  [209, 259]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [211, 215],
  [211, 259],
  [215, 221],
  [215, 227],
  [221, 229],
  [221, 259],
  [223, 259],
  [225, 259],
  [227, 259],
  [265, 269],
  [265, 275],
  [265, 277],
  [265, 279],
  [265, 283],
  [265, 285],
  [265, 287],
  [265, 289],
  [265, 291],
  [265, 293],
  [265, 295]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [265, 297],
  [265, 299],
  [265, 301],
  [265, 303],
  [265, 305],
  [265, 307],
  [265, 309],
  [269, 311],
  [275, 279],
  [275, 309],
  [275, 311],
  [277, 279],
  [277, 311],
  [279, 307],
  [279, 309],
  [279, 311],
  [283, 311],
  [285, 311],
  [287, 311],
  [289, 311]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [291, 311],
  [293, 311],
  [295, 311],
  [297, 311],
  [299, 311],
  [301, 311],
  [303, 311],
  [305, 311],
  [307, 311],
  [309, 311],
  [365, 377],
  [365, 415],
  [371, 377],
  [371, 383],
  [371, 411],
  [371, 413],
  [371, 415],
  [373, 383],
  [373, 385],
  [373, 387]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [373, 389],
  [373, 391],
  [373, 393],
  [373, 395],
  [373, 397],
  [373, 399],
  [373, 401],
  [373, 403],
  [373, 405],
  [373, 407],
  [373, 409],
  [373, 411],
  [373, 413],
  [373, 415],
  [375, 383],
  [377, 383],
  [377, 385],
  [377, 387],
  [377, 389],
  [377, 391]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [377, 393],
  [377, 395],
  [377, 397],
  [377, 399],
  [377, 401],
  [377, 403],
  [377, 405],
  [377, 407],
  [377, 409],
  [383, 385],
  [383, 387],
  [383, 389],
  [383, 391],
  [383, 393],
  [383, 395],
  [383, 397],
  [383, 399],
  [383, 401],
  [383, 403],
  [383, 405]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [383, 407],
  [383, 409],
  [383, 411],
  [383, 413],
  [383, 415],
  [385, 411],
  [385, 413],
  [385, 415],
  [387, 411],
  [387, 413],
  [387, 415],
  [389, 411],
  [389, 413],
  [389, 415],
  [391, 411],
  [391, 413],
  [391, 415],
  [393, 411],
  [393, 413],
  [393, 415]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [395, 411],
  [395, 413],
  [395, 415],
  [397, 411],
  [397, 413],
  [397, 415],
  [399, 411],
  [399, 413],
  [399, 415],
  [401, 411],
  [401, 413],
  [401, 415],
  [403, 411],
  [403, 413],
  [403, 415],
  [405, 411],
  [405, 413],
  [405, 415],
  [407, 411],
  [407, 413]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [407, 415],
  [409, 411],
  [409, 413],
  [409, 415],
  [411, 415],
  [413, 415],
  [419, 421],
  [419, 423],
  [419, 425],
  [419, 437],
  [419, 439],
  [419, 441],
  [419, 443],
  [419, 445],
  [419, 447],
  [419, 449],
  [419, 451],
  [419, 453],
  [419, 455],
  [419, 457]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [419, 459],
  [419, 461],
  [419, 463],
  [419, 465],
  [421, 427],
  [421, 431],
  [423, 431],
  [423, 437],
  [423, 439],
  [423, 441],
  [423, 443],
  [423, 445],
  [423, 447],
  [423, 449],
  [423, 451],
  [423, 453],
  [423, 455],
  [423, 457],
  [423, 459],
  [423, 461]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [423, 463],
  [423, 465],
  [425, 427],
  [425, 431],
  [425, 437],
  [427, 437],
  [427, 439],
  [427, 441],
  [427, 443],
  [427, 445],
  [427, 447],
  [427, 449],
  [427, 451],
  [427, 453],
  [427, 455],
  [427, 457],
  [427, 459],
  [427, 461],
  [427, 463],
  [427, 465]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [429, 437],
  [431, 437],
  [431, 439],
  [431, 441],
  [431, 443],
  [431, 445],
  [431, 447],
  [431, 449],
  [431, 451],
  [431, 453],
  [431, 455],
  [431, 457],
  [431, 459],
  [431, 461],
  [431, 463],
  [431, 465],
  [437, 441],
  [437, 443],
  [437, 445],
  [437, 447]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [437, 449],
  [437, 451],
  [437, 453],
  [437, 455],
  [437, 457],
  [437, 459],
  [437, 461],
  [437, 463],
  [437, 465],
  [439, 457],
  [439, 461],
  [439, 463],
  [439, 465],
  [441, 457],
  [441, 461],
  [441, 463],
  [441, 465],
  [443, 461],
  [443, 463],
  [443, 465]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [445, 461],
  [445, 463],
  [445, 465],
  [447, 451],
  [447, 453],
  [447, 455],
  [447, 459],
  [447, 461],
  [447, 463],
  [447, 465],
  [449, 461],
  [449, 463],
  [449, 465],
  [451, 463],
  [451, 465],
  [453, 463],
  [453, 465],
  [455, 463],
  [455, 465],
  [457, 461]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [457, 463],
  [457, 465],
  [469, 485],
  [469, 491],
  [469, 519],
  [475, 485],
  [475, 491],
  [475, 493],
  [475, 495],
  [475, 497],
  [475, 499],
  [475, 501],
  [475, 503],
  [475, 505],
  [475, 507],
  [475, 509],
  [475, 511],
  [475, 513],
  [475, 515],
  [475, 519]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [477, 485],
  [477, 491],
  [477, 493],
  [477, 495],
  [477, 497],
  [477, 499],
  [477, 501],
  [477, 503],
  [477, 505],
  [477, 507],
  [477, 509],
  [477, 511],
  [477, 513],
  [477, 515],
  [477, 517],
  [477, 519],
  [479, 491],
  [485, 493],
  [485, 495],
  [485, 497]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [485, 499],
  [485, 501],
  [485, 503],
  [485, 505],
  [485, 507],
  [485, 509],
  [485, 511],
  [485, 513],
  [485, 515],
  [485, 517],
  [491, 519],
  [493, 499],
  [493, 501],
  [493, 503],
  [493, 513],
  [493, 515],
  [493, 517],
  [493, 519],
  [495, 499],
  [495, 501]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [495, 503],
  [495, 513],
  [495, 515],
  [495, 517],
  [495, 519],
  [497, 515],
  [497, 517],
  [497, 519],
  [499, 507],
  [499, 515],
  [499, 517],
  [499, 519],
  [501, 515],
  [501, 517],
  [501, 519],
  [503, 515],
  [503, 517],
  [503, 519],
  [505, 515],
  [505, 517]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [505, 519],
  [507, 515],
  [507, 517],
  [507, 519],
  [509, 515],
  [509, 517],
  [509, 519],
  [511, 515],
  [511, 517],
  [511, 519],
  [513, 517],
  [513, 519],
  [515, 519],
  [517, 519],
  [1255, 1257],
  [1255, 1259],
  [1255, 1261],
  [1255, 1299],
  [1257, 1259],
  [1257, 1261]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [1257, 1269],
  [1257, 1299],
  [1261, 1269],
  [1261, 1299],
  [1307, 1311],
  [1307, 1313],
  [1307, 1315],
  [1307, 1317],
  [1309, 1315],
  [1309, 1317],
  [1309, 1321],
  [1311, 1315],
  [1311, 1317],
  [1311, 1319],
  [1311, 1321],
  [1311, 1323],
  [1311, 1325],
  [1311, 1327],
  [1311, 1329],
  [1311, 1331]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [1311, 1333],
  [1311, 1335],
  [1311, 1337],
  [1311, 1339],
  [1311, 1341],
  [1311, 1343],
  [1311, 1345],
  [1311, 1347],
  [1311, 1349],
  [1313, 1317],
  [1313, 1319],
  [1313, 1321],
  [1313, 1323],
  [1313, 1325],
  [1313, 1327],
  [1313, 1329],
  [1313, 1331],
  [1313, 1333],
  [1313, 1335],
  [1313, 1337]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [1313, 1339],
  [1313, 1341],
  [1313, 1343],
  [1313, 1345],
  [1313, 1347],
  [1313, 1349],
  [1315, 1317],
  [1315, 1319],
  [1315, 1321],
  [1315, 1323],
  [1315, 1325],
  [1315, 1327],
  [1315, 1329],
  [1315, 1331],
  [1315, 1333],
  [1315, 1335],
  [1315, 1337],
  [1315, 1339],
  [1315, 1341],
  [1315, 1343]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [1315, 1345],
  [1315, 1347],
  [1315, 1349],
  [1317, 1319],
  [1317, 1321],
  [1317, 1323],
  [1317, 1325],
  [1317, 1327],
  [1317, 1329],
  [1317, 1331],
  [1317, 1333],
  [1317, 1335],
  [1317, 1337],
  [1317, 1339],
  [1317, 1341],
  [1317, 1343],
  [1317, 1345],
  [1317, 1347],
  [1317, 1349],
  [264, 274, 276, 278, 310]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [1306, 1308, 1310, 1312, 1314, 1316],
  [1310, 1312, 1314, 1316],
  [1306, 1314, 1316, 1318, 1320, 1322, 1324, 1326, 1328, 1330, 1332, 1334, 1336, 1338, 1340, 1342, 1344, 1346, 1348],
  [8, 10, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 1260, 1298],
  [106, 110, 118, 120, 122, 124, 126, 128, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 152],
  [4, 8, 10, 12, 14, 50],
  [106, 110, 112, 114, 116, 118, 120],
  [364, 370, 372, 382, 384, 386, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412],
  [14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 1256, 1258, 1260, 1298],
  [4, 8, 10, 12, 46, 50],
  [166, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 202, 204, 1254, 1260, 1298],
  [160, 166, 168, 170, 206],
  [106, 114, 116, 118, 120, 152],
  [160, 166, 168, 174, 206],
  [420, 422, 424, 436, 438, 440, 442, 444, 446, 448, 450, 452, 454, 456, 458, 460, 462, 464],
  [468, 474, 476, 490, 492, 494, 496, 498, 500, 502, 504, 506, 508, 510, 512, 514, 516, 518],
  [264, 274, 306, 308, 310],
  [372, 376, 406, 408, 410, 412, 414, 418, 422, 426, 430, 436, 438, 440, 442, 444, 446, 448, 450, 452, 454, 456, 1306, 1310, 1314, 1318, 1320, 1322, 1324, 1326, 1328, 1330, 1332, 1334, 1336, 1338, 1340],
  [64, 102, 1306, 1308, 1310, 1316, 1318, 1320, 1322, 1324, 1326, 1328, 1330, 1332, 1334, 1336, 1338, 1340, 1342, 1344, 1346, 1348],
  [52, 58, 60, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [372, 376, 382, 410, 412, 414, 1306, 1310, 1314, 1320, 1322, 1324, 1326, 1328, 1330, 1332, 1334, 1336, 1338, 1340, 1342, 1344],
  [58, 60, 64, 68, 70, 94, 96, 98, 102, 1310, 1320, 1322, 1324, 1326, 1328, 1330, 1332, 1334, 1336, 1338, 1340, 1348],
  [264, 278, 310],
  [110, 112, 114, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 152, 264],
  [370, 372, 374, 376, 414, 418, 430, 436, 438, 440, 442, 444, 446, 448, 450, 452, 454, 456, 458, 460, 462, 464, 1314, 1318, 1320, 1322, 1324, 1326, 1328, 1330, 1332, 1334, 1336, 1338, 1340, 1342, 1344, 1346, 1348],
  [382, 384, 386, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 414, 1306, 1308, 1310, 1312, 1314],
  [372, 376, 394, 414, 418, 422, 426, 430, 436, 438, 440, 442, 444, 448, 450, 452, 454, 456, 458, 460, 462, 464, 1306, 1310, 1314, 1318, 1320, 1322, 1324, 1326, 1328, 1332, 1334, 1336, 1338, 1340, 1342, 1344, 1346, 1348],
  [372, 376, 398, 400, 402, 404, 406, 408, 410, 414, 418, 422, 426, 430, 436, 438, 440, 442, 444, 446, 448, 464, 1306, 1310, 1314, 1318, 1320, 1322, 1324, 1326, 1328, 1330, 1332, 1348],
  [372, 376, 390, 392, 394, 396, 398, 400, 402, 404, 406, 414, 418, 422, 426, 430, 436, 438, 440, 460, 462, 464, 1306, 1310, 1314, 1318, 1320, 1322, 1324, 1344, 1346, 1348],
  [370, 372, 382, 384, 386, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406, 414, 1310, 1312, 1314, 1344, 1346, 1348],
  [372, 376, 386, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406, 414, 418, 422, 426, 430, 436, 460, 462, 464, 1306, 1310, 1314, 1318, 1320, 1344, 1346, 1348],
  [170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 202, 204, 208, 214, 220, 258, 1254, 1258, 1260, 1298],
  [110, 112, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 152, 210, 220, 222, 224, 226],
  [210, 220, 226, 258],
  [210, 220, 222, 258],
  [1254, 1256, 1260],
  [468, 474, 476, 490, 492, 494, 496, 498, 500, 502, 504, 506, 508, 510, 512, 514, 516],
  [384, 386, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 414, 418, 422, 424, 426, 428, 430, 464, 484, 490, 492, 494, 496, 498, 500, 502, 504, 506, 508, 510, 512, 514, 518, 1306, 1308, 1310, 1312, 1314, 1318, 1348],
  [370, 372, 384, 386, 388, 390, 392, 394, 396, 398, 400, 402, 410, 412, 414, 418, 426, 428, 430, 456, 458, 460, 474, 476, 484, 490, 492, 494, 496, 498, 500, 502, 504, 506, 514, 516, 518, 1310, 1312, 1314, 1318, 1340, 1342, 1344],
  [370, 372, 384, 386, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406, 414, 418, 426, 428, 430, 460, 462, 464, 474, 476, 484, 490, 492, 494, 496, 498, 500, 502, 504, 506, 508, 510, 518, 1310, 1312, 1314, 1318, 1344, 1346, 1348]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [370, 372, 384, 386, 394, 396, 398, 410, 412, 414, 418, 426, 428, 430, 440, 442, 444, 452, 454, 456, 458, 460, 474, 476, 484, 490, 498, 500, 502, 514, 516, 518, 1310, 1312, 1314, 1318, 1324, 1326, 1328, 1336, 1338, 1340, 1342, 1344],
  [370, 372, 384, 386, 388, 390, 410, 412, 414, 418, 426, 428, 430, 444, 446, 448, 450, 452, 454, 456, 458, 460, 474, 476, 484, 490, 492, 494, 514, 516, 518, 1310, 1312, 1314, 1318, 1328, 1330, 1332, 1334, 1336, 1338, 1340, 1342, 1344],
  [168, 170, 172, 174, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 202, 204, 208, 214, 228, 258, 268, 274, 276, 278, 282, 284, 286, 288, 290, 292, 294, 296, 298, 300, 302, 304, 306, 308, 468, 474, 478, 518, 1254, 1258, 1268, 1298],
  [468, 474, 476, 518, 1254, 1256, 1268, 1298],
  [65],
  [1311],
  [58, 60, 98, 68, 70, 72, 74, 76, 80, 82, 78, 84, 86, 88, 90, 92, 94, 96, 1320, 1322, 1324, 1326, 1328, 1330, 1332, 1334, 1336, 1338, 1340, 1348],
  [1307],
  [1314, 1320, 1316, 1322, 1324, 1326, 1328, 1330, 1332, 1334, 1336, 1338, 1340, 1348],
  [1320, 1348, 1324, 1326, 1328, 1330, 1332, 1334, 1336, 1338, 1340, 1322, 1316],
  [1321],
  [1314, 1316],
  [1316],
  [373],
  [382, 412, 388, 408, 410, 384, 414],
  [465, 456, 410, 414, 412, 376, 418, 430, 436, 438, 440, 442, 444, 446, 448, 450, 452, 454, 408, 406],
  [423, 456, 374, 376, 418, 430, 436, 438, 440, 442, 444, 446, 448, 450, 452, 454, 414, 464, 370],
  [456, 454, 438, 440, 442, 444, 446, 448, 450, 452, 436, 408, 410, 414, 412, 376, 418, 430, 406, 374, 370],
  [457, 436, 392, 394, 396, 398, 400, 402, 404, 406, 414, 376, 390, 418, 430, 388, 386],
  [462, 460, 436, 422, 464, 388, 392, 394, 396, 398, 400, 402, 404, 406, 414, 376, 390, 418, 430, 386]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [463, 422, 410, 414, 412, 376, 418, 430, 436, 456, 408, 406],
  [446, 444, 414, 412, 376, 418, 430, 436, 456, 438, 440, 442, 410, 448, 408, 406, 402, 404, 400, 422, 426, 398],
  [444, 448, 394, 418, 430, 436, 426, 438, 440, 442, 414, 456, 422, 376, 412, 410, 408, 406, 402, 404, 400, 398],
  [445, 422, 436, 462, 388, 392, 394, 396, 398, 400, 402, 404, 406, 414, 376, 390, 418, 430, 386],
  [461, 444, 418, 430, 436, 394, 414, 456, 422, 376, 412, 410, 408, 406, 402, 404, 400, 398],
  [422, 436, 414, 412, 376, 418, 430, 410, 408, 406, 388, 392, 394, 396, 398, 400, 402, 404, 390, 386],
  [436, 430, 376, 418, 374, 414, 370, 412, 410, 408, 406, 388, 392, 394, 396, 398, 400, 402, 404, 390, 386],
  [494, 508, 492, 496, 498, 500, 502, 504, 506, 490, 510, 512, 514, 516, 518, 384, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 414, 386, 390, 418, 422, 426, 430, 464, 424, 428, 388],
  [495, 518, 370, 396, 398, 410, 412, 414, 386, 394, 418, 430, 444, 442, 458, 452, 454, 456, 426, 460, 428, 440, 490, 498, 500, 502, 514, 516, 384],
  [518, 510, 410, 412, 414, 418, 430, 490, 498, 500, 502, 514, 516, 492, 496, 504, 506, 384, 512, 408, 388],
  [510, 496, 492, 490, 498, 500, 502, 504, 506, 512, 514, 516, 410, 412, 414, 418, 430, 384, 408, 388],
  [511, 498, 370, 396, 398, 410, 412, 414, 386, 394, 418, 430, 444, 442, 458, 452, 454, 456, 426, 460, 428, 440, 490, 384, 500, 502, 514, 516],
  [476, 474, 492, 518, 498, 500, 502, 506, 490, 512, 514, 516, 384, 370, 396, 398, 410, 412, 414, 386, 394, 418, 430, 444, 442, 458, 452, 454, 456, 426, 460, 428, 440],
  [477, 494, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 414, 386, 390, 418, 422, 426, 430, 464, 424, 428, 490, 492, 498, 500, 502, 506, 384, 510, 512, 514, 518, 388],
  [518, 498, 408, 410, 414, 418, 430, 490, 492, 384, 500, 502, 506, 512, 514, 388, 516, 412],
  [498, 492, 490, 500, 502, 506, 512, 514, 516, 408, 410, 414, 418, 430, 384, 388, 412],
  [492, 502, 388, 410, 412, 414, 418, 430, 490, 514, 516, 500, 384, 506, 512, 408],
  [502, 500, 410, 412, 414, 418, 430, 490, 384, 514, 516, 388, 506, 512, 408],
  [503, 490, 388, 390, 410, 412, 414, 370, 386, 418, 430, 444, 446, 448, 450, 452, 454, 456, 426, 460, 428, 458, 384, 514, 516],
  [495, 518, 396, 398, 410, 412, 414, 386, 394, 418, 430, 444, 442, 458, 452, 454, 456, 426, 460, 428, 440, 490, 370, 502, 514, 516, 384]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [500, 498, 410, 412, 414, 418, 430, 490, 474, 518, 384, 514, 516, 388, 512, 408],
  [501, 518, 388, 390, 410, 412, 414, 370, 386, 418, 430, 444, 446, 448, 450, 452, 454, 456, 426, 460, 428, 458, 384, 490, 494, 474, 514, 516],
  [518, 474, 412, 414, 418, 430, 490, 410, 384, 514, 516, 388, 512, 408],
  [519, 490, 512, 514, 516, 408, 410, 414, 418, 430, 384, 388, 412],
  [490, 516, 514, 512, 408, 410, 414, 418, 430, 384, 388, 412],
  [11, 34, 20, 22, 18, 30, 32, 14, 36, 38, 40, 42, 44, 46, 1256, 1258, 1260, 1298],
  [11, 34, 30, 32, 14, 36, 44, 1256, 1258, 1260, 1298],
  [9, 22, 14, 30, 32, 34, 36, 44, 1256, 1258, 1260, 1298],
  [35],
  [139],
  [143],
  [123],
  [110, 112, 118, 106, 116, 120],
  [111],
  [116, 114, 118, 120, 106],
  [117],
  [106, 118, 120],
  [491, 1256, 1254, 1268, 1298],
  [409],
  [431]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [389],
  [413],
  [411],
  [436, 376, 414, 370, 406, 374, 392, 394, 396, 398, 400, 402, 404, 390, 386],
  [516, 514, 414, 490, 518, 384],
  [514, 518, 414, 490, 384],
  [518, 490, 414, 384],
  [490, 384, 414],
  [21],
  [1298, 491, 18, 26, 14, 8, 22, 10, 28, 30, 32, 36, 38, 40, 42, 44, 46, 48, 16, 24],
  [1299],
  [47],
  [414, 490],
  [415],
  [51],
  [25],
  [13],
  [8, 10, 14],
  [1261],
  [1256, 9, 14]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [202, 186, 178, 180, 182, 214, 184, 174, 190, 192, 194, 196, 198, 200, 188, 204, 1254, 172, 258, 268, 274, 276, 278, 282, 284, 286, 288, 290, 292, 294, 296, 298, 300, 302, 304, 306, 308, 170, 208, 1258, 1268, 176],
  [203],
  [207, 1254],
  [187],
  [14, 1256, 1258],
  [15],
  [161, 1254],
  [174, 166, 1254, 172],
  [166, 172, 1254],
  [277],
  [258, 214, 184, 174, 190, 192, 194, 196, 198, 200, 188, 204, 178, 172, 180, 1254, 274, 268, 278, 282, 284, 286, 288, 290, 292, 294, 296, 298, 300, 302, 304, 306, 308, 170, 182, 176],
  [118, 152, 120, 264],
  [152, 120, 220, 222, 224, 226, 210, 264],
  [120, 220, 222, 224, 226, 210, 264],
  [259, 264],
  [264, 306, 174, 190, 192, 194, 196, 198, 200, 188, 204, 178, 172, 180, 1254, 274, 184, 308, 170, 182, 176],
  [121, 210, 220, 222, 224],
  [113],
  [107, 210, 220, 226],
  [210, 226, 220, 120]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [1255],
  [167, 214, 258, 220, 208],
  [166],
  [209],
  [258, 220],
  [220],
  [308, 306, 274],
  [309],
  [311],
  [278],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 460 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 160 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])) else (if i < 180 then rowsAtPart8[i-160]?.getD [] else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])))) else (if i < 340 then (if i < 280 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []))) else (if i < 400 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []))))) else (if i < 680 then (if i < 560 then (if i < 500 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []) else (if i < 520 then rowsAtPart25[i-500]?.getD [] else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD []))) else (if i < 620 then (if i < 580 then rowsAtPart28[i-560]?.getD [] else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD [])) else (if i < 640 then rowsAtPart31[i-620]?.getD [] else (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD [])))) else (if i < 800 then (if i < 740 then (if i < 700 then rowsAtPart34[i-680]?.getD [] else (if i < 720 then rowsAtPart35[i-700]?.getD [] else rowsAtPart36[i-720]?.getD [])) else (if i < 760 then rowsAtPart37[i-740]?.getD [] else (if i < 780 then rowsAtPart38[i-760]?.getD [] else rowsAtPart39[i-780]?.getD []))) else (if i < 860 then (if i < 820 then rowsAtPart40[i-800]?.getD [] else (if i < 840 then rowsAtPart41[i-820]?.getD [] else rowsAtPart42[i-840]?.getD [])) else (if i < 880 then rowsAtPart43[i-860]?.getD [] else (if i < 900 then rowsAtPart44[i-880]?.getD [] else rowsAtPart45[i-900]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 7),
  (1, 0, 2, 8),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 2, 14),
  (1, 0, 2, 15),
  (1, 0, 2, 16),
  (1, 0, 2, 17),
  (1, 0, 2, 18),
  (1, 0, 2, 19),
  (1, 0, 2, 20),
  (1, 0, 2, 21),
  (1, 0, 2, 22),
  (1, 0, 2, 23),
  (1, 0, 2, 24),
  (1, 0, 4, 6),
  (1, 0, 4, 7)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 4, 14),
  (1, 0, 4, 15),
  (1, 0, 4, 16),
  (1, 0, 4, 17),
  (1, 0, 4, 18),
  (1, 0, 4, 19),
  (1, 0, 4, 20),
  (1, 0, 4, 21),
  (1, 0, 4, 22),
  (1, 0, 4, 23),
  (1, 0, 4, 24),
  (1, 0, 4, 25),
  (1, 0, 5, 6),
  (1, 0, 5, 7)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 11),
  (1, 0, 5, 12),
  (1, 0, 5, 13),
  (1, 0, 5, 14),
  (1, 0, 5, 15),
  (1, 0, 5, 16),
  (1, 0, 5, 17),
  (1, 0, 5, 18),
  (1, 0, 5, 19),
  (1, 0, 5, 20),
  (1, 0, 5, 21),
  (1, 0, 5, 22),
  (1, 0, 5, 23),
  (1, 0, 5, 24),
  (1, 0, 5, 25),
  (1, 0, 6, 7),
  (1, 0, 6, 8)
]

def keysAtPart3 : Array (Key) := #[
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 6, 12),
  (1, 0, 6, 13),
  (1, 0, 6, 14),
  (1, 0, 6, 15),
  (1, 0, 6, 16),
  (1, 0, 6, 17),
  (1, 0, 6, 18),
  (1, 0, 6, 19),
  (1, 0, 6, 20),
  (1, 0, 6, 21),
  (1, 0, 6, 22),
  (1, 0, 6, 23),
  (1, 0, 6, 24),
  (1, 0, 7, 10),
  (1, 0, 7, 17),
  (1, 0, 7, 23),
  (1, 0, 7, 25)
]

def keysAtPart4 : Array (Key) := #[
  (1, 0, 8, 25),
  (1, 0, 9, 25),
  (1, 0, 10, 25),
  (1, 0, 11, 25),
  (1, 0, 12, 25),
  (1, 0, 13, 25),
  (1, 0, 14, 25),
  (1, 0, 15, 25),
  (1, 0, 16, 25),
  (1, 0, 17, 25),
  (1, 0, 18, 25),
  (1, 0, 19, 25),
  (1, 0, 20, 25),
  (1, 0, 21, 25),
  (1, 0, 22, 25),
  (1, 0, 23, 25),
  (1, 0, 24, 25),
  (1, 1, 0, 6),
  (1, 1, 0, 25),
  (1, 1, 3, 6)
]

def keysAtPart5 : Array (Key) := #[
  (1, 1, 3, 25),
  (1, 1, 4, 6),
  (1, 1, 4, 25),
  (1, 1, 6, 8),
  (1, 1, 6, 9),
  (1, 1, 6, 10),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 6, 13),
  (1, 1, 6, 14),
  (1, 1, 6, 15),
  (1, 1, 6, 16),
  (1, 1, 6, 17),
  (1, 1, 6, 18),
  (1, 1, 6, 19),
  (1, 1, 6, 20),
  (1, 1, 6, 21),
  (1, 1, 6, 22),
  (1, 1, 6, 23),
  (1, 1, 6, 24)
]

def keysAtPart6 : Array (Key) := #[
  (1, 1, 8, 25),
  (1, 1, 9, 25),
  (1, 1, 10, 25),
  (1, 1, 11, 25),
  (1, 1, 12, 25),
  (1, 1, 13, 25),
  (1, 1, 14, 25),
  (1, 1, 15, 25),
  (1, 1, 16, 25),
  (1, 1, 17, 25),
  (1, 1, 18, 25),
  (1, 1, 19, 25),
  (1, 1, 20, 25),
  (1, 1, 21, 25),
  (1, 1, 22, 25),
  (1, 1, 23, 25),
  (1, 1, 24, 25),
  (1, 2, 1, 3),
  (1, 2, 1, 4),
  (1, 2, 1, 5)
]

def keysAtPart7 : Array (Key) := #[
  (1, 2, 1, 6),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 1, 15),
  (1, 2, 1, 16),
  (1, 2, 1, 17),
  (1, 2, 1, 18),
  (1, 2, 1, 19),
  (1, 2, 1, 20),
  (1, 2, 1, 21),
  (1, 2, 1, 22),
  (1, 2, 1, 23),
  (1, 2, 1, 24),
  (1, 2, 3, 5),
  (1, 2, 3, 6),
  (1, 2, 3, 7)
]

def keysAtPart8 : Array (Key) := #[
  (1, 2, 3, 8),
  (1, 2, 3, 9),
  (1, 2, 3, 17),
  (1, 2, 3, 19),
  (1, 2, 3, 24),
  (1, 2, 4, 5),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 17),
  (1, 2, 4, 19),
  (1, 2, 4, 24),
  (1, 2, 5, 9),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 5, 14),
  (1, 2, 5, 15),
  (1, 2, 5, 16),
  (1, 2, 5, 17)
]

def keysAtPart9 : Array (Key) := #[
  (1, 2, 5, 18),
  (1, 2, 5, 19),
  (1, 2, 5, 20),
  (1, 2, 5, 21),
  (1, 2, 5, 22),
  (1, 2, 5, 23),
  (1, 2, 5, 24),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 14),
  (1, 2, 6, 15),
  (1, 2, 6, 16),
  (1, 2, 6, 17),
  (1, 2, 6, 18),
  (1, 2, 6, 19),
  (1, 2, 6, 20)
]

def keysAtPart10 : Array (Key) := #[
  (1, 2, 6, 21),
  (1, 2, 6, 22),
  (1, 2, 6, 23),
  (1, 2, 6, 24),
  (1, 2, 7, 9),
  (1, 2, 7, 10),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 7, 14),
  (1, 2, 7, 15),
  (1, 2, 7, 16),
  (1, 2, 7, 17),
  (1, 2, 7, 18),
  (1, 2, 7, 19),
  (1, 2, 7, 20),
  (1, 2, 7, 21),
  (1, 2, 7, 22),
  (1, 2, 7, 23),
  (1, 2, 7, 24)
]

def keysAtPart11 : Array (Key) := #[
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 8, 14),
  (1, 2, 8, 15),
  (1, 2, 8, 16),
  (1, 2, 8, 17),
  (1, 2, 8, 18),
  (1, 2, 8, 19),
  (1, 2, 8, 20),
  (1, 2, 8, 21),
  (1, 2, 8, 22),
  (1, 2, 8, 23),
  (1, 2, 8, 24),
  (1, 3, 2, 5),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9)
]

def keysAtPart12 : Array (Key) := #[
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 2, 15),
  (1, 3, 2, 16),
  (1, 3, 2, 17),
  (1, 3, 2, 18),
  (1, 3, 2, 19),
  (1, 3, 2, 20),
  (1, 3, 2, 21),
  (1, 3, 2, 22),
  (1, 3, 2, 23),
  (1, 3, 2, 24),
  (1, 3, 5, 6),
  (1, 3, 5, 7),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 10)
]

def keysAtPart13 : Array (Key) := #[
  (1, 3, 5, 11),
  (1, 3, 5, 12),
  (1, 3, 5, 13),
  (1, 3, 5, 14),
  (1, 3, 5, 15),
  (1, 3, 5, 16),
  (1, 3, 5, 17),
  (1, 3, 5, 18),
  (1, 3, 5, 19),
  (1, 3, 5, 20),
  (1, 3, 5, 21),
  (1, 3, 5, 22),
  (1, 3, 5, 23),
  (1, 3, 5, 24),
  (1, 3, 5, 25),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 6, 10),
  (1, 3, 6, 11)
]

def keysAtPart14 : Array (Key) := #[
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 6, 14),
  (1, 3, 6, 15),
  (1, 3, 6, 16),
  (1, 3, 6, 17),
  (1, 3, 6, 18),
  (1, 3, 6, 19),
  (1, 3, 6, 20),
  (1, 3, 6, 21),
  (1, 3, 6, 22),
  (1, 3, 6, 23),
  (1, 3, 6, 24),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 15),
  (1, 3, 7, 23),
  (1, 3, 7, 25),
  (1, 3, 8, 25),
  (1, 3, 9, 25)
]

def keysAtPart15 : Array (Key) := #[
  (1, 3, 10, 25),
  (1, 3, 11, 25),
  (1, 3, 12, 25),
  (1, 3, 13, 25),
  (1, 3, 14, 25),
  (1, 3, 15, 25),
  (1, 3, 16, 25),
  (1, 3, 17, 25),
  (1, 3, 18, 25),
  (1, 3, 19, 25),
  (1, 3, 20, 25),
  (1, 3, 21, 25),
  (1, 3, 22, 25),
  (1, 3, 23, 25),
  (1, 3, 24, 25),
  (1, 4, 0, 1),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 9),
  (1, 4, 0, 25)
]

def keysAtPart16 : Array (Key) := #[
  (1, 4, 1, 3),
  (1, 4, 1, 25),
  (1, 4, 3, 6),
  (1, 4, 3, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 25),
  (1, 4, 7, 25),
  (1, 4, 8, 25),
  (1, 4, 9, 25),
  (1, 5, 2, 4),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 2, 15),
  (1, 5, 2, 16),
  (1, 5, 2, 17)
]

def keysAtPart17 : Array (Key) := #[
  (1, 5, 2, 18),
  (1, 5, 2, 19),
  (1, 5, 2, 20),
  (1, 5, 2, 21),
  (1, 5, 2, 22),
  (1, 5, 2, 23),
  (1, 5, 2, 24),
  (1, 5, 4, 25),
  (1, 5, 7, 9),
  (1, 5, 7, 24),
  (1, 5, 7, 25),
  (1, 5, 8, 9),
  (1, 5, 8, 25),
  (1, 5, 9, 23),
  (1, 5, 9, 24),
  (1, 5, 9, 25),
  (1, 5, 11, 25),
  (1, 5, 12, 25),
  (1, 5, 13, 25),
  (1, 5, 14, 25)
]

def keysAtPart18 : Array (Key) := #[
  (1, 5, 15, 25),
  (1, 5, 16, 25),
  (1, 5, 17, 25),
  (1, 5, 18, 25),
  (1, 5, 19, 25),
  (1, 5, 20, 25),
  (1, 5, 21, 25),
  (1, 5, 22, 25),
  (1, 5, 23, 25),
  (1, 5, 24, 25),
  (1, 7, 0, 6),
  (1, 7, 0, 25),
  (1, 7, 3, 6),
  (1, 7, 3, 9),
  (1, 7, 3, 23),
  (1, 7, 3, 24),
  (1, 7, 3, 25),
  (1, 7, 4, 9),
  (1, 7, 4, 10),
  (1, 7, 4, 11)
]

def keysAtPart19 : Array (Key) := #[
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 4, 14),
  (1, 7, 4, 15),
  (1, 7, 4, 16),
  (1, 7, 4, 17),
  (1, 7, 4, 18),
  (1, 7, 4, 19),
  (1, 7, 4, 20),
  (1, 7, 4, 21),
  (1, 7, 4, 22),
  (1, 7, 4, 23),
  (1, 7, 4, 24),
  (1, 7, 4, 25),
  (1, 7, 5, 9),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 13)
]

def keysAtPart20 : Array (Key) := #[
  (1, 7, 6, 14),
  (1, 7, 6, 15),
  (1, 7, 6, 16),
  (1, 7, 6, 17),
  (1, 7, 6, 18),
  (1, 7, 6, 19),
  (1, 7, 6, 20),
  (1, 7, 6, 21),
  (1, 7, 6, 22),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 9, 14),
  (1, 7, 9, 15),
  (1, 7, 9, 16),
  (1, 7, 9, 17),
  (1, 7, 9, 18),
  (1, 7, 9, 19),
  (1, 7, 9, 20)
]

def keysAtPart21 : Array (Key) := #[
  (1, 7, 9, 21),
  (1, 7, 9, 22),
  (1, 7, 9, 23),
  (1, 7, 9, 24),
  (1, 7, 9, 25),
  (1, 7, 10, 23),
  (1, 7, 10, 24),
  (1, 7, 10, 25),
  (1, 7, 11, 23),
  (1, 7, 11, 24),
  (1, 7, 11, 25),
  (1, 7, 12, 23),
  (1, 7, 12, 24),
  (1, 7, 12, 25),
  (1, 7, 13, 23),
  (1, 7, 13, 24),
  (1, 7, 13, 25),
  (1, 7, 14, 23),
  (1, 7, 14, 24),
  (1, 7, 14, 25)
]

def keysAtPart22 : Array (Key) := #[
  (1, 7, 15, 23),
  (1, 7, 15, 24),
  (1, 7, 15, 25),
  (1, 7, 16, 23),
  (1, 7, 16, 24),
  (1, 7, 16, 25),
  (1, 7, 17, 23),
  (1, 7, 17, 24),
  (1, 7, 17, 25),
  (1, 7, 18, 23),
  (1, 7, 18, 24),
  (1, 7, 18, 25),
  (1, 7, 19, 23),
  (1, 7, 19, 24),
  (1, 7, 19, 25),
  (1, 7, 20, 23),
  (1, 7, 20, 24),
  (1, 7, 20, 25),
  (1, 7, 21, 23),
  (1, 7, 21, 24)
]

def keysAtPart23 : Array (Key) := #[
  (1, 7, 21, 25),
  (1, 7, 22, 23),
  (1, 7, 22, 24),
  (1, 7, 22, 25),
  (1, 7, 23, 25),
  (1, 7, 24, 25),
  (1, 8, 1, 2),
  (1, 8, 1, 3),
  (1, 8, 1, 4),
  (1, 8, 1, 10),
  (1, 8, 1, 11),
  (1, 8, 1, 12),
  (1, 8, 1, 13),
  (1, 8, 1, 14),
  (1, 8, 1, 15),
  (1, 8, 1, 16),
  (1, 8, 1, 17),
  (1, 8, 1, 18),
  (1, 8, 1, 19),
  (1, 8, 1, 20)
]

def keysAtPart24 : Array (Key) := #[
  (1, 8, 1, 21),
  (1, 8, 1, 22),
  (1, 8, 1, 23),
  (1, 8, 1, 24),
  (1, 8, 2, 5),
  (1, 8, 2, 7),
  (1, 8, 3, 7),
  (1, 8, 3, 10),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 3, 14),
  (1, 8, 3, 15),
  (1, 8, 3, 16),
  (1, 8, 3, 17),
  (1, 8, 3, 18),
  (1, 8, 3, 19),
  (1, 8, 3, 20),
  (1, 8, 3, 21),
  (1, 8, 3, 22)
]

def keysAtPart25 : Array (Key) := #[
  (1, 8, 3, 23),
  (1, 8, 3, 24),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 10),
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 5, 14),
  (1, 8, 5, 15),
  (1, 8, 5, 16),
  (1, 8, 5, 17),
  (1, 8, 5, 18),
  (1, 8, 5, 19),
  (1, 8, 5, 20),
  (1, 8, 5, 21),
  (1, 8, 5, 22),
  (1, 8, 5, 23),
  (1, 8, 5, 24)
]

def keysAtPart26 : Array (Key) := #[
  (1, 8, 6, 10),
  (1, 8, 7, 10),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 7, 14),
  (1, 8, 7, 15),
  (1, 8, 7, 16),
  (1, 8, 7, 17),
  (1, 8, 7, 18),
  (1, 8, 7, 19),
  (1, 8, 7, 20),
  (1, 8, 7, 21),
  (1, 8, 7, 22),
  (1, 8, 7, 23),
  (1, 8, 7, 24),
  (1, 8, 10, 12),
  (1, 8, 10, 13),
  (1, 8, 10, 14),
  (1, 8, 10, 15)
]

def keysAtPart27 : Array (Key) := #[
  (1, 8, 10, 16),
  (1, 8, 10, 17),
  (1, 8, 10, 18),
  (1, 8, 10, 19),
  (1, 8, 10, 20),
  (1, 8, 10, 21),
  (1, 8, 10, 22),
  (1, 8, 10, 23),
  (1, 8, 10, 24),
  (1, 8, 11, 20),
  (1, 8, 11, 22),
  (1, 8, 11, 23),
  (1, 8, 11, 24),
  (1, 8, 12, 20),
  (1, 8, 12, 22),
  (1, 8, 12, 23),
  (1, 8, 12, 24),
  (1, 8, 13, 22),
  (1, 8, 13, 23),
  (1, 8, 13, 24)
]

def keysAtPart28 : Array (Key) := #[
  (1, 8, 14, 22),
  (1, 8, 14, 23),
  (1, 8, 14, 24),
  (1, 8, 15, 17),
  (1, 8, 15, 18),
  (1, 8, 15, 19),
  (1, 8, 15, 21),
  (1, 8, 15, 22),
  (1, 8, 15, 23),
  (1, 8, 15, 24),
  (1, 8, 16, 22),
  (1, 8, 16, 23),
  (1, 8, 16, 24),
  (1, 8, 17, 23),
  (1, 8, 17, 24),
  (1, 8, 18, 23),
  (1, 8, 18, 24),
  (1, 8, 19, 23),
  (1, 8, 19, 24),
  (1, 8, 20, 22)
]

def keysAtPart29 : Array (Key) := #[
  (1, 8, 20, 23),
  (1, 8, 20, 24),
  (1, 9, 0, 8),
  (1, 9, 0, 11),
  (1, 9, 0, 25),
  (1, 9, 3, 8),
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
  (1, 9, 3, 25)
]

def keysAtPart30 : Array (Key) := #[
  (1, 9, 4, 8),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 4, 15),
  (1, 9, 4, 16),
  (1, 9, 4, 17),
  (1, 9, 4, 18),
  (1, 9, 4, 19),
  (1, 9, 4, 20),
  (1, 9, 4, 21),
  (1, 9, 4, 22),
  (1, 9, 4, 23),
  (1, 9, 4, 24),
  (1, 9, 4, 25),
  (1, 9, 5, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14)
]

def keysAtPart31 : Array (Key) := #[
  (1, 9, 8, 15),
  (1, 9, 8, 16),
  (1, 9, 8, 17),
  (1, 9, 8, 18),
  (1, 9, 8, 19),
  (1, 9, 8, 20),
  (1, 9, 8, 21),
  (1, 9, 8, 22),
  (1, 9, 8, 23),
  (1, 9, 8, 24),
  (1, 9, 11, 25),
  (1, 9, 12, 15),
  (1, 9, 12, 16),
  (1, 9, 12, 17),
  (1, 9, 12, 22),
  (1, 9, 12, 23),
  (1, 9, 12, 24),
  (1, 9, 12, 25),
  (1, 9, 13, 15),
  (1, 9, 13, 16)
]

def keysAtPart32 : Array (Key) := #[
  (1, 9, 13, 17),
  (1, 9, 13, 22),
  (1, 9, 13, 23),
  (1, 9, 13, 24),
  (1, 9, 13, 25),
  (1, 9, 14, 23),
  (1, 9, 14, 24),
  (1, 9, 14, 25),
  (1, 9, 15, 19),
  (1, 9, 15, 23),
  (1, 9, 15, 24),
  (1, 9, 15, 25),
  (1, 9, 16, 23),
  (1, 9, 16, 24),
  (1, 9, 16, 25),
  (1, 9, 17, 23),
  (1, 9, 17, 24),
  (1, 9, 17, 25),
  (1, 9, 18, 23),
  (1, 9, 18, 24)
]

def keysAtPart33 : Array (Key) := #[
  (1, 9, 18, 25),
  (1, 9, 19, 23),
  (1, 9, 19, 24),
  (1, 9, 19, 25),
  (1, 9, 20, 23),
  (1, 9, 20, 24),
  (1, 9, 20, 25),
  (1, 9, 21, 23),
  (1, 9, 21, 24),
  (1, 9, 21, 25),
  (1, 9, 22, 24),
  (1, 9, 22, 25),
  (1, 9, 23, 25),
  (1, 9, 24, 25),
  (1, 24, 3, 4),
  (1, 24, 3, 5),
  (1, 24, 3, 6),
  (1, 24, 3, 25),
  (1, 24, 4, 5),
  (1, 24, 4, 6)
]

def keysAtPart34 : Array (Key) := #[
  (1, 24, 4, 10),
  (1, 24, 4, 25),
  (1, 24, 6, 10),
  (1, 24, 6, 25),
  (1, 25, 3, 5),
  (1, 25, 3, 6),
  (1, 25, 3, 7),
  (1, 25, 3, 8),
  (1, 25, 4, 7),
  (1, 25, 4, 8),
  (1, 25, 4, 10),
  (1, 25, 5, 7),
  (1, 25, 5, 8),
  (1, 25, 5, 9),
  (1, 25, 5, 10),
  (1, 25, 5, 11),
  (1, 25, 5, 12),
  (1, 25, 5, 13),
  (1, 25, 5, 14),
  (1, 25, 5, 15)
]

def keysAtPart35 : Array (Key) := #[
  (1, 25, 5, 16),
  (1, 25, 5, 17),
  (1, 25, 5, 18),
  (1, 25, 5, 19),
  (1, 25, 5, 20),
  (1, 25, 5, 21),
  (1, 25, 5, 22),
  (1, 25, 5, 23),
  (1, 25, 5, 24),
  (1, 25, 6, 8),
  (1, 25, 6, 9),
  (1, 25, 6, 10),
  (1, 25, 6, 11),
  (1, 25, 6, 12),
  (1, 25, 6, 13),
  (1, 25, 6, 14),
  (1, 25, 6, 15),
  (1, 25, 6, 16),
  (1, 25, 6, 17),
  (1, 25, 6, 18)
]

def keysAtPart36 : Array (Key) := #[
  (1, 25, 6, 19),
  (1, 25, 6, 20),
  (1, 25, 6, 21),
  (1, 25, 6, 22),
  (1, 25, 6, 23),
  (1, 25, 6, 24),
  (1, 25, 7, 8),
  (1, 25, 7, 9),
  (1, 25, 7, 10),
  (1, 25, 7, 11),
  (1, 25, 7, 12),
  (1, 25, 7, 13),
  (1, 25, 7, 14),
  (1, 25, 7, 15),
  (1, 25, 7, 16),
  (1, 25, 7, 17),
  (1, 25, 7, 18),
  (1, 25, 7, 19),
  (1, 25, 7, 20),
  (1, 25, 7, 21)
]

def keysAtPart37 : Array (Key) := #[
  (1, 25, 7, 22),
  (1, 25, 7, 23),
  (1, 25, 7, 24),
  (1, 25, 8, 9),
  (1, 25, 8, 10),
  (1, 25, 8, 11),
  (1, 25, 8, 12),
  (1, 25, 8, 13),
  (1, 25, 8, 14),
  (1, 25, 8, 15),
  (1, 25, 8, 16),
  (1, 25, 8, 17),
  (1, 25, 8, 18),
  (1, 25, 8, 19),
  (1, 25, 8, 20),
  (1, 25, 8, 21),
  (1, 25, 8, 22),
  (1, 25, 8, 23),
  (1, 25, 8, 24),
  (2, 33555398, 0, 0)
]

def keysAtPart38 : Array (Key) := #[
  (2, 507, 0, 0),
  (2, 483, 0, 0),
  (2, 33554548, 0, 0),
  (2, 33554501, 0, 0),
  (2, 8308, 0, 0),
  (2, 33554686, 0, 0),
  (2, 33554939, 0, 0),
  (2, 33554658, 0, 0),
  (2, 33554549, 0, 0),
  (2, 41943166, 0, 0),
  (2, 33554509, 0, 0),
  (2, 33554678, 0, 0),
  (2, 50332131, 0, 0),
  (2, 33555062, 0, 0),
  (2, 33554914, 0, 0),
  (2, 994, 0, 0),
  (2, 58720454, 0, 0),
  (2, 65012052, 0, 0),
  (2, 33554628, 0, 0),
  (2, 33554530, 0, 0)
]

def keysAtPart39 : Array (Key) := #[
  (2, 58721108, 0, 0),
  (2, 48235484, 0, 0),
  (2, 33555014, 0, 0),
  (2, 70, 0, 0),
  (2, 33554812, 0, 0),
  (2, 251, 0, 0),
  (2, 33587540, 0, 0),
  (2, 50200916, 0, 0),
  (2, 37740884, 0, 0),
  (2, 29360355, 0, 0),
  (2, 37747028, 0, 0),
  (2, 33554541, 0, 0),
  (2, 998, 0, 0),
  (2, 33555046, 0, 0),
  (2, 33554662, 0, 0),
  (2, 93, 0, 0),
  (2, 33555426, 0, 0),
  (2, 16777979, 0, 0),
  (2, 7340771, 0, 0),
  (2, 29360867, 0, 0)
]

def keysAtPart40 : Array (Key) := #[
  (2, 8155875, 0, 0),
  (2, 8372963, 0, 0),
  (2, 33553362, 0, 0),
  (2, 33553378, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 400 then (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)))))) else (if i < 600 then (if i < 500 then (if i < 440 then (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0)) else (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0)))) else (if i < 540 then (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0)) else (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0))))) else (if i < 700 then (if i < 640 then (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else keysAtPart31[i-620]?.getD (3,0,0,0)) else (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else keysAtPart34[i-680]?.getD (3,0,0,0)))) else (if i < 760 then (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else (if i < 740 then keysAtPart36[i-720]?.getD (3,0,0,0) else keysAtPart37[i-740]?.getD (3,0,0,0))) else (if i < 780 then keysAtPart38[i-760]?.getD (3,0,0,0) else (if i < 800 then keysAtPart39[i-780]?.getD (3,0,0,0) else keysAtPart40[i-800]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(97, 53), (99, 59), (101, 61), (103, 69), (104, 71), (105, 73), (106, 75), (107, 77), (108, 79), (109, 81), (110, 83), (111, 85), (112, 87), (113, 89), (114, 91), (115, 93), (116, 95), (117, 97), (118, 99), (119, 101), (779, 0)],
  [(684, 1307), (691, 1315), (692, 1317), (693, 1319), (694, 1321), (695, 1323), (696, 1325), (697, 1327), (698, 1329), (699, 1331), (700, 1333), (701, 1335), (702, 1337), (703, 1339), (704, 1341), (705, 1343), (706, 1345), (707, 1347), (708, 1349), (762, 0)],
  [(804, 65), (805, 1311), (781, 102), (98, 53), (136, 101), (779, 0)],
  [(805, 1311), (685, 1313), (686, 1315), (687, 1317), (761, 0)],
  [(805, 1311), (807, 1307), (761, 1312), (710, 1319), (722, 1343), (723, 1345), (724, 1347), (762, 0)],
  [(804, 65), (805, 1311), (807, 1307), (808, 1314), (688, 1309), (727, 1319), (739, 1343), (740, 1345), (741, 1347), (778, 102), (100, 59), (102, 61), (120, 69), (121, 71), (122, 73), (123, 75), (124, 77), (125, 79), (126, 81), (127, 83), (128, 85), (129, 87), (130, 89), (131, 91), (132, 93), (133, 95), (134, 97), (135, 99), (806, 0)],
  [(805, 1311), (807, 1307), (690, 1309), (711, 1313), (728, 1315), (744, 1317), (760, 0)],
  [(805, 1311), (810, 1321), (761, 1312), (712, 1323), (713, 1325), (714, 1327), (715, 1329), (716, 1331), (717, 1333), (718, 1335), (719, 1337), (720, 1339), (721, 1341), (725, 1349), (808, 0)],
  [(810, 1321), (811, 1314), (729, 1323), (730, 1325), (731, 1327), (732, 1329), (733, 1331), (734, 1333), (735, 1335), (736, 1337), (737, 1339), (738, 1341), (742, 1349), (809, 0)],
  [(805, 1311), (807, 1307), (812, 1316), (377, 383), (378, 385), (379, 387), (380, 389), (381, 391), (382, 393), (383, 395), (384, 397), (385, 399), (386, 401), (387, 403), (388, 405), (389, 407), (390, 409), (391, 411), (392, 413), (393, 415), (689, 1309), (709, 1313), (726, 1315), (785, 0)],
  [(805, 1311), (807, 1307), (810, 1321), (812, 1316), (813, 373), (726, 1315), (745, 1323), (746, 1325), (747, 1327), (748, 1329), (749, 1331), (750, 1333), (751, 1335), (752, 1337), (753, 1339), (754, 1341), (755, 1343), (756, 1345), (780, 376), (370, 365), (372, 371), (397, 387), (399, 391), (400, 393), (401, 395), (402, 397), (403, 399), (404, 401), (405, 403), (406, 405), (407, 407), (767, 0)],
  [(805, 1311), (807, 1307), (810, 1321), (812, 1316), (813, 373), (501, 423), (519, 427), (726, 1315), (743, 1319), (745, 1323), (746, 1325), (747, 1327), (748, 1329), (749, 1331), (750, 1333), (751, 1335), (752, 1337), (753, 1339), (754, 1341), (777, 0)],
  [(810, 1321), (812, 1316), (813, 373), (498, 459), (499, 461), (500, 463), (726, 1315), (743, 1319), (745, 1323), (746, 1325), (747, 1327), (748, 1329), (749, 1331), (750, 1333), (751, 1335), (752, 1337), (753, 1339), (754, 1341), (755, 1343), (756, 1345), (757, 1347), (758, 1349), (784, 0)],
  [(805, 1311), (807, 1307), (810, 1321), (812, 1316), (813, 373), (815, 465), (726, 1315), (743, 1319), (745, 1323), (746, 1325), (747, 1327), (748, 1329), (749, 1331), (750, 1333), (751, 1335), (752, 1337), (753, 1339), (754, 1341), (816, 423), (777, 426), (484, 421), (502, 425), (516, 459), (517, 461), (518, 463), (774, 0)],
  [(805, 1311), (807, 1307), (810, 1321), (812, 1316), (813, 373), (497, 423), (515, 427), (549, 439), (553, 441), (579, 461), (580, 463), (581, 465), (726, 1315), (743, 1319), (745, 1323), (746, 1325), (756, 1345), (757, 1347), (758, 1349), (788, 0)],
  [(805, 1311), (807, 1307), (810, 1321), (812, 1316), (813, 373), (818, 457), (726, 1315), (743, 1319), (756, 1345), (757, 1347), (758, 1349), (790, 426), (484, 421), (502, 425), (506, 439), (507, 441), (508, 443), (509, 445), (510, 447), (511, 449), (512, 451), (513, 453), (514, 455), (516, 459), (774, 0)],
  [(805, 1311), (807, 1307), (810, 1321), (812, 1316), (813, 373), (518, 427), (551, 439), (555, 441), (558, 443), (561, 445), (568, 447), (571, 449), (573, 451), (575, 453), (577, 455), (726, 1315), (743, 1319), (745, 1323), (746, 1325), (747, 1327), (748, 1329), (749, 1331), (750, 1333), (751, 1335), (752, 1337), (753, 1339), (754, 1341), (777, 0)],
  [(805, 1311), (807, 1307), (810, 1321), (812, 1316), (813, 373), (726, 1315), (743, 1319), (745, 1323), (746, 1325), (747, 1327), (748, 1329), (749, 1331), (750, 1333), (751, 1335), (752, 1337), (753, 1339), (754, 1341), (758, 1349), (787, 464), (574, 451), (576, 453), (578, 455), (777, 0)],
  [(805, 1311), (807, 1307), (810, 1321), (812, 1316), (813, 373), (820, 463), (821, 446), (726, 1315), (743, 1319), (745, 1323), (746, 1325), (747, 1327), (748, 1329), (750, 1333), (751, 1335), (752, 1337), (753, 1339), (754, 1341), (755, 1343), (756, 1345), (757, 1347), (758, 1349), (563, 451), (564, 453), (565, 455), (566, 459), (567, 461), (569, 465), (786, 0)],
  [(560, 461), (562, 465), (819, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(517, 427), (550, 439), (554, 441), (557, 443), (570, 449), (822, 0)],
  [(818, 457), (820, 463), (823, 445), (824, 461), (819, 464), (519, 427), (552, 439), (556, 441), (559, 443), (572, 449), (822, 0)],
  [(818, 457), (825, 422), (488, 439), (489, 441), (490, 443), (491, 445), (492, 447), (493, 449), (494, 451), (495, 453), (496, 455), (817, 0)],
  [(805, 1311), (807, 1307), (812, 1316), (689, 1309), (709, 1313), (726, 1315), (743, 1319), (758, 1349), (797, 484), (582, 469), (585, 475), (600, 477), (775, 0)],
  [(805, 1311), (812, 1316), (813, 373), (588, 475), (603, 477), (618, 485), (709, 1313), (726, 1315), (743, 1319), (746, 1325), (747, 1327), (748, 1329), (752, 1337), (753, 1339), (754, 1341), (755, 1343), (756, 1345), (800, 0)],
  [(805, 1311), (812, 1316), (813, 373), (814, 382), (709, 1313), (726, 1315), (743, 1319), (754, 1341), (755, 1343), (756, 1345), (373, 371), (394, 375), (395, 377), (410, 387), (412, 391), (413, 393), (414, 395), (415, 397), (416, 399), (417, 401), (418, 403), (419, 405), (420, 407), (826, 436), (487, 423), (504, 425), (505, 427), (520, 429), (536, 441), (537, 443), (538, 445), (542, 453), (543, 455), (544, 457), (545, 459), (546, 461), (548, 465), (828, 495), (827, 508), (595, 475), (610, 477), (625, 485), (798, 0)],
  [(829, 518), (584, 469), (599, 475), (615, 477), (644, 495), (666, 509), (796, 0)],
  [(805, 1311), (812, 1316), (813, 373), (596, 475), (611, 477), (626, 485), (669, 519), (709, 1313), (726, 1315), (743, 1319), (746, 1325), (747, 1327), (748, 1329), (752, 1337), (753, 1339), (754, 1341), (755, 1343), (756, 1345), (800, 0)],
  [(805, 1311), (812, 1316), (813, 373), (828, 495), (831, 511), (709, 1313), (726, 1315), (743, 1319), (746, 1325), (747, 1327), (748, 1329), (752, 1337), (753, 1339), (754, 1341), (755, 1343), (756, 1345), (800, 484), (582, 469), (619, 497), (623, 505), (625, 509), (775, 0)],
  [(604, 497), (608, 505), (610, 509), (614, 517), (827, 0)],
  [(814, 382), (373, 371), (394, 375), (395, 377), (410, 387), (412, 391), (413, 393), (414, 395), (415, 397), (416, 399), (417, 401), (418, 403), (419, 405), (420, 407), (826, 436), (487, 423), (504, 425), (505, 427), (520, 429), (536, 441), (537, 443), (538, 445), (542, 453), (543, 455), (544, 457), (545, 459), (546, 461), (548, 465), (828, 495), (831, 511), (833, 477), (832, 474), (589, 497), (593, 505), (829, 0)],
  [(834, 518), (647, 497), (660, 505), (669, 511), (830, 0)],
  [(805, 1311), (812, 1316), (813, 373), (814, 382), (835, 498), (709, 1313), (726, 1315), (743, 1319), (748, 1329), (749, 1331), (750, 1333), (751, 1335), (752, 1337), (753, 1339), (754, 1341), (755, 1343), (756, 1345), (373, 371), (394, 375), (395, 377), (410, 387), (412, 391), (413, 393), (414, 395), (415, 397), (416, 399), (417, 401), (418, 403), (419, 405), (420, 407), (590, 475), (605, 477), (620, 485), (638, 495), (651, 519), (826, 436), (505, 427), (520, 429), (538, 445), (539, 447), (540, 449), (541, 451), (542, 453), (543, 455), (544, 457), (545, 459), (546, 461), (801, 0)],
  [(805, 1311), (812, 1316), (813, 373), (814, 382), (836, 492), (709, 1313), (726, 1315), (743, 1319), (746, 1325), (747, 1327), (748, 1329), (752, 1337), (753, 1339), (754, 1341), (755, 1343), (756, 1345), (373, 371), (394, 375), (395, 377), (410, 387), (412, 391), (413, 393), (414, 395), (415, 397), (416, 399), (417, 401), (418, 403), (419, 405), (420, 407), (587, 475), (602, 477), (617, 485), (631, 499), (637, 519), (826, 436), (505, 427), (520, 429), (536, 441), (537, 443), (538, 445), (542, 453), (543, 455), (544, 457), (545, 459), (546, 461), (800, 0)],
  [(805, 1311), (812, 1316), (813, 373), (592, 475), (607, 477), (622, 485), (633, 493), (640, 495), (657, 519), (709, 1313), (726, 1315), (743, 1319), (748, 1329), (749, 1331), (750, 1333), (751, 1335), (752, 1337), (753, 1339), (754, 1341), (755, 1343), (756, 1345), (801, 0)],
  [(638, 499), (639, 501), (828, 0)],
  [(805, 1311), (812, 1316), (813, 373), (814, 382), (709, 1313), (726, 1315), (743, 1319), (746, 1325), (747, 1327), (748, 1329), (752, 1337), (753, 1339), (754, 1341), (755, 1343), (756, 1345), (373, 371), (394, 375), (395, 377), (410, 387), (412, 391), (413, 393), (414, 395), (415, 397), (416, 399), (417, 401), (418, 403), (419, 405), (420, 407), (826, 436), (505, 427), (520, 429), (536, 441), (537, 443), (538, 445), (539, 447), (540, 449), (541, 451), (542, 453), (543, 455), (544, 457), (545, 459), (546, 461), (838, 503), (837, 506), (609, 477), (624, 485), (800, 0)],
  [(805, 1311), (812, 1316), (813, 373), (606, 477), (621, 485), (632, 493), (709, 1313), (726, 1315), (743, 1319), (748, 1329), (749, 1331), (750, 1333), (751, 1335), (752, 1337), (753, 1339), (754, 1341), (755, 1343), (756, 1345), (801, 0)],
  [(814, 382), (373, 371), (394, 375), (395, 377), (410, 387), (412, 391), (413, 393), (414, 395), (415, 397), (416, 399), (417, 401), (418, 403), (419, 405), (420, 407), (826, 436), (505, 427), (520, 429), (536, 441), (537, 443), (538, 445), (539, 447), (540, 449), (541, 451), (542, 453), (543, 455), (544, 457), (545, 459), (546, 461), (838, 503), (839, 495), (841, 501), (837, 506), (840, 498), (648, 0)],
  [(637, 493), (651, 499), (654, 501), (657, 503), (663, 507), (835, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(843, 519), (842, 474), (587, 493), (590, 499), (591, 501), (592, 503), (594, 507), (834, 0)],
  [(40, 17), (44, 25), (45, 27), (46, 29), (56, 49), (768, 0)],
  [(41, 19), (42, 21), (43, 23), (51, 39), (52, 41), (53, 43), (55, 47), (845, 0)],
  [(20, 17), (21, 19), (22, 21), (24, 25), (25, 27), (26, 29), (31, 39), (32, 41), (33, 43), (35, 47), (36, 49), (768, 0)],
  [(10, 5), (29, 9), (49, 11), (68, 13), (77, 15), (89, 51), (765, 0)],
  [(149, 107), (162, 111), (169, 113), (179, 115), (196, 117), (212, 119), (228, 121), (766, 0)],
  [(151, 107), (163, 111), (170, 113), (181, 115), (198, 117), (214, 119), (230, 121), (766, 0)],
  [(141, 107), (161, 111), (168, 113), (172, 115), (189, 117), (204, 119), (220, 121), (766, 0)],
  [(849, 139), (850, 143), (851, 123), (766, 114), (173, 125), (174, 127), (175, 129), (176, 133), (177, 135), (178, 137), (180, 141), (182, 145), (183, 147), (184, 149), (185, 151), (186, 153), (764, 0)],
  [(137, 107), (157, 115), (158, 117), (159, 119), (160, 121), (164, 153), (772, 0)],
  [(853, 111), (772, 152), (766, 112), (171, 0)],
  [(849, 139), (850, 143), (851, 123), (853, 111), (140, 107), (187, 119), (188, 121), (190, 125), (191, 127), (192, 129), (193, 133), (194, 135), (195, 137), (197, 141), (199, 145), (200, 147), (201, 149), (202, 151), (203, 153), (764, 0)],
  [(853, 111), (855, 117), (852, 112), (854, 114), (165, 0)],
  [(583, 469), (586, 475), (601, 477), (630, 519), (803, 0)],
  [(805, 1311), (807, 1307), (810, 1321), (812, 1316), (813, 373), (408, 377), (421, 383), (461, 411), (462, 413), (463, 415), (726, 1315), (745, 1323), (746, 1325), (747, 1327), (748, 1329), (749, 1331), (750, 1333), (751, 1335), (752, 1337), (753, 1339), (754, 1341), (755, 1343), (756, 1345), (780, 0)],
  [(485, 421), (486, 423), (503, 425), (521, 437), (522, 439), (523, 441), (524, 443), (525, 445), (526, 447), (527, 449), (528, 451), (529, 453), (530, 455), (531, 457), (532, 459), (533, 461), (534, 463), (535, 465), (774, 0)],
  [(805, 1311), (807, 1307), (810, 1321), (812, 1316), (813, 373), (398, 377), (411, 383), (431, 411), (432, 413), (433, 415), (726, 1315), (745, 1323), (746, 1325), (747, 1327), (748, 1329), (749, 1331), (750, 1333), (751, 1335), (752, 1337), (753, 1339), (754, 1341), (755, 1343), (756, 1345), (780, 0)],
  [(805, 1311), (812, 1316), (813, 373), (860, 389), (375, 371), (423, 383), (426, 385), (429, 387), (435, 391), (438, 393), (441, 395), (444, 397), (447, 399), (450, 401), (453, 403), (456, 405), (459, 407), (465, 415), (709, 1313), (726, 1315), (756, 1345), (757, 1347), (758, 1349), (789, 0)],
  [(805, 1311), (812, 1316), (813, 373), (860, 389), (374, 371), (422, 383), (425, 385), (428, 387), (434, 391), (437, 393), (440, 395), (443, 397), (446, 399), (449, 401), (452, 403), (455, 405), (458, 407), (464, 415), (709, 1313), (726, 1315), (756, 1345), (757, 1347), (758, 1349), (789, 0)],
  [(858, 409), (859, 431), (860, 389), (861, 413), (862, 411), (826, 418), (466, 421), (467, 423), (468, 425), (470, 439), (471, 441), (472, 443), (473, 445), (474, 447), (475, 449), (476, 451), (477, 453), (478, 455), (479, 457), (480, 459), (481, 461), (482, 463), (483, 465), (774, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(805, 1311), (812, 1316), (813, 373), (858, 409), (859, 431), (860, 389), (861, 413), (862, 411), (709, 1313), (726, 1315), (743, 1319), (748, 1329), (749, 1331), (750, 1333), (751, 1335), (752, 1337), (753, 1339), (754, 1341), (755, 1343), (756, 1345), (814, 382), (373, 371), (394, 375), (395, 377), (410, 387), (412, 391), (413, 393), (414, 395), (415, 397), (416, 399), (417, 401), (418, 403), (419, 405), (420, 407), (863, 436), (469, 419), (505, 427), (520, 429), (538, 445), (539, 447), (540, 449), (541, 451), (542, 453), (543, 455), (544, 457), (545, 459), (546, 461), (844, 512), (597, 475), (612, 477), (627, 485), (634, 493), (641, 495), (801, 0)],
  [(805, 1311), (807, 1307), (812, 1316), (858, 409), (859, 431), (860, 389), (861, 413), (862, 411), (864, 516), (689, 1309), (709, 1313), (726, 1315), (743, 1319), (758, 1349), (814, 382), (629, 485), (636, 493), (643, 495), (646, 497), (650, 499), (653, 501), (656, 503), (659, 505), (662, 507), (665, 509), (668, 511), (670, 513), (373, 371), (394, 375), (395, 377), (410, 387), (412, 391), (413, 393), (414, 395), (415, 397), (416, 399), (417, 401), (418, 403), (419, 405), (420, 407), (863, 436), (469, 419), (487, 423), (504, 425), (505, 427), (520, 429), (548, 465), (797, 0)],
  [(805, 1311), (812, 1316), (813, 373), (858, 409), (859, 431), (860, 389), (861, 413), (862, 411), (865, 514), (709, 1313), (726, 1315), (743, 1319), (756, 1345), (757, 1347), (758, 1349), (814, 382), (598, 475), (613, 477), (628, 485), (635, 493), (642, 495), (645, 497), (649, 499), (652, 501), (655, 503), (658, 505), (661, 507), (664, 509), (667, 511), (373, 371), (394, 375), (395, 377), (410, 387), (412, 391), (413, 393), (414, 395), (415, 397), (416, 399), (417, 401), (418, 403), (419, 405), (420, 407), (863, 436), (469, 419), (505, 427), (520, 429), (546, 461), (547, 463), (548, 465), (799, 0)],
  [(866, 518), (584, 469), (599, 475), (615, 477), (637, 493), (644, 495), (647, 497), (651, 499), (654, 501), (657, 503), (660, 505), (663, 507), (666, 509), (669, 511), (671, 513), (672, 515), (673, 517), (796, 0)],
  [(3, 5), (22, 9), (42, 11), (61, 13), (76, 15), (82, 51), (765, 0)],
  [(848, 35), (868, 21), (583, 469), (586, 475), (601, 477), (630, 519), (763, 1260), (676, 1255), (679, 1257), (682, 1269), (803, 0)],
  [(677, 1255), (681, 1257), (683, 1261), (795, 0)],
  [(16, 5), (35, 9), (55, 11), (74, 13), (78, 15), (95, 51), (765, 0)],
  [(805, 1311), (807, 1307), (810, 1321), (812, 1316), (813, 373), (861, 413), (862, 411), (867, 384), (726, 1315), (745, 1323), (746, 1325), (747, 1327), (748, 1329), (749, 1331), (750, 1333), (751, 1335), (752, 1337), (753, 1339), (754, 1341), (755, 1343), (756, 1345), (396, 377), (409, 383), (780, 0)],
  [(813, 373), (858, 409), (860, 389), (861, 413), (862, 411), (371, 365), (376, 371), (424, 383), (427, 385), (430, 387), (436, 391), (439, 393), (442, 395), (445, 397), (448, 399), (451, 401), (454, 403), (457, 405), (460, 407), (767, 0)],
  [(870, 1299), (871, 47), (873, 415), (37, 9), (57, 11), (79, 15), (80, 17), (81, 19), (83, 23), (84, 25), (85, 27), (86, 29), (87, 31), (88, 33), (90, 37), (91, 39), (92, 41), (93, 43), (94, 45), (96, 49), (872, 490), (869, 0)],
  [(871, 47), (874, 51), (5, 5), (24, 9), (44, 11), (63, 13), (769, 0)],
  [(870, 1299), (871, 47), (873, 415), (875, 25), (18, 9), (38, 11), (58, 15), (59, 17), (60, 19), (62, 23), (64, 27), (65, 29), (66, 31), (67, 33), (69, 37), (70, 39), (71, 41), (72, 43), (73, 45), (75, 49), (872, 490), (869, 0)],
  [(870, 1299), (871, 47), (873, 415), (874, 51), (875, 25), (876, 13), (872, 490), (765, 4), (1, 17), (2, 19), (4, 23), (6, 27), (7, 29), (8, 31), (9, 33), (11, 37), (12, 39), (13, 41), (14, 43), (15, 45), (17, 49), (869, 0)],
  [(870, 1299), (873, 415), (676, 1255), (679, 1257), (682, 1269), (872, 490), (857, 0)],
  [(848, 35), (870, 1299), (878, 1261), (23, 23), (27, 31), (28, 33), (30, 37), (34, 45), (795, 1254), (847, 1258), (675, 0)],
  [(870, 1299), (873, 415), (878, 1261), (872, 490), (770, 166), (791, 220), (583, 469), (586, 475), (616, 479), (630, 519), (255, 169), (324, 229), (802, 0)],
  [(253, 161), (272, 167), (291, 169), (296, 171), (313, 207), (771, 0)],
  [(870, 1299), (878, 1261), (881, 203), (274, 167), (297, 171), (298, 173), (299, 175), (300, 177), (301, 179), (302, 181), (303, 183), (304, 185), (305, 187), (306, 189), (307, 191), (308, 193), (309, 195), (310, 197), (311, 199), (312, 201), (314, 205), (770, 0)],
  [(245, 161), (264, 167), (283, 169), (295, 171), (305, 207), (771, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(848, 35), (870, 1299), (878, 1261), (879, 9), (877, 10), (47, 31), (48, 33), (50, 37), (54, 45), (846, 0)],
  [(871, 47), (874, 51), (876, 13), (0, 5), (19, 9), (39, 11), (769, 0)],
  [(870, 1299), (878, 1261), (881, 203), (883, 187), (236, 167), (237, 171), (238, 173), (239, 175), (240, 177), (241, 179), (242, 181), (243, 183), (244, 185), (246, 189), (247, 191), (248, 193), (249, 195), (250, 197), (251, 199), (252, 201), (254, 205), (770, 0)],
  [(870, 1299), (878, 1261), (881, 203), (883, 187), (882, 207), (886, 161), (773, 168), (275, 171), (278, 177), (279, 179), (280, 181), (281, 183), (282, 185), (284, 189), (285, 191), (286, 193), (287, 195), (288, 197), (289, 199), (290, 201), (292, 205), (770, 0)],
  [(882, 207), (886, 161), (887, 174), (277, 169), (294, 171), (771, 0)],
  [(331, 265), (351, 279), (352, 311), (782, 0)],
  [(878, 1261), (881, 203), (883, 187), (889, 277), (795, 1256), (678, 1259), (680, 1269), (880, 208), (315, 211), (316, 221), (318, 227), (793, 0)],
  [(849, 139), (850, 143), (851, 123), (853, 111), (856, 106), (138, 113), (139, 115), (142, 125), (143, 127), (144, 129), (145, 131), (146, 133), (147, 135), (148, 137), (150, 141), (152, 145), (153, 147), (154, 149), (155, 151), (783, 0)],
  [(849, 139), (850, 143), (853, 111), (891, 118), (166, 113), (205, 125), (206, 127), (207, 129), (208, 131), (209, 133), (210, 135), (211, 137), (213, 141), (215, 145), (216, 147), (217, 149), (218, 151), (792, 0)],
  [(892, 152), (156, 107), (219, 119), (856, 0)],
  [(849, 139), (850, 143), (853, 111), (321, 211), (325, 221), (326, 223), (327, 225), (328, 227), (893, 120), (167, 113), (221, 125), (222, 127), (223, 129), (224, 131), (225, 133), (226, 135), (227, 137), (229, 141), (231, 145), (232, 147), (233, 149), (234, 151), (235, 153), (792, 0)],
  [(894, 259), (776, 310), (347, 269), (355, 279), (356, 283), (357, 285), (358, 287), (359, 289), (360, 291), (361, 293), (362, 295), (363, 297), (364, 299), (365, 301), (366, 303), (367, 305), (890, 214), (320, 211), (322, 221), (323, 227), (793, 0)],
  [(849, 139), (850, 143), (853, 111), (167, 113), (221, 125), (222, 127), (223, 129), (224, 131), (225, 133), (226, 135), (227, 137), (229, 141), (231, 145), (232, 147), (233, 149), (234, 151), (235, 153), (794, 258), (792, 226), (328, 0)],
  [(855, 117), (138, 107), (165, 115), (166, 119), (167, 121), (854, 0)],
  [(849, 139), (850, 143), (853, 111), (897, 113), (142, 125), (143, 127), (144, 129), (145, 131), (146, 133), (147, 135), (148, 137), (150, 141), (152, 145), (153, 147), (154, 149), (155, 151), (156, 153), (793, 258), (326, 223), (327, 225), (792, 0)],
  [(849, 139), (850, 143), (853, 111), (855, 117), (897, 113), (793, 258), (898, 107), (326, 223), (327, 225), (852, 118), (205, 125), (206, 127), (207, 129), (208, 131), (209, 133), (210, 135), (211, 137), (213, 141), (215, 145), (216, 147), (217, 149), (218, 151), (219, 153), (792, 0)],
  [(885, 15), (674, 1257), (675, 1259), (884, 0)],
  [(870, 1299), (878, 1261), (881, 203), (883, 187), (900, 1255), (256, 171), (257, 173), (258, 175), (259, 177), (260, 179), (261, 181), (262, 183), (263, 185), (265, 189), (266, 191), (267, 193), (268, 195), (269, 197), (270, 199), (271, 201), (273, 205), (795, 1256), (791, 1258), (678, 0)],
  [(900, 1255), (882, 207), (886, 161), (888, 172), (276, 169), (293, 171), (771, 0)],
  [(315, 211), (316, 221), (317, 223), (319, 259), (794, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(902, 166), (903, 209), (901, 214), (320, 211), (323, 227), (793, 0)],
  [(904, 258), (321, 211), (326, 223), (327, 225), (328, 227), (896, 121), (899, 0)],
  [(870, 1299), (873, 415), (878, 1261), (881, 203), (883, 187), (889, 277), (900, 1255), (902, 166), (903, 209), (905, 220), (872, 490), (795, 1256), (255, 169), (256, 171), (257, 173), (258, 175), (259, 177), (260, 179), (261, 181), (262, 183), (263, 185), (265, 189), (266, 191), (267, 193), (268, 195), (269, 197), (270, 199), (271, 201), (273, 205), (322, 215), (324, 229), (325, 259), (583, 469), (586, 475), (616, 479), (630, 519), (678, 1259), (680, 1269), (895, 264), (329, 269), (332, 279), (333, 283), (334, 285), (335, 287), (336, 289), (337, 291), (338, 293), (339, 295), (340, 297), (341, 299), (342, 301), (343, 303), (344, 305), (802, 0)],
  [(889, 277), (346, 265), (349, 275), (354, 279), (369, 311), (759, 0)],
  [(907, 309), (350, 275), (368, 307), (906, 0)],
  [(907, 309), (908, 311), (782, 264), (330, 275), (345, 307), (906, 0)],
  [(907, 309), (908, 311), (909, 278), (332, 265), (348, 275), (353, 307), (776, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 864 then (if i < 824 then hintsAtPart0[i-804]?.getD [] else (if i < 844 then hintsAtPart1[i-824]?.getD [] else hintsAtPart2[i-844]?.getD [])) else (if i < 884 then hintsAtPart3[i-864]?.getD [] else (if i < 904 then hintsAtPart4[i-884]?.getD [] else hintsAtPart5[i-904]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (804+i)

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
theorem allSeedsChunk800 : (List.range' 800 4).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 804) : testSeed i = true := by
  have partition : List.range 804 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 16) ++ (List.range' 752 16) ++ (List.range' 768 16) ++ (List.range' 784 16) ++ (List.range' 800 4) := by decide +kernel
  have all : (List.range 804).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720, allSeedsChunk736, allSeedsChunk752, allSeedsChunk768, allSeedsChunk784, allSeedsChunk800]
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
theorem allRupChunk96 : (List.range' 96 11).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 107) : testRup i = true := by
  have partition : List.range 107 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 11) := by decide +kernel
  have all : (List.range 107).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 804 910 allSeeds
  · intro j lo hi
    have check := allRup (j-804) (by omega)
    have e : 804+(j-804) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31195_aux

theorem PEqualNP.Outside.L_lib_31195 :
    let N : List (List ℕ) := [[1, 3], [2, 7], [0, 25], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 2], [0, 1]]
    ∀ M : List (List ℕ), M.length = 26 →
      (∀ v : ℕ, v < 26 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 26 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 10 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31195_aux.verified M hM
