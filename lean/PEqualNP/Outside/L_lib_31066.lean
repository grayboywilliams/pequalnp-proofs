import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31066_aux
def base : List (List ℕ) := [[1, 3], [2, 10], [0, 23], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [0, 2], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 36], [1, 37], [0, 1]]
def n : ℕ := 38
def s : ℕ := 18
def t : ℕ := 27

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
  [5, 21],
  [5, 23],
  [5, 25],
  [5, 27],
  [5, 29],
  [5, 31],
  [5, 33],
  [5, 35],
  [5, 47],
  [5, 53],
  [5, 55],
  [5, 57],
  [5, 59],
  [5, 61],
  [5, 63],
  [5, 65],
  [5, 73],
  [5, 75],
  [9, 15],
  [9, 17]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [9, 19],
  [9, 21],
  [9, 23],
  [9, 25],
  [9, 27],
  [9, 29],
  [9, 31],
  [9, 33],
  [9, 35],
  [9, 47],
  [9, 49],
  [9, 53],
  [9, 55],
  [9, 57],
  [9, 59],
  [9, 61],
  [9, 63],
  [9, 65],
  [9, 67],
  [9, 69]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [9, 71],
  [9, 73],
  [9, 75],
  [11, 15],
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
  [11, 47],
  [11, 49],
  [11, 53],
  [11, 55],
  [11, 57],
  [11, 59]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [11, 61],
  [11, 63],
  [11, 65],
  [11, 67],
  [11, 69],
  [11, 71],
  [11, 73],
  [11, 75],
  [13, 21],
  [13, 23],
  [13, 25],
  [13, 27],
  [13, 29],
  [13, 31],
  [13, 33],
  [13, 35],
  [13, 53],
  [13, 55],
  [13, 57],
  [13, 59]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [13, 61],
  [13, 63],
  [13, 65],
  [13, 73],
  [13, 75],
  [15, 21],
  [15, 23],
  [15, 25],
  [15, 27],
  [15, 29],
  [15, 31],
  [15, 33],
  [15, 35],
  [15, 53],
  [15, 55],
  [15, 57],
  [15, 59],
  [15, 61],
  [15, 63],
  [15, 65]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [15, 73],
  [15, 75],
  [17, 21],
  [17, 23],
  [17, 25],
  [17, 27],
  [17, 29],
  [17, 31],
  [17, 33],
  [17, 35],
  [17, 53],
  [17, 55],
  [17, 57],
  [17, 59],
  [17, 61],
  [17, 63],
  [17, 65],
  [17, 73],
  [17, 75],
  [19, 21]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [19, 23],
  [19, 25],
  [19, 27],
  [19, 29],
  [19, 31],
  [19, 33],
  [19, 35],
  [19, 47],
  [19, 53],
  [19, 55],
  [19, 57],
  [19, 59],
  [19, 61],
  [19, 63],
  [19, 65],
  [19, 73],
  [19, 75],
  [21, 47],
  [21, 49],
  [21, 51]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [21, 63],
  [21, 65],
  [21, 73],
  [21, 75],
  [23, 47],
  [23, 49],
  [23, 51],
  [23, 63],
  [23, 65],
  [23, 73],
  [23, 75],
  [25, 47],
  [25, 49],
  [25, 51],
  [25, 53],
  [25, 55],
  [25, 57],
  [25, 59],
  [25, 61],
  [25, 63]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [25, 65],
  [25, 73],
  [25, 75],
  [27, 47],
  [27, 49],
  [27, 53],
  [27, 55],
  [27, 57],
  [27, 59],
  [27, 61],
  [29, 47],
  [29, 49],
  [29, 53],
  [29, 55],
  [29, 57],
  [29, 59],
  [29, 61],
  [31, 47],
  [31, 49],
  [31, 53]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [31, 55],
  [31, 57],
  [31, 59],
  [31, 61],
  [33, 47],
  [33, 49],
  [33, 53],
  [33, 55],
  [33, 57],
  [33, 59],
  [33, 61],
  [35, 47],
  [35, 49],
  [35, 53],
  [35, 55],
  [35, 57],
  [35, 59],
  [35, 61],
  [37, 53],
  [37, 55]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [37, 57],
  [37, 59],
  [37, 61],
  [39, 53],
  [39, 55],
  [39, 57],
  [39, 59],
  [39, 61],
  [41, 53],
  [41, 55],
  [41, 57],
  [41, 59],
  [41, 61],
  [43, 53],
  [43, 55],
  [43, 57],
  [43, 59],
  [43, 61],
  [45, 53],
  [45, 55]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [45, 57],
  [45, 59],
  [45, 61],
  [47, 53],
  [47, 55],
  [47, 57],
  [47, 59],
  [47, 61],
  [47, 63],
  [47, 65],
  [47, 73],
  [47, 75],
  [49, 53],
  [49, 55],
  [49, 57],
  [49, 59],
  [49, 61],
  [49, 63],
  [49, 65],
  [49, 73]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [49, 75],
  [53, 65],
  [53, 67],
  [53, 69],
  [53, 71],
  [53, 73],
  [53, 75],
  [55, 65],
  [55, 67],
  [55, 69],
  [55, 71],
  [55, 73],
  [55, 75],
  [57, 65],
  [57, 67],
  [57, 69],
  [57, 71],
  [57, 73],
  [57, 75],
  [59, 65]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [59, 67],
  [59, 69],
  [59, 71],
  [59, 73],
  [59, 75],
  [61, 65],
  [61, 67],
  [61, 69],
  [61, 71],
  [61, 73],
  [61, 75],
  [77, 119],
  [77, 123],
  [77, 125],
  [77, 127],
  [77, 129],
  [77, 131],
  [77, 133],
  [77, 135],
  [77, 137]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [77, 139],
  [77, 141],
  [77, 143],
  [77, 145],
  [77, 147],
  [77, 149],
  [77, 151],
  [83, 119],
  [83, 123],
  [83, 125],
  [83, 127],
  [83, 129],
  [83, 131],
  [83, 133],
  [83, 135],
  [83, 137],
  [83, 139],
  [83, 141],
  [83, 143],
  [83, 145]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [83, 147],
  [83, 149],
  [83, 151],
  [85, 117],
  [85, 119],
  [85, 121],
  [85, 123],
  [85, 125],
  [85, 127],
  [85, 129],
  [85, 131],
  [85, 133],
  [85, 135],
  [85, 137],
  [85, 139],
  [85, 141],
  [85, 143],
  [85, 145],
  [85, 147],
  [85, 149]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [85, 151],
  [89, 127],
  [89, 151],
  [91, 127],
  [91, 151],
  [93, 119],
  [93, 125],
  [93, 127],
  [93, 129],
  [93, 131],
  [93, 133],
  [93, 135],
  [93, 137],
  [93, 139],
  [93, 141],
  [93, 143],
  [93, 145],
  [93, 147],
  [93, 149],
  [93, 151]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [95, 119],
  [95, 125],
  [95, 127],
  [95, 129],
  [95, 131],
  [95, 133],
  [95, 135],
  [95, 137],
  [95, 139],
  [95, 141],
  [95, 143],
  [95, 145],
  [95, 147],
  [95, 149],
  [95, 151],
  [99, 117],
  [99, 119],
  [99, 121],
  [99, 123],
  [99, 125]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [99, 127],
  [99, 129],
  [99, 131],
  [99, 133],
  [99, 135],
  [99, 137],
  [99, 139],
  [99, 141],
  [99, 143],
  [99, 145],
  [99, 147],
  [99, 149],
  [99, 151],
  [101, 117],
  [101, 119],
  [101, 121],
  [101, 123],
  [101, 125],
  [101, 127],
  [101, 129]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [101, 131],
  [101, 133],
  [101, 135],
  [101, 137],
  [101, 139],
  [101, 141],
  [101, 143],
  [101, 145],
  [101, 147],
  [101, 149],
  [101, 151],
  [103, 119],
  [103, 123],
  [103, 125],
  [103, 127],
  [103, 129],
  [103, 131],
  [103, 133],
  [103, 135],
  [103, 137]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [103, 139],
  [103, 141],
  [103, 143],
  [103, 145],
  [103, 147],
  [103, 149],
  [103, 151],
  [105, 119],
  [105, 123],
  [105, 125],
  [105, 127],
  [105, 129],
  [105, 131],
  [105, 133],
  [105, 135],
  [105, 137],
  [105, 139],
  [105, 141],
  [105, 143],
  [105, 145]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [105, 147],
  [105, 149],
  [105, 151],
  [107, 119],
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
  [109, 119]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [109, 123],
  [109, 125],
  [109, 127],
  [109, 129],
  [109, 131],
  [109, 133],
  [109, 135],
  [109, 137],
  [109, 139],
  [109, 141],
  [109, 143],
  [109, 145],
  [109, 147],
  [109, 149],
  [109, 151],
  [111, 119],
  [111, 123],
  [111, 125],
  [111, 127],
  [111, 129]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [111, 131],
  [111, 133],
  [111, 135],
  [111, 137],
  [111, 139],
  [111, 141],
  [111, 143],
  [111, 145],
  [111, 147],
  [111, 149],
  [111, 151],
  [113, 119],
  [113, 123],
  [113, 125],
  [113, 127],
  [113, 129],
  [113, 131],
  [113, 133],
  [113, 135],
  [113, 137]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [113, 139],
  [113, 141],
  [113, 143],
  [113, 145],
  [113, 147],
  [113, 149],
  [113, 151],
  [115, 119],
  [115, 123],
  [115, 125],
  [115, 127],
  [115, 129],
  [115, 131],
  [115, 133],
  [115, 135],
  [115, 137],
  [115, 139],
  [115, 141],
  [115, 143],
  [115, 145]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [115, 147],
  [115, 149],
  [115, 151],
  [117, 123],
  [117, 125],
  [117, 127],
  [117, 129],
  [117, 131],
  [117, 133],
  [117, 135],
  [117, 137],
  [117, 139],
  [117, 141],
  [117, 143],
  [117, 145],
  [117, 147],
  [117, 149],
  [117, 151],
  [119, 123],
  [119, 125]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [119, 127],
  [119, 129],
  [119, 131],
  [119, 133],
  [119, 135],
  [119, 137],
  [119, 139],
  [119, 143],
  [119, 145],
  [119, 147],
  [119, 149],
  [119, 151],
  [121, 123],
  [121, 125],
  [121, 127],
  [121, 129],
  [121, 131],
  [121, 133],
  [121, 135],
  [121, 137]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [121, 139],
  [121, 143],
  [121, 145],
  [121, 147],
  [121, 149],
  [121, 151],
  [123, 127],
  [123, 143],
  [123, 145],
  [123, 147],
  [123, 151],
  [125, 141],
  [155, 159],
  [155, 161],
  [155, 163],
  [155, 165],
  [155, 167],
  [155, 169],
  [155, 171],
  [155, 177]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [155, 179],
  [155, 181],
  [155, 183],
  [155, 185],
  [155, 187],
  [155, 189],
  [155, 191],
  [155, 193],
  [155, 195],
  [159, 173],
  [159, 175],
  [159, 197],
  [159, 201],
  [159, 203],
  [159, 205],
  [159, 207],
  [159, 209],
  [159, 211],
  [159, 213],
  [159, 215]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [159, 217],
  [159, 219],
  [159, 221],
  [159, 223],
  [159, 225],
  [159, 227],
  [161, 173],
  [161, 175],
  [161, 197],
  [161, 201],
  [161, 203],
  [161, 205],
  [161, 207],
  [161, 209],
  [161, 211],
  [161, 213],
  [161, 215],
  [161, 217],
  [161, 219],
  [161, 221]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [161, 223],
  [161, 225],
  [161, 227],
  [163, 173],
  [163, 175],
  [163, 197],
  [163, 201],
  [163, 203],
  [163, 205],
  [163, 207],
  [163, 209],
  [163, 211],
  [163, 213],
  [163, 215],
  [163, 217],
  [163, 219],
  [163, 221],
  [163, 223],
  [163, 225],
  [163, 227]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [165, 173],
  [165, 175],
  [165, 197],
  [165, 201],
  [165, 203],
  [165, 205],
  [165, 207],
  [165, 209],
  [165, 211],
  [165, 213],
  [165, 215],
  [165, 217],
  [165, 219],
  [165, 221],
  [165, 223],
  [165, 225],
  [165, 227],
  [167, 169],
  [167, 173],
  [167, 175]
]

def rowsAtPart32 : Array (List ℕ) := #[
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
  [167, 201],
  [167, 203],
  [167, 205],
  [167, 207],
  [167, 209],
  [167, 211],
  [167, 213],
  [167, 215],
  [167, 217],
  [167, 219]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [167, 221],
  [167, 223],
  [167, 225],
  [167, 227],
  [169, 173],
  [169, 175],
  [169, 197],
  [169, 201],
  [169, 203],
  [169, 205],
  [169, 207],
  [169, 209],
  [169, 211],
  [169, 213],
  [169, 215],
  [169, 217],
  [169, 219],
  [169, 221],
  [169, 223],
  [169, 225]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [169, 227],
  [171, 173],
  [171, 175],
  [171, 197],
  [171, 201],
  [171, 203],
  [171, 205],
  [171, 207],
  [171, 209],
  [171, 211],
  [171, 213],
  [171, 215],
  [171, 217],
  [171, 219],
  [171, 221],
  [171, 223],
  [171, 225],
  [171, 227],
  [173, 177],
  [173, 179]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [173, 181],
  [173, 183],
  [173, 185],
  [173, 187],
  [173, 189],
  [173, 191],
  [173, 193],
  [173, 195],
  [175, 179],
  [175, 181],
  [175, 183],
  [175, 185],
  [175, 187],
  [175, 189],
  [175, 191],
  [175, 193],
  [175, 195],
  [175, 201],
  [175, 203],
  [175, 205]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [175, 207],
  [175, 209],
  [175, 211],
  [175, 213],
  [175, 215],
  [175, 217],
  [175, 219],
  [175, 221],
  [175, 223],
  [175, 227],
  [177, 205],
  [177, 207],
  [177, 209],
  [177, 211],
  [177, 213],
  [177, 217],
  [177, 219],
  [177, 221],
  [177, 223],
  [177, 225]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [177, 227],
  [179, 201],
  [179, 203],
  [179, 205],
  [179, 207],
  [179, 209],
  [179, 211],
  [179, 213],
  [179, 215],
  [179, 217],
  [179, 219],
  [179, 221],
  [179, 223],
  [179, 225],
  [179, 227],
  [181, 201],
  [181, 203],
  [181, 205],
  [181, 207],
  [181, 209]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [181, 211],
  [181, 213],
  [181, 215],
  [181, 217],
  [181, 219],
  [181, 221],
  [181, 223],
  [181, 225],
  [181, 227],
  [183, 201],
  [183, 203],
  [183, 205],
  [183, 207],
  [183, 209],
  [183, 211],
  [183, 213],
  [183, 215],
  [183, 217],
  [183, 219],
  [183, 221]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [183, 223],
  [183, 225],
  [183, 227],
  [185, 201],
  [185, 203],
  [185, 205],
  [185, 207],
  [185, 209],
  [185, 211],
  [185, 213],
  [185, 215],
  [185, 217],
  [185, 219],
  [185, 221],
  [185, 223],
  [185, 225],
  [185, 227],
  [187, 201],
  [187, 203],
  [187, 205]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [187, 207],
  [187, 209],
  [187, 211],
  [187, 213],
  [187, 215],
  [187, 217],
  [187, 219],
  [187, 221],
  [187, 223],
  [187, 225],
  [187, 227],
  [189, 201],
  [189, 203],
  [189, 205],
  [189, 207],
  [189, 209],
  [189, 211],
  [189, 213],
  [189, 215],
  [189, 217]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [189, 219],
  [189, 221],
  [189, 223],
  [189, 225],
  [189, 227],
  [191, 201],
  [191, 203],
  [191, 205],
  [191, 207],
  [191, 209],
  [191, 211],
  [191, 213],
  [191, 215],
  [191, 217],
  [191, 219],
  [191, 221],
  [191, 223],
  [191, 225],
  [191, 227],
  [193, 201]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [193, 203],
  [193, 205],
  [193, 207],
  [193, 209],
  [193, 211],
  [193, 213],
  [193, 215],
  [193, 217],
  [193, 219],
  [193, 221],
  [193, 223],
  [193, 225],
  [193, 227],
  [195, 201],
  [195, 203],
  [195, 205],
  [195, 207],
  [195, 209],
  [195, 211],
  [195, 213]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [195, 215],
  [195, 217],
  [195, 219],
  [195, 221],
  [195, 223],
  [195, 225],
  [195, 227],
  [197, 201],
  [197, 203],
  [197, 205],
  [197, 207],
  [197, 209],
  [197, 211],
  [197, 213],
  [197, 215],
  [197, 217],
  [197, 219],
  [197, 221],
  [197, 223],
  [197, 227]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [201, 227],
  [203, 227],
  [215, 227],
  [685, 705],
  [685, 733],
  [685, 735],
  [685, 737],
  [685, 739],
  [685, 741],
  [685, 743],
  [685, 745],
  [685, 747],
  [685, 749],
  [685, 751],
  [685, 753],
  [691, 705],
  [691, 733],
  [691, 735],
  [691, 737],
  [691, 739]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [691, 741],
  [691, 743],
  [691, 745],
  [691, 747],
  [691, 749],
  [691, 751],
  [691, 753],
  [705, 709],
  [705, 711],
  [705, 713],
  [705, 715],
  [705, 717],
  [705, 719],
  [705, 721],
  [705, 723],
  [705, 725],
  [705, 727],
  [705, 729],
  [705, 731],
  [705, 733]
]

def rowsAtPart46 : Array (List ℕ) := #[
  [705, 757],
  [705, 759],
  [707, 731],
  [707, 733],
  [709, 731],
  [709, 733],
  [709, 735],
  [709, 737],
  [709, 739],
  [709, 741],
  [709, 743],
  [709, 745],
  [709, 747],
  [709, 749],
  [709, 751],
  [709, 753],
  [711, 731],
  [711, 733],
  [711, 735],
  [711, 737]
]

def rowsAtPart47 : Array (List ℕ) := #[
  [711, 739],
  [711, 741],
  [711, 743],
  [711, 745],
  [711, 747],
  [711, 749],
  [711, 751],
  [711, 753],
  [713, 731],
  [713, 733],
  [713, 735],
  [713, 737],
  [713, 739],
  [713, 741],
  [713, 743],
  [713, 745],
  [713, 747],
  [713, 749],
  [713, 751],
  [713, 753]
]

def rowsAtPart48 : Array (List ℕ) := #[
  [715, 731],
  [715, 733],
  [715, 735],
  [715, 737],
  [715, 739],
  [715, 741],
  [715, 743],
  [715, 745],
  [715, 747],
  [715, 749],
  [715, 751],
  [715, 753],
  [717, 731],
  [717, 733],
  [717, 735],
  [717, 737],
  [717, 739],
  [717, 741],
  [717, 743],
  [717, 745]
]

def rowsAtPart49 : Array (List ℕ) := #[
  [717, 747],
  [717, 749],
  [717, 751],
  [717, 753],
  [719, 731],
  [719, 733],
  [719, 735],
  [719, 737],
  [719, 739],
  [719, 741],
  [719, 743],
  [719, 745],
  [719, 747],
  [719, 749],
  [719, 751],
  [719, 753],
  [721, 731],
  [721, 733],
  [721, 735],
  [721, 737]
]

def rowsAtPart50 : Array (List ℕ) := #[
  [721, 739],
  [721, 741],
  [721, 743],
  [721, 745],
  [721, 747],
  [721, 749],
  [721, 751],
  [721, 753],
  [723, 731],
  [723, 733],
  [723, 735],
  [723, 737],
  [723, 739],
  [723, 741],
  [723, 743],
  [723, 745],
  [723, 747],
  [723, 749],
  [723, 751],
  [723, 753]
]

def rowsAtPart51 : Array (List ℕ) := #[
  [725, 731],
  [725, 733],
  [725, 735],
  [725, 737],
  [725, 739],
  [725, 741],
  [725, 743],
  [725, 745],
  [725, 747],
  [725, 749],
  [725, 751],
  [725, 753],
  [727, 731],
  [727, 733],
  [727, 735],
  [727, 737],
  [727, 739],
  [727, 741],
  [727, 743],
  [727, 745]
]

def rowsAtPart52 : Array (List ℕ) := #[
  [727, 747],
  [727, 749],
  [727, 751],
  [727, 753],
  [729, 731],
  [729, 733],
  [729, 735],
  [729, 737],
  [729, 739],
  [729, 741],
  [729, 743],
  [729, 745],
  [729, 747],
  [729, 749],
  [729, 751],
  [729, 753],
  [731, 733],
  [731, 735],
  [731, 737],
  [731, 739]
]

def rowsAtPart53 : Array (List ℕ) := #[
  [731, 741],
  [731, 743],
  [731, 745],
  [731, 747],
  [731, 749],
  [731, 751],
  [731, 753],
  [731, 755],
  [731, 757],
  [731, 759],
  [733, 735],
  [733, 737],
  [733, 739],
  [733, 741],
  [733, 743],
  [733, 745],
  [733, 747],
  [733, 749],
  [733, 751],
  [733, 753]
]

def rowsAtPart54 : Array (List ℕ) := #[
  [733, 755],
  [733, 757],
  [733, 759],
  [735, 757],
  [735, 759],
  [737, 757],
  [737, 759],
  [739, 757],
  [739, 759],
  [741, 757],
  [741, 759],
  [743, 757],
  [743, 759],
  [745, 757],
  [745, 759],
  [747, 757],
  [747, 759],
  [749, 757],
  [749, 759],
  [751, 757]
]

def rowsAtPart55 : Array (List ℕ) := #[
  [751, 759],
  [753, 757],
  [753, 759],
  [761, 771],
  [761, 775],
  [761, 805],
  [761, 807],
  [761, 809],
  [761, 811],
  [761, 813],
  [761, 815],
  [761, 817],
  [761, 819],
  [761, 821],
  [761, 823],
  [761, 825],
  [761, 827],
  [761, 829],
  [761, 831],
  [761, 833]
]

def rowsAtPart56 : Array (List ℕ) := #[
  [761, 835],
  [767, 771],
  [767, 775],
  [767, 785],
  [767, 793],
  [767, 795],
  [767, 805],
  [767, 807],
  [767, 809],
  [767, 811],
  [767, 813],
  [767, 815],
  [767, 817],
  [767, 819],
  [767, 821],
  [767, 823],
  [767, 825],
  [767, 827],
  [767, 829],
  [767, 831]
]

def rowsAtPart57 : Array (List ℕ) := #[
  [767, 833],
  [767, 835],
  [769, 785],
  [769, 787],
  [769, 789],
  [769, 793],
  [769, 801],
  [769, 803],
  [769, 805],
  [769, 807],
  [769, 809],
  [769, 811],
  [769, 813],
  [769, 815],
  [769, 817],
  [769, 819],
  [769, 821],
  [769, 823],
  [769, 825],
  [769, 827]
]

def rowsAtPart58 : Array (List ℕ) := #[
  [769, 829],
  [769, 831],
  [769, 833],
  [769, 835],
  [771, 785],
  [771, 787],
  [771, 789],
  [771, 791],
  [771, 793],
  [771, 795],
  [771, 797],
  [771, 799],
  [771, 801],
  [771, 803],
  [771, 807],
  [771, 809],
  [771, 811],
  [771, 813],
  [771, 815],
  [771, 817]
]

def rowsAtPart59 : Array (List ℕ) := #[
  [771, 819],
  [771, 821],
  [771, 823],
  [771, 825],
  [771, 827],
  [771, 829],
  [771, 831],
  [771, 833],
  [771, 835],
  [773, 785],
  [773, 787],
  [773, 789],
  [773, 793],
  [773, 795],
  [773, 801],
  [773, 803],
  [773, 805],
  [773, 807],
  [773, 809],
  [773, 811]
]

def rowsAtPart60 : Array (List ℕ) := #[
  [773, 813],
  [773, 815],
  [773, 817],
  [773, 819],
  [773, 821],
  [773, 823],
  [773, 825],
  [773, 827],
  [773, 829],
  [773, 831],
  [773, 833],
  [773, 835],
  [775, 785],
  [775, 787],
  [775, 789],
  [775, 791],
  [775, 793],
  [775, 795],
  [775, 797],
  [775, 799]
]

def rowsAtPart61 : Array (List ℕ) := #[
  [775, 807],
  [775, 809],
  [775, 811],
  [775, 813],
  [775, 815],
  [775, 817],
  [775, 819],
  [775, 821],
  [775, 823],
  [775, 825],
  [775, 827],
  [775, 829],
  [775, 831],
  [775, 833],
  [775, 835],
  [777, 785],
  [777, 787],
  [777, 789],
  [777, 793],
  [777, 801]
]

def rowsAtPart62 : Array (List ℕ) := #[
  [777, 803],
  [777, 805],
  [777, 807],
  [777, 809],
  [777, 811],
  [777, 813],
  [777, 815],
  [777, 817],
  [777, 819],
  [777, 821],
  [777, 823],
  [777, 825],
  [777, 827],
  [777, 829],
  [777, 831],
  [777, 833],
  [777, 835],
  [779, 785],
  [779, 787],
  [779, 789]
]

def rowsAtPart63 : Array (List ℕ) := #[
  [779, 793],
  [779, 801],
  [779, 803],
  [779, 805],
  [779, 807],
  [779, 809],
  [779, 811],
  [779, 813],
  [779, 815],
  [779, 817],
  [779, 819],
  [779, 821],
  [779, 823],
  [779, 825],
  [779, 827],
  [779, 829],
  [779, 831],
  [779, 833],
  [779, 835],
  [785, 787]
]

def rowsAtPart64 : Array (List ℕ) := #[
  [785, 789],
  [785, 791],
  [785, 793],
  [785, 795],
  [785, 797],
  [785, 799],
  [785, 801],
  [785, 803],
  [785, 805],
  [785, 807],
  [785, 809],
  [785, 811],
  [785, 813],
  [785, 815],
  [785, 817],
  [785, 819],
  [785, 821],
  [785, 823],
  [785, 825],
  [785, 827]
]

def rowsAtPart65 : Array (List ℕ) := #[
  [785, 829],
  [785, 831],
  [785, 833],
  [785, 835],
  [787, 795],
  [787, 805],
  [787, 807],
  [787, 809],
  [787, 811],
  [787, 813],
  [787, 815],
  [787, 817],
  [787, 819],
  [787, 821],
  [787, 823],
  [787, 825],
  [787, 827],
  [787, 829],
  [787, 831],
  [787, 833]
]

def rowsAtPart66 : Array (List ℕ) := #[
  [787, 835],
  [789, 795],
  [789, 805],
  [789, 807],
  [789, 809],
  [789, 811],
  [789, 813],
  [789, 815],
  [789, 817],
  [789, 819],
  [789, 821],
  [789, 823],
  [789, 825],
  [789, 827],
  [789, 829],
  [789, 831],
  [789, 833],
  [789, 835],
  [791, 805],
  [791, 807]
]

def rowsAtPart67 : Array (List ℕ) := #[
  [791, 809],
  [791, 811],
  [791, 813],
  [791, 815],
  [791, 817],
  [791, 819],
  [791, 821],
  [791, 823],
  [791, 825],
  [791, 827],
  [791, 829],
  [791, 831],
  [791, 833],
  [791, 835],
  [793, 805],
  [793, 807],
  [793, 809],
  [793, 811],
  [793, 813],
  [793, 815]
]

def rowsAtPart68 : Array (List ℕ) := #[
  [793, 817],
  [793, 819],
  [793, 821],
  [793, 823],
  [793, 825],
  [793, 827],
  [793, 829],
  [793, 831],
  [793, 833],
  [793, 835],
  [795, 801],
  [795, 803],
  [795, 805],
  [795, 807],
  [795, 809],
  [795, 811],
  [795, 813],
  [795, 815],
  [795, 817],
  [795, 819]
]

def rowsAtPart69 : Array (List ℕ) := #[
  [795, 821],
  [795, 823],
  [795, 825],
  [795, 827],
  [795, 829],
  [795, 831],
  [795, 833],
  [795, 835],
  [797, 805],
  [797, 807],
  [797, 809],
  [797, 811],
  [797, 813],
  [797, 815],
  [797, 817],
  [797, 819],
  [797, 821],
  [797, 823],
  [797, 825],
  [797, 827]
]

def rowsAtPart70 : Array (List ℕ) := #[
  [797, 829],
  [797, 831],
  [797, 833],
  [797, 835],
  [799, 805],
  [799, 807],
  [799, 809],
  [799, 811],
  [799, 813],
  [799, 815],
  [799, 817],
  [799, 819],
  [799, 821],
  [799, 823],
  [799, 825],
  [799, 827],
  [799, 829],
  [799, 831],
  [799, 833],
  [799, 835]
]

def rowsAtPart71 : Array (List ℕ) := #[
  [801, 807],
  [801, 809],
  [801, 811],
  [801, 813],
  [801, 815],
  [801, 817],
  [801, 819],
  [801, 821],
  [801, 823],
  [801, 825],
  [801, 827],
  [801, 829],
  [801, 831],
  [801, 833],
  [801, 835],
  [803, 807],
  [803, 809],
  [803, 811],
  [803, 813],
  [803, 815]
]

def rowsAtPart72 : Array (List ℕ) := #[
  [803, 817],
  [803, 819],
  [803, 821],
  [803, 823],
  [803, 825],
  [803, 827],
  [803, 829],
  [803, 831],
  [803, 833],
  [803, 835],
  [805, 807],
  [805, 809],
  [805, 811],
  [805, 813],
  [805, 815],
  [805, 817],
  [805, 819],
  [805, 821],
  [805, 823],
  [805, 825]
]

def rowsAtPart73 : Array (List ℕ) := #[
  [805, 827],
  [805, 829],
  [805, 831],
  [805, 833],
  [805, 835],
  [807, 835],
  [809, 835],
  [811, 835],
  [839, 841],
  [839, 843],
  [839, 845],
  [839, 853],
  [839, 855],
  [839, 863],
  [839, 865],
  [839, 867],
  [839, 869],
  [839, 871],
  [839, 873],
  [839, 875]
]

def rowsAtPart74 : Array (List ℕ) := #[
  [839, 877],
  [839, 879],
  [839, 881],
  [839, 883],
  [841, 857],
  [841, 875],
  [841, 879],
  [841, 911],
  [843, 857],
  [843, 863],
  [843, 871],
  [843, 873],
  [843, 875],
  [843, 877],
  [843, 879],
  [843, 911],
  [845, 857],
  [845, 863],
  [845, 875],
  [845, 879]
]

def rowsAtPart75 : Array (List ℕ) := #[
  [845, 911],
  [847, 863],
  [847, 875],
  [847, 879],
  [847, 911],
  [849, 863],
  [849, 875],
  [849, 879],
  [849, 911],
  [851, 863],
  [851, 911],
  [853, 857],
  [853, 863],
  [853, 875],
  [853, 879],
  [853, 911],
  [855, 857],
  [855, 863],
  [855, 911],
  [857, 863]
]

def rowsAtPart76 : Array (List ℕ) := #[
  [857, 865],
  [857, 867],
  [857, 869],
  [857, 871],
  [857, 873],
  [857, 875],
  [857, 877],
  [857, 879],
  [857, 881],
  [857, 883],
  [863, 865],
  [863, 867],
  [863, 869],
  [863, 871],
  [863, 873],
  [863, 875],
  [863, 877],
  [863, 879],
  [863, 881],
  [863, 891]
]

def rowsAtPart77 : Array (List ℕ) := #[
  [863, 911],
  [865, 871],
  [865, 873],
  [865, 875],
  [865, 877],
  [865, 879],
  [865, 911],
  [867, 871],
  [867, 873],
  [867, 875],
  [867, 877],
  [867, 879],
  [867, 911],
  [869, 871],
  [869, 873],
  [869, 875],
  [869, 877],
  [869, 879],
  [869, 911],
  [871, 879]
]

def rowsAtPart78 : Array (List ℕ) := #[
  [871, 881],
  [871, 891],
  [871, 911],
  [873, 879],
  [873, 881],
  [873, 891],
  [873, 911],
  [875, 879],
  [875, 883],
  [875, 887],
  [875, 911],
  [877, 911],
  [879, 883],
  [879, 887],
  [879, 911],
  [881, 911],
  [887, 911],
  [913, 935],
  [913, 953],
  [913, 955]
]

def rowsAtPart79 : Array (List ℕ) := #[
  [913, 957],
  [913, 959],
  [913, 961],
  [913, 963],
  [913, 965],
  [913, 967],
  [913, 969],
  [913, 971],
  [913, 973],
  [913, 975],
  [913, 977],
  [913, 979],
  [913, 981],
  [913, 983],
  [913, 985],
  [913, 987],
  [915, 921],
  [915, 923],
  [915, 925],
  [915, 927]
]

def rowsAtPart80 : Array (List ℕ) := #[
  [915, 929],
  [915, 931],
  [915, 935],
  [915, 951],
  [915, 953],
  [915, 955],
  [915, 957],
  [915, 961],
  [915, 963],
  [915, 965],
  [915, 967],
  [915, 969],
  [915, 971],
  [915, 973],
  [915, 975],
  [915, 977],
  [915, 979],
  [915, 981],
  [915, 983],
  [915, 985]
]

def rowsAtPart81 : Array (List ℕ) := #[
  [919, 935],
  [919, 941],
  [919, 953],
  [919, 955],
  [919, 957],
  [919, 959],
  [919, 961],
  [919, 963],
  [919, 965],
  [919, 967],
  [919, 969],
  [919, 971],
  [919, 973],
  [919, 975],
  [919, 977],
  [919, 979],
  [919, 981],
  [919, 983],
  [919, 985],
  [919, 987]
]

def rowsAtPart82 : Array (List ℕ) := #[
  [921, 941],
  [921, 959],
  [921, 987],
  [923, 941],
  [923, 959],
  [923, 987],
  [925, 941],
  [925, 959],
  [925, 987],
  [927, 941],
  [927, 959],
  [927, 987],
  [929, 941],
  [929, 959],
  [929, 987],
  [931, 941],
  [931, 959],
  [931, 987],
  [935, 941],
  [935, 943]
]

def rowsAtPart83 : Array (List ℕ) := #[
  [935, 945],
  [935, 947],
  [935, 949],
  [941, 943],
  [941, 945],
  [941, 947],
  [941, 949],
  [941, 951],
  [941, 953],
  [941, 955],
  [941, 957],
  [941, 959],
  [941, 961],
  [941, 963],
  [941, 965],
  [941, 967],
  [941, 969],
  [941, 971],
  [941, 973],
  [941, 975]
]

def rowsAtPart84 : Array (List ℕ) := #[
  [941, 977],
  [941, 979],
  [941, 981],
  [941, 983],
  [941, 985],
  [941, 987],
  [943, 953],
  [943, 955],
  [943, 957],
  [943, 959],
  [943, 961],
  [943, 963],
  [943, 965],
  [943, 967],
  [943, 969],
  [943, 971],
  [943, 973],
  [943, 975],
  [943, 977],
  [943, 979]
]

def rowsAtPart85 : Array (List ℕ) := #[
  [943, 981],
  [943, 983],
  [943, 985],
  [943, 987],
  [945, 953],
  [945, 955],
  [945, 957],
  [945, 959],
  [945, 961],
  [945, 963],
  [945, 965],
  [945, 967],
  [945, 969],
  [945, 971],
  [945, 973],
  [945, 975],
  [945, 977],
  [945, 979],
  [945, 981],
  [945, 983]
]

def rowsAtPart86 : Array (List ℕ) := #[
  [945, 985],
  [945, 987],
  [947, 953],
  [947, 955],
  [947, 957],
  [947, 959],
  [947, 961],
  [947, 963],
  [947, 965],
  [947, 967],
  [947, 969],
  [947, 971],
  [947, 973],
  [947, 975],
  [947, 977],
  [947, 979],
  [947, 981],
  [947, 983],
  [947, 985],
  [947, 987]
]

def rowsAtPart87 : Array (List ℕ) := #[
  [949, 953],
  [949, 955],
  [949, 957],
  [949, 959],
  [949, 961],
  [949, 963],
  [949, 965],
  [949, 967],
  [949, 969],
  [949, 971],
  [949, 973],
  [949, 975],
  [949, 977],
  [949, 979],
  [949, 981],
  [949, 983],
  [949, 985],
  [949, 987],
  [951, 959],
  [951, 987]
]

def rowsAtPart88 : Array (List ℕ) := #[
  [953, 959],
  [953, 987],
  [955, 959],
  [955, 987],
  [957, 959],
  [957, 987],
  [959, 963],
  [963, 987],
  [991, 993],
  [991, 995],
  [991, 997],
  [991, 1005],
  [991, 1007],
  [991, 1019],
  [991, 1021],
  [991, 1023],
  [991, 1025],
  [991, 1027],
  [991, 1029],
  [991, 1031]
]

def rowsAtPart89 : Array (List ℕ) := #[
  [991, 1033],
  [991, 1035],
  [991, 1063],
  [993, 999],
  [993, 1001],
  [993, 1003],
  [993, 1009],
  [993, 1013],
  [995, 1009],
  [995, 1013],
  [995, 1019],
  [995, 1031],
  [995, 1033],
  [995, 1043],
  [995, 1063],
  [997, 1009],
  [997, 1013],
  [997, 1019],
  [997, 1021],
  [997, 1023]
]

def rowsAtPart90 : Array (List ℕ) := #[
  [997, 1029],
  [997, 1031],
  [999, 1019],
  [999, 1021],
  [999, 1023],
  [999, 1029],
  [999, 1031],
  [999, 1033],
  [999, 1035],
  [1001, 1019],
  [1001, 1021],
  [1001, 1023],
  [1001, 1029],
  [1001, 1031],
  [1001, 1033],
  [1001, 1035],
  [1003, 1019],
  [1003, 1021],
  [1003, 1023],
  [1003, 1029]
]

def rowsAtPart91 : Array (List ℕ) := #[
  [1003, 1031],
  [1003, 1033],
  [1003, 1035],
  [1005, 1009],
  [1005, 1013],
  [1005, 1019],
  [1005, 1021],
  [1005, 1023],
  [1005, 1029],
  [1005, 1031],
  [1007, 1009],
  [1007, 1013],
  [1007, 1019],
  [1007, 1021],
  [1007, 1023],
  [1007, 1029],
  [1007, 1031],
  [1009, 1019],
  [1009, 1021],
  [1009, 1023]
]

def rowsAtPart92 : Array (List ℕ) := #[
  [1009, 1025],
  [1009, 1027],
  [1009, 1029],
  [1009, 1031],
  [1009, 1033],
  [1009, 1035],
  [1009, 1063],
  [1013, 1019],
  [1013, 1021],
  [1013, 1023],
  [1013, 1025],
  [1013, 1027],
  [1013, 1029],
  [1013, 1031],
  [1013, 1033],
  [1013, 1035],
  [1013, 1063],
  [1019, 1021],
  [1019, 1023],
  [1019, 1025]
]

def rowsAtPart93 : Array (List ℕ) := #[
  [1019, 1027],
  [1019, 1029],
  [1019, 1031],
  [1019, 1033],
  [1019, 1043],
  [1019, 1063],
  [1021, 1063],
  [1023, 1063],
  [1025, 1031],
  [1025, 1033],
  [1025, 1043],
  [1025, 1063],
  [1027, 1031],
  [1027, 1033],
  [1027, 1043],
  [1027, 1063],
  [1029, 1063],
  [1031, 1063],
  [1065, 1087],
  [1065, 1091]
]

def rowsAtPart94 : Array (List ℕ) := #[
  [1065, 1105],
  [1065, 1107],
  [1065, 1109],
  [1065, 1111],
  [1065, 1113],
  [1065, 1115],
  [1065, 1117],
  [1065, 1119],
  [1065, 1121],
  [1065, 1123],
  [1065, 1125],
  [1065, 1127],
  [1065, 1129],
  [1065, 1131],
  [1065, 1133],
  [1065, 1135],
  [1065, 1137],
  [1065, 1139],
  [1067, 1087],
  [1067, 1091]
]

def rowsAtPart95 : Array (List ℕ) := #[
  [1067, 1109],
  [1067, 1111],
  [1067, 1113],
  [1067, 1115],
  [1067, 1117],
  [1067, 1121],
  [1067, 1123],
  [1067, 1125],
  [1067, 1127],
  [1067, 1129],
  [1067, 1131],
  [1067, 1133],
  [1067, 1135],
  [1067, 1137],
  [1071, 1097],
  [1071, 1105],
  [1071, 1107],
  [1071, 1109],
  [1071, 1119],
  [1071, 1139]
]

def rowsAtPart96 : Array (List ℕ) := #[
  [1073, 1097],
  [1073, 1105],
  [1073, 1107],
  [1073, 1109],
  [1073, 1119],
  [1073, 1139],
  [1075, 1097],
  [1075, 1105],
  [1075, 1107],
  [1075, 1109],
  [1075, 1119],
  [1075, 1139],
  [1077, 1097],
  [1077, 1105],
  [1077, 1107],
  [1077, 1109],
  [1077, 1119],
  [1077, 1139],
  [1079, 1097],
  [1079, 1105]
]

def rowsAtPart97 : Array (List ℕ) := #[
  [1079, 1107],
  [1079, 1109],
  [1079, 1119],
  [1079, 1139],
  [1081, 1097],
  [1081, 1105],
  [1081, 1107],
  [1081, 1109],
  [1081, 1119],
  [1081, 1139],
  [1083, 1097],
  [1083, 1105],
  [1083, 1107],
  [1083, 1109],
  [1083, 1119],
  [1083, 1139],
  [1085, 1087],
  [1085, 1091],
  [1085, 1109],
  [1085, 1111]
]

def rowsAtPart98 : Array (List ℕ) := #[
  [1085, 1113],
  [1085, 1115],
  [1085, 1117],
  [1085, 1121],
  [1085, 1123],
  [1085, 1125],
  [1085, 1127],
  [1085, 1129],
  [1085, 1131],
  [1085, 1133],
  [1085, 1135],
  [1085, 1137],
  [1087, 1097],
  [1087, 1099],
  [1087, 1101],
  [1087, 1103],
  [1091, 1097],
  [1091, 1099],
  [1091, 1101],
  [1091, 1103]
]

def rowsAtPart99 : Array (List ℕ) := #[
  [1097, 1099],
  [1097, 1101],
  [1097, 1103],
  [1097, 1105],
  [1097, 1109],
  [1097, 1111],
  [1097, 1113],
  [1097, 1115],
  [1097, 1117],
  [1097, 1119],
  [1097, 1121],
  [1097, 1123],
  [1097, 1125],
  [1097, 1127],
  [1097, 1129],
  [1097, 1131],
  [1097, 1133],
  [1097, 1135],
  [1097, 1137],
  [1097, 1139]
]

def rowsAtPart100 : Array (List ℕ) := #[
  [1099, 1105],
  [1099, 1107],
  [1099, 1109],
  [1099, 1111],
  [1099, 1113],
  [1099, 1115],
  [1099, 1117],
  [1099, 1119],
  [1099, 1121],
  [1099, 1123],
  [1099, 1125],
  [1099, 1127],
  [1099, 1129],
  [1099, 1131],
  [1099, 1133],
  [1099, 1135],
  [1099, 1137],
  [1099, 1139],
  [1101, 1105],
  [1101, 1107]
]

def rowsAtPart101 : Array (List ℕ) := #[
  [1101, 1109],
  [1101, 1111],
  [1101, 1113],
  [1101, 1115],
  [1101, 1117],
  [1101, 1119],
  [1101, 1121],
  [1101, 1123],
  [1101, 1125],
  [1101, 1127],
  [1101, 1129],
  [1101, 1131],
  [1101, 1133],
  [1101, 1135],
  [1101, 1137],
  [1101, 1139],
  [1103, 1105],
  [1103, 1107],
  [1103, 1109],
  [1103, 1111]
]

def rowsAtPart102 : Array (List ℕ) := #[
  [1103, 1113],
  [1103, 1115],
  [1103, 1117],
  [1103, 1119],
  [1103, 1121],
  [1103, 1123],
  [1103, 1125],
  [1103, 1127],
  [1103, 1129],
  [1103, 1131],
  [1103, 1133],
  [1103, 1135],
  [1103, 1137],
  [1103, 1139],
  [1105, 1139],
  [1107, 1139],
  [1109, 1139],
  [1111, 1139],
  [1113, 1139],
  [1115, 1139]
]

def rowsAtPart103 : Array (List ℕ) := #[
  [1143, 1145],
  [1143, 1147],
  [1143, 1149],
  [1143, 1153],
  [1143, 1155],
  [1143, 1157],
  [1143, 1159],
  [1143, 1175],
  [1143, 1177],
  [1143, 1179],
  [1143, 1181],
  [1143, 1187],
  [1145, 1151],
  [1145, 1161],
  [1145, 1165],
  [1145, 1169],
  [1145, 1183],
  [1145, 1185],
  [1145, 1195],
  [1145, 1215]
]

def rowsAtPart104 : Array (List ℕ) := #[
  [1147, 1151],
  [1147, 1161],
  [1147, 1165],
  [1147, 1169],
  [1147, 1175],
  [1147, 1177],
  [1147, 1179],
  [1147, 1181],
  [1147, 1183],
  [1147, 1215],
  [1149, 1151],
  [1149, 1161],
  [1149, 1165],
  [1149, 1169],
  [1149, 1175],
  [1149, 1177],
  [1149, 1179],
  [1149, 1181],
  [1149, 1183],
  [1149, 1215]
]

def rowsAtPart105 : Array (List ℕ) := #[
  [1151, 1153],
  [1151, 1155],
  [1151, 1157],
  [1151, 1159],
  [1151, 1175],
  [1151, 1177],
  [1151, 1179],
  [1151, 1181],
  [1151, 1183],
  [1151, 1185],
  [1151, 1187],
  [1151, 1215],
  [1153, 1161],
  [1153, 1165],
  [1153, 1169],
  [1153, 1175],
  [1153, 1177],
  [1153, 1179],
  [1153, 1181],
  [1153, 1183]
]

def rowsAtPart106 : Array (List ℕ) := #[
  [1153, 1215],
  [1155, 1161],
  [1155, 1165],
  [1155, 1169],
  [1155, 1175],
  [1155, 1177],
  [1155, 1179],
  [1155, 1181],
  [1155, 1183],
  [1155, 1215],
  [1157, 1161],
  [1157, 1165],
  [1157, 1169],
  [1157, 1175],
  [1157, 1177],
  [1157, 1179],
  [1157, 1181],
  [1157, 1183],
  [1157, 1215],
  [1159, 1161]
]

def rowsAtPart107 : Array (List ℕ) := #[
  [1159, 1165],
  [1159, 1169],
  [1159, 1175],
  [1159, 1177],
  [1159, 1179],
  [1159, 1181],
  [1159, 1183],
  [1159, 1215],
  [1161, 1175],
  [1161, 1177],
  [1161, 1179],
  [1161, 1181],
  [1161, 1187],
  [1165, 1175],
  [1165, 1177],
  [1165, 1179],
  [1165, 1181],
  [1165, 1187],
  [1169, 1175],
  [1169, 1177]
]

def rowsAtPart108 : Array (List ℕ) := #[
  [1169, 1179],
  [1169, 1181],
  [1169, 1187],
  [1175, 1177],
  [1175, 1179],
  [1175, 1181],
  [1175, 1183],
  [1175, 1185],
  [1175, 1195],
  [1175, 1215],
  [1177, 1183],
  [1177, 1185],
  [1177, 1195],
  [1177, 1215],
  [1179, 1183],
  [1179, 1185],
  [1179, 1195],
  [1179, 1215],
  [1181, 1183],
  [1181, 1185]
]

def rowsAtPart109 : Array (List ℕ) := #[
  [1181, 1195],
  [1181, 1215],
  [1183, 1187],
  [1183, 1189],
  [1183, 1191],
  [1185, 1187],
  [1185, 1189],
  [1185, 1191],
  [1187, 1195],
  [1187, 1215],
  [1189, 1215],
  [1191, 1215],
  [1217, 1239],
  [1217, 1243],
  [1217, 1247],
  [1217, 1263],
  [1217, 1265],
  [1217, 1267],
  [1217, 1269],
  [1217, 1271]
]

def rowsAtPart110 : Array (List ℕ) := #[
  [1217, 1273],
  [1217, 1275],
  [1217, 1277],
  [1217, 1279],
  [1217, 1281],
  [1217, 1283],
  [1217, 1285],
  [1217, 1287],
  [1217, 1289],
  [1217, 1291],
  [1223, 1239],
  [1223, 1243],
  [1223, 1247],
  [1223, 1263],
  [1223, 1265],
  [1223, 1267],
  [1223, 1269],
  [1223, 1271],
  [1223, 1273],
  [1223, 1275]
]

def rowsAtPart111 : Array (List ℕ) := #[
  [1223, 1277],
  [1223, 1279],
  [1223, 1281],
  [1223, 1283],
  [1223, 1285],
  [1223, 1287],
  [1223, 1289],
  [1223, 1291],
  [1225, 1239],
  [1225, 1243],
  [1225, 1247],
  [1225, 1253],
  [1225, 1255],
  [1225, 1257],
  [1225, 1263],
  [1225, 1265],
  [1225, 1267],
  [1225, 1269],
  [1225, 1273],
  [1225, 1275]
]

def rowsAtPart112 : Array (List ℕ) := #[
  [1225, 1277],
  [1225, 1279],
  [1225, 1281],
  [1225, 1283],
  [1225, 1285],
  [1225, 1287],
  [1225, 1289],
  [1225, 1291],
  [1227, 1239],
  [1227, 1243],
  [1227, 1247],
  [1227, 1253],
  [1227, 1255],
  [1227, 1257],
  [1227, 1263],
  [1227, 1265],
  [1227, 1267],
  [1227, 1269],
  [1227, 1273],
  [1227, 1275]
]

def rowsAtPart113 : Array (List ℕ) := #[
  [1227, 1277],
  [1227, 1279],
  [1227, 1281],
  [1227, 1283],
  [1227, 1285],
  [1227, 1287],
  [1227, 1289],
  [1227, 1291],
  [1229, 1239],
  [1229, 1243],
  [1229, 1247],
  [1229, 1253],
  [1229, 1255],
  [1229, 1257],
  [1229, 1263],
  [1229, 1265],
  [1229, 1267],
  [1229, 1269],
  [1229, 1273],
  [1229, 1275]
]

def rowsAtPart114 : Array (List ℕ) := #[
  [1229, 1277],
  [1229, 1279],
  [1229, 1281],
  [1229, 1283],
  [1229, 1285],
  [1229, 1287],
  [1229, 1289],
  [1229, 1291],
  [1231, 1239],
  [1231, 1243],
  [1231, 1247],
  [1231, 1253],
  [1231, 1255],
  [1231, 1257],
  [1231, 1263],
  [1231, 1265],
  [1231, 1267],
  [1231, 1269],
  [1231, 1273],
  [1231, 1275]
]

def rowsAtPart115 : Array (List ℕ) := #[
  [1231, 1277],
  [1231, 1279],
  [1231, 1281],
  [1231, 1283],
  [1231, 1285],
  [1231, 1287],
  [1231, 1289],
  [1231, 1291],
  [1233, 1239],
  [1233, 1243],
  [1233, 1247],
  [1233, 1253],
  [1233, 1255],
  [1233, 1257],
  [1233, 1263],
  [1233, 1265],
  [1233, 1267],
  [1233, 1269],
  [1233, 1273],
  [1233, 1275]
]

def rowsAtPart116 : Array (List ℕ) := #[
  [1233, 1277],
  [1233, 1279],
  [1233, 1281],
  [1233, 1283],
  [1233, 1285],
  [1233, 1287],
  [1233, 1289],
  [1233, 1291],
  [1235, 1239],
  [1235, 1243],
  [1235, 1247],
  [1235, 1253],
  [1235, 1255],
  [1235, 1257],
  [1235, 1263],
  [1235, 1265],
  [1235, 1267],
  [1235, 1269],
  [1235, 1273],
  [1235, 1275]
]

def rowsAtPart117 : Array (List ℕ) := #[
  [1235, 1277],
  [1235, 1279],
  [1235, 1281],
  [1235, 1283],
  [1235, 1285],
  [1235, 1287],
  [1235, 1289],
  [1235, 1291],
  [1239, 1253],
  [1239, 1255],
  [1239, 1257],
  [1239, 1259],
  [1239, 1261],
  [1243, 1253],
  [1243, 1255],
  [1243, 1257],
  [1243, 1259],
  [1243, 1261],
  [1247, 1253],
  [1247, 1255]
]

def rowsAtPart118 : Array (List ℕ) := #[
  [1247, 1257],
  [1247, 1259],
  [1247, 1261],
  [1253, 1261],
  [1253, 1263],
  [1253, 1265],
  [1253, 1267],
  [1253, 1269],
  [1253, 1271],
  [1253, 1273],
  [1253, 1275],
  [1253, 1277],
  [1253, 1279],
  [1253, 1281],
  [1253, 1283],
  [1253, 1285],
  [1253, 1287],
  [1253, 1289],
  [1253, 1291],
  [1255, 1261]
]

def rowsAtPart119 : Array (List ℕ) := #[
  [1255, 1263],
  [1255, 1265],
  [1255, 1267],
  [1255, 1269],
  [1255, 1271],
  [1255, 1273],
  [1255, 1275],
  [1255, 1277],
  [1255, 1279],
  [1255, 1281],
  [1255, 1283],
  [1255, 1285],
  [1255, 1287],
  [1255, 1289],
  [1255, 1291],
  [1257, 1261],
  [1257, 1263],
  [1257, 1265],
  [1257, 1267],
  [1257, 1269]
]

def rowsAtPart120 : Array (List ℕ) := #[
  [1257, 1271],
  [1257, 1273],
  [1257, 1275],
  [1257, 1277],
  [1257, 1279],
  [1257, 1281],
  [1257, 1283],
  [1257, 1285],
  [1257, 1287],
  [1257, 1289],
  [1257, 1291],
  [1259, 1263],
  [1259, 1265],
  [1259, 1267],
  [1259, 1269],
  [1259, 1271],
  [1259, 1273],
  [1259, 1275],
  [1259, 1277],
  [1259, 1279]
]

def rowsAtPart121 : Array (List ℕ) := #[
  [1259, 1281],
  [1259, 1283],
  [1259, 1285],
  [1259, 1287],
  [1259, 1289],
  [1259, 1291],
  [1261, 1263],
  [1261, 1265],
  [1261, 1267],
  [1261, 1269],
  [1261, 1273],
  [1261, 1275],
  [1261, 1277],
  [1261, 1279],
  [1261, 1281],
  [1261, 1283],
  [1261, 1285],
  [1261, 1287],
  [1261, 1289],
  [1261, 1291]
]

def rowsAtPart122 : Array (List ℕ) := #[
  [1263, 1267],
  [1263, 1291],
  [1295, 1297],
  [1295, 1301],
  [1295, 1305],
  [1295, 1311],
  [1295, 1337],
  [1297, 1299],
  [1297, 1301],
  [1297, 1303],
  [1297, 1305],
  [1297, 1307],
  [1297, 1309],
  [1297, 1311],
  [1297, 1313],
  [1297, 1317],
  [1297, 1321],
  [1297, 1323],
  [1297, 1325],
  [1297, 1331]
]

def rowsAtPart123 : Array (List ℕ) := #[
  [1297, 1333],
  [1297, 1335],
  [1297, 1367],
  [1299, 1301],
  [1299, 1303],
  [1299, 1305],
  [1299, 1307],
  [1299, 1309],
  [1299, 1311],
  [1299, 1331],
  [1299, 1333],
  [1299, 1335],
  [1299, 1337],
  [1299, 1339],
  [1299, 1341],
  [1299, 1343],
  [1299, 1359],
  [1299, 1361],
  [1299, 1363],
  [1299, 1367]
]

def rowsAtPart124 : Array (List ℕ) := #[
  [1301, 1331],
  [1301, 1333],
  [1301, 1335],
  [1301, 1337],
  [1301, 1339],
  [1301, 1367],
  [1303, 1313],
  [1303, 1317],
  [1303, 1321],
  [1303, 1339],
  [1305, 1331],
  [1305, 1333],
  [1305, 1335],
  [1305, 1337],
  [1305, 1339],
  [1307, 1337],
  [1307, 1339],
  [1307, 1341],
  [1307, 1343],
  [1307, 1359]
]

def rowsAtPart125 : Array (List ℕ) := #[
  [1307, 1361],
  [1307, 1363],
  [1309, 1331],
  [1309, 1333],
  [1309, 1335],
  [1309, 1337],
  [1309, 1339],
  [1309, 1341],
  [1309, 1343],
  [1309, 1359],
  [1309, 1361],
  [1309, 1363],
  [1309, 1367],
  [1311, 1331],
  [1311, 1333],
  [1311, 1335],
  [1311, 1337],
  [1311, 1339],
  [1311, 1367],
  [1313, 1337]
]

def rowsAtPart126 : Array (List ℕ) := #[
  [1317, 1337],
  [1321, 1337],
  [1323, 1337],
  [1331, 1339],
  [1331, 1343],
  [1331, 1367],
  [1333, 1339],
  [1333, 1343],
  [1333, 1367],
  [1335, 1339],
  [1335, 1343],
  [1335, 1367],
  [1337, 1339],
  [1337, 1343],
  [1337, 1367],
  [1339, 1367],
  [1341, 1367],
  [1343, 1367],
  [1359, 1367],
  [1361, 1367]
]

def rowsAtPart127 : Array (List ℕ) := #[
  [1363, 1367],
  [1675, 1679],
  [1675, 1681],
  [1675, 1727],
  [1675, 1729],
  [1675, 1731],
  [1675, 1733],
  [1675, 1735],
  [1675, 1737],
  [1675, 1739],
  [1679, 1719],
  [1679, 1727],
  [1679, 1747],
  [1681, 1699],
  [1681, 1701],
  [1681, 1703],
  [1681, 1705],
  [1681, 1707],
  [1681, 1709],
  [1681, 1719]
]

def rowsAtPart128 : Array (List ℕ) := #[
  [1681, 1727],
  [1681, 1747],
  [1683, 1727],
  [1683, 1747],
  [1685, 1727],
  [1685, 1747],
  [1687, 1727],
  [1687, 1747],
  [1689, 1727],
  [1689, 1747],
  [1691, 1727],
  [1691, 1747],
  [1693, 1727],
  [1695, 1727],
  [1697, 1727],
  [1699, 1727],
  [1699, 1729],
  [1699, 1731],
  [1699, 1733],
  [1699, 1735]
]

def rowsAtPart129 : Array (List ℕ) := #[
  [1699, 1737],
  [1699, 1739],
  [1701, 1727],
  [1701, 1729],
  [1701, 1731],
  [1701, 1733],
  [1701, 1735],
  [1701, 1737],
  [1701, 1739],
  [1703, 1727],
  [1703, 1729],
  [1703, 1731],
  [1703, 1733],
  [1703, 1735],
  [1703, 1737],
  [1703, 1739],
  [1705, 1727],
  [1705, 1729],
  [1705, 1731],
  [1705, 1733]
]

def rowsAtPart130 : Array (List ℕ) := #[
  [1705, 1735],
  [1705, 1737],
  [1705, 1739],
  [1707, 1727],
  [1707, 1729],
  [1707, 1731],
  [1707, 1733],
  [1707, 1735],
  [1707, 1737],
  [1707, 1739],
  [1709, 1727],
  [1709, 1729],
  [1709, 1731],
  [1709, 1733],
  [1709, 1735],
  [1709, 1737],
  [1709, 1739],
  [1711, 1727],
  [1713, 1727],
  [1719, 1727]
]

def rowsAtPart131 : Array (List ℕ) := #[
  [1719, 1729],
  [1719, 1731],
  [1719, 1733],
  [1719, 1735],
  [1719, 1737],
  [1719, 1739],
  [1721, 1727],
  [1723, 1727],
  [1727, 1735],
  [1727, 1737],
  [1727, 1739],
  [1727, 1747],
  [1729, 1747],
  [1731, 1747],
  [1733, 1747],
  [1735, 1747],
  [1739, 1747],
  [1741, 1747],
  [1743, 1747],
  [1751, 1755]
]

def rowsAtPart132 : Array (List ℕ) := #[
  [1751, 1757],
  [1751, 1759],
  [1751, 1761],
  [1751, 1763],
  [1751, 1765],
  [1751, 1767],
  [1751, 1777],
  [1755, 1759],
  [1755, 1761],
  [1755, 1765],
  [1755, 1767],
  [1755, 1769],
  [1755, 1771],
  [1755, 1791],
  [1755, 1793],
  [1755, 1799],
  [1755, 1801],
  [1755, 1803],
  [1755, 1805],
  [1755, 1807]
]

def rowsAtPart133 : Array (List ℕ) := #[
  [1755, 1809],
  [1755, 1811],
  [1755, 1813],
  [1755, 1815],
  [1755, 1817],
  [1755, 1819],
  [1755, 1821],
  [1755, 1823],
  [1757, 1765],
  [1757, 1767],
  [1757, 1769],
  [1757, 1771],
  [1757, 1791],
  [1757, 1793],
  [1757, 1799],
  [1757, 1801],
  [1757, 1803],
  [1757, 1805],
  [1757, 1807],
  [1757, 1809]
]

def rowsAtPart134 : Array (List ℕ) := #[
  [1757, 1811],
  [1757, 1813],
  [1757, 1815],
  [1757, 1817],
  [1757, 1819],
  [1757, 1821],
  [1757, 1823],
  [1759, 1763],
  [1759, 1765],
  [1759, 1767],
  [1759, 1769],
  [1759, 1771],
  [1759, 1791],
  [1759, 1793],
  [1759, 1799],
  [1759, 1801],
  [1759, 1803],
  [1759, 1805],
  [1759, 1807],
  [1759, 1809]
]

def rowsAtPart135 : Array (List ℕ) := #[
  [1759, 1811],
  [1759, 1813],
  [1759, 1815],
  [1759, 1817],
  [1759, 1819],
  [1759, 1821],
  [1759, 1823],
  [1761, 1765],
  [1761, 1767],
  [1761, 1769],
  [1761, 1771],
  [1761, 1791],
  [1761, 1793],
  [1761, 1799],
  [1761, 1801],
  [1761, 1803],
  [1761, 1805],
  [1761, 1807],
  [1761, 1809],
  [1761, 1811]
]

def rowsAtPart136 : Array (List ℕ) := #[
  [1761, 1813],
  [1761, 1815],
  [1761, 1817],
  [1761, 1819],
  [1761, 1821],
  [1761, 1823],
  [1763, 1765],
  [1763, 1769],
  [1763, 1771],
  [1763, 1791],
  [1763, 1793],
  [1763, 1799],
  [1763, 1801],
  [1763, 1803],
  [1763, 1805],
  [1763, 1807],
  [1763, 1809],
  [1763, 1811],
  [1763, 1813],
  [1763, 1815]
]

def rowsAtPart137 : Array (List ℕ) := #[
  [1763, 1817],
  [1763, 1819],
  [1763, 1821],
  [1763, 1823],
  [1765, 1769],
  [1765, 1771],
  [1765, 1791],
  [1765, 1793],
  [1765, 1799],
  [1765, 1801],
  [1765, 1803],
  [1765, 1805],
  [1765, 1807],
  [1765, 1809],
  [1765, 1811],
  [1765, 1813],
  [1765, 1815],
  [1765, 1817],
  [1765, 1819],
  [1765, 1821]
]

def rowsAtPart138 : Array (List ℕ) := #[
  [1765, 1823],
  [1767, 1769],
  [1767, 1771],
  [1767, 1791],
  [1767, 1793],
  [1767, 1799],
  [1767, 1801],
  [1767, 1803],
  [1767, 1805],
  [1767, 1807],
  [1767, 1809],
  [1767, 1811],
  [1767, 1813],
  [1767, 1815],
  [1767, 1817],
  [1767, 1819],
  [1767, 1821],
  [1767, 1823],
  [1769, 1777],
  [1769, 1799]
]

def rowsAtPart139 : Array (List ℕ) := #[
  [1769, 1809],
  [1769, 1813],
  [1769, 1823],
  [1771, 1777],
  [1771, 1791],
  [1771, 1793],
  [1771, 1799],
  [1771, 1801],
  [1771, 1803],
  [1771, 1807],
  [1771, 1809],
  [1771, 1811],
  [1771, 1813],
  [1771, 1823],
  [1773, 1791],
  [1773, 1793],
  [1773, 1799],
  [1773, 1801],
  [1773, 1803],
  [1773, 1807]
]

def rowsAtPart140 : Array (List ℕ) := #[
  [1773, 1811],
  [1775, 1791],
  [1775, 1793],
  [1775, 1799],
  [1775, 1801],
  [1775, 1803],
  [1775, 1805],
  [1775, 1807],
  [1775, 1811],
  [1775, 1815],
  [1775, 1817],
  [1777, 1791],
  [1777, 1793],
  [1777, 1799],
  [1777, 1801],
  [1777, 1803],
  [1777, 1805],
  [1777, 1807],
  [1777, 1809],
  [1777, 1811]
]

def rowsAtPart141 : Array (List ℕ) := #[
  [1777, 1813],
  [1777, 1815],
  [1777, 1817],
  [1777, 1821],
  [1779, 1791],
  [1779, 1793],
  [1779, 1799],
  [1779, 1801],
  [1779, 1803],
  [1779, 1805],
  [1779, 1807],
  [1779, 1811],
  [1779, 1815],
  [1779, 1817],
  [1781, 1791],
  [1781, 1793],
  [1781, 1799],
  [1781, 1801],
  [1781, 1803],
  [1781, 1805]
]

def rowsAtPart142 : Array (List ℕ) := #[
  [1781, 1807],
  [1781, 1811],
  [1781, 1815],
  [1781, 1817],
  [1783, 1791],
  [1783, 1793],
  [1783, 1799],
  [1783, 1801],
  [1783, 1803],
  [1783, 1805],
  [1783, 1807],
  [1783, 1811],
  [1783, 1815],
  [1783, 1817],
  [1785, 1791],
  [1785, 1793],
  [1785, 1799],
  [1785, 1801],
  [1785, 1803],
  [1785, 1805]
]

def rowsAtPart143 : Array (List ℕ) := #[
  [1785, 1807],
  [1785, 1811],
  [1785, 1815],
  [1785, 1817],
  [1787, 1791],
  [1787, 1793],
  [1787, 1799],
  [1787, 1801],
  [1787, 1803],
  [1787, 1805],
  [1787, 1807],
  [1787, 1811],
  [1787, 1815],
  [1787, 1817],
  [1789, 1799],
  [1791, 1799],
  [1791, 1805],
  [1791, 1815],
  [1791, 1817],
  [1791, 1819]
]

def rowsAtPart144 : Array (List ℕ) := #[
  [1791, 1823],
  [1793, 1799],
  [1793, 1805],
  [1793, 1809],
  [1793, 1813],
  [1793, 1815],
  [1793, 1817],
  [1793, 1819],
  [1793, 1823],
  [1799, 1801],
  [1799, 1803],
  [1799, 1805],
  [1799, 1807],
  [1799, 1809],
  [1799, 1811],
  [1799, 1813],
  [1799, 1815],
  [1799, 1817],
  [1799, 1819],
  [1799, 1821]
]

def rowsAtPart145 : Array (List ℕ) := #[
  [1799, 1823],
  [1801, 1805],
  [1801, 1815],
  [1801, 1817],
  [1801, 1819],
  [1801, 1823],
  [1803, 1805],
  [1803, 1815],
  [1803, 1817],
  [1803, 1819],
  [1803, 1823],
  [1805, 1807],
  [1805, 1809],
  [1805, 1811],
  [1805, 1813],
  [1805, 1815],
  [1805, 1817],
  [1805, 1819],
  [1805, 1821],
  [1805, 1823]
]

def rowsAtPart146 : Array (List ℕ) := #[
  [1807, 1815],
  [1807, 1817],
  [1807, 1819],
  [1807, 1823],
  [1809, 1815],
  [1809, 1817],
  [1809, 1819],
  [1809, 1821],
  [1809, 1823],
  [1811, 1815],
  [1811, 1817],
  [1811, 1819],
  [1811, 1823],
  [1813, 1819],
  [1813, 1821],
  [1813, 1823],
  [1815, 1819],
  [1815, 1821],
  [1815, 1823],
  [1817, 1819]
]

def rowsAtPart147 : Array (List ℕ) := #[
  [1817, 1821],
  [1817, 1823],
  [1819, 1823],
  [1825, 1829],
  [1825, 1849],
  [1825, 1851],
  [1825, 1853],
  [1825, 1855],
  [1825, 1857],
  [1825, 1859],
  [1825, 1861],
  [1825, 1863],
  [1825, 1865],
  [1825, 1871],
  [1829, 1845],
  [1829, 1847],
  [1829, 1877],
  [1829, 1879],
  [1829, 1881],
  [1829, 1883]
]

def rowsAtPart148 : Array (List ℕ) := #[
  [1829, 1885],
  [1829, 1887],
  [1829, 1889],
  [1829, 1891],
  [1829, 1893],
  [1829, 1895],
  [1829, 1897],
  [1829, 1899],
  [1845, 1865],
  [1845, 1867],
  [1845, 1869],
  [1845, 1871],
  [1845, 1877],
  [1845, 1879],
  [1845, 1881],
  [1845, 1883],
  [1845, 1885],
  [1845, 1893],
  [1845, 1895],
  [1845, 1897]
]

def rowsAtPart149 : Array (List ℕ) := #[
  [1845, 1899],
  [1847, 1865],
  [1847, 1867],
  [1847, 1869],
  [1847, 1871],
  [1847, 1877],
  [1847, 1879],
  [1847, 1881],
  [1847, 1883],
  [1847, 1885],
  [1847, 1893],
  [1847, 1895],
  [1847, 1897],
  [1847, 1899],
  [1849, 1853],
  [1849, 1855],
  [1849, 1857],
  [1849, 1859],
  [1849, 1861],
  [1849, 1865]
]

def rowsAtPart150 : Array (List ℕ) := #[
  [1849, 1871],
  [1849, 1877],
  [1849, 1879],
  [1849, 1881],
  [1849, 1883],
  [1849, 1885],
  [1849, 1887],
  [1849, 1891],
  [1849, 1893],
  [1849, 1895],
  [1849, 1897],
  [1849, 1899],
  [1851, 1853],
  [1851, 1855],
  [1851, 1857],
  [1851, 1859],
  [1851, 1861],
  [1851, 1865],
  [1851, 1871],
  [1851, 1877]
]

def rowsAtPart151 : Array (List ℕ) := #[
  [1851, 1879],
  [1851, 1881],
  [1851, 1883],
  [1851, 1885],
  [1851, 1887],
  [1851, 1891],
  [1851, 1893],
  [1851, 1895],
  [1851, 1897],
  [1851, 1899],
  [1853, 1877],
  [1853, 1879],
  [1853, 1881],
  [1853, 1883],
  [1853, 1885],
  [1853, 1887],
  [1853, 1891],
  [1853, 1893],
  [1853, 1895],
  [1853, 1897]
]

def rowsAtPart152 : Array (List ℕ) := #[
  [1853, 1899],
  [1855, 1877],
  [1855, 1879],
  [1855, 1881],
  [1855, 1883],
  [1855, 1885],
  [1855, 1887],
  [1855, 1891],
  [1855, 1893],
  [1855, 1895],
  [1855, 1897],
  [1855, 1899],
  [1857, 1877],
  [1857, 1879],
  [1857, 1881],
  [1857, 1883],
  [1857, 1885],
  [1857, 1887],
  [1857, 1891],
  [1857, 1893]
]

def rowsAtPart153 : Array (List ℕ) := #[
  [1857, 1895],
  [1857, 1897],
  [1857, 1899],
  [1859, 1877],
  [1859, 1879],
  [1859, 1881],
  [1859, 1883],
  [1859, 1885],
  [1859, 1887],
  [1859, 1891],
  [1859, 1893],
  [1859, 1895],
  [1859, 1897],
  [1859, 1899],
  [1861, 1877],
  [1861, 1879],
  [1861, 1881],
  [1861, 1883],
  [1861, 1885],
  [1861, 1887]
]

def rowsAtPart154 : Array (List ℕ) := #[
  [1861, 1891],
  [1861, 1893],
  [1861, 1895],
  [1861, 1897],
  [1861, 1899],
  [1863, 1877],
  [1863, 1879],
  [1863, 1881],
  [1863, 1883],
  [1863, 1885],
  [1863, 1887],
  [1863, 1891],
  [1863, 1893],
  [1863, 1895],
  [1863, 1897],
  [1863, 1899],
  [1865, 1877],
  [1865, 1879],
  [1865, 1881],
  [1865, 1883]
]

def rowsAtPart155 : Array (List ℕ) := #[
  [1865, 1885],
  [1865, 1887],
  [1865, 1891],
  [1865, 1893],
  [1865, 1895],
  [1865, 1897],
  [1865, 1899],
  [1867, 1877],
  [1869, 1877],
  [1869, 1889],
  [1871, 1877],
  [1871, 1879],
  [1871, 1881],
  [1871, 1883],
  [1871, 1885],
  [1871, 1887],
  [1871, 1889],
  [1871, 1891],
  [1871, 1893],
  [1871, 1895]
]

def rowsAtPart156 : Array (List ℕ) := #[
  [1871, 1897],
  [1871, 1899],
  [1877, 1879],
  [1877, 1881],
  [1877, 1883],
  [1877, 1885],
  [1877, 1887],
  [1877, 1889],
  [1877, 1891],
  [1877, 1893],
  [1877, 1895],
  [1877, 1897],
  [1877, 1899],
  [1879, 1889],
  [1881, 1889],
  [1883, 1889],
  [1885, 1889],
  [1889, 1893],
  [1889, 1895],
  [1889, 1897]
]

def rowsAtPart157 : Array (List ℕ) := #[
  [1889, 1899],
  [1903, 1907],
  [1903, 1909],
  [1903, 1911],
  [1903, 1913],
  [1903, 1915],
  [1903, 1917],
  [1903, 1919],
  [1903, 1925],
  [1903, 1927],
  [1903, 1929],
  [1903, 1931],
  [1903, 1933],
  [1903, 1935],
  [1903, 1937],
  [1903, 1939],
  [1903, 1943],
  [1903, 1945],
  [1903, 1949],
  [1907, 1919]
]

def rowsAtPart158 : Array (List ℕ) := #[
  [1907, 1921],
  [1907, 1923],
  [1907, 1935],
  [1907, 1939],
  [1907, 1941],
  [1907, 1943],
  [1907, 1945],
  [1907, 1949],
  [1907, 1955],
  [1907, 1957],
  [1907, 1959],
  [1907, 1961],
  [1907, 1963],
  [1907, 1965],
  [1907, 1967],
  [1907, 1969],
  [1907, 1971],
  [1907, 1973],
  [1907, 1975],
  [1909, 1921]
]

def rowsAtPart159 : Array (List ℕ) := #[
  [1909, 1923],
  [1909, 1943],
  [1909, 1945],
  [1909, 1949],
  [1909, 1955],
  [1909, 1957],
  [1909, 1959],
  [1909, 1961],
  [1909, 1963],
  [1909, 1965],
  [1909, 1967],
  [1909, 1969],
  [1909, 1971],
  [1909, 1973],
  [1909, 1975],
  [1911, 1921],
  [1911, 1923],
  [1911, 1943],
  [1911, 1945],
  [1911, 1949]
]

def rowsAtPart160 : Array (List ℕ) := #[
  [1911, 1955],
  [1911, 1957],
  [1911, 1959],
  [1911, 1961],
  [1911, 1963],
  [1911, 1965],
  [1911, 1967],
  [1911, 1969],
  [1911, 1971],
  [1911, 1973],
  [1911, 1975],
  [1913, 1921],
  [1913, 1923],
  [1913, 1943],
  [1913, 1945],
  [1913, 1955],
  [1913, 1957],
  [1913, 1959],
  [1913, 1961],
  [1913, 1963]
]

def rowsAtPart161 : Array (List ℕ) := #[
  [1913, 1965],
  [1913, 1967],
  [1913, 1969],
  [1913, 1971],
  [1913, 1973],
  [1913, 1975],
  [1915, 1919],
  [1915, 1921],
  [1915, 1923],
  [1915, 1935],
  [1915, 1939],
  [1915, 1941],
  [1915, 1943],
  [1915, 1945],
  [1915, 1949],
  [1915, 1955],
  [1915, 1957],
  [1915, 1959],
  [1915, 1961],
  [1915, 1963]
]

def rowsAtPart162 : Array (List ℕ) := #[
  [1915, 1965],
  [1915, 1967],
  [1915, 1969],
  [1915, 1971],
  [1915, 1973],
  [1915, 1975],
  [1917, 1921],
  [1917, 1923],
  [1917, 1943],
  [1917, 1945],
  [1917, 1949],
  [1917, 1955],
  [1917, 1957],
  [1917, 1959],
  [1917, 1961],
  [1917, 1963],
  [1917, 1965],
  [1917, 1967],
  [1917, 1969],
  [1917, 1971]
]

def rowsAtPart163 : Array (List ℕ) := #[
  [1917, 1973],
  [1917, 1975],
  [1919, 1921],
  [1919, 1923],
  [1919, 1943],
  [1919, 1945],
  [1919, 1949],
  [1919, 1955],
  [1919, 1957],
  [1919, 1959],
  [1919, 1961],
  [1919, 1963],
  [1919, 1965],
  [1919, 1967],
  [1919, 1969],
  [1919, 1971],
  [1919, 1973],
  [1919, 1975],
  [1921, 1925],
  [1921, 1927]
]

def rowsAtPart164 : Array (List ℕ) := #[
  [1921, 1929],
  [1921, 1931],
  [1921, 1933],
  [1921, 1935],
  [1921, 1937],
  [1921, 1939],
  [1921, 1943],
  [1921, 1945],
  [1921, 1949],
  [1921, 1955],
  [1921, 1975],
  [1923, 1943],
  [1923, 1945],
  [1923, 1949],
  [1923, 1955],
  [1923, 1957],
  [1923, 1959],
  [1923, 1961],
  [1923, 1963],
  [1923, 1965]
]

def rowsAtPart165 : Array (List ℕ) := #[
  [1923, 1967],
  [1923, 1969],
  [1923, 1971],
  [1923, 1973],
  [1923, 1975],
  [1925, 1943],
  [1925, 1945],
  [1925, 1955],
  [1925, 1957],
  [1925, 1959],
  [1925, 1961],
  [1925, 1963],
  [1925, 1965],
  [1925, 1967],
  [1925, 1969],
  [1925, 1971],
  [1925, 1973],
  [1927, 1943],
  [1927, 1945],
  [1927, 1955]
]

def rowsAtPart166 : Array (List ℕ) := #[
  [1927, 1957],
  [1927, 1959],
  [1927, 1961],
  [1927, 1963],
  [1927, 1965],
  [1927, 1967],
  [1927, 1969],
  [1927, 1971],
  [1927, 1973],
  [1929, 1943],
  [1929, 1945],
  [1929, 1955],
  [1929, 1957],
  [1929, 1959],
  [1929, 1961],
  [1929, 1963],
  [1929, 1965],
  [1929, 1967],
  [1929, 1969],
  [1929, 1971]
]

def rowsAtPart167 : Array (List ℕ) := #[
  [1929, 1973],
  [1931, 1943],
  [1931, 1945],
  [1931, 1955],
  [1931, 1957],
  [1931, 1959],
  [1931, 1961],
  [1931, 1963],
  [1931, 1965],
  [1931, 1967],
  [1931, 1969],
  [1931, 1971],
  [1931, 1973],
  [1933, 1943],
  [1933, 1945],
  [1933, 1955],
  [1933, 1957],
  [1933, 1959],
  [1933, 1961],
  [1933, 1963]
]

def rowsAtPart168 : Array (List ℕ) := #[
  [1933, 1965],
  [1933, 1967],
  [1933, 1969],
  [1933, 1971],
  [1933, 1973],
  [1935, 1943],
  [1935, 1945],
  [1935, 1955],
  [1935, 1957],
  [1935, 1959],
  [1935, 1961],
  [1935, 1963],
  [1935, 1965],
  [1935, 1967],
  [1935, 1969],
  [1935, 1971],
  [1935, 1973],
  [1937, 1943],
  [1937, 1945],
  [1937, 1955]
]

def rowsAtPart169 : Array (List ℕ) := #[
  [1937, 1957],
  [1937, 1959],
  [1937, 1961],
  [1937, 1963],
  [1937, 1965],
  [1937, 1967],
  [1937, 1969],
  [1937, 1971],
  [1937, 1973],
  [1939, 1943],
  [1939, 1945],
  [1939, 1955],
  [1939, 1957],
  [1939, 1959],
  [1939, 1961],
  [1939, 1963],
  [1939, 1965],
  [1939, 1967],
  [1939, 1969],
  [1939, 1971]
]

def rowsAtPart170 : Array (List ℕ) := #[
  [1939, 1973],
  [1941, 1955],
  [1943, 1949],
  [1943, 1955],
  [1943, 1957],
  [1943, 1959],
  [1943, 1961],
  [1943, 1963],
  [1943, 1965],
  [1943, 1967],
  [1943, 1969],
  [1943, 1971],
  [1943, 1973],
  [1943, 1975],
  [1945, 1949],
  [1945, 1957],
  [1945, 1959],
  [1945, 1961],
  [1945, 1963],
  [1945, 1965]
]

def rowsAtPart171 : Array (List ℕ) := #[
  [1945, 1967],
  [1945, 1969],
  [1945, 1971],
  [1945, 1973],
  [1945, 1975],
  [1949, 1955],
  [1949, 1957],
  [1949, 1959],
  [1949, 1961],
  [1949, 1963],
  [1949, 1965],
  [1949, 1967],
  [1949, 1969],
  [1949, 1971],
  [1949, 1973],
  [1949, 1975],
  [1955, 1959],
  [1955, 1961],
  [1955, 1963],
  [1955, 1965]
]

def rowsAtPart172 : Array (List ℕ) := #[
  [1955, 1967],
  [1955, 1969],
  [1955, 1971],
  [1955, 1973],
  [1955, 1975],
  [1957, 1963],
  [1957, 1965],
  [1957, 1967],
  [1957, 1969],
  [1957, 1971],
  [1957, 1973],
  [1957, 1975],
  [1959, 1963],
  [1959, 1965],
  [1959, 1967],
  [1959, 1969],
  [1959, 1971],
  [1959, 1973],
  [1959, 1975],
  [1961, 1967]
]

def rowsAtPart173 : Array (List ℕ) := #[
  [1961, 1969],
  [1961, 1971],
  [1961, 1973],
  [1961, 1975],
  [1963, 1967],
  [1963, 1969],
  [1963, 1971],
  [1963, 1973],
  [1963, 1975],
  [1965, 1969],
  [1965, 1971],
  [1965, 1973],
  [1965, 1975],
  [1967, 1971],
  [1967, 1973],
  [1967, 1975],
  [1969, 1975],
  [1971, 1975],
  [1977, 1981],
  [1977, 1997]
]

def rowsAtPart174 : Array (List ℕ) := #[
  [1977, 2017],
  [1977, 2019],
  [1977, 2021],
  [1977, 2023],
  [1977, 2027],
  [1977, 2033],
  [1977, 2035],
  [1977, 2037],
  [1977, 2039],
  [1977, 2041],
  [1977, 2043],
  [1977, 2045],
  [1977, 2047],
  [1977, 2049],
  [1977, 2051],
  [1981, 1997],
  [1981, 1999],
  [1981, 2033],
  [1981, 2035],
  [1981, 2037]
]

def rowsAtPart175 : Array (List ℕ) := #[
  [1981, 2039],
  [1981, 2041],
  [1981, 2043],
  [1981, 2045],
  [1981, 2047],
  [1981, 2049],
  [1981, 2051],
  [1983, 2033],
  [1985, 2033],
  [1987, 2033],
  [1989, 2033],
  [1991, 2033],
  [1993, 2033],
  [1995, 2033],
  [1997, 2021],
  [1997, 2023],
  [1997, 2027],
  [1997, 2033],
  [1999, 2021],
  [1999, 2023]
]

def rowsAtPart176 : Array (List ℕ) := #[
  [1999, 2027],
  [1999, 2033],
  [2001, 2033],
  [2003, 2033],
  [2005, 2033],
  [2007, 2033],
  [2009, 2033],
  [2011, 2033],
  [2019, 2033],
  [2021, 2033],
  [2021, 2035],
  [2021, 2037],
  [2021, 2039],
  [2021, 2041],
  [2021, 2043],
  [2021, 2045],
  [2021, 2047],
  [2021, 2049],
  [2021, 2051],
  [2023, 2033]
]

def rowsAtPart177 : Array (List ℕ) := #[
  [2023, 2035],
  [2023, 2037],
  [2023, 2039],
  [2023, 2041],
  [2023, 2043],
  [2023, 2045],
  [2023, 2047],
  [2023, 2049],
  [2023, 2051],
  [2027, 2035],
  [2027, 2037],
  [2027, 2039],
  [2027, 2041],
  [2027, 2043],
  [2027, 2045],
  [2027, 2047],
  [2027, 2049],
  [2027, 2051],
  [2033, 2051],
  [2035, 2041]
]

def rowsAtPart178 : Array (List ℕ) := #[
  [2035, 2043],
  [2035, 2045],
  [2035, 2047],
  [2035, 2049],
  [2035, 2051],
  [2037, 2041],
  [2037, 2043],
  [2037, 2045],
  [2037, 2047],
  [2037, 2049],
  [2037, 2051],
  [2039, 2043],
  [2039, 2045],
  [2039, 2047],
  [2039, 2049],
  [2039, 2051],
  [2041, 2045],
  [2041, 2047],
  [2041, 2049],
  [2041, 2051]
]

def rowsAtPart179 : Array (List ℕ) := #[
  [2043, 2049],
  [2043, 2051],
  [2045, 2049],
  [2045, 2051],
  [2817, 2819],
  [2817, 2833],
  [2817, 2835],
  [2817, 2847],
  [2817, 2849],
  [2817, 2851],
  [2819, 2827],
  [2819, 2829],
  [2819, 2831],
  [2819, 2833],
  [2819, 2835],
  [2819, 2837],
  [2819, 2839],
  [2819, 2841],
  [2819, 2843],
  [2819, 2851]
]

def rowsAtPart180 : Array (List ℕ) := #[
  [2819, 2859],
  [2819, 2867],
  [2821, 2833],
  [2821, 2835],
  [2823, 2833],
  [2823, 2835],
  [2825, 2833],
  [2825, 2835],
  [2827, 2833],
  [2827, 2835],
  [2827, 2847],
  [2827, 2849],
  [2829, 2833],
  [2829, 2835],
  [2829, 2847],
  [2829, 2849],
  [2831, 2833],
  [2831, 2835],
  [2831, 2847],
  [2831, 2849]
]

def rowsAtPart181 : Array (List ℕ) := #[
  [2833, 2835],
  [2833, 2837],
  [2833, 2839],
  [2833, 2841],
  [2833, 2843],
  [2833, 2845],
  [2833, 2847],
  [2833, 2849],
  [2833, 2851],
  [2833, 2853],
  [2833, 2855],
  [2833, 2857],
  [2833, 2859],
  [2833, 2867],
  [2835, 2837],
  [2835, 2839],
  [2835, 2841],
  [2835, 2843],
  [2835, 2845],
  [2835, 2847]
]

def rowsAtPart182 : Array (List ℕ) := #[
  [2835, 2849],
  [2835, 2851],
  [2835, 2853],
  [2835, 2855],
  [2835, 2857],
  [2835, 2859],
  [2835, 2867],
  [2837, 2847],
  [2837, 2849],
  [2837, 2851],
  [2839, 2847],
  [2839, 2849],
  [2839, 2851],
  [2841, 2851],
  [2843, 2851],
  [2845, 2851],
  [2847, 2859],
  [2847, 2867],
  [2849, 2859],
  [2849, 2867]
]

def rowsAtPart183 : Array (List ℕ) := #[
  [2851, 2859],
  [2851, 2867],
  [708, 710, 712, 714, 716, 718, 720, 722, 724, 726, 728, 730, 732, 756, 758],
  [1296, 1298, 1300, 1304, 1306, 1308, 1310, 1330, 1332, 1334, 1336, 1338, 1366],
  [840, 842, 844, 852, 854, 862, 864, 866, 868, 870, 872, 874, 876, 878, 880, 882, 910],
  [992, 994, 996, 1004, 1006, 1018, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1062],
  [1144, 1146, 1148, 1152, 1154, 1156, 1158, 1174, 1176, 1178, 1180, 1182, 1184, 1186, 1214],
  [158, 160, 162, 164, 166, 168, 170, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 704, 706, 708, 732, 734, 736, 738, 740, 742, 744, 746, 748, 750, 752, 754, 756, 758],
  [154, 166, 172, 174, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 226],
  [158, 160, 162, 164, 166, 168, 170, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 704, 706, 708, 710, 712, 714, 716, 718, 720, 722, 724, 726, 728, 756, 758],
  [704, 730, 732, 734, 736, 738, 740, 742, 744, 746, 748, 750, 752],
  [158, 160, 162, 164, 166, 168, 170, 174, 176, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 200, 202, 214, 704, 736, 738, 740, 742, 744, 748, 750, 752, 754, 756, 758],
  [708, 710, 712, 714, 716, 718, 720, 722, 724, 730, 756, 758, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1768, 1770, 1790, 1792, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818],
  [1750, 1758, 1760, 1762, 1764, 1766, 1768, 1770, 1790, 1792, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822],
  [704, 706, 708, 710, 712, 714, 716, 718, 720, 722, 724, 730, 756, 758, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1790, 1792, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818],
  [1750, 1754, 1756, 1758, 1760, 1762, 1768, 1770, 1790, 1792, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822],
  [1750, 1754, 1762, 1764, 1766, 1768, 1770, 1790, 1792, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822],
  [154, 172, 174, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 226],
  [704, 706, 708, 710, 712, 714, 716, 718, 720, 722, 724, 730, 752, 754, 756, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1790, 1792, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1822],
  [708, 710, 712, 714, 716, 718, 720, 722, 724, 730, 744, 746, 748, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1768, 1770, 1790, 1792, 1798, 1800, 1802, 1804, 1806, 1814, 1816, 1818, 1820, 1822]
]

def rowsAtPart184 : Array (List ℕ) := #[
  [704, 706, 708, 710, 712, 714, 716, 718, 720, 722, 724, 730, 748, 750, 752, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1790, 1792, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1818, 1820, 1822],
  [704, 706, 708, 710, 712, 714, 716, 718, 720, 722, 724, 730, 740, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1790, 1792, 1798, 1800, 1802, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822],
  [704, 724, 726, 728, 730, 736, 738, 740, 742, 744, 746, 748, 750, 752, 754, 756, 758, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1770, 1772, 1774, 1776, 1778, 1780, 1782, 1784, 1786, 1798],
  [116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 2818, 2820, 2822, 2824, 2826, 2828, 2830, 2834, 2836, 2838, 2840, 2842, 2844, 2846, 2848, 2850],
  [4, 8, 10, 12, 14, 16, 18, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64],
  [1296, 1298, 1300, 1308, 1310, 1330, 1332, 1334, 1336, 1338, 1340, 1342, 1358, 1360, 1362],
  [1296, 1298, 1300, 1330, 1332, 1334, 1336, 1338, 1340, 1342, 1358, 1360, 1362],
  [8, 10, 20, 22, 24, 26, 28, 30, 32, 34, 52, 54, 56, 58, 60, 62, 64, 72, 74, 1296, 1304, 1306, 1308, 1310, 1330, 1332, 1334, 1336, 1338, 1340, 1342, 1358, 1360, 1362],
  [4, 8, 10, 12, 14, 16, 18, 20, 22, 24, 46, 48, 52, 54, 56, 58, 60],
  [14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 46, 48, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 1296, 1300, 1302, 1304, 1330, 1332, 1334, 1336, 1342],
  [76, 82, 84, 92, 94, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 126],
  [1296, 1298, 1300, 1302, 1304, 1306, 1308, 1310, 1330, 1332, 1334, 1336, 1366],
  [4, 8, 10, 12, 14, 16, 18, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 64, 66, 68, 70, 72, 74],
  [784, 786, 788, 800, 802, 804, 806, 808, 810, 812, 814, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834, 2818, 2820, 2822, 2824, 2826, 2828, 2830, 2832, 2842, 2844, 2846, 2848, 2850],
  [760, 766, 768, 770, 772, 774, 776, 778, 784, 786, 788, 790, 792, 794, 796, 798, 800, 802, 804, 834],
  [1678, 1680, 1682, 1684, 1686, 1688, 1690, 1726, 1728, 1730, 1732, 1734, 1738, 1740, 1742],
  [2818, 2832, 2834, 2846, 2848, 2850],
  [1678, 1680, 1726, 1728, 1730, 1732, 1734, 1736, 1738, 1746],
  [1296, 1298, 1300, 1304, 1308, 1310, 1338, 1342, 1366, 1678, 1680, 1684, 1688, 1690, 1708, 1718, 1722, 1746],
  [760, 766, 768, 772, 776, 778, 784, 786, 788, 790, 792, 794, 796, 798, 806, 810, 822, 824, 826, 834, 1678, 1680, 1684, 1688, 1690, 1694, 1696, 1698, 1700, 1702, 1704, 1706, 1708, 1710, 1718, 1722, 1734, 1736, 1738, 1746]
]

def rowsAtPart185 : Array (List ℕ) := #[
  [76, 82, 84, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 126, 142, 144, 146],
  [1824, 1844, 1846, 1848, 1850, 1876, 1878, 1880, 1882, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898],
  [1824, 1844, 1846, 1876, 1878, 1880, 1882, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898],
  [84, 98, 100, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 2818, 2822, 2824, 2826, 2828, 2830, 2838, 2840, 2842, 2844, 2846, 2848, 2850, 2852, 2854, 2856],
  [76, 82, 84, 88, 90, 92, 94, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122],
  [768, 770, 772, 774, 776, 778, 784, 804, 806, 808, 810, 812, 814, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834, 2818, 2832, 2838, 2840, 2842, 2844, 2846, 2848, 2850, 2852, 2854],
  [76, 82, 84, 92, 94, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 122, 124, 126, 1678, 1680, 1688, 1690, 1692, 1694, 1696, 1698, 1700, 1702, 1704, 1706, 1708, 1710, 1712, 1718, 1720, 1722],
  [1750, 1758, 1768, 1770, 1790, 1792, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822],
  [724, 726, 728, 730, 734, 736, 738, 740, 742, 744, 748, 752, 754, 756, 758, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1768, 1770, 1772, 1774, 1776, 1778, 1780, 1782, 1784, 1786, 1810, 1814, 1828, 1864, 1866, 1868, 1870, 1876, 1878, 1880, 1882, 1884, 1888, 1892, 1894, 1896, 1898],
  [728, 730, 734, 736, 738, 740, 742, 744, 752, 754, 756, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1768, 1770, 1772, 1774, 1776, 1778, 1780, 1782, 1784, 1786, 1788, 1790, 1810, 1812, 1814, 1822, 1828, 1868, 1870, 1876, 1878, 1880, 1882, 1884, 1892, 1894, 1896],
  [704, 706, 708, 710, 712, 714, 716, 718, 720, 722, 724, 730, 734, 736, 748, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1790, 1792, 1802, 1804, 1806, 1808, 1810, 1814, 1816, 1818, 1820, 1822, 1828, 1844, 1846, 1848, 1850, 1852, 1854, 1856, 1858, 1860, 1862, 1864, 1870, 1876, 1888],
  [766, 768, 770, 772, 774, 776, 778, 804, 806, 808, 810, 812, 814, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834, 838, 856, 862, 864, 866, 868, 870, 872, 874, 876, 878, 2832, 2836, 2838, 2840, 2842, 2844, 2846, 2848, 2850, 2852, 2854],
  [766, 768, 770, 772, 774, 776, 778, 788, 790, 792, 804, 806, 808, 810, 812, 814, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834, 838, 856, 862, 870, 872, 874, 876, 878, 2832, 2836, 2838, 2846, 2848, 2850, 2852, 2854],
  [768, 770, 772, 774, 776, 778, 800, 802, 804, 806, 808, 810, 812, 814, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834, 838, 842, 856, 862, 864, 866, 868, 870, 872, 874, 2818, 2832, 2836, 2838, 2840, 2842, 2844, 2846, 2848, 2850],
  [760, 766, 768, 770, 772, 774, 776, 778, 784, 786, 788, 790, 792, 794, 796, 798, 800, 802, 804, 806, 808, 810],
  [684, 690, 704, 706, 708, 710, 712, 714, 716, 718, 720, 730, 1674, 1678, 1692, 1694, 1696, 1698, 1700, 1702, 1704, 1706, 1708, 1718, 2816, 2818, 2832, 2834, 2836, 2838, 2840, 2842, 2844, 2846, 2848, 2858],
  [684, 690, 720, 722, 724, 726, 728, 730, 1294, 1296, 1298, 1330, 1332, 1334, 1336, 1338, 2816, 2818, 2848, 2850, 2852, 2854, 2856, 2858],
  [704, 706, 708, 710, 712, 714, 716, 718, 720, 722, 724, 730, 734, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1790, 1792, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822, 1828, 1844, 1846, 1848, 1850, 1852, 1854, 1856, 1858, 1860, 1862, 1864, 1870, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1942, 1944, 1948, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974],
  [1902, 1906, 1908, 1910, 1914, 1916, 1918, 1920, 1922, 1942, 1944, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974],
  [1902, 1906, 1914, 1920, 1922, 1942, 1944, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974]
]

def rowsAtPart186 : Array (List ℕ) := #[
  [708, 710, 712, 714, 716, 718, 720, 722, 724, 730, 734, 756, 758, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1768, 1770, 1790, 1792, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1828, 1848, 1850, 1852, 1854, 1856, 1858, 1860, 1862, 1864, 1870, 1896, 1898, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1942, 1944, 1948, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970],
  [704, 706, 708, 712, 714, 716, 718, 720, 722, 724, 730, 734, 752, 754, 756, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1774, 1790, 1792, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1822, 1828, 1844, 1846, 1848, 1852, 1854, 1856, 1858, 1860, 1862, 1864, 1870, 1892, 1894, 1896, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1926, 1942, 1944, 1948, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1974],
  [704, 706, 708, 712, 714, 716, 718, 720, 722, 724, 730, 734, 744, 746, 748, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1774, 1790, 1792, 1800, 1802, 1804, 1806, 1814, 1816, 1818, 1820, 1822, 1828, 1844, 1846, 1848, 1852, 1854, 1856, 1858, 1860, 1862, 1864, 1870, 1884, 1886, 1888, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1926, 1942, 1944, 1948, 1954, 1956, 1958, 1966, 1968, 1970, 1972, 1974],
  [704, 706, 708, 712, 714, 716, 718, 720, 722, 724, 730, 734, 748, 750, 752, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1774, 1790, 1792, 1800, 1802, 1804, 1806, 1808, 1810, 1818, 1820, 1822, 1828, 1844, 1846, 1848, 1852, 1854, 1856, 1858, 1860, 1862, 1864, 1870, 1888, 1890, 1892, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1926, 1942, 1944, 1948, 1954, 1956, 1958, 1960, 1962, 1970, 1972, 1974],
  [704, 706, 708, 712, 714, 716, 718, 720, 722, 724, 730, 734, 740, 742, 744, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1774, 1790, 1792, 1800, 1802, 1810, 1812, 1814, 1816, 1818, 1820, 1822, 1828, 1844, 1846, 1848, 1852, 1854, 1856, 1858, 1860, 1862, 1864, 1870, 1880, 1882, 1884, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1926, 1942, 1944, 1948, 1954, 1962, 1964, 1966, 1968, 1970, 1972, 1974],
  [840, 842, 844, 846, 848, 852, 862, 864, 866, 868, 870, 872, 882, 886, 1678, 1680, 1682, 1684, 1688, 1696, 1698, 1700, 1702, 1704, 1706, 1708, 1718, 1722],
  [704, 724, 726, 728, 730, 734, 738, 740, 742, 744, 746, 748, 750, 752, 754, 756, 758, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1770, 1772, 1774, 1776, 1778, 1780, 1782, 1784, 1786, 1800, 1828, 1844, 1864, 1866, 1868, 1870, 1878, 1880, 1882, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1922, 1924, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1948, 1980, 1996, 2016, 2018, 2020, 2022, 2026, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050],
  [1976, 1996, 1998, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050],
  [1902, 1906, 1914, 1916, 1918, 1920, 1922, 1934, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974],
  [840, 842, 844, 846, 848, 850, 852, 854, 862, 864, 866, 868, 870, 872, 874, 876, 878, 880, 886],
  [1902, 1918, 1920, 1922, 1934, 1938, 1940, 1942, 1944, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974],
  [786, 788, 800, 802, 804, 806, 808, 810, 812, 814, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834, 838, 842, 844, 846, 848, 850, 852, 854, 856, 866, 868, 870, 872, 874, 934, 940, 952, 954, 956, 958, 960, 962, 964, 966, 968, 970, 972, 974, 976, 978, 980, 982, 984, 986, 2818, 2820, 2822, 2824, 2826, 2828, 2830, 2832, 2836, 2842, 2844, 2846, 2848, 2850],
  [684, 690, 710, 712, 714, 716, 718, 720, 730, 912, 914, 918, 940, 942, 944, 946, 948, 958, 1674, 1678, 1698, 1700, 1702, 1704, 1706, 1708, 1718, 2816, 2818, 2838, 2840, 2842, 2844, 2846, 2848, 2858],
  [912, 918, 920, 922, 924, 926, 928, 930, 940, 942, 944, 946, 948, 950, 952, 954, 956, 962],
  [1976, 1990, 1992, 1994, 1996, 1998, 2000, 2002, 2826, 2828, 2830, 2832, 2834, 2836, 2838, 2866],
  [768, 770, 772, 774, 776, 778, 792, 794, 796, 798, 800, 806, 808, 810, 812, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834, 838, 842, 856, 862, 864, 866, 878, 880, 890, 1976, 1982, 1996, 2000, 2002, 2004, 2006, 2018, 2020, 2818, 2832, 2836, 2838, 2840, 2842, 2854, 2856, 2866],
  [728, 730, 734, 738, 740, 742, 744, 746, 748, 750, 752, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1768, 1770, 1772, 1774, 1776, 1778, 1780, 1782, 1784, 1786, 1788, 1790, 1800, 1818, 1820, 1822, 1828, 1868, 1870, 1878, 1880, 1882, 1884, 1886, 1888, 1890, 1892, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1924, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942, 1948, 1970, 1972, 1974, 1980, 2020, 2022, 2026, 2032, 2034, 2036, 2038, 2040, 2042, 2044],
  [728, 730, 734, 738, 740, 742, 744, 748, 750, 752, 754, 756, 758, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1768, 1770, 1772, 1774, 1776, 1778, 1780, 1782, 1784, 1786, 1788, 1790, 1800, 1810, 1828, 1868, 1870, 1878, 1880, 1882, 1884, 1888, 1890, 1892, 1894, 1896, 1898, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1924, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942, 1948, 1962, 1980, 2020, 2022, 2026, 2032, 2034, 2036, 2040, 2042, 2044, 2046, 2048, 2050],
  [728, 730, 734, 738, 740, 742, 744, 746, 748, 756, 758, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1768, 1770, 1772, 1774, 1776, 1778, 1780, 1782, 1784, 1786, 1788, 1790, 1800, 1814, 1816, 1818, 1828, 1868, 1870, 1878, 1880, 1882, 1884, 1886, 1888, 1896, 1898, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1924, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942, 1948, 1966, 1968, 1970, 1980, 2020, 2022, 2026, 2032, 2034, 2036, 2038, 2040, 2048, 2050],
  [728, 730, 734, 738, 740, 742, 744, 752, 754, 756, 758, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1768, 1770, 1772, 1774, 1776, 1778, 1780, 1782, 1784, 1786, 1788, 1790, 1800, 1810, 1812, 1814, 1828, 1868, 1870, 1878, 1880, 1882, 1884, 1892, 1894, 1896, 1898, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1924, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942, 1948, 1962, 1964, 1966, 1980, 2020, 2022, 2026, 2032, 2034, 2036, 2044, 2046, 2048, 2050]
]

def rowsAtPart187 : Array (List ℕ) := #[
  [728, 730, 734, 738, 740, 748, 750, 752, 754, 756, 758, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1768, 1770, 1772, 1774, 1776, 1778, 1780, 1782, 1784, 1786, 1788, 1790, 1800, 1806, 1808, 1810, 1828, 1868, 1870, 1878, 1880, 1888, 1890, 1892, 1894, 1896, 1898, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1924, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942, 1948, 1958, 1960, 1962, 1980, 2020, 2022, 2026, 2032, 2040, 2042, 2044, 2046, 2048, 2050],
  [768, 770, 772, 774, 776, 778, 786, 804, 806, 808, 810, 812, 814, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834, 838, 842, 856, 864, 866, 868, 870, 872, 874, 876, 878, 920, 922, 924, 926, 928, 930, 934, 956, 958, 960, 962, 964, 966, 968, 970, 972, 974, 976, 978, 980, 982, 984, 986, 990, 994, 1008, 1012, 1018, 1020, 1022, 1024, 1026, 1028, 1030, 2818, 2832, 2836, 2840, 2842, 2844, 2846, 2848, 2850, 2852, 2854],
  [786, 790, 792, 800, 802, 804, 806, 808, 810, 812, 814, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834, 838, 842, 844, 846, 848, 850, 852, 854, 856, 864, 870, 872, 874, 934, 942, 944, 952, 954, 956, 958, 960, 962, 964, 966, 968, 970, 972, 974, 976, 978, 980, 982, 984, 986, 990, 994, 996, 998, 1000, 1002, 1004, 1006, 1008, 1012, 1022, 1024, 1026, 1086, 1090, 1096, 1104, 1106, 1108, 1110, 1112, 1114, 1116, 1118, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 1138, 2818, 2820, 2822, 2824, 2826, 2828, 2830, 2832, 2836, 2840, 2846, 2848, 2850],
  [1064, 1070, 1072, 1074, 1076, 1078, 1080, 1082, 1096, 1098, 1100, 1102, 1104, 1106, 1108, 1110, 1112, 1114],
  [786, 792, 794, 800, 802, 804, 806, 808, 810, 812, 814, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834, 838, 842, 844, 846, 848, 850, 852, 854, 856, 864, 866, 872, 874, 934, 944, 946, 952, 954, 956, 958, 960, 962, 964, 966, 968, 970, 972, 974, 976, 978, 980, 982, 984, 986, 990, 994, 996, 998, 1000, 1002, 1004, 1006, 1008, 1012, 1018, 1024, 1026, 1294, 1298, 1300, 1302, 1304, 1306, 1308, 1310, 1312, 1316, 1320, 1322, 1330, 2818, 2820, 2822, 2824, 2826, 2828, 2830, 2832, 2836, 2840, 2842, 2848, 2850],
  [684, 704, 714, 716, 718, 720, 722, 724, 1064, 1066, 1084, 1096, 1098, 1100, 1102, 1104, 1674, 1692, 1702, 1704, 1706, 1708, 1710, 1712, 2816, 2832, 2842, 2844, 2846, 2848, 2850, 2852],
  [1064, 1070, 1072, 1074, 1076, 1078, 1080, 1082, 1096, 1098, 1100, 1102, 1678, 1680, 1682, 1684, 1686, 1688, 1690, 1702, 1704, 1706, 1708, 1710],
  [684, 730, 738, 1674, 1718, 1726, 1976, 1980, 2022, 2816, 2858, 2866],
  [766, 768, 770, 772, 774, 776, 778, 786, 792, 794, 796, 798, 800, 806, 808, 810, 812, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834, 838, 856, 864, 866, 878, 880, 890, 918, 920, 922, 924, 926, 928, 930, 934, 944, 946, 948, 950, 952, 958, 960, 962, 964, 968, 970, 972, 974, 976, 978, 980, 982, 984, 986, 990, 1008, 1012, 1018, 1030, 1032, 1042, 1976, 1996, 2000, 2004, 2006, 2018, 2020, 2832, 2836, 2840, 2842, 2854, 2856, 2866],
  [766, 768, 770, 772, 774, 776, 778, 786, 790, 804, 806, 808, 810, 812, 814, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834, 838, 856, 864, 868, 870, 872, 874, 876, 878, 918, 920, 922, 924, 926, 928, 930, 934, 942, 956, 958, 960, 962, 964, 966, 968, 970, 972, 974, 976, 978, 980, 982, 984, 986, 990, 1008, 1012, 1020, 1022, 1024, 1026, 1028, 1030, 1070, 1072, 1074, 1076, 1078, 1080, 1082, 1086, 1090, 1108, 1110, 1112, 1114, 1116, 1118, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 1138, 1142, 1160, 1164, 1168, 1174, 1176, 1178, 1180, 1182, 2832, 2836, 2840, 2844, 2846, 2848, 2850, 2852, 2854],
  [786, 790, 794, 796, 798, 800, 806, 808, 810, 812, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834, 838, 842, 844, 846, 848, 850, 852, 854, 856, 864, 868, 878, 880, 890, 934, 942, 946, 948, 950, 952, 958, 960, 962, 964, 968, 970, 972, 974, 976, 978, 980, 982, 984, 986, 990, 994, 996, 998, 1000, 1002, 1004, 1006, 1008, 1012, 1020, 1030, 1032, 1042, 1086, 1090, 1098, 1100, 1102, 1104, 1110, 1112, 1114, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 1138, 1142, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1160, 1164, 1168, 1182, 1184, 1194, 1238, 1242, 1246, 1252, 1254, 1256, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1290, 1976, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 2000, 2004, 2008, 2018, 2020, 2818, 2820, 2822, 2824, 2826, 2828, 2830, 2832, 2836, 2840, 2844, 2854, 2856, 2866],
  [1216, 1222, 1224, 1226, 1228, 1230, 1232, 1234, 1252, 1254, 1256, 1258, 1260, 1262],
  [786, 790, 796, 798, 800, 806, 808, 810, 812, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834, 838, 842, 844, 846, 848, 850, 852, 854, 856, 864, 868, 870, 878, 880, 890, 934, 942, 948, 950, 952, 958, 960, 962, 964, 968, 970, 972, 974, 976, 978, 980, 982, 984, 986, 990, 994, 996, 998, 1000, 1002, 1004, 1006, 1008, 1012, 1020, 1022, 1030, 1032, 1042, 1086, 1090, 1100, 1102, 1104, 1110, 1112, 1114, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 1138, 1142, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1160, 1164, 1168, 1174, 1182, 1184, 1194, 1976, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 2000, 2004, 2008, 2010, 2018, 2020, 2818, 2820, 2822, 2824, 2826, 2828, 2830, 2832, 2836, 2840, 2844, 2846, 2854, 2856, 2866],
  [768, 770, 772, 774, 776, 778, 786, 790, 794, 804, 806, 808, 810, 812, 814, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834, 838, 842, 856, 864, 868, 872, 874, 876, 878, 920, 922, 924, 926, 928, 930, 934, 942, 946, 956, 958, 960, 962, 964, 966, 968, 970, 972, 974, 976, 978, 980, 982, 984, 986, 990, 994, 1008, 1012, 1020, 1024, 1026, 1028, 1030, 1072, 1074, 1076, 1078, 1080, 1082, 1086, 1090, 1098, 1108, 1110, 1112, 1114, 1116, 1118, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 1138, 1142, 1146, 1160, 1164, 1168, 1176, 1178, 1180, 1182, 1224, 1226, 1228, 1230, 1232, 1234, 1238, 1242, 1246, 1260, 1262, 1264, 1266, 1268, 1270, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1290, 1294, 1298, 1312, 1316, 1320, 1324, 1330, 1332, 1334, 2818, 2832, 2836, 2840, 2844, 2848, 2850, 2852, 2854],
  [1144, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1174, 1176, 1178, 1180, 1186, 1188, 1190, 1678, 1680, 1682, 1684, 1686, 1688, 1690, 1704, 1706, 1708, 1710, 1712, 1718, 1720, 1722],
  [1216, 1222, 1224, 1226, 1228, 1230, 1232, 1234, 1252, 1254, 1256, 1258, 1260, 1266],
  [1747],
  [1367],
  [1291],
  [1139]
]

def rowsAtPart188 : Array (List ℕ) := #[
  [987],
  [911],
  [835],
  [227, 756, 736, 704, 738, 740, 742, 744, 748, 750, 752, 754, 758],
  [159, 166, 174, 200, 202, 214, 226],
  [161, 166, 174, 200, 202, 214, 226],
  [163, 166, 174, 200, 202, 214, 226],
  [166, 168, 170, 174, 176, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 200, 202, 214, 758, 704, 736, 756, 738, 740, 742, 744, 748, 750, 752, 754],
  [167, 174, 200, 202, 214, 226],
  [169, 174, 200, 202, 214, 226],
  [174, 176, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 200, 202, 214, 758, 704, 736, 756, 738, 740, 742, 744, 748, 750, 752, 754],
  [731, 175, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 758, 704, 736, 756, 738, 740, 742, 744, 748, 750, 752, 754],
  [747, 730, 758, 756],
  [732, 730, 758, 704, 736, 756, 738, 740, 742, 744, 748, 750, 752],
  [175, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 758, 704, 736, 756, 738, 740, 742, 744, 748, 750, 752, 754],
  [200, 202, 214, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 758, 704, 736, 756, 738, 740, 742, 744, 748, 750, 752, 754],
  [1823, 724, 722, 720, 718, 716, 714, 712, 710, 708, 706, 730, 758, 704, 756],
  [1755, 1758, 1760, 1762, 1764, 1766, 1790, 1792, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1822],
  [1758, 1760, 1762, 1764, 1766, 1790, 1792, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 724, 722, 720, 718, 716, 714, 712, 710, 708, 706, 730, 758, 704, 756],
  [1759, 1762, 1764, 1766, 1790, 1792, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1822]
]

def rowsAtPart189 : Array (List ℕ) := #[
  [1762, 1764, 1766, 1790, 1792, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 724, 722, 720, 718, 716, 714, 712, 710, 708, 706, 730, 758, 704, 756],
  [1763, 1790, 1792, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1822],
  [1765, 1790, 1792, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1822],
  [1790, 1792, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 724, 722, 720, 718, 716, 714, 712, 710, 708, 706, 730, 758, 704, 756],
  [1791, 1798, 730, 758, 704, 736, 756, 738, 740, 742, 744, 748, 750, 752, 754],
  [1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 730, 758, 704, 736, 756, 738, 740, 742, 744, 748, 750, 752, 754],
  [1799, 1802, 1804, 1806, 1808, 1810, 1814, 1816, 1818, 1899, 1822, 734, 724, 722, 720, 718, 716, 714, 712, 710, 708, 706, 730, 704, 736, 748],
  [1803, 730, 758, 704, 736, 756, 738, 740, 742, 744, 748, 750, 752, 754],
  [736, 738, 740, 742, 744, 748, 750, 752, 754, 1756, 1754, 1760, 1758, 1762, 1764, 1766, 1798, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 724, 730, 758, 704, 756],
  [737, 724, 730, 758, 756],
  [739, 724, 730, 758, 756],
  [741, 724, 730, 758, 756],
  [743, 724, 730, 758, 756],
  [745, 724, 730, 758, 756],
  [749, 724, 730, 758, 756],
  [751, 724, 730, 758, 756],
  [753, 724, 730, 758, 756],
  [1798, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 724, 730, 758, 704, 756],
  [1844, 1846, 1848, 1850, 1852, 1854, 1856, 1858, 1860, 1862, 1864, 1870, 1876, 1888, 1820, 1792, 1790, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1898, 1804, 1806, 1808, 1810, 1814, 1816, 1818, 1802, 1822, 734, 722, 720, 718, 716, 714, 712, 710, 708, 706, 748, 736, 724, 730, 704],
  [1845, 1864, 1870, 1876, 1888, 1786, 1784, 1782, 1780, 1778, 1776, 1774, 1772, 1770, 1768, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1898, 1810, 1814, 754, 734, 728, 726, 724, 730, 758, 756]
]

def rowsAtPart190 : Array (List ℕ) := #[
  [1847, 1864, 1870, 1876, 1888, 1786, 1784, 1782, 1780, 1778, 1776, 1774, 1772, 1770, 1768, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1898, 1810, 1814, 754, 734, 728, 726, 724, 730, 758, 756],
  [1849, 1846, 1844, 1876, 1888, 1898],
  [1851, 1846, 1844, 1876, 1888, 1898],
  [1853, 1846, 1844, 1876, 1888, 1898],
  [1855, 1846, 1844, 1876, 1888, 1898],
  [1857, 1846, 1844, 1876, 1888, 1898],
  [1859, 1846, 1844, 1876, 1888, 1898],
  [1861, 1846, 1844, 1876, 1888, 1898],
  [1860, 1844, 704, 1846, 1848, 1850, 1852, 1854, 1856, 1858, 1864, 1870, 1876, 1888, 1820, 1792, 1790, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1898, 1804, 1806, 1808, 1810, 1814, 1816, 1818, 1802, 1822, 734, 722, 720, 718, 716, 714, 712, 710, 708, 706, 748, 736, 724, 730],
  [1864, 1870, 1876, 1888, 1820, 1792, 1790, 1786, 1784, 1782, 1780, 1778, 1776, 1774, 1772, 1770, 1768, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1898, 1804, 1806, 1808, 1810, 1814, 1816, 1818, 724, 730, 758, 704, 756],
  [1865, 1876, 1888, 1898],
  [1864, 1876, 756, 1888, 1820, 1792, 1790, 1786, 1784, 1782, 1780, 1778, 1776, 1774, 1772, 1770, 1768, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1898, 1804, 1806, 1808, 1810, 1814, 1816, 1818, 724, 730, 758, 704],
  [1876, 1888, 1820, 1792, 1790, 1786, 1784, 1782, 1780, 1778, 1776, 1774, 1772, 1770, 1768, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1898, 1804, 1806, 1808, 1810, 1814, 1816, 1818, 724, 730, 758, 704, 756],
  [1975, 1877, 1800, 1792, 1790, 1770, 1768, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1898, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1802, 734, 722, 720, 718, 716, 714, 712, 710, 708, 724, 730, 758, 756],
  [1907, 1918, 1920, 1922, 1942, 1944, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1974],
  [1909, 1914, 1906, 1920, 1922, 1942, 1944, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1974],
  [1911, 1914, 1906, 1920, 1922, 1942, 1944, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1974],
  [1914, 1916, 1918, 1920, 1922, 1942, 1944, 1948, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1877, 1800, 1792, 1790, 1770, 1768, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1898, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1802, 734, 722, 720, 718, 716, 714, 712, 710, 708, 724, 730, 758, 756],
  [1915, 1918, 1920, 1922, 1942, 1944, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1974],
  [1918, 1920, 1922, 1942, 1944, 1948, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1877, 1800, 1792, 1790, 1770, 1768, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1898, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1802, 734, 722, 720, 718, 716, 714, 712, 710, 708, 724, 730, 758, 756]
]

def rowsAtPart191 : Array (List ℕ) := #[
  [1920, 1922, 1942, 1944, 1948, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1877, 1800, 1792, 1790, 1770, 1768, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1898, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1802, 734, 722, 720, 718, 716, 714, 712, 710, 708, 724, 730, 758, 756],
  [1921, 1942, 1944, 1948, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1974, 1896, 1894, 1892, 1870, 1864, 1862, 1860, 1858, 1856, 1854, 1852, 1848, 1846, 1844, 1828, 1800, 1792, 1790, 1774, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1804, 1806, 1808, 1810, 1812, 1814, 1802, 1822, 754, 734, 722, 720, 718, 716, 714, 712, 708, 706, 752, 724, 730, 704, 756],
  [1942, 1944, 1948, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1877, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 724, 730, 758, 704, 756],
  [1943, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1974],
  [1945, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1974],
  [1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1877, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 724, 730, 758, 704, 756],
  [1955, 1970, 2051, 1974, 1892, 1890, 1886, 1884, 1882, 1880, 1878, 1870, 1868, 1828, 1888, 1799, 1818, 1822, 734, 728, 752, 750, 748, 744, 742, 740, 738, 746, 730],
  [2021, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2050],
  [2027, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2050],
  [1981, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2050],
  [2032, 2034, 2036, 2038, 2040, 2042, 2044, 1955, 1970, 1974, 1892, 1890, 1888, 1886, 1884, 1882, 1880, 1878, 1870, 1868, 1828, 1799, 1818, 1822, 734, 728, 752, 750, 748, 744, 742, 740, 738, 746, 730],
  [1215, 1727],
  [151],
  [117, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 2833],
  [119, 116, 122, 124, 126, 1727],
  [122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 2833, 1727],
  [123, 126, 142, 144, 146],
  [122, 126, 1727, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 2833],
  [127],
  [129, 122]
]

def rowsAtPart192 : Array (List ℕ) := #[
  [131, 122],
  [133, 122],
  [135, 122],
  [137, 122],
  [139, 122],
  [142, 144, 146, 148, 2833, 1727],
  [143],
  [145],
  [147],
  [123],
  [149],
  [2834, 2836, 2838, 2846, 2848, 2850, 2832, 2866, 2033],
  [2839, 2846, 2848, 2850, 2832],
  [2841, 2846, 2848, 2850, 2832],
  [2843, 2846, 2848, 2850, 2832],
  [2847, 2832, 2866, 2033],
  [2849, 2832, 2866, 2033],
  [2851, 2848, 2846, 2832, 1718, 1708, 1706, 1704, 1702, 1700, 1698, 1696, 1694, 1692, 1678, 1674, 2816, 2858, 720, 718, 716, 714, 712, 710, 708, 706, 690, 684, 704, 730],
  [2834, 2850, 2832, 2866, 2033],
  [793, 804, 806, 808, 810, 812, 814, 816, 818, 820, 822, 824, 826, 828, 830, 832, 838, 856, 862, 864, 866, 868, 870, 872, 874, 876, 878, 2854, 2852, 2844, 2836, 2850, 2848, 2846, 2832]
]

def rowsAtPart193 : Array (List ℕ) := #[
  [807],
  [809],
  [811],
  [813],
  [815],
  [817],
  [819],
  [821],
  [823],
  [825],
  [827],
  [829],
  [831],
  [833],
  [784, 786, 788, 790, 796, 798, 766, 768, 772, 776, 778, 794, 792, 804, 2854, 2852, 2844, 2818, 2850, 2848, 2846, 2832, 1722, 1718, 1710, 1708, 1706, 1704, 1702, 1700, 1698, 1696, 1694, 1690, 1688, 1684, 1680, 1678, 1734, 1736, 1738],
  [785, 766, 768, 772, 776, 778, 804, 838, 856, 862, 864, 866, 868, 870, 872, 874, 876, 878, 2854, 2852, 2844, 2836, 2850, 2848, 2846, 2832],
  [787, 784, 768, 772, 776, 778, 804, 2854, 2852, 2844, 2818, 2850, 2848, 2846, 2832],
  [789, 784, 768, 772, 776, 778, 804, 2854, 2852, 2844, 2818, 2850, 2848, 2846, 2832],
  [791, 784, 768, 772, 776, 778, 804, 2854, 2852, 2844, 2818, 2850, 2848, 2846, 2832],
  [797, 784, 768, 772, 776, 778, 804, 2854, 2852, 2844, 2818, 2850, 2848, 2846, 2832]
]

def rowsAtPart194 : Array (List ℕ) := #[
  [766, 768, 772, 776, 778, 794, 804, 838, 856, 862, 864, 866, 868, 870, 872, 874, 876, 878, 2854, 2852, 2844, 2836, 2818, 2850, 2848, 2846, 2832, 1722, 1718, 1710, 1708, 1706, 1704, 1702, 1700, 1698, 1696, 1694, 1690, 1688, 1684, 1680, 1678, 1734, 1736, 1738],
  [768, 772, 776, 778, 794, 804, 838, 856, 862, 864, 866, 868, 870, 872, 874, 876, 878, 2854, 2852, 2844, 2836, 2818, 2850, 2848, 2846, 2832, 1722, 1718, 1710, 1708, 1706, 1704, 1702, 1700, 1698, 1696, 1694, 1690, 1688, 1684, 1680, 1678, 1734, 1736, 1738],
  [769, 804, 2844, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 2850, 2848, 2846, 2832],
  [776, 778, 794, 768, 804, 838, 856, 862, 864, 866, 868, 870, 872, 874, 876, 878, 2854, 2852, 2844, 2836, 2818, 2850, 2848, 2846, 2832, 1722, 1718, 1710, 1708, 1706, 1704, 1702, 1700, 1698, 1696, 1694, 1690, 1688, 1684, 1680, 1678, 1734, 1736, 1738],
  [777, 804, 2844, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 2850, 2848, 2846, 2832],
  [779, 804, 2844, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 2850, 2848, 2846, 2832],
  [804, 838, 856, 862, 864, 866, 868, 870, 872, 874, 876, 878, 2854, 2852, 2844, 2836, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 2850, 2848, 2846, 2832, 1722, 1718, 1710, 1708, 1706, 1704, 1702, 1700, 1698, 1696, 1694, 1690, 1688, 1684, 1680, 1678, 1734, 1736, 1738],
  [805, 1727, 1734, 1736, 1738],
  [799, 772, 784, 778, 776, 768, 804, 2854, 2852, 2844, 2818, 2850, 2848, 2846, 2832],
  [785, 856, 842, 838, 864, 866, 868, 870, 872, 874, 876, 878, 920, 922, 924, 926, 928, 930, 934, 956, 958, 960, 962, 964, 966, 968, 970, 972, 974, 976, 978, 980, 982, 984, 1063, 778, 776, 768, 804, 2854, 2852, 2844, 2836, 2818, 2850, 2848, 2846, 2832],
  [795, 2835, 804, 2846, 2848, 2850, 2832],
  [774, 772, 784, 2835, 804, 2846, 2848, 2850, 2832],
  [772, 784, 2835, 1727, 2846, 2848, 2850, 2832],
  [784, 2835, 1727, 2846, 2848, 2850, 2832],
  [865, 878, 792, 790, 788, 774, 772, 770, 766, 778, 776, 768, 2854, 2852, 2836, 804, 2846, 2848, 2850, 2832],
  [871, 838, 856, 862, 864, 878, 800, 798, 796, 792, 774, 772, 770, 794, 778, 776, 768, 2856, 2854, 2836, 2818, 2866, 2033, 2842, 2840, 2838, 2832],
  [873, 838, 856, 862, 864, 878, 800, 798, 796, 792, 774, 772, 770, 794, 778, 776, 768, 2856, 2854, 2836, 2818, 2866, 2033, 2842, 2840, 2838, 2832],
  [875, 872, 870, 862, 868, 864, 1727],
  [838, 856, 862, 868, 878, 2866, 2033, 1727, 2846, 2848, 2850, 2832],
  [839, 862, 868, 864, 1727]
]

def rowsAtPart195 : Array (List ℕ) := #[
  [862, 868, 878, 2866, 2033, 1727, 2846, 2848, 2850, 2832],
  [959, 962],
  [691, 704, 730],
  [685, 704, 730],
  [711, 704, 730],
  [915, 912, 940, 918, 944, 942, 946, 948, 958],
  [691, 730],
  [685, 730],
  [1675, 1678, 1718],
  [2817, 2818, 2846, 2848],
  [2859, 2818, 2846, 2848],
  [711, 730],
  [713, 730],
  [715, 730],
  [717, 730],
  [719, 730],
  [718, 710, 914, 1678, 2816, 1674, 712, 716, 730, 2858, 690, 918, 940, 942, 944, 946, 948, 958, 912, 684, 1698, 1700, 1702, 1704, 1706, 1708, 1718, 714, 2818, 2838, 2840, 2842, 2844, 2846, 2848],
  [730, 2838, 1698, 1700, 1702, 1704, 1706, 1708, 1678, 1718, 2842, 2844, 2840, 2818, 912, 940, 918, 944, 942, 946, 948, 958, 2846, 2848],
  [1009, 1020, 1030, 1062],
  [201, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 731]
]

def rowsAtPart196 : Array (List ℕ) := #[
  [203, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 731],
  [178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 731],
  [179, 226],
  [181, 226],
  [183, 226],
  [185, 226],
  [187, 226],
  [189, 226],
  [191, 226],
  [193, 226],
  [195, 226],
  [731],
  [691],
  [685],
  [711],
  [713],
  [715],
  [717],
  [719],
  [2839, 2846, 2848]
]

def rowsAtPart197 : Array (List ℕ) := #[
  [1699, 1678],
  [1701, 1678],
  [1703, 1678],
  [1705, 1678],
  [1707, 1678],
  [1709, 1678],
  [1981, 2032],
  [2023, 1976, 2032],
  [2817],
  [1675, 1718],
  [1981],
  [2023, 1976],
  [2859],
  [1976, 2866, 1726, 1718, 738],
  [1799, 1892, 1828, 1870, 1888, 1955, 1818, 758, 756, 736, 740, 742, 744, 748, 750, 752, 704, 1977, 738],
  [1804, 1806, 1808, 1810, 1814, 1816, 1800, 1756, 1754, 1760, 1758, 1762, 1764, 1766, 1790, 1798, 1818, 1802, 1822, 724, 722, 720, 708, 758, 756, 744, 748, 704],
  [1805, 1776, 1778, 1780, 1782, 1784, 1786, 1774, 1756, 1754, 1760, 1758, 1762, 1764, 1766, 1798, 758, 756, 736, 740, 742, 744, 748, 750, 752, 704, 738],
  [1807, 1776, 1778, 1780, 1782, 1784, 1786, 1774, 1756, 1754, 1760, 1758, 1762, 1764, 1766, 1798, 758, 756, 736, 740, 742, 744, 748, 750, 752, 704, 738],
  [1809, 1814, 1816, 1800, 1806, 1804, 1756, 1754, 1760, 1758, 1762, 1764, 1766, 1790, 1798, 1818, 1802, 1822, 724, 722, 720, 708, 746, 744, 748],
  [1814, 1816, 1800, 1806, 1804, 1756, 1754, 1760, 1758, 1762, 1764, 1766, 1790, 1798, 1818, 1802, 1822, 724, 722, 720, 708, 758, 756, 744, 748, 704]
]

def rowsAtPart198 : Array (List ℕ) := #[
  [1815, 1776, 1778, 1780, 1782, 1784, 1786, 1774, 1756, 1754, 1760, 1758, 1762, 1764, 1766, 1798, 758, 756, 736, 740, 742, 744, 748, 750, 752, 704, 738],
  [1817, 1776, 1778, 1780, 1782, 1784, 1786, 1774, 1756, 1754, 1760, 1758, 1762, 1764, 1766, 1798, 758, 756, 736, 740, 742, 744, 748, 750, 752, 704, 738],
  [1777, 1760, 1758, 1762, 1764, 1766, 1790, 1798, 1818, 1802, 1822],
  [1805, 1756, 1754, 1776, 1760, 1758, 1762, 1764, 1766, 1798, 758, 756, 736, 740, 742, 744, 748, 750, 752, 704, 738],
  [1807, 1756, 1754, 1776, 1760, 1758, 1762, 1764, 1766, 1798, 758, 756, 736, 740, 742, 744, 748, 750, 752, 704, 738],
  [1815, 1756, 1754, 1776, 1760, 1758, 1762, 1764, 1766, 1798, 758, 756, 736, 740, 742, 744, 748, 750, 752, 704, 738],
  [1817, 1756, 1754, 1776, 1760, 1758, 1762, 1764, 1766, 1798, 758, 756, 736, 740, 742, 744, 748, 750, 752, 704, 738],
  [1756, 1754, 1760, 1758, 1762, 1764, 1766, 1798, 1818, 758, 756, 736, 740, 742, 744, 748, 750, 752, 704, 738],
  [1757, 1760, 1758, 1762, 1764, 1766, 1790, 1798, 1818, 1802, 1822],
  [1760, 1758, 1762, 1764, 1766, 1798, 1818, 758, 756, 736, 740, 742, 744, 748, 750, 752, 704, 738],
  [1761, 1762, 1764, 1766, 1790, 1798, 1818, 1802, 1822],
  [1762, 1764, 1766, 1798, 1818, 758, 756, 736, 740, 742, 744, 748, 750, 752, 704, 738],
  [1763, 1790, 1798, 1818, 1802, 1822],
  [1765, 1790, 1798, 1818, 1802, 1822],
  [1798, 1818, 758, 756, 736, 740, 742, 744, 748, 750, 752, 704, 738],
  [1888, 1955, 1818, 1977, 758, 756, 736, 740, 742, 744, 748, 750, 752, 704, 738],
  [1889, 1799, 1822, 754, 734, 728, 756, 736, 740, 742, 744, 752, 738],
  [1922, 1928, 1930, 1932, 1936, 1938, 1926, 1912, 1934, 1908, 1910, 1916, 1906, 1914, 1918, 1948, 1974, 1896, 1894, 1892, 1890, 1886, 1884, 1882, 1880, 1878, 1870, 1868, 1866, 1864, 1844, 1828, 1954, 1888, 1898, 1800, 1786, 1784, 1782, 1780, 1778, 1776, 1774, 1772, 1770, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1977, 754, 734, 728, 726, 724, 758, 756, 740, 742, 744, 748, 750, 752, 704, 738],
  [1923, 1954, 1877, 1816, 1814, 1812, 1810, 1808, 1806, 1804, 1818, 724, 758, 756, 704],
  [1929, 1908, 1910, 1916, 1906, 1914, 1918, 1922, 1974, 1954]
]

def rowsAtPart199 : Array (List ℕ) := #[
  [1931, 1908, 1910, 1916, 1906, 1914, 1918, 1922, 1974, 1954],
  [1933, 1908, 1910, 1916, 1906, 1914, 1918, 1922, 1974, 1954],
  [1937, 1908, 1910, 1916, 1906, 1914, 1918, 1922, 1974, 1954],
  [1939, 1908, 1910, 1916, 1906, 1914, 1918, 1922, 1974, 1954],
  [1927, 1908, 1910, 1916, 1906, 1914, 1918, 1922, 1974, 1954],
  [1913, 1908, 1910, 1916, 1906, 1914, 1918, 1922, 1974, 1954],
  [1912, 1928, 1922, 738, 1930, 1932, 1936, 1938, 1926, 1908, 1910, 1916, 1906, 1914, 1918, 1948, 1974, 1896, 1894, 1892, 1890, 1886, 1884, 1882, 1880, 1878, 1870, 1868, 1866, 1864, 1844, 1828, 1954, 1888, 1898, 1800, 1786, 1784, 1782, 1780, 1778, 1776, 1774, 1772, 1770, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1977, 754, 734, 728, 726, 724, 758, 756, 740, 742, 744, 748, 750, 752, 704],
  [1908, 1910, 1916, 1906, 1914, 1918, 1948, 1922, 1974, 1896, 1894, 1892, 1890, 1886, 1884, 1882, 1880, 1878, 1870, 1868, 1866, 1864, 1844, 1828, 1954, 1888, 1898, 1800, 1786, 1784, 1782, 1780, 1778, 1776, 1774, 1772, 1770, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1977, 754, 734, 728, 726, 724, 758, 756, 740, 742, 744, 748, 750, 752, 704, 738],
  [1909, 1906, 1914, 1922, 1974, 1954],
  [1911, 1906, 1914, 1922, 1974, 1954],
  [1910, 1908, 738, 1906, 1914, 1918, 1948, 1922, 1974, 1896, 1894, 1892, 1890, 1886, 1884, 1882, 1880, 1878, 1870, 1868, 1866, 1864, 1844, 1828, 1954, 1888, 1898, 1800, 1786, 1784, 1782, 1780, 1778, 1776, 1774, 1772, 1770, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1977, 754, 734, 728, 726, 724, 758, 756, 740, 742, 744, 748, 750, 752, 704],
  [1906, 1914, 1918, 1948, 1922, 1974, 1896, 1894, 1892, 1890, 1886, 1884, 1882, 1880, 1878, 1870, 1868, 1866, 1864, 1844, 1828, 1954, 1888, 1898, 1800, 1786, 1784, 1782, 1780, 1778, 1776, 1774, 1772, 1770, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1977, 754, 734, 728, 726, 724, 758, 756, 740, 742, 744, 748, 750, 752, 704, 738],
  [1907, 1918, 1922, 1974, 1954],
  [1906, 1918, 738, 1948, 1922, 1974, 1896, 1894, 1892, 1890, 1886, 1884, 1882, 1880, 1878, 1870, 1868, 1866, 1864, 1844, 1828, 1954, 1888, 1898, 1800, 1786, 1784, 1782, 1780, 1778, 1776, 1774, 1772, 1770, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1977, 754, 734, 728, 726, 724, 758, 756, 740, 742, 744, 748, 750, 752, 704],
  [1918, 1948, 1922, 1974, 1896, 1894, 1892, 1890, 1886, 1884, 1882, 1880, 1878, 1870, 1868, 1866, 1864, 1844, 1828, 1954, 1888, 1898, 1800, 1786, 1784, 1782, 1780, 1778, 1776, 1774, 1772, 1770, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1977, 754, 734, 728, 726, 724, 758, 756, 740, 742, 744, 748, 750, 752, 704, 738],
  [1919, 1922, 1974, 1954],
  [1818, 1977, 758, 756, 736, 740, 742, 744, 748, 750, 752, 704, 738],
  [1819, 758, 756, 736, 740, 742, 744, 748, 750, 752, 704, 738],
  [1949, 1922, 1954, 1974],
  [1961, 1966, 1968, 1956, 1958, 1970, 1910, 1908, 1914, 1948, 1906, 1918, 1954, 1974, 1886, 1884, 1870, 1864, 1862, 1860, 1858, 1856, 1854, 1852, 1848, 1846, 1844, 1828, 1888, 1820, 1816, 1814, 1806, 1804, 1800, 1792, 1790, 1774, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1818, 1802, 1822, 734, 724, 722, 720, 708, 706, 746, 744, 748, 704]
]

def rowsAtPart200 : Array (List ℕ) := #[
  [1963, 1966, 1968, 1956, 1958, 1970, 1910, 1908, 1914, 1948, 1906, 1918, 1954, 1974, 1886, 1884, 1870, 1864, 1862, 1860, 1858, 1856, 1854, 1852, 1848, 1846, 1844, 1828, 1888, 1820, 1816, 1814, 1806, 1804, 1800, 1792, 1790, 1774, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1818, 1802, 1822, 734, 724, 722, 720, 708, 706, 746, 744, 748, 704],
  [1966, 1968, 1956, 1958, 1970, 1914, 1954, 1974, 1877, 1888, 1820, 1816, 1814, 1812, 1810, 1808, 1806, 1804, 1800, 1792, 1790, 1774, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1818, 1802, 734, 724, 722, 720, 708, 706, 758, 756, 744, 748, 704],
  [1967, 1956, 1958, 1970, 1910, 1908, 1914, 1948, 1906, 1918, 1954, 1974, 1892, 1890, 1870, 1864, 1862, 1860, 1858, 1856, 1854, 1852, 1848, 1846, 1844, 1828, 1888, 1820, 1810, 1808, 1806, 1804, 1800, 1792, 1790, 1774, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1818, 1802, 1822, 734, 724, 722, 720, 708, 706, 748, 750, 752, 704],
  [1956, 1958, 1970, 1914, 1954, 1974, 1877, 1888, 1820, 1816, 1814, 1812, 1810, 1808, 1806, 1804, 1800, 1792, 1790, 1774, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1818, 1802, 754, 734, 724, 722, 720, 708, 706, 758, 756, 744, 748, 750, 752, 704],
  [1957, 1970, 1910, 1908, 1914, 1948, 1906, 1918, 1954, 1974, 1884, 1882, 1880, 1870, 1864, 1862, 1860, 1858, 1856, 1854, 1852, 1848, 1846, 1844, 1828, 1820, 1816, 1814, 1812, 1810, 1800, 1792, 1790, 1774, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1818, 1802, 1822, 734, 724, 722, 720, 708, 706, 740, 742, 744, 704],
  [1970, 1914, 1954, 1974, 1877, 1888, 1820, 1816, 1814, 1812, 1810, 1808, 1806, 1804, 1800, 1792, 1790, 1774, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1818, 1802, 754, 734, 724, 722, 720, 708, 706, 758, 756, 740, 742, 744, 748, 750, 752, 704],
  [1914, 1954, 1974, 1877, 1888, 1820, 1816, 1814, 1812, 1810, 1808, 1806, 1804, 1800, 1792, 1790, 1774, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1818, 1802, 754, 734, 724, 722, 720, 708, 706, 758, 756, 740, 742, 744, 748, 750, 752, 704],
  [1954, 1974, 1877, 1888, 1820, 1816, 1814, 1812, 1810, 1808, 1806, 1804, 1800, 1792, 1790, 1774, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1818, 1802, 754, 734, 724, 722, 720, 708, 706, 758, 756, 740, 742, 744, 748, 750, 752, 704],
  [2035, 2040, 2042, 2044, 2032, 2050, 1962, 1960, 1958, 1948, 1942, 1940, 1938, 1936, 1934, 1932, 1930, 1928, 1926, 1924, 1922, 1920, 1918, 1916, 1914, 1912, 1910, 1908, 1906, 1896, 1894, 1892, 1890, 1880, 1878, 1870, 1868, 1828, 2022, 1888, 1898, 1810, 1808, 1806, 1800, 1790, 1788, 1786, 1784, 1782, 1780, 1778, 1776, 1774, 1772, 1770, 1768, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 754, 734, 728, 758, 756, 740, 748, 750, 752, 738],
  [2037, 2040, 2042, 2044, 2032, 2050, 1962, 1960, 1958, 1948, 1942, 1940, 1938, 1936, 1934, 1932, 1930, 1928, 1926, 1924, 1922, 1920, 1918, 1916, 1914, 1912, 1910, 1908, 1906, 1896, 1894, 1892, 1890, 1880, 1878, 1870, 1868, 1828, 2022, 1888, 1898, 1810, 1808, 1806, 1800, 1790, 1788, 1786, 1784, 1782, 1780, 1778, 1776, 1774, 1772, 1770, 1768, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 754, 734, 728, 758, 756, 740, 748, 750, 752, 738],
  [2040, 2042, 2044, 2032, 1955, 1974, 1896, 1894, 1892, 1890, 1886, 1884, 1882, 1880, 1878, 1870, 1868, 1828, 2022, 1888, 1898, 1799, 1818, 1822, 754, 734, 728, 758, 756, 740, 742, 744, 748, 750, 752, 738],
  [2041, 2044, 2032, 2050, 1966, 1964, 1962, 1948, 1942, 1940, 1938, 1936, 1934, 1932, 1930, 1928, 1926, 1924, 1922, 1920, 1918, 1916, 1914, 1912, 1910, 1908, 1906, 1896, 1894, 1892, 1884, 1882, 1880, 1878, 1870, 1868, 1828, 2022, 1898, 1814, 1812, 1810, 1800, 1790, 1788, 1786, 1784, 1782, 1780, 1778, 1776, 1774, 1772, 1770, 1768, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 754, 734, 728, 758, 756, 740, 742, 744, 752, 738],
  [2044, 2032, 1955, 1974, 1896, 1894, 1892, 1890, 1886, 1884, 1882, 1880, 1878, 1870, 1868, 1828, 2022, 1888, 1898, 1799, 1818, 1822, 754, 734, 728, 758, 756, 740, 742, 744, 748, 750, 752, 738],
  [2032, 1955, 1974, 1896, 1894, 1892, 1890, 1886, 1884, 1882, 1880, 1878, 1870, 1868, 1828, 2022, 1888, 1898, 1799, 1818, 1822, 754, 734, 728, 758, 756, 740, 742, 744, 748, 750, 752, 738],
  [2833, 1727],
  [2867],
  [863, 984, 982, 980, 978, 976, 974, 972, 970, 968, 966, 964, 962, 960, 956, 954, 952, 934, 940, 958, 802, 800, 788, 786, 2844, 2836, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 2850, 2848, 2846, 804, 2832],
  [878, 862, 2850, 1727, 2033, 1976],
  [940, 918, 944, 942, 946, 948, 958, 2850, 1727, 1678, 2033, 1976],
  [862, 2850, 1727, 1718, 1678, 2033, 1976]
]

def rowsAtPart201 : Array (List ℕ) := #[
  [1298, 1300, 1302, 1304, 1306, 1308, 1310, 1312, 1316, 1320, 1322, 1330, 1332, 1334, 1031, 941, 944, 946, 958, 874, 872, 866, 864, 856, 854, 852, 850, 848, 846, 844, 842, 838, 802, 800, 792, 786, 794, 2836, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 2842, 2840, 2850, 2848, 804, 2832],
  [75, 1299, 1330, 1332, 1334],
  [9, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 46, 48, 52, 54, 56, 58, 60, 62, 64, 72, 74, 1342, 1336, 1296, 1300, 1302, 1304, 1330, 1332, 1334],
  [14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 46, 48, 52, 54, 56, 58, 60, 62, 64, 72, 74, 1362, 1360, 1358, 1342, 1340, 1338, 1336, 1296, 1300, 1302, 1304, 1306, 1308, 1310, 1330, 1332, 1334],
  [15, 20, 22, 24, 26, 28, 30, 32, 34, 52, 54, 56, 58, 60, 62, 64, 72, 1299, 1304, 1306, 1308, 1310, 1330, 1332, 1334],
  [17, 20, 22, 24, 26, 28, 30, 32, 34, 52, 54, 56, 58, 60, 62, 64, 72, 1299, 1304, 1306, 1308, 1310, 1330, 1332, 1334],
  [16, 14, 1334, 20, 22, 24, 26, 28, 30, 32, 34, 46, 48, 52, 54, 56, 58, 60, 62, 64, 72, 74, 1362, 1360, 1358, 1342, 1340, 1338, 1336, 1296, 1300, 1302, 1304, 1306, 1308, 1310, 1330, 1332],
  [20, 22, 24, 26, 28, 30, 32, 34, 46, 48, 52, 54, 56, 58, 60, 62, 64, 72, 1299, 1300, 1302, 1304, 1306, 1308, 1310, 1330, 1332, 1334],
  [25, 46, 48, 52, 54, 56, 58, 60, 62, 64],
  [63, 60, 58, 56, 54, 52],
  [65, 60, 58, 56, 54, 52],
  [73, 60, 58, 56, 54, 52],
  [21, 48, 60, 58, 56, 54, 52],
  [23, 48, 60, 58, 56, 54, 52],
  [1313, 1306, 1308, 1310, 1298, 1300, 1304, 1330, 1332, 1334],
  [1317, 1306, 1308, 1310, 1298, 1300, 1304, 1330, 1332, 1334],
  [1321, 1306, 1308, 1310, 1298, 1300, 1304, 1330, 1332, 1334],
  [1320, 1306, 1302, 1304, 1300, 1298, 1310, 1308, 2832, 1312, 1316, 1330, 1332, 1334, 1031, 941, 944, 946, 958, 874, 872, 866, 864, 856, 854, 852, 850, 848, 846, 844, 842, 838, 802, 800, 792, 786, 794, 2836, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 2842, 2840, 2850, 2848, 804],
  [1306, 1308, 1310, 1298, 1300, 1302, 1304, 1330, 1332, 1334, 1031, 941, 944, 946, 958, 874, 872, 866, 864, 856, 854, 852, 850, 848, 846, 844, 842, 838, 802, 800, 792, 786, 794, 2836, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 2842, 2840, 2850, 2848, 804, 2832],
  [1308, 1310, 2832, 1298, 1300, 1302, 1304, 1330, 1332, 1334, 1031, 941, 944, 946, 958, 874, 872, 866, 864, 856, 854, 852, 850, 848, 846, 844, 842, 838, 802, 800, 792, 786, 794, 2836, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 2842, 2840, 2850, 2848, 804]
]

def rowsAtPart202 : Array (List ℕ) := #[
  [1309, 1298, 1300, 1330, 1332, 1334],
  [1301, 1330, 1332, 1334, 2856, 2854, 2852, 2818, 2850, 2848, 728, 726, 722, 720, 724],
  [1331, 1722, 1690, 1688, 1684, 1680, 1718, 1678],
  [1335, 1722, 1690, 1688, 1684, 1680, 1718, 1678],
  [1338, 1296, 1310, 1308, 1298, 1304, 1300, 2856, 2854, 2852, 2818, 2850, 2848, 1722, 1690, 1688, 1684, 1680, 1718, 1678, 728, 726, 722, 720, 724],
  [1296, 1310, 1308, 1298, 1304, 1300, 2856, 2854, 2852, 2818, 2850, 2848, 1722, 1690, 1688, 1684, 1680, 1718, 1678, 728, 726, 722, 720, 724],
  [999, 996, 1004, 1006, 1024, 1026, 994, 1018, 1030, 1062],
  [1001, 996, 1004, 1006, 1024, 1026, 994, 1018, 1030, 1062],
  [996, 1004, 1006, 1024, 1026, 994, 990, 1018, 1008, 1012, 1322, 1320, 1316, 1312, 1306, 1302, 1294, 1310, 1308, 1298, 1304, 1300, 1030, 1062, 984, 982, 980, 978, 976, 974, 972, 970, 968, 966, 964, 962, 960, 956, 954, 952, 934, 944, 946, 958, 1330, 874, 872, 866, 864, 856, 854, 852, 850, 848, 846, 844, 842, 838, 802, 800, 792, 786, 794, 2836, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 2842, 2840, 2850, 2848, 804, 2832],
  [997, 1024, 1026, 994, 990, 1018, 1008, 1012, 1030, 941, 958, 878, 876, 874, 872, 870, 868, 866, 864, 856, 842, 838, 786, 774, 772, 770, 778, 776, 768, 2854, 2852, 2844, 2836, 2818, 2850, 2848, 2846, 804, 2832],
  [1005, 1024, 1026, 994, 990, 1018, 1008, 1012, 1030, 941, 958, 878, 876, 874, 872, 870, 868, 866, 864, 856, 842, 838, 786, 774, 772, 770, 778, 776, 768, 2854, 2852, 2844, 2836, 2818, 2850, 2848, 2846, 804, 2832],
  [1024, 1026, 994, 990, 1018, 1008, 1012, 1322, 1320, 1316, 1312, 1306, 1302, 1294, 1310, 1308, 1298, 1304, 1300, 1030, 1062, 941, 944, 946, 958, 1330, 878, 876, 874, 872, 870, 868, 866, 864, 856, 854, 852, 850, 848, 846, 844, 842, 838, 802, 800, 792, 786, 774, 772, 770, 794, 2854, 2852, 2844, 2836, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 2850, 2848, 2846, 804, 2832],
  [1025, 990, 1018, 1008, 1012, 1030, 984, 982, 980, 978, 976, 974, 972, 970, 968, 964, 962, 960, 952, 950, 934, 930, 928, 926, 924, 922, 920, 918, 944, 946, 948, 958, 890, 880, 878, 866, 864, 856, 838, 800, 798, 796, 792, 786, 774, 772, 770, 766, 778, 776, 768, 794, 2856, 2854, 2836, 2842, 2840, 2832, 2020, 2018, 2006, 2004, 2000, 1996, 1976],
  [1027, 990, 1018, 1008, 1012, 1030, 984, 982, 980, 978, 976, 974, 972, 970, 968, 964, 962, 960, 952, 950, 934, 930, 928, 926, 924, 922, 920, 918, 944, 946, 948, 958, 890, 880, 878, 866, 864, 856, 838, 800, 798, 796, 792, 786, 774, 772, 770, 766, 778, 776, 768, 794, 2856, 2854, 2836, 2842, 2840, 2832, 2020, 2018, 2006, 2004, 2000, 1996, 1976],
  [990, 1018, 1008, 1012, 1322, 1320, 1316, 1312, 1306, 1302, 1294, 1310, 1308, 1298, 1304, 1300, 1030, 1062, 941, 918, 944, 946, 948, 958, 1330, 890, 880, 878, 876, 874, 872, 870, 868, 866, 864, 856, 854, 852, 850, 848, 846, 844, 842, 838, 802, 800, 798, 796, 792, 786, 774, 772, 770, 766, 794, 2856, 2854, 2852, 2844, 2836, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 2850, 2848, 2846, 804, 2832, 2020, 2018, 2006, 2004, 2000, 1996, 1976],
  [1018, 1008, 1976, 1012, 1322, 1320, 1316, 1312, 1306, 1302, 1294, 1310, 1308, 1298, 1304, 1300, 1030, 1062, 941, 918, 944, 946, 948, 958, 1330, 890, 880, 878, 876, 874, 872, 870, 868, 866, 864, 856, 854, 852, 850, 848, 846, 844, 842, 838, 802, 800, 798, 796, 792, 786, 774, 772, 770, 766, 794, 2856, 2854, 2852, 2844, 2836, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 2850, 2848, 2846, 804, 2832, 2020, 2018, 2006, 2004, 2000, 1996],
  [1008, 1012, 1322, 1320, 1316, 1312, 1306, 1302, 1294, 1310, 1308, 1298, 1304, 1300, 1086, 1090, 1098, 1100, 1102, 1104, 1110, 1112, 1114, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 1142, 1160, 1164, 1168, 1182, 1184, 1194, 1238, 1242, 1246, 1252, 1254, 1256, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1030, 1062, 941, 918, 944, 942, 946, 948, 958, 1330, 890, 880, 878, 876, 874, 872, 870, 868, 866, 864, 856, 854, 852, 850, 848, 846, 844, 842, 838, 802, 800, 798, 796, 792, 790, 786, 774, 772, 770, 766, 794, 2856, 2854, 2852, 2844, 2836, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 2850, 2848, 2846, 804, 2832, 2020, 2018, 2008, 2006, 2004, 2000, 1996, 1994, 1992, 1990, 1988, 1986, 1984, 1982, 1976],
  [1009, 1030, 1062],
  [1013, 1030, 1062],
  [1310, 1308, 1298, 1304, 1300, 1086, 1090, 1098, 1100, 1102, 1104, 1110, 1112, 1114, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 1142, 1160, 1164, 1168, 1182, 1184, 1194, 1238, 1242, 1246, 1252, 1254, 1256, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1030, 1062, 941, 918, 944, 942, 946, 948, 958, 890, 880, 878, 876, 874, 872, 870, 868, 866, 864, 856, 854, 852, 850, 848, 846, 844, 842, 838, 802, 800, 798, 796, 792, 790, 786, 774, 772, 770, 766, 794, 2856, 2854, 2852, 2844, 2836, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 2850, 2848, 2846, 804, 2832, 1722, 1690, 1688, 1684, 1680, 1718, 1678, 2020, 2018, 2008, 2006, 2004, 2000, 1996, 1994, 1992, 1990, 1988, 1986, 1984, 1982, 728, 726, 722, 720, 1976, 724]
]

def rowsAtPart203 : Array (List ℕ) := #[
  [1311, 1298, 1334, 1330, 2856, 2854, 2852, 2818, 2850, 2848, 728, 726, 722, 720, 724],
  [1305, 1334, 1330, 2856, 2854, 2852, 2818, 2850, 2848, 728, 726, 722, 720, 724],
  [1301, 1334, 1330, 2856, 2854, 2852, 2818, 2850, 2848, 728, 726, 722, 720, 724],
  [1019, 1012, 1008, 1099, 1104, 1110, 1112, 1114, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 790, 870, 792, 846, 802, 786, 800, 838, 856, 804, 941, 958, 864, 850, 854, 844, 848, 852, 872, 874, 842, 2033, 2818, 2850, 2832, 2848],
  [1298, 1332, 1018, 1030, 1722, 1690, 1688, 1684, 1680, 1718, 890, 880, 798, 796, 770, 766, 774, 772, 1062, 876, 870, 878, 868, 792, 846, 802, 786, 800, 838, 856, 794, 804, 941, 958, 864, 850, 854, 844, 848, 852, 872, 874, 842, 866, 2844, 2836, 2830, 2828, 2826, 2824, 2822, 2820, 2846, 1678, 2020, 2018, 2006, 2004, 2000, 1996, 726, 722, 1976, 724, 2852, 2856, 2854, 728, 720, 2818, 2850, 2832, 2848, 1304, 1300],
  [1333, 1722, 1690, 1688, 1684, 1680, 1718, 1678, 726, 722, 724, 2852, 2856, 2854, 728, 720, 2818, 2850, 2848, 1304, 1300],
  [1718, 726, 722, 724, 720, 1018, 1298, 1678, 738, 2006, 2004, 2000, 2018, 1996, 2020, 774, 772, 1976, 1062, 876, 870, 878, 868, 792, 846, 802, 786, 800, 838, 856, 804, 941, 958, 864, 850, 854, 844, 848, 852, 872, 874, 842, 866, 2846, 2852, 2856, 2854, 728, 2818, 2850, 2832, 2848, 1304, 1300],
  [1719, 1678],
  [727, 738],
  [1719],
  [1675],
  [723, 738],
  [725, 738],
  [721, 738],
  [747],
  [735, 732, 738, 728],
  [737, 724],
  [705, 724],
  [735, 732, 738],
  [741, 724]
]

def rowsAtPart204 : Array (List ℕ) := #[
  [743, 724],
  [745, 724],
  [749, 724],
  [751, 724],
  [753, 724],
  [732, 738],
  [1096, 1106, 1108, 1090, 1086, 1104, 1110, 1112, 1114, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 1019, 941, 958, 738],
  [1143, 1182, 1184, 1146, 1148, 1152, 1154, 1156, 1158, 1214],
  [1161, 1182, 1184, 1146, 1148, 1152, 1154, 1156, 1158, 1214],
  [1165, 1182, 1184, 1146, 1148, 1152, 1154, 1156, 1158, 1214],
  [1182, 1184, 1194, 1238, 1242, 1246, 1252, 1254, 1256, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1097, 1090, 1086, 1104, 1110, 1112, 1114, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 1298, 941, 958, 738],
  [1183, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1727],
  [1185, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1727],
  [1195, 1184, 1182, 1146, 1148, 1152, 1154, 1156, 1158, 1214],
  [1239, 1252, 1254, 1256, 1262],
  [1243, 1252, 1254, 1256, 1262],
  [1242, 1238, 1182, 1184, 1194, 738, 1252, 1254, 1256, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1097, 1090, 1086, 1104, 1110, 1112, 1114, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 1298, 941, 958],
  [1252, 1254, 1256, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1097, 1090, 1086, 1104, 1110, 1112, 1114, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 1298, 941, 958, 738],
  [1176, 1178, 1180, 1186, 1144, 1253, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1184, 1182, 1146, 1148, 1152, 1154, 1156, 1158, 1097, 1108, 1090, 1086, 1098, 1110, 1112, 1114, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 1298, 941, 958, 738],
  [1177, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1097, 1090, 1086, 1104, 1110, 1112, 1114, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 1019, 941, 958, 738]
]

def rowsAtPart205 : Array (List ℕ) := #[
  [1179, 1097, 1042, 1032, 1030, 1022, 1020, 1012, 1008, 1006, 1004, 1002, 1000, 998, 996, 994, 990, 800, 798, 796, 790, 786, 2856, 2854, 2844, 2836, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 890, 880, 878, 870, 868, 864, 856, 854, 852, 850, 848, 846, 844, 842, 838, 2840, 2846, 2020, 2018, 2010, 2008, 2004, 2000, 1996, 1994, 1992, 1990, 1988, 1986, 1984, 1982, 1194, 1164, 1160, 1142, 2832, 1976, 1090, 1086, 1182, 1184, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1104, 1110, 1112, 1114, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958],
  [1181, 1097, 1042, 1032, 1030, 1022, 1020, 1012, 1008, 1006, 1004, 1002, 1000, 998, 996, 994, 990, 800, 798, 796, 790, 786, 2856, 2854, 2844, 2836, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 890, 880, 878, 870, 868, 864, 856, 854, 852, 850, 848, 846, 844, 842, 838, 2840, 2846, 2020, 2018, 2010, 2008, 2004, 2000, 1996, 1994, 1992, 1990, 1988, 1986, 1984, 1982, 1194, 1164, 1160, 1142, 2832, 1976, 1090, 1086, 1182, 1184, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1104, 1110, 1112, 1114, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958],
  [1097, 738, 1090, 1086, 1298, 1182, 1184, 1253, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1104, 1110, 1112, 1114, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958],
  [1107, 1096, 1098, 1710, 1708, 1706, 1704, 1702, 1690, 1688, 1686, 1684, 1682, 1680, 1678],
  [738, 1090, 1086, 1298, 1182, 1184, 1253, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1104, 1110, 1112, 1114, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958],
  [739],
  [727],
  [723],
  [725],
  [721],
  [732],
  [737],
  [705],
  [741],
  [743],
  [745],
  [749],
  [751],
  [753],
  [707]
]

def rowsAtPart206 : Array (List ℕ) := #[
  [709],
  [729],
  [735],
  [755],
  [757],
  [759],
  [1823],
  [1803],
  [1819],
  [1798],
  [1977],
  [1755],
  [1757],
  [1759],
  [1761],
  [1763],
  [1765],
  [1767],
  [1769],
  [1771]
]

def rowsAtPart207 : Array (List ℕ) := #[
  [1773],
  [1775],
  [1777],
  [1779],
  [1781],
  [1783],
  [1785],
  [1787],
  [1791],
  [1793],
  [1801],
  [1805],
  [1807],
  [1809],
  [1811],
  [1813],
  [1815],
  [1817],
  [1821],
  [1899]
]

def rowsAtPart208 : Array (List ℕ) := #[
  [1889],
  [2023],
  [1726],
  [1876],
  [1679],
  [1681],
  [1683],
  [1685],
  [1687],
  [1689],
  [1691],
  [1693],
  [1695],
  [1697],
  [1699],
  [1701],
  [1703],
  [1705],
  [1707],
  [1709]
]

def rowsAtPart209 : Array (List ℕ) := #[
  [1711],
  [1713],
  [1723],
  [1735],
  [1737],
  [1739],
  [1215],
  [2833],
  [805],
  [1829],
  [1869],
  [1871],
  [1879],
  [1881],
  [1883],
  [1885],
  [1887],
  [1891],
  [1893],
  [1895]
]

def rowsAtPart210 : Array (List ℕ) := #[
  [1897],
  [1975],
  [1331],
  [1335],
  [1954],
  [2032],
  [1983],
  [1985],
  [1987],
  [1989],
  [1991],
  [1993],
  [1995],
  [1997],
  [2001],
  [2005],
  [2007],
  [2009],
  [2011],
  [2019]
]

def rowsAtPart211 : Array (List ℕ) := #[
  [2021],
  [2847],
  [2849],
  [2839],
  [2851],
  [2841],
  [2843],
  [862],
  [2834],
  [839],
  [843],
  [845],
  [847],
  [849],
  [851],
  [853],
  [855],
  [857],
  [865],
  [867]
]

def rowsAtPart212 : Array (List ℕ) := #[
  [869],
  [871],
  [873],
  [875],
  [877],
  [879],
  [881],
  [891],
  [2819],
  [2821],
  [2823],
  [2825],
  [2827],
  [2829],
  [2831],
  [2837],
  [2845],
  [2853],
  [2855],
  [2857]
]

def rowsAtPart213 : Array (List ℕ) := #[
  [784],
  [795],
  [769],
  [777],
  [779],
  [1305],
  [1301],
  [767],
  [771],
  [773],
  [775],
  [787],
  [789],
  [791],
  [793],
  [797],
  [799],
  [801],
  [803],
  [1333]
]

def rowsAtPart214 : Array (List ℕ) := #[
  [1091, 1098, 1104, 1110, 1112, 1114],
  [1298, 1253, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1104, 1110, 1112, 1114, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958],
  [1087, 1104, 1110, 1112, 1114],
  [5, 18, 14, 16, 24, 48, 52, 54, 56, 58, 60, 1299],
  [47, 8, 10, 24, 48, 52, 54, 56, 58, 60, 1299],
  [18, 14, 16, 8, 10, 24, 48, 52, 54, 56, 58, 60, 1299],
  [19, 8, 10, 24, 48, 52, 54, 56, 58, 60, 1299],
  [15, 24, 48, 52, 54, 56, 58, 60, 1299],
  [17, 24, 48, 52, 54, 56, 58, 60, 1299],
  [18, 10, 24, 48, 52, 54, 56, 58, 60, 1299],
  [10, 24, 1299, 48, 52, 54, 56, 58, 60],
  [24, 48, 52, 54, 56, 58, 60, 1299],
  [48, 52, 54, 56, 58, 60, 1299],
  [52, 54, 56, 58, 60, 1299],
  [53, 74],
  [55, 74],
  [57, 74],
  [59, 74],
  [1299],
  [1311]
]

def rowsAtPart215 : Array (List ℕ) := #[
  [1309],
  [1296],
  [1295],
  [1303],
  [1307],
  [1313],
  [1317],
  [1321],
  [1323],
  [1325],
  [1224, 1226, 1228, 1230, 1232, 1234, 1260, 1246, 1238, 1242, 1168, 1252, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1180, 1178, 1176, 1164, 1160, 1142, 1182, 1146, 1118, 1108, 1082, 1080, 1078, 1076, 1074, 1072, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1090, 1098, 1086, 1110, 1112, 1114],
  [1225, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1097, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1090, 1104, 1110, 1112, 1114],
  [1227, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1097, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1090, 1104, 1110, 1112, 1114],
  [1229, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1097, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1090, 1104, 1110, 1112, 1114],
  [1231, 1097, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1090, 1104, 1110, 1112, 1114],
  [1233, 1097, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1090, 1104, 1110, 1112, 1114],
  [1235, 1097, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1090, 1104, 1110, 1112, 1114],
  [1261, 1097, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1090, 1104, 1110, 1112, 1114],
  [1247, 1260, 1234, 1232, 1230, 1228, 1226, 1224, 1252, 1262],
  [1239, 1252, 1262]
]

def rowsAtPart216 : Array (List ℕ) := #[
  [1096, 1108, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1098, 1104, 1110, 1112, 1114],
  [1243, 1252, 1262],
  [1108, 1262, 1264, 1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1098, 1104, 1110, 1112, 1114],
  [1109, 1098],
  [1149, 1118, 1082, 1080, 1078, 1076, 1074, 1072, 1070, 1108, 1090, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1086, 1110, 1112, 1114],
  [1151, 1118, 1082, 1080, 1078, 1076, 1074, 1072, 1070, 1108, 1090, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1086, 1110, 1112, 1114],
  [1153, 1118, 1082, 1080, 1078, 1076, 1074, 1072, 1070, 1108, 1090, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1086, 1110, 1112, 1114],
  [1155, 1118, 1082, 1080, 1078, 1076, 1074, 1072, 1070, 1108, 1090, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1086, 1110, 1112, 1114],
  [1157, 1118, 1082, 1080, 1078, 1076, 1074, 1072, 1070, 1108, 1090, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1086, 1110, 1112, 1114],
  [1159, 1118, 1082, 1080, 1078, 1076, 1074, 1072, 1070, 1108, 1090, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1086, 1110, 1112, 1114],
  [1263, 1266],
  [1262, 1266, 1108, 1158, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1114, 1148, 1150, 1152, 1154, 1156, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1098, 1104, 1110, 1112],
  [1266, 1268, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1146, 1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1104, 1110, 1112, 1114],
  [1267],
  [1263],
  [1269],
  [1273],
  [1275],
  [1277],
  [1279]
]

def rowsAtPart217 : Array (List ℕ) := #[
  [1281],
  [1283],
  [1285],
  [1287],
  [1289],
  [1116, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 941, 958, 1104, 1110, 1112, 1114],
  [1117, 1104, 1110, 1112, 1114],
  [1121, 1104, 1110, 1112, 1114],
  [1123, 1104, 1110, 1112, 1114],
  [1125, 1104, 1110, 1112, 1114],
  [1127, 1104, 1110, 1112, 1114],
  [1129, 1104, 1110, 1112, 1114],
  [1131, 1104, 1110, 1112, 1114],
  [1133, 1104, 1110, 1112, 1114],
  [1135, 1104, 1110, 1112, 1114],
  [1137, 1104, 1110, 1112, 1114],
  [943, 966, 956, 934, 964, 968, 970, 972, 974, 976, 978, 980, 982, 984, 960, 962, 940, 958],
  [967, 940, 958],
  [957, 940, 958],
  [935, 940, 958]
]

def rowsAtPart218 : Array (List ℕ) := #[
  [965, 940, 958],
  [969, 940, 958],
  [971, 940, 958],
  [973, 940, 958],
  [975, 940, 958],
  [977, 940, 958],
  [979, 940, 958],
  [981, 940, 958],
  [983, 940, 958],
  [985, 940, 958],
  [961, 940, 958],
  [963, 940, 958],
  [949, 940, 958],
  [947, 940, 958],
  [945, 940, 958],
  [962, 958, 966, 956, 934, 964, 968, 970, 972, 974, 976, 978, 980, 982, 984, 960, 940],
  [940, 958],
  [959],
  [940],
  [1104, 1110, 1114, 1112]
]

def rowsAtPart219 : Array (List ℕ) := #[
  [1105],
  [1111],
  [1113],
  [1114],
  [1065],
  [1067],
  [1085],
  [1097],
  [1099],
  [1101],
  [1103],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 2200 then (if i < 1100 then (if i < 540 then (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 400 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []))) else (if i < 460 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD [])) else (if i < 500 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []) else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []))))) else (if i < 820 then (if i < 680 then (if i < 600 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD [])) else (if i < 640 then (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD []) else (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD []))) else (if i < 740 then (if i < 700 then rowsAtPart34[i-680]?.getD [] else (if i < 720 then rowsAtPart35[i-700]?.getD [] else rowsAtPart36[i-720]?.getD [])) else (if i < 780 then (if i < 760 then rowsAtPart37[i-740]?.getD [] else rowsAtPart38[i-760]?.getD []) else (if i < 800 then rowsAtPart39[i-780]?.getD [] else rowsAtPart40[i-800]?.getD [])))) else (if i < 960 then (if i < 880 then (if i < 840 then rowsAtPart41[i-820]?.getD [] else (if i < 860 then rowsAtPart42[i-840]?.getD [] else rowsAtPart43[i-860]?.getD [])) else (if i < 920 then (if i < 900 then rowsAtPart44[i-880]?.getD [] else rowsAtPart45[i-900]?.getD []) else (if i < 940 then rowsAtPart46[i-920]?.getD [] else rowsAtPart47[i-940]?.getD []))) else (if i < 1020 then (if i < 980 then rowsAtPart48[i-960]?.getD [] else (if i < 1000 then rowsAtPart49[i-980]?.getD [] else rowsAtPart50[i-1000]?.getD [])) else (if i < 1060 then (if i < 1040 then rowsAtPart51[i-1020]?.getD [] else rowsAtPart52[i-1040]?.getD []) else (if i < 1080 then rowsAtPart53[i-1060]?.getD [] else rowsAtPart54[i-1080]?.getD [])))))) else (if i < 1640 then (if i < 1360 then (if i < 1220 then (if i < 1160 then (if i < 1120 then rowsAtPart55[i-1100]?.getD [] else (if i < 1140 then rowsAtPart56[i-1120]?.getD [] else rowsAtPart57[i-1140]?.getD [])) else (if i < 1180 then rowsAtPart58[i-1160]?.getD [] else (if i < 1200 then rowsAtPart59[i-1180]?.getD [] else rowsAtPart60[i-1200]?.getD []))) else (if i < 1280 then (if i < 1240 then rowsAtPart61[i-1220]?.getD [] else (if i < 1260 then rowsAtPart62[i-1240]?.getD [] else rowsAtPart63[i-1260]?.getD [])) else (if i < 1320 then (if i < 1300 then rowsAtPart64[i-1280]?.getD [] else rowsAtPart65[i-1300]?.getD []) else (if i < 1340 then rowsAtPart66[i-1320]?.getD [] else rowsAtPart67[i-1340]?.getD [])))) else (if i < 1500 then (if i < 1420 then (if i < 1380 then rowsAtPart68[i-1360]?.getD [] else (if i < 1400 then rowsAtPart69[i-1380]?.getD [] else rowsAtPart70[i-1400]?.getD [])) else (if i < 1460 then (if i < 1440 then rowsAtPart71[i-1420]?.getD [] else rowsAtPart72[i-1440]?.getD []) else (if i < 1480 then rowsAtPart73[i-1460]?.getD [] else rowsAtPart74[i-1480]?.getD []))) else (if i < 1560 then (if i < 1520 then rowsAtPart75[i-1500]?.getD [] else (if i < 1540 then rowsAtPart76[i-1520]?.getD [] else rowsAtPart77[i-1540]?.getD [])) else (if i < 1600 then (if i < 1580 then rowsAtPart78[i-1560]?.getD [] else rowsAtPart79[i-1580]?.getD []) else (if i < 1620 then rowsAtPart80[i-1600]?.getD [] else rowsAtPart81[i-1620]?.getD []))))) else (if i < 1920 then (if i < 1780 then (if i < 1700 then (if i < 1660 then rowsAtPart82[i-1640]?.getD [] else (if i < 1680 then rowsAtPart83[i-1660]?.getD [] else rowsAtPart84[i-1680]?.getD [])) else (if i < 1740 then (if i < 1720 then rowsAtPart85[i-1700]?.getD [] else rowsAtPart86[i-1720]?.getD []) else (if i < 1760 then rowsAtPart87[i-1740]?.getD [] else rowsAtPart88[i-1760]?.getD []))) else (if i < 1840 then (if i < 1800 then rowsAtPart89[i-1780]?.getD [] else (if i < 1820 then rowsAtPart90[i-1800]?.getD [] else rowsAtPart91[i-1820]?.getD [])) else (if i < 1880 then (if i < 1860 then rowsAtPart92[i-1840]?.getD [] else rowsAtPart93[i-1860]?.getD []) else (if i < 1900 then rowsAtPart94[i-1880]?.getD [] else rowsAtPart95[i-1900]?.getD [])))) else (if i < 2060 then (if i < 1980 then (if i < 1940 then rowsAtPart96[i-1920]?.getD [] else (if i < 1960 then rowsAtPart97[i-1940]?.getD [] else rowsAtPart98[i-1960]?.getD [])) else (if i < 2020 then (if i < 2000 then rowsAtPart99[i-1980]?.getD [] else rowsAtPart100[i-2000]?.getD []) else (if i < 2040 then rowsAtPart101[i-2020]?.getD [] else rowsAtPart102[i-2040]?.getD []))) else (if i < 2120 then (if i < 2080 then rowsAtPart103[i-2060]?.getD [] else (if i < 2100 then rowsAtPart104[i-2080]?.getD [] else rowsAtPart105[i-2100]?.getD [])) else (if i < 2160 then (if i < 2140 then rowsAtPart106[i-2120]?.getD [] else rowsAtPart107[i-2140]?.getD []) else (if i < 2180 then rowsAtPart108[i-2160]?.getD [] else rowsAtPart109[i-2180]?.getD []))))))) else (if i < 3300 then (if i < 2740 then (if i < 2460 then (if i < 2320 then (if i < 2260 then (if i < 2220 then rowsAtPart110[i-2200]?.getD [] else (if i < 2240 then rowsAtPart111[i-2220]?.getD [] else rowsAtPart112[i-2240]?.getD [])) else (if i < 2280 then rowsAtPart113[i-2260]?.getD [] else (if i < 2300 then rowsAtPart114[i-2280]?.getD [] else rowsAtPart115[i-2300]?.getD []))) else (if i < 2380 then (if i < 2340 then rowsAtPart116[i-2320]?.getD [] else (if i < 2360 then rowsAtPart117[i-2340]?.getD [] else rowsAtPart118[i-2360]?.getD [])) else (if i < 2420 then (if i < 2400 then rowsAtPart119[i-2380]?.getD [] else rowsAtPart120[i-2400]?.getD []) else (if i < 2440 then rowsAtPart121[i-2420]?.getD [] else rowsAtPart122[i-2440]?.getD [])))) else (if i < 2600 then (if i < 2520 then (if i < 2480 then rowsAtPart123[i-2460]?.getD [] else (if i < 2500 then rowsAtPart124[i-2480]?.getD [] else rowsAtPart125[i-2500]?.getD [])) else (if i < 2560 then (if i < 2540 then rowsAtPart126[i-2520]?.getD [] else rowsAtPart127[i-2540]?.getD []) else (if i < 2580 then rowsAtPart128[i-2560]?.getD [] else rowsAtPart129[i-2580]?.getD []))) else (if i < 2660 then (if i < 2620 then rowsAtPart130[i-2600]?.getD [] else (if i < 2640 then rowsAtPart131[i-2620]?.getD [] else rowsAtPart132[i-2640]?.getD [])) else (if i < 2700 then (if i < 2680 then rowsAtPart133[i-2660]?.getD [] else rowsAtPart134[i-2680]?.getD []) else (if i < 2720 then rowsAtPart135[i-2700]?.getD [] else rowsAtPart136[i-2720]?.getD []))))) else (if i < 3020 then (if i < 2880 then (if i < 2800 then (if i < 2760 then rowsAtPart137[i-2740]?.getD [] else (if i < 2780 then rowsAtPart138[i-2760]?.getD [] else rowsAtPart139[i-2780]?.getD [])) else (if i < 2840 then (if i < 2820 then rowsAtPart140[i-2800]?.getD [] else rowsAtPart141[i-2820]?.getD []) else (if i < 2860 then rowsAtPart142[i-2840]?.getD [] else rowsAtPart143[i-2860]?.getD []))) else (if i < 2940 then (if i < 2900 then rowsAtPart144[i-2880]?.getD [] else (if i < 2920 then rowsAtPart145[i-2900]?.getD [] else rowsAtPart146[i-2920]?.getD [])) else (if i < 2980 then (if i < 2960 then rowsAtPart147[i-2940]?.getD [] else rowsAtPart148[i-2960]?.getD []) else (if i < 3000 then rowsAtPart149[i-2980]?.getD [] else rowsAtPart150[i-3000]?.getD [])))) else (if i < 3160 then (if i < 3080 then (if i < 3040 then rowsAtPart151[i-3020]?.getD [] else (if i < 3060 then rowsAtPart152[i-3040]?.getD [] else rowsAtPart153[i-3060]?.getD [])) else (if i < 3120 then (if i < 3100 then rowsAtPart154[i-3080]?.getD [] else rowsAtPart155[i-3100]?.getD []) else (if i < 3140 then rowsAtPart156[i-3120]?.getD [] else rowsAtPart157[i-3140]?.getD []))) else (if i < 3220 then (if i < 3180 then rowsAtPart158[i-3160]?.getD [] else (if i < 3200 then rowsAtPart159[i-3180]?.getD [] else rowsAtPart160[i-3200]?.getD [])) else (if i < 3260 then (if i < 3240 then rowsAtPart161[i-3220]?.getD [] else rowsAtPart162[i-3240]?.getD []) else (if i < 3280 then rowsAtPart163[i-3260]?.getD [] else rowsAtPart164[i-3280]?.getD [])))))) else (if i < 3840 then (if i < 3560 then (if i < 3420 then (if i < 3360 then (if i < 3320 then rowsAtPart165[i-3300]?.getD [] else (if i < 3340 then rowsAtPart166[i-3320]?.getD [] else rowsAtPart167[i-3340]?.getD [])) else (if i < 3380 then rowsAtPart168[i-3360]?.getD [] else (if i < 3400 then rowsAtPart169[i-3380]?.getD [] else rowsAtPart170[i-3400]?.getD []))) else (if i < 3480 then (if i < 3440 then rowsAtPart171[i-3420]?.getD [] else (if i < 3460 then rowsAtPart172[i-3440]?.getD [] else rowsAtPart173[i-3460]?.getD [])) else (if i < 3520 then (if i < 3500 then rowsAtPart174[i-3480]?.getD [] else rowsAtPart175[i-3500]?.getD []) else (if i < 3540 then rowsAtPart176[i-3520]?.getD [] else rowsAtPart177[i-3540]?.getD [])))) else (if i < 3700 then (if i < 3620 then (if i < 3580 then rowsAtPart178[i-3560]?.getD [] else (if i < 3600 then rowsAtPart179[i-3580]?.getD [] else rowsAtPart180[i-3600]?.getD [])) else (if i < 3660 then (if i < 3640 then rowsAtPart181[i-3620]?.getD [] else rowsAtPart182[i-3640]?.getD []) else (if i < 3680 then rowsAtPart183[i-3660]?.getD [] else rowsAtPart184[i-3680]?.getD []))) else (if i < 3760 then (if i < 3720 then rowsAtPart185[i-3700]?.getD [] else (if i < 3740 then rowsAtPart186[i-3720]?.getD [] else rowsAtPart187[i-3740]?.getD [])) else (if i < 3800 then (if i < 3780 then rowsAtPart188[i-3760]?.getD [] else rowsAtPart189[i-3780]?.getD []) else (if i < 3820 then rowsAtPart190[i-3800]?.getD [] else rowsAtPart191[i-3820]?.getD []))))) else (if i < 4120 then (if i < 3980 then (if i < 3900 then (if i < 3860 then rowsAtPart192[i-3840]?.getD [] else (if i < 3880 then rowsAtPart193[i-3860]?.getD [] else rowsAtPart194[i-3880]?.getD [])) else (if i < 3940 then (if i < 3920 then rowsAtPart195[i-3900]?.getD [] else rowsAtPart196[i-3920]?.getD []) else (if i < 3960 then rowsAtPart197[i-3940]?.getD [] else rowsAtPart198[i-3960]?.getD []))) else (if i < 4040 then (if i < 4000 then rowsAtPart199[i-3980]?.getD [] else (if i < 4020 then rowsAtPart200[i-4000]?.getD [] else rowsAtPart201[i-4020]?.getD [])) else (if i < 4080 then (if i < 4060 then rowsAtPart202[i-4040]?.getD [] else rowsAtPart203[i-4060]?.getD []) else (if i < 4100 then rowsAtPart204[i-4080]?.getD [] else rowsAtPart205[i-4100]?.getD [])))) else (if i < 4260 then (if i < 4180 then (if i < 4140 then rowsAtPart206[i-4120]?.getD [] else (if i < 4160 then rowsAtPart207[i-4140]?.getD [] else rowsAtPart208[i-4160]?.getD [])) else (if i < 4220 then (if i < 4200 then rowsAtPart209[i-4180]?.getD [] else rowsAtPart210[i-4200]?.getD []) else (if i < 4240 then rowsAtPart211[i-4220]?.getD [] else rowsAtPart212[i-4240]?.getD []))) else (if i < 4320 then (if i < 4280 then rowsAtPart213[i-4260]?.getD [] else (if i < 4300 then rowsAtPart214[i-4280]?.getD [] else rowsAtPart215[i-4300]?.getD [])) else (if i < 4360 then (if i < 4340 then rowsAtPart216[i-4320]?.getD [] else rowsAtPart217[i-4340]?.getD []) else (if i < 4380 then rowsAtPart218[i-4360]?.getD [] else rowsAtPart219[i-4380]?.getD []))))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 2, 14),
  (1, 0, 2, 15),
  (1, 0, 2, 16),
  (1, 0, 2, 17),
  (1, 0, 2, 23),
  (1, 0, 2, 26),
  (1, 0, 2, 27),
  (1, 0, 2, 28),
  (1, 0, 2, 29),
  (1, 0, 2, 30),
  (1, 0, 2, 31),
  (1, 0, 2, 32),
  (1, 0, 2, 36),
  (1, 0, 2, 37),
  (1, 0, 4, 7),
  (1, 0, 4, 8)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 4, 14),
  (1, 0, 4, 15),
  (1, 0, 4, 16),
  (1, 0, 4, 17),
  (1, 0, 4, 23),
  (1, 0, 4, 24),
  (1, 0, 4, 26),
  (1, 0, 4, 27),
  (1, 0, 4, 28),
  (1, 0, 4, 29),
  (1, 0, 4, 30),
  (1, 0, 4, 31),
  (1, 0, 4, 32),
  (1, 0, 4, 33),
  (1, 0, 4, 34)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 4, 35),
  (1, 0, 4, 36),
  (1, 0, 4, 37),
  (1, 0, 5, 7),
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
  (1, 0, 5, 23),
  (1, 0, 5, 24),
  (1, 0, 5, 26),
  (1, 0, 5, 27),
  (1, 0, 5, 28),
  (1, 0, 5, 29)
]

def keysAtPart3 : Array (Key) := #[
  (1, 0, 5, 30),
  (1, 0, 5, 31),
  (1, 0, 5, 32),
  (1, 0, 5, 33),
  (1, 0, 5, 34),
  (1, 0, 5, 35),
  (1, 0, 5, 36),
  (1, 0, 5, 37),
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 6, 12),
  (1, 0, 6, 13),
  (1, 0, 6, 14),
  (1, 0, 6, 15),
  (1, 0, 6, 16),
  (1, 0, 6, 17),
  (1, 0, 6, 26),
  (1, 0, 6, 27),
  (1, 0, 6, 28),
  (1, 0, 6, 29)
]

def keysAtPart4 : Array (Key) := #[
  (1, 0, 6, 30),
  (1, 0, 6, 31),
  (1, 0, 6, 32),
  (1, 0, 6, 36),
  (1, 0, 6, 37),
  (1, 0, 7, 10),
  (1, 0, 7, 11),
  (1, 0, 7, 12),
  (1, 0, 7, 13),
  (1, 0, 7, 14),
  (1, 0, 7, 15),
  (1, 0, 7, 16),
  (1, 0, 7, 17),
  (1, 0, 7, 26),
  (1, 0, 7, 27),
  (1, 0, 7, 28),
  (1, 0, 7, 29),
  (1, 0, 7, 30),
  (1, 0, 7, 31),
  (1, 0, 7, 32)
]

def keysAtPart5 : Array (Key) := #[
  (1, 0, 7, 36),
  (1, 0, 7, 37),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 8, 14),
  (1, 0, 8, 15),
  (1, 0, 8, 16),
  (1, 0, 8, 17),
  (1, 0, 8, 26),
  (1, 0, 8, 27),
  (1, 0, 8, 28),
  (1, 0, 8, 29),
  (1, 0, 8, 30),
  (1, 0, 8, 31),
  (1, 0, 8, 32),
  (1, 0, 8, 36),
  (1, 0, 8, 37),
  (1, 0, 9, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 9, 14),
  (1, 0, 9, 15),
  (1, 0, 9, 16),
  (1, 0, 9, 17),
  (1, 0, 9, 23),
  (1, 0, 9, 26),
  (1, 0, 9, 27),
  (1, 0, 9, 28),
  (1, 0, 9, 29),
  (1, 0, 9, 30),
  (1, 0, 9, 31),
  (1, 0, 9, 32),
  (1, 0, 9, 36),
  (1, 0, 9, 37),
  (1, 0, 10, 23),
  (1, 0, 10, 24),
  (1, 0, 10, 25)
]

def keysAtPart7 : Array (Key) := #[
  (1, 0, 10, 31),
  (1, 0, 10, 32),
  (1, 0, 10, 36),
  (1, 0, 10, 37),
  (1, 0, 11, 23),
  (1, 0, 11, 24),
  (1, 0, 11, 25),
  (1, 0, 11, 31),
  (1, 0, 11, 32),
  (1, 0, 11, 36),
  (1, 0, 11, 37),
  (1, 0, 12, 23),
  (1, 0, 12, 24),
  (1, 0, 12, 25),
  (1, 0, 12, 26),
  (1, 0, 12, 27),
  (1, 0, 12, 28),
  (1, 0, 12, 29),
  (1, 0, 12, 30),
  (1, 0, 12, 31)
]

def keysAtPart8 : Array (Key) := #[
  (1, 0, 12, 32),
  (1, 0, 12, 36),
  (1, 0, 12, 37),
  (1, 0, 13, 23),
  (1, 0, 13, 24),
  (1, 0, 13, 26),
  (1, 0, 13, 27),
  (1, 0, 13, 28),
  (1, 0, 13, 29),
  (1, 0, 13, 30),
  (1, 0, 14, 23),
  (1, 0, 14, 24),
  (1, 0, 14, 26),
  (1, 0, 14, 27),
  (1, 0, 14, 28),
  (1, 0, 14, 29),
  (1, 0, 14, 30),
  (1, 0, 15, 23),
  (1, 0, 15, 24),
  (1, 0, 15, 26)
]

def keysAtPart9 : Array (Key) := #[
  (1, 0, 15, 27),
  (1, 0, 15, 28),
  (1, 0, 15, 29),
  (1, 0, 15, 30),
  (1, 0, 16, 23),
  (1, 0, 16, 24),
  (1, 0, 16, 26),
  (1, 0, 16, 27),
  (1, 0, 16, 28),
  (1, 0, 16, 29),
  (1, 0, 16, 30),
  (1, 0, 17, 23),
  (1, 0, 17, 24),
  (1, 0, 17, 26),
  (1, 0, 17, 27),
  (1, 0, 17, 28),
  (1, 0, 17, 29),
  (1, 0, 17, 30),
  (1, 0, 18, 26),
  (1, 0, 18, 27)
]

def keysAtPart10 : Array (Key) := #[
  (1, 0, 18, 28),
  (1, 0, 18, 29),
  (1, 0, 18, 30),
  (1, 0, 19, 26),
  (1, 0, 19, 27),
  (1, 0, 19, 28),
  (1, 0, 19, 29),
  (1, 0, 19, 30),
  (1, 0, 20, 26),
  (1, 0, 20, 27),
  (1, 0, 20, 28),
  (1, 0, 20, 29),
  (1, 0, 20, 30),
  (1, 0, 21, 26),
  (1, 0, 21, 27),
  (1, 0, 21, 28),
  (1, 0, 21, 29),
  (1, 0, 21, 30),
  (1, 0, 22, 26),
  (1, 0, 22, 27)
]

def keysAtPart11 : Array (Key) := #[
  (1, 0, 22, 28),
  (1, 0, 22, 29),
  (1, 0, 22, 30),
  (1, 0, 23, 26),
  (1, 0, 23, 27),
  (1, 0, 23, 28),
  (1, 0, 23, 29),
  (1, 0, 23, 30),
  (1, 0, 23, 31),
  (1, 0, 23, 32),
  (1, 0, 23, 36),
  (1, 0, 23, 37),
  (1, 0, 24, 26),
  (1, 0, 24, 27),
  (1, 0, 24, 28),
  (1, 0, 24, 29),
  (1, 0, 24, 30),
  (1, 0, 24, 31),
  (1, 0, 24, 32),
  (1, 0, 24, 36)
]

def keysAtPart12 : Array (Key) := #[
  (1, 0, 24, 37),
  (1, 0, 26, 32),
  (1, 0, 26, 33),
  (1, 0, 26, 34),
  (1, 0, 26, 35),
  (1, 0, 26, 36),
  (1, 0, 26, 37),
  (1, 0, 27, 32),
  (1, 0, 27, 33),
  (1, 0, 27, 34),
  (1, 0, 27, 35),
  (1, 0, 27, 36),
  (1, 0, 27, 37),
  (1, 0, 28, 32),
  (1, 0, 28, 33),
  (1, 0, 28, 34),
  (1, 0, 28, 35),
  (1, 0, 28, 36),
  (1, 0, 28, 37),
  (1, 0, 29, 32)
]

def keysAtPart13 : Array (Key) := #[
  (1, 0, 29, 33),
  (1, 0, 29, 34),
  (1, 0, 29, 35),
  (1, 0, 29, 36),
  (1, 0, 29, 37),
  (1, 0, 30, 32),
  (1, 0, 30, 33),
  (1, 0, 30, 34),
  (1, 0, 30, 35),
  (1, 0, 30, 36),
  (1, 0, 30, 37),
  (1, 1, 0, 21),
  (1, 1, 0, 23),
  (1, 1, 0, 24),
  (1, 1, 0, 25),
  (1, 1, 0, 26),
  (1, 1, 0, 27),
  (1, 1, 0, 28),
  (1, 1, 0, 29),
  (1, 1, 0, 30)
]

def keysAtPart14 : Array (Key) := #[
  (1, 1, 0, 31),
  (1, 1, 0, 32),
  (1, 1, 0, 33),
  (1, 1, 0, 34),
  (1, 1, 0, 35),
  (1, 1, 0, 36),
  (1, 1, 0, 37),
  (1, 1, 3, 21),
  (1, 1, 3, 23),
  (1, 1, 3, 24),
  (1, 1, 3, 25),
  (1, 1, 3, 26),
  (1, 1, 3, 27),
  (1, 1, 3, 28),
  (1, 1, 3, 29),
  (1, 1, 3, 30),
  (1, 1, 3, 31),
  (1, 1, 3, 32),
  (1, 1, 3, 33),
  (1, 1, 3, 34)
]

def keysAtPart15 : Array (Key) := #[
  (1, 1, 3, 35),
  (1, 1, 3, 36),
  (1, 1, 3, 37),
  (1, 1, 4, 20),
  (1, 1, 4, 21),
  (1, 1, 4, 22),
  (1, 1, 4, 23),
  (1, 1, 4, 24),
  (1, 1, 4, 25),
  (1, 1, 4, 26),
  (1, 1, 4, 27),
  (1, 1, 4, 28),
  (1, 1, 4, 29),
  (1, 1, 4, 30),
  (1, 1, 4, 31),
  (1, 1, 4, 32),
  (1, 1, 4, 33),
  (1, 1, 4, 34),
  (1, 1, 4, 35),
  (1, 1, 4, 36)
]

def keysAtPart16 : Array (Key) := #[
  (1, 1, 4, 37),
  (1, 1, 6, 25),
  (1, 1, 6, 37),
  (1, 1, 7, 25),
  (1, 1, 7, 37),
  (1, 1, 8, 21),
  (1, 1, 8, 24),
  (1, 1, 8, 25),
  (1, 1, 8, 26),
  (1, 1, 8, 27),
  (1, 1, 8, 28),
  (1, 1, 8, 29),
  (1, 1, 8, 30),
  (1, 1, 8, 31),
  (1, 1, 8, 32),
  (1, 1, 8, 33),
  (1, 1, 8, 34),
  (1, 1, 8, 35),
  (1, 1, 8, 36),
  (1, 1, 8, 37)
]

def keysAtPart17 : Array (Key) := #[
  (1, 1, 9, 21),
  (1, 1, 9, 24),
  (1, 1, 9, 25),
  (1, 1, 9, 26),
  (1, 1, 9, 27),
  (1, 1, 9, 28),
  (1, 1, 9, 29),
  (1, 1, 9, 30),
  (1, 1, 9, 31),
  (1, 1, 9, 32),
  (1, 1, 9, 33),
  (1, 1, 9, 34),
  (1, 1, 9, 35),
  (1, 1, 9, 36),
  (1, 1, 9, 37),
  (1, 1, 11, 20),
  (1, 1, 11, 21),
  (1, 1, 11, 22),
  (1, 1, 11, 23),
  (1, 1, 11, 24)
]

def keysAtPart18 : Array (Key) := #[
  (1, 1, 11, 25),
  (1, 1, 11, 26),
  (1, 1, 11, 27),
  (1, 1, 11, 28),
  (1, 1, 11, 29),
  (1, 1, 11, 30),
  (1, 1, 11, 31),
  (1, 1, 11, 32),
  (1, 1, 11, 33),
  (1, 1, 11, 34),
  (1, 1, 11, 35),
  (1, 1, 11, 36),
  (1, 1, 11, 37),
  (1, 1, 12, 20),
  (1, 1, 12, 21),
  (1, 1, 12, 22),
  (1, 1, 12, 23),
  (1, 1, 12, 24),
  (1, 1, 12, 25),
  (1, 1, 12, 26)
]

def keysAtPart19 : Array (Key) := #[
  (1, 1, 12, 27),
  (1, 1, 12, 28),
  (1, 1, 12, 29),
  (1, 1, 12, 30),
  (1, 1, 12, 31),
  (1, 1, 12, 32),
  (1, 1, 12, 33),
  (1, 1, 12, 34),
  (1, 1, 12, 35),
  (1, 1, 12, 36),
  (1, 1, 12, 37),
  (1, 1, 13, 21),
  (1, 1, 13, 23),
  (1, 1, 13, 24),
  (1, 1, 13, 25),
  (1, 1, 13, 26),
  (1, 1, 13, 27),
  (1, 1, 13, 28),
  (1, 1, 13, 29),
  (1, 1, 13, 30)
]

def keysAtPart20 : Array (Key) := #[
  (1, 1, 13, 31),
  (1, 1, 13, 32),
  (1, 1, 13, 33),
  (1, 1, 13, 34),
  (1, 1, 13, 35),
  (1, 1, 13, 36),
  (1, 1, 13, 37),
  (1, 1, 14, 21),
  (1, 1, 14, 23),
  (1, 1, 14, 24),
  (1, 1, 14, 25),
  (1, 1, 14, 26),
  (1, 1, 14, 27),
  (1, 1, 14, 28),
  (1, 1, 14, 29),
  (1, 1, 14, 30),
  (1, 1, 14, 31),
  (1, 1, 14, 32),
  (1, 1, 14, 33),
  (1, 1, 14, 34)
]

def keysAtPart21 : Array (Key) := #[
  (1, 1, 14, 35),
  (1, 1, 14, 36),
  (1, 1, 14, 37),
  (1, 1, 15, 21),
  (1, 1, 15, 23),
  (1, 1, 15, 24),
  (1, 1, 15, 25),
  (1, 1, 15, 26),
  (1, 1, 15, 27),
  (1, 1, 15, 28),
  (1, 1, 15, 29),
  (1, 1, 15, 30),
  (1, 1, 15, 31),
  (1, 1, 15, 32),
  (1, 1, 15, 33),
  (1, 1, 15, 34),
  (1, 1, 15, 35),
  (1, 1, 15, 36),
  (1, 1, 15, 37),
  (1, 1, 16, 21)
]

def keysAtPart22 : Array (Key) := #[
  (1, 1, 16, 23),
  (1, 1, 16, 24),
  (1, 1, 16, 25),
  (1, 1, 16, 26),
  (1, 1, 16, 27),
  (1, 1, 16, 28),
  (1, 1, 16, 29),
  (1, 1, 16, 30),
  (1, 1, 16, 31),
  (1, 1, 16, 32),
  (1, 1, 16, 33),
  (1, 1, 16, 34),
  (1, 1, 16, 35),
  (1, 1, 16, 36),
  (1, 1, 16, 37),
  (1, 1, 17, 21),
  (1, 1, 17, 23),
  (1, 1, 17, 24),
  (1, 1, 17, 25),
  (1, 1, 17, 26)
]

def keysAtPart23 : Array (Key) := #[
  (1, 1, 17, 27),
  (1, 1, 17, 28),
  (1, 1, 17, 29),
  (1, 1, 17, 30),
  (1, 1, 17, 31),
  (1, 1, 17, 32),
  (1, 1, 17, 33),
  (1, 1, 17, 34),
  (1, 1, 17, 35),
  (1, 1, 17, 36),
  (1, 1, 17, 37),
  (1, 1, 18, 21),
  (1, 1, 18, 23),
  (1, 1, 18, 24),
  (1, 1, 18, 25),
  (1, 1, 18, 26),
  (1, 1, 18, 27),
  (1, 1, 18, 28),
  (1, 1, 18, 29),
  (1, 1, 18, 30)
]

def keysAtPart24 : Array (Key) := #[
  (1, 1, 18, 31),
  (1, 1, 18, 32),
  (1, 1, 18, 33),
  (1, 1, 18, 34),
  (1, 1, 18, 35),
  (1, 1, 18, 36),
  (1, 1, 18, 37),
  (1, 1, 19, 21),
  (1, 1, 19, 23),
  (1, 1, 19, 24),
  (1, 1, 19, 25),
  (1, 1, 19, 26),
  (1, 1, 19, 27),
  (1, 1, 19, 28),
  (1, 1, 19, 29),
  (1, 1, 19, 30),
  (1, 1, 19, 31),
  (1, 1, 19, 32),
  (1, 1, 19, 33),
  (1, 1, 19, 34)
]

def keysAtPart25 : Array (Key) := #[
  (1, 1, 19, 35),
  (1, 1, 19, 36),
  (1, 1, 19, 37),
  (1, 1, 20, 23),
  (1, 1, 20, 24),
  (1, 1, 20, 25),
  (1, 1, 20, 26),
  (1, 1, 20, 27),
  (1, 1, 20, 28),
  (1, 1, 20, 29),
  (1, 1, 20, 30),
  (1, 1, 20, 31),
  (1, 1, 20, 32),
  (1, 1, 20, 33),
  (1, 1, 20, 34),
  (1, 1, 20, 35),
  (1, 1, 20, 36),
  (1, 1, 20, 37),
  (1, 1, 21, 23),
  (1, 1, 21, 24)
]

def keysAtPart26 : Array (Key) := #[
  (1, 1, 21, 25),
  (1, 1, 21, 26),
  (1, 1, 21, 27),
  (1, 1, 21, 28),
  (1, 1, 21, 29),
  (1, 1, 21, 30),
  (1, 1, 21, 31),
  (1, 1, 21, 33),
  (1, 1, 21, 34),
  (1, 1, 21, 35),
  (1, 1, 21, 36),
  (1, 1, 21, 37),
  (1, 1, 22, 23),
  (1, 1, 22, 24),
  (1, 1, 22, 25),
  (1, 1, 22, 26),
  (1, 1, 22, 27),
  (1, 1, 22, 28),
  (1, 1, 22, 29),
  (1, 1, 22, 30)
]

def keysAtPart27 : Array (Key) := #[
  (1, 1, 22, 31),
  (1, 1, 22, 33),
  (1, 1, 22, 34),
  (1, 1, 22, 35),
  (1, 1, 22, 36),
  (1, 1, 22, 37),
  (1, 1, 23, 25),
  (1, 1, 23, 33),
  (1, 1, 23, 34),
  (1, 1, 23, 35),
  (1, 1, 23, 37),
  (1, 1, 24, 32),
  (1, 2, 1, 3),
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 12)
]

def keysAtPart28 : Array (Key) := #[
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 1, 15),
  (1, 2, 1, 16),
  (1, 2, 1, 17),
  (1, 2, 1, 18),
  (1, 2, 1, 19),
  (1, 2, 1, 20),
  (1, 2, 1, 21),
  (1, 2, 3, 10),
  (1, 2, 3, 11),
  (1, 2, 3, 22),
  (1, 2, 3, 24),
  (1, 2, 3, 25),
  (1, 2, 3, 26),
  (1, 2, 3, 27),
  (1, 2, 3, 28),
  (1, 2, 3, 29),
  (1, 2, 3, 30),
  (1, 2, 3, 31)
]

def keysAtPart29 : Array (Key) := #[
  (1, 2, 3, 32),
  (1, 2, 3, 33),
  (1, 2, 3, 34),
  (1, 2, 3, 35),
  (1, 2, 3, 36),
  (1, 2, 3, 37),
  (1, 2, 4, 10),
  (1, 2, 4, 11),
  (1, 2, 4, 22),
  (1, 2, 4, 24),
  (1, 2, 4, 25),
  (1, 2, 4, 26),
  (1, 2, 4, 27),
  (1, 2, 4, 28),
  (1, 2, 4, 29),
  (1, 2, 4, 30),
  (1, 2, 4, 31),
  (1, 2, 4, 32),
  (1, 2, 4, 33),
  (1, 2, 4, 34)
]

def keysAtPart30 : Array (Key) := #[
  (1, 2, 4, 35),
  (1, 2, 4, 36),
  (1, 2, 4, 37),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 5, 22),
  (1, 2, 5, 24),
  (1, 2, 5, 25),
  (1, 2, 5, 26),
  (1, 2, 5, 27),
  (1, 2, 5, 28),
  (1, 2, 5, 29),
  (1, 2, 5, 30),
  (1, 2, 5, 31),
  (1, 2, 5, 32),
  (1, 2, 5, 33),
  (1, 2, 5, 34),
  (1, 2, 5, 35),
  (1, 2, 5, 36),
  (1, 2, 5, 37)
]

def keysAtPart31 : Array (Key) := #[
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 22),
  (1, 2, 6, 24),
  (1, 2, 6, 25),
  (1, 2, 6, 26),
  (1, 2, 6, 27),
  (1, 2, 6, 28),
  (1, 2, 6, 29),
  (1, 2, 6, 30),
  (1, 2, 6, 31),
  (1, 2, 6, 32),
  (1, 2, 6, 33),
  (1, 2, 6, 34),
  (1, 2, 6, 35),
  (1, 2, 6, 36),
  (1, 2, 6, 37),
  (1, 2, 7, 8),
  (1, 2, 7, 10),
  (1, 2, 7, 11)
]

def keysAtPart32 : Array (Key) := #[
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
  (1, 2, 7, 24),
  (1, 2, 7, 25),
  (1, 2, 7, 26),
  (1, 2, 7, 27),
  (1, 2, 7, 28),
  (1, 2, 7, 29),
  (1, 2, 7, 30),
  (1, 2, 7, 31),
  (1, 2, 7, 32),
  (1, 2, 7, 33)
]

def keysAtPart33 : Array (Key) := #[
  (1, 2, 7, 34),
  (1, 2, 7, 35),
  (1, 2, 7, 36),
  (1, 2, 7, 37),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 22),
  (1, 2, 8, 24),
  (1, 2, 8, 25),
  (1, 2, 8, 26),
  (1, 2, 8, 27),
  (1, 2, 8, 28),
  (1, 2, 8, 29),
  (1, 2, 8, 30),
  (1, 2, 8, 31),
  (1, 2, 8, 32),
  (1, 2, 8, 33),
  (1, 2, 8, 34),
  (1, 2, 8, 35),
  (1, 2, 8, 36)
]

def keysAtPart34 : Array (Key) := #[
  (1, 2, 8, 37),
  (1, 2, 9, 10),
  (1, 2, 9, 11),
  (1, 2, 9, 22),
  (1, 2, 9, 24),
  (1, 2, 9, 25),
  (1, 2, 9, 26),
  (1, 2, 9, 27),
  (1, 2, 9, 28),
  (1, 2, 9, 29),
  (1, 2, 9, 30),
  (1, 2, 9, 31),
  (1, 2, 9, 32),
  (1, 2, 9, 33),
  (1, 2, 9, 34),
  (1, 2, 9, 35),
  (1, 2, 9, 36),
  (1, 2, 9, 37),
  (1, 2, 10, 12),
  (1, 2, 10, 13)
]

def keysAtPart35 : Array (Key) := #[
  (1, 2, 10, 14),
  (1, 2, 10, 15),
  (1, 2, 10, 16),
  (1, 2, 10, 17),
  (1, 2, 10, 18),
  (1, 2, 10, 19),
  (1, 2, 10, 20),
  (1, 2, 10, 21),
  (1, 2, 11, 13),
  (1, 2, 11, 14),
  (1, 2, 11, 15),
  (1, 2, 11, 16),
  (1, 2, 11, 17),
  (1, 2, 11, 18),
  (1, 2, 11, 19),
  (1, 2, 11, 20),
  (1, 2, 11, 21),
  (1, 2, 11, 24),
  (1, 2, 11, 25),
  (1, 2, 11, 26)
]

def keysAtPart36 : Array (Key) := #[
  (1, 2, 11, 27),
  (1, 2, 11, 28),
  (1, 2, 11, 29),
  (1, 2, 11, 30),
  (1, 2, 11, 31),
  (1, 2, 11, 32),
  (1, 2, 11, 33),
  (1, 2, 11, 34),
  (1, 2, 11, 35),
  (1, 2, 11, 37),
  (1, 2, 12, 26),
  (1, 2, 12, 27),
  (1, 2, 12, 28),
  (1, 2, 12, 29),
  (1, 2, 12, 30),
  (1, 2, 12, 32),
  (1, 2, 12, 33),
  (1, 2, 12, 34),
  (1, 2, 12, 35),
  (1, 2, 12, 36)
]

def keysAtPart37 : Array (Key) := #[
  (1, 2, 12, 37),
  (1, 2, 13, 24),
  (1, 2, 13, 25),
  (1, 2, 13, 26),
  (1, 2, 13, 27),
  (1, 2, 13, 28),
  (1, 2, 13, 29),
  (1, 2, 13, 30),
  (1, 2, 13, 31),
  (1, 2, 13, 32),
  (1, 2, 13, 33),
  (1, 2, 13, 34),
  (1, 2, 13, 35),
  (1, 2, 13, 36),
  (1, 2, 13, 37),
  (1, 2, 14, 24),
  (1, 2, 14, 25),
  (1, 2, 14, 26),
  (1, 2, 14, 27),
  (1, 2, 14, 28)
]

def keysAtPart38 : Array (Key) := #[
  (1, 2, 14, 29),
  (1, 2, 14, 30),
  (1, 2, 14, 31),
  (1, 2, 14, 32),
  (1, 2, 14, 33),
  (1, 2, 14, 34),
  (1, 2, 14, 35),
  (1, 2, 14, 36),
  (1, 2, 14, 37),
  (1, 2, 15, 24),
  (1, 2, 15, 25),
  (1, 2, 15, 26),
  (1, 2, 15, 27),
  (1, 2, 15, 28),
  (1, 2, 15, 29),
  (1, 2, 15, 30),
  (1, 2, 15, 31),
  (1, 2, 15, 32),
  (1, 2, 15, 33),
  (1, 2, 15, 34)
]

def keysAtPart39 : Array (Key) := #[
  (1, 2, 15, 35),
  (1, 2, 15, 36),
  (1, 2, 15, 37),
  (1, 2, 16, 24),
  (1, 2, 16, 25),
  (1, 2, 16, 26),
  (1, 2, 16, 27),
  (1, 2, 16, 28),
  (1, 2, 16, 29),
  (1, 2, 16, 30),
  (1, 2, 16, 31),
  (1, 2, 16, 32),
  (1, 2, 16, 33),
  (1, 2, 16, 34),
  (1, 2, 16, 35),
  (1, 2, 16, 36),
  (1, 2, 16, 37),
  (1, 2, 17, 24),
  (1, 2, 17, 25),
  (1, 2, 17, 26)
]

def keysAtPart40 : Array (Key) := #[
  (1, 2, 17, 27),
  (1, 2, 17, 28),
  (1, 2, 17, 29),
  (1, 2, 17, 30),
  (1, 2, 17, 31),
  (1, 2, 17, 32),
  (1, 2, 17, 33),
  (1, 2, 17, 34),
  (1, 2, 17, 35),
  (1, 2, 17, 36),
  (1, 2, 17, 37),
  (1, 2, 18, 24),
  (1, 2, 18, 25),
  (1, 2, 18, 26),
  (1, 2, 18, 27),
  (1, 2, 18, 28),
  (1, 2, 18, 29),
  (1, 2, 18, 30),
  (1, 2, 18, 31),
  (1, 2, 18, 32)
]

def keysAtPart41 : Array (Key) := #[
  (1, 2, 18, 33),
  (1, 2, 18, 34),
  (1, 2, 18, 35),
  (1, 2, 18, 36),
  (1, 2, 18, 37),
  (1, 2, 19, 24),
  (1, 2, 19, 25),
  (1, 2, 19, 26),
  (1, 2, 19, 27),
  (1, 2, 19, 28),
  (1, 2, 19, 29),
  (1, 2, 19, 30),
  (1, 2, 19, 31),
  (1, 2, 19, 32),
  (1, 2, 19, 33),
  (1, 2, 19, 34),
  (1, 2, 19, 35),
  (1, 2, 19, 36),
  (1, 2, 19, 37),
  (1, 2, 20, 24)
]

def keysAtPart42 : Array (Key) := #[
  (1, 2, 20, 25),
  (1, 2, 20, 26),
  (1, 2, 20, 27),
  (1, 2, 20, 28),
  (1, 2, 20, 29),
  (1, 2, 20, 30),
  (1, 2, 20, 31),
  (1, 2, 20, 32),
  (1, 2, 20, 33),
  (1, 2, 20, 34),
  (1, 2, 20, 35),
  (1, 2, 20, 36),
  (1, 2, 20, 37),
  (1, 2, 21, 24),
  (1, 2, 21, 25),
  (1, 2, 21, 26),
  (1, 2, 21, 27),
  (1, 2, 21, 28),
  (1, 2, 21, 29),
  (1, 2, 21, 30)
]

def keysAtPart43 : Array (Key) := #[
  (1, 2, 21, 31),
  (1, 2, 21, 32),
  (1, 2, 21, 33),
  (1, 2, 21, 34),
  (1, 2, 21, 35),
  (1, 2, 21, 36),
  (1, 2, 21, 37),
  (1, 2, 22, 24),
  (1, 2, 22, 25),
  (1, 2, 22, 26),
  (1, 2, 22, 27),
  (1, 2, 22, 28),
  (1, 2, 22, 29),
  (1, 2, 22, 30),
  (1, 2, 22, 31),
  (1, 2, 22, 32),
  (1, 2, 22, 33),
  (1, 2, 22, 34),
  (1, 2, 22, 35),
  (1, 2, 22, 37)
]

def keysAtPart44 : Array (Key) := #[
  (1, 2, 24, 37),
  (1, 2, 25, 37),
  (1, 2, 31, 37),
  (1, 9, 0, 10),
  (1, 9, 0, 24),
  (1, 9, 0, 25),
  (1, 9, 0, 26),
  (1, 9, 0, 27),
  (1, 9, 0, 28),
  (1, 9, 0, 29),
  (1, 9, 0, 30),
  (1, 9, 0, 31),
  (1, 9, 0, 32),
  (1, 9, 0, 33),
  (1, 9, 0, 34),
  (1, 9, 3, 10),
  (1, 9, 3, 24),
  (1, 9, 3, 25),
  (1, 9, 3, 26),
  (1, 9, 3, 27)
]

def keysAtPart45 : Array (Key) := #[
  (1, 9, 3, 28),
  (1, 9, 3, 29),
  (1, 9, 3, 30),
  (1, 9, 3, 31),
  (1, 9, 3, 32),
  (1, 9, 3, 33),
  (1, 9, 3, 34),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 10, 14),
  (1, 9, 10, 15),
  (1, 9, 10, 16),
  (1, 9, 10, 17),
  (1, 9, 10, 18),
  (1, 9, 10, 19),
  (1, 9, 10, 20),
  (1, 9, 10, 21),
  (1, 9, 10, 22),
  (1, 9, 10, 23),
  (1, 9, 10, 24)
]

def keysAtPart46 : Array (Key) := #[
  (1, 9, 10, 36),
  (1, 9, 10, 37),
  (1, 9, 11, 23),
  (1, 9, 11, 24),
  (1, 9, 12, 23),
  (1, 9, 12, 24),
  (1, 9, 12, 25),
  (1, 9, 12, 26),
  (1, 9, 12, 27),
  (1, 9, 12, 28),
  (1, 9, 12, 29),
  (1, 9, 12, 30),
  (1, 9, 12, 31),
  (1, 9, 12, 32),
  (1, 9, 12, 33),
  (1, 9, 12, 34),
  (1, 9, 13, 23),
  (1, 9, 13, 24),
  (1, 9, 13, 25),
  (1, 9, 13, 26)
]

def keysAtPart47 : Array (Key) := #[
  (1, 9, 13, 27),
  (1, 9, 13, 28),
  (1, 9, 13, 29),
  (1, 9, 13, 30),
  (1, 9, 13, 31),
  (1, 9, 13, 32),
  (1, 9, 13, 33),
  (1, 9, 13, 34),
  (1, 9, 14, 23),
  (1, 9, 14, 24),
  (1, 9, 14, 25),
  (1, 9, 14, 26),
  (1, 9, 14, 27),
  (1, 9, 14, 28),
  (1, 9, 14, 29),
  (1, 9, 14, 30),
  (1, 9, 14, 31),
  (1, 9, 14, 32),
  (1, 9, 14, 33),
  (1, 9, 14, 34)
]

def keysAtPart48 : Array (Key) := #[
  (1, 9, 15, 23),
  (1, 9, 15, 24),
  (1, 9, 15, 25),
  (1, 9, 15, 26),
  (1, 9, 15, 27),
  (1, 9, 15, 28),
  (1, 9, 15, 29),
  (1, 9, 15, 30),
  (1, 9, 15, 31),
  (1, 9, 15, 32),
  (1, 9, 15, 33),
  (1, 9, 15, 34),
  (1, 9, 16, 23),
  (1, 9, 16, 24),
  (1, 9, 16, 25),
  (1, 9, 16, 26),
  (1, 9, 16, 27),
  (1, 9, 16, 28),
  (1, 9, 16, 29),
  (1, 9, 16, 30)
]

def keysAtPart49 : Array (Key) := #[
  (1, 9, 16, 31),
  (1, 9, 16, 32),
  (1, 9, 16, 33),
  (1, 9, 16, 34),
  (1, 9, 17, 23),
  (1, 9, 17, 24),
  (1, 9, 17, 25),
  (1, 9, 17, 26),
  (1, 9, 17, 27),
  (1, 9, 17, 28),
  (1, 9, 17, 29),
  (1, 9, 17, 30),
  (1, 9, 17, 31),
  (1, 9, 17, 32),
  (1, 9, 17, 33),
  (1, 9, 17, 34),
  (1, 9, 18, 23),
  (1, 9, 18, 24),
  (1, 9, 18, 25),
  (1, 9, 18, 26)
]

def keysAtPart50 : Array (Key) := #[
  (1, 9, 18, 27),
  (1, 9, 18, 28),
  (1, 9, 18, 29),
  (1, 9, 18, 30),
  (1, 9, 18, 31),
  (1, 9, 18, 32),
  (1, 9, 18, 33),
  (1, 9, 18, 34),
  (1, 9, 19, 23),
  (1, 9, 19, 24),
  (1, 9, 19, 25),
  (1, 9, 19, 26),
  (1, 9, 19, 27),
  (1, 9, 19, 28),
  (1, 9, 19, 29),
  (1, 9, 19, 30),
  (1, 9, 19, 31),
  (1, 9, 19, 32),
  (1, 9, 19, 33),
  (1, 9, 19, 34)
]

def keysAtPart51 : Array (Key) := #[
  (1, 9, 20, 23),
  (1, 9, 20, 24),
  (1, 9, 20, 25),
  (1, 9, 20, 26),
  (1, 9, 20, 27),
  (1, 9, 20, 28),
  (1, 9, 20, 29),
  (1, 9, 20, 30),
  (1, 9, 20, 31),
  (1, 9, 20, 32),
  (1, 9, 20, 33),
  (1, 9, 20, 34),
  (1, 9, 21, 23),
  (1, 9, 21, 24),
  (1, 9, 21, 25),
  (1, 9, 21, 26),
  (1, 9, 21, 27),
  (1, 9, 21, 28),
  (1, 9, 21, 29),
  (1, 9, 21, 30)
]

def keysAtPart52 : Array (Key) := #[
  (1, 9, 21, 31),
  (1, 9, 21, 32),
  (1, 9, 21, 33),
  (1, 9, 21, 34),
  (1, 9, 22, 23),
  (1, 9, 22, 24),
  (1, 9, 22, 25),
  (1, 9, 22, 26),
  (1, 9, 22, 27),
  (1, 9, 22, 28),
  (1, 9, 22, 29),
  (1, 9, 22, 30),
  (1, 9, 22, 31),
  (1, 9, 22, 32),
  (1, 9, 22, 33),
  (1, 9, 22, 34),
  (1, 9, 23, 24),
  (1, 9, 23, 25),
  (1, 9, 23, 26),
  (1, 9, 23, 27)
]

def keysAtPart53 : Array (Key) := #[
  (1, 9, 23, 28),
  (1, 9, 23, 29),
  (1, 9, 23, 30),
  (1, 9, 23, 31),
  (1, 9, 23, 32),
  (1, 9, 23, 33),
  (1, 9, 23, 34),
  (1, 9, 23, 35),
  (1, 9, 23, 36),
  (1, 9, 23, 37),
  (1, 9, 24, 25),
  (1, 9, 24, 26),
  (1, 9, 24, 27),
  (1, 9, 24, 28),
  (1, 9, 24, 29),
  (1, 9, 24, 30),
  (1, 9, 24, 31),
  (1, 9, 24, 32),
  (1, 9, 24, 33),
  (1, 9, 24, 34)
]

def keysAtPart54 : Array (Key) := #[
  (1, 9, 24, 35),
  (1, 9, 24, 36),
  (1, 9, 24, 37),
  (1, 9, 25, 36),
  (1, 9, 25, 37),
  (1, 9, 26, 36),
  (1, 9, 26, 37),
  (1, 9, 27, 36),
  (1, 9, 27, 37),
  (1, 9, 28, 36),
  (1, 9, 28, 37),
  (1, 9, 29, 36),
  (1, 9, 29, 37),
  (1, 9, 30, 36),
  (1, 9, 30, 37),
  (1, 9, 31, 36),
  (1, 9, 31, 37),
  (1, 9, 32, 36),
  (1, 9, 32, 37),
  (1, 9, 33, 36)
]

def keysAtPart55 : Array (Key) := #[
  (1, 9, 33, 37),
  (1, 9, 34, 36),
  (1, 9, 34, 37),
  (1, 10, 0, 5),
  (1, 10, 0, 7),
  (1, 10, 0, 22),
  (1, 10, 0, 23),
  (1, 10, 0, 24),
  (1, 10, 0, 25),
  (1, 10, 0, 26),
  (1, 10, 0, 27),
  (1, 10, 0, 28),
  (1, 10, 0, 29),
  (1, 10, 0, 30),
  (1, 10, 0, 31),
  (1, 10, 0, 32),
  (1, 10, 0, 33),
  (1, 10, 0, 34),
  (1, 10, 0, 35),
  (1, 10, 0, 36)
]

def keysAtPart56 : Array (Key) := #[
  (1, 10, 0, 37),
  (1, 10, 3, 5),
  (1, 10, 3, 7),
  (1, 10, 3, 12),
  (1, 10, 3, 16),
  (1, 10, 3, 17),
  (1, 10, 3, 22),
  (1, 10, 3, 23),
  (1, 10, 3, 24),
  (1, 10, 3, 25),
  (1, 10, 3, 26),
  (1, 10, 3, 27),
  (1, 10, 3, 28),
  (1, 10, 3, 29),
  (1, 10, 3, 30),
  (1, 10, 3, 31),
  (1, 10, 3, 32),
  (1, 10, 3, 33),
  (1, 10, 3, 34),
  (1, 10, 3, 35)
]

def keysAtPart57 : Array (Key) := #[
  (1, 10, 3, 36),
  (1, 10, 3, 37),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 4, 14),
  (1, 10, 4, 16),
  (1, 10, 4, 20),
  (1, 10, 4, 21),
  (1, 10, 4, 22),
  (1, 10, 4, 23),
  (1, 10, 4, 24),
  (1, 10, 4, 25),
  (1, 10, 4, 26),
  (1, 10, 4, 27),
  (1, 10, 4, 28),
  (1, 10, 4, 29),
  (1, 10, 4, 30),
  (1, 10, 4, 31),
  (1, 10, 4, 32),
  (1, 10, 4, 33)
]

def keysAtPart58 : Array (Key) := #[
  (1, 10, 4, 34),
  (1, 10, 4, 35),
  (1, 10, 4, 36),
  (1, 10, 4, 37),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 5, 15),
  (1, 10, 5, 16),
  (1, 10, 5, 17),
  (1, 10, 5, 18),
  (1, 10, 5, 19),
  (1, 10, 5, 20),
  (1, 10, 5, 21),
  (1, 10, 5, 23),
  (1, 10, 5, 24),
  (1, 10, 5, 25),
  (1, 10, 5, 26),
  (1, 10, 5, 27),
  (1, 10, 5, 28)
]

def keysAtPart59 : Array (Key) := #[
  (1, 10, 5, 29),
  (1, 10, 5, 30),
  (1, 10, 5, 31),
  (1, 10, 5, 32),
  (1, 10, 5, 33),
  (1, 10, 5, 34),
  (1, 10, 5, 35),
  (1, 10, 5, 36),
  (1, 10, 5, 37),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 6, 14),
  (1, 10, 6, 16),
  (1, 10, 6, 17),
  (1, 10, 6, 20),
  (1, 10, 6, 21),
  (1, 10, 6, 22),
  (1, 10, 6, 23),
  (1, 10, 6, 24),
  (1, 10, 6, 25)
]

def keysAtPart60 : Array (Key) := #[
  (1, 10, 6, 26),
  (1, 10, 6, 27),
  (1, 10, 6, 28),
  (1, 10, 6, 29),
  (1, 10, 6, 30),
  (1, 10, 6, 31),
  (1, 10, 6, 32),
  (1, 10, 6, 33),
  (1, 10, 6, 34),
  (1, 10, 6, 35),
  (1, 10, 6, 36),
  (1, 10, 6, 37),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 15),
  (1, 10, 7, 16),
  (1, 10, 7, 17),
  (1, 10, 7, 18),
  (1, 10, 7, 19)
]

def keysAtPart61 : Array (Key) := #[
  (1, 10, 7, 23),
  (1, 10, 7, 24),
  (1, 10, 7, 25),
  (1, 10, 7, 26),
  (1, 10, 7, 27),
  (1, 10, 7, 28),
  (1, 10, 7, 29),
  (1, 10, 7, 30),
  (1, 10, 7, 31),
  (1, 10, 7, 32),
  (1, 10, 7, 33),
  (1, 10, 7, 34),
  (1, 10, 7, 35),
  (1, 10, 7, 36),
  (1, 10, 7, 37),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 8, 14),
  (1, 10, 8, 16),
  (1, 10, 8, 20)
]

def keysAtPart62 : Array (Key) := #[
  (1, 10, 8, 21),
  (1, 10, 8, 22),
  (1, 10, 8, 23),
  (1, 10, 8, 24),
  (1, 10, 8, 25),
  (1, 10, 8, 26),
  (1, 10, 8, 27),
  (1, 10, 8, 28),
  (1, 10, 8, 29),
  (1, 10, 8, 30),
  (1, 10, 8, 31),
  (1, 10, 8, 32),
  (1, 10, 8, 33),
  (1, 10, 8, 34),
  (1, 10, 8, 35),
  (1, 10, 8, 36),
  (1, 10, 8, 37),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14)
]

def keysAtPart63 : Array (Key) := #[
  (1, 10, 9, 16),
  (1, 10, 9, 20),
  (1, 10, 9, 21),
  (1, 10, 9, 22),
  (1, 10, 9, 23),
  (1, 10, 9, 24),
  (1, 10, 9, 25),
  (1, 10, 9, 26),
  (1, 10, 9, 27),
  (1, 10, 9, 28),
  (1, 10, 9, 29),
  (1, 10, 9, 30),
  (1, 10, 9, 31),
  (1, 10, 9, 32),
  (1, 10, 9, 33),
  (1, 10, 9, 34),
  (1, 10, 9, 35),
  (1, 10, 9, 36),
  (1, 10, 9, 37),
  (1, 10, 12, 13)
]

def keysAtPart64 : Array (Key) := #[
  (1, 10, 12, 14),
  (1, 10, 12, 15),
  (1, 10, 12, 16),
  (1, 10, 12, 17),
  (1, 10, 12, 18),
  (1, 10, 12, 19),
  (1, 10, 12, 20),
  (1, 10, 12, 21),
  (1, 10, 12, 22),
  (1, 10, 12, 23),
  (1, 10, 12, 24),
  (1, 10, 12, 25),
  (1, 10, 12, 26),
  (1, 10, 12, 27),
  (1, 10, 12, 28),
  (1, 10, 12, 29),
  (1, 10, 12, 30),
  (1, 10, 12, 31),
  (1, 10, 12, 32),
  (1, 10, 12, 33)
]

def keysAtPart65 : Array (Key) := #[
  (1, 10, 12, 34),
  (1, 10, 12, 35),
  (1, 10, 12, 36),
  (1, 10, 12, 37),
  (1, 10, 13, 17),
  (1, 10, 13, 22),
  (1, 10, 13, 23),
  (1, 10, 13, 24),
  (1, 10, 13, 25),
  (1, 10, 13, 26),
  (1, 10, 13, 27),
  (1, 10, 13, 28),
  (1, 10, 13, 29),
  (1, 10, 13, 30),
  (1, 10, 13, 31),
  (1, 10, 13, 32),
  (1, 10, 13, 33),
  (1, 10, 13, 34),
  (1, 10, 13, 35),
  (1, 10, 13, 36)
]

def keysAtPart66 : Array (Key) := #[
  (1, 10, 13, 37),
  (1, 10, 14, 17),
  (1, 10, 14, 22),
  (1, 10, 14, 23),
  (1, 10, 14, 24),
  (1, 10, 14, 25),
  (1, 10, 14, 26),
  (1, 10, 14, 27),
  (1, 10, 14, 28),
  (1, 10, 14, 29),
  (1, 10, 14, 30),
  (1, 10, 14, 31),
  (1, 10, 14, 32),
  (1, 10, 14, 33),
  (1, 10, 14, 34),
  (1, 10, 14, 35),
  (1, 10, 14, 36),
  (1, 10, 14, 37),
  (1, 10, 15, 22),
  (1, 10, 15, 23)
]

def keysAtPart67 : Array (Key) := #[
  (1, 10, 15, 24),
  (1, 10, 15, 25),
  (1, 10, 15, 26),
  (1, 10, 15, 27),
  (1, 10, 15, 28),
  (1, 10, 15, 29),
  (1, 10, 15, 30),
  (1, 10, 15, 31),
  (1, 10, 15, 32),
  (1, 10, 15, 33),
  (1, 10, 15, 34),
  (1, 10, 15, 35),
  (1, 10, 15, 36),
  (1, 10, 15, 37),
  (1, 10, 16, 22),
  (1, 10, 16, 23),
  (1, 10, 16, 24),
  (1, 10, 16, 25),
  (1, 10, 16, 26),
  (1, 10, 16, 27)
]

def keysAtPart68 : Array (Key) := #[
  (1, 10, 16, 28),
  (1, 10, 16, 29),
  (1, 10, 16, 30),
  (1, 10, 16, 31),
  (1, 10, 16, 32),
  (1, 10, 16, 33),
  (1, 10, 16, 34),
  (1, 10, 16, 35),
  (1, 10, 16, 36),
  (1, 10, 16, 37),
  (1, 10, 17, 20),
  (1, 10, 17, 21),
  (1, 10, 17, 22),
  (1, 10, 17, 23),
  (1, 10, 17, 24),
  (1, 10, 17, 25),
  (1, 10, 17, 26),
  (1, 10, 17, 27),
  (1, 10, 17, 28),
  (1, 10, 17, 29)
]

def keysAtPart69 : Array (Key) := #[
  (1, 10, 17, 30),
  (1, 10, 17, 31),
  (1, 10, 17, 32),
  (1, 10, 17, 33),
  (1, 10, 17, 34),
  (1, 10, 17, 35),
  (1, 10, 17, 36),
  (1, 10, 17, 37),
  (1, 10, 18, 22),
  (1, 10, 18, 23),
  (1, 10, 18, 24),
  (1, 10, 18, 25),
  (1, 10, 18, 26),
  (1, 10, 18, 27),
  (1, 10, 18, 28),
  (1, 10, 18, 29),
  (1, 10, 18, 30),
  (1, 10, 18, 31),
  (1, 10, 18, 32),
  (1, 10, 18, 33)
]

def keysAtPart70 : Array (Key) := #[
  (1, 10, 18, 34),
  (1, 10, 18, 35),
  (1, 10, 18, 36),
  (1, 10, 18, 37),
  (1, 10, 19, 22),
  (1, 10, 19, 23),
  (1, 10, 19, 24),
  (1, 10, 19, 25),
  (1, 10, 19, 26),
  (1, 10, 19, 27),
  (1, 10, 19, 28),
  (1, 10, 19, 29),
  (1, 10, 19, 30),
  (1, 10, 19, 31),
  (1, 10, 19, 32),
  (1, 10, 19, 33),
  (1, 10, 19, 34),
  (1, 10, 19, 35),
  (1, 10, 19, 36),
  (1, 10, 19, 37)
]

def keysAtPart71 : Array (Key) := #[
  (1, 10, 20, 23),
  (1, 10, 20, 24),
  (1, 10, 20, 25),
  (1, 10, 20, 26),
  (1, 10, 20, 27),
  (1, 10, 20, 28),
  (1, 10, 20, 29),
  (1, 10, 20, 30),
  (1, 10, 20, 31),
  (1, 10, 20, 32),
  (1, 10, 20, 33),
  (1, 10, 20, 34),
  (1, 10, 20, 35),
  (1, 10, 20, 36),
  (1, 10, 20, 37),
  (1, 10, 21, 23),
  (1, 10, 21, 24),
  (1, 10, 21, 25),
  (1, 10, 21, 26),
  (1, 10, 21, 27)
]

def keysAtPart72 : Array (Key) := #[
  (1, 10, 21, 28),
  (1, 10, 21, 29),
  (1, 10, 21, 30),
  (1, 10, 21, 31),
  (1, 10, 21, 32),
  (1, 10, 21, 33),
  (1, 10, 21, 34),
  (1, 10, 21, 35),
  (1, 10, 21, 36),
  (1, 10, 21, 37),
  (1, 10, 22, 23),
  (1, 10, 22, 24),
  (1, 10, 22, 25),
  (1, 10, 22, 26),
  (1, 10, 22, 27),
  (1, 10, 22, 28),
  (1, 10, 22, 29),
  (1, 10, 22, 30),
  (1, 10, 22, 31),
  (1, 10, 22, 32)
]

def keysAtPart73 : Array (Key) := #[
  (1, 10, 22, 33),
  (1, 10, 22, 34),
  (1, 10, 22, 35),
  (1, 10, 22, 36),
  (1, 10, 22, 37),
  (1, 10, 23, 37),
  (1, 10, 24, 37),
  (1, 10, 25, 37),
  (1, 11, 1, 2),
  (1, 11, 1, 3),
  (1, 11, 1, 4),
  (1, 11, 1, 8),
  (1, 11, 1, 9),
  (1, 11, 1, 13),
  (1, 11, 1, 14),
  (1, 11, 1, 15),
  (1, 11, 1, 16),
  (1, 11, 1, 17),
  (1, 11, 1, 18),
  (1, 11, 1, 19)
]

def keysAtPart74 : Array (Key) := #[
  (1, 11, 1, 20),
  (1, 11, 1, 21),
  (1, 11, 1, 22),
  (1, 11, 1, 23),
  (1, 11, 2, 10),
  (1, 11, 2, 19),
  (1, 11, 2, 21),
  (1, 11, 2, 37),
  (1, 11, 3, 10),
  (1, 11, 3, 13),
  (1, 11, 3, 17),
  (1, 11, 3, 18),
  (1, 11, 3, 19),
  (1, 11, 3, 20),
  (1, 11, 3, 21),
  (1, 11, 3, 37),
  (1, 11, 4, 10),
  (1, 11, 4, 13),
  (1, 11, 4, 19),
  (1, 11, 4, 21)
]

def keysAtPart75 : Array (Key) := #[
  (1, 11, 4, 37),
  (1, 11, 5, 13),
  (1, 11, 5, 19),
  (1, 11, 5, 21),
  (1, 11, 5, 37),
  (1, 11, 6, 13),
  (1, 11, 6, 19),
  (1, 11, 6, 21),
  (1, 11, 6, 37),
  (1, 11, 7, 13),
  (1, 11, 7, 37),
  (1, 11, 8, 10),
  (1, 11, 8, 13),
  (1, 11, 8, 19),
  (1, 11, 8, 21),
  (1, 11, 8, 37),
  (1, 11, 9, 10),
  (1, 11, 9, 13),
  (1, 11, 9, 37),
  (1, 11, 10, 13)
]

def keysAtPart76 : Array (Key) := #[
  (1, 11, 10, 14),
  (1, 11, 10, 15),
  (1, 11, 10, 16),
  (1, 11, 10, 17),
  (1, 11, 10, 18),
  (1, 11, 10, 19),
  (1, 11, 10, 20),
  (1, 11, 10, 21),
  (1, 11, 10, 22),
  (1, 11, 10, 23),
  (1, 11, 13, 14),
  (1, 11, 13, 15),
  (1, 11, 13, 16),
  (1, 11, 13, 17),
  (1, 11, 13, 18),
  (1, 11, 13, 19),
  (1, 11, 13, 20),
  (1, 11, 13, 21),
  (1, 11, 13, 22),
  (1, 11, 13, 27)
]

def keysAtPart77 : Array (Key) := #[
  (1, 11, 13, 37),
  (1, 11, 14, 17),
  (1, 11, 14, 18),
  (1, 11, 14, 19),
  (1, 11, 14, 20),
  (1, 11, 14, 21),
  (1, 11, 14, 37),
  (1, 11, 15, 17),
  (1, 11, 15, 18),
  (1, 11, 15, 19),
  (1, 11, 15, 20),
  (1, 11, 15, 21),
  (1, 11, 15, 37),
  (1, 11, 16, 17),
  (1, 11, 16, 18),
  (1, 11, 16, 19),
  (1, 11, 16, 20),
  (1, 11, 16, 21),
  (1, 11, 16, 37),
  (1, 11, 17, 21)
]

def keysAtPart78 : Array (Key) := #[
  (1, 11, 17, 22),
  (1, 11, 17, 27),
  (1, 11, 17, 37),
  (1, 11, 18, 21),
  (1, 11, 18, 22),
  (1, 11, 18, 27),
  (1, 11, 18, 37),
  (1, 11, 19, 21),
  (1, 11, 19, 23),
  (1, 11, 19, 25),
  (1, 11, 19, 37),
  (1, 11, 20, 37),
  (1, 11, 21, 23),
  (1, 11, 21, 25),
  (1, 11, 21, 37),
  (1, 11, 22, 37),
  (1, 11, 25, 37),
  (1, 12, 0, 11),
  (1, 12, 0, 20),
  (1, 12, 0, 21)
]

def keysAtPart79 : Array (Key) := #[
  (1, 12, 0, 22),
  (1, 12, 0, 23),
  (1, 12, 0, 24),
  (1, 12, 0, 25),
  (1, 12, 0, 26),
  (1, 12, 0, 27),
  (1, 12, 0, 28),
  (1, 12, 0, 29),
  (1, 12, 0, 30),
  (1, 12, 0, 31),
  (1, 12, 0, 32),
  (1, 12, 0, 33),
  (1, 12, 0, 34),
  (1, 12, 0, 35),
  (1, 12, 0, 36),
  (1, 12, 0, 37),
  (1, 12, 1, 4),
  (1, 12, 1, 5),
  (1, 12, 1, 6),
  (1, 12, 1, 7)
]

def keysAtPart80 : Array (Key) := #[
  (1, 12, 1, 8),
  (1, 12, 1, 9),
  (1, 12, 1, 11),
  (1, 12, 1, 19),
  (1, 12, 1, 20),
  (1, 12, 1, 21),
  (1, 12, 1, 22),
  (1, 12, 1, 24),
  (1, 12, 1, 25),
  (1, 12, 1, 26),
  (1, 12, 1, 27),
  (1, 12, 1, 28),
  (1, 12, 1, 29),
  (1, 12, 1, 30),
  (1, 12, 1, 31),
  (1, 12, 1, 32),
  (1, 12, 1, 33),
  (1, 12, 1, 34),
  (1, 12, 1, 35),
  (1, 12, 1, 36)
]

def keysAtPart81 : Array (Key) := #[
  (1, 12, 3, 11),
  (1, 12, 3, 14),
  (1, 12, 3, 20),
  (1, 12, 3, 21),
  (1, 12, 3, 22),
  (1, 12, 3, 23),
  (1, 12, 3, 24),
  (1, 12, 3, 25),
  (1, 12, 3, 26),
  (1, 12, 3, 27),
  (1, 12, 3, 28),
  (1, 12, 3, 29),
  (1, 12, 3, 30),
  (1, 12, 3, 31),
  (1, 12, 3, 32),
  (1, 12, 3, 33),
  (1, 12, 3, 34),
  (1, 12, 3, 35),
  (1, 12, 3, 36),
  (1, 12, 3, 37)
]

def keysAtPart82 : Array (Key) := #[
  (1, 12, 4, 14),
  (1, 12, 4, 23),
  (1, 12, 4, 37),
  (1, 12, 5, 14),
  (1, 12, 5, 23),
  (1, 12, 5, 37),
  (1, 12, 6, 14),
  (1, 12, 6, 23),
  (1, 12, 6, 37),
  (1, 12, 7, 14),
  (1, 12, 7, 23),
  (1, 12, 7, 37),
  (1, 12, 8, 14),
  (1, 12, 8, 23),
  (1, 12, 8, 37),
  (1, 12, 9, 14),
  (1, 12, 9, 23),
  (1, 12, 9, 37),
  (1, 12, 11, 14),
  (1, 12, 11, 15)
]

def keysAtPart83 : Array (Key) := #[
  (1, 12, 11, 16),
  (1, 12, 11, 17),
  (1, 12, 11, 18),
  (1, 12, 14, 15),
  (1, 12, 14, 16),
  (1, 12, 14, 17),
  (1, 12, 14, 18),
  (1, 12, 14, 19),
  (1, 12, 14, 20),
  (1, 12, 14, 21),
  (1, 12, 14, 22),
  (1, 12, 14, 23),
  (1, 12, 14, 24),
  (1, 12, 14, 25),
  (1, 12, 14, 26),
  (1, 12, 14, 27),
  (1, 12, 14, 28),
  (1, 12, 14, 29),
  (1, 12, 14, 30),
  (1, 12, 14, 31)
]

def keysAtPart84 : Array (Key) := #[
  (1, 12, 14, 32),
  (1, 12, 14, 33),
  (1, 12, 14, 34),
  (1, 12, 14, 35),
  (1, 12, 14, 36),
  (1, 12, 14, 37),
  (1, 12, 15, 20),
  (1, 12, 15, 21),
  (1, 12, 15, 22),
  (1, 12, 15, 23),
  (1, 12, 15, 24),
  (1, 12, 15, 25),
  (1, 12, 15, 26),
  (1, 12, 15, 27),
  (1, 12, 15, 28),
  (1, 12, 15, 29),
  (1, 12, 15, 30),
  (1, 12, 15, 31),
  (1, 12, 15, 32),
  (1, 12, 15, 33)
]

def keysAtPart85 : Array (Key) := #[
  (1, 12, 15, 34),
  (1, 12, 15, 35),
  (1, 12, 15, 36),
  (1, 12, 15, 37),
  (1, 12, 16, 20),
  (1, 12, 16, 21),
  (1, 12, 16, 22),
  (1, 12, 16, 23),
  (1, 12, 16, 24),
  (1, 12, 16, 25),
  (1, 12, 16, 26),
  (1, 12, 16, 27),
  (1, 12, 16, 28),
  (1, 12, 16, 29),
  (1, 12, 16, 30),
  (1, 12, 16, 31),
  (1, 12, 16, 32),
  (1, 12, 16, 33),
  (1, 12, 16, 34),
  (1, 12, 16, 35)
]

def keysAtPart86 : Array (Key) := #[
  (1, 12, 16, 36),
  (1, 12, 16, 37),
  (1, 12, 17, 20),
  (1, 12, 17, 21),
  (1, 12, 17, 22),
  (1, 12, 17, 23),
  (1, 12, 17, 24),
  (1, 12, 17, 25),
  (1, 12, 17, 26),
  (1, 12, 17, 27),
  (1, 12, 17, 28),
  (1, 12, 17, 29),
  (1, 12, 17, 30),
  (1, 12, 17, 31),
  (1, 12, 17, 32),
  (1, 12, 17, 33),
  (1, 12, 17, 34),
  (1, 12, 17, 35),
  (1, 12, 17, 36),
  (1, 12, 17, 37)
]

def keysAtPart87 : Array (Key) := #[
  (1, 12, 18, 20),
  (1, 12, 18, 21),
  (1, 12, 18, 22),
  (1, 12, 18, 23),
  (1, 12, 18, 24),
  (1, 12, 18, 25),
  (1, 12, 18, 26),
  (1, 12, 18, 27),
  (1, 12, 18, 28),
  (1, 12, 18, 29),
  (1, 12, 18, 30),
  (1, 12, 18, 31),
  (1, 12, 18, 32),
  (1, 12, 18, 33),
  (1, 12, 18, 34),
  (1, 12, 18, 35),
  (1, 12, 18, 36),
  (1, 12, 18, 37),
  (1, 12, 19, 23),
  (1, 12, 19, 37)
]

def keysAtPart88 : Array (Key) := #[
  (1, 12, 20, 23),
  (1, 12, 20, 37),
  (1, 12, 21, 23),
  (1, 12, 21, 37),
  (1, 12, 22, 23),
  (1, 12, 22, 37),
  (1, 12, 23, 25),
  (1, 12, 25, 37),
  (1, 13, 1, 2),
  (1, 13, 1, 3),
  (1, 13, 1, 4),
  (1, 13, 1, 8),
  (1, 13, 1, 9),
  (1, 13, 1, 15),
  (1, 13, 1, 16),
  (1, 13, 1, 17),
  (1, 13, 1, 18),
  (1, 13, 1, 19),
  (1, 13, 1, 20),
  (1, 13, 1, 21)
]

def keysAtPart89 : Array (Key) := #[
  (1, 13, 1, 22),
  (1, 13, 1, 23),
  (1, 13, 1, 37),
  (1, 13, 2, 5),
  (1, 13, 2, 6),
  (1, 13, 2, 7),
  (1, 13, 2, 10),
  (1, 13, 2, 12),
  (1, 13, 3, 10),
  (1, 13, 3, 12),
  (1, 13, 3, 15),
  (1, 13, 3, 21),
  (1, 13, 3, 22),
  (1, 13, 3, 27),
  (1, 13, 3, 37),
  (1, 13, 4, 10),
  (1, 13, 4, 12),
  (1, 13, 4, 15),
  (1, 13, 4, 16),
  (1, 13, 4, 17)
]

def keysAtPart90 : Array (Key) := #[
  (1, 13, 4, 20),
  (1, 13, 4, 21),
  (1, 13, 5, 15),
  (1, 13, 5, 16),
  (1, 13, 5, 17),
  (1, 13, 5, 20),
  (1, 13, 5, 21),
  (1, 13, 5, 22),
  (1, 13, 5, 23),
  (1, 13, 6, 15),
  (1, 13, 6, 16),
  (1, 13, 6, 17),
  (1, 13, 6, 20),
  (1, 13, 6, 21),
  (1, 13, 6, 22),
  (1, 13, 6, 23),
  (1, 13, 7, 15),
  (1, 13, 7, 16),
  (1, 13, 7, 17),
  (1, 13, 7, 20)
]

def keysAtPart91 : Array (Key) := #[
  (1, 13, 7, 21),
  (1, 13, 7, 22),
  (1, 13, 7, 23),
  (1, 13, 8, 10),
  (1, 13, 8, 12),
  (1, 13, 8, 15),
  (1, 13, 8, 16),
  (1, 13, 8, 17),
  (1, 13, 8, 20),
  (1, 13, 8, 21),
  (1, 13, 9, 10),
  (1, 13, 9, 12),
  (1, 13, 9, 15),
  (1, 13, 9, 16),
  (1, 13, 9, 17),
  (1, 13, 9, 20),
  (1, 13, 9, 21),
  (1, 13, 10, 15),
  (1, 13, 10, 16),
  (1, 13, 10, 17)
]

def keysAtPart92 : Array (Key) := #[
  (1, 13, 10, 18),
  (1, 13, 10, 19),
  (1, 13, 10, 20),
  (1, 13, 10, 21),
  (1, 13, 10, 22),
  (1, 13, 10, 23),
  (1, 13, 10, 37),
  (1, 13, 12, 15),
  (1, 13, 12, 16),
  (1, 13, 12, 17),
  (1, 13, 12, 18),
  (1, 13, 12, 19),
  (1, 13, 12, 20),
  (1, 13, 12, 21),
  (1, 13, 12, 22),
  (1, 13, 12, 23),
  (1, 13, 12, 37),
  (1, 13, 15, 16),
  (1, 13, 15, 17),
  (1, 13, 15, 18)
]

def keysAtPart93 : Array (Key) := #[
  (1, 13, 15, 19),
  (1, 13, 15, 20),
  (1, 13, 15, 21),
  (1, 13, 15, 22),
  (1, 13, 15, 27),
  (1, 13, 15, 37),
  (1, 13, 16, 37),
  (1, 13, 17, 37),
  (1, 13, 18, 21),
  (1, 13, 18, 22),
  (1, 13, 18, 27),
  (1, 13, 18, 37),
  (1, 13, 19, 21),
  (1, 13, 19, 22),
  (1, 13, 19, 27),
  (1, 13, 19, 37),
  (1, 13, 20, 37),
  (1, 13, 21, 37),
  (1, 14, 0, 11),
  (1, 14, 0, 13)
]

def keysAtPart94 : Array (Key) := #[
  (1, 14, 0, 20),
  (1, 14, 0, 21),
  (1, 14, 0, 22),
  (1, 14, 0, 23),
  (1, 14, 0, 24),
  (1, 14, 0, 25),
  (1, 14, 0, 26),
  (1, 14, 0, 27),
  (1, 14, 0, 28),
  (1, 14, 0, 29),
  (1, 14, 0, 30),
  (1, 14, 0, 31),
  (1, 14, 0, 32),
  (1, 14, 0, 33),
  (1, 14, 0, 34),
  (1, 14, 0, 35),
  (1, 14, 0, 36),
  (1, 14, 0, 37),
  (1, 14, 1, 11),
  (1, 14, 1, 13)
]

def keysAtPart95 : Array (Key) := #[
  (1, 14, 1, 22),
  (1, 14, 1, 23),
  (1, 14, 1, 24),
  (1, 14, 1, 25),
  (1, 14, 1, 26),
  (1, 14, 1, 28),
  (1, 14, 1, 29),
  (1, 14, 1, 30),
  (1, 14, 1, 31),
  (1, 14, 1, 32),
  (1, 14, 1, 33),
  (1, 14, 1, 34),
  (1, 14, 1, 35),
  (1, 14, 1, 36),
  (1, 14, 3, 16),
  (1, 14, 3, 20),
  (1, 14, 3, 21),
  (1, 14, 3, 22),
  (1, 14, 3, 27),
  (1, 14, 3, 37)
]

def keysAtPart96 : Array (Key) := #[
  (1, 14, 4, 16),
  (1, 14, 4, 20),
  (1, 14, 4, 21),
  (1, 14, 4, 22),
  (1, 14, 4, 27),
  (1, 14, 4, 37),
  (1, 14, 5, 16),
  (1, 14, 5, 20),
  (1, 14, 5, 21),
  (1, 14, 5, 22),
  (1, 14, 5, 27),
  (1, 14, 5, 37),
  (1, 14, 6, 16),
  (1, 14, 6, 20),
  (1, 14, 6, 21),
  (1, 14, 6, 22),
  (1, 14, 6, 27),
  (1, 14, 6, 37),
  (1, 14, 7, 16),
  (1, 14, 7, 20)
]

def keysAtPart97 : Array (Key) := #[
  (1, 14, 7, 21),
  (1, 14, 7, 22),
  (1, 14, 7, 27),
  (1, 14, 7, 37),
  (1, 14, 8, 16),
  (1, 14, 8, 20),
  (1, 14, 8, 21),
  (1, 14, 8, 22),
  (1, 14, 8, 27),
  (1, 14, 8, 37),
  (1, 14, 9, 16),
  (1, 14, 9, 20),
  (1, 14, 9, 21),
  (1, 14, 9, 22),
  (1, 14, 9, 27),
  (1, 14, 9, 37),
  (1, 14, 10, 11),
  (1, 14, 10, 13),
  (1, 14, 10, 22),
  (1, 14, 10, 23)
]

def keysAtPart98 : Array (Key) := #[
  (1, 14, 10, 24),
  (1, 14, 10, 25),
  (1, 14, 10, 26),
  (1, 14, 10, 28),
  (1, 14, 10, 29),
  (1, 14, 10, 30),
  (1, 14, 10, 31),
  (1, 14, 10, 32),
  (1, 14, 10, 33),
  (1, 14, 10, 34),
  (1, 14, 10, 35),
  (1, 14, 10, 36),
  (1, 14, 11, 16),
  (1, 14, 11, 17),
  (1, 14, 11, 18),
  (1, 14, 11, 19),
  (1, 14, 13, 16),
  (1, 14, 13, 17),
  (1, 14, 13, 18),
  (1, 14, 13, 19)
]

def keysAtPart99 : Array (Key) := #[
  (1, 14, 16, 17),
  (1, 14, 16, 18),
  (1, 14, 16, 19),
  (1, 14, 16, 20),
  (1, 14, 16, 22),
  (1, 14, 16, 23),
  (1, 14, 16, 24),
  (1, 14, 16, 25),
  (1, 14, 16, 26),
  (1, 14, 16, 27),
  (1, 14, 16, 28),
  (1, 14, 16, 29),
  (1, 14, 16, 30),
  (1, 14, 16, 31),
  (1, 14, 16, 32),
  (1, 14, 16, 33),
  (1, 14, 16, 34),
  (1, 14, 16, 35),
  (1, 14, 16, 36),
  (1, 14, 16, 37)
]

def keysAtPart100 : Array (Key) := #[
  (1, 14, 17, 20),
  (1, 14, 17, 21),
  (1, 14, 17, 22),
  (1, 14, 17, 23),
  (1, 14, 17, 24),
  (1, 14, 17, 25),
  (1, 14, 17, 26),
  (1, 14, 17, 27),
  (1, 14, 17, 28),
  (1, 14, 17, 29),
  (1, 14, 17, 30),
  (1, 14, 17, 31),
  (1, 14, 17, 32),
  (1, 14, 17, 33),
  (1, 14, 17, 34),
  (1, 14, 17, 35),
  (1, 14, 17, 36),
  (1, 14, 17, 37),
  (1, 14, 18, 20),
  (1, 14, 18, 21)
]

def keysAtPart101 : Array (Key) := #[
  (1, 14, 18, 22),
  (1, 14, 18, 23),
  (1, 14, 18, 24),
  (1, 14, 18, 25),
  (1, 14, 18, 26),
  (1, 14, 18, 27),
  (1, 14, 18, 28),
  (1, 14, 18, 29),
  (1, 14, 18, 30),
  (1, 14, 18, 31),
  (1, 14, 18, 32),
  (1, 14, 18, 33),
  (1, 14, 18, 34),
  (1, 14, 18, 35),
  (1, 14, 18, 36),
  (1, 14, 18, 37),
  (1, 14, 19, 20),
  (1, 14, 19, 21),
  (1, 14, 19, 22),
  (1, 14, 19, 23)
]

def keysAtPart102 : Array (Key) := #[
  (1, 14, 19, 24),
  (1, 14, 19, 25),
  (1, 14, 19, 26),
  (1, 14, 19, 27),
  (1, 14, 19, 28),
  (1, 14, 19, 29),
  (1, 14, 19, 30),
  (1, 14, 19, 31),
  (1, 14, 19, 32),
  (1, 14, 19, 33),
  (1, 14, 19, 34),
  (1, 14, 19, 35),
  (1, 14, 19, 36),
  (1, 14, 19, 37),
  (1, 14, 20, 37),
  (1, 14, 21, 37),
  (1, 14, 22, 37),
  (1, 14, 23, 37),
  (1, 14, 24, 37),
  (1, 14, 25, 37)
]

def keysAtPart103 : Array (Key) := #[
  (1, 15, 1, 2),
  (1, 15, 1, 3),
  (1, 15, 1, 4),
  (1, 15, 1, 6),
  (1, 15, 1, 7),
  (1, 15, 1, 8),
  (1, 15, 1, 9),
  (1, 15, 1, 17),
  (1, 15, 1, 18),
  (1, 15, 1, 19),
  (1, 15, 1, 20),
  (1, 15, 1, 23),
  (1, 15, 2, 5),
  (1, 15, 2, 10),
  (1, 15, 2, 12),
  (1, 15, 2, 14),
  (1, 15, 2, 21),
  (1, 15, 2, 22),
  (1, 15, 2, 27),
  (1, 15, 2, 37)
]

def keysAtPart104 : Array (Key) := #[
  (1, 15, 3, 5),
  (1, 15, 3, 10),
  (1, 15, 3, 12),
  (1, 15, 3, 14),
  (1, 15, 3, 17),
  (1, 15, 3, 18),
  (1, 15, 3, 19),
  (1, 15, 3, 20),
  (1, 15, 3, 21),
  (1, 15, 3, 37),
  (1, 15, 4, 5),
  (1, 15, 4, 10),
  (1, 15, 4, 12),
  (1, 15, 4, 14),
  (1, 15, 4, 17),
  (1, 15, 4, 18),
  (1, 15, 4, 19),
  (1, 15, 4, 20),
  (1, 15, 4, 21),
  (1, 15, 4, 37)
]

def keysAtPart105 : Array (Key) := #[
  (1, 15, 5, 6),
  (1, 15, 5, 7),
  (1, 15, 5, 8),
  (1, 15, 5, 9),
  (1, 15, 5, 17),
  (1, 15, 5, 18),
  (1, 15, 5, 19),
  (1, 15, 5, 20),
  (1, 15, 5, 21),
  (1, 15, 5, 22),
  (1, 15, 5, 23),
  (1, 15, 5, 37),
  (1, 15, 6, 10),
  (1, 15, 6, 12),
  (1, 15, 6, 14),
  (1, 15, 6, 17),
  (1, 15, 6, 18),
  (1, 15, 6, 19),
  (1, 15, 6, 20),
  (1, 15, 6, 21)
]

def keysAtPart106 : Array (Key) := #[
  (1, 15, 6, 37),
  (1, 15, 7, 10),
  (1, 15, 7, 12),
  (1, 15, 7, 14),
  (1, 15, 7, 17),
  (1, 15, 7, 18),
  (1, 15, 7, 19),
  (1, 15, 7, 20),
  (1, 15, 7, 21),
  (1, 15, 7, 37),
  (1, 15, 8, 10),
  (1, 15, 8, 12),
  (1, 15, 8, 14),
  (1, 15, 8, 17),
  (1, 15, 8, 18),
  (1, 15, 8, 19),
  (1, 15, 8, 20),
  (1, 15, 8, 21),
  (1, 15, 8, 37),
  (1, 15, 9, 10)
]

def keysAtPart107 : Array (Key) := #[
  (1, 15, 9, 12),
  (1, 15, 9, 14),
  (1, 15, 9, 17),
  (1, 15, 9, 18),
  (1, 15, 9, 19),
  (1, 15, 9, 20),
  (1, 15, 9, 21),
  (1, 15, 9, 37),
  (1, 15, 10, 17),
  (1, 15, 10, 18),
  (1, 15, 10, 19),
  (1, 15, 10, 20),
  (1, 15, 10, 23),
  (1, 15, 12, 17),
  (1, 15, 12, 18),
  (1, 15, 12, 19),
  (1, 15, 12, 20),
  (1, 15, 12, 23),
  (1, 15, 14, 17),
  (1, 15, 14, 18)
]

def keysAtPart108 : Array (Key) := #[
  (1, 15, 14, 19),
  (1, 15, 14, 20),
  (1, 15, 14, 23),
  (1, 15, 17, 18),
  (1, 15, 17, 19),
  (1, 15, 17, 20),
  (1, 15, 17, 21),
  (1, 15, 17, 22),
  (1, 15, 17, 27),
  (1, 15, 17, 37),
  (1, 15, 18, 21),
  (1, 15, 18, 22),
  (1, 15, 18, 27),
  (1, 15, 18, 37),
  (1, 15, 19, 21),
  (1, 15, 19, 22),
  (1, 15, 19, 27),
  (1, 15, 19, 37),
  (1, 15, 20, 21),
  (1, 15, 20, 22)
]

def keysAtPart109 : Array (Key) := #[
  (1, 15, 20, 27),
  (1, 15, 20, 37),
  (1, 15, 21, 23),
  (1, 15, 21, 24),
  (1, 15, 21, 25),
  (1, 15, 22, 23),
  (1, 15, 22, 24),
  (1, 15, 22, 25),
  (1, 15, 23, 27),
  (1, 15, 23, 37),
  (1, 15, 24, 37),
  (1, 15, 25, 37),
  (1, 16, 0, 11),
  (1, 16, 0, 13),
  (1, 16, 0, 15),
  (1, 16, 0, 23),
  (1, 16, 0, 24),
  (1, 16, 0, 25),
  (1, 16, 0, 26),
  (1, 16, 0, 27)
]

def keysAtPart110 : Array (Key) := #[
  (1, 16, 0, 28),
  (1, 16, 0, 29),
  (1, 16, 0, 30),
  (1, 16, 0, 31),
  (1, 16, 0, 32),
  (1, 16, 0, 33),
  (1, 16, 0, 34),
  (1, 16, 0, 35),
  (1, 16, 0, 36),
  (1, 16, 0, 37),
  (1, 16, 3, 11),
  (1, 16, 3, 13),
  (1, 16, 3, 15),
  (1, 16, 3, 23),
  (1, 16, 3, 24),
  (1, 16, 3, 25),
  (1, 16, 3, 26),
  (1, 16, 3, 27),
  (1, 16, 3, 28),
  (1, 16, 3, 29)
]

def keysAtPart111 : Array (Key) := #[
  (1, 16, 3, 30),
  (1, 16, 3, 31),
  (1, 16, 3, 32),
  (1, 16, 3, 33),
  (1, 16, 3, 34),
  (1, 16, 3, 35),
  (1, 16, 3, 36),
  (1, 16, 3, 37),
  (1, 16, 4, 11),
  (1, 16, 4, 13),
  (1, 16, 4, 15),
  (1, 16, 4, 18),
  (1, 16, 4, 19),
  (1, 16, 4, 20),
  (1, 16, 4, 23),
  (1, 16, 4, 24),
  (1, 16, 4, 25),
  (1, 16, 4, 26),
  (1, 16, 4, 28),
  (1, 16, 4, 29)
]

def keysAtPart112 : Array (Key) := #[
  (1, 16, 4, 30),
  (1, 16, 4, 31),
  (1, 16, 4, 32),
  (1, 16, 4, 33),
  (1, 16, 4, 34),
  (1, 16, 4, 35),
  (1, 16, 4, 36),
  (1, 16, 4, 37),
  (1, 16, 5, 11),
  (1, 16, 5, 13),
  (1, 16, 5, 15),
  (1, 16, 5, 18),
  (1, 16, 5, 19),
  (1, 16, 5, 20),
  (1, 16, 5, 23),
  (1, 16, 5, 24),
  (1, 16, 5, 25),
  (1, 16, 5, 26),
  (1, 16, 5, 28),
  (1, 16, 5, 29)
]

def keysAtPart113 : Array (Key) := #[
  (1, 16, 5, 30),
  (1, 16, 5, 31),
  (1, 16, 5, 32),
  (1, 16, 5, 33),
  (1, 16, 5, 34),
  (1, 16, 5, 35),
  (1, 16, 5, 36),
  (1, 16, 5, 37),
  (1, 16, 6, 11),
  (1, 16, 6, 13),
  (1, 16, 6, 15),
  (1, 16, 6, 18),
  (1, 16, 6, 19),
  (1, 16, 6, 20),
  (1, 16, 6, 23),
  (1, 16, 6, 24),
  (1, 16, 6, 25),
  (1, 16, 6, 26),
  (1, 16, 6, 28),
  (1, 16, 6, 29)
]

def keysAtPart114 : Array (Key) := #[
  (1, 16, 6, 30),
  (1, 16, 6, 31),
  (1, 16, 6, 32),
  (1, 16, 6, 33),
  (1, 16, 6, 34),
  (1, 16, 6, 35),
  (1, 16, 6, 36),
  (1, 16, 6, 37),
  (1, 16, 7, 11),
  (1, 16, 7, 13),
  (1, 16, 7, 15),
  (1, 16, 7, 18),
  (1, 16, 7, 19),
  (1, 16, 7, 20),
  (1, 16, 7, 23),
  (1, 16, 7, 24),
  (1, 16, 7, 25),
  (1, 16, 7, 26),
  (1, 16, 7, 28),
  (1, 16, 7, 29)
]

def keysAtPart115 : Array (Key) := #[
  (1, 16, 7, 30),
  (1, 16, 7, 31),
  (1, 16, 7, 32),
  (1, 16, 7, 33),
  (1, 16, 7, 34),
  (1, 16, 7, 35),
  (1, 16, 7, 36),
  (1, 16, 7, 37),
  (1, 16, 8, 11),
  (1, 16, 8, 13),
  (1, 16, 8, 15),
  (1, 16, 8, 18),
  (1, 16, 8, 19),
  (1, 16, 8, 20),
  (1, 16, 8, 23),
  (1, 16, 8, 24),
  (1, 16, 8, 25),
  (1, 16, 8, 26),
  (1, 16, 8, 28),
  (1, 16, 8, 29)
]

def keysAtPart116 : Array (Key) := #[
  (1, 16, 8, 30),
  (1, 16, 8, 31),
  (1, 16, 8, 32),
  (1, 16, 8, 33),
  (1, 16, 8, 34),
  (1, 16, 8, 35),
  (1, 16, 8, 36),
  (1, 16, 8, 37),
  (1, 16, 9, 11),
  (1, 16, 9, 13),
  (1, 16, 9, 15),
  (1, 16, 9, 18),
  (1, 16, 9, 19),
  (1, 16, 9, 20),
  (1, 16, 9, 23),
  (1, 16, 9, 24),
  (1, 16, 9, 25),
  (1, 16, 9, 26),
  (1, 16, 9, 28),
  (1, 16, 9, 29)
]

def keysAtPart117 : Array (Key) := #[
  (1, 16, 9, 30),
  (1, 16, 9, 31),
  (1, 16, 9, 32),
  (1, 16, 9, 33),
  (1, 16, 9, 34),
  (1, 16, 9, 35),
  (1, 16, 9, 36),
  (1, 16, 9, 37),
  (1, 16, 11, 18),
  (1, 16, 11, 19),
  (1, 16, 11, 20),
  (1, 16, 11, 21),
  (1, 16, 11, 22),
  (1, 16, 13, 18),
  (1, 16, 13, 19),
  (1, 16, 13, 20),
  (1, 16, 13, 21),
  (1, 16, 13, 22),
  (1, 16, 15, 18),
  (1, 16, 15, 19)
]

def keysAtPart118 : Array (Key) := #[
  (1, 16, 15, 20),
  (1, 16, 15, 21),
  (1, 16, 15, 22),
  (1, 16, 18, 22),
  (1, 16, 18, 23),
  (1, 16, 18, 24),
  (1, 16, 18, 25),
  (1, 16, 18, 26),
  (1, 16, 18, 27),
  (1, 16, 18, 28),
  (1, 16, 18, 29),
  (1, 16, 18, 30),
  (1, 16, 18, 31),
  (1, 16, 18, 32),
  (1, 16, 18, 33),
  (1, 16, 18, 34),
  (1, 16, 18, 35),
  (1, 16, 18, 36),
  (1, 16, 18, 37),
  (1, 16, 19, 22)
]

def keysAtPart119 : Array (Key) := #[
  (1, 16, 19, 23),
  (1, 16, 19, 24),
  (1, 16, 19, 25),
  (1, 16, 19, 26),
  (1, 16, 19, 27),
  (1, 16, 19, 28),
  (1, 16, 19, 29),
  (1, 16, 19, 30),
  (1, 16, 19, 31),
  (1, 16, 19, 32),
  (1, 16, 19, 33),
  (1, 16, 19, 34),
  (1, 16, 19, 35),
  (1, 16, 19, 36),
  (1, 16, 19, 37),
  (1, 16, 20, 22),
  (1, 16, 20, 23),
  (1, 16, 20, 24),
  (1, 16, 20, 25),
  (1, 16, 20, 26)
]

def keysAtPart120 : Array (Key) := #[
  (1, 16, 20, 27),
  (1, 16, 20, 28),
  (1, 16, 20, 29),
  (1, 16, 20, 30),
  (1, 16, 20, 31),
  (1, 16, 20, 32),
  (1, 16, 20, 33),
  (1, 16, 20, 34),
  (1, 16, 20, 35),
  (1, 16, 20, 36),
  (1, 16, 20, 37),
  (1, 16, 21, 23),
  (1, 16, 21, 24),
  (1, 16, 21, 25),
  (1, 16, 21, 26),
  (1, 16, 21, 27),
  (1, 16, 21, 28),
  (1, 16, 21, 29),
  (1, 16, 21, 30),
  (1, 16, 21, 31)
]

def keysAtPart121 : Array (Key) := #[
  (1, 16, 21, 32),
  (1, 16, 21, 33),
  (1, 16, 21, 34),
  (1, 16, 21, 35),
  (1, 16, 21, 36),
  (1, 16, 21, 37),
  (1, 16, 22, 23),
  (1, 16, 22, 24),
  (1, 16, 22, 25),
  (1, 16, 22, 26),
  (1, 16, 22, 28),
  (1, 16, 22, 29),
  (1, 16, 22, 30),
  (1, 16, 22, 31),
  (1, 16, 22, 32),
  (1, 16, 22, 33),
  (1, 16, 22, 34),
  (1, 16, 22, 35),
  (1, 16, 22, 36),
  (1, 16, 22, 37)
]

def keysAtPart122 : Array (Key) := #[
  (1, 16, 23, 25),
  (1, 16, 23, 37),
  (1, 17, 1, 2),
  (1, 17, 1, 4),
  (1, 17, 1, 6),
  (1, 17, 1, 9),
  (1, 17, 1, 22),
  (1, 17, 2, 3),
  (1, 17, 2, 4),
  (1, 17, 2, 5),
  (1, 17, 2, 6),
  (1, 17, 2, 7),
  (1, 17, 2, 8),
  (1, 17, 2, 9),
  (1, 17, 2, 10),
  (1, 17, 2, 12),
  (1, 17, 2, 14),
  (1, 17, 2, 15),
  (1, 17, 2, 16),
  (1, 17, 2, 19)
]

def keysAtPart123 : Array (Key) := #[
  (1, 17, 2, 20),
  (1, 17, 2, 21),
  (1, 17, 2, 37),
  (1, 17, 3, 4),
  (1, 17, 3, 5),
  (1, 17, 3, 6),
  (1, 17, 3, 7),
  (1, 17, 3, 8),
  (1, 17, 3, 9),
  (1, 17, 3, 19),
  (1, 17, 3, 20),
  (1, 17, 3, 21),
  (1, 17, 3, 22),
  (1, 17, 3, 23),
  (1, 17, 3, 24),
  (1, 17, 3, 25),
  (1, 17, 3, 33),
  (1, 17, 3, 34),
  (1, 17, 3, 35),
  (1, 17, 3, 37)
]

def keysAtPart124 : Array (Key) := #[
  (1, 17, 4, 19),
  (1, 17, 4, 20),
  (1, 17, 4, 21),
  (1, 17, 4, 22),
  (1, 17, 4, 23),
  (1, 17, 4, 37),
  (1, 17, 5, 10),
  (1, 17, 5, 12),
  (1, 17, 5, 14),
  (1, 17, 5, 23),
  (1, 17, 6, 19),
  (1, 17, 6, 20),
  (1, 17, 6, 21),
  (1, 17, 6, 22),
  (1, 17, 6, 23),
  (1, 17, 7, 22),
  (1, 17, 7, 23),
  (1, 17, 7, 24),
  (1, 17, 7, 25),
  (1, 17, 7, 33)
]

def keysAtPart125 : Array (Key) := #[
  (1, 17, 7, 34),
  (1, 17, 7, 35),
  (1, 17, 8, 19),
  (1, 17, 8, 20),
  (1, 17, 8, 21),
  (1, 17, 8, 22),
  (1, 17, 8, 23),
  (1, 17, 8, 24),
  (1, 17, 8, 25),
  (1, 17, 8, 33),
  (1, 17, 8, 34),
  (1, 17, 8, 35),
  (1, 17, 8, 37),
  (1, 17, 9, 19),
  (1, 17, 9, 20),
  (1, 17, 9, 21),
  (1, 17, 9, 22),
  (1, 17, 9, 23),
  (1, 17, 9, 37),
  (1, 17, 10, 22)
]

def keysAtPart126 : Array (Key) := #[
  (1, 17, 12, 22),
  (1, 17, 14, 22),
  (1, 17, 15, 22),
  (1, 17, 19, 23),
  (1, 17, 19, 25),
  (1, 17, 19, 37),
  (1, 17, 20, 23),
  (1, 17, 20, 25),
  (1, 17, 20, 37),
  (1, 17, 21, 23),
  (1, 17, 21, 25),
  (1, 17, 21, 37),
  (1, 17, 22, 23),
  (1, 17, 22, 25),
  (1, 17, 22, 37),
  (1, 17, 23, 37),
  (1, 17, 24, 37),
  (1, 17, 25, 37),
  (1, 17, 33, 37),
  (1, 17, 34, 37)
]

def keysAtPart127 : Array (Key) := #[
  (1, 17, 35, 37),
  (1, 22, 1, 3),
  (1, 22, 1, 4),
  (1, 22, 1, 27),
  (1, 22, 1, 28),
  (1, 22, 1, 29),
  (1, 22, 1, 30),
  (1, 22, 1, 31),
  (1, 22, 1, 32),
  (1, 22, 1, 33),
  (1, 22, 3, 23),
  (1, 22, 3, 27),
  (1, 22, 3, 37),
  (1, 22, 4, 13),
  (1, 22, 4, 14),
  (1, 22, 4, 15),
  (1, 22, 4, 16),
  (1, 22, 4, 17),
  (1, 22, 4, 18),
  (1, 22, 4, 23)
]

def keysAtPart128 : Array (Key) := #[
  (1, 22, 4, 27),
  (1, 22, 4, 37),
  (1, 22, 5, 27),
  (1, 22, 5, 37),
  (1, 22, 6, 27),
  (1, 22, 6, 37),
  (1, 22, 7, 27),
  (1, 22, 7, 37),
  (1, 22, 8, 27),
  (1, 22, 8, 37),
  (1, 22, 9, 27),
  (1, 22, 9, 37),
  (1, 22, 10, 27),
  (1, 22, 11, 27),
  (1, 22, 12, 27),
  (1, 22, 13, 27),
  (1, 22, 13, 28),
  (1, 22, 13, 29),
  (1, 22, 13, 30),
  (1, 22, 13, 31)
]

def keysAtPart129 : Array (Key) := #[
  (1, 22, 13, 32),
  (1, 22, 13, 33),
  (1, 22, 14, 27),
  (1, 22, 14, 28),
  (1, 22, 14, 29),
  (1, 22, 14, 30),
  (1, 22, 14, 31),
  (1, 22, 14, 32),
  (1, 22, 14, 33),
  (1, 22, 15, 27),
  (1, 22, 15, 28),
  (1, 22, 15, 29),
  (1, 22, 15, 30),
  (1, 22, 15, 31),
  (1, 22, 15, 32),
  (1, 22, 15, 33),
  (1, 22, 16, 27),
  (1, 22, 16, 28),
  (1, 22, 16, 29),
  (1, 22, 16, 30)
]

def keysAtPart130 : Array (Key) := #[
  (1, 22, 16, 31),
  (1, 22, 16, 32),
  (1, 22, 16, 33),
  (1, 22, 17, 27),
  (1, 22, 17, 28),
  (1, 22, 17, 29),
  (1, 22, 17, 30),
  (1, 22, 17, 31),
  (1, 22, 17, 32),
  (1, 22, 17, 33),
  (1, 22, 18, 27),
  (1, 22, 18, 28),
  (1, 22, 18, 29),
  (1, 22, 18, 30),
  (1, 22, 18, 31),
  (1, 22, 18, 32),
  (1, 22, 18, 33),
  (1, 22, 19, 27),
  (1, 22, 20, 27),
  (1, 22, 23, 27)
]

def keysAtPart131 : Array (Key) := #[
  (1, 22, 23, 28),
  (1, 22, 23, 29),
  (1, 22, 23, 30),
  (1, 22, 23, 31),
  (1, 22, 23, 32),
  (1, 22, 23, 33),
  (1, 22, 24, 27),
  (1, 22, 25, 27),
  (1, 22, 27, 31),
  (1, 22, 27, 32),
  (1, 22, 27, 33),
  (1, 22, 27, 37),
  (1, 22, 28, 37),
  (1, 22, 29, 37),
  (1, 22, 30, 37),
  (1, 22, 31, 37),
  (1, 22, 33, 37),
  (1, 22, 34, 37),
  (1, 22, 35, 37),
  (1, 23, 1, 3)
]

def keysAtPart132 : Array (Key) := #[
  (1, 23, 1, 4),
  (1, 23, 1, 5),
  (1, 23, 1, 6),
  (1, 23, 1, 7),
  (1, 23, 1, 8),
  (1, 23, 1, 9),
  (1, 23, 1, 14),
  (1, 23, 3, 5),
  (1, 23, 3, 6),
  (1, 23, 3, 8),
  (1, 23, 3, 9),
  (1, 23, 3, 10),
  (1, 23, 3, 11),
  (1, 23, 3, 21),
  (1, 23, 3, 22),
  (1, 23, 3, 25),
  (1, 23, 3, 26),
  (1, 23, 3, 27),
  (1, 23, 3, 28),
  (1, 23, 3, 29)
]

def keysAtPart133 : Array (Key) := #[
  (1, 23, 3, 30),
  (1, 23, 3, 31),
  (1, 23, 3, 32),
  (1, 23, 3, 33),
  (1, 23, 3, 34),
  (1, 23, 3, 35),
  (1, 23, 3, 36),
  (1, 23, 3, 37),
  (1, 23, 4, 8),
  (1, 23, 4, 9),
  (1, 23, 4, 10),
  (1, 23, 4, 11),
  (1, 23, 4, 21),
  (1, 23, 4, 22),
  (1, 23, 4, 25),
  (1, 23, 4, 26),
  (1, 23, 4, 27),
  (1, 23, 4, 28),
  (1, 23, 4, 29),
  (1, 23, 4, 30)
]

def keysAtPart134 : Array (Key) := #[
  (1, 23, 4, 31),
  (1, 23, 4, 32),
  (1, 23, 4, 33),
  (1, 23, 4, 34),
  (1, 23, 4, 35),
  (1, 23, 4, 36),
  (1, 23, 4, 37),
  (1, 23, 5, 7),
  (1, 23, 5, 8),
  (1, 23, 5, 9),
  (1, 23, 5, 10),
  (1, 23, 5, 11),
  (1, 23, 5, 21),
  (1, 23, 5, 22),
  (1, 23, 5, 25),
  (1, 23, 5, 26),
  (1, 23, 5, 27),
  (1, 23, 5, 28),
  (1, 23, 5, 29),
  (1, 23, 5, 30)
]

def keysAtPart135 : Array (Key) := #[
  (1, 23, 5, 31),
  (1, 23, 5, 32),
  (1, 23, 5, 33),
  (1, 23, 5, 34),
  (1, 23, 5, 35),
  (1, 23, 5, 36),
  (1, 23, 5, 37),
  (1, 23, 6, 8),
  (1, 23, 6, 9),
  (1, 23, 6, 10),
  (1, 23, 6, 11),
  (1, 23, 6, 21),
  (1, 23, 6, 22),
  (1, 23, 6, 25),
  (1, 23, 6, 26),
  (1, 23, 6, 27),
  (1, 23, 6, 28),
  (1, 23, 6, 29),
  (1, 23, 6, 30),
  (1, 23, 6, 31)
]

def keysAtPart136 : Array (Key) := #[
  (1, 23, 6, 32),
  (1, 23, 6, 33),
  (1, 23, 6, 34),
  (1, 23, 6, 35),
  (1, 23, 6, 36),
  (1, 23, 6, 37),
  (1, 23, 7, 8),
  (1, 23, 7, 10),
  (1, 23, 7, 11),
  (1, 23, 7, 21),
  (1, 23, 7, 22),
  (1, 23, 7, 25),
  (1, 23, 7, 26),
  (1, 23, 7, 27),
  (1, 23, 7, 28),
  (1, 23, 7, 29),
  (1, 23, 7, 30),
  (1, 23, 7, 31),
  (1, 23, 7, 32),
  (1, 23, 7, 33)
]

def keysAtPart137 : Array (Key) := #[
  (1, 23, 7, 34),
  (1, 23, 7, 35),
  (1, 23, 7, 36),
  (1, 23, 7, 37),
  (1, 23, 8, 10),
  (1, 23, 8, 11),
  (1, 23, 8, 21),
  (1, 23, 8, 22),
  (1, 23, 8, 25),
  (1, 23, 8, 26),
  (1, 23, 8, 27),
  (1, 23, 8, 28),
  (1, 23, 8, 29),
  (1, 23, 8, 30),
  (1, 23, 8, 31),
  (1, 23, 8, 32),
  (1, 23, 8, 33),
  (1, 23, 8, 34),
  (1, 23, 8, 35),
  (1, 23, 8, 36)
]

def keysAtPart138 : Array (Key) := #[
  (1, 23, 8, 37),
  (1, 23, 9, 10),
  (1, 23, 9, 11),
  (1, 23, 9, 21),
  (1, 23, 9, 22),
  (1, 23, 9, 25),
  (1, 23, 9, 26),
  (1, 23, 9, 27),
  (1, 23, 9, 28),
  (1, 23, 9, 29),
  (1, 23, 9, 30),
  (1, 23, 9, 31),
  (1, 23, 9, 32),
  (1, 23, 9, 33),
  (1, 23, 9, 34),
  (1, 23, 9, 35),
  (1, 23, 9, 36),
  (1, 23, 9, 37),
  (1, 23, 10, 14),
  (1, 23, 10, 25)
]

def keysAtPart139 : Array (Key) := #[
  (1, 23, 10, 30),
  (1, 23, 10, 32),
  (1, 23, 10, 37),
  (1, 23, 11, 14),
  (1, 23, 11, 21),
  (1, 23, 11, 22),
  (1, 23, 11, 25),
  (1, 23, 11, 26),
  (1, 23, 11, 27),
  (1, 23, 11, 29),
  (1, 23, 11, 30),
  (1, 23, 11, 31),
  (1, 23, 11, 32),
  (1, 23, 11, 37),
  (1, 23, 12, 21),
  (1, 23, 12, 22),
  (1, 23, 12, 25),
  (1, 23, 12, 26),
  (1, 23, 12, 27),
  (1, 23, 12, 29)
]

def keysAtPart140 : Array (Key) := #[
  (1, 23, 12, 31),
  (1, 23, 13, 21),
  (1, 23, 13, 22),
  (1, 23, 13, 25),
  (1, 23, 13, 26),
  (1, 23, 13, 27),
  (1, 23, 13, 28),
  (1, 23, 13, 29),
  (1, 23, 13, 31),
  (1, 23, 13, 33),
  (1, 23, 13, 34),
  (1, 23, 14, 21),
  (1, 23, 14, 22),
  (1, 23, 14, 25),
  (1, 23, 14, 26),
  (1, 23, 14, 27),
  (1, 23, 14, 28),
  (1, 23, 14, 29),
  (1, 23, 14, 30),
  (1, 23, 14, 31)
]

def keysAtPart141 : Array (Key) := #[
  (1, 23, 14, 32),
  (1, 23, 14, 33),
  (1, 23, 14, 34),
  (1, 23, 14, 36),
  (1, 23, 15, 21),
  (1, 23, 15, 22),
  (1, 23, 15, 25),
  (1, 23, 15, 26),
  (1, 23, 15, 27),
  (1, 23, 15, 28),
  (1, 23, 15, 29),
  (1, 23, 15, 31),
  (1, 23, 15, 33),
  (1, 23, 15, 34),
  (1, 23, 16, 21),
  (1, 23, 16, 22),
  (1, 23, 16, 25),
  (1, 23, 16, 26),
  (1, 23, 16, 27),
  (1, 23, 16, 28)
]

def keysAtPart142 : Array (Key) := #[
  (1, 23, 16, 29),
  (1, 23, 16, 31),
  (1, 23, 16, 33),
  (1, 23, 16, 34),
  (1, 23, 17, 21),
  (1, 23, 17, 22),
  (1, 23, 17, 25),
  (1, 23, 17, 26),
  (1, 23, 17, 27),
  (1, 23, 17, 28),
  (1, 23, 17, 29),
  (1, 23, 17, 31),
  (1, 23, 17, 33),
  (1, 23, 17, 34),
  (1, 23, 18, 21),
  (1, 23, 18, 22),
  (1, 23, 18, 25),
  (1, 23, 18, 26),
  (1, 23, 18, 27),
  (1, 23, 18, 28)
]

def keysAtPart143 : Array (Key) := #[
  (1, 23, 18, 29),
  (1, 23, 18, 31),
  (1, 23, 18, 33),
  (1, 23, 18, 34),
  (1, 23, 19, 21),
  (1, 23, 19, 22),
  (1, 23, 19, 25),
  (1, 23, 19, 26),
  (1, 23, 19, 27),
  (1, 23, 19, 28),
  (1, 23, 19, 29),
  (1, 23, 19, 31),
  (1, 23, 19, 33),
  (1, 23, 19, 34),
  (1, 23, 20, 25),
  (1, 23, 21, 25),
  (1, 23, 21, 28),
  (1, 23, 21, 33),
  (1, 23, 21, 34),
  (1, 23, 21, 35)
]

def keysAtPart144 : Array (Key) := #[
  (1, 23, 21, 37),
  (1, 23, 22, 25),
  (1, 23, 22, 28),
  (1, 23, 22, 30),
  (1, 23, 22, 32),
  (1, 23, 22, 33),
  (1, 23, 22, 34),
  (1, 23, 22, 35),
  (1, 23, 22, 37),
  (1, 23, 25, 26),
  (1, 23, 25, 27),
  (1, 23, 25, 28),
  (1, 23, 25, 29),
  (1, 23, 25, 30),
  (1, 23, 25, 31),
  (1, 23, 25, 32),
  (1, 23, 25, 33),
  (1, 23, 25, 34),
  (1, 23, 25, 35),
  (1, 23, 25, 36)
]

def keysAtPart145 : Array (Key) := #[
  (1, 23, 25, 37),
  (1, 23, 26, 28),
  (1, 23, 26, 33),
  (1, 23, 26, 34),
  (1, 23, 26, 35),
  (1, 23, 26, 37),
  (1, 23, 27, 28),
  (1, 23, 27, 33),
  (1, 23, 27, 34),
  (1, 23, 27, 35),
  (1, 23, 27, 37),
  (1, 23, 28, 29),
  (1, 23, 28, 30),
  (1, 23, 28, 31),
  (1, 23, 28, 32),
  (1, 23, 28, 33),
  (1, 23, 28, 34),
  (1, 23, 28, 35),
  (1, 23, 28, 36),
  (1, 23, 28, 37)
]

def keysAtPart146 : Array (Key) := #[
  (1, 23, 29, 33),
  (1, 23, 29, 34),
  (1, 23, 29, 35),
  (1, 23, 29, 37),
  (1, 23, 30, 33),
  (1, 23, 30, 34),
  (1, 23, 30, 35),
  (1, 23, 30, 36),
  (1, 23, 30, 37),
  (1, 23, 31, 33),
  (1, 23, 31, 34),
  (1, 23, 31, 35),
  (1, 23, 31, 37),
  (1, 23, 32, 35),
  (1, 23, 32, 36),
  (1, 23, 32, 37),
  (1, 23, 33, 35),
  (1, 23, 33, 36),
  (1, 23, 33, 37),
  (1, 23, 34, 35)
]

def keysAtPart147 : Array (Key) := #[
  (1, 23, 34, 36),
  (1, 23, 34, 37),
  (1, 23, 35, 37),
  (1, 24, 0, 2),
  (1, 24, 0, 12),
  (1, 24, 0, 13),
  (1, 24, 0, 14),
  (1, 24, 0, 15),
  (1, 24, 0, 16),
  (1, 24, 0, 17),
  (1, 24, 0, 18),
  (1, 24, 0, 19),
  (1, 24, 0, 20),
  (1, 24, 0, 23),
  (1, 24, 2, 10),
  (1, 24, 2, 11),
  (1, 24, 2, 26),
  (1, 24, 2, 27),
  (1, 24, 2, 28),
  (1, 24, 2, 29)
]

def keysAtPart148 : Array (Key) := #[
  (1, 24, 2, 30),
  (1, 24, 2, 31),
  (1, 24, 2, 32),
  (1, 24, 2, 33),
  (1, 24, 2, 34),
  (1, 24, 2, 35),
  (1, 24, 2, 36),
  (1, 24, 2, 37),
  (1, 24, 10, 20),
  (1, 24, 10, 21),
  (1, 24, 10, 22),
  (1, 24, 10, 23),
  (1, 24, 10, 26),
  (1, 24, 10, 27),
  (1, 24, 10, 28),
  (1, 24, 10, 29),
  (1, 24, 10, 30),
  (1, 24, 10, 34),
  (1, 24, 10, 35),
  (1, 24, 10, 36)
]

def keysAtPart149 : Array (Key) := #[
  (1, 24, 10, 37),
  (1, 24, 11, 20),
  (1, 24, 11, 21),
  (1, 24, 11, 22),
  (1, 24, 11, 23),
  (1, 24, 11, 26),
  (1, 24, 11, 27),
  (1, 24, 11, 28),
  (1, 24, 11, 29),
  (1, 24, 11, 30),
  (1, 24, 11, 34),
  (1, 24, 11, 35),
  (1, 24, 11, 36),
  (1, 24, 11, 37),
  (1, 24, 12, 14),
  (1, 24, 12, 15),
  (1, 24, 12, 16),
  (1, 24, 12, 17),
  (1, 24, 12, 18),
  (1, 24, 12, 20)
]

def keysAtPart150 : Array (Key) := #[
  (1, 24, 12, 23),
  (1, 24, 12, 26),
  (1, 24, 12, 27),
  (1, 24, 12, 28),
  (1, 24, 12, 29),
  (1, 24, 12, 30),
  (1, 24, 12, 31),
  (1, 24, 12, 33),
  (1, 24, 12, 34),
  (1, 24, 12, 35),
  (1, 24, 12, 36),
  (1, 24, 12, 37),
  (1, 24, 13, 14),
  (1, 24, 13, 15),
  (1, 24, 13, 16),
  (1, 24, 13, 17),
  (1, 24, 13, 18),
  (1, 24, 13, 20),
  (1, 24, 13, 23),
  (1, 24, 13, 26)
]

def keysAtPart151 : Array (Key) := #[
  (1, 24, 13, 27),
  (1, 24, 13, 28),
  (1, 24, 13, 29),
  (1, 24, 13, 30),
  (1, 24, 13, 31),
  (1, 24, 13, 33),
  (1, 24, 13, 34),
  (1, 24, 13, 35),
  (1, 24, 13, 36),
  (1, 24, 13, 37),
  (1, 24, 14, 26),
  (1, 24, 14, 27),
  (1, 24, 14, 28),
  (1, 24, 14, 29),
  (1, 24, 14, 30),
  (1, 24, 14, 31),
  (1, 24, 14, 33),
  (1, 24, 14, 34),
  (1, 24, 14, 35),
  (1, 24, 14, 36)
]

def keysAtPart152 : Array (Key) := #[
  (1, 24, 14, 37),
  (1, 24, 15, 26),
  (1, 24, 15, 27),
  (1, 24, 15, 28),
  (1, 24, 15, 29),
  (1, 24, 15, 30),
  (1, 24, 15, 31),
  (1, 24, 15, 33),
  (1, 24, 15, 34),
  (1, 24, 15, 35),
  (1, 24, 15, 36),
  (1, 24, 15, 37),
  (1, 24, 16, 26),
  (1, 24, 16, 27),
  (1, 24, 16, 28),
  (1, 24, 16, 29),
  (1, 24, 16, 30),
  (1, 24, 16, 31),
  (1, 24, 16, 33),
  (1, 24, 16, 34)
]

def keysAtPart153 : Array (Key) := #[
  (1, 24, 16, 35),
  (1, 24, 16, 36),
  (1, 24, 16, 37),
  (1, 24, 17, 26),
  (1, 24, 17, 27),
  (1, 24, 17, 28),
  (1, 24, 17, 29),
  (1, 24, 17, 30),
  (1, 24, 17, 31),
  (1, 24, 17, 33),
  (1, 24, 17, 34),
  (1, 24, 17, 35),
  (1, 24, 17, 36),
  (1, 24, 17, 37),
  (1, 24, 18, 26),
  (1, 24, 18, 27),
  (1, 24, 18, 28),
  (1, 24, 18, 29),
  (1, 24, 18, 30),
  (1, 24, 18, 31)
]

def keysAtPart154 : Array (Key) := #[
  (1, 24, 18, 33),
  (1, 24, 18, 34),
  (1, 24, 18, 35),
  (1, 24, 18, 36),
  (1, 24, 18, 37),
  (1, 24, 19, 26),
  (1, 24, 19, 27),
  (1, 24, 19, 28),
  (1, 24, 19, 29),
  (1, 24, 19, 30),
  (1, 24, 19, 31),
  (1, 24, 19, 33),
  (1, 24, 19, 34),
  (1, 24, 19, 35),
  (1, 24, 19, 36),
  (1, 24, 19, 37),
  (1, 24, 20, 26),
  (1, 24, 20, 27),
  (1, 24, 20, 28),
  (1, 24, 20, 29)
]

def keysAtPart155 : Array (Key) := #[
  (1, 24, 20, 30),
  (1, 24, 20, 31),
  (1, 24, 20, 33),
  (1, 24, 20, 34),
  (1, 24, 20, 35),
  (1, 24, 20, 36),
  (1, 24, 20, 37),
  (1, 24, 21, 26),
  (1, 24, 22, 26),
  (1, 24, 22, 32),
  (1, 24, 23, 26),
  (1, 24, 23, 27),
  (1, 24, 23, 28),
  (1, 24, 23, 29),
  (1, 24, 23, 30),
  (1, 24, 23, 31),
  (1, 24, 23, 32),
  (1, 24, 23, 33),
  (1, 24, 23, 34),
  (1, 24, 23, 35)
]

def keysAtPart156 : Array (Key) := #[
  (1, 24, 23, 36),
  (1, 24, 23, 37),
  (1, 24, 26, 27),
  (1, 24, 26, 28),
  (1, 24, 26, 29),
  (1, 24, 26, 30),
  (1, 24, 26, 31),
  (1, 24, 26, 32),
  (1, 24, 26, 33),
  (1, 24, 26, 34),
  (1, 24, 26, 35),
  (1, 24, 26, 36),
  (1, 24, 26, 37),
  (1, 24, 27, 32),
  (1, 24, 28, 32),
  (1, 24, 29, 32),
  (1, 24, 30, 32),
  (1, 24, 32, 34),
  (1, 24, 32, 35),
  (1, 24, 32, 36)
]

def keysAtPart157 : Array (Key) := #[
  (1, 24, 32, 37),
  (1, 25, 1, 3),
  (1, 25, 1, 4),
  (1, 25, 1, 5),
  (1, 25, 1, 6),
  (1, 25, 1, 7),
  (1, 25, 1, 8),
  (1, 25, 1, 9),
  (1, 25, 1, 12),
  (1, 25, 1, 13),
  (1, 25, 1, 14),
  (1, 25, 1, 15),
  (1, 25, 1, 16),
  (1, 25, 1, 17),
  (1, 25, 1, 18),
  (1, 25, 1, 19),
  (1, 25, 1, 21),
  (1, 25, 1, 22),
  (1, 25, 1, 24),
  (1, 25, 3, 9)
]

def keysAtPart158 : Array (Key) := #[
  (1, 25, 3, 10),
  (1, 25, 3, 11),
  (1, 25, 3, 17),
  (1, 25, 3, 19),
  (1, 25, 3, 20),
  (1, 25, 3, 21),
  (1, 25, 3, 22),
  (1, 25, 3, 24),
  (1, 25, 3, 27),
  (1, 25, 3, 28),
  (1, 25, 3, 29),
  (1, 25, 3, 30),
  (1, 25, 3, 31),
  (1, 25, 3, 32),
  (1, 25, 3, 33),
  (1, 25, 3, 34),
  (1, 25, 3, 35),
  (1, 25, 3, 36),
  (1, 25, 3, 37),
  (1, 25, 4, 10)
]

def keysAtPart159 : Array (Key) := #[
  (1, 25, 4, 11),
  (1, 25, 4, 21),
  (1, 25, 4, 22),
  (1, 25, 4, 24),
  (1, 25, 4, 27),
  (1, 25, 4, 28),
  (1, 25, 4, 29),
  (1, 25, 4, 30),
  (1, 25, 4, 31),
  (1, 25, 4, 32),
  (1, 25, 4, 33),
  (1, 25, 4, 34),
  (1, 25, 4, 35),
  (1, 25, 4, 36),
  (1, 25, 4, 37),
  (1, 25, 5, 10),
  (1, 25, 5, 11),
  (1, 25, 5, 21),
  (1, 25, 5, 22),
  (1, 25, 5, 24)
]

def keysAtPart160 : Array (Key) := #[
  (1, 25, 5, 27),
  (1, 25, 5, 28),
  (1, 25, 5, 29),
  (1, 25, 5, 30),
  (1, 25, 5, 31),
  (1, 25, 5, 32),
  (1, 25, 5, 33),
  (1, 25, 5, 34),
  (1, 25, 5, 35),
  (1, 25, 5, 36),
  (1, 25, 5, 37),
  (1, 25, 6, 10),
  (1, 25, 6, 11),
  (1, 25, 6, 21),
  (1, 25, 6, 22),
  (1, 25, 6, 27),
  (1, 25, 6, 28),
  (1, 25, 6, 29),
  (1, 25, 6, 30),
  (1, 25, 6, 31)
]

def keysAtPart161 : Array (Key) := #[
  (1, 25, 6, 32),
  (1, 25, 6, 33),
  (1, 25, 6, 34),
  (1, 25, 6, 35),
  (1, 25, 6, 36),
  (1, 25, 6, 37),
  (1, 25, 7, 9),
  (1, 25, 7, 10),
  (1, 25, 7, 11),
  (1, 25, 7, 17),
  (1, 25, 7, 19),
  (1, 25, 7, 20),
  (1, 25, 7, 21),
  (1, 25, 7, 22),
  (1, 25, 7, 24),
  (1, 25, 7, 27),
  (1, 25, 7, 28),
  (1, 25, 7, 29),
  (1, 25, 7, 30),
  (1, 25, 7, 31)
]

def keysAtPart162 : Array (Key) := #[
  (1, 25, 7, 32),
  (1, 25, 7, 33),
  (1, 25, 7, 34),
  (1, 25, 7, 35),
  (1, 25, 7, 36),
  (1, 25, 7, 37),
  (1, 25, 8, 10),
  (1, 25, 8, 11),
  (1, 25, 8, 21),
  (1, 25, 8, 22),
  (1, 25, 8, 24),
  (1, 25, 8, 27),
  (1, 25, 8, 28),
  (1, 25, 8, 29),
  (1, 25, 8, 30),
  (1, 25, 8, 31),
  (1, 25, 8, 32),
  (1, 25, 8, 33),
  (1, 25, 8, 34),
  (1, 25, 8, 35)
]

def keysAtPart163 : Array (Key) := #[
  (1, 25, 8, 36),
  (1, 25, 8, 37),
  (1, 25, 9, 10),
  (1, 25, 9, 11),
  (1, 25, 9, 21),
  (1, 25, 9, 22),
  (1, 25, 9, 24),
  (1, 25, 9, 27),
  (1, 25, 9, 28),
  (1, 25, 9, 29),
  (1, 25, 9, 30),
  (1, 25, 9, 31),
  (1, 25, 9, 32),
  (1, 25, 9, 33),
  (1, 25, 9, 34),
  (1, 25, 9, 35),
  (1, 25, 9, 36),
  (1, 25, 9, 37),
  (1, 25, 10, 12),
  (1, 25, 10, 13)
]

def keysAtPart164 : Array (Key) := #[
  (1, 25, 10, 14),
  (1, 25, 10, 15),
  (1, 25, 10, 16),
  (1, 25, 10, 17),
  (1, 25, 10, 18),
  (1, 25, 10, 19),
  (1, 25, 10, 21),
  (1, 25, 10, 22),
  (1, 25, 10, 24),
  (1, 25, 10, 27),
  (1, 25, 10, 37),
  (1, 25, 11, 21),
  (1, 25, 11, 22),
  (1, 25, 11, 24),
  (1, 25, 11, 27),
  (1, 25, 11, 28),
  (1, 25, 11, 29),
  (1, 25, 11, 30),
  (1, 25, 11, 31),
  (1, 25, 11, 32)
]

def keysAtPart165 : Array (Key) := #[
  (1, 25, 11, 33),
  (1, 25, 11, 34),
  (1, 25, 11, 35),
  (1, 25, 11, 36),
  (1, 25, 11, 37),
  (1, 25, 12, 21),
  (1, 25, 12, 22),
  (1, 25, 12, 27),
  (1, 25, 12, 28),
  (1, 25, 12, 29),
  (1, 25, 12, 30),
  (1, 25, 12, 31),
  (1, 25, 12, 32),
  (1, 25, 12, 33),
  (1, 25, 12, 34),
  (1, 25, 12, 35),
  (1, 25, 12, 36),
  (1, 25, 13, 21),
  (1, 25, 13, 22),
  (1, 25, 13, 27)
]

def keysAtPart166 : Array (Key) := #[
  (1, 25, 13, 28),
  (1, 25, 13, 29),
  (1, 25, 13, 30),
  (1, 25, 13, 31),
  (1, 25, 13, 32),
  (1, 25, 13, 33),
  (1, 25, 13, 34),
  (1, 25, 13, 35),
  (1, 25, 13, 36),
  (1, 25, 14, 21),
  (1, 25, 14, 22),
  (1, 25, 14, 27),
  (1, 25, 14, 28),
  (1, 25, 14, 29),
  (1, 25, 14, 30),
  (1, 25, 14, 31),
  (1, 25, 14, 32),
  (1, 25, 14, 33),
  (1, 25, 14, 34),
  (1, 25, 14, 35)
]

def keysAtPart167 : Array (Key) := #[
  (1, 25, 14, 36),
  (1, 25, 15, 21),
  (1, 25, 15, 22),
  (1, 25, 15, 27),
  (1, 25, 15, 28),
  (1, 25, 15, 29),
  (1, 25, 15, 30),
  (1, 25, 15, 31),
  (1, 25, 15, 32),
  (1, 25, 15, 33),
  (1, 25, 15, 34),
  (1, 25, 15, 35),
  (1, 25, 15, 36),
  (1, 25, 16, 21),
  (1, 25, 16, 22),
  (1, 25, 16, 27),
  (1, 25, 16, 28),
  (1, 25, 16, 29),
  (1, 25, 16, 30),
  (1, 25, 16, 31)
]

def keysAtPart168 : Array (Key) := #[
  (1, 25, 16, 32),
  (1, 25, 16, 33),
  (1, 25, 16, 34),
  (1, 25, 16, 35),
  (1, 25, 16, 36),
  (1, 25, 17, 21),
  (1, 25, 17, 22),
  (1, 25, 17, 27),
  (1, 25, 17, 28),
  (1, 25, 17, 29),
  (1, 25, 17, 30),
  (1, 25, 17, 31),
  (1, 25, 17, 32),
  (1, 25, 17, 33),
  (1, 25, 17, 34),
  (1, 25, 17, 35),
  (1, 25, 17, 36),
  (1, 25, 18, 21),
  (1, 25, 18, 22),
  (1, 25, 18, 27)
]

def keysAtPart169 : Array (Key) := #[
  (1, 25, 18, 28),
  (1, 25, 18, 29),
  (1, 25, 18, 30),
  (1, 25, 18, 31),
  (1, 25, 18, 32),
  (1, 25, 18, 33),
  (1, 25, 18, 34),
  (1, 25, 18, 35),
  (1, 25, 18, 36),
  (1, 25, 19, 21),
  (1, 25, 19, 22),
  (1, 25, 19, 27),
  (1, 25, 19, 28),
  (1, 25, 19, 29),
  (1, 25, 19, 30),
  (1, 25, 19, 31),
  (1, 25, 19, 32),
  (1, 25, 19, 33),
  (1, 25, 19, 34),
  (1, 25, 19, 35)
]

def keysAtPart170 : Array (Key) := #[
  (1, 25, 19, 36),
  (1, 25, 20, 27),
  (1, 25, 21, 24),
  (1, 25, 21, 27),
  (1, 25, 21, 28),
  (1, 25, 21, 29),
  (1, 25, 21, 30),
  (1, 25, 21, 31),
  (1, 25, 21, 32),
  (1, 25, 21, 33),
  (1, 25, 21, 34),
  (1, 25, 21, 35),
  (1, 25, 21, 36),
  (1, 25, 21, 37),
  (1, 25, 22, 24),
  (1, 25, 22, 28),
  (1, 25, 22, 29),
  (1, 25, 22, 30),
  (1, 25, 22, 31),
  (1, 25, 22, 32)
]

def keysAtPart171 : Array (Key) := #[
  (1, 25, 22, 33),
  (1, 25, 22, 34),
  (1, 25, 22, 35),
  (1, 25, 22, 36),
  (1, 25, 22, 37),
  (1, 25, 24, 27),
  (1, 25, 24, 28),
  (1, 25, 24, 29),
  (1, 25, 24, 30),
  (1, 25, 24, 31),
  (1, 25, 24, 32),
  (1, 25, 24, 33),
  (1, 25, 24, 34),
  (1, 25, 24, 35),
  (1, 25, 24, 36),
  (1, 25, 24, 37),
  (1, 25, 27, 29),
  (1, 25, 27, 30),
  (1, 25, 27, 31),
  (1, 25, 27, 32)
]

def keysAtPart172 : Array (Key) := #[
  (1, 25, 27, 33),
  (1, 25, 27, 34),
  (1, 25, 27, 35),
  (1, 25, 27, 36),
  (1, 25, 27, 37),
  (1, 25, 28, 31),
  (1, 25, 28, 32),
  (1, 25, 28, 33),
  (1, 25, 28, 34),
  (1, 25, 28, 35),
  (1, 25, 28, 36),
  (1, 25, 28, 37),
  (1, 25, 29, 31),
  (1, 25, 29, 32),
  (1, 25, 29, 33),
  (1, 25, 29, 34),
  (1, 25, 29, 35),
  (1, 25, 29, 36),
  (1, 25, 29, 37),
  (1, 25, 30, 33)
]

def keysAtPart173 : Array (Key) := #[
  (1, 25, 30, 34),
  (1, 25, 30, 35),
  (1, 25, 30, 36),
  (1, 25, 30, 37),
  (1, 25, 31, 33),
  (1, 25, 31, 34),
  (1, 25, 31, 35),
  (1, 25, 31, 36),
  (1, 25, 31, 37),
  (1, 25, 32, 34),
  (1, 25, 32, 35),
  (1, 25, 32, 36),
  (1, 25, 32, 37),
  (1, 25, 33, 35),
  (1, 25, 33, 36),
  (1, 25, 33, 37),
  (1, 25, 34, 37),
  (1, 25, 35, 37),
  (1, 26, 0, 2),
  (1, 26, 0, 10)
]

def keysAtPart174 : Array (Key) := #[
  (1, 26, 0, 20),
  (1, 26, 0, 21),
  (1, 26, 0, 22),
  (1, 26, 0, 23),
  (1, 26, 0, 25),
  (1, 26, 0, 28),
  (1, 26, 0, 29),
  (1, 26, 0, 30),
  (1, 26, 0, 31),
  (1, 26, 0, 32),
  (1, 26, 0, 33),
  (1, 26, 0, 34),
  (1, 26, 0, 35),
  (1, 26, 0, 36),
  (1, 26, 0, 37),
  (1, 26, 2, 10),
  (1, 26, 2, 11),
  (1, 26, 2, 28),
  (1, 26, 2, 29),
  (1, 26, 2, 30)
]

def keysAtPart175 : Array (Key) := #[
  (1, 26, 2, 31),
  (1, 26, 2, 32),
  (1, 26, 2, 33),
  (1, 26, 2, 34),
  (1, 26, 2, 35),
  (1, 26, 2, 36),
  (1, 26, 2, 37),
  (1, 26, 3, 28),
  (1, 26, 4, 28),
  (1, 26, 5, 28),
  (1, 26, 6, 28),
  (1, 26, 7, 28),
  (1, 26, 8, 28),
  (1, 26, 9, 28),
  (1, 26, 10, 22),
  (1, 26, 10, 23),
  (1, 26, 10, 25),
  (1, 26, 10, 28),
  (1, 26, 11, 22),
  (1, 26, 11, 23)
]

def keysAtPart176 : Array (Key) := #[
  (1, 26, 11, 25),
  (1, 26, 11, 28),
  (1, 26, 12, 28),
  (1, 26, 13, 28),
  (1, 26, 14, 28),
  (1, 26, 15, 28),
  (1, 26, 16, 28),
  (1, 26, 17, 28),
  (1, 26, 21, 28),
  (1, 26, 22, 28),
  (1, 26, 22, 29),
  (1, 26, 22, 30),
  (1, 26, 22, 31),
  (1, 26, 22, 32),
  (1, 26, 22, 33),
  (1, 26, 22, 34),
  (1, 26, 22, 35),
  (1, 26, 22, 36),
  (1, 26, 22, 37),
  (1, 26, 23, 28)
]

def keysAtPart177 : Array (Key) := #[
  (1, 26, 23, 29),
  (1, 26, 23, 30),
  (1, 26, 23, 31),
  (1, 26, 23, 32),
  (1, 26, 23, 33),
  (1, 26, 23, 34),
  (1, 26, 23, 35),
  (1, 26, 23, 36),
  (1, 26, 23, 37),
  (1, 26, 25, 29),
  (1, 26, 25, 30),
  (1, 26, 25, 31),
  (1, 26, 25, 32),
  (1, 26, 25, 33),
  (1, 26, 25, 34),
  (1, 26, 25, 35),
  (1, 26, 25, 36),
  (1, 26, 25, 37),
  (1, 26, 28, 37),
  (1, 26, 29, 32)
]

def keysAtPart178 : Array (Key) := #[
  (1, 26, 29, 33),
  (1, 26, 29, 34),
  (1, 26, 29, 35),
  (1, 26, 29, 36),
  (1, 26, 29, 37),
  (1, 26, 30, 32),
  (1, 26, 30, 33),
  (1, 26, 30, 34),
  (1, 26, 30, 35),
  (1, 26, 30, 36),
  (1, 26, 30, 37),
  (1, 26, 31, 33),
  (1, 26, 31, 34),
  (1, 26, 31, 35),
  (1, 26, 31, 36),
  (1, 26, 31, 37),
  (1, 26, 32, 34),
  (1, 26, 32, 35),
  (1, 26, 32, 36),
  (1, 26, 32, 37)
]

def keysAtPart179 : Array (Key) := #[
  (1, 26, 33, 36),
  (1, 26, 33, 37),
  (1, 26, 34, 36),
  (1, 26, 34, 37),
  (1, 37, 2, 3),
  (1, 37, 2, 10),
  (1, 37, 2, 11),
  (1, 37, 2, 17),
  (1, 37, 2, 18),
  (1, 37, 2, 19),
  (1, 37, 3, 7),
  (1, 37, 3, 8),
  (1, 37, 3, 9),
  (1, 37, 3, 10),
  (1, 37, 3, 11),
  (1, 37, 3, 12),
  (1, 37, 3, 13),
  (1, 37, 3, 14),
  (1, 37, 3, 15),
  (1, 37, 3, 19)
]

def keysAtPart180 : Array (Key) := #[
  (1, 37, 3, 23),
  (1, 37, 3, 27),
  (1, 37, 4, 10),
  (1, 37, 4, 11),
  (1, 37, 5, 10),
  (1, 37, 5, 11),
  (1, 37, 6, 10),
  (1, 37, 6, 11),
  (1, 37, 7, 10),
  (1, 37, 7, 11),
  (1, 37, 7, 17),
  (1, 37, 7, 18),
  (1, 37, 8, 10),
  (1, 37, 8, 11),
  (1, 37, 8, 17),
  (1, 37, 8, 18),
  (1, 37, 9, 10),
  (1, 37, 9, 11),
  (1, 37, 9, 17),
  (1, 37, 9, 18)
]

def keysAtPart181 : Array (Key) := #[
  (1, 37, 10, 11),
  (1, 37, 10, 12),
  (1, 37, 10, 13),
  (1, 37, 10, 14),
  (1, 37, 10, 15),
  (1, 37, 10, 16),
  (1, 37, 10, 17),
  (1, 37, 10, 18),
  (1, 37, 10, 19),
  (1, 37, 10, 20),
  (1, 37, 10, 21),
  (1, 37, 10, 22),
  (1, 37, 10, 23),
  (1, 37, 10, 27),
  (1, 37, 11, 12),
  (1, 37, 11, 13),
  (1, 37, 11, 14),
  (1, 37, 11, 15),
  (1, 37, 11, 16),
  (1, 37, 11, 17)
]

def keysAtPart182 : Array (Key) := #[
  (1, 37, 11, 18),
  (1, 37, 11, 19),
  (1, 37, 11, 20),
  (1, 37, 11, 21),
  (1, 37, 11, 22),
  (1, 37, 11, 23),
  (1, 37, 11, 27),
  (1, 37, 12, 17),
  (1, 37, 12, 18),
  (1, 37, 12, 19),
  (1, 37, 13, 17),
  (1, 37, 13, 18),
  (1, 37, 13, 19),
  (1, 37, 14, 19),
  (1, 37, 15, 19),
  (1, 37, 16, 19),
  (1, 37, 17, 23),
  (1, 37, 17, 27),
  (1, 37, 18, 23),
  (1, 37, 18, 27)
]

def keysAtPart183 : Array (Key) := #[
  (1, 37, 19, 23),
  (1, 37, 19, 27),
  (2, 206191980550, 0, 0),
  (2, 137455469533, 0, 0),
  (2, 137455727389, 0, 0),
  (2, 137455715101, 0, 0),
  (2, 137455666141, 0, 0),
  (2, 16770041, 0, 0),
  (2, 8385404, 0, 0),
  (2, 206166817798, 0, 0),
  (2, 240526556153, 0, 0),
  (2, 2214591481, 0, 0),
  (2, 206168911878, 0, 0),
  (2, 10481692, 0, 0),
  (2, 206168914950, 0, 0),
  (2, 10482436, 0, 0),
  (2, 10481780, 0, 0),
  (2, 8385532, 0, 0),
  (2, 120269569030, 0, 0),
  (2, 7526674438, 0, 0)
]

def keysAtPart184 : Array (Key) := #[
  (2, 30075255814, 0, 0),
  (2, 278920198, 0, 0),
  (2, 51379193, 0, 0),
  (2, 1047547, 0, 0),
  (2, 266296359937, 0, 0),
  (2, 60196389661, 0, 0),
  (2, 60196388893, 0, 0),
  (2, 60196389829, 0, 0),
  (2, 272772358145, 0, 0),
  (2, 41681013, 0, 0),
  (2, 50331421, 0, 0),
  (2, 137447080957, 0, 0),
  (2, 270616491006, 0, 0),
  (2, 1017851, 0, 0),
  (2, 137447341053, 0, 0),
  (2, 210587614210, 0, 0),
  (2, 920587, 0, 0),
  (2, 120393301986, 0, 0),
  (2, 137481159517, 0, 0),
  (2, 152514329437, 0, 0)
]

def keysAtPart185 : Array (Key) := #[
  (2, 60171484189, 0, 0),
  (2, 33539068, 0, 0),
  (2, 33551356, 0, 0),
  (2, 8381419, 0, 0),
  (2, 16777181, 0, 0),
  (2, 4187147, 0, 0),
  (2, 60817181, 0, 0),
  (2, 10482652, 0, 0),
  (2, 10755244025, 0, 0),
  (2, 152492310521, 0, 0),
  (2, 4406115334, 0, 0),
  (2, 4191235, 0, 0),
  (2, 4076547, 0, 0),
  (2, 1045515, 0, 0),
  (2, 67107837, 0, 0),
  (2, 8911887, 0, 0),
  (2, 16515087, 0, 0),
  (2, 44039174, 0, 0),
  (2, 60813380, 0, 0),
  (2, 60814196, 0, 0)
]

def keysAtPart186 : Array (Key) := #[
  (2, 206202466310, 0, 0),
  (2, 120303115270, 0, 0),
  (2, 7560223750, 0, 0),
  (2, 30108802054, 0, 0),
  (2, 1923079174, 0, 0),
  (2, 42463613, 0, 0),
  (2, 84933625, 0, 0),
  (2, 134214652, 0, 0),
  (2, 66973812, 0, 0),
  (2, 41939965, 0, 0),
  (2, 59109884, 0, 0),
  (2, 1021947, 0, 0),
  (2, 8904719, 0, 0),
  (2, 41935869, 0, 0),
  (2, 274743672956, 0, 0),
  (2, 274737335284, 0, 0),
  (2, 240606248953, 0, 0),
  (2, 2235564025, 0, 0),
  (2, 60217622521, 0, 0),
  (2, 15120465913, 0, 0)
]

def keysAtPart187 : Array (Key) := #[
  (2, 3846176761, 0, 0),
  (2, 4183051, 0, 0),
  (2, 940027, 0, 0),
  (2, 67077117, 0, 0),
  (2, 841723, 0, 0),
  (2, 2065415, 0, 0),
  (2, 1016829, 0, 0),
  (2, 274735300600, 0, 0),
  (2, 274737343484, 0, 0),
  (2, 4150275, 0, 0),
  (2, 274737309700, 0, 0),
  (2, 16647165, 0, 0),
  (2, 274737178628, 0, 0),
  (2, 4019211, 0, 0),
  (2, 60752893, 0, 0),
  (2, 41812989, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 1880 then (if i < 940 then (if i < 460 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))))) else (if i < 340 then (if i < 280 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0))) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)))) else (if i < 400 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)))))) else (if i < 700 then (if i < 580 then (if i < 520 then (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0))) else (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0)))) else (if i < 640 then (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else keysAtPart31[i-620]?.getD (3,0,0,0))) else (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else keysAtPart34[i-680]?.getD (3,0,0,0))))) else (if i < 820 then (if i < 760 then (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else (if i < 740 then keysAtPart36[i-720]?.getD (3,0,0,0) else keysAtPart37[i-740]?.getD (3,0,0,0))) else (if i < 780 then keysAtPart38[i-760]?.getD (3,0,0,0) else (if i < 800 then keysAtPart39[i-780]?.getD (3,0,0,0) else keysAtPart40[i-800]?.getD (3,0,0,0)))) else (if i < 880 then (if i < 840 then keysAtPart41[i-820]?.getD (3,0,0,0) else (if i < 860 then keysAtPart42[i-840]?.getD (3,0,0,0) else keysAtPart43[i-860]?.getD (3,0,0,0))) else (if i < 900 then keysAtPart44[i-880]?.getD (3,0,0,0) else (if i < 920 then keysAtPart45[i-900]?.getD (3,0,0,0) else keysAtPart46[i-920]?.getD (3,0,0,0))))))) else (if i < 1400 then (if i < 1160 then (if i < 1040 then (if i < 980 then (if i < 960 then keysAtPart47[i-940]?.getD (3,0,0,0) else keysAtPart48[i-960]?.getD (3,0,0,0)) else (if i < 1000 then keysAtPart49[i-980]?.getD (3,0,0,0) else (if i < 1020 then keysAtPart50[i-1000]?.getD (3,0,0,0) else keysAtPart51[i-1020]?.getD (3,0,0,0)))) else (if i < 1100 then (if i < 1060 then keysAtPart52[i-1040]?.getD (3,0,0,0) else (if i < 1080 then keysAtPart53[i-1060]?.getD (3,0,0,0) else keysAtPart54[i-1080]?.getD (3,0,0,0))) else (if i < 1120 then keysAtPart55[i-1100]?.getD (3,0,0,0) else (if i < 1140 then keysAtPart56[i-1120]?.getD (3,0,0,0) else keysAtPart57[i-1140]?.getD (3,0,0,0))))) else (if i < 1280 then (if i < 1220 then (if i < 1180 then keysAtPart58[i-1160]?.getD (3,0,0,0) else (if i < 1200 then keysAtPart59[i-1180]?.getD (3,0,0,0) else keysAtPart60[i-1200]?.getD (3,0,0,0))) else (if i < 1240 then keysAtPart61[i-1220]?.getD (3,0,0,0) else (if i < 1260 then keysAtPart62[i-1240]?.getD (3,0,0,0) else keysAtPart63[i-1260]?.getD (3,0,0,0)))) else (if i < 1340 then (if i < 1300 then keysAtPart64[i-1280]?.getD (3,0,0,0) else (if i < 1320 then keysAtPart65[i-1300]?.getD (3,0,0,0) else keysAtPart66[i-1320]?.getD (3,0,0,0))) else (if i < 1360 then keysAtPart67[i-1340]?.getD (3,0,0,0) else (if i < 1380 then keysAtPart68[i-1360]?.getD (3,0,0,0) else keysAtPart69[i-1380]?.getD (3,0,0,0)))))) else (if i < 1640 then (if i < 1520 then (if i < 1460 then (if i < 1420 then keysAtPart70[i-1400]?.getD (3,0,0,0) else (if i < 1440 then keysAtPart71[i-1420]?.getD (3,0,0,0) else keysAtPart72[i-1440]?.getD (3,0,0,0))) else (if i < 1480 then keysAtPart73[i-1460]?.getD (3,0,0,0) else (if i < 1500 then keysAtPart74[i-1480]?.getD (3,0,0,0) else keysAtPart75[i-1500]?.getD (3,0,0,0)))) else (if i < 1580 then (if i < 1540 then keysAtPart76[i-1520]?.getD (3,0,0,0) else (if i < 1560 then keysAtPart77[i-1540]?.getD (3,0,0,0) else keysAtPart78[i-1560]?.getD (3,0,0,0))) else (if i < 1600 then keysAtPart79[i-1580]?.getD (3,0,0,0) else (if i < 1620 then keysAtPart80[i-1600]?.getD (3,0,0,0) else keysAtPart81[i-1620]?.getD (3,0,0,0))))) else (if i < 1760 then (if i < 1700 then (if i < 1660 then keysAtPart82[i-1640]?.getD (3,0,0,0) else (if i < 1680 then keysAtPart83[i-1660]?.getD (3,0,0,0) else keysAtPart84[i-1680]?.getD (3,0,0,0))) else (if i < 1720 then keysAtPart85[i-1700]?.getD (3,0,0,0) else (if i < 1740 then keysAtPart86[i-1720]?.getD (3,0,0,0) else keysAtPart87[i-1740]?.getD (3,0,0,0)))) else (if i < 1820 then (if i < 1780 then keysAtPart88[i-1760]?.getD (3,0,0,0) else (if i < 1800 then keysAtPart89[i-1780]?.getD (3,0,0,0) else keysAtPart90[i-1800]?.getD (3,0,0,0))) else (if i < 1840 then keysAtPart91[i-1820]?.getD (3,0,0,0) else (if i < 1860 then keysAtPart92[i-1840]?.getD (3,0,0,0) else keysAtPart93[i-1860]?.getD (3,0,0,0)))))))) else (if i < 2820 then (if i < 2340 then (if i < 2100 then (if i < 1980 then (if i < 1920 then (if i < 1900 then keysAtPart94[i-1880]?.getD (3,0,0,0) else keysAtPart95[i-1900]?.getD (3,0,0,0)) else (if i < 1940 then keysAtPart96[i-1920]?.getD (3,0,0,0) else (if i < 1960 then keysAtPart97[i-1940]?.getD (3,0,0,0) else keysAtPart98[i-1960]?.getD (3,0,0,0)))) else (if i < 2040 then (if i < 2000 then keysAtPart99[i-1980]?.getD (3,0,0,0) else (if i < 2020 then keysAtPart100[i-2000]?.getD (3,0,0,0) else keysAtPart101[i-2020]?.getD (3,0,0,0))) else (if i < 2060 then keysAtPart102[i-2040]?.getD (3,0,0,0) else (if i < 2080 then keysAtPart103[i-2060]?.getD (3,0,0,0) else keysAtPart104[i-2080]?.getD (3,0,0,0))))) else (if i < 2220 then (if i < 2160 then (if i < 2120 then keysAtPart105[i-2100]?.getD (3,0,0,0) else (if i < 2140 then keysAtPart106[i-2120]?.getD (3,0,0,0) else keysAtPart107[i-2140]?.getD (3,0,0,0))) else (if i < 2180 then keysAtPart108[i-2160]?.getD (3,0,0,0) else (if i < 2200 then keysAtPart109[i-2180]?.getD (3,0,0,0) else keysAtPart110[i-2200]?.getD (3,0,0,0)))) else (if i < 2280 then (if i < 2240 then keysAtPart111[i-2220]?.getD (3,0,0,0) else (if i < 2260 then keysAtPart112[i-2240]?.getD (3,0,0,0) else keysAtPart113[i-2260]?.getD (3,0,0,0))) else (if i < 2300 then keysAtPart114[i-2280]?.getD (3,0,0,0) else (if i < 2320 then keysAtPart115[i-2300]?.getD (3,0,0,0) else keysAtPart116[i-2320]?.getD (3,0,0,0)))))) else (if i < 2580 then (if i < 2460 then (if i < 2400 then (if i < 2360 then keysAtPart117[i-2340]?.getD (3,0,0,0) else (if i < 2380 then keysAtPart118[i-2360]?.getD (3,0,0,0) else keysAtPart119[i-2380]?.getD (3,0,0,0))) else (if i < 2420 then keysAtPart120[i-2400]?.getD (3,0,0,0) else (if i < 2440 then keysAtPart121[i-2420]?.getD (3,0,0,0) else keysAtPart122[i-2440]?.getD (3,0,0,0)))) else (if i < 2520 then (if i < 2480 then keysAtPart123[i-2460]?.getD (3,0,0,0) else (if i < 2500 then keysAtPart124[i-2480]?.getD (3,0,0,0) else keysAtPart125[i-2500]?.getD (3,0,0,0))) else (if i < 2540 then keysAtPart126[i-2520]?.getD (3,0,0,0) else (if i < 2560 then keysAtPart127[i-2540]?.getD (3,0,0,0) else keysAtPart128[i-2560]?.getD (3,0,0,0))))) else (if i < 2700 then (if i < 2640 then (if i < 2600 then keysAtPart129[i-2580]?.getD (3,0,0,0) else (if i < 2620 then keysAtPart130[i-2600]?.getD (3,0,0,0) else keysAtPart131[i-2620]?.getD (3,0,0,0))) else (if i < 2660 then keysAtPart132[i-2640]?.getD (3,0,0,0) else (if i < 2680 then keysAtPart133[i-2660]?.getD (3,0,0,0) else keysAtPart134[i-2680]?.getD (3,0,0,0)))) else (if i < 2760 then (if i < 2720 then keysAtPart135[i-2700]?.getD (3,0,0,0) else (if i < 2740 then keysAtPart136[i-2720]?.getD (3,0,0,0) else keysAtPart137[i-2740]?.getD (3,0,0,0))) else (if i < 2780 then keysAtPart138[i-2760]?.getD (3,0,0,0) else (if i < 2800 then keysAtPart139[i-2780]?.getD (3,0,0,0) else keysAtPart140[i-2800]?.getD (3,0,0,0))))))) else (if i < 3280 then (if i < 3040 then (if i < 2920 then (if i < 2860 then (if i < 2840 then keysAtPart141[i-2820]?.getD (3,0,0,0) else keysAtPart142[i-2840]?.getD (3,0,0,0)) else (if i < 2880 then keysAtPart143[i-2860]?.getD (3,0,0,0) else (if i < 2900 then keysAtPart144[i-2880]?.getD (3,0,0,0) else keysAtPart145[i-2900]?.getD (3,0,0,0)))) else (if i < 2980 then (if i < 2940 then keysAtPart146[i-2920]?.getD (3,0,0,0) else (if i < 2960 then keysAtPart147[i-2940]?.getD (3,0,0,0) else keysAtPart148[i-2960]?.getD (3,0,0,0))) else (if i < 3000 then keysAtPart149[i-2980]?.getD (3,0,0,0) else (if i < 3020 then keysAtPart150[i-3000]?.getD (3,0,0,0) else keysAtPart151[i-3020]?.getD (3,0,0,0))))) else (if i < 3160 then (if i < 3100 then (if i < 3060 then keysAtPart152[i-3040]?.getD (3,0,0,0) else (if i < 3080 then keysAtPart153[i-3060]?.getD (3,0,0,0) else keysAtPart154[i-3080]?.getD (3,0,0,0))) else (if i < 3120 then keysAtPart155[i-3100]?.getD (3,0,0,0) else (if i < 3140 then keysAtPart156[i-3120]?.getD (3,0,0,0) else keysAtPart157[i-3140]?.getD (3,0,0,0)))) else (if i < 3220 then (if i < 3180 then keysAtPart158[i-3160]?.getD (3,0,0,0) else (if i < 3200 then keysAtPart159[i-3180]?.getD (3,0,0,0) else keysAtPart160[i-3200]?.getD (3,0,0,0))) else (if i < 3240 then keysAtPart161[i-3220]?.getD (3,0,0,0) else (if i < 3260 then keysAtPart162[i-3240]?.getD (3,0,0,0) else keysAtPart163[i-3260]?.getD (3,0,0,0)))))) else (if i < 3520 then (if i < 3400 then (if i < 3340 then (if i < 3300 then keysAtPart164[i-3280]?.getD (3,0,0,0) else (if i < 3320 then keysAtPart165[i-3300]?.getD (3,0,0,0) else keysAtPart166[i-3320]?.getD (3,0,0,0))) else (if i < 3360 then keysAtPart167[i-3340]?.getD (3,0,0,0) else (if i < 3380 then keysAtPart168[i-3360]?.getD (3,0,0,0) else keysAtPart169[i-3380]?.getD (3,0,0,0)))) else (if i < 3460 then (if i < 3420 then keysAtPart170[i-3400]?.getD (3,0,0,0) else (if i < 3440 then keysAtPart171[i-3420]?.getD (3,0,0,0) else keysAtPart172[i-3440]?.getD (3,0,0,0))) else (if i < 3480 then keysAtPart173[i-3460]?.getD (3,0,0,0) else (if i < 3500 then keysAtPart174[i-3480]?.getD (3,0,0,0) else keysAtPart175[i-3500]?.getD (3,0,0,0))))) else (if i < 3640 then (if i < 3580 then (if i < 3540 then keysAtPart176[i-3520]?.getD (3,0,0,0) else (if i < 3560 then keysAtPart177[i-3540]?.getD (3,0,0,0) else keysAtPart178[i-3560]?.getD (3,0,0,0))) else (if i < 3600 then keysAtPart179[i-3580]?.getD (3,0,0,0) else (if i < 3620 then keysAtPart180[i-3600]?.getD (3,0,0,0) else keysAtPart181[i-3620]?.getD (3,0,0,0)))) else (if i < 3700 then (if i < 3660 then keysAtPart182[i-3640]?.getD (3,0,0,0) else (if i < 3680 then keysAtPart183[i-3660]?.getD (3,0,0,0) else keysAtPart184[i-3680]?.getD (3,0,0,0))) else (if i < 3720 then keysAtPart185[i-3700]?.getD (3,0,0,0) else (if i < 3740 then keysAtPart186[i-3720]?.getD (3,0,0,0) else keysAtPart187[i-3740]?.getD (3,0,0,0)))))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(2552, 1679), (2561, 1681), (2563, 1683), (2565, 1685), (2567, 1687), (2569, 1689), (2571, 1691), (2631, 1727), (2632, 1729), (2633, 1731), (2634, 1733), (2635, 1735), (2636, 1739), (2637, 1741), (2638, 1743), (3695, 0)],
  [(2462, 1297), (2479, 1299), (2485, 1301), (2512, 1309), (2518, 1311), (2525, 1331), (2528, 1333), (2531, 1335), (2534, 1337), (2535, 1339), (2536, 1341), (2537, 1343), (2538, 1359), (2539, 1361), (2540, 1363), (3685, 0)],
  [(2209, 1217), (2227, 1223), (2247, 1225), (2267, 1227), (2287, 1229), (2307, 1231), (2327, 1233), (2347, 1235), (2378, 1253), (2394, 1255), (2410, 1257), (2425, 1259), (2439, 1261), (2441, 1263), (3751, 0)],
  [(1897, 1065), (1919, 1071), (1925, 1073), (1931, 1075), (1937, 1077), (1943, 1079), (1949, 1081), (1955, 1083), (1999, 1097), (2017, 1099), (2035, 1101), (2053, 1103), (2054, 1105), (2055, 1107), (2056, 1109), (2057, 1111), (2058, 1113), (2059, 1115), (3743, 0)],
  [(1595, 913), (1639, 919), (1642, 921), (1645, 923), (1648, 925), (1651, 927), (1654, 929), (1657, 931), (1685, 941), (1703, 943), (1721, 945), (1739, 947), (1757, 949), (1759, 951), (1761, 953), (1763, 955), (1765, 957), (1767, 963), (3733, 0)],
  [(1487, 841), (1495, 843), (1500, 845), (1504, 847), (1508, 849), (1510, 851), (1515, 853), (1518, 855), (1540, 863), (1546, 865), (1552, 867), (1558, 869), (1562, 871), (1566, 873), (1570, 875), (1571, 877), (1574, 879), (1575, 881), (1576, 887), (3729, 0)],
  [(1120, 761), (1141, 767), (1163, 769), (1188, 771), (1211, 773), (1234, 775), (1256, 777), (1278, 779), (1303, 785), (1320, 787), (1337, 789), (1353, 791), (1369, 793), (1387, 795), (1403, 797), (1419, 799), (1434, 801), (1449, 803), (1464, 805), (1465, 807), (1466, 809), (1467, 811), (3714, 0)],
  [(585, 159), (602, 161), (619, 163), (636, 165), (663, 167), (680, 169), (697, 171), (729, 175), (740, 177), (754, 179), (768, 181), (782, 183), (796, 185), (810, 187), (824, 189), (838, 191), (852, 193), (866, 195), (879, 197), (880, 201), (881, 203), (882, 215), (3671, 0)],
  [(552, 155), (569, 173), (574, 205), (575, 207), (576, 209), (577, 211), (578, 213), (580, 217), (581, 219), (582, 221), (583, 223), (584, 225), (3668, 0)],
  [(553, 155), (586, 173), (591, 205), (592, 207), (593, 209), (594, 211), (595, 213), (597, 217), (598, 219), (599, 221), (600, 223), (601, 225), (3668, 0)],
  [(554, 155), (603, 173), (608, 205), (609, 207), (610, 209), (611, 211), (612, 213), (614, 217), (615, 219), (616, 221), (617, 223), (618, 225), (3668, 0)],
  [(3763, 227), (3764, 159), (3765, 161), (3766, 163), (3671, 164), (555, 155), (620, 173), (625, 205), (626, 207), (627, 209), (628, 211), (629, 213), (631, 217), (632, 219), (633, 221), (634, 223), (635, 225), (3668, 0)],
  [(556, 155), (638, 173), (652, 205), (653, 207), (654, 209), (655, 211), (656, 213), (658, 217), (659, 219), (660, 221), (661, 223), (662, 225), (3677, 0)],
  [(557, 155), (637, 167), (664, 173), (669, 205), (670, 207), (671, 209), (672, 211), (673, 213), (675, 217), (676, 219), (677, 221), (678, 223), (679, 225), (3668, 0)],
  [(3763, 227), (3768, 167), (3769, 169), (3767, 170), (558, 155), (681, 173), (686, 205), (687, 207), (688, 209), (689, 211), (690, 213), (692, 217), (693, 219), (694, 221), (695, 223), (696, 225), (3668, 0)],
  [(922, 707), (924, 709), (1056, 733), (1057, 735), (1063, 747), (570, 159), (587, 161), (604, 163), (621, 165), (639, 167), (665, 169), (682, 171), (3667, 0)],
  [(932, 709), (944, 711), (956, 713), (968, 715), (980, 717), (992, 719), (1004, 721), (1016, 723), (1028, 725), (1040, 727), (1052, 729), (1076, 733), (3662, 0)],
  [(3772, 747), (3670, 734), (926, 709), (938, 711), (950, 713), (962, 715), (974, 717), (986, 719), (998, 721), (1010, 723), (1022, 725), (1034, 727), (1046, 729), (3662, 0)],
  [(570, 159), (587, 161), (604, 163), (621, 165), (639, 167), (665, 169), (682, 171), (717, 201), (718, 203), (719, 205), (720, 207), (721, 209), (722, 211), (723, 213), (724, 215), (725, 217), (726, 219), (727, 221), (728, 223), (3771, 731), (3773, 732), (923, 707), (925, 709), (937, 711), (949, 713), (961, 715), (973, 717), (985, 719), (997, 721), (1009, 723), (1021, 725), (1033, 727), (1045, 729), (3669, 0)],
  [(3763, 227), (3774, 175), (3768, 167), (3770, 176), (559, 155), (698, 173), (730, 205), (731, 207), (732, 209), (733, 211), (734, 213), (735, 217), (736, 219), (737, 221), (738, 223), (739, 225), (3668, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(2667, 1755), (2686, 1757), (2706, 1759), (2725, 1761), (2743, 1763), (2760, 1765), (2777, 1767), (2782, 1769), (2793, 1771), (2880, 1791), (2888, 1793), (2900, 1799), (2905, 1801), (2910, 1803), (2919, 1805), (2923, 1807), (2928, 1809), (2932, 1811), (2935, 1813), (2938, 1815), (2941, 1817), (2942, 1819), (3672, 0)],
  [(2639, 1751), (2651, 1769), (2652, 1771), (2666, 1821), (3673, 0)],
  [(3776, 1823), (3777, 1755), (3674, 1756), (2640, 1751), (2670, 1769), (2671, 1771), (2685, 1821), (3673, 0)],
  [(2641, 1751), (2647, 1755), (2690, 1769), (2691, 1771), (2705, 1821), (3676, 0)],
  [(3776, 1823), (3779, 1759), (3778, 1760), (2642, 1751), (2648, 1755), (2709, 1769), (2710, 1771), (2724, 1821), (3676, 0)],
  [(2643, 1751), (2687, 1759), (2727, 1769), (2728, 1771), (2742, 1821), (3707, 0)],
  [(2644, 1751), (2649, 1755), (2668, 1757), (2688, 1759), (2707, 1761), (2726, 1763), (2744, 1769), (2745, 1771), (2759, 1821), (3675, 0)],
  [(3776, 1823), (3781, 1763), (3782, 1765), (3780, 1766), (2645, 1751), (2650, 1755), (2669, 1757), (2689, 1759), (2708, 1761), (2761, 1769), (2762, 1771), (2776, 1821), (3675, 0)],
  [(2653, 1755), (2672, 1757), (2692, 1759), (2711, 1761), (2729, 1763), (2746, 1765), (2763, 1767), (2784, 1771), (2794, 1773), (2801, 1775), (2811, 1777), (2824, 1779), (2834, 1781), (2844, 1783), (2854, 1785), (2864, 1787), (3772, 747), (3773, 732), (1021, 725), (1033, 727), (1045, 729), (3682, 0)],
  [(3772, 747), (3773, 732), (3784, 1791), (923, 707), (925, 709), (937, 711), (949, 713), (961, 715), (973, 717), (985, 719), (997, 721), (1009, 723), (1021, 725), (1033, 727), (1045, 729), (3783, 1792), (2654, 1755), (2673, 1757), (2693, 1759), (2712, 1761), (2730, 1763), (2747, 1765), (2764, 1767), (2785, 1771), (2795, 1773), (2802, 1775), (2812, 1777), (2825, 1779), (2835, 1781), (2845, 1783), (2855, 1785), (2865, 1787), (3682, 0)],
  [(2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2875, 1791), (2881, 1793), (2899, 1821), (2967, 1829), (2980, 1845), (2993, 1847), (3011, 1849), (3029, 1851), (3040, 1853), (3051, 1855), (3062, 1857), (3073, 1859), (3084, 1861), (3095, 1863), (3106, 1865), (3121, 1871), (3132, 1877), (3140, 1889), (3710, 0)],
  [(2657, 1755), (2676, 1757), (2696, 1759), (2715, 1761), (2733, 1763), (2750, 1765), (2767, 1767), (2788, 1771), (2798, 1773), (2805, 1775), (2815, 1777), (2828, 1779), (2838, 1781), (2848, 1783), (2858, 1785), (2868, 1787), (2890, 1799), (3772, 747), (3773, 732), (1021, 725), (1033, 727), (1045, 729), (3682, 0)],
  [(3772, 747), (3773, 732), (3785, 1800), (1033, 727), (1045, 729), (2787, 1771), (2797, 1773), (2804, 1775), (2814, 1777), (2827, 1779), (2837, 1781), (2847, 1783), (2857, 1785), (2867, 1787), (3682, 0)],
  [(927, 709), (939, 711), (951, 713), (963, 715), (975, 717), (987, 719), (999, 721), (1011, 723), (1035, 727), (1047, 729), (1071, 733), (3662, 0)],
  [(928, 709), (940, 711), (952, 713), (964, 715), (976, 717), (988, 719), (1000, 721), (1012, 723), (1036, 727), (1048, 729), (1072, 733), (3662, 0)],
  [(929, 709), (941, 711), (953, 713), (965, 715), (977, 717), (989, 719), (1001, 721), (1013, 723), (1037, 727), (1049, 729), (1073, 733), (3662, 0)],
  [(930, 709), (942, 711), (954, 713), (966, 715), (978, 717), (990, 719), (1002, 721), (1014, 723), (1038, 727), (1050, 729), (1074, 733), (3662, 0)],
  [(931, 709), (943, 711), (955, 713), (967, 715), (979, 717), (991, 719), (1003, 721), (1015, 723), (1039, 727), (1051, 729), (1075, 733), (3662, 0)],
  [(933, 709), (945, 711), (957, 713), (969, 715), (981, 717), (993, 719), (1005, 721), (1017, 723), (1041, 727), (1053, 729), (1077, 733), (3662, 0)],
  [(934, 709), (946, 711), (958, 713), (970, 715), (982, 717), (994, 719), (1006, 721), (1018, 723), (1042, 727), (1054, 729), (1078, 733), (3662, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(935, 709), (947, 711), (959, 713), (971, 715), (983, 717), (995, 719), (1007, 721), (1019, 723), (1043, 727), (1055, 729), (1079, 733), (3662, 0)],
  [(3789, 737), (3790, 739), (3791, 741), (3792, 743), (3793, 745), (3794, 749), (3795, 751), (3796, 753), (3773, 732), (1080, 755), (3787, 1803), (3785, 1800), (2656, 1755), (2675, 1757), (2695, 1759), (2714, 1761), (2732, 1763), (2749, 1765), (2766, 1767), (3788, 0)],
  [(3710, 1828), (2943, 1825), (2957, 1879), (2958, 1881), (2959, 1883), (2960, 1885), (2961, 1887), (2963, 1891), (2964, 1893), (2965, 1895), (2966, 1897), (3701, 0)],
  [(2954, 1829), (2969, 1867), (2970, 1869), (2973, 1879), (2974, 1881), (2975, 1883), (2976, 1885), (2977, 1893), (2978, 1895), (2979, 1897), (3789, 737), (3790, 739), (3791, 741), (3792, 743), (3793, 745), (3794, 749), (3796, 753), (3708, 0)],
  [(2955, 1829), (2982, 1867), (2983, 1869), (2986, 1879), (2987, 1881), (2988, 1883), (2989, 1885), (2990, 1893), (2991, 1895), (2992, 1897), (3789, 737), (3790, 739), (3791, 741), (3792, 743), (3793, 745), (3794, 749), (3796, 753), (3708, 0)],
  [(2944, 1825), (3002, 1879), (3003, 1881), (3004, 1883), (3005, 1885), (3006, 1887), (3007, 1891), (3008, 1893), (3009, 1895), (3010, 1897), (3702, 0)],
  [(2945, 1825), (3020, 1879), (3021, 1881), (3022, 1883), (3023, 1885), (3024, 1887), (3025, 1891), (3026, 1893), (3027, 1895), (3028, 1897), (3702, 0)],
  [(2946, 1825), (2994, 1849), (3012, 1851), (3031, 1879), (3032, 1881), (3033, 1883), (3034, 1885), (3035, 1887), (3036, 1891), (3037, 1893), (3038, 1895), (3039, 1897), (3701, 0)],
  [(2947, 1825), (2995, 1849), (3013, 1851), (3042, 1879), (3043, 1881), (3044, 1883), (3045, 1885), (3046, 1887), (3047, 1891), (3048, 1893), (3049, 1895), (3050, 1897), (3701, 0)],
  [(2948, 1825), (2996, 1849), (3014, 1851), (3053, 1879), (3054, 1881), (3055, 1883), (3056, 1885), (3057, 1887), (3058, 1891), (3059, 1893), (3060, 1895), (3061, 1897), (3701, 0)],
  [(2949, 1825), (2997, 1849), (3015, 1851), (3064, 1879), (3065, 1881), (3066, 1883), (3067, 1885), (3068, 1887), (3069, 1891), (3070, 1893), (3071, 1895), (3072, 1897), (3701, 0)],
  [(2950, 1825), (2998, 1849), (3016, 1851), (3075, 1879), (3076, 1881), (3077, 1883), (3078, 1885), (3079, 1887), (3080, 1891), (3081, 1893), (3082, 1895), (3083, 1897), (3701, 0)],
  [(3798, 1862), (2951, 1825), (3086, 1879), (3087, 1881), (3088, 1883), (3089, 1885), (3090, 1887), (3091, 1891), (3092, 1893), (3093, 1895), (3094, 1897), (3701, 0)],
  [(3789, 737), (3790, 739), (3791, 741), (3792, 743), (3793, 745), (3794, 749), (3795, 751), (3796, 753), (3773, 732), (923, 707), (925, 709), (937, 711), (949, 713), (961, 715), (973, 717), (985, 719), (997, 721), (1009, 723), (1033, 727), (1045, 729), (1070, 735), (1080, 755), (3776, 1823), (3787, 1803), (3799, 1845), (3800, 1847), (3801, 1849), (3802, 1851), (3803, 1853), (3804, 1855), (3805, 1857), (3806, 1859), (3807, 1861), (3808, 0)],
  [(2952, 1825), (2968, 1845), (2981, 1847), (2999, 1849), (3017, 1851), (3097, 1879), (3098, 1881), (3099, 1883), (3100, 1885), (3101, 1887), (3102, 1891), (3103, 1893), (3104, 1895), (3105, 1897), (3701, 0)],
  [(3809, 1870), (2953, 1825), (2971, 1845), (2984, 1847), (3000, 1849), (3018, 1851), (3111, 1879), (3112, 1881), (3113, 1883), (3114, 1885), (3115, 1887), (3117, 1891), (3118, 1893), (3119, 1895), (3120, 1897), (3701, 0)],
  [(3810, 1865), (3811, 0)],
  [(3178, 1907), (3194, 1909), (3210, 1911), (3225, 1913), (3245, 1915), (3261, 1917), (3277, 1919), (3290, 1921), (3304, 1923), (3413, 1943), (3424, 1945), (3435, 1949), (3444, 1955), (3451, 1957), (3458, 1959), (3463, 1961), (3468, 1963), (3472, 1965), (3475, 1967), (3476, 1969), (3477, 1971), (2956, 1829), (3001, 1849), (3019, 1851), (3030, 1853), (3041, 1855), (3052, 1857), (3063, 1859), (3074, 1861), (3085, 1863), (3096, 1865), (3110, 1871), (3131, 1897), (3720, 0)],
  [(3141, 1903), (3162, 1935), (3163, 1939), (3164, 1941), (3177, 1973), (3730, 0)],
  [(3142, 1903), (3193, 1973), (3719, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(3143, 1903), (3209, 1973), (3719, 0)],
  [(2956, 1829), (3001, 1849), (3019, 1851), (3030, 1853), (3041, 1855), (3052, 1857), (3063, 1859), (3074, 1861), (3085, 1863), (3096, 1865), (3110, 1871), (3131, 1897), (3813, 1975), (3814, 1907), (3815, 1909), (3816, 1911), (3720, 1912), (3144, 1903), (3224, 1973), (3718, 0)],
  [(3145, 1903), (3229, 1935), (3230, 1939), (3231, 1941), (3244, 1973), (3730, 0)],
  [(3813, 1975), (3814, 1907), (3818, 1915), (3817, 1916), (3146, 1903), (3260, 1973), (3719, 0)],
  [(3813, 1975), (3819, 1918), (3147, 1903), (3159, 1907), (3226, 1915), (3276, 1973), (3719, 0)],
  [(3160, 1907), (3179, 1909), (3195, 1911), (3211, 1913), (3227, 1915), (3246, 1917), (3262, 1919), (3279, 1927), (3721, 0)],
  [(2956, 1829), (2972, 1845), (2985, 1847), (3001, 1849), (3019, 1851), (3030, 1853), (3041, 1855), (3052, 1857), (3063, 1859), (3074, 1861), (3085, 1863), (3096, 1865), (3110, 1871), (3129, 1893), (3130, 1895), (3131, 1897), (3132, 1899), (3789, 737), (3790, 739), (3791, 741), (3792, 743), (3793, 745), (3794, 749), (3795, 751), (3796, 753), (3797, 1798), (3773, 732), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2803, 1775), (2875, 1791), (2881, 1793), (2889, 1801), (2890, 1803), (2899, 1821), (2900, 1823), (923, 707), (925, 709), (937, 711), (949, 713), (961, 715), (973, 717), (985, 719), (997, 721), (1009, 723), (1070, 735), (1080, 755), (3813, 1975), (3821, 1921), (3820, 1922), (3161, 1907), (3180, 1909), (3196, 1911), (3212, 1913), (3228, 1915), (3247, 1917), (3263, 1919), (3303, 1973), (3717, 0)],
  [(3156, 1903), (3165, 1907), (3232, 1915), (3248, 1917), (3264, 1919), (3286, 1921), (3291, 1923), (3365, 1935), (3412, 1973), (3728, 0)],
  [(3157, 1903), (3166, 1907), (3233, 1915), (3249, 1917), (3265, 1919), (3287, 1921), (3292, 1923), (3366, 1935), (3423, 1973), (3728, 0)],
  [(3132, 1899), (3789, 737), (3790, 739), (3791, 741), (3792, 743), (3793, 745), (3794, 749), (3795, 751), (3796, 753), (3797, 1798), (3773, 732), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2875, 1791), (2881, 1793), (2889, 1801), (2890, 1803), (925, 709), (937, 711), (949, 713), (961, 715), (973, 717), (985, 719), (997, 721), (1009, 723), (1070, 735), (3813, 1975), (3823, 1943), (3824, 1945), (3822, 1948), (3158, 1903), (3167, 1907), (3183, 1909), (3199, 1911), (3234, 1915), (3250, 1917), (3266, 1919), (3288, 1921), (3293, 1923), (3434, 1973), (3718, 0)],
  [(3168, 1907), (3184, 1909), (3200, 1911), (3215, 1913), (3235, 1915), (3251, 1917), (3267, 1919), (3289, 1921), (3294, 1923), (3307, 1925), (3319, 1927), (3331, 1929), (3343, 1931), (3355, 1933), (3367, 1935), (3379, 1937), (3391, 1939), (3401, 1941), (3403, 1943), (3425, 1949), (3443, 1973), (3506, 1981), (3538, 2021), (3548, 2023), (3557, 2027), (3558, 2033), (3564, 2035), (3570, 2037), (3575, 2039), (3579, 2041), (3581, 2043), (3583, 2045), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2796, 1773), (2803, 1775), (2813, 1777), (2826, 1779), (2836, 1781), (2846, 1783), (2856, 1785), (2866, 1787), (2874, 1789), (2875, 1791), (2889, 1801), (2899, 1821), (3736, 0)],
  [(3482, 1977), (3514, 1997), (3518, 1999), (3536, 2047), (3537, 2049), (3727, 0)],
  [(3484, 1977), (3516, 1997), (3520, 1999), (3555, 2047), (3556, 2049), (3727, 0)],
  [(3478, 1977), (3495, 1997), (3496, 1999), (3504, 2047), (3505, 2049), (3727, 0)],
  [(3168, 1907), (3184, 1909), (3200, 1911), (3215, 1913), (3235, 1915), (3251, 1917), (3267, 1919), (3289, 1921), (3294, 1923), (3307, 1925), (3319, 1927), (3331, 1929), (3343, 1931), (3355, 1933), (3367, 1935), (3379, 1937), (3391, 1939), (3401, 1941), (3403, 1943), (3425, 1949), (3443, 1973), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2796, 1773), (2803, 1775), (2813, 1777), (2826, 1779), (2836, 1781), (2846, 1783), (2856, 1785), (2866, 1787), (2874, 1789), (2875, 1791), (2889, 1801), (2899, 1821), (3826, 2051), (3827, 2021), (3828, 2027), (3829, 1981), (3736, 2022), (3483, 1977), (3515, 1997), (3519, 1999), (3546, 2047), (3547, 2049), (3727, 0)],
  [(2079, 1145), (2089, 1147), (2099, 1149), (2111, 1151), (2120, 1153), (2129, 1155), (2138, 1157), (2147, 1159), (2169, 1175), (2173, 1177), (2177, 1179), (2181, 1181), (2189, 1187), (2190, 1189), (2191, 1191), (2551, 1679), (2560, 1681), (2562, 1683), (2564, 1685), (2566, 1687), (2568, 1689), (2570, 1691), (2596, 1705), (2603, 1707), (2610, 1709), (2617, 1711), (2618, 1713), (2619, 1719), (2626, 1721), (2627, 1723), (3754, 0)],
  [(286, 77), (302, 83), (320, 85), (322, 89), (324, 91), (339, 93), (354, 95), (372, 99), (390, 101), (406, 103), (422, 105), (438, 107), (454, 109), (470, 111), (486, 113), (502, 115), (517, 117), (531, 119), (545, 121), (550, 123), (3704, 0)],
  [(3832, 151), (303, 85), (355, 99), (373, 101), (3593, 2819), (3604, 2823), (3606, 2825), (3608, 2827), (3612, 2829), (3616, 2831), (3622, 2839), (3623, 2841), (3624, 2843), (3625, 2845), (3626, 2847), (3627, 2849), (3628, 2851), (3629, 2853), (3630, 2855), (3631, 2857), (3703, 0)],
  [(271, 77), (287, 83), (304, 85), (325, 93), (340, 95), (356, 99), (374, 101), (391, 103), (407, 105), (423, 107), (439, 109), (455, 111), (471, 113), (487, 115), (2551, 1679), (2560, 1681), (2568, 1689), (2570, 1691), (2572, 1693), (2573, 1695), (2574, 1697), (2575, 1699), (2582, 1701), (2589, 1703), (2596, 1705), (2603, 1707), (2610, 1709), (2617, 1711), (2618, 1713), (2619, 1719), (2626, 1721), (2627, 1723), (3706, 0)],
  [(3832, 151), (3593, 2819), (3602, 2821), (3604, 2823), (3606, 2825), (3608, 2827), (3612, 2829), (3616, 2831), (3620, 2835), (3621, 2837), (3622, 2839), (3623, 2841), (3624, 2843), (3625, 2845), (3626, 2847), (3627, 2849), (3628, 2851), (3629, 2853), (3630, 2855), (3631, 2857), (3833, 117), (3834, 119), (3683, 120), (305, 85), (357, 99), (375, 101), (3703, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(272, 77), (288, 83), (306, 85), (358, 99), (376, 101), (392, 103), (408, 105), (424, 107), (440, 109), (456, 111), (472, 113), (488, 115), (503, 117), (518, 119), (532, 121), (3700, 0)],
  [(3835, 124), (273, 77), (289, 83), (307, 85), (326, 93), (341, 95), (359, 99), (377, 101), (393, 103), (409, 105), (425, 107), (441, 109), (457, 111), (473, 113), (489, 115), (504, 117), (519, 119), (533, 121), (3690, 0)],
  [(274, 77), (290, 83), (308, 85), (321, 89), (323, 91), (327, 93), (342, 95), (360, 99), (378, 101), (394, 103), (410, 105), (426, 107), (442, 109), (458, 111), (474, 113), (490, 115), (505, 117), (520, 119), (534, 121), (546, 123), (3704, 0)],
  [(3838, 127), (275, 77), (291, 83), (309, 85), (328, 93), (343, 95), (361, 99), (379, 101), (395, 103), (411, 105), (427, 107), (443, 109), (459, 111), (475, 113), (491, 115), (506, 117), (521, 119), (535, 121), (3690, 0)],
  [(3838, 127), (276, 77), (292, 83), (310, 85), (329, 93), (344, 95), (362, 99), (380, 101), (396, 103), (412, 105), (428, 107), (444, 109), (460, 111), (476, 113), (492, 115), (507, 117), (522, 119), (536, 121), (3690, 0)],
  [(3838, 127), (277, 77), (293, 83), (311, 85), (330, 93), (345, 95), (363, 99), (381, 101), (397, 103), (413, 105), (429, 107), (445, 109), (461, 111), (477, 113), (493, 115), (508, 117), (523, 119), (537, 121), (3690, 0)],
  [(3838, 127), (278, 77), (294, 83), (312, 85), (331, 93), (346, 95), (364, 99), (382, 101), (398, 103), (414, 105), (430, 107), (446, 109), (462, 111), (478, 113), (494, 115), (509, 117), (524, 119), (538, 121), (3690, 0)],
  [(3838, 127), (279, 77), (295, 83), (313, 85), (332, 93), (347, 95), (365, 99), (383, 101), (399, 103), (415, 105), (431, 107), (447, 109), (463, 111), (479, 113), (495, 115), (510, 117), (525, 119), (539, 121), (3690, 0)],
  [(3838, 127), (280, 77), (296, 83), (314, 85), (333, 93), (348, 95), (366, 99), (384, 101), (400, 103), (416, 105), (432, 107), (448, 109), (464, 111), (480, 113), (496, 115), (511, 117), (526, 119), (540, 121), (3690, 0)],
  [(3838, 127), (2551, 1679), (2560, 1681), (2568, 1689), (2570, 1691), (2572, 1693), (2573, 1695), (2574, 1697), (2575, 1699), (2582, 1701), (2589, 1703), (2596, 1705), (2603, 1707), (2610, 1709), (2617, 1711), (2618, 1713), (2619, 1719), (2626, 1721), (2627, 1723), (3836, 123), (3839, 129), (3840, 131), (3841, 133), (3842, 135), (3843, 137), (3844, 139), (3837, 140), (281, 77), (297, 83), (315, 85), (334, 93), (349, 95), (367, 99), (385, 101), (401, 103), (417, 105), (433, 107), (449, 109), (465, 111), (481, 113), (497, 115), (512, 117), (551, 125), (3706, 0)],
  [(3838, 127), (282, 77), (298, 83), (316, 85), (335, 93), (350, 95), (368, 99), (386, 101), (402, 103), (418, 105), (434, 107), (450, 109), (466, 111), (482, 113), (498, 115), (513, 117), (527, 119), (541, 121), (547, 123), (3690, 0)],
  [(3838, 127), (283, 77), (299, 83), (317, 85), (336, 93), (351, 95), (369, 99), (387, 101), (403, 103), (419, 105), (435, 107), (451, 109), (467, 111), (483, 113), (499, 115), (514, 117), (528, 119), (542, 121), (548, 123), (3690, 0)],
  [(3838, 127), (284, 77), (300, 83), (318, 85), (337, 93), (352, 95), (370, 99), (388, 101), (404, 103), (420, 105), (436, 107), (452, 109), (468, 111), (484, 113), (500, 115), (515, 117), (529, 119), (543, 121), (549, 123), (3690, 0)],
  [(3838, 127), (3846, 143), (3847, 145), (3848, 147), (3836, 0)],
  [(3838, 127), (3849, 123), (285, 77), (301, 83), (319, 85), (338, 93), (353, 95), (371, 99), (389, 101), (405, 103), (421, 105), (437, 107), (453, 109), (469, 111), (485, 113), (501, 115), (516, 117), (530, 119), (544, 121), (3690, 0)],
  [(3696, 2818), (3485, 1977), (3511, 1991), (3512, 1993), (3513, 1995), (3517, 1997), (3521, 1999), (3522, 2001), (3523, 2003), (3590, 2827), (3591, 2829), (3592, 2831), (3734, 0)],
  [(3596, 2819), (3635, 2835), (3696, 0)],
  [(3597, 2819), (3636, 2835), (3696, 0)],
  [(3598, 2819), (3637, 2835), (3696, 0)],
  [(3610, 2827), (3614, 2829), (3618, 2831), (3639, 2835), (3647, 2837), (3650, 2839), (3485, 1977), (3511, 1991), (3512, 1993), (3513, 1995), (3517, 1997), (3521, 1999), (3522, 2001), (3523, 2003), (3734, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(3611, 2827), (3615, 2829), (3619, 2831), (3640, 2835), (3648, 2837), (3651, 2839), (3485, 1977), (3511, 1991), (3512, 1993), (3513, 1995), (3517, 1997), (3521, 1999), (3522, 2001), (3523, 2003), (3734, 0)],
  [(3599, 2819), (3641, 2835), (3649, 2837), (3652, 2839), (3653, 2841), (3654, 2843), (3655, 2845), (3715, 0)],
  [(3855, 2847), (3856, 2849), (3696, 2818), (3852, 2839), (3595, 2837), (3851, 0)],
  [(3762, 835), (1124, 767), (1145, 769), (1168, 771), (1192, 773), (1216, 775), (1238, 777), (1260, 779), (3852, 2839), (3853, 2841), (3854, 2843), (3711, 0)],
  [(3762, 835), (1106, 761), (1127, 767), (1149, 769), (1174, 771), (1197, 773), (1220, 775), (1242, 777), (1264, 779), (1289, 785), (1306, 787), (1323, 789), (1339, 791), (1355, 793), (1373, 795), (1389, 797), (1405, 799), (1420, 801), (1435, 803), (1450, 805), (3694, 0)],
  [(3762, 835), (1107, 761), (1128, 767), (1150, 769), (1175, 771), (1198, 773), (1221, 775), (1243, 777), (1265, 779), (1290, 785), (1307, 787), (1324, 789), (1340, 791), (1356, 793), (1374, 795), (1390, 797), (1406, 799), (1421, 801), (1436, 803), (1451, 805), (3694, 0)],
  [(3762, 835), (1108, 761), (1129, 767), (1151, 769), (1176, 771), (1199, 773), (1222, 775), (1244, 777), (1266, 779), (1291, 785), (1308, 787), (1325, 789), (1341, 791), (1357, 793), (1375, 795), (1391, 797), (1407, 799), (1422, 801), (1437, 803), (1452, 805), (3694, 0)],
  [(3762, 835), (1109, 761), (1130, 767), (1152, 769), (1177, 771), (1200, 773), (1223, 775), (1245, 777), (1267, 779), (1292, 785), (1309, 787), (1326, 789), (1342, 791), (1358, 793), (1376, 795), (1392, 797), (1408, 799), (1423, 801), (1438, 803), (1453, 805), (3694, 0)],
  [(3762, 835), (1110, 761), (1131, 767), (1153, 769), (1178, 771), (1201, 773), (1224, 775), (1246, 777), (1268, 779), (1293, 785), (1310, 787), (1327, 789), (1343, 791), (1359, 793), (1377, 795), (1393, 797), (1409, 799), (1424, 801), (1439, 803), (1454, 805), (3694, 0)],
  [(3762, 835), (1111, 761), (1132, 767), (1154, 769), (1179, 771), (1202, 773), (1225, 775), (1247, 777), (1269, 779), (1294, 785), (1311, 787), (1328, 789), (1344, 791), (1360, 793), (1378, 795), (1394, 797), (1410, 799), (1425, 801), (1440, 803), (1455, 805), (3694, 0)],
  [(3762, 835), (1112, 761), (1133, 767), (1155, 769), (1180, 771), (1203, 773), (1226, 775), (1248, 777), (1270, 779), (1295, 785), (1312, 787), (1329, 789), (1345, 791), (1361, 793), (1379, 795), (1395, 797), (1411, 799), (1426, 801), (1441, 803), (1456, 805), (3694, 0)],
  [(3762, 835), (1113, 761), (1134, 767), (1156, 769), (1181, 771), (1204, 773), (1227, 775), (1249, 777), (1271, 779), (1296, 785), (1313, 787), (1330, 789), (1346, 791), (1362, 793), (1380, 795), (1396, 797), (1412, 799), (1427, 801), (1442, 803), (1457, 805), (3694, 0)],
  [(3762, 835), (1114, 761), (1135, 767), (1157, 769), (1182, 771), (1205, 773), (1228, 775), (1250, 777), (1272, 779), (1297, 785), (1314, 787), (1331, 789), (1347, 791), (1363, 793), (1381, 795), (1397, 797), (1413, 799), (1428, 801), (1443, 803), (1458, 805), (3694, 0)],
  [(3762, 835), (1115, 761), (1136, 767), (1158, 769), (1183, 771), (1206, 773), (1229, 775), (1251, 777), (1273, 779), (1298, 785), (1315, 787), (1332, 789), (1348, 791), (1364, 793), (1382, 795), (1398, 797), (1414, 799), (1429, 801), (1444, 803), (1459, 805), (3694, 0)],
  [(3762, 835), (1116, 761), (1137, 767), (1159, 769), (1184, 771), (1207, 773), (1230, 775), (1252, 777), (1274, 779), (1299, 785), (1316, 787), (1333, 789), (1349, 791), (1365, 793), (1383, 795), (1399, 797), (1415, 799), (1430, 801), (1445, 803), (1460, 805), (3694, 0)],
  [(3762, 835), (1117, 761), (1138, 767), (1160, 769), (1185, 771), (1208, 773), (1231, 775), (1253, 777), (1275, 779), (1300, 785), (1317, 787), (1334, 789), (1350, 791), (1366, 793), (1384, 795), (1400, 797), (1416, 799), (1431, 801), (1446, 803), (1461, 805), (3694, 0)],
  [(3762, 835), (1118, 761), (1139, 767), (1161, 769), (1186, 771), (1209, 773), (1232, 775), (1254, 777), (1276, 779), (1301, 785), (1318, 787), (1335, 789), (1351, 791), (1367, 793), (1385, 795), (1401, 797), (1417, 799), (1432, 801), (1447, 803), (1462, 805), (3694, 0)],
  [(3762, 835), (1119, 761), (1140, 767), (1162, 769), (1187, 771), (1210, 773), (1233, 775), (1255, 777), (1277, 779), (1302, 785), (1319, 787), (1336, 789), (1352, 791), (1368, 793), (1386, 795), (1402, 797), (1418, 799), (1433, 801), (1448, 803), (1463, 805), (3694, 0)],
  [(3756, 1747), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (3852, 2839), (3853, 2841), (3854, 2843), (3699, 760), (1103, 771), (1104, 775), (3705, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1164, 771), (1212, 775), (1280, 789), (1281, 791), (1282, 793), (3852, 2839), (3712, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1165, 771), (1213, 775), (3852, 2839), (3853, 2841), (3854, 2843), (3705, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1166, 771), (1214, 775), (3852, 2839), (3853, 2841), (3854, 2843), (3705, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1167, 771), (1215, 775), (3852, 2839), (3853, 2841), (3854, 2843), (3705, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1170, 771), (1218, 775), (3852, 2839), (3853, 2841), (3854, 2843), (3705, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (3852, 2839), (3853, 2841), (3854, 2843), (3875, 785), (3859, 793), (3876, 787), (3877, 789), (3878, 791), (3879, 797), (3874, 798), (1171, 771), (1219, 775), (3705, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (3852, 2839), (3853, 2841), (3854, 2843), (3880, 766), (1121, 771), (1122, 775), (1123, 785), (3705, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1142, 785), (1143, 787), (1144, 789), (1146, 801), (1147, 803), (3854, 2843), (3693, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (3696, 2834), (3854, 2843), (3881, 772), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (1189, 785), (1190, 787), (1191, 789), (1194, 801), (1195, 803), (3693, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1235, 785), (1236, 787), (1237, 789), (1239, 801), (1240, 803), (3854, 2843), (3693, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1257, 785), (1258, 787), (1259, 789), (1261, 801), (1262, 803), (3854, 2843), (3693, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (3852, 2839), (3853, 2841), (3854, 2843), (3882, 769), (3884, 777), (3885, 779), (3883, 794), (1125, 767), (1169, 771), (1193, 773), (1217, 775), (3711, 0)],
  [(3756, 1747), (3762, 835), (3860, 807), (3862, 811), (3868, 823), (3869, 825), (3870, 827), (1105, 761), (1126, 767), (1148, 769), (1196, 773), (1241, 777), (1263, 779), (1288, 785), (1305, 787), (1322, 789), (1338, 791), (1354, 793), (1372, 795), (1388, 797), (1404, 799), (2551, 1679), (2560, 1681), (2564, 1685), (2568, 1689), (2570, 1691), (2573, 1695), (2574, 1697), (2575, 1699), (2582, 1701), (2589, 1703), (2596, 1705), (2603, 1707), (2610, 1709), (2617, 1711), (2619, 1719), (2627, 1723), (3699, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1171, 771), (1219, 775), (3852, 2839), (3853, 2841), (3854, 2843), (3705, 0)],
  [(3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1164, 771), (1189, 773), (1212, 775), (1279, 787), (1782, 991), (1794, 995), (1846, 1009), (1856, 1013), (1865, 1019), (1866, 1021), (1867, 1023), (1871, 1025), (1875, 1027), (1876, 1029), (1877, 1031), (3853, 2841), (3854, 2843), (3741, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1283, 785), (1304, 787), (1321, 789), (1370, 801), (1371, 803), (3594, 2819), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (3637, 2843), (3638, 2845), (3693, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (3594, 2819), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (3635, 2839), (3636, 2841), (3637, 2843), (3638, 2845), (3642, 2853), (3643, 2855), (3882, 769), (3884, 777), (3885, 779), (3705, 770), (3876, 787), (3877, 789), (1172, 801), (1173, 803), (3693, 0)],
  [(3756, 1747), (3762, 835), (3860, 807), (3862, 811), (3868, 823), (3869, 825), (3870, 827), (3594, 2819), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (3638, 2845), (3642, 2853), (3643, 2855), (2551, 1679), (2560, 1681), (2564, 1685), (2568, 1689), (2570, 1691), (2573, 1695), (2574, 1697), (2575, 1699), (2582, 1701), (2589, 1703), (2596, 1705), (2603, 1707), (2610, 1709), (2617, 1711), (2619, 1719), (2627, 1723), (2628, 1735), (2629, 1737), (2630, 1739), (3887, 805), (3882, 769), (3884, 777), (3885, 779), (3890, 795), (3891, 774), (3876, 787), (3877, 789), (3878, 791), (3879, 797), (3888, 799), (1104, 761), (1122, 767), (1216, 793), (3699, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (3594, 2819), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (3637, 2843), (3638, 2845), (2628, 1735), (2629, 1737), (2630, 1739), (3892, 772), (3887, 805), (1190, 787), (1191, 789), (1194, 801), (1195, 803), (3693, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1474, 839), (1520, 857), (1530, 863), (1541, 871), (1542, 873), (1543, 875), (1544, 877), (3852, 2839), (3712, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1490, 843), (1547, 867), (1560, 881), (1561, 891), (3485, 1977), (3507, 1983), (3517, 1997), (3522, 2001), (3523, 2003), (3524, 2005), (3525, 2007), (3528, 2019), (3529, 2021), (3735, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1491, 843), (1548, 867), (1564, 881), (1565, 891), (3485, 1977), (3507, 1983), (3517, 1997), (3522, 2001), (3523, 2003), (3524, 2005), (3525, 2007), (3528, 2019), (3529, 2021), (3735, 0)],
  [(1485, 841), (1492, 843), (1498, 845), (1502, 847), (1506, 849), (1513, 853), (1549, 867), (1568, 883), (1569, 887), (2551, 1679), (2560, 1681), (2562, 1683), (2564, 1685), (2568, 1689), (2574, 1697), (2575, 1699), (2582, 1701), (2589, 1703), (2596, 1705), (2603, 1707), (2610, 1709), (2619, 1719), (2627, 1723), (3725, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (2628, 1735), (2629, 1737), (2630, 1739), (3852, 2839), (3853, 2841), (3854, 2843), (3858, 2834), (3887, 805), (3594, 2819), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (3634, 2837), (3638, 2845), (3642, 2853), (3643, 2855), (3644, 2857), (3893, 784), (3890, 795), (3882, 769), (3884, 777), (3885, 779), (1123, 767), (1164, 771), (1189, 773), (1212, 775), (1280, 789), (1281, 791), (1282, 793), (1284, 797), (1285, 799), (1286, 801), (1287, 803), (3894, 865), (3895, 871), (3896, 873), (3897, 875), (3712, 876), (1493, 843), (1550, 867), (3713, 0)],
  [(3761, 911), (1468, 841), (1469, 843), (1470, 845), (1471, 853), (1472, 855), (1475, 867), (1477, 871), (1478, 873), (1479, 875), (1480, 877), (1481, 879), (1482, 881), (1483, 883), (3664, 0)],
  [(3761, 911), (2628, 1735), (2629, 1737), (2630, 1739), (3858, 2834), (3887, 805), (3594, 2819), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (3634, 2837), (3638, 2845), (3642, 2853), (3643, 2855), (3893, 784), (3882, 769), (3884, 777), (3885, 779), (1123, 767), (1164, 771), (1189, 773), (1212, 775), (1280, 789), (1281, 791), (1282, 793), (3894, 865), (3899, 839), (3898, 856), (1484, 841), (1488, 843), (1496, 845), (1511, 853), (1516, 855), (1521, 867), (1523, 871), (1524, 873), (1525, 875), (1526, 877), (1528, 881), (1529, 883), (3664, 0)],
  [(1581, 913), (1625, 919), (1641, 921), (1644, 923), (1647, 925), (1650, 927), (1653, 929), (1656, 931), (1671, 941), (1689, 943), (1707, 945), (1725, 947), (1743, 949), (1758, 951), (1760, 953), (1762, 955), (1764, 957), (3733, 0)],
  [(896, 733), (897, 735), (898, 737), (899, 739), (900, 741), (901, 743), (902, 745), (903, 747), (904, 749), (905, 751), (906, 753), (3670, 0)],
  [(884, 733), (885, 735), (886, 737), (887, 739), (888, 741), (889, 743), (890, 745), (891, 747), (892, 749), (893, 751), (894, 753), (3670, 0)],
  [(937, 733), (938, 735), (939, 737), (940, 739), (941, 741), (942, 743), (943, 745), (944, 747), (945, 749), (946, 751), (947, 753), (3670, 0)],
  [(1596, 921), (1597, 923), (1598, 925), (1599, 927), (1600, 929), (1601, 931), (1603, 951), (1604, 953), (1605, 955), (1606, 957), (1608, 963), (3733, 0)],
  [(895, 705), (3902, 0)],
  [(883, 705), (3903, 0)],
  [(3756, 1747), (2542, 1681), (2543, 1727), (2544, 1729), (2545, 1731), (2546, 1733), (2547, 1735), (2548, 1737), (2549, 1739), (3697, 0)],
  [(3585, 2833), (3586, 2835), (3589, 2851), (3696, 0)],
  [(3632, 2833), (3645, 2835), (3660, 2851), (3696, 0)],
  [(908, 705), (3904, 0)],
  [(909, 705), (949, 733), (950, 735), (951, 737), (952, 739), (953, 741), (954, 743), (955, 745), (956, 747), (957, 749), (958, 751), (959, 753), (3670, 0)],
  [(910, 705), (961, 733), (962, 735), (963, 737), (964, 739), (965, 741), (966, 743), (967, 745), (968, 747), (969, 749), (970, 751), (971, 753), (3670, 0)],
  [(911, 705), (973, 733), (974, 735), (975, 737), (976, 739), (977, 741), (978, 743), (979, 745), (980, 747), (981, 749), (982, 751), (983, 753), (3670, 0)],
  [(912, 705), (985, 733), (986, 735), (987, 737), (988, 739), (989, 741), (990, 743), (991, 745), (992, 747), (993, 749), (994, 751), (995, 753), (3670, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(3732, 720), (913, 705), (997, 733), (998, 735), (999, 737), (1000, 739), (1001, 741), (1002, 743), (1003, 745), (1004, 747), (1005, 749), (1006, 751), (1007, 753), (3670, 0)],
  [(3906, 691), (3907, 685), (3911, 711), (3912, 713), (3913, 715), (3914, 717), (3915, 719), (3908, 1675), (3905, 915), (3909, 2817), (3910, 2859), (3916, 0)],
  [(1786, 993), (1788, 995), (1795, 997), (1823, 1005), (1830, 1007), (1837, 1019), (1839, 1023), (1840, 1025), (1841, 1027), (1842, 1029), (1844, 1033), (1845, 1035), (3665, 0)],
  [(572, 159), (589, 161), (606, 163), (623, 165), (650, 167), (667, 169), (684, 171), (918, 705), (922, 707), (924, 709), (1056, 733), (1057, 735), (1058, 737), (1059, 739), (1060, 741), (1061, 743), (1062, 745), (1063, 747), (1064, 749), (1065, 751), (1066, 753), (1067, 755), (1068, 757), (1069, 759), (3667, 0)],
  [(573, 159), (590, 161), (607, 163), (624, 165), (651, 167), (668, 169), (685, 171), (918, 705), (922, 707), (924, 709), (1056, 733), (1057, 735), (1058, 737), (1059, 739), (1060, 741), (1061, 743), (1062, 745), (1063, 747), (1064, 749), (1065, 751), (1066, 753), (1067, 755), (1068, 757), (1069, 759), (3667, 0)],
  [(918, 705), (922, 707), (924, 709), (1056, 733), (1057, 735), (1058, 737), (1059, 739), (1060, 741), (1061, 743), (1062, 745), (1063, 747), (1064, 749), (1065, 751), (1066, 753), (1067, 755), (1068, 757), (1069, 759), (3919, 201), (3920, 203), (3775, 214), (579, 159), (596, 161), (613, 163), (630, 165), (657, 167), (674, 169), (691, 171), (3667, 0)],
  [(560, 155), (640, 167), (699, 173), (708, 175), (741, 201), (742, 203), (743, 205), (744, 207), (745, 209), (746, 211), (747, 213), (748, 215), (749, 217), (750, 219), (751, 221), (752, 223), (753, 225), (3668, 0)],
  [(561, 155), (641, 167), (700, 173), (709, 175), (755, 201), (756, 203), (757, 205), (758, 207), (759, 209), (760, 211), (761, 213), (762, 215), (763, 217), (764, 219), (765, 221), (766, 223), (767, 225), (3668, 0)],
  [(562, 155), (642, 167), (701, 173), (710, 175), (769, 201), (770, 203), (771, 205), (772, 207), (773, 209), (774, 211), (775, 213), (776, 215), (777, 217), (778, 219), (779, 221), (780, 223), (781, 225), (3668, 0)],
  [(563, 155), (643, 167), (702, 173), (711, 175), (783, 201), (784, 203), (785, 205), (786, 207), (787, 209), (788, 211), (789, 213), (790, 215), (791, 217), (792, 219), (793, 221), (794, 223), (795, 225), (3668, 0)],
  [(564, 155), (644, 167), (703, 173), (712, 175), (797, 201), (798, 203), (799, 205), (800, 207), (801, 209), (802, 211), (803, 213), (804, 215), (805, 217), (806, 219), (807, 221), (808, 223), (809, 225), (3668, 0)],
  [(565, 155), (645, 167), (704, 173), (713, 175), (811, 201), (812, 203), (813, 205), (814, 207), (815, 209), (816, 211), (817, 213), (818, 215), (819, 217), (820, 219), (821, 221), (822, 223), (823, 225), (3668, 0)],
  [(566, 155), (646, 167), (705, 173), (714, 175), (825, 201), (826, 203), (827, 205), (828, 207), (829, 209), (830, 211), (831, 213), (832, 215), (833, 217), (834, 219), (835, 221), (836, 223), (837, 225), (3668, 0)],
  [(567, 155), (647, 167), (706, 173), (715, 175), (839, 201), (840, 203), (841, 205), (842, 207), (843, 209), (844, 211), (845, 213), (846, 215), (847, 217), (848, 219), (849, 221), (850, 223), (851, 225), (3668, 0)],
  [(568, 155), (648, 167), (707, 173), (716, 175), (853, 201), (854, 203), (855, 205), (856, 207), (857, 209), (858, 211), (859, 213), (860, 215), (861, 217), (862, 219), (863, 221), (864, 223), (865, 225), (3668, 0)],
  [(918, 705), (922, 707), (924, 709), (936, 711), (948, 713), (960, 715), (972, 717), (984, 719), (996, 721), (1008, 723), (1020, 725), (1032, 727), (1044, 729), (1058, 737), (1059, 739), (1060, 741), (1061, 743), (1062, 745), (1064, 749), (1065, 751), (1066, 753), (1067, 755), (1068, 757), (1069, 759), (3763, 227), (3922, 179), (3923, 181), (3924, 183), (3925, 185), (3926, 187), (3927, 189), (3928, 191), (3929, 193), (3930, 195), (3921, 196), (571, 159), (588, 161), (605, 163), (622, 165), (649, 167), (666, 169), (683, 171), (867, 201), (868, 203), (869, 205), (870, 207), (871, 209), (872, 211), (873, 213), (874, 215), (875, 217), (876, 219), (877, 221), (878, 223), (3669, 0)],
  [(3931, 731), (3906, 0)],
  [(3931, 731), (3907, 0)],
  [(3931, 731), (3911, 0)],
  [(3931, 731), (3912, 0)]
]

def hintsAtPart9 : Array (List (ℕ × ℕ)) := #[
  [(3931, 731), (3913, 0)],
  [(3931, 731), (3914, 0)],
  [(3931, 731), (3915, 0)],
  [(3622, 2833), (3652, 2851), (3852, 0)],
  [(3756, 1747), (2553, 1681), (2575, 1727), (2576, 1729), (2577, 1731), (2578, 1733), (2579, 1735), (2580, 1737), (2581, 1739), (3697, 0)],
  [(3756, 1747), (2554, 1681), (2582, 1727), (2583, 1729), (2584, 1731), (2585, 1733), (2586, 1735), (2587, 1737), (2588, 1739), (3697, 0)],
  [(3756, 1747), (2555, 1681), (2589, 1727), (2590, 1729), (2591, 1731), (2592, 1733), (2593, 1735), (2594, 1737), (2595, 1739), (3697, 0)],
  [(3756, 1747), (2556, 1681), (2596, 1727), (2597, 1729), (2598, 1731), (2599, 1733), (2600, 1735), (2601, 1737), (2602, 1739), (3697, 0)],
  [(3756, 1747), (2557, 1681), (2603, 1727), (2604, 1729), (2605, 1731), (2606, 1733), (2607, 1735), (2608, 1737), (2609, 1739), (3697, 0)],
  [(3756, 1747), (2558, 1681), (2610, 1727), (2611, 1729), (2612, 1731), (2613, 1733), (2614, 1735), (2615, 1737), (2616, 1739), (3697, 0)],
  [(3498, 2035), (3499, 2037), (3500, 2039), (3501, 2041), (3502, 2043), (3503, 2045), (3506, 2051), (3829, 0)],
  [(3515, 1997), (3519, 1999), (3540, 2035), (3541, 2037), (3542, 2039), (3543, 2041), (3544, 2043), (3545, 2045), (3546, 2047), (3547, 2049), (3548, 2051), (3727, 0)],
  [(3584, 2819), (3587, 2847), (3588, 2849), (3909, 0)],
  [(2541, 1679), (3908, 0)],
  [(3497, 2033), (3946, 0)],
  [(3539, 2033), (3947, 0)],
  [(3600, 2819), (3656, 2847), (3658, 2849), (3910, 0)],
  [(3931, 731), (3933, 685), (3948, 2817), (3950, 1981), (3952, 2859), (3951, 2023), (3949, 1675), (3747, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3950, 1981), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2796, 1773), (2803, 1775), (2813, 1777), (2826, 1779), (2836, 1781), (2846, 1783), (2856, 1785), (2866, 1787), (2874, 1789), (2875, 1791), (2881, 1793), (2889, 1801), (2890, 1803), (2891, 1805), (2892, 1807), (2893, 1809), (2894, 1811), (2896, 1815), (2897, 1817), (2899, 1821), (2900, 1823), (3168, 1907), (3184, 1909), (3200, 1911), (3215, 1913), (3235, 1915), (3251, 1917), (3267, 1919), (3289, 1921), (3294, 1923), (3307, 1925), (3319, 1927), (3331, 1929), (3343, 1931), (3355, 1933), (3367, 1935), (3379, 1937), (3391, 1939), (3401, 1941), (3403, 1943), (3425, 1949), (3442, 1971), (3443, 1973), (3444, 1975), (3482, 2021), (3483, 2023), (3484, 2027), (3485, 2033), (3486, 2035), (3487, 2037), (3488, 2039), (3489, 2041), (3490, 2043), (3491, 2045), (3772, 747), (3773, 732), (923, 707), (925, 709), (997, 721), (1009, 723), (1021, 725), (1045, 729), (1070, 735), (3786, 1899), (3812, 1876), (3108, 1869), (3122, 1879), (3123, 1881), (3124, 1883), (3125, 1885), (3126, 1887), (3128, 1891), (3736, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3772, 747), (3797, 1812), (2781, 1769), (2792, 1771), (2884, 1793), (2934, 1821), (3679, 0)]
]

def hintsAtPart10 : Array (List (ℕ × ℕ)) := #[
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (2876, 1791), (2882, 1793), (2901, 1801), (2906, 1803), (2911, 1807), (2912, 1809), (2913, 1811), (2914, 1813), (2915, 1815), (2916, 1817), (2917, 1819), (2918, 1821), (2919, 1823), (3773, 732), (923, 707), (925, 709), (997, 721), (1009, 723), (1021, 725), (3681, 0)],
  [(3931, 731), (2789, 1771), (2799, 1773), (3772, 747), (3773, 732), (1021, 725), (1033, 727), (1045, 729), (1080, 755), (3682, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (2780, 1769), (2790, 1771), (2883, 1793), (2927, 1821), (3679, 0)],
  [(3931, 731), (3772, 747), (3789, 737), (3790, 739), (3791, 741), (3792, 743), (3795, 751), (3796, 753), (3958, 1809), (3773, 732), (3955, 1810), (1033, 727), (1045, 729), (1080, 755), (2791, 1771), (2800, 1773), (2808, 1775), (2819, 1777), (2831, 1779), (2841, 1781), (2851, 1783), (2861, 1785), (2871, 1787), (3682, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (2877, 1791), (2885, 1793), (2902, 1801), (2907, 1803), (2915, 1805), (2920, 1807), (2924, 1809), (2929, 1811), (2936, 1819), (2937, 1821), (2938, 1823), (3773, 732), (923, 707), (925, 709), (997, 721), (1009, 723), (1021, 725), (3680, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (2878, 1791), (2886, 1793), (2903, 1801), (2908, 1803), (2916, 1805), (2921, 1807), (2925, 1809), (2930, 1811), (2939, 1819), (2940, 1821), (2941, 1823), (3773, 732), (923, 707), (925, 709), (997, 721), (1009, 723), (1021, 725), (3680, 0)],
  [(2646, 1751), (2778, 1769), (2783, 1771), (2812, 1793), (2814, 1801), (2816, 1805), (2817, 1807), (2818, 1809), (2819, 1811), (2820, 1813), (2821, 1815), (2822, 1817), (2823, 1821), (3673, 0)],
  [(2806, 1775), (2829, 1779), (2839, 1781), (2849, 1783), (2859, 1785), (2869, 1787), (3956, 0)],
  [(2807, 1775), (2830, 1779), (2840, 1781), (2850, 1783), (2860, 1785), (2870, 1787), (3957, 0)],
  [(2809, 1775), (2832, 1779), (2842, 1781), (2852, 1783), (2862, 1785), (2872, 1787), (3960, 0)],
  [(2810, 1775), (2833, 1779), (2843, 1781), (2853, 1783), (2863, 1785), (2873, 1787), (3961, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3772, 747), (3773, 732), (923, 707), (925, 709), (997, 721), (1009, 723), (1021, 725), (1033, 727), (1045, 729), (1080, 755), (3776, 1823), (3784, 1791), (3787, 1803), (3962, 1777), (3963, 1805), (3964, 1807), (3965, 1815), (3966, 1817), (3959, 1800), (2787, 1771), (2797, 1773), (2804, 1775), (2827, 1779), (2837, 1781), (2847, 1783), (2857, 1785), (2867, 1787), (3682, 0)],
  [(2640, 1751), (2670, 1769), (2671, 1771), (2673, 1793), (2675, 1801), (2677, 1805), (2678, 1807), (2679, 1809), (2680, 1811), (2681, 1813), (2682, 1815), (2683, 1817), (2685, 1821), (3673, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3773, 732), (923, 707), (925, 709), (997, 721), (1009, 723), (1021, 725), (1080, 755), (3776, 1823), (3784, 1791), (3787, 1803), (3968, 1757), (3967, 1754), (2654, 1793), (2656, 1801), (2658, 1805), (2659, 1807), (2660, 1809), (2661, 1811), (2662, 1813), (2663, 1815), (2664, 1817), (3777, 0)],
  [(2642, 1751), (2648, 1755), (2709, 1769), (2710, 1771), (2712, 1793), (2714, 1801), (2716, 1805), (2717, 1807), (2718, 1809), (2719, 1811), (2720, 1813), (2721, 1815), (2722, 1817), (2724, 1821), (3676, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3773, 732), (923, 707), (925, 709), (997, 721), (1009, 723), (1021, 725), (1080, 755), (3776, 1823), (3784, 1791), (3787, 1803), (3970, 1761), (3969, 1758), (2693, 1793), (2695, 1801), (2697, 1805), (2698, 1807), (2699, 1809), (2700, 1811), (2701, 1813), (2702, 1815), (2703, 1817), (3779, 0)],
  [(2730, 1793), (2732, 1801), (2734, 1805), (2735, 1807), (2736, 1809), (2737, 1811), (2738, 1813), (2739, 1815), (2740, 1817), (3781, 0)],
  [(2747, 1793), (2749, 1801), (2751, 1805), (2752, 1807), (2753, 1809), (2754, 1811), (2755, 1813), (2756, 1815), (2757, 1817), (3782, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3773, 732), (923, 707), (925, 709), (997, 721), (1009, 723), (1021, 725), (1080, 755), (3776, 1823), (3784, 1791), (3787, 1803), (3972, 1763), (3973, 1765), (3971, 1766), (2764, 1793), (2766, 1801), (2768, 1805), (2769, 1807), (2770, 1809), (2771, 1811), (2772, 1813), (2773, 1815), (2774, 1817), (3783, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3974, 1798), (3773, 732), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2796, 1773), (2803, 1775), (2813, 1777), (2826, 1779), (2836, 1781), (2846, 1783), (2856, 1785), (2866, 1787), (2875, 1791), (2881, 1793), (2890, 1803), (2891, 1805), (2892, 1807), (2893, 1809), (2894, 1811), (2896, 1815), (2897, 1817), (2899, 1821), (2900, 1823), (923, 707), (925, 709), (997, 721), (1009, 723), (1021, 725), (1070, 735), (3786, 1899), (3812, 1876), (2956, 1829), (3110, 1871), (3129, 1893), (3954, 0)]
]

def hintsAtPart11 : Array (List (ℕ × ℕ)) := #[
  [(3931, 731), (2962, 1829), (3109, 1869), (3116, 1871), (3127, 1877), (3133, 1879), (3134, 1881), (3135, 1883), (3136, 1885), (3137, 1893), (3138, 1895), (3139, 1897), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2796, 1773), (2803, 1775), (2813, 1777), (2826, 1779), (2836, 1781), (2846, 1783), (2856, 1785), (2866, 1787), (2874, 1789), (2875, 1791), (2894, 1811), (2895, 1813), (2896, 1815), (3709, 0)],
  [(3931, 731), (3950, 1981), (3479, 1997), (3480, 2017), (3481, 2019), (3482, 2021), (3483, 2023), (3484, 2027), (3485, 2033), (3486, 2035), (3487, 2037), (3488, 2039), (3489, 2041), (3490, 2043), (3491, 2045), (3492, 2047), (3493, 2049), (3494, 2051), (3772, 747), (3726, 1924), (3148, 1903), (3278, 1921), (3305, 1943), (3306, 1945), (3308, 1957), (3309, 1959), (3310, 1961), (3311, 1963), (3312, 1965), (3313, 1967), (3314, 1969), (3315, 1971), (3316, 1973), (3718, 0)],
  [(3931, 731), (3291, 1943), (3292, 1945), (3293, 1949), (3295, 1957), (3296, 1959), (3297, 1961), (3298, 1963), (3299, 1965), (3300, 1967), (3301, 1969), (3302, 1971), (3822, 0)],
  [(3150, 1903), (3280, 1921), (3329, 1943), (3330, 1945), (3332, 1957), (3333, 1959), (3334, 1961), (3335, 1963), (3336, 1965), (3337, 1967), (3338, 1969), (3339, 1971), (3340, 1973), (3718, 0)],
  [(3151, 1903), (3281, 1921), (3341, 1943), (3342, 1945), (3344, 1957), (3345, 1959), (3346, 1961), (3347, 1963), (3348, 1965), (3349, 1967), (3350, 1969), (3351, 1971), (3352, 1973), (3718, 0)],
  [(3152, 1903), (3282, 1921), (3353, 1943), (3354, 1945), (3356, 1957), (3357, 1959), (3358, 1961), (3359, 1963), (3360, 1965), (3361, 1967), (3362, 1969), (3363, 1971), (3364, 1973), (3718, 0)],
  [(3154, 1903), (3284, 1921), (3377, 1943), (3378, 1945), (3380, 1957), (3381, 1959), (3382, 1961), (3383, 1963), (3384, 1965), (3385, 1967), (3386, 1969), (3387, 1971), (3388, 1973), (3718, 0)],
  [(3155, 1903), (3285, 1921), (3389, 1943), (3390, 1945), (3392, 1957), (3393, 1959), (3394, 1961), (3395, 1963), (3396, 1965), (3397, 1967), (3398, 1969), (3399, 1971), (3400, 1973), (3718, 0)],
  [(3149, 1903), (3279, 1921), (3317, 1943), (3318, 1945), (3320, 1957), (3321, 1959), (3322, 1961), (3323, 1963), (3324, 1965), (3325, 1967), (3326, 1969), (3327, 1971), (3328, 1973), (3718, 0)],
  [(3144, 1903), (3211, 1921), (3213, 1943), (3214, 1945), (3216, 1957), (3217, 1959), (3218, 1961), (3219, 1963), (3220, 1965), (3221, 1967), (3222, 1969), (3223, 1971), (3224, 1973), (3718, 0)],
  [(3977, 1934), (3153, 1903), (3283, 1921), (3365, 1943), (3366, 1945), (3368, 1957), (3369, 1959), (3370, 1961), (3371, 1963), (3372, 1965), (3373, 1967), (3374, 1969), (3375, 1971), (3376, 1973), (3718, 0)],
  [(3979, 1929), (3980, 1931), (3981, 1933), (3982, 1937), (3983, 1939), (3984, 1927), (3985, 1913), (3986, 0)],
  [(3179, 1921), (3181, 1943), (3182, 1945), (3185, 1957), (3186, 1959), (3187, 1961), (3188, 1963), (3189, 1965), (3190, 1967), (3191, 1969), (3192, 1971), (3815, 0)],
  [(3195, 1921), (3197, 1943), (3198, 1945), (3201, 1957), (3202, 1959), (3203, 1961), (3204, 1963), (3205, 1965), (3206, 1967), (3207, 1969), (3208, 1971), (3816, 0)],
  [(3987, 1916), (3146, 1903), (3246, 1921), (3248, 1943), (3249, 1945), (3252, 1957), (3253, 1959), (3254, 1961), (3255, 1963), (3256, 1965), (3257, 1967), (3258, 1969), (3259, 1971), (3260, 1973), (3719, 0)],
  [(3988, 1909), (3989, 1911), (3990, 0)],
  [(3160, 1921), (3165, 1943), (3166, 1945), (3169, 1957), (3170, 1959), (3171, 1961), (3172, 1963), (3173, 1965), (3174, 1967), (3175, 1969), (3176, 1971), (3814, 0)],
  [(3991, 1914), (3227, 1921), (3232, 1943), (3233, 1945), (3236, 1957), (3237, 1959), (3238, 1961), (3239, 1963), (3240, 1965), (3241, 1967), (3242, 1969), (3243, 1971), (3818, 0)],
  [(3992, 1907), (3993, 0)],
  [(3147, 1903), (3159, 1907), (3226, 1915), (3262, 1921), (3264, 1943), (3265, 1945), (3268, 1957), (3269, 1959), (3270, 1961), (3271, 1963), (3272, 1965), (3273, 1967), (3274, 1969), (3275, 1971), (3276, 1973), (3719, 0)]
]

def hintsAtPart12 : Array (List (ℕ × ℕ)) := #[
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3974, 1798), (3773, 732), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2796, 1773), (2803, 1775), (2813, 1777), (2826, 1779), (2836, 1781), (2846, 1783), (2856, 1785), (2866, 1787), (2875, 1791), (2881, 1793), (2889, 1801), (2890, 1803), (2891, 1805), (2892, 1807), (2893, 1809), (2894, 1811), (2895, 1813), (2896, 1815), (2897, 1817), (2899, 1821), (2900, 1823), (923, 707), (925, 709), (997, 721), (1009, 723), (1021, 725), (1033, 727), (1045, 729), (1070, 735), (1080, 755), (3786, 1899), (3976, 1889), (3812, 1876), (3975, 1955), (2956, 1829), (2972, 1845), (3096, 1865), (3107, 1867), (3108, 1869), (3110, 1871), (3122, 1879), (3123, 1881), (3124, 1883), (3125, 1885), (3126, 1887), (3128, 1891), (3129, 1893), (3130, 1895), (3131, 1897), (3813, 1975), (3978, 1923), (3995, 1919), (3994, 1948), (3426, 1957), (3427, 1959), (3428, 1961), (3429, 1963), (3430, 1965), (3431, 1967), (3432, 1969), (3433, 1971), (3825, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (2665, 1755), (2684, 1757), (2704, 1759), (2723, 1761), (2741, 1763), (2758, 1765), (2775, 1767), (2879, 1791), (2887, 1793), (2898, 1799), (2904, 1801), (2909, 1803), (2917, 1805), (2922, 1807), (2926, 1809), (2931, 1811), (2933, 1813), (2936, 1815), (2942, 1823), (3773, 732), (923, 707), (925, 709), (997, 721), (1009, 723), (1021, 725), (1080, 755), (3678, 0)],
  [(3158, 1903), (3167, 1907), (3183, 1909), (3199, 1911), (3234, 1915), (3250, 1917), (3266, 1919), (3288, 1921), (3402, 1943), (3414, 1945), (3426, 1957), (3427, 1959), (3428, 1961), (3429, 1963), (3430, 1965), (3431, 1967), (3432, 1969), (3433, 1971), (3434, 1973), (3718, 0)],
  [(3931, 731), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3218, 1913), (3254, 1917), (3322, 1927), (3406, 1943), (3417, 1945), (3462, 1973), (3722, 0)],
  [(3931, 731), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3219, 1913), (3255, 1917), (3323, 1927), (3407, 1943), (3418, 1945), (3467, 1973), (3722, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (2956, 1829), (2972, 1845), (2985, 1847), (3001, 1849), (3030, 1853), (3041, 1855), (3052, 1857), (3063, 1859), (3074, 1861), (3085, 1863), (3096, 1865), (3110, 1871), (3125, 1885), (3126, 1887), (3978, 1923), (3772, 747), (3776, 1823), (3995, 1919), (3998, 1949), (3992, 1907), (3988, 1909), (3989, 1911), (3999, 1961), (4000, 1963), (3825, 1964), (3220, 1913), (3256, 1917), (3324, 1927), (3408, 1943), (3419, 1945), (3471, 1973), (3722, 0)],
  [(3931, 731), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3221, 1913), (3257, 1917), (3325, 1927), (3409, 1943), (3420, 1945), (3459, 1961), (3464, 1963), (3474, 1973), (3723, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (2956, 1829), (2972, 1845), (2985, 1847), (3001, 1849), (3030, 1853), (3041, 1855), (3052, 1857), (3063, 1859), (3074, 1861), (3085, 1863), (3096, 1865), (3110, 1871), (3128, 1891), (3129, 1893), (3130, 1895), (3131, 1897), (3978, 1923), (3776, 1823), (3995, 1919), (3998, 1949), (3992, 1907), (3988, 1909), (3989, 1911), (4002, 1967), (4001, 1968), (3222, 1913), (3258, 1917), (3326, 1927), (3410, 1943), (3421, 1945), (3460, 1961), (3465, 1963), (3469, 1965), (3721, 0)],
  [(3931, 731), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3216, 1913), (3252, 1917), (3320, 1927), (3404, 1943), (3415, 1945), (3445, 1963), (3446, 1965), (3447, 1967), (3448, 1969), (3450, 1973), (3724, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (2956, 1829), (2972, 1845), (2985, 1847), (3001, 1849), (3030, 1853), (3041, 1855), (3052, 1857), (3063, 1859), (3074, 1861), (3085, 1863), (3096, 1865), (3110, 1871), (3123, 1881), (3124, 1883), (3125, 1885), (3978, 1923), (3776, 1823), (3995, 1919), (3998, 1949), (3992, 1907), (3988, 1909), (3989, 1911), (4004, 1957), (4003, 1958), (3217, 1913), (3253, 1917), (3321, 1927), (3405, 1943), (3416, 1945), (3452, 1963), (3453, 1965), (3454, 1967), (3455, 1969), (3457, 1973), (3724, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (2956, 1829), (2972, 1845), (2985, 1847), (3001, 1849), (3030, 1853), (3041, 1855), (3052, 1857), (3063, 1859), (3074, 1861), (3085, 1863), (3096, 1865), (3110, 1871), (3129, 1893), (3130, 1895), (3131, 1897), (3978, 1923), (4005, 1970), (3776, 1823), (3995, 1919), (3998, 1949), (3176, 1907), (3192, 1909), (3208, 1911), (3223, 1913), (3259, 1917), (3327, 1927), (3411, 1943), (3422, 1945), (3449, 1957), (3456, 1959), (3461, 1961), (3466, 1963), (3470, 1965), (3473, 1967), (3721, 0)],
  [(3978, 1923), (4006, 1914), (3995, 1919), (3227, 1921), (3232, 1943), (3233, 1945), (3236, 1957), (3237, 1959), (3238, 1961), (3239, 1963), (3240, 1965), (3241, 1967), (3242, 1969), (3243, 1971), (3818, 0)],
  [(3931, 731), (3950, 1981), (3530, 2021), (3549, 2027), (3562, 2047), (3563, 2049), (3740, 0)],
  [(3931, 731), (3950, 1981), (3531, 2021), (3550, 2027), (3568, 2047), (3569, 2049), (3740, 0)],
  [(3931, 731), (3950, 1981), (3168, 1907), (3184, 1909), (3200, 1911), (3215, 1913), (3235, 1915), (3251, 1917), (3267, 1919), (3289, 1921), (3294, 1923), (3307, 1925), (3319, 1927), (3331, 1929), (3343, 1931), (3355, 1933), (3367, 1935), (3379, 1937), (3391, 1939), (3401, 1941), (3403, 1943), (3425, 1949), (3436, 1959), (3437, 1961), (3438, 1963), (3442, 1971), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2796, 1773), (2803, 1775), (2813, 1777), (2826, 1779), (2836, 1781), (2846, 1783), (2856, 1785), (2866, 1787), (2874, 1789), (2875, 1791), (2889, 1801), (2892, 1807), (2893, 1809), (2894, 1811), (3772, 747), (3826, 2051), (4008, 2035), (4009, 2037), (3830, 2038), (3532, 2021), (3551, 2027), (3573, 2047), (3574, 2049), (3737, 0)],
  [(3931, 731), (3950, 1981), (3533, 2021), (3552, 2027), (3559, 2035), (3565, 2037), (3577, 2047), (3578, 2049), (3739, 0)],
  [(3931, 731), (3950, 1981), (3168, 1907), (3184, 1909), (3200, 1911), (3215, 1913), (3235, 1915), (3251, 1917), (3267, 1919), (3289, 1921), (3294, 1923), (3307, 1925), (3319, 1927), (3331, 1929), (3343, 1931), (3355, 1933), (3367, 1935), (3379, 1937), (3391, 1939), (3401, 1941), (3403, 1943), (3425, 1949), (3438, 1963), (3439, 1965), (3440, 1967), (3441, 1969), (3442, 1971), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2796, 1773), (2803, 1775), (2813, 1777), (2826, 1779), (2836, 1781), (2846, 1783), (2856, 1785), (2866, 1787), (2874, 1789), (2875, 1791), (2889, 1801), (2894, 1811), (2895, 1813), (2896, 1815), (2897, 1817), (3772, 747), (3826, 2051), (4011, 2041), (4010, 2042), (3534, 2021), (3553, 2027), (3560, 2035), (3566, 2037), (3571, 2039), (3580, 2049), (3738, 0)],
  [(3931, 731), (3950, 1981), (3168, 1907), (3184, 1909), (3200, 1911), (3215, 1913), (3235, 1915), (3251, 1917), (3267, 1919), (3289, 1921), (3294, 1923), (3307, 1925), (3319, 1927), (3331, 1929), (3343, 1931), (3355, 1933), (3367, 1935), (3379, 1937), (3391, 1939), (3401, 1941), (3403, 1943), (3425, 1949), (3440, 1967), (3441, 1969), (3442, 1971), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2796, 1773), (2803, 1775), (2813, 1777), (2826, 1779), (2836, 1781), (2846, 1783), (2856, 1785), (2866, 1787), (2874, 1789), (2875, 1791), (2889, 1801), (2896, 1815), (2897, 1817), (4012, 2044), (3772, 747), (3535, 2021), (3554, 2027), (3561, 2035), (3567, 2037), (3572, 2039), (3576, 2041), (3582, 2049), (3583, 2051), (3738, 0)],
  [(3846, 143), (3847, 145), (3848, 147), (3850, 149), (3845, 0)],
  [(3601, 2819), (3633, 2833), (3646, 2835), (3657, 2847), (3659, 2849), (3661, 2851), (3696, 0)]
]

def hintsAtPart13 : Array (List (ℕ × ℕ)) := #[
  [(3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1473, 839), (1489, 843), (1497, 845), (1501, 847), (1505, 849), (1509, 851), (1512, 853), (1517, 855), (1519, 857), (1531, 867), (1532, 869), (1533, 871), (1534, 873), (1535, 875), (3854, 2843), (3731, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4015, 2867), (2628, 1735), (2629, 1737), (2630, 1739), (4014, 2833), (3887, 805), (3855, 2847), (3856, 2849), (3858, 2834), (3852, 2839), (3900, 868), (3594, 2819), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (3634, 2837), (3638, 2845), (3642, 2853), (3643, 2855), (3893, 784), (1476, 839), (1522, 857), (1553, 871), (1554, 873), (1555, 875), (1556, 877), (3882, 769), (3884, 777), (3885, 779), (1123, 767), (1164, 771), (1189, 773), (1212, 775), (1280, 789), (1281, 791), (1282, 793), (3712, 0)],
  [(3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (3931, 731), (4015, 2867), (2575, 1699), (2582, 1701), (2589, 1703), (2596, 1705), (2603, 1707), (2610, 1709), (2619, 1719), (2628, 1735), (2629, 1737), (2630, 1739), (4014, 2833), (3887, 805), (3855, 2847), (3856, 2849), (3858, 2834), (3852, 2839), (3853, 2841), (3854, 2843), (3594, 2819), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (3634, 2837), (3638, 2845), (3893, 784), (3882, 769), (3884, 777), (3885, 779), (3917, 912), (1164, 771), (1189, 773), (1212, 775), (1279, 787), (1280, 789), (1286, 801), (1287, 803), (1577, 935), (1578, 953), (1579, 955), (1580, 957), (1582, 961), (1583, 963), (1584, 965), (1585, 967), (1586, 969), (1587, 971), (1588, 973), (1589, 975), (1590, 977), (1591, 979), (1592, 981), (1593, 983), (1594, 985), (4016, 863), (4017, 878), (1481, 839), (1494, 843), (1527, 857), (1545, 865), (1551, 867), (1557, 869), (1559, 871), (1563, 873), (1567, 875), (3713, 0)],
  [(2560, 1681), (2562, 1683), (2564, 1685), (2568, 1689), (2574, 1697), (2575, 1699), (2582, 1701), (2589, 1703), (2596, 1705), (2603, 1707), (2610, 1709), (2627, 1723), (4017, 878), (1486, 841), (1494, 843), (1499, 845), (1503, 847), (1507, 849), (1514, 853), (1545, 865), (1551, 867), (1557, 869), (1559, 871), (1563, 873), (1572, 883), (1573, 887), (3725, 0)],
  [(3757, 1367), (3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1779, 991), (1791, 995), (1801, 997), (1806, 999), (1813, 1001), (1820, 1003), (1829, 1005), (1836, 1007), (1843, 1009), (1853, 1013), (1862, 1019), (1868, 1025), (1872, 1027), (1658, 935), (1668, 953), (1669, 955), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (3744, 1294), (2442, 1297), (2446, 1337), (3691, 0)],
  [(17, 5), (42, 9), (67, 11), (84, 13), (101, 15), (118, 17), (136, 19), (143, 21), (150, 23), (162, 25), (231, 47), (240, 49), (246, 53), (252, 55), (258, 57), (264, 59), (270, 61), (3688, 0)],
  [(38, 67), (39, 69), (40, 71), (3689, 0)],
  [(4022, 9), (3687, 10), (63, 67), (64, 69), (65, 71), (3689, 0)],
  [(18, 9), (43, 11), (101, 75), (2447, 1297), (2472, 1337), (2473, 1339), (2474, 1341), (2475, 1343), (2476, 1359), (2477, 1361), (2478, 1363), (3687, 0)],
  [(19, 9), (44, 11), (118, 75), (2447, 1297), (2472, 1337), (2473, 1339), (2474, 1341), (2475, 1343), (2476, 1359), (2477, 1361), (2478, 1363), (3687, 0)],
  [(4023, 18), (20, 9), (45, 11), (3687, 0)],
  [(2447, 1297), (2472, 1337), (2473, 1339), (2474, 1341), (2475, 1343), (2476, 1359), (2477, 1361), (2478, 1363), (4021, 75), (4024, 15), (4025, 17), (4026, 0)],
  [(2, 5), (23, 9), (48, 11), (70, 13), (87, 15), (104, 17), (121, 19), (153, 51), (3684, 0)],
  [(14, 5), (36, 9), (61, 11), (81, 13), (98, 15), (115, 17), (133, 19), (140, 21), (147, 23), (159, 25), (228, 47), (237, 49), (3688, 0)],
  [(15, 5), (37, 9), (62, 11), (82, 13), (99, 15), (116, 17), (134, 19), (141, 21), (148, 23), (160, 25), (229, 47), (238, 49), (3688, 0)],
  [(16, 5), (41, 9), (66, 11), (83, 13), (100, 15), (117, 17), (135, 19), (142, 21), (149, 23), (161, 25), (230, 47), (239, 49), (3688, 0)],
  [(0, 5), (21, 9), (46, 11), (68, 13), (85, 15), (102, 17), (119, 19), (137, 47), (139, 51), (140, 63), (141, 65), (3684, 0)],
  [(1, 5), (22, 9), (47, 11), (69, 13), (86, 15), (103, 17), (120, 19), (144, 47), (146, 51), (147, 63), (148, 65), (3684, 0)],
  [(3757, 1367), (2454, 1297), (2486, 1303), (2519, 1337), (3691, 0)],
  [(3757, 1367), (2455, 1297), (2487, 1303), (2520, 1337), (3691, 0)]
]

def hintsAtPart14 : Array (List (ℕ × ℕ)) := #[
  [(3757, 1367), (2456, 1297), (2488, 1303), (2521, 1337), (3691, 0)],
  [(3757, 1367), (4020, 1322), (2457, 1297), (2522, 1337), (3691, 0)],
  [(4034, 1313), (4035, 1317), (4036, 1321), (4037, 0)],
  [(4038, 1306), (2451, 1297), (2495, 1337), (2496, 1339), (2497, 1341), (2498, 1343), (2499, 1359), (2500, 1361), (2501, 1363), (3685, 0)],
  [(2452, 1297), (2505, 1337), (2506, 1339), (2507, 1341), (2508, 1343), (2509, 1359), (2510, 1361), (2511, 1363), (3686, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3948, 2817), (3952, 2859), (2443, 1295), (2448, 1297), (2463, 1299), (2483, 1337), (2484, 1339), (3716, 0)],
  [(3756, 1747), (3757, 1367), (2459, 1297), (2469, 1299), (2480, 1301), (2490, 1305), (2502, 1309), (2513, 1311), (2523, 1339), (2524, 1343), (3945, 1709), (3698, 0)],
  [(3756, 1747), (3757, 1367), (2461, 1297), (2471, 1299), (2482, 1301), (2492, 1305), (2504, 1309), (2515, 1311), (2529, 1339), (2530, 1343), (3945, 1709), (3698, 0)],
  [(3756, 1747), (3757, 1367), (3945, 1709), (4042, 1331), (4043, 1335), (3698, 1342), (2498, 1307), (2527, 1333), (2533, 1337), (3663, 0)],
  [(3757, 1367), (4042, 1331), (4043, 1335), (4044, 1338), (2489, 1303), (2496, 1307), (2526, 1333), (2532, 1337), (3691, 0)],
  [(1783, 993), (1803, 1021), (1804, 1023), (1805, 1029), (1807, 1033), (1808, 1035), (3665, 0)],
  [(1784, 993), (1810, 1021), (1811, 1023), (1812, 1029), (1814, 1033), (1815, 1035), (3665, 0)],
  [(3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4046, 999), (4047, 1001), (3744, 1002), (1785, 993), (1817, 1021), (1818, 1023), (1819, 1029), (1821, 1033), (1822, 1035), (3665, 0)],
  [(3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1798, 1021), (1799, 1023), (1800, 1029), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (3853, 2841), (3854, 2843), (3741, 0)],
  [(3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1826, 1021), (1827, 1023), (1828, 1029), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (3853, 2841), (3854, 2843), (3741, 0)],
  [(3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1668, 953), (1669, 955), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (3853, 2841), (3854, 2843), (3882, 769), (3884, 777), (3885, 779), (4049, 997), (4050, 1005), (4048, 1006), (1833, 1021), (1834, 1023), (1835, 1029), (3741, 0)],
  [(3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4015, 2867), (1869, 1033), (1870, 1043), (3748, 0)],
  [(3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4015, 2867), (1873, 1033), (1874, 1043), (3748, 0)],
  [(3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4015, 2867), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1667, 951), (1668, 953), (1672, 961), (1673, 963), (1674, 965), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (3853, 2841), (3854, 2843), (3882, 769), (3884, 777), (3885, 779), (4052, 1025), (4053, 1027), (4051, 994), (1792, 1033), (1793, 1043), (3748, 0)],
  [(4054, 990), (1768, 993), (1769, 995), (1770, 997), (1771, 1005), (1772, 1007), (1774, 1021), (1775, 1023), (1776, 1025), (1777, 1027), (1778, 1029), (1780, 1033), (1781, 1035), (3665, 0)]
]

def hintsAtPart15 : Array (List (ℕ × ℕ)) := #[
  [(3758, 1291), (3759, 1139), (3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4015, 2867), (1658, 935), (1667, 951), (1668, 953), (1672, 961), (1673, 963), (1674, 965), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (3853, 2841), (4055, 1018), (1773, 991), (1790, 995), (1797, 997), (1802, 999), (1809, 1001), (1816, 1003), (1825, 1005), (1832, 1007), (1857, 1021), (1863, 1033), (1864, 1043), (3750, 0)],
  [(1838, 1021), (3918, 0)],
  [(1787, 993), (1789, 995), (1796, 997), (1824, 1005), (1831, 1007), (1847, 1019), (1848, 1021), (1849, 1023), (1850, 1025), (1851, 1027), (1852, 1029), (1854, 1033), (1855, 1035), (3665, 0)],
  [(4057, 1009), (4058, 1013), (4042, 1331), (4045, 1296), (2442, 1295), (2449, 1303), (2451, 1307), (2454, 1313), (2455, 1317), (2456, 1321), (2457, 1323), (4056, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3948, 2817), (3952, 2859), (2445, 1295), (2453, 1297), (2514, 1333), (2516, 1337), (2517, 1339), (3716, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3948, 2817), (3952, 2859), (2444, 1295), (2450, 1297), (2465, 1299), (2491, 1333), (2493, 1337), (2494, 1339), (3716, 0)],
  [(2481, 1333), (4041, 0)],
  [(3759, 1139), (3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4015, 2867), (1773, 991), (1790, 995), (1797, 997), (1802, 999), (1809, 1001), (1816, 1003), (1825, 1005), (1832, 1007), (1858, 1023), (1859, 1025), (1860, 1027), (1973, 1087), (1977, 1091), (1980, 1097), (2001, 1107), (2002, 1109), (2007, 1119), (1658, 935), (1663, 943), (1664, 945), (1668, 953), (1669, 955), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (3855, 2847), (3858, 2834), (3853, 2841), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (3634, 2837), (3742, 0)],
  [(4057, 1009), (4058, 1013), (1621, 919), (1664, 945), (1665, 947), (1666, 949), (4042, 1331), (4043, 1335), (4040, 1309), (4060, 1311), (4045, 1296), (2442, 1295), (2449, 1303), (2451, 1307), (2454, 1313), (2455, 1317), (2456, 1321), (2457, 1323), (4055, 0)],
  [(2460, 1297), (2470, 1299), (2503, 1309), (2514, 1311), (4045, 0)],
  [(4015, 2867), (3940, 1699), (3941, 1701), (3942, 1703), (3943, 1705), (3944, 1707), (3945, 1709), (1664, 945), (1665, 947), (3696, 2834), (3853, 2841), (3854, 2843), (3953, 1726), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (3634, 2837), (3638, 2845), (3890, 795), (3891, 784), (2560, 1681), (2564, 1685), (2568, 1689), (2570, 1691), (2573, 1695), (2574, 1697), (2617, 1711), (2627, 1723), (2628, 1735), (2629, 1737), (2630, 1739), (1123, 767), (1164, 771), (1284, 797), (1285, 799), (4042, 1331), (4043, 1335), (4065, 1333), (3886, 862), (4060, 1311), (4040, 1309), (1538, 881), (1539, 891), (4045, 1296), (4064, 1030), (2449, 1303), (4039, 0)],
  [(3756, 1747), (2559, 1681), (2619, 1727), (2620, 1729), (2621, 1731), (2622, 1733), (2623, 1735), (2624, 1737), (2625, 1739), (3697, 0)],
  [(3931, 731), (916, 705), (1033, 733), (1034, 735), (1035, 737), (1037, 741), (1038, 743), (1039, 745), (1040, 747), (1041, 749), (1042, 751), (1043, 753), (3670, 0)],
  [(2550, 1679), (4067, 0)],
  [(4069, 1719), (3949, 0)],
  [(3931, 731), (914, 705), (1009, 733), (1010, 735), (1011, 737), (1013, 741), (1014, 743), (1015, 745), (1016, 747), (1017, 749), (1018, 751), (1019, 753), (3670, 0)],
  [(3931, 731), (915, 705), (1021, 733), (1022, 735), (1023, 737), (1025, 741), (1026, 743), (1027, 745), (1028, 747), (1029, 749), (1030, 751), (1031, 753), (3670, 0)],
  [(3931, 731), (913, 705), (997, 733), (998, 735), (999, 737), (1001, 741), (1002, 743), (1003, 745), (1004, 747), (1005, 749), (1006, 751), (1007, 753), (3670, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (932, 709), (1004, 721), (1016, 723), (1028, 725), (1040, 727), (1052, 729), (1076, 733), (1095, 757), (1096, 759), (3662, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (926, 709), (998, 721), (1010, 723), (1022, 725), (1034, 727), (1083, 757), (1084, 759), (3662, 0)]
]

def hintsAtPart16 : Array (List (ℕ × ℕ)) := #[
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (927, 709), (999, 721), (1011, 723), (1035, 727), (1047, 729), (1071, 733), (1085, 757), (1086, 759), (3662, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (907, 709), (913, 721), (914, 723), (916, 727), (917, 729), (919, 733), (920, 757), (921, 759), (3662, 0)],
  [(1046, 729), (4075, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (929, 709), (1001, 721), (1013, 723), (1037, 727), (1049, 729), (1073, 733), (1089, 757), (1090, 759), (3662, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (930, 709), (1002, 721), (1014, 723), (1038, 727), (1050, 729), (1074, 733), (1091, 757), (1092, 759), (3662, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (931, 709), (1003, 721), (1015, 723), (1039, 727), (1051, 729), (1075, 733), (1093, 757), (1094, 759), (3662, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (933, 709), (1005, 721), (1017, 723), (1041, 727), (1053, 729), (1077, 733), (1097, 757), (1098, 759), (3662, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (934, 709), (1006, 721), (1018, 723), (1042, 727), (1054, 729), (1078, 733), (1099, 757), (1100, 759), (3662, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (935, 709), (1007, 721), (1019, 723), (1043, 727), (1055, 729), (1079, 733), (1101, 757), (1102, 759), (3662, 0)],
  [(3931, 731), (4074, 747), (4072, 725), (4078, 735), (4076, 737), (4077, 705), (4079, 741), (4080, 743), (4081, 745), (4082, 749), (4083, 751), (4084, 753), (3670, 0)],
  [(3759, 1139), (3760, 987), (3762, 835), (3846, 143), (3847, 145), (3848, 147), (3850, 149), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4015, 2867), (4069, 1719), (4070, 1675), (1773, 991), (1790, 995), (1797, 997), (1802, 999), (1809, 1001), (1816, 1003), (1825, 1005), (1832, 1007), (1837, 1009), (1847, 1013), (1858, 1023), (1859, 1025), (1860, 1027), (1658, 935), (1663, 943), (1664, 945), (1668, 953), (1669, 955), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4071, 723), (4072, 725), (4073, 721), (4085, 732), (4076, 737), (4077, 705), (4079, 741), (4080, 743), (4081, 745), (4082, 749), (4083, 751), (4084, 753), (923, 707), (925, 709), (1045, 729), (1070, 735), (1080, 755), (1081, 757), (1082, 759), (3776, 1823), (3787, 1803), (3997, 1819), (3974, 1798), (3996, 1977), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2796, 1773), (2803, 1775), (2813, 1777), (2826, 1779), (2836, 1781), (2846, 1783), (2856, 1785), (2866, 1787), (2875, 1791), (2881, 1793), (2889, 1801), (2891, 1805), (2892, 1807), (2893, 1809), (2894, 1811), (2895, 1813), (2896, 1815), (2897, 1817), (2899, 1821), (3976, 1889), (3951, 2023), (3953, 1726), (3786, 1899), (2551, 1679), (2572, 1693), (2573, 1695), (2574, 1697), (2575, 1699), (2582, 1701), (2589, 1703), (2596, 1705), (2603, 1707), (2610, 1709), (2628, 1735), (2629, 1737), (2630, 1739), (3845, 2833), (3812, 1876), (3887, 805), (2956, 1829), (3108, 1869), (3110, 1871), (3122, 1879), (3123, 1881), (3124, 1883), (3125, 1885), (3126, 1887), (3128, 1891), (3129, 1893), (3130, 1895), (3131, 1897), (3813, 1975), (4007, 1954), (4013, 2032), (3855, 2847), (3856, 2849), (3857, 2851), (3853, 2841), (3858, 2834), (4019, 862), (3594, 2819), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (3634, 2837), (3893, 784), (1473, 839), (1489, 843), (1497, 845), (1501, 847), (1505, 849), (1509, 851), (1512, 853), (1517, 855), (1519, 857), (1530, 865), (1533, 871), (1534, 873), (1535, 875), (1279, 787), (1281, 791), (1282, 793), (1286, 801), (1287, 803), (3742, 1118), (4063, 1099), (1887, 1065), (1918, 1071), (1924, 1073), (1930, 1075), (1936, 1077), (1942, 1079), (1948, 1081), (1954, 1083), (2025, 1101), (2043, 1103), (3743, 0)],
  [(2060, 1145), (2067, 1175), (2068, 1177), (2069, 1179), (2070, 1181), (2071, 1187), (3666, 0)],
  [(2073, 1145), (2148, 1175), (2149, 1177), (2150, 1179), (2151, 1181), (2152, 1187), (3666, 0)],
  [(2074, 1145), (2153, 1175), (2154, 1177), (2155, 1179), (2156, 1181), (2157, 1187), (3666, 0)],
  [(3846, 143), (3847, 145), (3848, 147), (3850, 149), (3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4015, 2867), (4069, 1719), (4070, 1675), (1980, 1099), (1981, 1101), (1982, 1103), (1621, 919), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1663, 943), (1664, 945), (1665, 947), (1666, 949), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4068, 727), (4071, 723), (4072, 725), (4073, 721), (4085, 732), (4076, 737), (4077, 705), (4079, 741), (4080, 743), (4081, 745), (4082, 749), (4083, 751), (4084, 753), (923, 707), (925, 709), (1045, 729), (1070, 735), (1080, 755), (1081, 757), (1082, 759), (3776, 1823), (3787, 1803), (3997, 1819), (3974, 1798), (3996, 1977), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2796, 1773), (2803, 1775), (2813, 1777), (2826, 1779), (2836, 1781), (2846, 1783), (2856, 1785), (2866, 1787), (2875, 1791), (2881, 1793), (2889, 1801), (2891, 1805), (2892, 1807), (2893, 1809), (2894, 1811), (2895, 1813), (2896, 1815), (2897, 1817), (2899, 1821), (3976, 1889), (3951, 2023), (3953, 1726), (3786, 1899), (2551, 1679), (2560, 1681), (2564, 1685), (2568, 1689), (2570, 1691), (2572, 1693), (2573, 1695), (2574, 1697), (2575, 1699), (2582, 1701), (2589, 1703), (2596, 1705), (2603, 1707), (2610, 1709), (2627, 1723), (2628, 1735), (2629, 1737), (2630, 1739), (3831, 1215), (3845, 2833), (3812, 1876), (4042, 1331), (4043, 1335), (3887, 805), (4087, 1143), (4088, 1161), (4089, 1165), (2956, 1829), (3108, 1869), (3110, 1871), (3122, 1879), (3123, 1881), (3124, 1883), (3125, 1885), (3126, 1887), (3128, 1891), (3129, 1893), (3130, 1895), (3131, 1897), (3813, 1975), (4007, 1954), (4013, 2032), (3507, 1983), (3508, 1985), (3509, 1987), (3510, 1989), (3511, 1991), (3512, 1993), (3513, 1995), (3517, 1997), (3522, 2001), (3524, 2005), (3525, 2007), (3526, 2009), (3528, 2019), (3529, 2021), (3855, 2847), (3856, 2849), (3857, 2851), (3858, 2834), (4019, 862), (3594, 2819), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (3634, 2837), (3638, 2845), (3642, 2853), (3643, 2855), (3644, 2857), (3890, 795), (3893, 784), (1473, 839), (1489, 843), (1497, 845), (1501, 847), (1505, 849), (1509, 851), (1512, 853), (1517, 855), (1519, 857), (1530, 865), (1531, 867), (1532, 869), (1533, 871), (1534, 873), (1535, 875), (1536, 877), (1537, 879), (1538, 881), (1539, 891), (3882, 769), (3884, 777), (3885, 779), (4060, 1311), (4061, 1305), (4062, 1301), (1123, 767), (1164, 771), (1189, 773), (1212, 775), (1279, 787), (1281, 791), (1282, 793), (1284, 797), (1285, 799), (1286, 801), (1287, 803), (3889, 1063), (4065, 1333), (4066, 1018), (4040, 1309), (1862, 1031), (4059, 1168), (2075, 1145), (2158, 1175), (2159, 1177), (2160, 1179), (2161, 1181), (2162, 1187), (3666, 0)],
  [(4069, 1719), (2076, 1145), (2166, 1175), (2170, 1177), (2174, 1179), (2178, 1181), (2182, 1187), (2183, 1189), (2184, 1191), (2551, 1679), (2560, 1681), (2562, 1683), (2564, 1685), (2566, 1687), (2568, 1689), (2570, 1691), (2596, 1705), (2603, 1707), (2610, 1709), (2617, 1711), (2618, 1713), (2626, 1721), (2627, 1723), (3754, 0)],
  [(4069, 1719), (2077, 1145), (2167, 1175), (2171, 1177), (2175, 1179), (2179, 1181), (2185, 1187), (2186, 1189), (2187, 1191), (2551, 1679), (2560, 1681), (2562, 1683), (2564, 1685), (2566, 1687), (2568, 1689), (2570, 1691), (2596, 1705), (2603, 1707), (2610, 1709), (2617, 1711), (2618, 1713), (2626, 1721), (2627, 1723), (3754, 0)],
  [(2078, 1145), (2168, 1175), (2172, 1177), (2176, 1179), (2180, 1181), (2188, 1187), (3666, 0)],
  [(2192, 1217), (2210, 1223), (2228, 1225), (2248, 1227), (2268, 1229), (2288, 1231), (2308, 1233), (2328, 1235), (2351, 1259), (2352, 1261), (3751, 0)],
  [(2193, 1217), (2211, 1223), (2229, 1225), (2249, 1227), (2269, 1229), (2289, 1231), (2309, 1233), (2329, 1235), (2356, 1259), (2357, 1261), (3751, 0)]
]

def hintsAtPart17 : Array (List (ℕ × ℕ)) := #[
  [(4090, 1246), (2194, 1217), (2212, 1223), (2230, 1225), (2250, 1227), (2270, 1229), (2290, 1231), (2310, 1233), (2330, 1235), (2361, 1259), (2362, 1261), (3751, 0)],
  [(4015, 2867), (4069, 1719), (4094, 1239), (4095, 1243), (4072, 725), (4085, 732), (4076, 737), (4077, 705), (4079, 741), (4080, 743), (4081, 745), (4082, 749), (4083, 751), (4084, 753), (1081, 757), (1082, 759), (3997, 1819), (3996, 1977), (3953, 1726), (3831, 1215), (4091, 1183), (4092, 1185), (4093, 1195), (4096, 0)],
  [(3758, 1291), (3759, 1139), (3760, 987), (3762, 835), (3846, 143), (3847, 145), (3848, 147), (3850, 149), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4015, 2867), (4069, 1719), (4070, 1675), (2231, 1225), (2251, 1227), (2271, 1229), (2291, 1231), (2311, 1233), (2331, 1235), (2348, 1239), (2353, 1243), (2358, 1247), (2363, 1261), (2368, 1271), (1920, 1073), (1926, 1075), (1932, 1077), (1938, 1079), (1944, 1081), (1950, 1083), (1989, 1119), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1663, 943), (1665, 947), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4068, 727), (4071, 723), (4072, 725), (4073, 721), (4085, 732), (4076, 737), (4077, 705), (4079, 741), (4080, 743), (4081, 745), (4082, 749), (4083, 751), (4084, 753), (923, 707), (925, 709), (1045, 729), (1070, 735), (1080, 755), (1081, 757), (1082, 759), (3776, 1823), (3787, 1803), (3997, 1819), (3974, 1798), (3996, 1977), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2796, 1773), (2803, 1775), (2813, 1777), (2826, 1779), (2836, 1781), (2846, 1783), (2856, 1785), (2866, 1787), (2875, 1791), (2881, 1793), (2889, 1801), (2891, 1805), (2892, 1807), (2893, 1809), (2894, 1811), (2895, 1813), (2896, 1815), (2897, 1817), (2899, 1821), (3976, 1889), (3951, 2023), (3953, 1726), (3786, 1899), (2551, 1679), (2560, 1681), (2564, 1685), (2568, 1689), (2570, 1691), (2572, 1693), (2573, 1695), (2574, 1697), (2575, 1699), (2582, 1701), (2589, 1703), (2596, 1705), (2603, 1707), (2610, 1709), (2627, 1723), (2628, 1735), (2629, 1737), (2630, 1739), (3831, 1215), (3845, 2833), (3812, 1876), (4042, 1331), (4043, 1335), (3887, 805), (3666, 1174), (4087, 1143), (4088, 1161), (4089, 1165), (2956, 1829), (3108, 1869), (3110, 1871), (3122, 1879), (3123, 1881), (3124, 1883), (3125, 1885), (3126, 1887), (3128, 1891), (3129, 1893), (3130, 1895), (3131, 1897), (3813, 1975), (2158, 1169), (4007, 1954), (4013, 2032), (3517, 1997), (3522, 2001), (3524, 2005), (3525, 2007), (3528, 2019), (3529, 2021), (3855, 2847), (3856, 2849), (3857, 2851), (3853, 2841), (3858, 2834), (4019, 862), (3594, 2819), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (3634, 2837), (3638, 2845), (3642, 2853), (3643, 2855), (3644, 2857), (3890, 795), (3893, 784), (1473, 839), (1489, 843), (1497, 845), (1501, 847), (1505, 849), (1509, 851), (1512, 853), (1517, 855), (1519, 857), (1530, 865), (1531, 867), (1532, 869), (1533, 871), (1534, 873), (1535, 875), (1536, 877), (1537, 879), (3882, 769), (3884, 777), (3885, 779), (4060, 1311), (4061, 1305), (4062, 1301), (1164, 771), (1189, 773), (1212, 775), (1279, 787), (1281, 791), (1282, 793), (1286, 801), (1287, 803), (3889, 1063), (4065, 1333), (4066, 1018), (4040, 1309), (1773, 991), (1790, 995), (1837, 1009), (1847, 1013), (1857, 1021), (1859, 1025), (1860, 1027), (1861, 1029), (1862, 1031), (4045, 1296), (2442, 1295), (2454, 1313), (2455, 1317), (2456, 1321), (2458, 1325), (3753, 0)],
  [(3759, 1139), (3760, 987), (3762, 835), (3846, 143), (3847, 145), (3848, 147), (3850, 149), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4015, 2867), (4069, 1719), (4070, 1675), (2068, 1143), (2149, 1161), (2154, 1165), (2159, 1169), (2163, 1175), (2170, 1183), (2171, 1185), (2172, 1195), (1981, 1101), (1982, 1103), (1773, 991), (1790, 995), (1797, 997), (1802, 999), (1809, 1001), (1816, 1003), (1825, 1005), (1832, 1007), (1837, 1009), (1847, 1013), (1857, 1021), (1858, 1023), (1862, 1031), (1863, 1033), (1864, 1043), (1658, 935), (1663, 943), (1666, 949), (1667, 951), (1668, 953), (1672, 961), (1673, 963), (1674, 965), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4071, 723), (4072, 725), (4073, 721), (4085, 732), (4076, 737), (4077, 705), (4079, 741), (4080, 743), (4081, 745), (4082, 749), (4083, 751), (4084, 753), (923, 707), (925, 709), (1045, 729), (1070, 735), (1080, 755), (1081, 757), (1082, 759), (3776, 1823), (3787, 1803), (3997, 1819), (3974, 1798), (3996, 1977), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2796, 1773), (2803, 1775), (2813, 1777), (2826, 1779), (2836, 1781), (2846, 1783), (2856, 1785), (2866, 1787), (2875, 1791), (2881, 1793), (2889, 1801), (2891, 1805), (2892, 1807), (2893, 1809), (2894, 1811), (2895, 1813), (2896, 1815), (2897, 1817), (2899, 1821), (3976, 1889), (3951, 2023), (3953, 1726), (3786, 1899), (2551, 1679), (2572, 1693), (2573, 1695), (2574, 1697), (2575, 1699), (2582, 1701), (2589, 1703), (2596, 1705), (2603, 1707), (2610, 1709), (3845, 2833), (3812, 1876), (2956, 1829), (3108, 1869), (3110, 1871), (3122, 1879), (3123, 1881), (3124, 1883), (3125, 1885), (3126, 1887), (3128, 1891), (3129, 1893), (3130, 1895), (3131, 1897), (3813, 1975), (4007, 1954), (4013, 2032), (3507, 1983), (3508, 1985), (3509, 1987), (3510, 1989), (3511, 1991), (3512, 1993), (3513, 1995), (3517, 1997), (3522, 2001), (3524, 2005), (3526, 2009), (3527, 2011), (3528, 2019), (3529, 2021), (3855, 2847), (3856, 2849), (3857, 2851), (3853, 2841), (3858, 2834), (4019, 862), (3594, 2819), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (3634, 2837), (3638, 2845), (3643, 2855), (3644, 2857), (3893, 784), (1473, 839), (1489, 843), (1497, 845), (1501, 847), (1505, 849), (1509, 851), (1512, 853), (1517, 855), (1519, 857), (1530, 865), (1532, 869), (1533, 871), (1537, 879), (1538, 881), (1539, 891), (1279, 787), (1281, 791), (1284, 797), (1285, 799), (1286, 801), (3752, 0)],
  [(3759, 1139), (3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4015, 2867), (2160, 1169), (2164, 1175), (1981, 1101), (1982, 1103), (1658, 935), (1663, 943), (1666, 949), (1667, 951), (1668, 953), (1672, 961), (1673, 963), (1674, 965), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (3752, 0)],
  [(3759, 1139), (3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4015, 2867), (2161, 1169), (2165, 1175), (1981, 1101), (1982, 1103), (1658, 935), (1663, 943), (1666, 949), (1667, 951), (1668, 953), (1672, 961), (1673, 963), (1674, 965), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (3752, 0)],
  [(3758, 1291), (3759, 1139), (3760, 987), (3762, 835), (3846, 143), (3847, 145), (3848, 147), (3850, 149), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4015, 2867), (4069, 1719), (4070, 1675), (1920, 1073), (1926, 1075), (1932, 1077), (1938, 1079), (1944, 1081), (1950, 1083), (1980, 1099), (1984, 1109), (1989, 1119), (4068, 727), (4071, 723), (4072, 725), (4073, 721), (4085, 732), (2231, 1225), (2251, 1227), (2271, 1229), (2291, 1231), (2311, 1233), (2331, 1235), (2348, 1239), (2353, 1243), (2358, 1247), (2363, 1261), (2368, 1271), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1663, 943), (1665, 947), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4076, 737), (4077, 705), (4079, 741), (4080, 743), (4081, 745), (4082, 749), (4083, 751), (4084, 753), (923, 707), (925, 709), (1045, 729), (1070, 735), (1080, 755), (1081, 757), (1082, 759), (3776, 1823), (3787, 1803), (3997, 1819), (3974, 1798), (3996, 1977), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2796, 1773), (2803, 1775), (2813, 1777), (2826, 1779), (2836, 1781), (2846, 1783), (2856, 1785), (2866, 1787), (2875, 1791), (2881, 1793), (2889, 1801), (2891, 1805), (2892, 1807), (2893, 1809), (2894, 1811), (2895, 1813), (2896, 1815), (2897, 1817), (2899, 1821), (3976, 1889), (3951, 2023), (3953, 1726), (3786, 1899), (2551, 1679), (2560, 1681), (2564, 1685), (2568, 1689), (2570, 1691), (2572, 1693), (2573, 1695), (2574, 1697), (2575, 1699), (2582, 1701), (2589, 1703), (2596, 1705), (2603, 1707), (2610, 1709), (2627, 1723), (2628, 1735), (2629, 1737), (2630, 1739), (3831, 1215), (3845, 2833), (3812, 1876), (4042, 1331), (4043, 1335), (3887, 805), (4087, 1143), (4088, 1161), (4089, 1165), (4093, 1195), (2956, 1829), (3108, 1869), (3110, 1871), (3122, 1879), (3123, 1881), (3124, 1883), (3125, 1885), (3126, 1887), (3128, 1891), (3129, 1893), (3130, 1895), (3131, 1897), (3813, 1975), (4007, 1954), (4013, 2032), (3507, 1983), (3508, 1985), (3509, 1987), (3510, 1989), (3511, 1991), (3512, 1993), (3513, 1995), (3517, 1997), (3522, 2001), (3524, 2005), (3525, 2007), (3526, 2009), (3527, 2011), (3528, 2019), (3529, 2021), (3855, 2847), (3856, 2849), (3857, 2851), (3853, 2841), (3858, 2834), (4019, 862), (3594, 2819), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (3634, 2837), (3638, 2845), (3642, 2853), (3643, 2855), (3644, 2857), (3890, 795), (3893, 784), (1473, 839), (1489, 843), (1497, 845), (1501, 847), (1505, 849), (1509, 851), (1512, 853), (1517, 855), (1519, 857), (1530, 865), (1531, 867), (1532, 869), (1533, 871), (1534, 873), (1535, 875), (1536, 877), (1537, 879), (1538, 881), (1539, 891), (3882, 769), (3884, 777), (3885, 779), (4060, 1311), (4061, 1305), (4062, 1301), (1164, 771), (1189, 773), (1212, 775), (1279, 787), (1281, 791), (1282, 793), (1284, 797), (1285, 799), (1286, 801), (1287, 803), (3889, 1063), (4065, 1333), (4066, 1018), (4040, 1309), (1773, 991), (1790, 995), (1797, 997), (1802, 999), (1809, 1001), (1816, 1003), (1825, 1005), (1832, 1007), (1837, 1009), (1847, 1013), (1857, 1021), (1858, 1023), (1859, 1025), (1860, 1027), (1861, 1029), (1862, 1031), (1863, 1033), (1864, 1043), (4099, 1177), (4045, 1296), (4100, 1179), (4101, 1181), (2442, 1295), (2454, 1313), (2455, 1317), (2456, 1321), (2458, 1325), (3753, 1168), (2075, 1145), (2162, 1187), (4098, 0)],
  [(1881, 1065), (1916, 1071), (1922, 1073), (1928, 1075), (1934, 1077), (1940, 1079), (1946, 1081), (1952, 1083), (2019, 1101), (2037, 1103), (3746, 0)],
  [(3846, 143), (3847, 145), (3848, 147), (3850, 149), (3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4015, 2867), (4069, 1719), (4070, 1675), (4068, 727), (4071, 723), (4072, 725), (4073, 721), (4085, 732), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4102, 1097), (4076, 737), (4077, 705), (4079, 741), (4080, 743), (4081, 745), (4082, 749), (4083, 751), (4084, 753), (923, 707), (925, 709), (1045, 729), (1070, 735), (1080, 755), (1081, 757), (1082, 759), (3776, 1823), (3787, 1803), (3997, 1819), (3974, 1798), (3996, 1977), (2655, 1755), (2674, 1757), (2694, 1759), (2713, 1761), (2731, 1763), (2748, 1765), (2765, 1767), (2779, 1769), (2786, 1771), (2796, 1773), (2803, 1775), (2813, 1777), (2826, 1779), (2836, 1781), (2846, 1783), (2856, 1785), (2866, 1787), (2875, 1791), (2881, 1793), (2889, 1801), (2891, 1805), (2892, 1807), (2893, 1809), (2894, 1811), (2895, 1813), (2896, 1815), (2897, 1817), (2899, 1821), (3976, 1889), (3951, 2023), (3953, 1726), (3786, 1899), (2551, 1679), (2560, 1681), (2562, 1683), (2564, 1685), (2566, 1687), (2568, 1689), (2570, 1691), (2572, 1693), (2573, 1695), (2574, 1697), (2575, 1699), (2582, 1701), (2589, 1703), (2596, 1705), (2603, 1707), (2610, 1709), (2617, 1711), (2618, 1713), (2627, 1723), (2628, 1735), (2629, 1737), (2630, 1739), (3845, 2833), (3812, 1876), (4042, 1331), (4043, 1335), (3887, 805), (2956, 1829), (3108, 1869), (3110, 1871), (3122, 1879), (3123, 1881), (3124, 1883), (3125, 1885), (3126, 1887), (3128, 1891), (3129, 1893), (3130, 1895), (3131, 1897), (3813, 1975), (4007, 1954), (4013, 2032), (3517, 1997), (3522, 2001), (3524, 2005), (3525, 2007), (3528, 2019), (3529, 2021), (3855, 2847), (3856, 2849), (3857, 2851), (3854, 2843), (3858, 2834), (4019, 862), (3594, 2819), (3603, 2821), (3605, 2823), (3607, 2825), (3609, 2827), (3613, 2829), (3617, 2831), (3634, 2837), (3638, 2845), (3642, 2853), (3643, 2855), (3644, 2857), (3893, 784), (1473, 839), (1489, 843), (1497, 845), (1501, 847), (1505, 849), (1509, 851), (1512, 853), (1517, 855), (1519, 857), (1530, 865), (1531, 867), (1532, 869), (1533, 871), (1534, 873), (1535, 875), (1536, 877), (1537, 879), (3882, 769), (3884, 777), (3885, 779), (4061, 1305), (4062, 1301), (1189, 773), (1212, 775), (1279, 787), (1281, 791), (1282, 793), (1286, 801), (1287, 803), (3889, 1063), (4066, 1018), (1837, 1009), (1847, 1013), (4063, 1099), (4103, 1107), (4086, 1108), (1882, 1065), (1900, 1067), (1958, 1085), (2020, 1101), (2038, 1103), (3745, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (928, 709), (1000, 721), (1012, 723), (1024, 725), (1036, 727), (1048, 729), (1072, 733), (1087, 757), (1088, 759), (3662, 0)],
  [(4105, 739), (4068, 0)],
  [(4105, 739), (4071, 0)],
  [(4105, 739), (4072, 0)],
  [(4105, 739), (4073, 0)],
  [(4105, 739), (4085, 0)],
  [(4110, 732), (1071, 0)],
  [(4110, 732), (919, 0)],
  [(4110, 732), (1073, 0)],
  [(4110, 732), (1074, 0)],
  [(4110, 732), (1075, 0)]
]

def hintsAtPart18 : Array (List (ℕ × ℕ)) := #[
  [(4110, 732), (1077, 0)],
  [(4110, 732), (1078, 0)],
  [(4110, 732), (1079, 0)],
  [(4110, 732), (923, 0)],
  [(4110, 732), (925, 0)],
  [(4110, 732), (1045, 0)],
  [(4110, 732), (1070, 0)],
  [(4110, 732), (1080, 0)],
  [(4110, 732), (1081, 0)],
  [(4110, 732), (1082, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4119, 707), (4120, 709), (4124, 757), (4125, 759), (3776, 0)],
  [(3931, 731), (4105, 739), (4111, 737), (4112, 705), (4113, 741), (4114, 743), (4115, 745), (4116, 749), (4117, 751), (4118, 753), (4123, 755), (4124, 757), (4125, 759), (3787, 0)],
  [(4105, 739), (4111, 737), (4112, 705), (4113, 741), (4114, 743), (4115, 745), (4116, 749), (4117, 751), (4118, 753), (4124, 757), (4125, 759), (3997, 0)],
  [(4105, 739), (4111, 737), (4112, 705), (4113, 741), (4114, 743), (4115, 745), (4116, 749), (4117, 751), (4118, 753), (4124, 757), (4125, 759), (4128, 1819), (3974, 0)],
  [(4105, 739), (4111, 737), (4112, 705), (4113, 741), (4114, 743), (4115, 745), (4116, 749), (4117, 751), (4118, 753), (4124, 757), (4125, 759), (4128, 1819), (3996, 0)],
  [(4129, 1798), (2655, 0)],
  [(4129, 1798), (2674, 0)],
  [(4129, 1798), (2694, 0)],
  [(4129, 1798), (2713, 0)],
  [(4129, 1798), (2731, 0)]
]

def hintsAtPart19 : Array (List (ℕ × ℕ)) := #[
  [(4129, 1798), (2748, 0)],
  [(4129, 1798), (2765, 0)],
  [(4129, 1798), (2779, 0)],
  [(4129, 1798), (2786, 0)],
  [(4129, 1798), (2796, 0)],
  [(4129, 1798), (2803, 0)],
  [(4129, 1798), (2813, 0)],
  [(4129, 1798), (2826, 0)],
  [(4129, 1798), (2836, 0)],
  [(4129, 1798), (2846, 0)],
  [(4129, 1798), (2856, 0)],
  [(4129, 1798), (2866, 0)],
  [(4129, 1798), (2875, 0)],
  [(4129, 1798), (2881, 0)],
  [(4129, 1798), (2889, 0)],
  [(4129, 1798), (2891, 0)],
  [(4129, 1798), (2892, 0)],
  [(4129, 1798), (2893, 0)],
  [(4129, 1798), (2894, 0)],
  [(4129, 1798), (2895, 0)]
]

def hintsAtPart20 : Array (List (ℕ × ℕ)) := #[
  [(4129, 1798), (2896, 0)],
  [(4129, 1798), (2897, 0)],
  [(4129, 1798), (2899, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (4107, 723), (4108, 725), (4109, 721), (4111, 737), (4112, 705), (4116, 749), (4119, 707), (4120, 709), (4122, 735), (4126, 1823), (4127, 1803), (4128, 1819), (4129, 1798), (4151, 1805), (4152, 1807), (4153, 1809), (4154, 1811), (4156, 1815), (4157, 1817), (3786, 0)],
  [(4105, 739), (4111, 737), (4113, 741), (4114, 743), (4115, 745), (4118, 753), (4121, 729), (4122, 735), (4123, 755), (4124, 757), (4126, 1823), (4129, 1798), (3976, 0)],
  [(4130, 1977), (3951, 0)],
  [(4015, 2867), (4069, 1719), (4105, 739), (4130, 1977), (3953, 0)],
  [(3931, 731), (4108, 725), (4112, 705), (4124, 757), (4125, 759), (4128, 1819), (4131, 1755), (4132, 1757), (4133, 1759), (4134, 1761), (4135, 1763), (4136, 1765), (4137, 1767), (4138, 1769), (4139, 1771), (4140, 1773), (4141, 1775), (4142, 1777), (4143, 1779), (4144, 1781), (4145, 1783), (4146, 1785), (4147, 1787), (4148, 1791), (4149, 1793), (4151, 1805), (4152, 1807), (4153, 1809), (4154, 1811), (4156, 1815), (4157, 1817), (4158, 1821), (4159, 1899), (4160, 1889), (3812, 0)],
  [(4162, 1726), (2551, 0)],
  [(4162, 1726), (2560, 0)],
  [(4162, 1726), (2562, 0)],
  [(4162, 1726), (2564, 0)],
  [(4162, 1726), (2566, 0)],
  [(4162, 1726), (2568, 0)],
  [(4162, 1726), (2570, 0)],
  [(4162, 1726), (2572, 0)],
  [(4162, 1726), (2573, 0)],
  [(4162, 1726), (2574, 0)],
  [(4162, 1726), (2575, 0)],
  [(4162, 1726), (2582, 0)]
]

def hintsAtPart21 : Array (List (ℕ × ℕ)) := #[
  [(4162, 1726), (2589, 0)],
  [(4162, 1726), (2596, 0)],
  [(4162, 1726), (2603, 0)],
  [(4162, 1726), (2610, 0)],
  [(4162, 1726), (2617, 0)],
  [(4162, 1726), (2618, 0)],
  [(4162, 1726), (2627, 0)],
  [(4162, 1726), (2628, 0)],
  [(4162, 1726), (2629, 0)],
  [(4162, 1726), (2630, 0)],
  [(4162, 1726), (3831, 0)],
  [(4162, 1726), (4014, 0)],
  [(4162, 1726), (4183, 1735), (4184, 1737), (4185, 1739), (3887, 0)],
  [(4163, 1876), (2956, 0)],
  [(4163, 1876), (3108, 0)],
  [(4163, 1876), (3110, 0)],
  [(4163, 1876), (3122, 0)],
  [(4163, 1876), (3123, 0)],
  [(4163, 1876), (3124, 0)],
  [(4163, 1876), (3125, 0)]
]

def hintsAtPart22 : Array (List (ℕ × ℕ)) := #[
  [(4163, 1876), (3126, 0)],
  [(4163, 1876), (3128, 0)],
  [(4163, 1876), (3129, 0)],
  [(4163, 1876), (3130, 0)],
  [(4163, 1876), (3131, 0)],
  [(3931, 731), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (4107, 723), (4108, 725), (4109, 721), (4120, 709), (4122, 735), (4124, 757), (4125, 759), (4127, 1803), (4128, 1819), (4131, 1755), (4132, 1757), (4133, 1759), (4134, 1761), (4135, 1763), (4136, 1765), (4137, 1767), (4138, 1769), (4139, 1771), (4148, 1791), (4149, 1793), (4150, 1801), (4151, 1805), (4152, 1807), (4153, 1809), (4154, 1811), (4155, 1813), (4156, 1815), (4157, 1817), (4159, 1899), (4163, 1876), (3813, 0)],
  [(4069, 1719), (4164, 1679), (4165, 1681), (4167, 1685), (4169, 1689), (4170, 1691), (4182, 1723), (4042, 0)],
  [(4069, 1719), (4164, 1679), (4165, 1681), (4167, 1685), (4169, 1689), (4170, 1691), (4182, 1723), (4043, 0)],
  [(4107, 723), (4108, 725), (4109, 721), (4112, 705), (4113, 741), (4114, 743), (4115, 745), (4116, 749), (4117, 751), (4118, 753), (4119, 707), (4120, 709), (4122, 735), (4123, 755), (4124, 757), (4125, 759), (4127, 1803), (4128, 1819), (4131, 1755), (4132, 1757), (4133, 1759), (4134, 1761), (4135, 1763), (4136, 1765), (4137, 1767), (4141, 1775), (4148, 1791), (4149, 1793), (4150, 1801), (4151, 1805), (4152, 1807), (4153, 1809), (4154, 1811), (4155, 1813), (4156, 1815), (4157, 1817), (4158, 1821), (4160, 1889), (4163, 1876), (4201, 1975), (4007, 0)],
  [(4105, 739), (4113, 741), (4114, 743), (4115, 745), (4116, 749), (4117, 751), (4118, 753), (4121, 729), (4122, 735), (4123, 755), (4124, 757), (4125, 759), (4126, 1823), (4128, 1819), (4129, 1798), (4159, 1899), (4160, 1889), (4161, 2023), (4189, 1829), (4190, 1869), (4191, 1871), (4192, 1879), (4193, 1881), (4194, 1883), (4195, 1885), (4196, 1887), (4197, 1891), (4198, 1893), (4199, 1895), (4200, 1897), (4201, 1975), (4204, 1954), (4013, 0)],
  [(4205, 2032), (3507, 0)],
  [(4205, 2032), (3508, 0)],
  [(4205, 2032), (3509, 0)],
  [(4205, 2032), (3510, 0)],
  [(4205, 2032), (3511, 0)],
  [(4205, 2032), (3512, 0)],
  [(4205, 2032), (3513, 0)],
  [(4205, 2032), (3517, 0)],
  [(4205, 2032), (3522, 0)],
  [(4205, 2032), (3524, 0)]
]

def hintsAtPart23 : Array (List (ℕ × ℕ)) := #[
  [(4205, 2032), (3525, 0)],
  [(4205, 2032), (3526, 0)],
  [(4205, 2032), (3527, 0)],
  [(4205, 2032), (3528, 0)],
  [(4205, 2032), (3529, 0)],
  [(4015, 2867), (4187, 2833), (4205, 2032), (3855, 0)],
  [(4015, 2867), (4187, 2833), (4205, 2032), (3856, 0)],
  [(4221, 2847), (4222, 2849), (3939, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4069, 1719), (4070, 1675), (4109, 721), (4112, 705), (4119, 707), (4120, 709), (4164, 1679), (4171, 1693), (4172, 1695), (4173, 1697), (4174, 1699), (4175, 1701), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4187, 2833), (4221, 2847), (4222, 2849), (3857, 0)],
  [(4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (3853, 0)],
  [(4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (3854, 0)],
  [(4069, 1719), (4130, 1977), (4162, 1726), (4164, 1679), (4205, 2032), (4224, 2851), (4019, 0)],
  [(4015, 2867), (4187, 2833), (4205, 2032), (4224, 2851), (3858, 0)],
  [(4227, 862), (1473, 0)],
  [(4227, 862), (1489, 0)],
  [(4227, 862), (1497, 0)],
  [(4227, 862), (1501, 0)],
  [(4227, 862), (1505, 0)],
  [(4227, 862), (1509, 0)],
  [(4227, 862), (1512, 0)]
]

def hintsAtPart24 : Array (List (ℕ × ℕ)) := #[
  [(4227, 862), (1517, 0)],
  [(4227, 862), (1519, 0)],
  [(4227, 862), (1530, 0)],
  [(4227, 862), (1531, 0)],
  [(4227, 862), (1532, 0)],
  [(4227, 862), (1533, 0)],
  [(4227, 862), (1534, 0)],
  [(4227, 862), (1535, 0)],
  [(4227, 862), (1536, 0)],
  [(4227, 862), (1537, 0)],
  [(4227, 862), (1538, 0)],
  [(4227, 862), (1539, 0)],
  [(4228, 2834), (3594, 0)],
  [(4228, 2834), (3603, 0)],
  [(4228, 2834), (3605, 0)],
  [(4228, 2834), (3607, 0)],
  [(4228, 2834), (3609, 0)],
  [(4228, 2834), (3613, 0)],
  [(4228, 2834), (3617, 0)],
  [(4228, 2834), (3634, 0)]
]

def hintsAtPart25 : Array (List (ℕ × ℕ)) := #[
  [(4228, 2834), (3638, 0)],
  [(4228, 2834), (3642, 0)],
  [(4228, 2834), (3643, 0)],
  [(4228, 2834), (3644, 0)],
  [(4162, 1726), (4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (4228, 2834), (3893, 0)],
  [(4260, 784), (1283, 0)],
  [(4260, 784), (1142, 0)],
  [(4260, 784), (1235, 0)],
  [(4260, 784), (1257, 0)],
  [(4106, 727), (4107, 723), (4108, 725), (4109, 721), (4121, 729), (4202, 1331), (4203, 1335), (4222, 2849), (4224, 2851), (4248, 2819), (4257, 2853), (4258, 2855), (4259, 2857), (4061, 0)],
  [(4106, 727), (4107, 723), (4108, 725), (4109, 721), (4121, 729), (4202, 1331), (4203, 1335), (4222, 2849), (4224, 2851), (4248, 2819), (4257, 2853), (4258, 2855), (4259, 2857), (4062, 0)],
  [(4260, 784), (1123, 0)],
  [(4260, 784), (1164, 0)],
  [(4260, 784), (1189, 0)],
  [(4260, 784), (1212, 0)],
  [(4260, 784), (1279, 0)],
  [(4260, 784), (1280, 0)],
  [(4260, 784), (1281, 0)],
  [(4260, 784), (1282, 0)],
  [(4260, 784), (1284, 0)]
]

def hintsAtPart26 : Array (List (ℕ × ℕ)) := #[
  [(4260, 784), (1285, 0)],
  [(4260, 784), (1286, 0)],
  [(4260, 784), (1287, 0)],
  [(4069, 1719), (4106, 727), (4107, 723), (4108, 725), (4109, 721), (4121, 729), (4164, 1679), (4165, 1681), (4167, 1685), (4169, 1689), (4170, 1691), (4182, 1723), (4222, 2849), (4224, 2851), (4248, 2819), (4257, 2853), (4258, 2855), (4259, 2857), (4265, 1305), (4266, 1301), (4065, 0)],
  [(3933, 685), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (4070, 1675), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4171, 1693), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4181, 1713), (4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4256, 2845), (4257, 2853), (1879, 1065), (1899, 1067), (1957, 1085), (1976, 1097), (1978, 1101), (1979, 1103), (3745, 0)],
  [(3933, 685), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (4069, 1719), (4070, 1675), (4105, 739), (4106, 727), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4121, 729), (4130, 1977), (4162, 1726), (4164, 1679), (4171, 1693), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4181, 1713), (4187, 2833), (4188, 805), (4205, 2032), (4213, 1997), (4214, 2001), (4215, 2005), (4216, 2007), (4219, 2019), (4220, 2021), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4229, 839), (4230, 843), (4231, 845), (4232, 847), (4233, 849), (4234, 851), (4235, 853), (4236, 855), (4237, 857), (4238, 865), (4239, 867), (4240, 869), (4241, 871), (4242, 873), (4243, 875), (4244, 877), (4245, 879), (4248, 2819), (4255, 2837), (4256, 2845), (4257, 2853), (4258, 2855), (4259, 2857), (4260, 784), (4262, 769), (4263, 777), (4264, 779), (4265, 1305), (4266, 1301), (4269, 773), (4270, 775), (4271, 787), (4273, 791), (4274, 793), (4277, 801), (4278, 803), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4091, 1183), (4092, 1185), (3889, 1063), (4066, 1018), (1837, 1009), (1847, 1013), (4063, 1099), (4280, 1091), (4104, 1086), (1878, 1065), (1898, 1067), (1956, 1085), (1972, 1097), (1974, 1101), (1975, 1103), (3745, 0)],
  [(3933, 685), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (4070, 1675), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4171, 1693), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4181, 1713), (4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4256, 2845), (4257, 2853), (1878, 1065), (1898, 1067), (1956, 1085), (1972, 1097), (1973, 1099), (1974, 1101), (1975, 1103), (3745, 0)],
  [(4202, 1331), (4203, 1335), (4265, 1305), (4266, 1301), (4279, 1333), (0, 21), (1, 23), (3, 27), (4, 29), (5, 31), (6, 33), (7, 35), (8, 47), (14, 63), (15, 65), (16, 73), (2464, 1303), (2466, 1307), (2467, 1309), (2468, 1311), (4027, 0)],
  [(4202, 1331), (4203, 1335), (4265, 1305), (4279, 1333), (137, 21), (144, 23), (163, 27), (170, 29), (177, 31), (184, 33), (191, 35), (228, 63), (229, 65), (230, 73), (231, 75), (2447, 1297), (2466, 1307), (2467, 1309), (2468, 1311), (2472, 1337), (2473, 1339), (2474, 1341), (2475, 1343), (2476, 1359), (2477, 1361), (2478, 1363), (3687, 0)],
  [(4202, 1331), (4203, 1335), (4265, 1305), (4279, 1333), (4029, 63), (4030, 65), (4031, 73), (4032, 21), (4033, 23), (2447, 1297), (2466, 1307), (2467, 1309), (2468, 1311), (2472, 1337), (2473, 1339), (2474, 1341), (2475, 1343), (2476, 1359), (2477, 1361), (2478, 1363), (4283, 5), (4284, 47), (4021, 75), (3688, 12), (71, 27), (72, 29), (73, 31), (74, 33), (75, 35), (3687, 0)],
  [(4202, 1331), (4203, 1335), (4265, 1305), (4266, 1301), (4279, 1333), (119, 21), (120, 23), (122, 27), (123, 29), (124, 31), (125, 33), (126, 35), (127, 47), (133, 63), (134, 65), (135, 73), (2464, 1303), (2466, 1307), (2467, 1309), (2468, 1311), (4027, 0)],
  [(4202, 1331), (4203, 1335), (4265, 1305), (4279, 1333), (85, 21), (86, 23), (88, 27), (89, 29), (90, 31), (91, 33), (92, 35), (98, 63), (99, 65), (100, 73), (2466, 1307), (2467, 1309), (2468, 1311), (4024, 0)],
  [(4202, 1331), (4203, 1335), (4265, 1305), (4279, 1333), (102, 21), (103, 23), (105, 27), (106, 29), (107, 31), (108, 33), (109, 35), (115, 63), (116, 65), (117, 73), (2466, 1307), (2467, 1309), (2468, 1311), (4025, 0)],
  [(4202, 1331), (4203, 1335), (4265, 1305), (4266, 1301), (4279, 1333), (4029, 63), (4030, 65), (4031, 73), (4032, 21), (4033, 23), (2447, 1297), (2464, 1303), (2472, 1337), (2475, 1343), (4287, 15), (4288, 17), (4021, 75), (4285, 8), (24, 27), (25, 29), (26, 31), (27, 33), (28, 35), (29, 47), (4022, 0)],
  [(4289, 18), (20, 9), (4286, 0)],
  [(4202, 1331), (4203, 1335), (4265, 1305), (4266, 1301), (4279, 1333), (4029, 63), (4030, 65), (4031, 73), (4032, 21), (4033, 23), (2447, 1297), (2464, 1303), (2466, 1307), (2467, 1309), (2468, 1311), (2472, 1337), (2473, 1339), (2474, 1341), (2475, 1343), (2476, 1359), (2477, 1361), (2478, 1363), (4287, 15), (4288, 17), (4290, 10), (4021, 75), (45, 19), (49, 27), (50, 29), (51, 31), (52, 33), (53, 35), (54, 47), (4023, 0)],
  [(4029, 63), (4030, 65), (4291, 24), (151, 47), (4028, 0)],
  [(4202, 1331), (4203, 1335), (4265, 1305), (4279, 1333), (4029, 63), (4030, 65), (4031, 73), (2447, 1297), (2466, 1307), (2467, 1309), (2468, 1311), (2472, 1337), (2473, 1339), (2474, 1341), (2475, 1343), (2476, 1359), (2477, 1361), (2478, 1363), (4292, 48), (4021, 75), (30, 9), (55, 11), (138, 21), (145, 23), (152, 25), (164, 27), (171, 29), (178, 31), (185, 33), (192, 35), (3687, 0)],
  [(9, 5), (31, 9), (56, 11), (76, 13), (93, 15), (110, 17), (128, 19), (154, 25), (165, 27), (172, 29), (179, 31), (186, 33), (193, 35), (198, 37), (203, 39), (208, 41), (213, 43), (218, 45), (223, 47), (232, 49), (241, 65), (242, 67), (243, 69), (244, 71), (245, 73), (3692, 0)],
  [(10, 5), (32, 9), (57, 11), (77, 13), (94, 15), (111, 17), (129, 19), (155, 25), (166, 27), (173, 29), (180, 31), (187, 33), (194, 35), (199, 37), (204, 39), (209, 41), (214, 43), (219, 45), (224, 47), (233, 49), (247, 65), (248, 67), (249, 69), (250, 71), (251, 73), (3692, 0)]
]

def hintsAtPart27 : Array (List (ℕ × ℕ)) := #[
  [(11, 5), (33, 9), (58, 11), (78, 13), (95, 15), (112, 17), (130, 19), (156, 25), (167, 27), (174, 29), (181, 31), (188, 33), (195, 35), (200, 37), (205, 39), (210, 41), (215, 43), (220, 45), (225, 47), (234, 49), (253, 65), (254, 67), (255, 69), (256, 71), (257, 73), (3692, 0)],
  [(12, 5), (34, 9), (59, 11), (79, 13), (96, 15), (113, 17), (131, 19), (157, 25), (168, 27), (175, 29), (182, 31), (189, 33), (196, 35), (201, 37), (206, 39), (211, 41), (216, 43), (221, 45), (226, 47), (235, 49), (259, 65), (260, 67), (261, 69), (262, 71), (263, 73), (3692, 0)],
  [(4202, 1331), (4203, 1335), (4279, 1333), (4021, 75), (4294, 53), (4295, 55), (4296, 57), (4297, 59), (4293, 60), (13, 5), (35, 9), (60, 11), (80, 13), (97, 15), (114, 17), (132, 19), (158, 25), (169, 27), (176, 29), (183, 31), (190, 33), (197, 35), (202, 37), (207, 39), (212, 41), (217, 43), (222, 45), (227, 47), (236, 49), (265, 65), (266, 67), (267, 69), (268, 71), (269, 73), (3692, 0)],
  [(4106, 727), (4107, 723), (4108, 725), (4109, 721), (4121, 729), (4202, 1331), (4203, 1335), (4222, 2849), (4224, 2851), (4248, 2819), (4257, 2853), (4258, 2855), (4259, 2857), (4298, 1299), (4060, 0)],
  [(4202, 1331), (4203, 1335), (4266, 1301), (4279, 1333), (4298, 1299), (4040, 0)],
  [(4069, 1719), (4106, 727), (4107, 723), (4108, 725), (4109, 721), (4121, 729), (4164, 1679), (4165, 1681), (4167, 1685), (4169, 1689), (4170, 1691), (4182, 1723), (4222, 2849), (4224, 2851), (4248, 2819), (4257, 2853), (4258, 2855), (4259, 2857), (4265, 1305), (4266, 1301), (4298, 1299), (4299, 1311), (4300, 1309), (4045, 0)],
  [(4301, 1296), (2442, 0)],
  [(4301, 1296), (2449, 0)],
  [(4301, 1296), (2451, 0)],
  [(4301, 1296), (2454, 0)],
  [(4301, 1296), (2455, 0)],
  [(4301, 1296), (2456, 0)],
  [(4301, 1296), (2457, 0)],
  [(4301, 1296), (2458, 0)],
  [(3758, 1291), (3759, 1139), (3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4069, 1719), (4106, 727), (4107, 723), (4108, 725), (4109, 721), (4121, 729), (4130, 1977), (4164, 1679), (4165, 1681), (4167, 1685), (4169, 1689), (4170, 1691), (4182, 1723), (4187, 2833), (4188, 805), (4202, 1331), (4203, 1335), (4213, 1997), (4214, 2001), (4215, 2005), (4216, 2007), (4219, 2019), (4220, 2021), (4221, 2847), (4222, 2849), (4224, 2851), (4225, 2841), (4226, 2843), (4229, 839), (4230, 843), (4231, 845), (4232, 847), (4233, 849), (4234, 851), (4235, 853), (4236, 855), (4237, 857), (4238, 865), (4239, 867), (4240, 869), (4241, 871), (4242, 873), (4243, 875), (4244, 877), (4245, 879), (4246, 881), (4247, 891), (4248, 2819), (4249, 2821), (4250, 2823), (4251, 2825), (4252, 2827), (4253, 2829), (4254, 2831), (4255, 2837), (4256, 2845), (4257, 2853), (4258, 2855), (4259, 2857), (4260, 784), (4261, 795), (4262, 769), (4263, 777), (4264, 779), (4265, 1305), (4266, 1301), (4267, 767), (4268, 771), (4269, 773), (4270, 775), (4271, 787), (4273, 791), (4274, 793), (4275, 797), (4276, 799), (4277, 801), (4278, 803), (4279, 1333), (4298, 1299), (4299, 1311), (4300, 1309), (4302, 1295), (4303, 1303), (4304, 1307), (4305, 1313), (4306, 1317), (4307, 1321), (4308, 1323), (4309, 1325), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1663, 943), (1664, 945), (1665, 947), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4020, 1031), (3889, 1063), (4057, 1009), (4058, 1013), (4064, 1018), (1773, 991), (1790, 995), (1857, 1021), (1859, 1025), (1860, 1027), (1861, 1029), (3753, 1270), (2199, 1217), (2217, 1223), (2384, 1255), (2400, 1257), (2415, 1259), (3751, 0)],
  [(4105, 739), (4298, 1299), (2231, 1253), (2232, 1255), (2233, 1257), (1972, 1087), (4097, 0)],
  [(4105, 739), (4298, 1299), (2251, 1253), (2252, 1255), (2253, 1257), (1972, 1087), (4097, 0)],
  [(4105, 739), (4298, 1299), (2271, 1253), (2272, 1255), (2273, 1257), (1972, 1087), (4097, 0)],
  [(4105, 739), (4298, 1299), (2291, 1253), (2292, 1255), (2293, 1257), (1972, 1087), (4097, 0)],
  [(4105, 739), (4298, 1299), (2311, 1253), (2312, 1255), (2313, 1257), (1972, 1087), (4097, 0)]
]

def hintsAtPart28 : Array (List (ℕ × ℕ)) := #[
  [(4105, 739), (4298, 1299), (2331, 1253), (2332, 1255), (2333, 1257), (1972, 1087), (4097, 0)],
  [(4105, 739), (4298, 1299), (2363, 1253), (2379, 1255), (2395, 1257), (1972, 1087), (4097, 0)],
  [(2194, 1217), (2212, 1223), (2359, 1255), (2360, 1257), (2361, 1259), (3751, 0)],
  [(2349, 1255), (2350, 1257), (4094, 0)],
  [(4069, 1719), (4105, 739), (4106, 727), (4107, 723), (4108, 725), (4109, 721), (4121, 729), (4130, 1977), (4164, 1679), (4165, 1681), (4166, 1683), (4167, 1685), (4168, 1687), (4169, 1689), (4170, 1691), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4182, 1723), (4187, 2833), (4188, 805), (4202, 1331), (4203, 1335), (4213, 1997), (4214, 2001), (4215, 2005), (4216, 2007), (4219, 2019), (4220, 2021), (4221, 2847), (4222, 2849), (4224, 2851), (4225, 2841), (4226, 2843), (4229, 839), (4230, 843), (4231, 845), (4232, 847), (4233, 849), (4234, 851), (4235, 853), (4236, 855), (4237, 857), (4238, 865), (4239, 867), (4240, 869), (4241, 871), (4242, 873), (4243, 875), (4244, 877), (4245, 879), (4246, 881), (4247, 891), (4248, 2819), (4249, 2821), (4250, 2823), (4251, 2825), (4252, 2827), (4253, 2829), (4254, 2831), (4255, 2837), (4256, 2845), (4257, 2853), (4258, 2855), (4259, 2857), (4260, 784), (4261, 795), (4262, 769), (4263, 777), (4264, 779), (4265, 1305), (4266, 1301), (4267, 767), (4268, 771), (4269, 773), (4270, 775), (4271, 787), (4274, 793), (4275, 797), (4276, 799), (4277, 801), (4278, 803), (4279, 1333), (4298, 1299), (4299, 1311), (4300, 1309), (4303, 1303), (4304, 1307), (4305, 1313), (4306, 1317), (4307, 1321), (4308, 1323), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1664, 945), (1665, 947), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4280, 1091), (4282, 1087), (4103, 1107), (4020, 1031), (3889, 1063), (4086, 1019), (4064, 0)],
  [(2354, 1255), (2355, 1257), (4095, 0)],
  [(4069, 1719), (4105, 739), (4106, 727), (4107, 723), (4108, 725), (4109, 721), (4121, 729), (4130, 1977), (4162, 1726), (4164, 1679), (4165, 1681), (4167, 1685), (4169, 1689), (4170, 1691), (4182, 1723), (4186, 1215), (4187, 2833), (4188, 805), (4202, 1331), (4203, 1335), (4206, 1983), (4207, 1985), (4208, 1987), (4209, 1989), (4210, 1991), (4211, 1993), (4212, 1995), (4213, 1997), (4214, 2001), (4215, 2005), (4216, 2007), (4217, 2009), (4218, 2011), (4219, 2019), (4220, 2021), (4221, 2847), (4222, 2849), (4224, 2851), (4225, 2841), (4226, 2843), (4229, 839), (4230, 843), (4231, 845), (4232, 847), (4233, 849), (4234, 851), (4235, 853), (4236, 855), (4237, 857), (4238, 865), (4239, 867), (4240, 869), (4241, 871), (4242, 873), (4243, 875), (4244, 877), (4245, 879), (4246, 881), (4247, 891), (4248, 2819), (4249, 2821), (4250, 2823), (4251, 2825), (4252, 2827), (4253, 2829), (4254, 2831), (4255, 2837), (4256, 2845), (4257, 2853), (4258, 2855), (4259, 2857), (4260, 784), (4261, 795), (4262, 769), (4263, 777), (4264, 779), (4265, 1305), (4266, 1301), (4267, 767), (4268, 771), (4269, 773), (4270, 775), (4271, 787), (4273, 791), (4274, 793), (4275, 797), (4276, 799), (4277, 801), (4278, 803), (4279, 1333), (4298, 1299), (4299, 1311), (4300, 1309), (4303, 1303), (4304, 1307), (4305, 1313), (4306, 1317), (4307, 1321), (4308, 1323), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1664, 945), (1665, 947), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4280, 1091), (4282, 1087), (4320, 1096), (4091, 1183), (4092, 1185), (4281, 1253), (4020, 1031), (3889, 1063), (1920, 1073), (1926, 1075), (1932, 1077), (1938, 1079), (1944, 1081), (1950, 1083), (1989, 1119), (4311, 1225), (4312, 1227), (4313, 1229), (4314, 1231), (4315, 1233), (4316, 1235), (4317, 1261), (4087, 1143), (4088, 1161), (4089, 1165), (4093, 1195), (4319, 1239), (4321, 1243), (4057, 1009), (4058, 1013), (4064, 1018), (4318, 1247), (1773, 991), (1790, 995), (1797, 997), (1802, 999), (1809, 1001), (1816, 1003), (1825, 1005), (1832, 1007), (1857, 1021), (1858, 1023), (1863, 1033), (1864, 1043), (4099, 1177), (4100, 1179), (4101, 1181), (4310, 1168), (2075, 1145), (2158, 1175), (2162, 1187), (3666, 0)],
  [(4164, 1679), (4165, 1681), (4166, 1683), (4167, 1685), (4168, 1687), (4169, 1689), (4170, 1691), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (1882, 1065), (1917, 1071), (1923, 1073), (1929, 1075), (1935, 1077), (1941, 1079), (1947, 1081), (1953, 1083), (1984, 1097), (2020, 1101), (2038, 1103), (3746, 0)],
  [(3759, 1139), (3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4069, 1719), (4106, 727), (4107, 723), (4108, 725), (4109, 721), (4121, 729), (4130, 1977), (4164, 1679), (4165, 1681), (4167, 1685), (4169, 1689), (4170, 1691), (4182, 1723), (4187, 2833), (4188, 805), (4202, 1331), (4203, 1335), (4213, 1997), (4214, 2001), (4215, 2005), (4216, 2007), (4219, 2019), (4220, 2021), (4221, 2847), (4222, 2849), (4224, 2851), (4225, 2841), (4226, 2843), (4229, 839), (4230, 843), (4231, 845), (4232, 847), (4233, 849), (4234, 851), (4235, 853), (4236, 855), (4237, 857), (4238, 865), (4239, 867), (4240, 869), (4241, 871), (4242, 873), (4243, 875), (4244, 877), (4245, 879), (4246, 881), (4247, 891), (4248, 2819), (4249, 2821), (4250, 2823), (4251, 2825), (4252, 2827), (4253, 2829), (4254, 2831), (4255, 2837), (4256, 2845), (4257, 2853), (4258, 2855), (4259, 2857), (4260, 784), (4261, 795), (4262, 769), (4263, 777), (4264, 779), (4265, 1305), (4266, 1301), (4267, 767), (4268, 771), (4269, 773), (4270, 775), (4271, 787), (4273, 791), (4274, 793), (4275, 797), (4276, 799), (4277, 801), (4278, 803), (4279, 1333), (4298, 1299), (4299, 1311), (4300, 1309), (4303, 1303), (4304, 1307), (4305, 1313), (4306, 1317), (4307, 1321), (4308, 1323), (2062, 1143), (2091, 1161), (2092, 1165), (2093, 1169), (2094, 1175), (2095, 1177), (2096, 1179), (2097, 1181), (2098, 1183), (1621, 919), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1663, 943), (1664, 945), (1665, 947), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4020, 1031), (3889, 1063), (4057, 1009), (4058, 1013), (4064, 1018), (1773, 991), (1857, 1021), (1858, 1023), (1859, 1025), (1860, 1027), (1861, 1029), (3749, 0)],
  [(4186, 1215), (2072, 1145), (2080, 1147), (2090, 1149), (2100, 1153), (2101, 1155), (2102, 1157), (2103, 1159), (2104, 1175), (2105, 1177), (2106, 1179), (2107, 1181), (2108, 1183), (2109, 1185), (2110, 1187), (3666, 0)],
  [(3759, 1139), (3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4069, 1719), (4106, 727), (4107, 723), (4108, 725), (4109, 721), (4121, 729), (4130, 1977), (4164, 1679), (4165, 1681), (4167, 1685), (4169, 1689), (4170, 1691), (4182, 1723), (4187, 2833), (4188, 805), (4202, 1331), (4203, 1335), (4213, 1997), (4214, 2001), (4215, 2005), (4216, 2007), (4219, 2019), (4220, 2021), (4221, 2847), (4222, 2849), (4224, 2851), (4225, 2841), (4226, 2843), (4229, 839), (4230, 843), (4231, 845), (4232, 847), (4233, 849), (4234, 851), (4235, 853), (4236, 855), (4237, 857), (4238, 865), (4239, 867), (4240, 869), (4241, 871), (4242, 873), (4243, 875), (4244, 877), (4245, 879), (4246, 881), (4247, 891), (4248, 2819), (4249, 2821), (4250, 2823), (4251, 2825), (4252, 2827), (4253, 2829), (4254, 2831), (4255, 2837), (4256, 2845), (4257, 2853), (4258, 2855), (4259, 2857), (4260, 784), (4261, 795), (4262, 769), (4263, 777), (4264, 779), (4265, 1305), (4266, 1301), (4267, 767), (4268, 771), (4269, 773), (4270, 775), (4271, 787), (4273, 791), (4274, 793), (4275, 797), (4276, 799), (4277, 801), (4278, 803), (4279, 1333), (4298, 1299), (4299, 1311), (4300, 1309), (4303, 1303), (4304, 1307), (4305, 1313), (4306, 1317), (4307, 1321), (4308, 1323), (2063, 1143), (2112, 1161), (2113, 1165), (2114, 1169), (2115, 1175), (2116, 1177), (2117, 1179), (2118, 1181), (2119, 1183), (1621, 919), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1663, 943), (1664, 945), (1665, 947), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4020, 1031), (3889, 1063), (4057, 1009), (4058, 1013), (4064, 1018), (1773, 991), (1857, 1021), (1858, 1023), (1859, 1025), (1860, 1027), (1861, 1029), (3749, 0)],
  [(3759, 1139), (3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4069, 1719), (4106, 727), (4107, 723), (4108, 725), (4109, 721), (4121, 729), (4130, 1977), (4164, 1679), (4165, 1681), (4167, 1685), (4169, 1689), (4170, 1691), (4182, 1723), (4187, 2833), (4188, 805), (4202, 1331), (4203, 1335), (4213, 1997), (4214, 2001), (4215, 2005), (4216, 2007), (4219, 2019), (4220, 2021), (4221, 2847), (4222, 2849), (4224, 2851), (4225, 2841), (4226, 2843), (4229, 839), (4230, 843), (4231, 845), (4232, 847), (4233, 849), (4234, 851), (4235, 853), (4236, 855), (4237, 857), (4238, 865), (4239, 867), (4240, 869), (4241, 871), (4242, 873), (4243, 875), (4244, 877), (4245, 879), (4246, 881), (4247, 891), (4248, 2819), (4249, 2821), (4250, 2823), (4251, 2825), (4252, 2827), (4253, 2829), (4254, 2831), (4255, 2837), (4256, 2845), (4257, 2853), (4258, 2855), (4259, 2857), (4260, 784), (4261, 795), (4262, 769), (4263, 777), (4264, 779), (4265, 1305), (4266, 1301), (4267, 767), (4268, 771), (4269, 773), (4270, 775), (4271, 787), (4273, 791), (4274, 793), (4275, 797), (4276, 799), (4277, 801), (4278, 803), (4279, 1333), (4298, 1299), (4299, 1311), (4300, 1309), (4303, 1303), (4304, 1307), (4305, 1313), (4306, 1317), (4307, 1321), (4308, 1323), (2064, 1143), (2121, 1161), (2122, 1165), (2123, 1169), (2124, 1175), (2125, 1177), (2126, 1179), (2127, 1181), (2128, 1183), (1621, 919), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1663, 943), (1664, 945), (1665, 947), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4020, 1031), (3889, 1063), (4057, 1009), (4058, 1013), (4064, 1018), (1773, 991), (1857, 1021), (1858, 1023), (1859, 1025), (1860, 1027), (1861, 1029), (3749, 0)],
  [(3759, 1139), (3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4069, 1719), (4106, 727), (4107, 723), (4108, 725), (4109, 721), (4121, 729), (4130, 1977), (4164, 1679), (4165, 1681), (4167, 1685), (4169, 1689), (4170, 1691), (4182, 1723), (4187, 2833), (4188, 805), (4202, 1331), (4203, 1335), (4213, 1997), (4214, 2001), (4215, 2005), (4216, 2007), (4219, 2019), (4220, 2021), (4221, 2847), (4222, 2849), (4224, 2851), (4225, 2841), (4226, 2843), (4229, 839), (4230, 843), (4231, 845), (4232, 847), (4233, 849), (4234, 851), (4235, 853), (4236, 855), (4237, 857), (4238, 865), (4239, 867), (4240, 869), (4241, 871), (4242, 873), (4243, 875), (4244, 877), (4245, 879), (4246, 881), (4247, 891), (4248, 2819), (4249, 2821), (4250, 2823), (4251, 2825), (4252, 2827), (4253, 2829), (4254, 2831), (4255, 2837), (4256, 2845), (4257, 2853), (4258, 2855), (4259, 2857), (4260, 784), (4261, 795), (4262, 769), (4263, 777), (4264, 779), (4265, 1305), (4266, 1301), (4267, 767), (4268, 771), (4269, 773), (4270, 775), (4271, 787), (4273, 791), (4274, 793), (4275, 797), (4276, 799), (4277, 801), (4278, 803), (4279, 1333), (4298, 1299), (4299, 1311), (4300, 1309), (4303, 1303), (4304, 1307), (4305, 1313), (4306, 1317), (4307, 1321), (4308, 1323), (2065, 1143), (2130, 1161), (2131, 1165), (2132, 1169), (2133, 1175), (2134, 1177), (2135, 1179), (2136, 1181), (2137, 1183), (1621, 919), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1663, 943), (1664, 945), (1665, 947), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4020, 1031), (3889, 1063), (4057, 1009), (4058, 1013), (4064, 1018), (1773, 991), (1857, 1021), (1858, 1023), (1859, 1025), (1860, 1027), (1861, 1029), (3749, 0)],
  [(3759, 1139), (3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4069, 1719), (4106, 727), (4107, 723), (4108, 725), (4109, 721), (4121, 729), (4130, 1977), (4164, 1679), (4165, 1681), (4167, 1685), (4169, 1689), (4170, 1691), (4182, 1723), (4187, 2833), (4188, 805), (4202, 1331), (4203, 1335), (4213, 1997), (4214, 2001), (4215, 2005), (4216, 2007), (4219, 2019), (4220, 2021), (4221, 2847), (4222, 2849), (4224, 2851), (4225, 2841), (4226, 2843), (4229, 839), (4230, 843), (4231, 845), (4232, 847), (4233, 849), (4234, 851), (4235, 853), (4236, 855), (4237, 857), (4238, 865), (4239, 867), (4240, 869), (4241, 871), (4242, 873), (4243, 875), (4244, 877), (4245, 879), (4246, 881), (4247, 891), (4248, 2819), (4249, 2821), (4250, 2823), (4251, 2825), (4252, 2827), (4253, 2829), (4254, 2831), (4255, 2837), (4256, 2845), (4257, 2853), (4258, 2855), (4259, 2857), (4260, 784), (4261, 795), (4262, 769), (4263, 777), (4264, 779), (4265, 1305), (4266, 1301), (4267, 767), (4268, 771), (4269, 773), (4270, 775), (4271, 787), (4273, 791), (4274, 793), (4275, 797), (4276, 799), (4277, 801), (4278, 803), (4279, 1333), (4298, 1299), (4299, 1311), (4300, 1309), (4303, 1303), (4304, 1307), (4305, 1313), (4306, 1317), (4307, 1321), (4308, 1323), (2066, 1143), (2139, 1161), (2140, 1165), (2141, 1169), (2142, 1175), (2143, 1177), (2144, 1179), (2145, 1181), (2146, 1183), (1621, 919), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1663, 943), (1664, 945), (1665, 947), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4020, 1031), (3889, 1063), (4057, 1009), (4058, 1013), (4064, 1018), (1773, 991), (1857, 1021), (1858, 1023), (1859, 1025), (1860, 1027), (1861, 1029), (3749, 0)],
  [(2195, 1217), (2213, 1223), (2234, 1225), (2254, 1227), (2274, 1229), (2294, 1231), (2314, 1233), (2334, 1235), (2364, 1253), (2380, 1255), (2396, 1257), (2411, 1259), (2426, 1261), (3755, 0)],
  [(4322, 1264), (2196, 1217), (2214, 1223), (2235, 1225), (2255, 1227), (2275, 1229), (2295, 1231), (2315, 1233), (2335, 1235), (2365, 1253), (2381, 1255), (2397, 1257), (2412, 1259), (2427, 1261), (3751, 0)],
  [(4069, 1719), (4106, 727), (4107, 723), (4108, 725), (4109, 721), (4121, 729), (4130, 1977), (4164, 1679), (4165, 1681), (4167, 1685), (4169, 1689), (4170, 1691), (4182, 1723), (4187, 2833), (4188, 805), (4202, 1331), (4203, 1335), (4205, 2032), (4213, 1997), (4214, 2001), (4215, 2005), (4216, 2007), (4219, 2019), (4220, 2021), (4221, 2847), (4222, 2849), (4224, 2851), (4225, 2841), (4226, 2843), (4229, 839), (4230, 843), (4231, 845), (4232, 847), (4233, 849), (4234, 851), (4235, 853), (4236, 855), (4237, 857), (4238, 865), (4239, 867), (4240, 869), (4241, 871), (4242, 873), (4243, 875), (4244, 877), (4245, 879), (4246, 881), (4247, 891), (4248, 2819), (4249, 2821), (4250, 2823), (4251, 2825), (4252, 2827), (4253, 2829), (4254, 2831), (4255, 2837), (4256, 2845), (4257, 2853), (4258, 2855), (4259, 2857), (4260, 784), (4261, 795), (4262, 769), (4263, 777), (4264, 779), (4265, 1305), (4266, 1301), (4267, 767), (4268, 771), (4269, 773), (4270, 775), (4271, 787), (4273, 791), (4274, 793), (4275, 797), (4276, 799), (4277, 801), (4278, 803), (4279, 1333), (4298, 1299), (4299, 1311), (4300, 1309), (4303, 1303), (4304, 1307), (4305, 1313), (4306, 1317), (4307, 1321), (4308, 1323), (4330, 1263), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1664, 945), (1665, 947), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4282, 1087), (4020, 1031), (3889, 1063), (4057, 1009), (4058, 1013), (4064, 1018), (4063, 1099), (4280, 1091), (4323, 1109), (4320, 1096), (1914, 1071), (1920, 1073), (1926, 1075), (1932, 1077), (1938, 1079), (1944, 1081), (1950, 1083), (1989, 1119), (4324, 1149), (4325, 1151), (4326, 1153), (4327, 1155), (4328, 1157), (4329, 1159), (4331, 0)],
  [(2197, 1217), (2215, 1223), (2236, 1225), (2256, 1227), (2276, 1229), (2296, 1231), (2316, 1233), (2336, 1235), (2366, 1253), (2382, 1255), (2398, 1257), (2413, 1259), (2428, 1261), (2440, 1263), (3751, 0)],
  [(4333, 1267), (4330, 0)],
  [(4334, 1263), (2198, 1217), (2216, 1223), (2237, 1225), (2257, 1227), (2277, 1229), (2297, 1231), (2317, 1233), (2337, 1235), (2367, 1253), (2383, 1255), (2399, 1257), (2414, 1259), (2429, 1261), (3751, 0)]
]

def hintsAtPart29 : Array (List (ℕ × ℕ)) := #[
  [(4334, 1263), (2200, 1217), (2218, 1223), (2238, 1225), (2258, 1227), (2278, 1229), (2298, 1231), (2318, 1233), (2338, 1235), (2369, 1253), (2385, 1255), (2401, 1257), (2416, 1259), (2430, 1261), (3751, 0)],
  [(4334, 1263), (2201, 1217), (2219, 1223), (2239, 1225), (2259, 1227), (2279, 1229), (2299, 1231), (2319, 1233), (2339, 1235), (2370, 1253), (2386, 1255), (2402, 1257), (2417, 1259), (2431, 1261), (3751, 0)],
  [(4334, 1263), (2202, 1217), (2220, 1223), (2240, 1225), (2260, 1227), (2280, 1229), (2300, 1231), (2320, 1233), (2340, 1235), (2371, 1253), (2387, 1255), (2403, 1257), (2418, 1259), (2432, 1261), (3751, 0)],
  [(4334, 1263), (2203, 1217), (2221, 1223), (2241, 1225), (2261, 1227), (2281, 1229), (2301, 1231), (2321, 1233), (2341, 1235), (2372, 1253), (2388, 1255), (2404, 1257), (2419, 1259), (2433, 1261), (3751, 0)],
  [(4334, 1263), (2204, 1217), (2222, 1223), (2242, 1225), (2262, 1227), (2282, 1229), (2302, 1231), (2322, 1233), (2342, 1235), (2373, 1253), (2389, 1255), (2405, 1257), (2420, 1259), (2434, 1261), (3751, 0)],
  [(4334, 1263), (2205, 1217), (2223, 1223), (2243, 1225), (2263, 1227), (2283, 1229), (2303, 1231), (2323, 1233), (2343, 1235), (2374, 1253), (2390, 1255), (2406, 1257), (2421, 1259), (2435, 1261), (3751, 0)],
  [(4334, 1263), (2206, 1217), (2224, 1223), (2244, 1225), (2264, 1227), (2284, 1229), (2304, 1231), (2324, 1233), (2344, 1235), (2375, 1253), (2391, 1255), (2407, 1257), (2422, 1259), (2436, 1261), (3751, 0)],
  [(4334, 1263), (2207, 1217), (2225, 1223), (2245, 1225), (2265, 1227), (2285, 1229), (2305, 1231), (2325, 1233), (2345, 1235), (2376, 1253), (2392, 1255), (2408, 1257), (2423, 1259), (2437, 1261), (3751, 0)],
  [(4334, 1263), (2208, 1217), (2226, 1223), (2246, 1225), (2266, 1227), (2286, 1229), (2306, 1231), (2326, 1233), (2346, 1235), (2377, 1253), (2393, 1255), (2409, 1257), (2424, 1259), (2438, 1261), (3751, 0)],
  [(3759, 1139), (3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4069, 1719), (4106, 727), (4107, 723), (4108, 725), (4109, 721), (4121, 729), (4130, 1977), (4164, 1679), (4165, 1681), (4167, 1685), (4169, 1689), (4170, 1691), (4182, 1723), (4187, 2833), (4188, 805), (4202, 1331), (4203, 1335), (4205, 2032), (4213, 1997), (4214, 2001), (4215, 2005), (4216, 2007), (4219, 2019), (4220, 2021), (4221, 2847), (4222, 2849), (4224, 2851), (4225, 2841), (4226, 2843), (4229, 839), (4230, 843), (4231, 845), (4232, 847), (4233, 849), (4234, 851), (4235, 853), (4236, 855), (4237, 857), (4238, 865), (4239, 867), (4240, 869), (4241, 871), (4242, 873), (4243, 875), (4244, 877), (4245, 879), (4246, 881), (4247, 891), (4248, 2819), (4249, 2821), (4250, 2823), (4251, 2825), (4252, 2827), (4253, 2829), (4254, 2831), (4255, 2837), (4256, 2845), (4257, 2853), (4258, 2855), (4259, 2857), (4260, 784), (4261, 795), (4262, 769), (4263, 777), (4264, 779), (4265, 1305), (4266, 1301), (4267, 767), (4268, 771), (4269, 773), (4270, 775), (4271, 787), (4273, 791), (4274, 793), (4275, 797), (4276, 799), (4277, 801), (4278, 803), (4279, 1333), (4298, 1299), (4299, 1311), (4300, 1309), (4303, 1303), (4304, 1307), (4305, 1313), (4306, 1317), (4307, 1321), (4308, 1323), (4333, 1267), (4335, 1269), (4336, 1273), (4337, 1275), (4338, 1277), (4339, 1279), (4340, 1281), (4341, 1283), (4342, 1285), (4343, 1287), (4344, 1289), (1621, 919), (1640, 921), (1643, 923), (1646, 925), (1649, 927), (1652, 929), (1655, 931), (1658, 935), (1663, 943), (1664, 945), (1665, 947), (1670, 957), (1672, 961), (1673, 963), (1674, 965), (1675, 967), (1676, 969), (1677, 971), (1678, 973), (1679, 975), (1680, 977), (1681, 979), (1682, 981), (1683, 983), (1684, 985), (4282, 1087), (4332, 1146), (4020, 1031), (3889, 1063), (2061, 1143), (2081, 1161), (2082, 1165), (2083, 1169), (2084, 1175), (2085, 1177), (2086, 1179), (2087, 1181), (2088, 1183), (4057, 1009), (4058, 1013), (4064, 1018), (1773, 991), (1857, 1021), (1858, 1023), (1859, 1025), (1860, 1027), (1861, 1029), (4063, 1099), (4280, 1091), (4323, 1109), (4320, 1096), (1914, 1071), (1920, 1073), (1926, 1075), (1932, 1077), (1938, 1079), (1944, 1081), (1950, 1083), (1989, 1119), (3749, 0)],
  [(3933, 685), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (4070, 1675), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4171, 1693), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4181, 1713), (4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4256, 2845), (4257, 2853), (1886, 1065), (1904, 1067), (1962, 1085), (1988, 1097), (2006, 1099), (2024, 1101), (2042, 1103), (3745, 0)],
  [(3933, 685), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (4070, 1675), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4171, 1693), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4181, 1713), (4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4256, 2845), (4257, 2853), (1888, 1065), (1905, 1067), (1963, 1085), (1990, 1097), (2008, 1099), (2026, 1101), (2044, 1103), (3745, 0)],
  [(3933, 685), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (4070, 1675), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4171, 1693), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4181, 1713), (4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4256, 2845), (4257, 2853), (1889, 1065), (1906, 1067), (1964, 1085), (1991, 1097), (2009, 1099), (2027, 1101), (2045, 1103), (3745, 0)],
  [(3933, 685), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (4070, 1675), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4171, 1693), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4181, 1713), (4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4256, 2845), (4257, 2853), (1890, 1065), (1907, 1067), (1965, 1085), (1992, 1097), (2010, 1099), (2028, 1101), (2046, 1103), (3745, 0)],
  [(3933, 685), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (4070, 1675), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4171, 1693), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4181, 1713), (4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4256, 2845), (4257, 2853), (1891, 1065), (1908, 1067), (1966, 1085), (1993, 1097), (2011, 1099), (2029, 1101), (2047, 1103), (3745, 0)],
  [(3933, 685), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (4070, 1675), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4171, 1693), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4181, 1713), (4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4256, 2845), (4257, 2853), (1892, 1065), (1909, 1067), (1967, 1085), (1994, 1097), (2012, 1099), (2030, 1101), (2048, 1103), (3745, 0)],
  [(3933, 685), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (4070, 1675), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4171, 1693), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4181, 1713), (4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4256, 2845), (4257, 2853), (1893, 1065), (1910, 1067), (1968, 1085), (1995, 1097), (2013, 1099), (2031, 1101), (2049, 1103), (3745, 0)],
  [(3933, 685), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (4070, 1675), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4171, 1693), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4181, 1713), (4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4256, 2845), (4257, 2853), (1894, 1065), (1911, 1067), (1969, 1085), (1996, 1097), (2014, 1099), (2032, 1101), (2050, 1103), (3745, 0)],
  [(3933, 685), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (4070, 1675), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4171, 1693), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4181, 1713), (4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4256, 2845), (4257, 2853), (1895, 1065), (1912, 1067), (1970, 1085), (1997, 1097), (2015, 1099), (2033, 1101), (2051, 1103), (3745, 0)],
  [(3933, 685), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (4070, 1675), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4171, 1693), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4181, 1713), (4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4256, 2845), (4257, 2853), (1896, 1065), (1913, 1067), (1971, 1085), (1998, 1097), (2016, 1099), (2034, 1101), (2052, 1103), (3745, 0)]
]

def hintsAtPart30 : Array (List (ℕ × ℕ)) := #[
  [(3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4187, 2833), (4188, 805), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4229, 839), (4230, 843), (4231, 845), (4232, 847), (4233, 849), (4234, 851), (4235, 853), (4236, 855), (4237, 857), (4239, 867), (4240, 869), (4241, 871), (4242, 873), (4243, 875), (4248, 2819), (4249, 2821), (4250, 2823), (4251, 2825), (4252, 2827), (4253, 2829), (4254, 2831), (4255, 2837), (4256, 2845), (4271, 787), (4272, 789), (4277, 801), (4278, 803), (1686, 953), (1687, 955), (3731, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4069, 1719), (4070, 1675), (4109, 721), (4164, 1679), (4174, 1699), (4175, 1701), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4221, 2847), (4222, 2849), (4223, 2839), (4225, 2841), (4226, 2843), (4248, 2819), (4256, 2845), (1585, 913), (1610, 915), (1629, 919), (1693, 943), (1711, 945), (1729, 947), (1747, 949), (3732, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4069, 1719), (4070, 1675), (4109, 721), (4164, 1679), (4174, 1699), (4175, 1701), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4221, 2847), (4222, 2849), (4223, 2839), (4225, 2841), (4226, 2843), (4248, 2819), (4256, 2845), (1580, 913), (1606, 915), (1624, 919), (1688, 943), (1706, 945), (1724, 947), (1742, 949), (3732, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4069, 1719), (4070, 1675), (4109, 721), (4164, 1679), (4174, 1699), (4175, 1701), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4221, 2847), (4222, 2849), (4223, 2839), (4225, 2841), (4226, 2843), (4248, 2819), (4256, 2845), (1577, 913), (1602, 915), (1620, 919), (1659, 943), (1660, 945), (1661, 947), (1662, 949), (3732, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4069, 1719), (4070, 1675), (4109, 721), (4164, 1679), (4174, 1699), (4175, 1701), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4221, 2847), (4222, 2849), (4223, 2839), (4225, 2841), (4226, 2843), (4248, 2819), (4256, 2845), (1584, 913), (1609, 915), (1628, 919), (1692, 943), (1710, 945), (1728, 947), (1746, 949), (3732, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4069, 1719), (4070, 1675), (4109, 721), (4164, 1679), (4174, 1699), (4175, 1701), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4221, 2847), (4222, 2849), (4223, 2839), (4225, 2841), (4226, 2843), (4248, 2819), (4256, 2845), (1586, 913), (1611, 915), (1630, 919), (1694, 943), (1712, 945), (1730, 947), (1748, 949), (3732, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4069, 1719), (4070, 1675), (4109, 721), (4164, 1679), (4174, 1699), (4175, 1701), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4221, 2847), (4222, 2849), (4223, 2839), (4225, 2841), (4226, 2843), (4248, 2819), (4256, 2845), (1587, 913), (1612, 915), (1631, 919), (1695, 943), (1713, 945), (1731, 947), (1749, 949), (3732, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4069, 1719), (4070, 1675), (4109, 721), (4164, 1679), (4174, 1699), (4175, 1701), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4221, 2847), (4222, 2849), (4223, 2839), (4225, 2841), (4226, 2843), (4248, 2819), (4256, 2845), (1588, 913), (1613, 915), (1632, 919), (1696, 943), (1714, 945), (1732, 947), (1750, 949), (3732, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4069, 1719), (4070, 1675), (4109, 721), (4164, 1679), (4174, 1699), (4175, 1701), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4221, 2847), (4222, 2849), (4223, 2839), (4225, 2841), (4226, 2843), (4248, 2819), (4256, 2845), (1589, 913), (1614, 915), (1633, 919), (1697, 943), (1715, 945), (1733, 947), (1751, 949), (3732, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4069, 1719), (4070, 1675), (4109, 721), (4164, 1679), (4174, 1699), (4175, 1701), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4221, 2847), (4222, 2849), (4223, 2839), (4225, 2841), (4226, 2843), (4248, 2819), (4256, 2845), (1590, 913), (1615, 915), (1634, 919), (1698, 943), (1716, 945), (1734, 947), (1752, 949), (3732, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4069, 1719), (4070, 1675), (4109, 721), (4164, 1679), (4174, 1699), (4175, 1701), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4221, 2847), (4222, 2849), (4223, 2839), (4225, 2841), (4226, 2843), (4248, 2819), (4256, 2845), (1591, 913), (1616, 915), (1635, 919), (1699, 943), (1717, 945), (1735, 947), (1753, 949), (3732, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4069, 1719), (4070, 1675), (4109, 721), (4164, 1679), (4174, 1699), (4175, 1701), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4221, 2847), (4222, 2849), (4223, 2839), (4225, 2841), (4226, 2843), (4248, 2819), (4256, 2845), (1592, 913), (1617, 915), (1636, 919), (1700, 943), (1718, 945), (1736, 947), (1754, 949), (3732, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4069, 1719), (4070, 1675), (4109, 721), (4164, 1679), (4174, 1699), (4175, 1701), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4221, 2847), (4222, 2849), (4223, 2839), (4225, 2841), (4226, 2843), (4248, 2819), (4256, 2845), (1593, 913), (1618, 915), (1637, 919), (1701, 943), (1719, 945), (1737, 947), (1755, 949), (3732, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4069, 1719), (4070, 1675), (4109, 721), (4164, 1679), (4174, 1699), (4175, 1701), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4221, 2847), (4222, 2849), (4223, 2839), (4225, 2841), (4226, 2843), (4248, 2819), (4256, 2845), (1594, 913), (1619, 915), (1638, 919), (1702, 943), (1720, 945), (1738, 947), (1756, 949), (3732, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4069, 1719), (4070, 1675), (4109, 721), (4164, 1679), (4174, 1699), (4175, 1701), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4221, 2847), (4222, 2849), (4223, 2839), (4225, 2841), (4226, 2843), (4248, 2819), (4256, 2845), (1582, 913), (1607, 915), (1626, 919), (1690, 943), (1708, 945), (1726, 947), (1744, 949), (3732, 0)],
  [(3931, 731), (3932, 691), (3933, 685), (3934, 711), (3935, 713), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (3952, 2859), (4069, 1719), (4070, 1675), (4109, 721), (4164, 1679), (4174, 1699), (4175, 1701), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4221, 2847), (4222, 2849), (4223, 2839), (4225, 2841), (4226, 2843), (4248, 2819), (4256, 2845), (1583, 913), (1608, 915), (1627, 919), (1691, 943), (1709, 945), (1727, 947), (1745, 949), (3732, 0)],
  [(3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4187, 2833), (4188, 805), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4229, 839), (4230, 843), (4231, 845), (4232, 847), (4233, 849), (4234, 851), (4235, 853), (4236, 855), (4237, 857), (4239, 867), (4240, 869), (4241, 871), (4242, 873), (4243, 875), (4248, 2819), (4249, 2821), (4250, 2823), (4251, 2825), (4252, 2827), (4253, 2829), (4254, 2831), (4255, 2837), (4256, 2845), (4271, 787), (4272, 789), (4277, 801), (4278, 803), (1662, 935), (1740, 953), (1741, 955), (1742, 957), (1744, 961), (1745, 963), (1746, 965), (1747, 967), (1748, 969), (1749, 971), (1750, 973), (1751, 975), (1752, 977), (1753, 979), (1754, 981), (1755, 983), (1756, 985), (3731, 0)],
  [(3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4187, 2833), (4188, 805), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4229, 839), (4230, 843), (4231, 845), (4232, 847), (4233, 849), (4234, 851), (4235, 853), (4236, 855), (4237, 857), (4239, 867), (4240, 869), (4241, 871), (4242, 873), (4243, 875), (4248, 2819), (4249, 2821), (4250, 2823), (4251, 2825), (4252, 2827), (4253, 2829), (4254, 2831), (4255, 2837), (4256, 2845), (4271, 787), (4272, 789), (4277, 801), (4278, 803), (1661, 935), (1722, 953), (1723, 955), (1724, 957), (1726, 961), (1727, 963), (1728, 965), (1729, 967), (1730, 969), (1731, 971), (1732, 973), (1733, 975), (1734, 977), (1735, 979), (1736, 981), (1737, 983), (1738, 985), (3731, 0)],
  [(3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4187, 2833), (4188, 805), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4229, 839), (4230, 843), (4231, 845), (4232, 847), (4233, 849), (4234, 851), (4235, 853), (4236, 855), (4237, 857), (4239, 867), (4240, 869), (4241, 871), (4242, 873), (4243, 875), (4248, 2819), (4249, 2821), (4250, 2823), (4251, 2825), (4252, 2827), (4253, 2829), (4254, 2831), (4255, 2837), (4256, 2845), (4271, 787), (4272, 789), (4277, 801), (4278, 803), (1660, 935), (1704, 953), (1705, 955), (1706, 957), (1708, 961), (1709, 963), (1710, 965), (1711, 967), (1712, 969), (1713, 971), (1714, 973), (1715, 975), (1716, 977), (1717, 979), (1718, 981), (1719, 983), (1720, 985), (3731, 0)],
  [(3760, 987), (3762, 835), (3860, 807), (3861, 809), (3862, 811), (3863, 813), (3864, 815), (3865, 817), (3866, 819), (3867, 821), (3868, 823), (3869, 825), (3870, 827), (3871, 829), (3872, 831), (3873, 833), (4130, 1977), (4162, 1726), (4164, 1679), (4187, 2833), (4188, 805), (4205, 2032), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4229, 839), (4230, 843), (4231, 845), (4232, 847), (4233, 849), (4234, 851), (4235, 853), (4236, 855), (4237, 857), (4239, 867), (4240, 869), (4241, 871), (4242, 873), (4243, 875), (4248, 2819), (4249, 2821), (4250, 2823), (4251, 2825), (4252, 2827), (4253, 2829), (4254, 2831), (4255, 2837), (4256, 2845), (4271, 787), (4272, 789), (4277, 801), (4278, 803), (4356, 943), (4372, 949), (4373, 947), (4374, 945), (4018, 918), (1622, 953), (1623, 955), (3731, 0)]
]

def hintsAtPart31 : Array (List (ℕ × ℕ)) := #[
  [(4357, 967), (4358, 957), (4359, 935), (4360, 965), (4361, 969), (4362, 971), (4363, 973), (4364, 975), (4365, 977), (4366, 979), (4367, 981), (4368, 983), (4369, 985), (4370, 961), (4371, 963), (4375, 0)],
  [(1766, 963), (3901, 0)],
  [(4377, 959), (4376, 0)],
  [(4377, 959), (4378, 940), (4346, 1117), (4347, 1121), (4348, 1123), (4349, 1125), (4350, 1127), (4351, 1129), (4352, 1131), (4353, 1133), (4354, 1135), (4355, 1137), (4345, 0)],
  [(4164, 1679), (4165, 1681), (4166, 1683), (4167, 1685), (4168, 1687), (4169, 1689), (4170, 1691), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (1880, 1065), (1915, 1071), (1921, 1073), (1927, 1075), (1933, 1077), (1939, 1079), (1945, 1081), (1951, 1083), (1983, 1097), (2000, 1099), (2018, 1101), (2036, 1103), (3746, 0)],
  [(3933, 685), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (4070, 1675), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4171, 1693), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4181, 1713), (4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4256, 2845), (4257, 2853), (4380, 1105), (1883, 1065), (1901, 1067), (1959, 1085), (1985, 1097), (2003, 1099), (2021, 1101), (2039, 1103), (3745, 0)],
  [(3933, 685), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (4070, 1675), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4171, 1693), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4181, 1713), (4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4256, 2845), (4257, 2853), (4380, 1105), (1884, 1065), (1902, 1067), (1960, 1085), (1986, 1097), (2004, 1099), (2022, 1101), (2040, 1103), (3745, 0)],
  [(4380, 1105), (4381, 1111), (4382, 1113), (4379, 0)],
  [(4383, 1114), (1885, 0)],
  [(4383, 1114), (1903, 0)],
  [(4383, 1114), (1961, 0)],
  [(4383, 1114), (1987, 0)],
  [(4383, 1114), (2005, 0)],
  [(4383, 1114), (2023, 0)],
  [(4383, 1114), (2041, 0)],
  [(3933, 685), (3936, 715), (3937, 717), (3938, 719), (3948, 2817), (4070, 1675), (4107, 723), (4108, 725), (4109, 721), (4112, 705), (4171, 1693), (4176, 1703), (4177, 1705), (4178, 1707), (4179, 1709), (4180, 1711), (4181, 1713), (4187, 2833), (4221, 2847), (4222, 2849), (4224, 2851), (4226, 2843), (4256, 2845), (4257, 2853), (4380, 1105), (4384, 1065), (4385, 1067), (4386, 1085), (4387, 1097), (4388, 1099), (4389, 1101), (4390, 1103), (3745, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 4076 then (if i < 3916 then (if i < 3836 then (if i < 3796 then (if i < 3776 then hintsAtPart0[i-3756]?.getD [] else hintsAtPart1[i-3776]?.getD []) else (if i < 3816 then hintsAtPart2[i-3796]?.getD [] else hintsAtPart3[i-3816]?.getD [])) else (if i < 3876 then (if i < 3856 then hintsAtPart4[i-3836]?.getD [] else hintsAtPart5[i-3856]?.getD []) else (if i < 3896 then hintsAtPart6[i-3876]?.getD [] else hintsAtPart7[i-3896]?.getD []))) else (if i < 3996 then (if i < 3956 then (if i < 3936 then hintsAtPart8[i-3916]?.getD [] else hintsAtPart9[i-3936]?.getD []) else (if i < 3976 then hintsAtPart10[i-3956]?.getD [] else hintsAtPart11[i-3976]?.getD [])) else (if i < 4036 then (if i < 4016 then hintsAtPart12[i-3996]?.getD [] else hintsAtPart13[i-4016]?.getD []) else (if i < 4056 then hintsAtPart14[i-4036]?.getD [] else hintsAtPart15[i-4056]?.getD [])))) else (if i < 4236 then (if i < 4156 then (if i < 4116 then (if i < 4096 then hintsAtPart16[i-4076]?.getD [] else hintsAtPart17[i-4096]?.getD []) else (if i < 4136 then hintsAtPart18[i-4116]?.getD [] else hintsAtPart19[i-4136]?.getD [])) else (if i < 4196 then (if i < 4176 then hintsAtPart20[i-4156]?.getD [] else hintsAtPart21[i-4176]?.getD []) else (if i < 4216 then hintsAtPart22[i-4196]?.getD [] else hintsAtPart23[i-4216]?.getD []))) else (if i < 4316 then (if i < 4276 then (if i < 4256 then hintsAtPart24[i-4236]?.getD [] else hintsAtPart25[i-4256]?.getD []) else (if i < 4296 then hintsAtPart26[i-4276]?.getD [] else hintsAtPart27[i-4296]?.getD [])) else (if i < 4356 then (if i < 4336 then hintsAtPart28[i-4316]?.getD [] else hintsAtPart29[i-4336]?.getD []) else (if i < 4376 then hintsAtPart30[i-4356]?.getD [] else hintsAtPart31[i-4376]?.getD [])))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (3756+i)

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
theorem allSeedsChunk816 : (List.range' 816 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk832 : (List.range' 832 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk848 : (List.range' 848 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk864 : (List.range' 864 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk880 : (List.range' 880 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk896 : (List.range' 896 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk912 : (List.range' 912 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk928 : (List.range' 928 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk944 : (List.range' 944 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk960 : (List.range' 960 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk976 : (List.range' 976 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk992 : (List.range' 992 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1008 : (List.range' 1008 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1024 : (List.range' 1024 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1040 : (List.range' 1040 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1056 : (List.range' 1056 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1072 : (List.range' 1072 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1088 : (List.range' 1088 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1104 : (List.range' 1104 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1120 : (List.range' 1120 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1136 : (List.range' 1136 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1152 : (List.range' 1152 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1168 : (List.range' 1168 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1184 : (List.range' 1184 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1200 : (List.range' 1200 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1216 : (List.range' 1216 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1232 : (List.range' 1232 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1248 : (List.range' 1248 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1264 : (List.range' 1264 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1280 : (List.range' 1280 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1296 : (List.range' 1296 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1312 : (List.range' 1312 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1328 : (List.range' 1328 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1344 : (List.range' 1344 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1360 : (List.range' 1360 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1376 : (List.range' 1376 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1392 : (List.range' 1392 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1408 : (List.range' 1408 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1424 : (List.range' 1424 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1440 : (List.range' 1440 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1456 : (List.range' 1456 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1472 : (List.range' 1472 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1488 : (List.range' 1488 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1504 : (List.range' 1504 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1520 : (List.range' 1520 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1536 : (List.range' 1536 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1552 : (List.range' 1552 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1568 : (List.range' 1568 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1584 : (List.range' 1584 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1600 : (List.range' 1600 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1616 : (List.range' 1616 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1632 : (List.range' 1632 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1648 : (List.range' 1648 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1664 : (List.range' 1664 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1680 : (List.range' 1680 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1696 : (List.range' 1696 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1712 : (List.range' 1712 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1728 : (List.range' 1728 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1744 : (List.range' 1744 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1760 : (List.range' 1760 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1776 : (List.range' 1776 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1792 : (List.range' 1792 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1808 : (List.range' 1808 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1824 : (List.range' 1824 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1840 : (List.range' 1840 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1856 : (List.range' 1856 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1872 : (List.range' 1872 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1888 : (List.range' 1888 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1904 : (List.range' 1904 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1920 : (List.range' 1920 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1936 : (List.range' 1936 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1952 : (List.range' 1952 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1968 : (List.range' 1968 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1984 : (List.range' 1984 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2000 : (List.range' 2000 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2016 : (List.range' 2016 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2032 : (List.range' 2032 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2048 : (List.range' 2048 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2064 : (List.range' 2064 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2080 : (List.range' 2080 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2096 : (List.range' 2096 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2112 : (List.range' 2112 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2128 : (List.range' 2128 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2144 : (List.range' 2144 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2160 : (List.range' 2160 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2176 : (List.range' 2176 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2192 : (List.range' 2192 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2208 : (List.range' 2208 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2224 : (List.range' 2224 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2240 : (List.range' 2240 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2256 : (List.range' 2256 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2272 : (List.range' 2272 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2288 : (List.range' 2288 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2304 : (List.range' 2304 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2320 : (List.range' 2320 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2336 : (List.range' 2336 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2352 : (List.range' 2352 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2368 : (List.range' 2368 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2384 : (List.range' 2384 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2400 : (List.range' 2400 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2416 : (List.range' 2416 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2432 : (List.range' 2432 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2448 : (List.range' 2448 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2464 : (List.range' 2464 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2480 : (List.range' 2480 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2496 : (List.range' 2496 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2512 : (List.range' 2512 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2528 : (List.range' 2528 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2544 : (List.range' 2544 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2560 : (List.range' 2560 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2576 : (List.range' 2576 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2592 : (List.range' 2592 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2608 : (List.range' 2608 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2624 : (List.range' 2624 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2640 : (List.range' 2640 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2656 : (List.range' 2656 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2672 : (List.range' 2672 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2688 : (List.range' 2688 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2704 : (List.range' 2704 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2720 : (List.range' 2720 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2736 : (List.range' 2736 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2752 : (List.range' 2752 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2768 : (List.range' 2768 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2784 : (List.range' 2784 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2800 : (List.range' 2800 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2816 : (List.range' 2816 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2832 : (List.range' 2832 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2848 : (List.range' 2848 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2864 : (List.range' 2864 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2880 : (List.range' 2880 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2896 : (List.range' 2896 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2912 : (List.range' 2912 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2928 : (List.range' 2928 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2944 : (List.range' 2944 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2960 : (List.range' 2960 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2976 : (List.range' 2976 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2992 : (List.range' 2992 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3008 : (List.range' 3008 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3024 : (List.range' 3024 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3040 : (List.range' 3040 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3056 : (List.range' 3056 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3072 : (List.range' 3072 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3088 : (List.range' 3088 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3104 : (List.range' 3104 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3120 : (List.range' 3120 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3136 : (List.range' 3136 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3152 : (List.range' 3152 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3168 : (List.range' 3168 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3184 : (List.range' 3184 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3200 : (List.range' 3200 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3216 : (List.range' 3216 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3232 : (List.range' 3232 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3248 : (List.range' 3248 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3264 : (List.range' 3264 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3280 : (List.range' 3280 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3296 : (List.range' 3296 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3312 : (List.range' 3312 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3328 : (List.range' 3328 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3344 : (List.range' 3344 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3360 : (List.range' 3360 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3376 : (List.range' 3376 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3392 : (List.range' 3392 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3408 : (List.range' 3408 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3424 : (List.range' 3424 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3440 : (List.range' 3440 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3456 : (List.range' 3456 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3472 : (List.range' 3472 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3488 : (List.range' 3488 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3504 : (List.range' 3504 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3520 : (List.range' 3520 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3536 : (List.range' 3536 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3552 : (List.range' 3552 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3568 : (List.range' 3568 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3584 : (List.range' 3584 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3600 : (List.range' 3600 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3616 : (List.range' 3616 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3632 : (List.range' 3632 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3648 : (List.range' 3648 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3664 : (List.range' 3664 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3680 : (List.range' 3680 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3696 : (List.range' 3696 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3712 : (List.range' 3712 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3728 : (List.range' 3728 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3744 : (List.range' 3744 12).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 3756) : testSeed i = true := by
  have partition : List.range 3756 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 16) ++ (List.range' 752 16) ++ (List.range' 768 16) ++ (List.range' 784 16) ++ (List.range' 800 16) ++ (List.range' 816 16) ++ (List.range' 832 16) ++ (List.range' 848 16) ++ (List.range' 864 16) ++ (List.range' 880 16) ++ (List.range' 896 16) ++ (List.range' 912 16) ++ (List.range' 928 16) ++ (List.range' 944 16) ++ (List.range' 960 16) ++ (List.range' 976 16) ++ (List.range' 992 16) ++ (List.range' 1008 16) ++ (List.range' 1024 16) ++ (List.range' 1040 16) ++ (List.range' 1056 16) ++ (List.range' 1072 16) ++ (List.range' 1088 16) ++ (List.range' 1104 16) ++ (List.range' 1120 16) ++ (List.range' 1136 16) ++ (List.range' 1152 16) ++ (List.range' 1168 16) ++ (List.range' 1184 16) ++ (List.range' 1200 16) ++ (List.range' 1216 16) ++ (List.range' 1232 16) ++ (List.range' 1248 16) ++ (List.range' 1264 16) ++ (List.range' 1280 16) ++ (List.range' 1296 16) ++ (List.range' 1312 16) ++ (List.range' 1328 16) ++ (List.range' 1344 16) ++ (List.range' 1360 16) ++ (List.range' 1376 16) ++ (List.range' 1392 16) ++ (List.range' 1408 16) ++ (List.range' 1424 16) ++ (List.range' 1440 16) ++ (List.range' 1456 16) ++ (List.range' 1472 16) ++ (List.range' 1488 16) ++ (List.range' 1504 16) ++ (List.range' 1520 16) ++ (List.range' 1536 16) ++ (List.range' 1552 16) ++ (List.range' 1568 16) ++ (List.range' 1584 16) ++ (List.range' 1600 16) ++ (List.range' 1616 16) ++ (List.range' 1632 16) ++ (List.range' 1648 16) ++ (List.range' 1664 16) ++ (List.range' 1680 16) ++ (List.range' 1696 16) ++ (List.range' 1712 16) ++ (List.range' 1728 16) ++ (List.range' 1744 16) ++ (List.range' 1760 16) ++ (List.range' 1776 16) ++ (List.range' 1792 16) ++ (List.range' 1808 16) ++ (List.range' 1824 16) ++ (List.range' 1840 16) ++ (List.range' 1856 16) ++ (List.range' 1872 16) ++ (List.range' 1888 16) ++ (List.range' 1904 16) ++ (List.range' 1920 16) ++ (List.range' 1936 16) ++ (List.range' 1952 16) ++ (List.range' 1968 16) ++ (List.range' 1984 16) ++ (List.range' 2000 16) ++ (List.range' 2016 16) ++ (List.range' 2032 16) ++ (List.range' 2048 16) ++ (List.range' 2064 16) ++ (List.range' 2080 16) ++ (List.range' 2096 16) ++ (List.range' 2112 16) ++ (List.range' 2128 16) ++ (List.range' 2144 16) ++ (List.range' 2160 16) ++ (List.range' 2176 16) ++ (List.range' 2192 16) ++ (List.range' 2208 16) ++ (List.range' 2224 16) ++ (List.range' 2240 16) ++ (List.range' 2256 16) ++ (List.range' 2272 16) ++ (List.range' 2288 16) ++ (List.range' 2304 16) ++ (List.range' 2320 16) ++ (List.range' 2336 16) ++ (List.range' 2352 16) ++ (List.range' 2368 16) ++ (List.range' 2384 16) ++ (List.range' 2400 16) ++ (List.range' 2416 16) ++ (List.range' 2432 16) ++ (List.range' 2448 16) ++ (List.range' 2464 16) ++ (List.range' 2480 16) ++ (List.range' 2496 16) ++ (List.range' 2512 16) ++ (List.range' 2528 16) ++ (List.range' 2544 16) ++ (List.range' 2560 16) ++ (List.range' 2576 16) ++ (List.range' 2592 16) ++ (List.range' 2608 16) ++ (List.range' 2624 16) ++ (List.range' 2640 16) ++ (List.range' 2656 16) ++ (List.range' 2672 16) ++ (List.range' 2688 16) ++ (List.range' 2704 16) ++ (List.range' 2720 16) ++ (List.range' 2736 16) ++ (List.range' 2752 16) ++ (List.range' 2768 16) ++ (List.range' 2784 16) ++ (List.range' 2800 16) ++ (List.range' 2816 16) ++ (List.range' 2832 16) ++ (List.range' 2848 16) ++ (List.range' 2864 16) ++ (List.range' 2880 16) ++ (List.range' 2896 16) ++ (List.range' 2912 16) ++ (List.range' 2928 16) ++ (List.range' 2944 16) ++ (List.range' 2960 16) ++ (List.range' 2976 16) ++ (List.range' 2992 16) ++ (List.range' 3008 16) ++ (List.range' 3024 16) ++ (List.range' 3040 16) ++ (List.range' 3056 16) ++ (List.range' 3072 16) ++ (List.range' 3088 16) ++ (List.range' 3104 16) ++ (List.range' 3120 16) ++ (List.range' 3136 16) ++ (List.range' 3152 16) ++ (List.range' 3168 16) ++ (List.range' 3184 16) ++ (List.range' 3200 16) ++ (List.range' 3216 16) ++ (List.range' 3232 16) ++ (List.range' 3248 16) ++ (List.range' 3264 16) ++ (List.range' 3280 16) ++ (List.range' 3296 16) ++ (List.range' 3312 16) ++ (List.range' 3328 16) ++ (List.range' 3344 16) ++ (List.range' 3360 16) ++ (List.range' 3376 16) ++ (List.range' 3392 16) ++ (List.range' 3408 16) ++ (List.range' 3424 16) ++ (List.range' 3440 16) ++ (List.range' 3456 16) ++ (List.range' 3472 16) ++ (List.range' 3488 16) ++ (List.range' 3504 16) ++ (List.range' 3520 16) ++ (List.range' 3536 16) ++ (List.range' 3552 16) ++ (List.range' 3568 16) ++ (List.range' 3584 16) ++ (List.range' 3600 16) ++ (List.range' 3616 16) ++ (List.range' 3632 16) ++ (List.range' 3648 16) ++ (List.range' 3664 16) ++ (List.range' 3680 16) ++ (List.range' 3696 16) ++ (List.range' 3712 16) ++ (List.range' 3728 16) ++ (List.range' 3744 12) := by decide +kernel
  have all : (List.range 3756).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720, allSeedsChunk736, allSeedsChunk752, allSeedsChunk768, allSeedsChunk784, allSeedsChunk800, allSeedsChunk816, allSeedsChunk832, allSeedsChunk848, allSeedsChunk864, allSeedsChunk880, allSeedsChunk896, allSeedsChunk912, allSeedsChunk928, allSeedsChunk944, allSeedsChunk960, allSeedsChunk976, allSeedsChunk992, allSeedsChunk1008, allSeedsChunk1024, allSeedsChunk1040, allSeedsChunk1056, allSeedsChunk1072, allSeedsChunk1088, allSeedsChunk1104, allSeedsChunk1120, allSeedsChunk1136, allSeedsChunk1152, allSeedsChunk1168, allSeedsChunk1184, allSeedsChunk1200, allSeedsChunk1216, allSeedsChunk1232, allSeedsChunk1248, allSeedsChunk1264, allSeedsChunk1280, allSeedsChunk1296, allSeedsChunk1312, allSeedsChunk1328, allSeedsChunk1344, allSeedsChunk1360, allSeedsChunk1376, allSeedsChunk1392, allSeedsChunk1408, allSeedsChunk1424, allSeedsChunk1440, allSeedsChunk1456, allSeedsChunk1472, allSeedsChunk1488, allSeedsChunk1504, allSeedsChunk1520, allSeedsChunk1536, allSeedsChunk1552, allSeedsChunk1568, allSeedsChunk1584, allSeedsChunk1600, allSeedsChunk1616, allSeedsChunk1632, allSeedsChunk1648, allSeedsChunk1664, allSeedsChunk1680, allSeedsChunk1696, allSeedsChunk1712, allSeedsChunk1728, allSeedsChunk1744, allSeedsChunk1760, allSeedsChunk1776, allSeedsChunk1792, allSeedsChunk1808, allSeedsChunk1824, allSeedsChunk1840, allSeedsChunk1856, allSeedsChunk1872, allSeedsChunk1888, allSeedsChunk1904, allSeedsChunk1920, allSeedsChunk1936, allSeedsChunk1952, allSeedsChunk1968, allSeedsChunk1984, allSeedsChunk2000, allSeedsChunk2016, allSeedsChunk2032, allSeedsChunk2048, allSeedsChunk2064, allSeedsChunk2080, allSeedsChunk2096, allSeedsChunk2112, allSeedsChunk2128, allSeedsChunk2144, allSeedsChunk2160, allSeedsChunk2176, allSeedsChunk2192, allSeedsChunk2208, allSeedsChunk2224, allSeedsChunk2240, allSeedsChunk2256, allSeedsChunk2272, allSeedsChunk2288, allSeedsChunk2304, allSeedsChunk2320, allSeedsChunk2336, allSeedsChunk2352, allSeedsChunk2368, allSeedsChunk2384, allSeedsChunk2400, allSeedsChunk2416, allSeedsChunk2432, allSeedsChunk2448, allSeedsChunk2464, allSeedsChunk2480, allSeedsChunk2496, allSeedsChunk2512, allSeedsChunk2528, allSeedsChunk2544, allSeedsChunk2560, allSeedsChunk2576, allSeedsChunk2592, allSeedsChunk2608, allSeedsChunk2624, allSeedsChunk2640, allSeedsChunk2656, allSeedsChunk2672, allSeedsChunk2688, allSeedsChunk2704, allSeedsChunk2720, allSeedsChunk2736, allSeedsChunk2752, allSeedsChunk2768, allSeedsChunk2784, allSeedsChunk2800, allSeedsChunk2816, allSeedsChunk2832, allSeedsChunk2848, allSeedsChunk2864, allSeedsChunk2880, allSeedsChunk2896, allSeedsChunk2912, allSeedsChunk2928, allSeedsChunk2944, allSeedsChunk2960, allSeedsChunk2976, allSeedsChunk2992, allSeedsChunk3008, allSeedsChunk3024, allSeedsChunk3040, allSeedsChunk3056, allSeedsChunk3072, allSeedsChunk3088, allSeedsChunk3104, allSeedsChunk3120, allSeedsChunk3136, allSeedsChunk3152, allSeedsChunk3168, allSeedsChunk3184, allSeedsChunk3200, allSeedsChunk3216, allSeedsChunk3232, allSeedsChunk3248, allSeedsChunk3264, allSeedsChunk3280, allSeedsChunk3296, allSeedsChunk3312, allSeedsChunk3328, allSeedsChunk3344, allSeedsChunk3360, allSeedsChunk3376, allSeedsChunk3392, allSeedsChunk3408, allSeedsChunk3424, allSeedsChunk3440, allSeedsChunk3456, allSeedsChunk3472, allSeedsChunk3488, allSeedsChunk3504, allSeedsChunk3520, allSeedsChunk3536, allSeedsChunk3552, allSeedsChunk3568, allSeedsChunk3584, allSeedsChunk3600, allSeedsChunk3616, allSeedsChunk3632, allSeedsChunk3648, allSeedsChunk3664, allSeedsChunk3680, allSeedsChunk3696, allSeedsChunk3712, allSeedsChunk3728, allSeedsChunk3744]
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
theorem allRupChunk168 : (List.range' 168 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk180 : (List.range' 180 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk192 : (List.range' 192 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk204 : (List.range' 204 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk216 : (List.range' 216 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk228 : (List.range' 228 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk240 : (List.range' 240 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk252 : (List.range' 252 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk264 : (List.range' 264 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk276 : (List.range' 276 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk288 : (List.range' 288 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk300 : (List.range' 300 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk312 : (List.range' 312 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk324 : (List.range' 324 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk336 : (List.range' 336 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk348 : (List.range' 348 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk360 : (List.range' 360 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk372 : (List.range' 372 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk384 : (List.range' 384 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk396 : (List.range' 396 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk408 : (List.range' 408 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk420 : (List.range' 420 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk432 : (List.range' 432 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk444 : (List.range' 444 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk456 : (List.range' 456 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk468 : (List.range' 468 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk480 : (List.range' 480 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk492 : (List.range' 492 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk504 : (List.range' 504 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk516 : (List.range' 516 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk528 : (List.range' 528 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk540 : (List.range' 540 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk552 : (List.range' 552 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk564 : (List.range' 564 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk576 : (List.range' 576 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk588 : (List.range' 588 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk600 : (List.range' 600 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk612 : (List.range' 612 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk624 : (List.range' 624 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 636) : testRup i = true := by
  have partition : List.range 636 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 12) ++ (List.range' 180 12) ++ (List.range' 192 12) ++ (List.range' 204 12) ++ (List.range' 216 12) ++ (List.range' 228 12) ++ (List.range' 240 12) ++ (List.range' 252 12) ++ (List.range' 264 12) ++ (List.range' 276 12) ++ (List.range' 288 12) ++ (List.range' 300 12) ++ (List.range' 312 12) ++ (List.range' 324 12) ++ (List.range' 336 12) ++ (List.range' 348 12) ++ (List.range' 360 12) ++ (List.range' 372 12) ++ (List.range' 384 12) ++ (List.range' 396 12) ++ (List.range' 408 12) ++ (List.range' 420 12) ++ (List.range' 432 12) ++ (List.range' 444 12) ++ (List.range' 456 12) ++ (List.range' 468 12) ++ (List.range' 480 12) ++ (List.range' 492 12) ++ (List.range' 504 12) ++ (List.range' 516 12) ++ (List.range' 528 12) ++ (List.range' 540 12) ++ (List.range' 552 12) ++ (List.range' 564 12) ++ (List.range' 576 12) ++ (List.range' 588 12) ++ (List.range' 600 12) ++ (List.range' 612 12) ++ (List.range' 624 12) := by decide +kernel
  have all : (List.range 636).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168, allRupChunk180, allRupChunk192, allRupChunk204, allRupChunk216, allRupChunk228, allRupChunk240, allRupChunk252, allRupChunk264, allRupChunk276, allRupChunk288, allRupChunk300, allRupChunk312, allRupChunk324, allRupChunk336, allRupChunk348, allRupChunk360, allRupChunk372, allRupChunk384, allRupChunk396, allRupChunk408, allRupChunk420, allRupChunk432, allRupChunk444, allRupChunk456, allRupChunk468, allRupChunk480, allRupChunk492, allRupChunk504, allRupChunk516, allRupChunk528, allRupChunk540, allRupChunk552, allRupChunk564, allRupChunk576, allRupChunk588, allRupChunk600, allRupChunk612, allRupChunk624]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 3756 4391 allSeeds
  · intro j lo hi
    have check := allRup (j-3756) (by omega)
    have e : 3756+(j-3756) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31066_aux

theorem PEqualNP.Outside.L_lib_31066 :
    let N : List (List ℕ) := [[1, 3], [2, 10], [0, 23], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [0, 2], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 36], [1, 37], [0, 1]]
    ∀ M : List (List ℕ), M.length = 38 →
      (∀ v : ℕ, v < 38 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 38 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 18 ∧ q 0 = 27 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31066_aux.verified M hM
