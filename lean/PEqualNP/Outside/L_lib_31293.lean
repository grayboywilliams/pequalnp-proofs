import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31293_aux
def base : List (List ℕ) := [[1, 3], [2, 22], [0, 34], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 2], [2, 23], [0, 24], [2, 25], [0, 26], [2, 27], [0, 28], [2, 29], [0, 30], [2, 31], [0, 32], [2, 33], [0, 2], [0, 35], [1, 36], [0, 37], [0, 1]]
def n : ℕ := 38
def s : ℕ := 12
def t : ℕ := 37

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
  [5, 45],
  [5, 47],
  [5, 49],
  [5, 51],
  [5, 53],
  [5, 55],
  [5, 57],
  [5, 59],
  [5, 61],
  [5, 63],
  [5, 65],
  [5, 67],
  [5, 75],
  [9, 13],
  [9, 15],
  [9, 17],
  [9, 19],
  [9, 21],
  [9, 23],
  [9, 25]
]

def rowsAtPart1 : Array (List ℕ) := #[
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
  [9, 53],
  [9, 55],
  [9, 57],
  [9, 59],
  [9, 61],
  [9, 63],
  [9, 65]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [9, 67],
  [9, 71],
  [11, 13],
  [11, 21],
  [11, 27],
  [11, 35],
  [11, 37],
  [11, 39],
  [11, 41],
  [11, 43],
  [11, 45],
  [11, 47],
  [11, 49],
  [11, 51],
  [11, 53],
  [11, 55],
  [11, 57],
  [11, 59],
  [11, 61],
  [11, 63]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [11, 65],
  [11, 67],
  [11, 69],
  [11, 71],
  [11, 75],
  [13, 15],
  [13, 17],
  [13, 19],
  [13, 21],
  [13, 23],
  [13, 25],
  [13, 27],
  [13, 29],
  [13, 31],
  [13, 33],
  [13, 35],
  [13, 45],
  [13, 47],
  [13, 49],
  [13, 51]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [13, 53],
  [13, 55],
  [13, 57],
  [13, 59],
  [13, 61],
  [13, 63],
  [13, 65],
  [13, 67],
  [13, 71],
  [15, 19],
  [15, 21],
  [15, 23],
  [15, 25],
  [15, 27],
  [15, 29],
  [15, 31],
  [15, 33],
  [15, 37],
  [15, 39],
  [15, 41]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [15, 43],
  [15, 45],
  [15, 47],
  [15, 49],
  [15, 51],
  [15, 53],
  [15, 55],
  [15, 57],
  [15, 59],
  [15, 61],
  [15, 63],
  [15, 65],
  [15, 67],
  [15, 71],
  [17, 27],
  [17, 37],
  [17, 39],
  [17, 41],
  [17, 43],
  [17, 45]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [17, 47],
  [17, 49],
  [17, 51],
  [17, 53],
  [17, 55],
  [17, 57],
  [17, 59],
  [17, 61],
  [17, 63],
  [17, 65],
  [17, 67],
  [17, 75],
  [19, 27],
  [19, 37],
  [19, 39],
  [19, 41],
  [19, 43],
  [19, 45],
  [19, 47],
  [19, 49]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [19, 51],
  [19, 53],
  [19, 55],
  [19, 57],
  [19, 59],
  [19, 61],
  [19, 63],
  [19, 65],
  [19, 67],
  [19, 75],
  [21, 27],
  [21, 37],
  [21, 39],
  [21, 41],
  [21, 43],
  [21, 45],
  [21, 47],
  [21, 49],
  [21, 51],
  [21, 53]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [21, 55],
  [21, 57],
  [21, 59],
  [21, 61],
  [21, 63],
  [21, 65],
  [21, 67],
  [21, 75],
  [23, 27],
  [23, 37],
  [23, 39],
  [23, 41],
  [23, 43],
  [23, 45],
  [23, 47],
  [23, 49],
  [23, 51],
  [23, 53],
  [23, 55],
  [23, 57]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [23, 59],
  [23, 61],
  [23, 63],
  [23, 65],
  [23, 67],
  [23, 75],
  [25, 27],
  [25, 37],
  [25, 39],
  [25, 41],
  [25, 43],
  [25, 45],
  [25, 47],
  [25, 49],
  [25, 51],
  [25, 53],
  [25, 55],
  [25, 57],
  [25, 59],
  [25, 61]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [25, 63],
  [25, 65],
  [25, 67],
  [25, 75],
  [27, 35],
  [27, 37],
  [27, 39],
  [27, 41],
  [27, 43],
  [27, 45],
  [27, 47],
  [27, 49],
  [27, 51],
  [27, 53],
  [27, 55],
  [27, 57],
  [27, 59],
  [27, 61],
  [27, 63],
  [27, 65]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [27, 67],
  [27, 75],
  [29, 37],
  [29, 39],
  [29, 41],
  [29, 43],
  [29, 45],
  [29, 47],
  [29, 49],
  [29, 51],
  [29, 53],
  [29, 55],
  [29, 57],
  [29, 59],
  [29, 61],
  [29, 63],
  [29, 65],
  [29, 67],
  [29, 69],
  [29, 75]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [31, 37],
  [31, 39],
  [31, 41],
  [31, 43],
  [31, 45],
  [31, 47],
  [31, 49],
  [31, 51],
  [31, 53],
  [31, 55],
  [31, 57],
  [31, 59],
  [31, 61],
  [31, 63],
  [31, 65],
  [31, 67],
  [31, 69],
  [31, 75],
  [33, 37],
  [33, 39]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [33, 41],
  [33, 43],
  [33, 45],
  [33, 47],
  [33, 49],
  [33, 51],
  [33, 53],
  [33, 55],
  [33, 57],
  [33, 59],
  [33, 61],
  [33, 63],
  [33, 65],
  [33, 67],
  [33, 69],
  [33, 75],
  [35, 37],
  [35, 39],
  [35, 41],
  [35, 43]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [35, 45],
  [35, 47],
  [35, 49],
  [35, 51],
  [35, 53],
  [35, 55],
  [35, 57],
  [35, 59],
  [35, 61],
  [35, 63],
  [35, 65],
  [35, 67],
  [35, 71],
  [35, 73],
  [35, 75],
  [37, 45],
  [37, 47],
  [37, 49],
  [37, 51],
  [37, 53]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [37, 55],
  [37, 57],
  [37, 59],
  [37, 61],
  [37, 63],
  [37, 65],
  [37, 67],
  [37, 71],
  [39, 45],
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
  [39, 67]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [39, 71],
  [41, 45],
  [41, 47],
  [41, 49],
  [41, 51],
  [41, 53],
  [41, 55],
  [41, 57],
  [41, 59],
  [41, 61],
  [41, 63],
  [41, 65],
  [41, 67],
  [41, 71],
  [43, 45],
  [43, 47],
  [43, 49],
  [43, 51],
  [43, 53],
  [43, 55]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [43, 57],
  [43, 59],
  [43, 61],
  [43, 63],
  [43, 65],
  [43, 67],
  [43, 71],
  [45, 69],
  [45, 71],
  [47, 69],
  [47, 71],
  [49, 57],
  [49, 59],
  [49, 61],
  [49, 69],
  [49, 71],
  [51, 57],
  [51, 59],
  [51, 61],
  [51, 69]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [51, 71],
  [53, 57],
  [53, 59],
  [53, 61],
  [53, 69],
  [53, 71],
  [55, 69],
  [55, 71],
  [57, 65],
  [57, 67],
  [57, 69],
  [57, 71],
  [59, 65],
  [59, 67],
  [59, 69],
  [59, 71],
  [61, 65],
  [61, 67],
  [61, 69],
  [61, 71]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [63, 69],
  [63, 71],
  [65, 69],
  [65, 71],
  [67, 69],
  [67, 71],
  [71, 75],
  [77, 89],
  [77, 97],
  [77, 99],
  [77, 101],
  [77, 103],
  [77, 105],
  [77, 107],
  [77, 109],
  [77, 111],
  [77, 113],
  [77, 145],
  [77, 147],
  [77, 149]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [83, 97],
  [83, 99],
  [83, 101],
  [83, 103],
  [83, 105],
  [83, 107],
  [83, 109],
  [83, 111],
  [83, 113],
  [83, 139],
  [83, 145],
  [83, 147],
  [83, 149],
  [85, 97],
  [85, 99],
  [85, 101],
  [85, 103],
  [85, 105],
  [85, 107],
  [85, 109]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [85, 111],
  [85, 113],
  [85, 139],
  [85, 145],
  [85, 147],
  [85, 149],
  [87, 139],
  [89, 93],
  [89, 95],
  [89, 97],
  [89, 99],
  [89, 101],
  [89, 105],
  [89, 107],
  [89, 109],
  [89, 111],
  [89, 129],
  [89, 131],
  [89, 133],
  [89, 139]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [89, 145],
  [91, 139],
  [93, 139],
  [93, 147],
  [93, 149],
  [95, 139],
  [95, 147],
  [95, 149],
  [97, 117],
  [97, 119],
  [97, 123],
  [97, 125],
  [97, 127],
  [97, 129],
  [97, 131],
  [97, 133],
  [97, 135],
  [97, 137],
  [97, 139],
  [97, 141]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [97, 143],
  [97, 147],
  [97, 149],
  [97, 151],
  [99, 123],
  [99, 125],
  [99, 127],
  [99, 129],
  [99, 131],
  [99, 133],
  [99, 135],
  [99, 137],
  [99, 139],
  [99, 141],
  [99, 143],
  [99, 149],
  [99, 151],
  [101, 111],
  [101, 117],
  [101, 123]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [101, 125],
  [101, 127],
  [101, 129],
  [101, 131],
  [101, 133],
  [101, 135],
  [101, 137],
  [101, 139],
  [101, 141],
  [101, 143],
  [101, 149],
  [101, 151],
  [103, 117],
  [103, 119],
  [103, 123],
  [103, 125],
  [103, 127],
  [103, 129],
  [103, 131],
  [103, 133]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [103, 135],
  [103, 137],
  [103, 139],
  [103, 141],
  [103, 143],
  [103, 145],
  [103, 147],
  [103, 149],
  [103, 151],
  [105, 111],
  [105, 123],
  [105, 125],
  [105, 127],
  [105, 129],
  [105, 131],
  [105, 133],
  [105, 135],
  [105, 137],
  [105, 139],
  [105, 141]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [105, 143],
  [105, 149],
  [105, 151],
  [107, 111],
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
  [107, 149],
  [107, 151],
  [109, 123],
  [109, 125],
  [109, 127]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [109, 129],
  [109, 131],
  [109, 133],
  [109, 135],
  [109, 137],
  [109, 139],
  [109, 141],
  [109, 143],
  [109, 149],
  [109, 151],
  [111, 117],
  [111, 119],
  [111, 123],
  [111, 125],
  [111, 127],
  [111, 129],
  [111, 131],
  [111, 133],
  [111, 135],
  [111, 137]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [111, 139],
  [111, 141],
  [111, 143],
  [111, 145],
  [111, 147],
  [111, 149],
  [111, 151],
  [113, 117],
  [113, 119],
  [113, 123],
  [113, 125],
  [113, 127],
  [113, 129],
  [113, 131],
  [113, 133],
  [113, 135],
  [113, 137],
  [113, 139],
  [113, 141],
  [113, 143]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [113, 145],
  [113, 147],
  [113, 149],
  [113, 151],
  [123, 139],
  [123, 145],
  [123, 147],
  [123, 149],
  [125, 139],
  [125, 145],
  [125, 147],
  [125, 149],
  [127, 145],
  [127, 147],
  [127, 149],
  [129, 145],
  [129, 147],
  [129, 149],
  [131, 145],
  [131, 147]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [131, 149],
  [133, 145],
  [133, 147],
  [133, 149],
  [135, 145],
  [135, 147],
  [135, 149],
  [137, 145],
  [137, 147],
  [137, 149],
  [139, 145],
  [139, 147],
  [139, 149],
  [141, 145],
  [141, 147],
  [141, 149],
  [143, 145],
  [143, 147],
  [143, 149],
  [145, 149]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [145, 151],
  [155, 159],
  [155, 161],
  [155, 163],
  [155, 165],
  [155, 167],
  [155, 169],
  [155, 171],
  [155, 173],
  [155, 175],
  [155, 177],
  [155, 179],
  [155, 181],
  [155, 183],
  [155, 185],
  [155, 187],
  [155, 189],
  [155, 191],
  [155, 193],
  [155, 195]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [155, 203],
  [155, 205],
  [155, 207],
  [155, 209],
  [155, 219],
  [155, 227],
  [159, 191],
  [159, 193],
  [159, 195],
  [159, 197],
  [159, 199],
  [159, 201],
  [159, 203],
  [159, 205],
  [159, 207],
  [159, 223],
  [159, 225],
  [159, 227],
  [161, 191],
  [161, 193]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [161, 197],
  [161, 199],
  [161, 201],
  [161, 203],
  [161, 205],
  [161, 207],
  [161, 223],
  [161, 225],
  [161, 227],
  [163, 191],
  [163, 193],
  [163, 197],
  [163, 199],
  [163, 201],
  [163, 203],
  [163, 205],
  [163, 207],
  [163, 223],
  [163, 225],
  [163, 227]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [165, 191],
  [165, 193],
  [165, 195],
  [165, 197],
  [165, 199],
  [165, 201],
  [165, 203],
  [165, 205],
  [165, 207],
  [165, 223],
  [165, 225],
  [165, 227],
  [167, 191],
  [167, 193],
  [167, 197],
  [167, 199],
  [167, 201],
  [167, 203],
  [167, 223],
  [167, 225]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [167, 227],
  [169, 191],
  [169, 193],
  [169, 195],
  [169, 197],
  [169, 199],
  [169, 201],
  [169, 203],
  [169, 205],
  [169, 207],
  [169, 223],
  [169, 225],
  [169, 227],
  [171, 197],
  [171, 199],
  [171, 223],
  [171, 225],
  [171, 227],
  [173, 195],
  [173, 197]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [173, 199],
  [173, 201],
  [173, 223],
  [173, 225],
  [173, 227],
  [175, 191],
  [175, 193],
  [175, 197],
  [175, 199],
  [175, 201],
  [175, 207],
  [175, 223],
  [175, 225],
  [175, 227],
  [177, 197],
  [177, 199],
  [177, 223],
  [177, 225],
  [177, 227],
  [179, 197]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [179, 199],
  [179, 223],
  [179, 225],
  [179, 227],
  [181, 197],
  [181, 199],
  [181, 223],
  [181, 225],
  [181, 227],
  [183, 197],
  [183, 199],
  [183, 223],
  [183, 225],
  [183, 227],
  [185, 197],
  [185, 199],
  [185, 223],
  [185, 225],
  [185, 227],
  [187, 197]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [187, 199],
  [187, 223],
  [187, 225],
  [187, 227],
  [189, 197],
  [189, 199],
  [189, 223],
  [189, 225],
  [189, 227],
  [191, 197],
  [191, 199],
  [191, 209],
  [191, 219],
  [191, 223],
  [191, 225],
  [191, 227],
  [193, 197],
  [193, 199],
  [193, 209],
  [193, 219]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [193, 223],
  [193, 225],
  [193, 227],
  [195, 197],
  [195, 199],
  [195, 205],
  [195, 207],
  [195, 209],
  [195, 211],
  [195, 213],
  [195, 215],
  [195, 217],
  [195, 219],
  [195, 223],
  [195, 225],
  [195, 227],
  [197, 203],
  [197, 205],
  [197, 207],
  [197, 209]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [197, 219],
  [197, 225],
  [199, 203],
  [199, 205],
  [199, 207],
  [199, 209],
  [199, 219],
  [199, 225],
  [201, 207],
  [201, 209],
  [201, 211],
  [201, 219],
  [203, 207],
  [203, 209],
  [203, 211],
  [203, 213],
  [203, 215],
  [203, 217],
  [203, 219],
  [203, 223]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [203, 225],
  [203, 227],
  [205, 207],
  [205, 209],
  [205, 211],
  [205, 219],
  [205, 223],
  [205, 225],
  [205, 227],
  [207, 209],
  [207, 219],
  [207, 223],
  [207, 225],
  [207, 227],
  [209, 223],
  [209, 225],
  [209, 227],
  [219, 223],
  [219, 225],
  [219, 227]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [233, 239],
  [233, 247],
  [233, 249],
  [233, 251],
  [233, 253],
  [233, 255],
  [233, 257],
  [233, 259],
  [233, 261],
  [233, 263],
  [233, 273],
  [233, 275],
  [233, 277],
  [233, 279],
  [233, 281],
  [233, 283],
  [233, 285],
  [233, 287],
  [233, 289],
  [233, 291]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [233, 293],
  [233, 295],
  [233, 299],
  [239, 241],
  [239, 243],
  [239, 245],
  [239, 247],
  [239, 249],
  [239, 251],
  [239, 253],
  [239, 255],
  [239, 257],
  [239, 259],
  [239, 261],
  [239, 263],
  [239, 265],
  [239, 267],
  [239, 269],
  [239, 271],
  [239, 273]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [239, 275],
  [239, 277],
  [239, 279],
  [239, 281],
  [239, 283],
  [239, 285],
  [239, 287],
  [239, 289],
  [239, 291],
  [239, 293],
  [239, 295],
  [239, 297],
  [239, 299],
  [239, 301],
  [239, 303],
  [241, 263],
  [241, 273],
  [241, 275],
  [241, 277],
  [241, 279]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [241, 281],
  [241, 283],
  [241, 285],
  [241, 287],
  [241, 289],
  [241, 291],
  [241, 293],
  [241, 295],
  [243, 273],
  [243, 275],
  [243, 277],
  [243, 279],
  [243, 281],
  [243, 283],
  [243, 285],
  [243, 287],
  [243, 289],
  [243, 291],
  [243, 293],
  [243, 295]
]

def rowsAtPart46 : Array (List ℕ) := #[
  [245, 273],
  [245, 275],
  [245, 277],
  [245, 279],
  [245, 281],
  [245, 283],
  [245, 285],
  [245, 287],
  [245, 289],
  [245, 291],
  [245, 293],
  [245, 295],
  [247, 263],
  [247, 271],
  [247, 273],
  [247, 275],
  [247, 277],
  [247, 279],
  [247, 281],
  [247, 283]
]

def rowsAtPart47 : Array (List ℕ) := #[
  [247, 285],
  [247, 287],
  [247, 289],
  [247, 291],
  [247, 293],
  [247, 295],
  [247, 303],
  [249, 271],
  [249, 273],
  [249, 275],
  [249, 277],
  [249, 279],
  [249, 281],
  [249, 283],
  [249, 285],
  [249, 287],
  [249, 289],
  [249, 291],
  [249, 293],
  [249, 295]
]

def rowsAtPart48 : Array (List ℕ) := #[
  [249, 303],
  [251, 271],
  [251, 273],
  [251, 275],
  [251, 277],
  [251, 279],
  [251, 281],
  [251, 283],
  [251, 285],
  [251, 287],
  [251, 289],
  [251, 291],
  [251, 293],
  [251, 295],
  [251, 303],
  [253, 263],
  [253, 271],
  [253, 273],
  [253, 275],
  [253, 277]
]

def rowsAtPart49 : Array (List ℕ) := #[
  [253, 279],
  [253, 281],
  [253, 283],
  [253, 285],
  [253, 287],
  [253, 289],
  [253, 291],
  [253, 293],
  [253, 295],
  [253, 303],
  [255, 263],
  [255, 271],
  [255, 273],
  [255, 275],
  [255, 277],
  [255, 279],
  [255, 281],
  [255, 283],
  [255, 285],
  [255, 287]
]

def rowsAtPart50 : Array (List ℕ) := #[
  [255, 289],
  [255, 291],
  [255, 293],
  [255, 295],
  [255, 303],
  [257, 271],
  [257, 273],
  [257, 275],
  [257, 277],
  [257, 279],
  [257, 281],
  [257, 283],
  [257, 285],
  [257, 287],
  [257, 289],
  [257, 291],
  [257, 293],
  [257, 295],
  [257, 303],
  [259, 271]
]

def rowsAtPart51 : Array (List ℕ) := #[
  [259, 273],
  [259, 275],
  [259, 277],
  [259, 279],
  [259, 281],
  [259, 283],
  [259, 285],
  [259, 287],
  [259, 289],
  [259, 291],
  [259, 293],
  [259, 295],
  [259, 303],
  [261, 263],
  [261, 271],
  [261, 273],
  [261, 275],
  [261, 277],
  [261, 279],
  [261, 281]
]

def rowsAtPart52 : Array (List ℕ) := #[
  [261, 283],
  [261, 285],
  [261, 287],
  [261, 289],
  [261, 291],
  [261, 293],
  [261, 295],
  [261, 303],
  [263, 271],
  [263, 273],
  [263, 275],
  [263, 277],
  [263, 279],
  [263, 281],
  [263, 283],
  [263, 285],
  [263, 287],
  [263, 289],
  [263, 291],
  [263, 293]
]

def rowsAtPart53 : Array (List ℕ) := #[
  [263, 295],
  [263, 303],
  [265, 273],
  [265, 275],
  [265, 277],
  [265, 279],
  [265, 281],
  [265, 283],
  [265, 285],
  [265, 287],
  [265, 289],
  [265, 291],
  [265, 293],
  [265, 295],
  [267, 273],
  [267, 275],
  [267, 277],
  [267, 279],
  [267, 281],
  [267, 283]
]

def rowsAtPart54 : Array (List ℕ) := #[
  [267, 285],
  [267, 287],
  [267, 289],
  [267, 291],
  [267, 293],
  [267, 295],
  [269, 273],
  [269, 275],
  [269, 277],
  [269, 279],
  [269, 281],
  [269, 283],
  [269, 285],
  [269, 287],
  [269, 289],
  [269, 291],
  [269, 293],
  [269, 295],
  [271, 273],
  [271, 275]
]

def rowsAtPart55 : Array (List ℕ) := #[
  [271, 277],
  [271, 279],
  [271, 281],
  [271, 283],
  [271, 285],
  [271, 287],
  [271, 289],
  [271, 291],
  [271, 293],
  [271, 295],
  [271, 299],
  [273, 275],
  [273, 277],
  [273, 279],
  [273, 281],
  [273, 283],
  [273, 293],
  [273, 295],
  [273, 297],
  [273, 299]
]

def rowsAtPart56 : Array (List ℕ) := #[
  [275, 283],
  [275, 297],
  [275, 299],
  [277, 283],
  [277, 297],
  [277, 299],
  [279, 283],
  [279, 297],
  [279, 299],
  [281, 283],
  [281, 297],
  [281, 299],
  [283, 293],
  [283, 295],
  [283, 297],
  [283, 299],
  [285, 297],
  [285, 299],
  [287, 297],
  [287, 299]
]

def rowsAtPart57 : Array (List ℕ) := #[
  [289, 297],
  [289, 299],
  [291, 297],
  [291, 299],
  [293, 297],
  [293, 299],
  [295, 297],
  [295, 299],
  [299, 303],
  [305, 307],
  [305, 317],
  [305, 319],
  [305, 321],
  [305, 323],
  [305, 325],
  [305, 327],
  [305, 329],
  [305, 331],
  [305, 333],
  [305, 335]
]

def rowsAtPart58 : Array (List ℕ) := #[
  [305, 337],
  [305, 339],
  [305, 341],
  [305, 343],
  [305, 345],
  [305, 347],
  [305, 349],
  [305, 351],
  [305, 353],
  [305, 355],
  [305, 357],
  [305, 369],
  [305, 371],
  [305, 373],
  [305, 375],
  [307, 311],
  [307, 377],
  [311, 317],
  [311, 319],
  [311, 321]
]

def rowsAtPart59 : Array (List ℕ) := #[
  [311, 323],
  [311, 325],
  [311, 327],
  [311, 329],
  [311, 331],
  [311, 333],
  [311, 335],
  [311, 337],
  [311, 339],
  [311, 341],
  [311, 343],
  [311, 345],
  [311, 347],
  [311, 349],
  [311, 351],
  [311, 353],
  [311, 355],
  [311, 357],
  [311, 369],
  [311, 371]
]

def rowsAtPart60 : Array (List ℕ) := #[
  [311, 373],
  [311, 375],
  [317, 319],
  [317, 321],
  [317, 323],
  [317, 325],
  [317, 327],
  [317, 329],
  [317, 331],
  [317, 333],
  [317, 335],
  [317, 337],
  [317, 339],
  [317, 341],
  [317, 343],
  [317, 345],
  [317, 347],
  [317, 373],
  [317, 375],
  [317, 377]
]

def rowsAtPart61 : Array (List ℕ) := #[
  [317, 379],
  [319, 341],
  [319, 343],
  [319, 345],
  [319, 347],
  [319, 373],
  [319, 377],
  [319, 379],
  [321, 341],
  [321, 343],
  [321, 345],
  [321, 347],
  [321, 373],
  [321, 377],
  [321, 379],
  [323, 341],
  [323, 343],
  [323, 345],
  [323, 347],
  [323, 373]
]

def rowsAtPart62 : Array (List ℕ) := #[
  [323, 377],
  [323, 379],
  [325, 341],
  [325, 343],
  [325, 345],
  [325, 347],
  [325, 373],
  [325, 377],
  [325, 379],
  [327, 341],
  [327, 343],
  [327, 345],
  [327, 347],
  [327, 373],
  [327, 377],
  [327, 379],
  [329, 341],
  [329, 343],
  [329, 345],
  [329, 347]
]

def rowsAtPart63 : Array (List ℕ) := #[
  [329, 373],
  [329, 377],
  [329, 379],
  [331, 341],
  [331, 343],
  [331, 345],
  [331, 347],
  [331, 373],
  [331, 377],
  [331, 379],
  [333, 341],
  [333, 343],
  [333, 345],
  [333, 347],
  [333, 373],
  [333, 377],
  [333, 379],
  [335, 341],
  [335, 343],
  [335, 345]
]

def rowsAtPart64 : Array (List ℕ) := #[
  [335, 347],
  [335, 373],
  [335, 377],
  [335, 379],
  [337, 341],
  [337, 343],
  [337, 345],
  [337, 347],
  [337, 373],
  [337, 377],
  [337, 379],
  [339, 343],
  [339, 373],
  [339, 377],
  [341, 373],
  [341, 375],
  [341, 377],
  [343, 375],
  [345, 373],
  [345, 375]
]

def rowsAtPart65 : Array (List ℕ) := #[
  [345, 377],
  [347, 373],
  [347, 375],
  [347, 377],
  [349, 377],
  [351, 377],
  [353, 377],
  [355, 377],
  [357, 377],
  [369, 377],
  [371, 377],
  [373, 375],
  [375, 377],
  [375, 379],
  [385, 389],
  [385, 425],
  [385, 427],
  [385, 429],
  [385, 431],
  [385, 433]
]

def rowsAtPart66 : Array (List ℕ) := #[
  [385, 435],
  [385, 437],
  [385, 439],
  [385, 441],
  [385, 443],
  [385, 445],
  [385, 447],
  [385, 455],
  [389, 395],
  [389, 397],
  [389, 399],
  [389, 401],
  [389, 403],
  [389, 405],
  [389, 407],
  [389, 409],
  [389, 411],
  [389, 413],
  [389, 415],
  [389, 417]
]

def rowsAtPart67 : Array (List ℕ) := #[
  [389, 419],
  [389, 421],
  [389, 423],
  [389, 449],
  [389, 451],
  [395, 397],
  [395, 399],
  [395, 401],
  [395, 403],
  [395, 405],
  [395, 407],
  [395, 409],
  [395, 411],
  [395, 413],
  [395, 415],
  [395, 417],
  [395, 419],
  [395, 421],
  [395, 423],
  [395, 425]
]

def rowsAtPart68 : Array (List ℕ) := #[
  [395, 427],
  [395, 429],
  [395, 431],
  [395, 433],
  [395, 435],
  [395, 437],
  [395, 439],
  [395, 441],
  [395, 443],
  [395, 445],
  [395, 447],
  [395, 449],
  [395, 451],
  [395, 453],
  [395, 455],
  [397, 425],
  [397, 427],
  [397, 429],
  [397, 431],
  [397, 433]
]

def rowsAtPart69 : Array (List ℕ) := #[
  [397, 435],
  [397, 437],
  [397, 439],
  [397, 441],
  [397, 443],
  [397, 445],
  [397, 447],
  [397, 453],
  [397, 455],
  [399, 415],
  [399, 417],
  [399, 425],
  [399, 427],
  [399, 429],
  [399, 431],
  [399, 433],
  [399, 435],
  [399, 437],
  [399, 439],
  [399, 441]
]

def rowsAtPart70 : Array (List ℕ) := #[
  [399, 443],
  [399, 445],
  [399, 447],
  [399, 451],
  [399, 453],
  [399, 455],
  [401, 425],
  [401, 427],
  [401, 429],
  [401, 431],
  [401, 433],
  [401, 435],
  [401, 437],
  [401, 439],
  [401, 441],
  [401, 443],
  [401, 445],
  [401, 447],
  [401, 455],
  [403, 425]
]

def rowsAtPart71 : Array (List ℕ) := #[
  [403, 427],
  [403, 429],
  [403, 431],
  [403, 433],
  [403, 435],
  [403, 437],
  [403, 439],
  [403, 441],
  [403, 443],
  [403, 445],
  [403, 447],
  [403, 455],
  [405, 425],
  [405, 427],
  [405, 429],
  [405, 431],
  [405, 433],
  [405, 435],
  [405, 437],
  [405, 439]
]

def rowsAtPart72 : Array (List ℕ) := #[
  [405, 441],
  [405, 443],
  [405, 445],
  [405, 447],
  [405, 455],
  [407, 425],
  [407, 427],
  [407, 429],
  [407, 431],
  [407, 433],
  [407, 435],
  [407, 437],
  [407, 439],
  [407, 441],
  [407, 443],
  [407, 445],
  [407, 447],
  [407, 455],
  [409, 425],
  [409, 427]
]

def rowsAtPart73 : Array (List ℕ) := #[
  [409, 429],
  [409, 431],
  [409, 433],
  [409, 435],
  [409, 437],
  [409, 439],
  [409, 441],
  [409, 443],
  [409, 445],
  [409, 447],
  [409, 455],
  [411, 425],
  [411, 427],
  [411, 429],
  [411, 431],
  [411, 433],
  [411, 435],
  [411, 437],
  [411, 439],
  [411, 441]
]

def rowsAtPart74 : Array (List ℕ) := #[
  [411, 443],
  [411, 445],
  [411, 447],
  [411, 455],
  [413, 425],
  [413, 427],
  [413, 429],
  [413, 431],
  [413, 433],
  [413, 435],
  [413, 437],
  [413, 439],
  [413, 441],
  [413, 443],
  [413, 445],
  [413, 447],
  [413, 455],
  [415, 425],
  [415, 427],
  [415, 429]
]

def rowsAtPart75 : Array (List ℕ) := #[
  [415, 431],
  [415, 433],
  [415, 435],
  [415, 437],
  [415, 439],
  [415, 441],
  [415, 443],
  [415, 445],
  [415, 447],
  [415, 455],
  [417, 425],
  [417, 427],
  [417, 429],
  [417, 431],
  [417, 433],
  [417, 435],
  [417, 437],
  [417, 439],
  [417, 441],
  [417, 443]
]

def rowsAtPart76 : Array (List ℕ) := #[
  [417, 445],
  [417, 447],
  [417, 455],
  [419, 425],
  [419, 427],
  [419, 429],
  [419, 431],
  [419, 433],
  [419, 435],
  [419, 437],
  [419, 439],
  [419, 441],
  [419, 443],
  [419, 445],
  [419, 447],
  [419, 455],
  [421, 425],
  [421, 427],
  [421, 429],
  [421, 431]
]

def rowsAtPart77 : Array (List ℕ) := #[
  [421, 433],
  [421, 435],
  [421, 437],
  [421, 439],
  [421, 441],
  [421, 443],
  [421, 445],
  [421, 447],
  [421, 455],
  [423, 425],
  [423, 427],
  [423, 429],
  [423, 431],
  [423, 433],
  [423, 435],
  [423, 437],
  [423, 439],
  [423, 441],
  [423, 443],
  [423, 445]
]

def rowsAtPart78 : Array (List ℕ) := #[
  [423, 447],
  [423, 455],
  [425, 431],
  [425, 433],
  [425, 435],
  [425, 437],
  [425, 439],
  [425, 441],
  [425, 449],
  [425, 451],
  [427, 433],
  [427, 435],
  [427, 437],
  [427, 439],
  [427, 441],
  [427, 449],
  [427, 451],
  [429, 431],
  [429, 433],
  [429, 435]
]

def rowsAtPart79 : Array (List ℕ) := #[
  [429, 437],
  [429, 439],
  [429, 441],
  [429, 443],
  [429, 445],
  [429, 447],
  [429, 449],
  [429, 451],
  [431, 437],
  [431, 439],
  [431, 441],
  [431, 443],
  [431, 445],
  [431, 447],
  [431, 449],
  [431, 451],
  [433, 437],
  [433, 439],
  [433, 441],
  [433, 443]
]

def rowsAtPart80 : Array (List ℕ) := #[
  [433, 445],
  [433, 447],
  [433, 449],
  [433, 451],
  [435, 445],
  [435, 447],
  [435, 449],
  [435, 451],
  [437, 445],
  [437, 447],
  [437, 449],
  [437, 451],
  [439, 445],
  [439, 447],
  [439, 449],
  [439, 451],
  [441, 445],
  [441, 447],
  [441, 449],
  [441, 451]
]

def rowsAtPart81 : Array (List ℕ) := #[
  [443, 449],
  [443, 451],
  [445, 449],
  [445, 451],
  [447, 449],
  [447, 451],
  [449, 455],
  [451, 455],
  [457, 459],
  [457, 473],
  [457, 475],
  [457, 477],
  [457, 479],
  [457, 481],
  [457, 483],
  [457, 485],
  [457, 487],
  [457, 489],
  [457, 491],
  [457, 493]
]

def rowsAtPart82 : Array (List ℕ) := #[
  [457, 495],
  [457, 497],
  [457, 499],
  [457, 501],
  [457, 503],
  [457, 505],
  [457, 507],
  [457, 509],
  [457, 521],
  [457, 523],
  [457, 525],
  [457, 527],
  [459, 463],
  [459, 467],
  [459, 529],
  [459, 531],
  [463, 473],
  [463, 475],
  [463, 477],
  [463, 479]
]

def rowsAtPart83 : Array (List ℕ) := #[
  [463, 481],
  [463, 483],
  [463, 485],
  [463, 487],
  [463, 489],
  [463, 491],
  [463, 493],
  [463, 495],
  [463, 497],
  [463, 499],
  [463, 501],
  [463, 503],
  [463, 505],
  [463, 507],
  [463, 509],
  [463, 521],
  [463, 523],
  [463, 525],
  [463, 527],
  [467, 473]
]

def rowsAtPart84 : Array (List ℕ) := #[
  [467, 475],
  [467, 477],
  [467, 479],
  [467, 481],
  [467, 483],
  [467, 485],
  [467, 487],
  [467, 489],
  [467, 491],
  [467, 493],
  [467, 495],
  [467, 497],
  [467, 499],
  [467, 501],
  [467, 503],
  [467, 505],
  [467, 507],
  [467, 509],
  [467, 521],
  [467, 523]
]

def rowsAtPart85 : Array (List ℕ) := #[
  [467, 525],
  [467, 527],
  [473, 475],
  [473, 477],
  [473, 479],
  [473, 481],
  [473, 483],
  [473, 485],
  [473, 487],
  [473, 489],
  [473, 491],
  [473, 493],
  [473, 495],
  [473, 497],
  [473, 499],
  [473, 525],
  [473, 527],
  [473, 529],
  [473, 531],
  [475, 493]
]

def rowsAtPart86 : Array (List ℕ) := #[
  [475, 495],
  [475, 497],
  [475, 499],
  [475, 525],
  [475, 529],
  [475, 531],
  [477, 493],
  [477, 495],
  [477, 497],
  [477, 499],
  [477, 525],
  [477, 529],
  [477, 531],
  [479, 493],
  [479, 495],
  [479, 497],
  [479, 499],
  [479, 525],
  [479, 529],
  [479, 531]
]

def rowsAtPart87 : Array (List ℕ) := #[
  [481, 493],
  [481, 495],
  [481, 497],
  [481, 499],
  [481, 525],
  [481, 529],
  [481, 531],
  [483, 493],
  [483, 495],
  [483, 497],
  [483, 499],
  [483, 529],
  [483, 531],
  [485, 493],
  [485, 495],
  [485, 497],
  [485, 499],
  [485, 529],
  [485, 531],
  [487, 493]
]

def rowsAtPart88 : Array (List ℕ) := #[
  [487, 495],
  [487, 497],
  [487, 499],
  [487, 529],
  [487, 531],
  [489, 493],
  [489, 495],
  [489, 497],
  [489, 499],
  [489, 529],
  [489, 531],
  [491, 495],
  [491, 497],
  [491, 499],
  [491, 525],
  [491, 529],
  [491, 531],
  [493, 495],
  [493, 497],
  [493, 499]
]

def rowsAtPart89 : Array (List ℕ) := #[
  [493, 525],
  [493, 529],
  [493, 531],
  [495, 525],
  [495, 529],
  [495, 531],
  [497, 525],
  [497, 529],
  [497, 531],
  [499, 525],
  [499, 529],
  [499, 531],
  [501, 529],
  [501, 531],
  [503, 529],
  [503, 531],
  [505, 529],
  [505, 531],
  [507, 529],
  [507, 531]
]

def rowsAtPart90 : Array (List ℕ) := #[
  [509, 529],
  [509, 531],
  [521, 529],
  [521, 531],
  [523, 529],
  [523, 531],
  [525, 529],
  [525, 531],
  [527, 529],
  [527, 531],
  [537, 541],
  [537, 545],
  [537, 575],
  [537, 577],
  [537, 579],
  [537, 581],
  [537, 583],
  [537, 585],
  [537, 587],
  [537, 589]
]

def rowsAtPart91 : Array (List ℕ) := #[
  [537, 591],
  [537, 593],
  [537, 595],
  [537, 597],
  [537, 599],
  [537, 607],
  [541, 551],
  [541, 553],
  [541, 555],
  [541, 557],
  [541, 559],
  [541, 561],
  [541, 563],
  [541, 565],
  [541, 567],
  [541, 569],
  [541, 571],
  [541, 573],
  [541, 575],
  [541, 601]
]

def rowsAtPart92 : Array (List ℕ) := #[
  [541, 603],
  [545, 551],
  [545, 553],
  [545, 555],
  [545, 557],
  [545, 559],
  [545, 561],
  [545, 563],
  [545, 565],
  [545, 567],
  [545, 569],
  [545, 571],
  [545, 573],
  [545, 575],
  [545, 577],
  [545, 597],
  [545, 599],
  [545, 601],
  [545, 603],
  [551, 553]
]

def rowsAtPart93 : Array (List ℕ) := #[
  [551, 555],
  [551, 557],
  [551, 559],
  [551, 561],
  [551, 563],
  [551, 565],
  [551, 567],
  [551, 569],
  [551, 571],
  [551, 573],
  [551, 575],
  [551, 577],
  [551, 579],
  [551, 581],
  [551, 583],
  [551, 585],
  [551, 587],
  [551, 589],
  [551, 591],
  [551, 593]
]

def rowsAtPart94 : Array (List ℕ) := #[
  [551, 595],
  [551, 597],
  [551, 599],
  [551, 601],
  [551, 603],
  [551, 605],
  [551, 607],
  [553, 567],
  [553, 571],
  [553, 573],
  [553, 575],
  [553, 577],
  [553, 579],
  [553, 581],
  [553, 583],
  [553, 585],
  [553, 587],
  [553, 589],
  [553, 591],
  [553, 593]
]

def rowsAtPart95 : Array (List ℕ) := #[
  [553, 595],
  [553, 597],
  [553, 599],
  [553, 601],
  [553, 603],
  [553, 605],
  [553, 607],
  [555, 571],
  [555, 573],
  [555, 575],
  [555, 577],
  [555, 579],
  [555, 581],
  [555, 583],
  [555, 585],
  [555, 587],
  [555, 589],
  [555, 591],
  [555, 593],
  [555, 595]
]

def rowsAtPart96 : Array (List ℕ) := #[
  [555, 597],
  [555, 599],
  [555, 607],
  [557, 571],
  [557, 573],
  [557, 575],
  [557, 577],
  [557, 579],
  [557, 581],
  [557, 583],
  [557, 585],
  [557, 587],
  [557, 589],
  [557, 591],
  [557, 593],
  [557, 595],
  [557, 597],
  [557, 599],
  [557, 607],
  [559, 571]
]

def rowsAtPart97 : Array (List ℕ) := #[
  [559, 573],
  [559, 575],
  [559, 577],
  [559, 579],
  [559, 581],
  [559, 583],
  [559, 585],
  [559, 587],
  [559, 589],
  [559, 591],
  [559, 593],
  [559, 595],
  [559, 597],
  [559, 599],
  [559, 607],
  [561, 571],
  [561, 573],
  [561, 575],
  [561, 577],
  [561, 579]
]

def rowsAtPart98 : Array (List ℕ) := #[
  [561, 581],
  [561, 583],
  [561, 585],
  [561, 587],
  [561, 589],
  [561, 591],
  [561, 593],
  [561, 595],
  [561, 597],
  [561, 599],
  [561, 607],
  [563, 571],
  [563, 573],
  [563, 575],
  [563, 577],
  [563, 579],
  [563, 581],
  [563, 583],
  [563, 585],
  [563, 587]
]

def rowsAtPart99 : Array (List ℕ) := #[
  [563, 589],
  [563, 591],
  [563, 593],
  [563, 595],
  [563, 597],
  [563, 599],
  [563, 607],
  [565, 571],
  [565, 573],
  [565, 575],
  [565, 577],
  [565, 579],
  [565, 581],
  [565, 583],
  [565, 585],
  [565, 587],
  [565, 589],
  [565, 591],
  [565, 593],
  [565, 595]
]

def rowsAtPart100 : Array (List ℕ) := #[
  [565, 597],
  [565, 599],
  [565, 607],
  [567, 571],
  [567, 573],
  [567, 575],
  [567, 577],
  [567, 579],
  [567, 581],
  [567, 583],
  [567, 585],
  [567, 587],
  [567, 589],
  [567, 591],
  [567, 593],
  [567, 595],
  [567, 597],
  [567, 599],
  [567, 601],
  [567, 603]
]

def rowsAtPart101 : Array (List ℕ) := #[
  [567, 605],
  [567, 607],
  [569, 577],
  [569, 579],
  [569, 581],
  [569, 583],
  [569, 585],
  [569, 587],
  [569, 589],
  [569, 591],
  [569, 593],
  [569, 595],
  [569, 597],
  [569, 599],
  [569, 607],
  [571, 577],
  [571, 579],
  [571, 581],
  [571, 583],
  [571, 585]
]

def rowsAtPart102 : Array (List ℕ) := #[
  [571, 587],
  [571, 589],
  [571, 591],
  [571, 593],
  [571, 595],
  [571, 597],
  [571, 599],
  [571, 603],
  [571, 607],
  [573, 577],
  [573, 579],
  [573, 581],
  [573, 583],
  [573, 585],
  [573, 587],
  [573, 589],
  [573, 591],
  [573, 593],
  [573, 595],
  [573, 597]
]

def rowsAtPart103 : Array (List ℕ) := #[
  [573, 599],
  [573, 603],
  [573, 607],
  [575, 577],
  [575, 579],
  [575, 581],
  [575, 583],
  [575, 585],
  [575, 587],
  [575, 589],
  [575, 591],
  [575, 593],
  [575, 595],
  [575, 597],
  [575, 599],
  [575, 603],
  [575, 607],
  [577, 581],
  [577, 583],
  [577, 585]
]

def rowsAtPart104 : Array (List ℕ) := #[
  [577, 587],
  [577, 589],
  [577, 591],
  [577, 593],
  [577, 601],
  [577, 603],
  [577, 607],
  [579, 581],
  [579, 583],
  [579, 585],
  [579, 587],
  [579, 589],
  [579, 591],
  [579, 593],
  [579, 601],
  [579, 603],
  [581, 583],
  [581, 585],
  [581, 587],
  [581, 589]
]

def rowsAtPart105 : Array (List ℕ) := #[
  [581, 591],
  [581, 593],
  [581, 595],
  [581, 597],
  [581, 599],
  [581, 601],
  [581, 603],
  [581, 607],
  [583, 585],
  [583, 587],
  [583, 589],
  [583, 591],
  [583, 593],
  [583, 595],
  [583, 597],
  [583, 599],
  [583, 601],
  [583, 603],
  [583, 607],
  [585, 589]
]

def rowsAtPart106 : Array (List ℕ) := #[
  [585, 591],
  [585, 593],
  [585, 595],
  [585, 597],
  [585, 599],
  [585, 601],
  [585, 603],
  [585, 607],
  [587, 595],
  [587, 597],
  [587, 599],
  [587, 601],
  [587, 603],
  [589, 595],
  [589, 597],
  [589, 599],
  [589, 601],
  [589, 603],
  [591, 595],
  [591, 597]
]

def rowsAtPart107 : Array (List ℕ) := #[
  [591, 599],
  [591, 601],
  [591, 603],
  [593, 595],
  [593, 597],
  [593, 599],
  [593, 601],
  [593, 603],
  [595, 601],
  [595, 603],
  [597, 601],
  [597, 603],
  [597, 607],
  [599, 601],
  [599, 603],
  [599, 607],
  [601, 607],
  [603, 607],
  [609, 611],
  [609, 629]
]

def rowsAtPart108 : Array (List ℕ) := #[
  [609, 631],
  [609, 633],
  [609, 635],
  [609, 637],
  [609, 639],
  [609, 641],
  [609, 643],
  [609, 645],
  [609, 647],
  [609, 649],
  [609, 651],
  [609, 653],
  [609, 655],
  [609, 657],
  [609, 659],
  [609, 661],
  [609, 673],
  [609, 675],
  [609, 677],
  [609, 679]
]

def rowsAtPart109 : Array (List ℕ) := #[
  [611, 615],
  [611, 619],
  [611, 623],
  [611, 683],
  [615, 629],
  [615, 631],
  [615, 633],
  [615, 635],
  [615, 637],
  [615, 639],
  [615, 641],
  [615, 643],
  [615, 645],
  [615, 647],
  [615, 649],
  [615, 651],
  [615, 653],
  [615, 655],
  [615, 657],
  [615, 659]
]

def rowsAtPart110 : Array (List ℕ) := #[
  [615, 661],
  [615, 673],
  [615, 675],
  [615, 677],
  [615, 679],
  [619, 629],
  [619, 631],
  [619, 633],
  [619, 635],
  [619, 637],
  [619, 639],
  [619, 641],
  [619, 643],
  [619, 645],
  [619, 647],
  [619, 649],
  [619, 651],
  [619, 653],
  [619, 655],
  [619, 657]
]

def rowsAtPart111 : Array (List ℕ) := #[
  [619, 659],
  [619, 661],
  [619, 663],
  [619, 665],
  [619, 667],
  [619, 669],
  [619, 673],
  [619, 675],
  [619, 677],
  [619, 679],
  [623, 629],
  [623, 631],
  [623, 633],
  [623, 635],
  [623, 637],
  [623, 639],
  [623, 641],
  [623, 643],
  [623, 645],
  [623, 647]
]

def rowsAtPart112 : Array (List ℕ) := #[
  [623, 649],
  [623, 651],
  [623, 653],
  [623, 655],
  [623, 657],
  [623, 659],
  [623, 661],
  [623, 663],
  [623, 665],
  [623, 667],
  [623, 669],
  [623, 673],
  [623, 675],
  [623, 677],
  [623, 679],
  [629, 631],
  [629, 633],
  [629, 635],
  [629, 637],
  [629, 639]
]

def rowsAtPart113 : Array (List ℕ) := #[
  [629, 641],
  [629, 645],
  [629, 647],
  [629, 649],
  [629, 651],
  [629, 677],
  [629, 679],
  [629, 681],
  [629, 683],
  [631, 633],
  [631, 635],
  [631, 637],
  [631, 639],
  [631, 643],
  [631, 645],
  [631, 647],
  [631, 649],
  [631, 651],
  [631, 677],
  [631, 679]
]

def rowsAtPart114 : Array (List ℕ) := #[
  [631, 681],
  [633, 645],
  [633, 647],
  [633, 649],
  [633, 651],
  [633, 681],
  [633, 683],
  [635, 645],
  [635, 647],
  [635, 649],
  [635, 651],
  [635, 681],
  [635, 683],
  [637, 645],
  [637, 647],
  [637, 649],
  [637, 651],
  [637, 681],
  [637, 683],
  [639, 645]
]

def rowsAtPart115 : Array (List ℕ) := #[
  [639, 647],
  [639, 649],
  [639, 651],
  [639, 681],
  [639, 683],
  [641, 645],
  [641, 647],
  [641, 649],
  [641, 651],
  [641, 681],
  [641, 683],
  [643, 683],
  [645, 677],
  [645, 683],
  [647, 677],
  [647, 683],
  [649, 677],
  [649, 683],
  [651, 677],
  [651, 683]
]

def rowsAtPart116 : Array (List ℕ) := #[
  [653, 683],
  [655, 683],
  [657, 683],
  [659, 683],
  [661, 683],
  [663, 683],
  [665, 683],
  [667, 683],
  [669, 683],
  [677, 681],
  [677, 683],
  [679, 683],
  [689, 693],
  [689, 697],
  [689, 701],
  [689, 715],
  [689, 717],
  [689, 719],
  [689, 727],
  [689, 729]
]

def rowsAtPart117 : Array (List ℕ) := #[
  [689, 731],
  [689, 733],
  [689, 735],
  [689, 737],
  [689, 739],
  [689, 741],
  [689, 743],
  [689, 745],
  [689, 747],
  [689, 749],
  [689, 751],
  [689, 757],
  [689, 759],
  [693, 707],
  [693, 709],
  [693, 711],
  [693, 713],
  [693, 715],
  [693, 717],
  [693, 721]
]

def rowsAtPart118 : Array (List ℕ) := #[
  [693, 723],
  [693, 725],
  [693, 727],
  [693, 753],
  [693, 755],
  [697, 707],
  [697, 709],
  [697, 711],
  [697, 713],
  [697, 715],
  [697, 717],
  [697, 721],
  [697, 723],
  [697, 725],
  [697, 727],
  [697, 753],
  [697, 755],
  [701, 707],
  [701, 709],
  [701, 711]
]

def rowsAtPart119 : Array (List ℕ) := #[
  [701, 713],
  [701, 715],
  [701, 717],
  [701, 721],
  [701, 723],
  [701, 725],
  [701, 727],
  [701, 753],
  [701, 755],
  [707, 709],
  [707, 711],
  [707, 713],
  [707, 715],
  [707, 717],
  [707, 719],
  [707, 721],
  [707, 723],
  [707, 725],
  [707, 727],
  [707, 729]
]

def rowsAtPart120 : Array (List ℕ) := #[
  [707, 731],
  [707, 733],
  [707, 735],
  [707, 737],
  [707, 739],
  [707, 741],
  [707, 743],
  [707, 745],
  [707, 747],
  [707, 749],
  [707, 751],
  [707, 753],
  [707, 755],
  [707, 757],
  [707, 759],
  [709, 719],
  [709, 721],
  [709, 723],
  [709, 725],
  [709, 727]
]

def rowsAtPart121 : Array (List ℕ) := #[
  [709, 729],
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
  [709, 755],
  [709, 757],
  [709, 759],
  [711, 719],
  [711, 721],
  [711, 723],
  [711, 725],
  [711, 727]
]

def rowsAtPart122 : Array (List ℕ) := #[
  [711, 729],
  [711, 731],
  [711, 733],
  [711, 735],
  [711, 737],
  [711, 739],
  [711, 741],
  [711, 743],
  [711, 745],
  [711, 747],
  [711, 749],
  [711, 751],
  [711, 755],
  [711, 757],
  [711, 759],
  [713, 719],
  [713, 721],
  [713, 723],
  [713, 725],
  [713, 727]
]

def rowsAtPart123 : Array (List ℕ) := #[
  [713, 729],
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
  [713, 755],
  [713, 757],
  [713, 759],
  [715, 719],
  [715, 721],
  [715, 723],
  [715, 725],
  [715, 727]
]

def rowsAtPart124 : Array (List ℕ) := #[
  [715, 729],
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
  [715, 755],
  [715, 757],
  [715, 759],
  [717, 719],
  [717, 721],
  [717, 723],
  [717, 725],
  [717, 727]
]

def rowsAtPart125 : Array (List ℕ) := #[
  [717, 729],
  [717, 731],
  [717, 733],
  [717, 735],
  [717, 737],
  [717, 739],
  [717, 741],
  [717, 743],
  [717, 745],
  [717, 747],
  [717, 749],
  [717, 751],
  [717, 755],
  [717, 757],
  [717, 759],
  [719, 727],
  [719, 729],
  [719, 731],
  [719, 733],
  [719, 735]
]

def rowsAtPart126 : Array (List ℕ) := #[
  [719, 737],
  [719, 739],
  [719, 741],
  [719, 743],
  [719, 745],
  [719, 747],
  [719, 749],
  [719, 751],
  [719, 753],
  [719, 755],
  [719, 757],
  [721, 729],
  [721, 731],
  [721, 733],
  [721, 735],
  [721, 737],
  [721, 739],
  [721, 741],
  [721, 743],
  [721, 745]
]

def rowsAtPart127 : Array (List ℕ) := #[
  [721, 747],
  [721, 749],
  [721, 751],
  [723, 729],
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
  [725, 729],
  [725, 731],
  [725, 733],
  [725, 735],
  [725, 737]
]

def rowsAtPart128 : Array (List ℕ) := #[
  [725, 739],
  [725, 741],
  [725, 743],
  [725, 745],
  [725, 747],
  [725, 749],
  [725, 751],
  [727, 729],
  [727, 731],
  [727, 733],
  [727, 735],
  [727, 737],
  [727, 739],
  [727, 741],
  [727, 743],
  [727, 745],
  [727, 747],
  [727, 749],
  [727, 751],
  [727, 753]
]

def rowsAtPart129 : Array (List ℕ) := #[
  [727, 755],
  [729, 753],
  [729, 755],
  [731, 735],
  [731, 753],
  [731, 755],
  [733, 753],
  [733, 755],
  [735, 747],
  [735, 753],
  [735, 755],
  [737, 753],
  [737, 755],
  [739, 753],
  [739, 755],
  [741, 753],
  [741, 755],
  [743, 753],
  [743, 755],
  [745, 753]
]

def rowsAtPart130 : Array (List ℕ) := #[
  [745, 755],
  [747, 753],
  [747, 755],
  [749, 753],
  [749, 755],
  [751, 753],
  [751, 755],
  [753, 757],
  [753, 759],
  [761, 763],
  [761, 785],
  [761, 787],
  [761, 789],
  [761, 791],
  [761, 793],
  [761, 795],
  [761, 797],
  [761, 799],
  [761, 801],
  [761, 803]
]

def rowsAtPart131 : Array (List ℕ) := #[
  [761, 805],
  [761, 807],
  [761, 809],
  [761, 811],
  [761, 813],
  [761, 825],
  [761, 827],
  [761, 829],
  [761, 831],
  [763, 767],
  [763, 771],
  [763, 775],
  [763, 779],
  [763, 787],
  [763, 789],
  [763, 791],
  [763, 793],
  [763, 833],
  [767, 785],
  [767, 787]
]

def rowsAtPart132 : Array (List ℕ) := #[
  [767, 789],
  [767, 791],
  [767, 793],
  [767, 795],
  [767, 797],
  [767, 799],
  [767, 801],
  [767, 803],
  [767, 805],
  [767, 807],
  [767, 809],
  [767, 811],
  [767, 813],
  [767, 825],
  [767, 827],
  [767, 829],
  [767, 831],
  [771, 785],
  [771, 787],
  [771, 789]
]

def rowsAtPart133 : Array (List ℕ) := #[
  [771, 791],
  [771, 793],
  [771, 795],
  [771, 797],
  [771, 799],
  [771, 801],
  [771, 803],
  [771, 805],
  [771, 807],
  [771, 809],
  [771, 811],
  [771, 813],
  [771, 825],
  [771, 827],
  [771, 829],
  [771, 831],
  [775, 785],
  [775, 787],
  [775, 789],
  [775, 791]
]

def rowsAtPart134 : Array (List ℕ) := #[
  [775, 793],
  [775, 795],
  [775, 797],
  [775, 799],
  [775, 801],
  [775, 803],
  [775, 805],
  [775, 807],
  [775, 809],
  [775, 811],
  [775, 813],
  [775, 825],
  [775, 827],
  [775, 829],
  [775, 831],
  [779, 785],
  [779, 787],
  [779, 789],
  [779, 791],
  [779, 793]
]

def rowsAtPart135 : Array (List ℕ) := #[
  [779, 795],
  [779, 797],
  [779, 799],
  [779, 801],
  [779, 803],
  [779, 805],
  [779, 807],
  [779, 809],
  [779, 811],
  [779, 813],
  [779, 825],
  [779, 827],
  [779, 829],
  [779, 831],
  [785, 797],
  [785, 799],
  [785, 801],
  [785, 803],
  [785, 829],
  [785, 831]
]

def rowsAtPart136 : Array (List ℕ) := #[
  [785, 833],
  [785, 835],
  [787, 797],
  [787, 799],
  [787, 801],
  [787, 803],
  [787, 813],
  [787, 829],
  [787, 831],
  [787, 833],
  [787, 835],
  [789, 797],
  [789, 799],
  [789, 801],
  [789, 803],
  [789, 813],
  [789, 829],
  [789, 831],
  [789, 833],
  [789, 835]
]

def rowsAtPart137 : Array (List ℕ) := #[
  [791, 797],
  [791, 799],
  [791, 801],
  [791, 803],
  [791, 813],
  [791, 829],
  [791, 831],
  [791, 833],
  [791, 835],
  [793, 797],
  [793, 799],
  [793, 801],
  [793, 803],
  [793, 813],
  [793, 829],
  [793, 831],
  [793, 833],
  [793, 835],
  [795, 833],
  [797, 833]
]

def rowsAtPart138 : Array (List ℕ) := #[
  [799, 833],
  [801, 833],
  [803, 833],
  [805, 833],
  [807, 833],
  [809, 833],
  [811, 833],
  [813, 833],
  [825, 833],
  [827, 833],
  [829, 833],
  [831, 833],
  [841, 845],
  [841, 849],
  [841, 853],
  [841, 857],
  [841, 863],
  [841, 865],
  [841, 867],
  [841, 869]
]

def rowsAtPart139 : Array (List ℕ) := #[
  [841, 871],
  [841, 873],
  [841, 875],
  [841, 877],
  [841, 879],
  [841, 881],
  [841, 883],
  [841, 885],
  [841, 887],
  [841, 889],
  [841, 891],
  [841, 893],
  [841, 895],
  [841, 897],
  [841, 899],
  [841, 901],
  [841, 903],
  [841, 907],
  [845, 905],
  [845, 907]
]

def rowsAtPart140 : Array (List ℕ) := #[
  [849, 905],
  [849, 907],
  [853, 905],
  [853, 907],
  [857, 905],
  [857, 907],
  [863, 865],
  [863, 881],
  [863, 883],
  [863, 885],
  [863, 887],
  [863, 889],
  [863, 891],
  [863, 893],
  [863, 895],
  [863, 897],
  [863, 899],
  [863, 901],
  [863, 903],
  [863, 905]
]

def rowsAtPart141 : Array (List ℕ) := #[
  [863, 907],
  [863, 909],
  [865, 881],
  [865, 883],
  [865, 885],
  [865, 887],
  [865, 889],
  [865, 891],
  [865, 893],
  [865, 895],
  [865, 897],
  [865, 899],
  [865, 901],
  [865, 903],
  [865, 905],
  [865, 907],
  [865, 909],
  [867, 881],
  [867, 883],
  [867, 885]
]

def rowsAtPart142 : Array (List ℕ) := #[
  [867, 887],
  [867, 889],
  [867, 891],
  [867, 893],
  [867, 895],
  [867, 897],
  [867, 899],
  [867, 901],
  [867, 903],
  [867, 905],
  [867, 907],
  [867, 909],
  [869, 881],
  [869, 899],
  [869, 901],
  [869, 903],
  [869, 905],
  [869, 907],
  [869, 909],
  [871, 881]
]

def rowsAtPart143 : Array (List ℕ) := #[
  [871, 883],
  [871, 885],
  [871, 887],
  [871, 889],
  [871, 891],
  [871, 893],
  [871, 895],
  [871, 897],
  [871, 899],
  [871, 901],
  [871, 903],
  [871, 905],
  [871, 907],
  [871, 909],
  [873, 881],
  [873, 899],
  [873, 901],
  [873, 903],
  [873, 909],
  [875, 881]
]

def rowsAtPart144 : Array (List ℕ) := #[
  [875, 899],
  [875, 909],
  [877, 881],
  [877, 899],
  [877, 909],
  [879, 881],
  [879, 899],
  [879, 909],
  [881, 885],
  [881, 887],
  [881, 889],
  [881, 891],
  [881, 893],
  [881, 895],
  [881, 897],
  [881, 899],
  [881, 901],
  [881, 903],
  [881, 905],
  [881, 907]
]

def rowsAtPart145 : Array (List ℕ) := #[
  [881, 909],
  [883, 899],
  [883, 905],
  [883, 907],
  [883, 909],
  [885, 899],
  [885, 905],
  [885, 907],
  [885, 909],
  [887, 899],
  [887, 905],
  [887, 907],
  [887, 909],
  [889, 899],
  [889, 905],
  [889, 907],
  [889, 909],
  [891, 905],
  [891, 907],
  [893, 905]
]

def rowsAtPart146 : Array (List ℕ) := #[
  [893, 907],
  [895, 905],
  [895, 907],
  [897, 905],
  [897, 907],
  [899, 901],
  [899, 903],
  [899, 905],
  [899, 907],
  [901, 905],
  [901, 907],
  [901, 909],
  [903, 905],
  [903, 907],
  [903, 909],
  [907, 909],
  [1597, 1665],
  [1597, 1667],
  [1603, 1665],
  [1603, 1667]
]

def rowsAtPart147 : Array (List ℕ) := #[
  [1613, 1671],
  [1615, 1671],
  [1617, 1667],
  [1617, 1671],
  [1619, 1667],
  [1619, 1671],
  [1621, 1667],
  [1621, 1671],
  [1623, 1667],
  [1623, 1671],
  [1625, 1667],
  [1625, 1671],
  [1627, 1667],
  [1627, 1671],
  [1629, 1667],
  [1629, 1671],
  [1631, 1667],
  [1631, 1671],
  [1633, 1667],
  [1641, 1661]
]

def rowsAtPart148 : Array (List ℕ) := #[
  [1641, 1663],
  [1641, 1665],
  [1641, 1667],
  [1641, 1669],
  [1641, 1671],
  [1643, 1661],
  [1643, 1663],
  [1643, 1665],
  [1643, 1667],
  [1643, 1669],
  [1643, 1671],
  [1645, 1661],
  [1645, 1663],
  [1645, 1665],
  [1645, 1667],
  [1645, 1669],
  [1645, 1671],
  [1647, 1657],
  [1647, 1659],
  [1647, 1661]
]

def rowsAtPart149 : Array (List ℕ) := #[
  [1647, 1663],
  [1647, 1665],
  [1647, 1667],
  [1647, 1669],
  [1647, 1671],
  [1649, 1657],
  [1649, 1659],
  [1649, 1661],
  [1649, 1663],
  [1649, 1665],
  [1649, 1667],
  [1649, 1669],
  [1649, 1671],
  [1651, 1661],
  [1651, 1663],
  [1651, 1665],
  [1651, 1667],
  [1651, 1669],
  [1651, 1671],
  [1653, 1661]
]

def rowsAtPart150 : Array (List ℕ) := #[
  [1653, 1663],
  [1653, 1665],
  [1653, 1667],
  [1653, 1669],
  [1653, 1671],
  [1655, 1665],
  [1655, 1667],
  [1655, 1671],
  [1657, 1665],
  [1657, 1667],
  [1657, 1671],
  [1659, 1665],
  [1659, 1667],
  [1659, 1671],
  [1661, 1665],
  [1661, 1667],
  [1661, 1671],
  [1663, 1665],
  [1663, 1667],
  [1663, 1671]
]

def rowsAtPart151 : Array (List ℕ) := #[
  [1665, 1667],
  [1665, 1669],
  [1665, 1671],
  [1667, 1669],
  [1667, 1671],
  [2511, 2517],
  [2515, 2517],
  [2515, 2519],
  [2515, 2521],
  [2515, 2523],
  [2515, 2525],
  [2515, 2527],
  [2515, 2529],
  [2515, 2531],
  [2515, 2533],
  [2515, 2535],
  [2515, 2537],
  [2515, 2539],
  [2515, 2541],
  [2515, 2543]
]

def rowsAtPart152 : Array (List ℕ) := #[
  [2515, 2545],
  [2515, 2547],
  [2515, 2549],
  [2515, 2551],
  [2515, 2577],
  [2515, 2579],
  [2515, 2581],
  [2515, 2583],
  [2517, 2519],
  [2517, 2521],
  [2517, 2523],
  [2517, 2525],
  [2517, 2527],
  [2517, 2529],
  [2517, 2531],
  [2517, 2533],
  [2517, 2535],
  [2517, 2537],
  [2517, 2539],
  [2517, 2541]
]

def rowsAtPart153 : Array (List ℕ) := #[
  [2517, 2543],
  [2517, 2545],
  [2517, 2547],
  [2517, 2549],
  [2517, 2551],
  [2517, 2553],
  [2517, 2577],
  [2517, 2579],
  [2517, 2581],
  [2517, 2583],
  [2519, 2545],
  [2519, 2547],
  [2519, 2549],
  [2519, 2551],
  [2519, 2581],
  [2519, 2583],
  [2521, 2545],
  [2521, 2547],
  [2521, 2549],
  [2521, 2551]
]

def rowsAtPart154 : Array (List ℕ) := #[
  [2521, 2581],
  [2521, 2583],
  [2523, 2545],
  [2523, 2547],
  [2523, 2549],
  [2523, 2551],
  [2523, 2581],
  [2523, 2583],
  [2525, 2545],
  [2525, 2547],
  [2525, 2549],
  [2525, 2551],
  [2525, 2581],
  [2525, 2583],
  [2527, 2545],
  [2527, 2547],
  [2527, 2549],
  [2527, 2551],
  [2527, 2581],
  [2527, 2583]
]

def rowsAtPart155 : Array (List ℕ) := #[
  [2529, 2545],
  [2529, 2547],
  [2529, 2549],
  [2529, 2551],
  [2529, 2581],
  [2529, 2583],
  [2531, 2545],
  [2531, 2547],
  [2531, 2549],
  [2531, 2551],
  [2531, 2581],
  [2531, 2583],
  [2533, 2545],
  [2533, 2547],
  [2533, 2549],
  [2533, 2551],
  [2533, 2581],
  [2533, 2583],
  [2535, 2545],
  [2535, 2547]
]

def rowsAtPart156 : Array (List ℕ) := #[
  [2535, 2549],
  [2535, 2551],
  [2535, 2581],
  [2535, 2583],
  [2537, 2545],
  [2537, 2547],
  [2537, 2549],
  [2537, 2551],
  [2537, 2581],
  [2537, 2583],
  [2539, 2545],
  [2539, 2547],
  [2539, 2549],
  [2539, 2551],
  [2539, 2581],
  [2539, 2583],
  [2541, 2545],
  [2541, 2547],
  [2541, 2549],
  [2541, 2551]
]

def rowsAtPart157 : Array (List ℕ) := #[
  [2541, 2581],
  [2541, 2583],
  [2587, 2591],
  [2587, 2593],
  [2587, 2595],
  [2587, 2597],
  [2587, 2599],
  [2587, 2601],
  [2587, 2603],
  [2587, 2605],
  [2587, 2607],
  [2587, 2609],
  [2587, 2611],
  [2587, 2613],
  [2587, 2615],
  [2587, 2617],
  [2587, 2619],
  [2587, 2621],
  [2587, 2623],
  [2587, 2625]
]

def rowsAtPart158 : Array (List ℕ) := #[
  [2587, 2627],
  [2587, 2657],
  [2591, 2595],
  [2591, 2603],
  [2591, 2609],
  [2591, 2611],
  [2591, 2623],
  [2591, 2625],
  [2591, 2627],
  [2591, 2629],
  [2591, 2631],
  [2591, 2633],
  [2591, 2635],
  [2591, 2637],
  [2591, 2639],
  [2591, 2641],
  [2591, 2643],
  [2591, 2645],
  [2591, 2647],
  [2591, 2649]
]

def rowsAtPart159 : Array (List ℕ) := #[
  [2591, 2651],
  [2591, 2657],
  [2591, 2659],
  [2593, 2619],
  [2593, 2621],
  [2593, 2623],
  [2593, 2625],
  [2593, 2627],
  [2593, 2629],
  [2593, 2631],
  [2593, 2633],
  [2593, 2637],
  [2593, 2643],
  [2593, 2647],
  [2593, 2649],
  [2593, 2651],
  [2593, 2657],
  [2593, 2659],
  [2595, 2629],
  [2595, 2631]
]

def rowsAtPart160 : Array (List ℕ) := #[
  [2595, 2633],
  [2595, 2635],
  [2595, 2637],
  [2595, 2639],
  [2595, 2641],
  [2595, 2643],
  [2595, 2645],
  [2595, 2647],
  [2595, 2649],
  [2595, 2651],
  [2595, 2657],
  [2595, 2659],
  [2597, 2629],
  [2597, 2631],
  [2597, 2633],
  [2597, 2637],
  [2597, 2641],
  [2597, 2643],
  [2597, 2645],
  [2597, 2647]
]

def rowsAtPart161 : Array (List ℕ) := #[
  [2597, 2649],
  [2597, 2651],
  [2597, 2657],
  [2597, 2659],
  [2599, 2629],
  [2599, 2631],
  [2599, 2633],
  [2599, 2637],
  [2599, 2641],
  [2599, 2643],
  [2599, 2645],
  [2599, 2647],
  [2599, 2649],
  [2599, 2651],
  [2599, 2657],
  [2599, 2659],
  [2601, 2629],
  [2601, 2631],
  [2601, 2633],
  [2601, 2637]
]

def rowsAtPart162 : Array (List ℕ) := #[
  [2601, 2641],
  [2601, 2643],
  [2601, 2645],
  [2601, 2647],
  [2601, 2649],
  [2601, 2651],
  [2601, 2657],
  [2601, 2659],
  [2603, 2629],
  [2603, 2631],
  [2603, 2633],
  [2603, 2635],
  [2603, 2637],
  [2603, 2639],
  [2603, 2641],
  [2603, 2643],
  [2603, 2645],
  [2603, 2647],
  [2603, 2649],
  [2603, 2651]
]

def rowsAtPart163 : Array (List ℕ) := #[
  [2603, 2657],
  [2603, 2659],
  [2605, 2629],
  [2605, 2631],
  [2605, 2633],
  [2605, 2637],
  [2605, 2641],
  [2605, 2643],
  [2605, 2645],
  [2605, 2647],
  [2605, 2649],
  [2605, 2651],
  [2605, 2657],
  [2605, 2659],
  [2607, 2619],
  [2607, 2621],
  [2607, 2623],
  [2607, 2625],
  [2607, 2627],
  [2607, 2629]
]

def rowsAtPart164 : Array (List ℕ) := #[
  [2607, 2631],
  [2607, 2633],
  [2607, 2637],
  [2607, 2641],
  [2607, 2643],
  [2607, 2647],
  [2607, 2649],
  [2607, 2651],
  [2607, 2657],
  [2607, 2659],
  [2609, 2629],
  [2609, 2631],
  [2609, 2633],
  [2609, 2635],
  [2609, 2637],
  [2609, 2639],
  [2609, 2641],
  [2609, 2643],
  [2609, 2645],
  [2609, 2647]
]

def rowsAtPart165 : Array (List ℕ) := #[
  [2609, 2649],
  [2609, 2651],
  [2609, 2657],
  [2609, 2659],
  [2611, 2629],
  [2611, 2631],
  [2611, 2633],
  [2611, 2635],
  [2611, 2637],
  [2611, 2639],
  [2611, 2641],
  [2611, 2643],
  [2611, 2645],
  [2611, 2647],
  [2611, 2649],
  [2611, 2651],
  [2611, 2657],
  [2611, 2659],
  [2613, 2629],
  [2613, 2631]
]

def rowsAtPart166 : Array (List ℕ) := #[
  [2613, 2637],
  [2613, 2651],
  [2613, 2657],
  [2613, 2659],
  [2615, 2629],
  [2615, 2631],
  [2615, 2637],
  [2615, 2651],
  [2615, 2657],
  [2615, 2659],
  [2617, 2629],
  [2617, 2631],
  [2617, 2637],
  [2617, 2651],
  [2617, 2657],
  [2617, 2659],
  [2619, 2629],
  [2619, 2631],
  [2619, 2635],
  [2619, 2637]
]

def rowsAtPart167 : Array (List ℕ) := #[
  [2619, 2639],
  [2619, 2651],
  [2619, 2657],
  [2619, 2659],
  [2621, 2629],
  [2621, 2631],
  [2621, 2635],
  [2621, 2637],
  [2621, 2639],
  [2621, 2651],
  [2621, 2657],
  [2621, 2659],
  [2623, 2629],
  [2623, 2631],
  [2623, 2635],
  [2623, 2637],
  [2623, 2639],
  [2623, 2651],
  [2623, 2657],
  [2623, 2659]
]

def rowsAtPart168 : Array (List ℕ) := #[
  [2625, 2629],
  [2625, 2631],
  [2625, 2635],
  [2625, 2637],
  [2625, 2639],
  [2625, 2651],
  [2625, 2657],
  [2625, 2659],
  [2627, 2629],
  [2627, 2631],
  [2627, 2635],
  [2627, 2637],
  [2627, 2639],
  [2627, 2651],
  [2627, 2657],
  [2627, 2659],
  [2629, 2657],
  [2631, 2657],
  [2633, 2639],
  [2633, 2657]
]

def rowsAtPart169 : Array (List ℕ) := #[
  [2635, 2639],
  [2635, 2641],
  [2635, 2643],
  [2635, 2645],
  [2635, 2647],
  [2635, 2649],
  [2635, 2657],
  [2637, 2657],
  [2639, 2643],
  [2639, 2647],
  [2639, 2649],
  [2639, 2657],
  [2641, 2657],
  [2643, 2657],
  [2645, 2657],
  [2647, 2657],
  [2649, 2657],
  [2651, 2657],
  [2657, 2659],
  [2661, 2665]
]

def rowsAtPart170 : Array (List ℕ) := #[
  [2661, 2667],
  [2661, 2669],
  [2661, 2671],
  [2661, 2673],
  [2661, 2675],
  [2661, 2695],
  [2661, 2699],
  [2661, 2701],
  [2661, 2703],
  [2661, 2705],
  [2661, 2707],
  [2661, 2709],
  [2661, 2711],
  [2661, 2713],
  [2661, 2715],
  [2661, 2717],
  [2661, 2719],
  [2661, 2721],
  [2661, 2723],
  [2661, 2725]
]

def rowsAtPart171 : Array (List ℕ) := #[
  [2661, 2727],
  [2661, 2729],
  [2665, 2667],
  [2665, 2705],
  [2665, 2707],
  [2665, 2735],
  [2667, 2705],
  [2667, 2707],
  [2667, 2709],
  [2667, 2711],
  [2667, 2713],
  [2667, 2715],
  [2667, 2717],
  [2667, 2719],
  [2667, 2721],
  [2667, 2723],
  [2667, 2725],
  [2667, 2727],
  [2667, 2729],
  [2667, 2735]
]

def rowsAtPart172 : Array (List ℕ) := #[
  [2669, 2705],
  [2669, 2707],
  [2669, 2709],
  [2669, 2711],
  [2669, 2713],
  [2669, 2715],
  [2669, 2717],
  [2669, 2719],
  [2669, 2721],
  [2669, 2723],
  [2669, 2725],
  [2669, 2727],
  [2669, 2729],
  [2669, 2735],
  [2671, 2705],
  [2671, 2707],
  [2671, 2709],
  [2671, 2711],
  [2671, 2713],
  [2671, 2715]
]

def rowsAtPart173 : Array (List ℕ) := #[
  [2671, 2717],
  [2671, 2719],
  [2671, 2721],
  [2671, 2723],
  [2671, 2725],
  [2671, 2727],
  [2671, 2729],
  [2671, 2735],
  [2673, 2705],
  [2673, 2707],
  [2673, 2709],
  [2673, 2711],
  [2673, 2713],
  [2673, 2715],
  [2673, 2717],
  [2673, 2719],
  [2673, 2721],
  [2673, 2723],
  [2673, 2725],
  [2673, 2727]
]

def rowsAtPart174 : Array (List ℕ) := #[
  [2673, 2729],
  [2673, 2735],
  [2675, 2705],
  [2675, 2707],
  [2675, 2709],
  [2675, 2711],
  [2675, 2713],
  [2675, 2715],
  [2675, 2717],
  [2675, 2719],
  [2675, 2721],
  [2675, 2723],
  [2675, 2725],
  [2675, 2727],
  [2675, 2729],
  [2675, 2735],
  [2681, 2735],
  [2683, 2735],
  [2685, 2735],
  [2687, 2735]
]

def rowsAtPart175 : Array (List ℕ) := #[
  [2689, 2735],
  [2691, 2735],
  [2693, 2735],
  [2695, 2735],
  [2697, 2735],
  [2699, 2705],
  [2699, 2707],
  [2699, 2709],
  [2699, 2711],
  [2699, 2713],
  [2699, 2715],
  [2699, 2717],
  [2699, 2719],
  [2699, 2721],
  [2699, 2723],
  [2699, 2725],
  [2699, 2727],
  [2699, 2729],
  [2699, 2735],
  [2701, 2705]
]

def rowsAtPart176 : Array (List ℕ) := #[
  [2701, 2707],
  [2701, 2709],
  [2701, 2711],
  [2701, 2713],
  [2701, 2715],
  [2701, 2717],
  [2701, 2719],
  [2701, 2721],
  [2701, 2723],
  [2701, 2725],
  [2701, 2727],
  [2701, 2729],
  [2701, 2735],
  [2703, 2705],
  [2703, 2707],
  [2703, 2709],
  [2703, 2711],
  [2703, 2713],
  [2703, 2715],
  [2703, 2717]
]

def rowsAtPart177 : Array (List ℕ) := #[
  [2703, 2719],
  [2703, 2721],
  [2703, 2723],
  [2703, 2725],
  [2703, 2727],
  [2703, 2729],
  [2703, 2735],
  [2705, 2709],
  [2705, 2711],
  [2705, 2715],
  [2705, 2721],
  [2705, 2723],
  [2705, 2725],
  [2705, 2727],
  [2705, 2729],
  [2705, 2735],
  [2707, 2709],
  [2707, 2711],
  [2707, 2715],
  [2707, 2721]
]

def rowsAtPart178 : Array (List ℕ) := #[
  [2707, 2723],
  [2707, 2725],
  [2707, 2727],
  [2707, 2729],
  [2707, 2735],
  [2709, 2735],
  [2711, 2735],
  [2713, 2735],
  [2715, 2735],
  [2717, 2735],
  [2719, 2735],
  [2721, 2735],
  [2723, 2735],
  [2725, 2735],
  [2727, 2735],
  [2729, 2735],
  [2739, 2743],
  [2739, 2745],
  [2739, 2747],
  [2739, 2749]
]

def rowsAtPart179 : Array (List ℕ) := #[
  [2739, 2751],
  [2739, 2753],
  [2739, 2755],
  [2739, 2757],
  [2739, 2759],
  [2739, 2763],
  [2739, 2765],
  [2739, 2767],
  [2739, 2769],
  [2739, 2771],
  [2739, 2773],
  [2739, 2775],
  [2739, 2777],
  [2739, 2779],
  [2739, 2781],
  [2739, 2783],
  [2739, 2785],
  [2739, 2787],
  [2739, 2789],
  [2739, 2791]
]

def rowsAtPart180 : Array (List ℕ) := #[
  [2739, 2793],
  [2739, 2795],
  [2739, 2797],
  [2739, 2799],
  [2739, 2801],
  [2739, 2803],
  [2739, 2807],
  [2741, 2745],
  [2741, 2747],
  [2741, 2779],
  [2741, 2783],
  [2741, 2785],
  [2743, 2749],
  [2743, 2751],
  [2743, 2779],
  [2743, 2781],
  [2743, 2783],
  [2743, 2789],
  [2743, 2791],
  [2743, 2793]
]

def rowsAtPart181 : Array (List ℕ) := #[
  [2743, 2795],
  [2743, 2797],
  [2743, 2799],
  [2743, 2801],
  [2743, 2803],
  [2745, 2749],
  [2745, 2751],
  [2745, 2779],
  [2745, 2781],
  [2745, 2783],
  [2745, 2785],
  [2745, 2789],
  [2745, 2791],
  [2745, 2793],
  [2745, 2795],
  [2745, 2797],
  [2745, 2799],
  [2745, 2801],
  [2745, 2803],
  [2747, 2751]
]

def rowsAtPart182 : Array (List ℕ) := #[
  [2747, 2771],
  [2747, 2773],
  [2747, 2775],
  [2747, 2777],
  [2747, 2779],
  [2747, 2781],
  [2747, 2783],
  [2747, 2785],
  [2747, 2789],
  [2747, 2791],
  [2747, 2793],
  [2747, 2795],
  [2747, 2797],
  [2747, 2799],
  [2747, 2801],
  [2747, 2803],
  [2749, 2779],
  [2749, 2781],
  [2751, 2779],
  [2751, 2781]
]

def rowsAtPart183 : Array (List ℕ) := #[
  [2751, 2783],
  [2751, 2785],
  [2753, 2781],
  [2755, 2781],
  [2771, 2781],
  [2773, 2781],
  [2775, 2781],
  [2775, 2785],
  [2775, 2787],
  [2777, 2781],
  [2777, 2785],
  [2777, 2787],
  [2779, 2781],
  [2779, 2785],
  [2779, 2787],
  [2779, 2791],
  [2779, 2793],
  [2779, 2795],
  [2779, 2797],
  [2779, 2799]
]

def rowsAtPart184 : Array (List ℕ) := #[
  [2779, 2801],
  [2779, 2803],
  [2781, 2783],
  [2781, 2785],
  [2781, 2787],
  [2781, 2789],
  [2781, 2791],
  [2781, 2793],
  [2781, 2795],
  [2781, 2797],
  [2781, 2799],
  [2781, 2801],
  [2781, 2803],
  [2783, 2787],
  [2783, 2791],
  [2783, 2793],
  [2783, 2797],
  [2783, 2801],
  [2785, 2791],
  [2785, 2793]
]

def rowsAtPart185 : Array (List ℕ) := #[
  [2785, 2795],
  [2785, 2797],
  [2785, 2799],
  [2785, 2801],
  [2785, 2803],
  [2787, 2791],
  [2787, 2793],
  [2787, 2795],
  [2787, 2797],
  [2787, 2799],
  [2787, 2801],
  [2787, 2803],
  [688, 706, 708, 710, 712, 714, 716, 718, 720, 722, 724, 726, 728, 730, 732, 734, 736, 748, 750, 752, 754],
  [610, 628, 630, 632, 634, 636, 638, 640, 642, 644, 646, 648, 650, 652, 654, 656, 658, 660, 672, 674, 676, 678],
  [536, 550, 552, 554, 556, 558, 560, 562, 564, 566, 568, 570, 572, 574, 576, 578, 580, 582, 584, 596, 598, 600, 602],
  [458, 472, 474, 476, 478, 480, 482, 484, 486, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506, 508, 520, 522, 524, 526],
  [306, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 368, 370, 372, 374],
  [232, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 292, 294, 296, 298],
  [840, 862, 864, 866, 868, 870, 872, 874, 876, 878, 880, 882, 884, 886, 888, 900, 902, 904, 906],
  [384, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 444, 446, 448, 450]
]

def rowsAtPart186 : Array (List ℕ) := #[
  [762, 784, 786, 788, 790, 792, 794, 796, 798, 800, 802, 804, 806, 808, 810, 812, 824, 826, 828, 830],
  [1656, 1658, 1660, 1662, 1664, 1666, 1668, 1670],
  [1660, 1662, 1664, 1666, 1668, 1670],
  [14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 70, 2516, 2518, 2520, 2544, 2546, 2548, 2550, 2576, 2580, 2582],
  [8, 10, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 70, 2520, 2544, 2546, 2548, 2550, 2576, 2580, 2582],
  [8, 10, 18, 20, 22, 24, 26, 28, 30, 32, 34, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 70, 2520, 2522, 2524, 2544, 2546, 2548, 2550, 2576, 2580, 2582],
  [4, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 56, 58, 60, 68, 70],
  [238, 246, 248, 250, 252, 254, 256, 258, 260, 262, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 298, 2514, 2520, 2522, 2524, 2544, 2546, 2548, 2550, 2576, 2580, 2582],
  [232, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 276, 278, 280, 292, 294, 296, 298],
  [1640, 1642, 1644, 1646, 1648, 1650, 1652, 1664, 1666, 1670],
  [34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 74, 2516, 2518, 2520, 2522, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2580],
  [154, 190, 192, 194, 196, 198, 200, 202, 204, 206, 222, 224, 226],
  [154, 194, 196, 198, 200, 202, 204, 206, 222, 224, 226],
  [76, 82, 84, 116, 118, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150],
  [2514, 2516, 2544, 2546, 2548, 2550, 2580, 2582],
  [4, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 64, 66, 68, 70],
  [158, 160, 162, 164, 166, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 198, 1644, 1646, 1648, 1650, 1652, 1654, 1656, 1658, 1660, 1662, 1666, 1668, 1670],
  [238, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 302, 2514, 2520, 2522, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2546, 2548, 2550, 2576, 2578, 2580],
  [232, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 296, 298],
  [8, 10, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 70, 72, 74, 2520, 2522, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2546, 2548, 2550, 2576]
]

def rowsAtPart187 : Array (List ℕ) := #[
  [1640, 1642, 1644, 1646, 1648, 1650, 1652, 1654, 1656, 1658, 1660, 1662, 1664, 1670, 2590, 2592, 2594, 2596, 2598, 2600, 2602, 2604, 2606, 2608, 2610, 2612, 2614, 2616, 2618, 2620, 2622, 2624, 2626, 2656],
  [2586, 2590, 2628, 2630, 2632, 2634, 2636, 2638, 2640, 2642, 2644, 2646, 2648, 2650, 2656, 2658],
  [840, 862, 864, 866, 880, 904, 906, 1620, 1622, 1624, 1626, 1640, 1664, 1666],
  [2586, 2590, 2592, 2594, 2596, 2598, 2600, 2602, 2604, 2606, 2628, 2630, 2634, 2636, 2638, 2656, 2658],
  [262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 302, 304, 310, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 372, 374, 376, 2514, 2518, 2520, 2522, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2576, 2578, 2580],
  [242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 298, 304, 310, 316, 340, 342, 344, 346, 372, 376, 378, 2514, 2518, 2520, 2544, 2546, 2548, 2550, 2576, 2580, 2582],
  [154, 158, 196, 198, 202, 204, 206, 208, 210, 212, 214, 216, 218, 222, 224, 226],
  [76, 82, 84, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144],
  [154, 158, 160, 162, 194, 196, 198, 202, 206, 208, 210, 222, 224, 226],
  [154, 158, 160, 162, 194, 196, 198, 200, 202, 222, 224, 226],
  [38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 74, 2516, 2518, 2520, 2522, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2576, 2578, 2580],
  [2514, 2516, 2518, 2520, 2522, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540],
  [8, 10, 12, 14, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 74, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2576, 2578, 2580],
  [240, 242, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 298, 300, 302, 304, 310, 320, 322, 324, 326, 328, 330, 332, 334, 336, 372, 388, 394, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 2514, 2518, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2576],
  [384, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 428, 436, 438, 440, 442, 444, 446, 448, 450],
  [158, 160, 162, 164, 166, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 190, 192, 194, 218, 1640, 1642, 1644, 1646, 1648, 1650, 1652, 1654, 1656, 1658, 1660, 1666, 1668, 1670],
  [154, 158, 160, 162, 164, 166, 196, 198, 206, 208, 210, 212, 214, 216, 218, 222, 224, 226],
  [2586, 2590, 2618, 2620, 2622, 2624, 2626, 2628, 2630, 2632, 2634, 2642, 2646, 2648, 2650, 2656, 2658],
  [2586, 2590, 2618, 2620, 2622, 2624, 2626, 2628, 2630, 2638, 2640, 2642, 2646, 2648, 2650, 2656, 2658],
  [240, 246, 248, 250, 252, 254, 256, 258, 260, 262, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 298, 304, 310, 318, 320, 340, 342, 344, 346, 372, 376, 378, 388, 398, 400, 402, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 456, 462, 466, 472, 492, 494, 496, 498, 524, 528, 530, 2514, 2518, 2522, 2524, 2544, 2546, 2548, 2550, 2576, 2580, 2582]
]

def rowsAtPart188 : Array (List ℕ) := #[
  [266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 298, 300, 302, 304, 310, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 340, 2514, 2518, 2520, 2522, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544],
  [240, 242, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 302, 304, 310, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 340, 372, 374, 376, 388, 394, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 2514, 2518, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2576, 2578, 2580],
  [2586, 2622, 2624, 2626, 2628, 2630, 2632, 2634, 2636, 2638, 2640, 2642, 2644, 2646, 2648, 2650, 2656, 2658],
  [2660, 2666, 2668, 2670, 2672, 2674, 2698, 2700, 2702, 2704, 2706, 2734],
  [2660, 2704, 2706, 2708, 2710, 2712, 2714, 2716, 2718, 2720, 2722, 2724, 2726, 2734],
  [1640, 1642, 1644, 1646, 1648, 1650, 1652, 1654, 1656, 1658, 1660, 1662, 1664, 1668, 1670, 2590, 2592, 2594, 2596, 2598, 2600, 2602, 2604, 2606, 2608, 2610, 2612, 2614, 2616, 2618, 2620, 2622, 2624, 2626, 2664, 2704, 2706, 2708, 2710, 2712, 2714, 2716, 2718, 2720, 2722, 2724, 2726, 2728, 2734],
  [240, 244, 246, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 298, 300, 302, 304, 310, 318, 324, 326, 328, 330, 332, 334, 336, 338, 340, 388, 396, 398, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 448, 450, 452, 454, 456, 462, 466, 476, 478, 480, 482, 484, 486, 488, 490, 492, 540, 544, 550, 570, 572, 574, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 600, 602, 604, 606, 2514, 2518, 2522, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544],
  [536, 550, 552, 554, 556, 558, 560, 562, 564, 566, 568, 570, 572, 574, 580, 582, 584, 586, 588, 590, 592, 600, 602],
  [536, 550, 552, 554, 556, 558, 560, 562, 564, 566, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 600, 602, 1612, 1614, 1616, 1618, 1620, 1622, 1624, 1626, 1628, 1630, 1644, 1646, 1648, 1650, 1652, 1654, 1656, 1658, 1660, 1662, 1664, 1666],
  [536, 550, 552, 554, 556, 558, 560, 562, 564, 566, 568, 570, 572, 574, 580, 584, 586, 588, 590, 592, 594, 596, 598, 600, 602],
  [536, 550, 552, 554, 556, 558, 560, 562, 564, 566, 568, 570, 572, 574, 584, 586, 588, 590, 592, 594, 596, 598, 600, 602],
  [240, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 298, 304, 310, 318, 340, 342, 344, 346, 372, 376, 378, 388, 396, 398, 400, 402, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 456, 462, 466, 492, 494, 496, 498, 524, 528, 530, 540, 544, 550, 552, 554, 556, 558, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 602, 2514, 2518, 2522, 2544, 2546, 2548, 2550, 2576, 2580, 2582],
  [240, 246, 248, 250, 252, 254, 256, 258, 260, 262, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 298, 304, 310, 318, 320, 340, 342, 344, 346, 376, 378, 388, 398, 400, 402, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 448, 450, 456, 462, 466, 472, 492, 494, 496, 498, 528, 530, 2514, 2518, 2522, 2524, 2544, 2546, 2548, 2550, 2580, 2582],
  [384, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 432, 434, 436, 438, 440, 442, 444, 446, 448, 450],
  [76, 82, 84, 88, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 148, 150],
  [1596, 1602, 1668, 1670, 2510, 2514, 2580, 2582, 2660, 2664, 2666, 2734],
  [2738, 2742, 2744, 2746, 2748, 2750, 2780, 2782, 2784, 2786, 2790, 2792, 2794, 2796, 2798, 2800, 2802],
  [96, 98, 100, 102, 104, 106, 108, 110, 112, 144, 146, 148, 2738, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2774, 2776, 2778, 2782, 2784, 2786, 2788, 2790, 2792, 2794, 2796, 2798, 2800, 2802],
  [384, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 428, 430, 432, 434, 436, 438, 440, 448, 450],
  [2738, 2746, 2748, 2750, 2778, 2780, 2782, 2784, 2786, 2788, 2790, 2792, 2794, 2796, 2798, 2800, 2802]
]

def rowsAtPart189 : Array (List ℕ) := #[
  [2738, 2770, 2772, 2774, 2776, 2778, 2780, 2782, 2784, 2786, 2788, 2790, 2792, 2794, 2796, 2798, 2800, 2802],
  [82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 122, 124, 144, 146, 148, 2738, 2770, 2772, 2774, 2776, 2778, 2786, 2788, 2790, 2792, 2794, 2796, 2798, 2800, 2802],
  [2738, 2774, 2776, 2778, 2780, 2782, 2790, 2792, 2794, 2796, 2798, 2800, 2802],
  [536, 550, 552, 554, 556, 558, 560, 562, 564, 566, 568, 570, 572, 574, 576, 578, 580, 588, 590, 592, 594, 596, 598, 600, 602],
  [240, 244, 248, 250, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 298, 300, 302, 304, 310, 318, 322, 328, 330, 332, 334, 336, 372, 388, 396, 400, 402, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 456, 462, 466, 474, 480, 482, 484, 486, 488, 524, 540, 544, 552, 554, 566, 568, 570, 572, 574, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 602, 604, 606, 608, 614, 618, 622, 632, 634, 636, 638, 640, 676, 692, 696, 700, 706, 718, 720, 722, 724, 726, 728, 730, 732, 734, 736, 738, 740, 742, 744, 746, 748, 750, 754, 756, 758, 2514, 2518, 2522, 2526, 2532, 2534, 2536, 2538, 2540, 2576],
  [688, 706, 708, 710, 712, 714, 716, 718, 720, 722, 724, 726, 728, 730, 732, 744, 746, 748, 752, 754],
  [2738, 2742, 2744, 2746, 2778, 2780, 2782, 2784, 2786],
  [240, 244, 246, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 302, 304, 310, 318, 324, 326, 328, 330, 332, 334, 336, 338, 340, 372, 374, 376, 388, 396, 398, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 456, 462, 466, 476, 478, 480, 482, 484, 486, 488, 490, 492, 524, 526, 528, 540, 544, 550, 570, 572, 574, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 606, 2514, 2518, 2522, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2576, 2578, 2580],
  [610, 628, 630, 632, 634, 636, 638, 640, 642, 644, 646, 648, 650, 652, 654, 656, 658, 660, 662, 664, 666, 668, 676, 678],
  [1596, 1602, 1640, 1670, 2510, 2514, 2552, 2582, 2738, 2740, 2742, 2780],
  [240, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 298, 300, 302, 304, 310, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 340, 372, 388, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 456, 462, 466, 472, 474, 476, 478, 480, 482, 484, 486, 488, 490, 492, 524, 2514, 2518, 2522, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2576],
  [240, 242, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 302, 304, 310, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 340, 342, 344, 346, 372, 374, 376, 388, 394, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 2514, 2518, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2546, 2548, 2550, 2576, 2578, 2580],
  [240, 244, 250, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 302, 304, 310, 318, 322, 324, 328, 330, 332, 334, 336, 338, 340, 342, 344, 346, 372, 374, 376, 388, 396, 402, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 456, 462, 466, 474, 476, 480, 482, 484, 486, 488, 490, 492, 494, 496, 498, 524, 526, 528, 540, 544, 554, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 606, 608, 614, 618, 622, 628, 632, 634, 636, 638, 640, 642, 644, 646, 648, 650, 676, 678, 680, 2514, 2518, 2522, 2526, 2528, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2546, 2548, 2550, 2576, 2578, 2580],
  [240, 262, 264, 266, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 298, 300, 302, 304, 310, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 344, 346, 372, 388, 414, 416, 418, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 456, 462, 466, 472, 474, 476, 478, 480, 482, 484, 486, 488, 496, 498, 524, 2514, 2518, 2522, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2548, 2550, 2576],
  [240, 244, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 298, 300, 302, 304, 310, 318, 322, 324, 326, 328, 330, 332, 334, 336, 372, 388, 396, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 456, 462, 466, 474, 476, 478, 480, 482, 484, 486, 488, 524, 540, 544, 566, 568, 570, 572, 574, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 602, 604, 606, 608, 614, 618, 622, 628, 630, 632, 634, 636, 638, 640, 676, 2514, 2518, 2522, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2576],
  [240, 244, 250, 252, 254, 256, 258, 260, 262, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 298, 304, 310, 318, 322, 324, 340, 342, 344, 346, 376, 378, 388, 396, 402, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 448, 450, 456, 462, 466, 474, 476, 492, 494, 496, 498, 528, 530, 540, 544, 554, 556, 558, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 600, 602, 608, 614, 618, 622, 628, 644, 646, 648, 650, 680, 682, 2514, 2518, 2522, 2526, 2528, 2544, 2546, 2548, 2550, 2580, 2582],
  [688, 706, 708, 710, 712, 714, 716, 718, 720, 722, 724, 726, 752, 754],
  [688, 706, 708, 710, 712, 714, 716, 718, 752, 754, 1616, 1618, 1620, 1622, 1624, 1626, 1628, 1630, 1664, 1666],
  [240, 244, 248, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 298, 300, 302, 304, 310, 318, 322, 326, 328, 330, 332, 334, 336, 372, 388, 396, 400, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 456, 462, 466, 474, 478, 480, 482, 484, 486, 488, 524, 540, 544, 552, 566, 568, 570, 572, 574, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 602, 604, 606, 608, 614, 618, 622, 630, 632, 634, 636, 638, 640, 676, 692, 696, 700, 718, 720, 722, 724, 726, 728, 730, 732, 734, 736, 738, 740, 742, 744, 746, 748, 750, 754, 756, 758, 760, 766, 770, 774, 778, 784, 786, 788, 790, 792, 828, 2514, 2518, 2522, 2526, 2530, 2532, 2534, 2536, 2538, 2540, 2576],
  [688, 706, 708, 710, 712, 714, 716, 728, 730, 732, 734, 736, 738, 740, 742, 744, 746, 748, 750, 752, 754, 1616, 1618, 1620, 1622, 1624, 1626, 1628, 1640, 1642, 1644, 1646, 1648, 1650, 1652, 1654, 1656, 1658, 1660, 1662, 1664, 1666]
]

def rowsAtPart190 : Array (List ℕ) := #[
  [688, 706, 708, 710, 712, 714, 716, 728, 730, 732, 734, 736, 738, 740, 742, 744, 746, 748, 750, 752, 756, 1616, 1618, 1620, 1622, 1624, 1626, 1628, 1640, 1642, 1644, 1646, 1648, 1650, 1652, 1654, 1656, 1658, 1660, 1662, 1664, 1668, 2590, 2592, 2594, 2596, 2598, 2600, 2602, 2618, 2620, 2622, 2624, 2626, 2658, 2664, 2680, 2682, 2684, 2686, 2688, 2690, 2692, 2704, 2706, 2708, 2710, 2712, 2714, 2716, 2718, 2720, 2722, 2724, 2726, 2728, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2770, 2772, 2774, 2776, 2778, 2806],
  [762, 784, 828, 830, 1618, 1620, 1664, 1666],
  [762, 784, 812, 828, 832, 1618, 1620, 1648, 1664, 1668, 2590, 2592, 2594, 2596, 2598, 2600, 2602, 2604, 2610, 2612, 2614, 2616, 2618, 2620, 2622, 2624, 2626, 2628, 2630, 2632, 2634, 2638, 2640, 2642, 2644, 2646, 2648, 2650, 2658, 2664, 2682, 2684, 2712, 2728, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2756, 2762, 2764, 2766, 2768, 2770, 2772, 2774, 2776, 2778, 2780, 2782, 2784, 2786, 2790, 2792, 2794, 2796, 2798, 2800, 2802, 2806],
  [240, 244, 248, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 298, 300, 302, 304, 310, 318, 322, 326, 328, 330, 332, 334, 336, 388, 396, 400, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 448, 450, 452, 454, 456, 462, 466, 474, 478, 480, 482, 484, 486, 488, 540, 544, 552, 566, 568, 570, 572, 574, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 600, 602, 604, 606, 608, 614, 618, 622, 630, 632, 634, 636, 638, 640, 692, 696, 700, 718, 720, 722, 724, 726, 728, 730, 732, 734, 736, 738, 740, 742, 744, 746, 748, 750, 752, 754, 756, 758, 760, 766, 770, 774, 778, 784, 786, 788, 790, 792, 2514, 2518, 2522, 2526, 2530, 2532, 2534, 2536, 2538, 2540],
  [240, 244, 248, 250, 252, 254, 256, 258, 260, 262, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 304, 310, 318, 322, 340, 342, 344, 346, 372, 374, 376, 378, 388, 396, 400, 402, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 462, 466, 474, 492, 494, 496, 498, 524, 526, 528, 530, 540, 544, 552, 554, 556, 558, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 614, 618, 622, 644, 646, 648, 650, 676, 678, 680, 682, 692, 696, 700, 706, 708, 710, 712, 714, 716, 718, 728, 730, 732, 734, 736, 738, 740, 742, 744, 746, 748, 750, 2514, 2518, 2522, 2526, 2544, 2546, 2548, 2550, 2576, 2578, 2580, 2582],
  [240, 244, 248, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 298, 304, 310, 318, 322, 326, 376, 378, 388, 396, 400, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 448, 450, 456, 462, 466, 474, 478, 528, 530, 540, 544, 552, 556, 558, 560, 562, 564, 566, 568, 570, 572, 574, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 600, 602, 608, 614, 618, 622, 630, 680, 682, 692, 696, 700, 708, 710, 712, 714, 716, 718, 720, 722, 724, 726, 728, 730, 732, 734, 736, 738, 740, 742, 744, 746, 748, 750, 752, 754, 760, 766, 770, 774, 778, 832, 834, 844, 848, 852, 856, 862, 864, 866, 868, 870, 872, 874, 876, 878, 880, 882, 884, 886, 888, 890, 892, 894, 896, 898, 900, 902, 904, 906, 2514, 2518, 2522, 2526, 2530, 2580, 2582],
  [840, 862, 864, 866, 868, 870, 872, 904, 908, 1620, 1622, 1624, 1626, 1628, 1630, 1632, 1664, 1668, 2590, 2592, 2594, 2596, 2598, 2600, 2602, 2604, 2606, 2622, 2624, 2626, 2628, 2630, 2632, 2634, 2636, 2638, 2640, 2642, 2644, 2646, 2648, 2650, 2658, 2664, 2684, 2686, 2688, 2690, 2692, 2694, 2696, 2728, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2756, 2758, 2774, 2776, 2778, 2780, 2782, 2784, 2786, 2788, 2790, 2792, 2794, 2796, 2798, 2800, 2802, 2806],
  [840, 862, 900, 902, 904, 908, 1620, 1622, 1660, 1662, 1664, 1668, 2590, 2592, 2594, 2596, 2598, 2600, 2602, 2604, 2606, 2612, 2614, 2616, 2618, 2620, 2622, 2624, 2626, 2628, 2630, 2632, 2634, 2636, 2638, 2640, 2642, 2644, 2646, 2658, 2664, 2684, 2686, 2724, 2726, 2728, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2756, 2758, 2764, 2766, 2768, 2770, 2772, 2774, 2776, 2778, 2780, 2782, 2784, 2786, 2788, 2790, 2792, 2794, 2796, 2798, 2806],
  [840, 880, 882, 884, 886, 888, 890, 892, 894, 896, 898, 900, 902, 904, 906, 1620, 1640, 1642, 1644, 1646, 1648, 1650, 1652, 1654, 1656, 1658, 1660, 1662, 1664, 1666],
  [840, 900, 902, 904, 908, 1620, 1660, 1662, 1664, 1668, 2590, 2592, 2594, 2596, 2598, 2600, 2602, 2604, 2606, 2610, 2612, 2614, 2616, 2618, 2620, 2622, 2624, 2626, 2628, 2630, 2632, 2634, 2636, 2638, 2640, 2642, 2644, 2646, 2658, 2664, 2684, 2724, 2726, 2728, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2756, 2758, 2762, 2764, 2766, 2768, 2770, 2772, 2774, 2776, 2778, 2780, 2782, 2784, 2786, 2788, 2790, 2792, 2794, 2796, 2798, 2806],
  [240, 244, 248, 252, 254, 256, 258, 260, 262, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 304, 310, 318, 322, 326, 340, 342, 344, 346, 372, 374, 376, 378, 388, 396, 400, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 462, 466, 474, 478, 492, 494, 496, 498, 524, 526, 528, 530, 540, 544, 552, 556, 558, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 614, 618, 622, 630, 644, 646, 648, 650, 676, 678, 680, 682, 692, 696, 700, 708, 710, 712, 714, 716, 718, 728, 730, 732, 734, 736, 738, 740, 742, 744, 746, 748, 750, 760, 766, 770, 774, 778, 796, 798, 800, 802, 828, 830, 832, 834, 844, 848, 852, 856, 862, 864, 866, 868, 870, 880, 882, 884, 886, 888, 890, 892, 894, 896, 898, 900, 902, 2514, 2518, 2522, 2526, 2530, 2544, 2546, 2548, 2550, 2576, 2578, 2580, 2582],
  [840, 862, 864, 866, 868, 870, 872, 874, 876, 878, 884, 886, 888, 890, 892, 894, 896, 898, 900, 902, 904, 906],
  [1661],
  [871, 840, 1620, 1640, 1642, 1644, 1646, 1648, 1650, 1652, 1654, 1656, 1658, 1662, 1664, 1666],
  [863, 882, 840, 906, 1620, 1640, 1642, 1644, 1646, 1648, 1650, 1652, 1654, 1656, 1658, 1662, 1664, 1666],
  [863, 840, 906, 1620, 1640, 1642, 1644, 1646, 1648, 1650, 1652, 1654, 1656, 1658, 1662, 1664, 1666],
  [867, 904, 906, 840, 1620, 1640, 1642, 1644, 1646, 1648, 1650, 1652, 1654, 1656, 1658, 1662, 1664, 1666],
  [904, 840, 864, 906, 1620, 1622, 1624, 1626, 1640, 1664, 1666, 1642, 1644, 1646, 1648, 1650, 1652, 1654, 1656, 1658, 1662],
  [55, 8, 28, 10, 16, 18, 20, 22, 24, 26, 34, 36, 38, 40, 42, 64, 66, 68, 70],
  [45, 12, 28, 8, 16, 18, 20, 22, 24, 26, 10, 34, 36, 38, 40, 42, 64, 66, 68, 70]
]

def rowsAtPart191 : Array (List ℕ) := #[
  [67, 14, 26, 12, 16, 18, 20, 22, 24, 8, 28, 10, 34, 36, 38, 40, 42, 68, 70],
  [37, 64, 16, 22, 24, 20, 70, 26, 14, 34, 46, 48, 50, 52, 56, 18, 66, 2516, 2518, 2520, 2544, 2546, 2548, 2550, 2576, 2580, 2582],
  [2581],
  [1649],
  [1647],
  [1670, 1662, 1666, 1664],
  [47, 10, 18, 20, 22, 24, 64, 16, 26, 66, 68, 70],
  [67, 68, 18, 20, 22, 24, 8, 16, 70],
  [2539],
  [31, 74, 14, 38, 12, 34, 40, 42, 36, 46, 48, 50, 52, 8, 54, 44, 56, 64, 66, 10, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2540, 2576, 2578],
  [74, 32, 14, 38, 12, 34, 40, 42, 36, 46, 48, 50, 52, 8, 56, 64, 66, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2540, 2576, 2578, 70, 16, 18, 20, 22, 24, 68, 26, 28, 10],
  [32, 28, 70, 10, 16, 18, 20, 22, 24, 68, 14, 26, 66, 34, 38, 12, 40, 42, 64, 8, 36, 46, 48, 50, 52, 56, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2540, 2576, 2578],
  [28, 12, 14, 38, 10, 34, 40, 42, 36, 46, 48, 50, 52, 8, 56, 64, 66, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2540, 2576, 2578, 70, 16, 18, 20, 22, 24, 68, 26],
  [12, 2524, 14, 38, 34, 40, 42, 36, 46, 48, 50, 52, 8, 56, 64, 66, 10, 2526, 2528, 2530, 2532, 2534, 2536, 2540, 2576, 2578, 70, 16, 18, 20, 22, 24, 68, 26],
  [2582, 36, 22, 18, 70, 24, 10, 46, 48, 50, 52, 34, 56, 26, 8, 64, 66, 2544, 2546, 2548, 2550, 14, 38, 40, 42, 20, 16, 68, 2516],
  [2583],
  [2519],
  [2523],
  [2521],
  [2549]
]

def rowsAtPart192 : Array (List ℕ) := #[
  [2535],
  [2547],
  [2531],
  [2545],
  [2514, 2516],
  [13, 2550, 2576],
  [31, 54, 12, 34, 36, 46, 48, 50, 52, 8, 14, 44, 56, 64, 66, 10, 2524, 2526, 2528, 2532, 2536, 2540, 2576, 2578],
  [69, 54, 16, 20, 22, 24, 10, 18, 56, 46, 48, 50, 34, 70, 52, 44, 8, 26, 64, 66, 14, 30, 2550, 2576],
  [33, 62, 16, 18, 20, 22, 24, 68, 10, 60, 34, 28, 26, 36, 46, 70, 48, 50, 52, 8, 64, 66, 56, 2516],
  [62, 60, 16, 18, 20, 22, 24, 10, 34, 28, 26, 46, 70, 48, 50, 52, 8, 64, 66, 56, 2516, 44, 54, 14],
  [63, 28, 10, 16, 18, 20, 22, 24, 70, 14, 26, 66, 34, 68, 12, 64, 8, 36, 46, 48, 50, 52, 56, 2524, 2526, 2528, 2532, 2536, 2540, 2576, 2578],
  [28, 54, 16, 18, 20, 22, 24, 70, 14, 26, 66, 34, 64, 8, 46, 48, 50, 52, 56, 2516, 44, 10],
  [54, 26, 34, 46, 48, 50, 52, 8, 56, 64, 66, 10, 70, 16, 18, 20, 22, 24, 14, 2516, 44],
  [26, 70, 10, 16, 18, 20, 22, 24, 34, 8, 66, 64, 46, 48, 50, 52, 56, 14, 2516, 44],
  [27, 44, 10, 14, 34, 46, 48, 50, 52, 8, 12, 56, 64, 66, 2524, 2526, 2528, 2532, 2536, 2540, 2576, 2578],
  [71, 2516],
  [23, 54, 38, 40, 10, 34, 14, 42, 36, 46, 48, 50, 52, 8, 12, 44, 56, 64, 66, 2524, 2526, 2528, 2532, 2536, 2540, 2576, 2578],
  [59, 54, 22, 26, 14, 66, 34, 64, 8, 46, 48, 50, 52, 56, 2516, 44, 10],
  [19, 54, 38, 40, 10, 34, 14, 42, 36, 46, 48, 50, 52, 8, 12, 44, 56, 58, 64, 66, 2524, 2526, 2528, 2532, 2536, 2540, 2576, 2578],
  [61, 74, 14, 26, 34, 40, 42, 36, 46, 48, 50, 52, 8, 56, 64, 66, 2524, 2526, 2528, 2532, 2536, 2540, 2576, 2578, 70, 22, 18, 12, 38, 10]
]

def rowsAtPart193 : Array (List ℕ) := #[
  [63, 18, 10, 22, 70, 14, 26, 66, 34, 12, 64, 8, 36, 46, 48, 50, 52, 56, 2524, 2526, 2528, 2532, 2536, 2540, 2576, 2578],
  [74, 54, 38, 40, 10, 34, 14, 42, 36, 46, 48, 50, 52, 8, 12, 44, 56, 58, 64, 66, 2524, 2526, 2528, 2532, 2536, 2540, 2576, 2578, 26, 70],
  [54, 44, 26, 34, 8, 66, 64, 46, 48, 50, 52, 56, 14, 2516, 10, 38, 40, 42, 36],
  [55, 26, 10, 38, 34, 64, 36, 40, 42, 8, 66, 70],
  [45, 22, 38, 18, 8, 26, 10, 34, 64, 36, 40, 42, 12, 66, 70],
  [22, 18, 40, 10, 38, 34, 42, 26, 36, 46, 48, 50, 52, 8, 64, 66, 56, 2516],
  [23, 54, 40, 10, 34, 38, 42, 36, 46, 48, 50, 52, 8, 12, 56, 64, 66, 2524, 2526, 2528, 2532, 2536, 2540, 2576, 2578],
  [26, 34, 40, 10, 38, 42, 36, 46, 48, 50, 52, 8, 56, 64, 66, 2516],
  [34, 64, 46, 48, 50, 52, 8, 56, 10, 66, 40, 38, 42, 36, 2516],
  [64, 46, 48, 42, 56, 52, 50, 66, 38, 2516, 40, 8, 10, 36],
  [65, 56, 70, 40, 10, 8, 38, 42, 36, 12],
  [56, 8, 10, 38, 40, 42, 66, 48, 52, 50, 2516, 36],
  [8, 66, 10, 38, 40, 42, 48, 52, 50, 2516, 36],
  [66, 10, 52, 48, 2516, 50, 38, 40, 42, 36],
  [10, 36, 38, 40, 42, 52, 48, 2516, 50],
  [11, 2516],
  [43, 2516],
  [39, 34, 22, 18, 24, 26, 8, 66, 20, 64, 48, 50, 52, 56, 16, 2516],
  [46, 14, 16, 18, 20, 22, 24, 26, 34, 64, 66, 8, 48, 50, 52, 56, 2516],
  [47, 34, 18, 20, 22, 24, 64, 10, 16, 38, 42, 26, 66, 70]
]

def rowsAtPart194 : Array (List ℕ) := #[
  [35, 2516],
  [41, 2516],
  [37, 20, 22, 24, 66, 16, 46, 48, 50, 52, 18, 2516, 64],
  [20, 16, 18, 24, 66, 64, 48, 50, 52, 22, 2516, 46],
  [21, 2516],
  [48, 52, 50, 2516, 36],
  [49],
  [14, 70, 16, 36, 34, 26, 50, 52, 8, 56, 64, 66, 10, 42, 22, 18, 24, 20, 40, 38],
  [70, 26, 34, 18, 24, 10, 50, 52, 20, 56, 22, 8, 64, 66, 16, 36, 42, 40, 38],
  [71, 42, 40, 10, 38, 34, 36, 50, 52, 8, 56, 64, 66],
  [27, 34, 10, 50, 52, 8, 12, 56, 64, 66, 2524, 2526, 2528, 2532, 2536, 2540, 2576, 2578],
  [42, 34, 18, 24, 10, 50, 52, 20, 56, 22, 8, 64, 66, 16, 36, 40, 38],
  [34, 40, 18, 24, 10, 50, 52, 20, 56, 8, 64, 66, 16, 36, 22, 38],
  [35, 56, 50, 2526, 2524, 52, 10, 64, 66, 8, 2528, 2532, 2536, 2540, 2542, 2550, 2576],
  [56, 38, 18, 24, 10, 50, 52, 20, 8, 64, 66, 16, 36, 22],
  [57, 16, 10, 18, 20, 22, 24, 66, 64, 8],
  [39, 44, 34, 18, 24, 2524, 10, 70, 46, 50, 52, 20, 56, 26, 22, 8, 64, 66, 2550, 2576],
  [44, 46, 34, 18, 24, 10, 70, 22, 50, 52, 20, 26, 8, 64, 66, 16],
  [71],
  [37]
]

def rowsAtPart195 : Array (List ℕ) := #[
  [27],
  [51],
  [225, 1670, 1668, 1644, 1650, 1652, 1654, 1656, 1658, 1662, 1666],
  [159],
  [206, 222, 196, 198, 154, 224, 226, 202, 204, 194],
  [222, 204, 194, 198, 196, 154, 202, 226, 224],
  [865, 1666, 1664, 1620, 1640, 1642, 1644, 1650, 1652, 1654, 1656, 1658, 1662],
  [233, 2514, 2576, 2550, 2524],
  [291, 280, 248, 246, 238, 250, 252, 254, 256, 258, 260, 262, 272, 274, 276, 278, 232, 292, 294, 298],
  [271, 280, 238, 274, 276, 278, 2514, 290, 292, 294, 272, 2524, 2526, 2528, 2532, 2536, 2540, 2542, 2550, 2576, 2578],
  [285, 270, 248, 232, 246, 238, 250, 252, 254, 256, 258, 260, 262, 272, 274, 276, 278, 280, 292, 294, 298],
  [297, 280, 250, 248, 252, 238, 254, 256, 258, 260, 262, 272, 274, 276, 278, 2514, 284, 292, 294, 298, 246, 2524, 2550, 2576],
  [281, 276, 248, 246, 238, 250, 252, 254, 256, 258, 260, 262, 272, 274, 232, 292, 294, 298],
  [277, 272, 248, 246, 238, 250, 252, 254, 256, 258, 260, 262, 232, 298],
  [259, 2514, 2578, 2576, 2550, 2524, 2526, 2528, 2532, 2536, 2540, 2542],
  [1641],
  [1643],
  [1651],
  [2577],
  [2516]
]

def rowsAtPart196 : Array (List ℕ) := #[
  [1645],
  [1653],
  [257, 294, 276, 274, 280, 278, 292, 238, 272],
  [299, 282, 276, 274, 280, 278, 238, 284, 292, 294, 272],
  [286, 288, 282, 262, 272, 274, 276, 278, 280, 290, 284, 238, 292, 294],
  [291, 252, 238, 250, 254, 278, 262, 272, 274, 276, 280, 292, 294, 298],
  [253, 282, 262, 272, 274, 276, 278, 280, 286, 284, 238, 292, 294],
  [291, 252, 238, 278, 262, 272, 274, 276, 280, 292, 294, 298],
  [283, 1664, 1666],
  [247, 256, 238, 282, 298, 250, 278, 254, 252, 290, 292, 294],
  [255, 1664, 1666],
  [299],
  [287, 296, 238, 256, 250, 254, 252, 246, 248, 262, 272, 260, 270],
  [260, 282, 238, 250, 254, 252, 246, 248, 262, 284, 272, 276, 274, 280, 278, 292, 294],
  [282, 284, 272, 276, 274, 280, 278, 262, 238, 292, 294, 250, 254, 252, 246, 248],
  [283, 262, 238, 256, 250, 254, 252, 246, 248, 272, 270],
  [262, 248, 246, 238, 250, 252, 254, 272, 274, 276, 278, 280, 292, 294],
  [263, 280, 276, 238, 274, 278, 292, 294, 272],
  [252, 254, 238, 250, 272, 282, 274, 276, 278, 280, 292, 294],
  [253, 282, 272, 274, 276, 278, 280, 238, 292, 294]
]

def rowsAtPart197 : Array (List ℕ) := #[
  [289, 282, 272, 238, 274, 276, 278, 280, 292, 294],
  [255, 282, 272, 276, 274, 280, 278, 238, 292, 294],
  [282, 280, 276, 274, 272, 278, 238, 292, 294],
  [280, 272, 238, 276, 274, 278, 292, 294],
  [272, 276, 238, 274, 292, 294, 278],
  [276, 274, 278, 292, 294, 238],
  [277],
  [275, 256, 238, 250, 262, 254, 272, 252],
  [293, 260, 238, 250, 262, 254, 256, 252, 246, 248, 272],
  [241],
  [279],
  [260, 248, 262, 254, 250, 252, 256, 246, 238, 272],
  [261],
  [275],
  [293],
  [238],
  [223, 170, 162, 160, 166, 164, 168, 1670, 174, 194, 172, 1654, 1656, 1658, 1662, 1666, 1668],
  [219],
  [321],
  [377, 342, 340, 316, 346, 344, 372]
]

def rowsAtPart198 : Array (List ℕ) := #[
  [342, 316, 340, 346, 344, 372, 304, 310],
  [316, 372, 304, 310, 340, 346, 344],
  [615, 640, 632, 634, 636, 638, 630],
  [767],
  [463, 484, 478, 480, 482, 474, 486, 488],
  [492, 490, 304, 346, 340, 344, 342, 376, 318, 378, 388, 402, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 448, 450, 398, 400, 456, 466, 472, 324, 326, 328, 330, 332, 334, 336, 338, 372, 322, 420, 422, 452, 454, 418, 474, 478, 480, 482, 484, 486, 488, 476, 310],
  [493, 476, 310, 346, 324, 326, 328, 330, 332, 334, 336, 344, 372, 318, 322, 416, 418, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 414, 388, 456, 466, 474, 478, 480, 482, 484, 486, 488, 472, 304],
  [476, 472, 304, 346, 340, 344, 342, 376, 318, 378, 388, 402, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 448, 450, 398, 400, 456, 466, 310, 324, 326, 328, 330, 332, 334, 336, 338, 372, 322, 420, 422, 452, 454, 418, 474, 478, 480, 482, 484, 486, 488, 416],
  [472, 484, 304, 346, 340, 344, 342, 376, 318, 378, 388, 402, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 448, 450, 398, 400, 456, 466, 324, 326, 328, 330, 332, 334, 336, 338, 372, 322, 420, 422, 452, 454, 418, 474, 478, 480, 482, 310, 486, 488, 416],
  [575, 602, 566, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 600, 552, 1664, 1666],
  [693, 736, 720, 722, 724, 726, 728, 730, 732, 734, 718, 748, 750, 752, 754],
  [602, 700, 326, 304, 328, 330, 334, 336, 332, 318, 310, 372, 388, 414, 416, 418, 420, 422, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 396, 400, 614, 424, 474, 480, 482, 466, 478, 488, 486, 540, 484, 524, 544, 552, 572, 570, 576, 566, 580, 578, 584, 586, 588, 456, 592, 594, 596, 598, 582, 604, 606, 608, 590, 618, 622, 630, 632, 634, 636, 638, 640, 676, 692, 696, 322, 718, 720, 722, 724, 726, 728, 730, 732, 734, 736, 738, 740, 742, 744, 746, 748, 750, 568, 756, 758, 760, 754, 770, 774, 778, 784, 786, 788, 790, 792, 828, 600, 1664, 1666],
  [603, 590, 340, 324, 326, 328, 330, 332, 334, 336, 338, 372, 374, 376, 318, 388, 398, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 396, 456, 466, 310, 478, 480, 482, 484, 486, 488, 462, 476, 490, 492, 528, 540, 524, 526, 544, 572, 570, 576, 578, 580, 582, 584, 586, 588, 304, 592, 594, 596, 598, 606],
  [700, 736, 310, 346, 340, 342, 344, 372, 374, 376, 378, 318, 322, 388, 402, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 396, 400, 456, 474, 466, 492, 498, 494, 526, 528, 530, 540, 496, 524, 544, 552, 556, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 614, 618, 622, 644, 646, 648, 650, 676, 678, 680, 682, 554, 696, 558, 692, 718, 728, 730, 732, 734, 304, 738, 740, 742, 744, 746, 748, 750, 326, 328, 330, 334, 336, 332, 416, 418, 420, 422, 450, 452, 454, 480, 482, 478, 488, 486, 484, 572, 570, 604, 606, 630, 632, 634, 636, 638, 640, 602, 720, 722, 724, 726, 568, 756, 760, 754, 770, 774, 778, 784, 786, 788, 790, 792, 828, 600, 1664, 1666],
  [736, 692, 720, 722, 724, 726, 728, 730, 732, 734, 748, 750, 752, 754, 310, 346, 340, 342, 344, 372, 374, 376, 378, 318, 322, 388, 402, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 396, 400, 456, 474, 466, 492, 498, 494, 526, 528, 530, 540, 496, 524, 544, 552, 556, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 614, 618, 622, 644, 646, 648, 650, 676, 678, 680, 682, 554, 696, 558, 718, 304, 738, 740, 742, 744, 746, 326, 328, 330, 334, 336, 332, 416, 418, 420, 422, 450, 452, 454, 480, 482, 478, 488, 486, 484, 572, 570, 604, 606, 630, 632, 634, 636, 638, 640, 602, 568, 756, 760, 770, 774, 778, 784, 786, 788, 790, 792, 828, 600, 1664, 1666],
  [737, 748, 720, 722, 724, 726, 728, 730, 732, 744, 746, 718, 752, 754],
  [740, 692, 722, 724, 726, 556, 560, 728, 734, 748, 750, 730, 754, 310, 346, 340, 342, 344, 372, 374, 376, 378, 318, 322, 388, 402, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 396, 400, 456, 474, 466, 492, 498, 494, 526, 528, 530, 540, 496, 524, 544, 552, 736, 732, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 614, 618, 622, 644, 646, 648, 650, 676, 678, 680, 682, 554, 696, 558, 718, 304, 738, 720, 742, 744, 746, 326, 328, 330, 334, 336, 332, 416, 418, 420, 422, 450, 452, 454, 480, 482, 478, 488, 486, 484, 572, 570, 604, 606, 630, 632, 634, 636, 638, 640, 602, 568, 756, 760, 770, 774, 778, 784, 786, 788, 790, 792, 828, 600, 1664, 1666],
  [741, 732, 718, 720, 722, 724, 726, 728, 730, 736, 734, 748, 750, 754],
  [693, 732, 722, 724, 726, 736, 728, 730, 734, 718, 748, 750, 720, 754],
  [732, 730, 718, 720, 722, 724, 726, 728, 736, 734, 748, 750, 754, 556, 560, 310, 346, 340, 342, 344, 372, 374, 376, 378, 318, 322, 388, 402, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 396, 400, 456, 474, 466, 492, 498, 494, 526, 528, 530, 540, 496, 524, 544, 552, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 614, 618, 622, 644, 646, 648, 650, 676, 678, 680, 682, 554, 696, 558, 304, 738, 742, 746, 326, 328, 330, 334, 336, 332, 416, 418, 420, 422, 450, 452, 454, 480, 482, 478, 488, 486, 484, 572, 570, 604, 606, 630, 632, 634, 636, 638, 640, 602, 568, 756, 760, 770, 774, 778, 784, 786, 788, 790, 792, 828, 600, 1664, 1666]
]

def rowsAtPart199 : Array (List ℕ) := #[
  [733, 754, 720, 722, 724, 726, 718],
  [729, 752, 720, 722, 724, 726, 718, 754],
  [752, 754, 720, 722, 724, 726, 718, 736, 734, 748, 750, 556, 560, 310, 346, 340, 342, 344, 372, 374, 376, 378, 318, 322, 388, 402, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 396, 400, 456, 474, 466, 492, 498, 494, 526, 528, 530, 540, 496, 524, 544, 552, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 614, 618, 622, 644, 646, 648, 650, 676, 678, 680, 682, 554, 696, 558, 304, 738, 742, 746, 326, 328, 330, 334, 336, 332, 416, 418, 420, 422, 450, 452, 454, 480, 482, 478, 488, 486, 484, 572, 570, 604, 606, 630, 632, 634, 636, 638, 640, 602, 568, 756, 760, 770, 774, 778, 784, 786, 788, 790, 792, 828, 600, 1664, 1666],
  [754, 748, 724, 726, 556, 560, 734, 722, 750, 310, 346, 340, 342, 344, 372, 374, 376, 378, 318, 322, 388, 402, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 396, 400, 456, 474, 466, 492, 498, 494, 526, 528, 530, 540, 496, 524, 544, 552, 736, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 614, 618, 622, 644, 646, 648, 650, 676, 678, 680, 682, 554, 696, 558, 718, 304, 738, 720, 742, 746, 326, 328, 330, 334, 336, 332, 416, 418, 420, 422, 450, 452, 454, 480, 482, 478, 488, 486, 484, 572, 570, 604, 606, 630, 632, 634, 636, 638, 640, 602, 568, 756, 760, 770, 774, 778, 784, 786, 788, 790, 792, 828, 600, 1664, 1666],
  [749],
  [761, 1664, 1666],
  [619, 678, 632, 634, 636, 630, 638, 676, 1664, 1666],
  [775, 1664, 1666],
  [344, 346, 304, 340, 484, 376, 318, 388, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 400, 456, 466, 326, 328, 330, 332, 334, 336, 372, 322, 420, 422, 452, 454, 418, 474, 478, 480, 482, 310, 486, 488, 416, 396, 628, 540, 574, 524, 544, 570, 572, 566, 576, 578, 580, 582, 584, 586, 588, 568, 592, 594, 596, 598, 590, 604, 606, 608, 614, 618, 622, 602, 630, 632, 634, 636, 638, 640, 676],
  [345, 374, 304, 318, 322, 326, 328, 330, 332, 334, 336, 372, 310, 376],
  [375],
  [347, 322, 304, 316, 318, 326, 328, 330, 332, 334, 336, 372, 310],
  [322, 330, 304, 316, 318, 326, 328, 310, 332, 334, 336, 372, 344],
  [323],
  [345],
  [316, 346, 310, 372, 304],
  [739, 746, 730, 718, 720, 722, 724, 726, 728, 754],
  [689, 706, 552, 310, 328, 330, 332, 334, 336, 372, 318, 304, 388, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 396, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 400, 566, 590, 570, 572, 568, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 554, 574, 606, 608, 614, 618, 604, 632, 634, 636, 638, 640, 676, 622, 754, 736, 718, 720, 722, 724, 726, 728, 730, 734, 744, 746, 750, 402],
  [706, 708, 552, 310, 328, 330, 332, 334, 336, 372, 318, 304, 388, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 396, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 400, 566, 590, 570, 572, 568, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 554, 574, 606, 608, 614, 618, 604, 632, 634, 636, 638, 640, 676, 622, 754, 736, 718, 720, 722, 724, 726, 728, 730, 734, 744, 746, 750, 710, 714, 712, 402, 752],
  [771, 1664, 1666]
]

def rowsAtPart200 : Array (List ℕ) := #[
  [763, 828, 724, 722, 754, 310, 556, 560, 346, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 474, 466, 540, 524, 544, 726, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 618, 622, 644, 646, 648, 650, 676, 678, 680, 682, 554, 750, 558, 718, 304, 734, 720, 738, 746, 418, 454, 480, 482, 478, 488, 486, 484, 572, 570, 604, 606, 630, 632, 634, 636, 638, 640, 602, 568, 756, 696, 742, 736, 784, 552, 600, 1664, 1666],
  [828, 784, 724, 722, 754, 310, 556, 560, 346, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 474, 466, 540, 524, 544, 726, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 618, 622, 644, 646, 648, 650, 676, 678, 680, 682, 554, 750, 558, 718, 304, 734, 720, 738, 746, 418, 454, 480, 482, 478, 488, 486, 484, 572, 570, 604, 606, 630, 632, 634, 636, 638, 640, 602, 568, 756, 696, 742, 736, 552, 600, 1664, 1666],
  [784, 752, 304, 388, 418, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 424, 474, 480, 482, 466, 478, 488, 540, 486, 544, 570, 572, 576, 578, 580, 582, 584, 586, 588, 456, 592, 594, 596, 598, 618, 604, 606, 608, 484, 630, 632, 634, 636, 638, 640, 568, 718, 720, 722, 724, 726, 754, 310, 728, 734, 692, 742, 744, 746, 730, 750, 740, 602, 756, 700, 622, 590, 574, 696, 758, 736, 346, 372, 524, 676, 1664, 1666],
  [841, 904, 318, 326, 304, 376, 388, 310, 378, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 448, 450, 396, 400, 456, 474, 466, 478, 462, 540, 528, 530, 544, 552, 574, 560, 562, 566, 568, 570, 572, 564, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 600, 602, 608, 614, 618, 622, 630, 680, 682, 556, 770, 558, 736, 692, 712, 714, 716, 718, 720, 722, 724, 726, 728, 730, 734, 700, 740, 742, 744, 746, 708, 750, 752, 754, 760, 696, 774, 710, 832, 834, 778, 404, 864],
  [904, 692, 310, 304, 346, 372, 388, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 396, 400, 406, 456, 466, 478, 462, 474, 498, 494, 526, 528, 530, 540, 496, 524, 544, 492, 556, 560, 562, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 614, 618, 552, 630, 622, 646, 648, 650, 676, 678, 680, 682, 564, 644, 558, 404, 710, 714, 712, 718, 728, 730, 734, 716, 740, 742, 744, 746, 708, 750, 696, 700, 736, 798, 800, 802, 828, 830, 832, 834, 778, 796, 1664, 1666, 416, 418, 420, 422, 448, 450, 574, 568, 570, 572, 600, 602, 720, 722, 724, 726, 752, 754],
  [707, 744, 304, 346, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 466, 478, 474, 540, 524, 544, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 618, 630, 622, 676, 718, 728, 730, 310, 746, 1664, 1666, 418, 574, 568, 570, 572, 602, 720, 722, 724, 726, 754, 454, 480, 482, 488, 486, 604, 606, 484, 632, 634, 636, 638, 640],
  [713, 700, 552, 310, 328, 330, 332, 334, 336, 372, 318, 304, 388, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 396, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 400, 566, 590, 570, 572, 568, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 554, 574, 606, 608, 614, 618, 604, 632, 634, 636, 638, 640, 676, 622, 754, 706, 718, 720, 722, 724, 726, 728, 730, 736, 734, 744, 746, 750, 742, 402, 696],
  [759, 712, 310, 328, 330, 332, 334, 336, 372, 318, 304, 388, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 396, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 400, 566, 590, 570, 572, 568, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 554, 574, 606, 608, 614, 618, 604, 632, 634, 636, 638, 640, 676, 622, 754, 706, 718, 720, 722, 724, 726, 728, 730, 736, 744, 746, 750, 734, 552, 402],
  [700, 696, 310, 328, 330, 332, 334, 336, 372, 318, 304, 388, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 396, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 400, 566, 590, 570, 572, 568, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 554, 574, 606, 608, 614, 618, 604, 632, 634, 636, 638, 640, 676, 622, 754, 706, 718, 720, 722, 724, 726, 728, 730, 736, 744, 746, 750, 734, 402, 742, 552],
  [701, 734, 310, 328, 330, 332, 334, 336, 372, 318, 304, 388, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 396, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 400, 566, 590, 570, 572, 568, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 554, 574, 606, 608, 614, 618, 604, 632, 634, 636, 638, 640, 676, 622, 754, 706, 718, 720, 722, 724, 726, 728, 730, 736, 744, 746, 750, 552, 402],
  [711, 734, 328, 330, 332, 334, 336, 372, 318, 304, 388, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 396, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 400, 566, 590, 570, 572, 568, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 554, 574, 606, 608, 614, 618, 604, 632, 634, 636, 638, 640, 676, 622, 754, 706, 718, 720, 722, 724, 726, 728, 730, 736, 744, 746, 750, 310, 402, 552],
  [697, 734, 310, 328, 330, 332, 334, 336, 372, 318, 304, 388, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 396, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 400, 566, 590, 570, 572, 568, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 554, 574, 606, 608, 614, 618, 604, 632, 634, 636, 638, 640, 676, 622, 754, 706, 718, 720, 722, 724, 726, 728, 730, 736, 744, 746, 750, 552, 402],
  [734, 750, 310, 328, 330, 332, 334, 336, 372, 318, 304, 388, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 396, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 400, 566, 590, 570, 572, 568, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 554, 574, 606, 608, 614, 618, 604, 632, 634, 636, 638, 640, 676, 622, 754, 706, 718, 720, 722, 724, 726, 728, 730, 736, 744, 746, 552, 402],
  [735, 706, 730, 754, 718, 720, 722, 724, 726, 728, 744, 746, 688],
  [752, 712, 730, 706, 718, 720, 722, 724, 726, 728, 710, 754, 744, 746, 688, 310, 328, 330, 332, 334, 336, 372, 318, 304, 388, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 396, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 400, 566, 590, 570, 572, 568, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 554, 574, 606, 608, 614, 618, 604, 632, 634, 636, 638, 640, 676, 622, 552, 402],
  [712, 710, 304, 346, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 474, 466, 462, 492, 498, 494, 526, 528, 530, 540, 496, 524, 544, 556, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 614, 618, 552, 622, 646, 648, 650, 676, 678, 680, 682, 554, 644, 558, 706, 310, 718, 728, 730, 744, 746, 720, 722, 724, 726, 754, 688, 418, 454, 480, 482, 484, 486, 488, 570, 572, 568, 602, 574, 606, 604, 632, 634, 636, 638, 640],
  [713, 706, 310, 328, 330, 332, 334, 336, 372, 318, 304, 388, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 396, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 400, 566, 590, 570, 572, 568, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 554, 574, 606, 608, 614, 618, 604, 632, 634, 636, 638, 640, 676, 622, 754, 552, 718, 720, 722, 724, 726, 728, 730, 734, 744, 746, 402],
  [745, 726, 718, 720, 722, 724, 754, 688],
  [731, 706, 754, 710, 712, 718, 720, 722, 724, 726, 688],
  [707, 744, 346, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 466, 478, 474, 540, 524, 544, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 618, 630, 622, 676, 718, 304, 310, 1664, 1666, 418, 574, 568, 570, 572, 602, 720, 722, 724, 726, 754, 454, 480, 482, 488, 486, 604, 606, 484, 632, 634, 636, 638, 640]
]

def rowsAtPart201 : Array (List ℕ) := #[
  [729, 726, 722, 724, 720, 718, 754],
  [727, 1664, 1666],
  [719, 730, 744, 706, 746, 712, 710, 728, 754, 1664, 1666],
  [711, 746, 330, 332, 334, 336, 372, 318, 304, 388, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 452, 454, 396, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 400, 566, 590, 570, 572, 568, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 554, 574, 606, 608, 614, 618, 604, 632, 634, 636, 638, 640, 676, 622, 754, 706, 726, 728, 744, 328, 310, 402, 552],
  [745],
  [479, 402, 304, 310, 346, 372, 388, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 398, 400, 456, 466, 524],
  [347],
  [631, 606, 310, 476, 490, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 456, 474, 466, 480, 482, 484, 486, 488, 462, 494, 492, 498, 524, 526, 528, 540, 496, 576, 544, 580, 578, 584, 586, 588, 582, 592, 594, 596, 598, 304, 608, 554, 618, 590, 632, 634, 636, 638, 640, 622, 676],
  [730, 706, 372, 304, 388, 418, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 566, 590, 570, 572, 568, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 554, 574, 606, 608, 614, 618, 604, 632, 634, 636, 638, 640, 676, 622, 754, 552, 718, 720, 722, 724, 726, 310, 746, 494, 526, 528, 530, 496, 492, 498, 562, 564, 556, 560, 650, 678, 680, 682, 644, 558, 646, 648, 688],
  [785, 844, 310, 304, 372, 388, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 396, 400, 406, 456, 466, 478, 462, 474, 498, 494, 526, 528, 530, 540, 496, 524, 544, 492, 556, 560, 562, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 614, 618, 552, 630, 622, 646, 648, 650, 676, 678, 680, 682, 564, 644, 558, 770, 692, 714, 708, 712, 718, 728, 730, 732, 734, 716, 738, 740, 742, 746, 710, 750, 760, 696, 774, 700, 736, 404, 848, 828, 778, 852, 856, 862, 864, 866, 868, 870, 880, 882, 884, 886, 888, 890, 892, 894, 896, 898, 900, 902],
  [801, 784, 326, 328, 330, 334, 336, 318, 310, 332, 304, 388, 418, 420, 422, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 414, 450, 452, 454, 396, 416, 400, 424, 474, 480, 482, 466, 478, 488, 540, 486, 462, 552, 544, 570, 572, 774, 576, 578, 580, 582, 584, 586, 588, 456, 592, 594, 596, 598, 618, 604, 566, 606, 608, 484, 600, 630, 632, 634, 636, 638, 640, 568, 760, 770, 718, 720, 722, 724, 726, 754, 752, 734, 738, 692, 742, 746, 730, 750, 740, 602, 756, 700, 622, 590, 574, 696, 758, 736, 778, 448],
  [791, 844, 310, 304, 372, 388, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 396, 400, 406, 456, 466, 478, 462, 474, 498, 494, 526, 528, 530, 540, 496, 524, 544, 492, 556, 560, 562, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 614, 618, 552, 630, 622, 646, 648, 650, 676, 678, 680, 682, 564, 644, 558, 770, 692, 714, 708, 712, 718, 728, 730, 732, 734, 716, 738, 740, 742, 746, 710, 750, 760, 696, 774, 700, 736, 404, 848, 800, 828, 778, 852, 856, 862, 864, 866, 868, 870, 880, 882, 884, 886, 888, 890, 892, 894, 896, 898, 900, 902],
  [797, 784, 326, 328, 330, 334, 336, 318, 310, 332, 304, 388, 418, 420, 422, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 414, 450, 452, 454, 396, 416, 400, 424, 474, 480, 482, 466, 478, 488, 540, 486, 462, 552, 544, 570, 572, 774, 576, 578, 580, 582, 584, 586, 588, 456, 592, 594, 596, 598, 618, 604, 566, 606, 608, 484, 600, 630, 632, 634, 636, 638, 640, 568, 760, 770, 718, 720, 722, 724, 726, 754, 752, 734, 738, 692, 742, 746, 730, 750, 740, 602, 756, 700, 622, 590, 574, 696, 758, 736, 778, 448, 790],
  [787, 844, 310, 304, 372, 388, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 396, 400, 406, 456, 466, 478, 462, 474, 498, 494, 526, 528, 530, 540, 496, 524, 544, 492, 556, 560, 562, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 614, 618, 552, 630, 622, 646, 648, 650, 676, 678, 680, 682, 564, 644, 558, 770, 692, 714, 708, 712, 718, 728, 730, 732, 734, 716, 738, 740, 742, 746, 710, 750, 760, 696, 774, 700, 736, 404, 848, 800, 828, 796, 778, 852, 856, 862, 864, 866, 868, 870, 880, 882, 884, 886, 888, 890, 892, 894, 896, 898, 900, 902],
  [803, 784, 326, 328, 330, 334, 336, 318, 310, 332, 304, 388, 418, 420, 422, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 414, 450, 452, 454, 396, 416, 400, 424, 474, 480, 482, 466, 478, 488, 540, 486, 462, 552, 544, 570, 572, 774, 576, 578, 580, 582, 584, 586, 588, 456, 592, 594, 596, 598, 618, 604, 566, 606, 608, 484, 600, 630, 632, 634, 636, 638, 640, 568, 760, 770, 718, 720, 722, 724, 726, 754, 752, 734, 738, 692, 742, 746, 730, 750, 740, 602, 756, 700, 622, 590, 574, 696, 758, 736, 778, 448, 790, 786],
  [789, 844, 310, 304, 372, 388, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 396, 400, 406, 456, 466, 478, 462, 474, 498, 494, 526, 528, 530, 540, 496, 524, 544, 492, 556, 560, 562, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 614, 618, 552, 630, 622, 646, 648, 650, 676, 678, 680, 682, 564, 644, 558, 770, 692, 714, 708, 712, 718, 728, 730, 732, 734, 716, 738, 740, 742, 746, 710, 750, 760, 696, 774, 700, 736, 404, 848, 800, 828, 796, 802, 778, 852, 856, 862, 864, 866, 868, 870, 880, 882, 884, 886, 888, 890, 892, 894, 896, 898, 900, 902],
  [905, 778, 304, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 466, 478, 462, 474, 540, 524, 544, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 618, 622, 676, 770, 692, 714, 708, 712, 718, 730, 734, 716, 738, 740, 742, 746, 710, 750, 760, 696, 774, 700, 736, 828, 310, 418, 454, 480, 482, 488, 486, 570, 572, 604, 606, 484, 632, 634, 636, 638, 640, 568, 720, 722, 724, 726, 754, 752, 602, 756, 574, 758],
  [209],
  [575, 602, 310, 552, 404, 372, 318, 388, 400, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 396, 398, 456, 466, 462, 492, 498, 494, 528, 530, 540, 496, 524, 544, 402, 304, 558, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 556],
  [603, 606, 372, 318, 462, 388, 590, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 396, 456, 310, 478, 480, 482, 484, 486, 488, 466, 490, 492, 528, 540, 524, 526, 544, 476, 576, 578, 580, 582, 584, 586, 588, 304, 592, 594, 596, 598, 326]
]

def rowsAtPart202 : Array (List ℕ) := #[
  [455, 408, 400, 404, 406, 396, 410, 412, 414, 424, 426, 428, 430, 432, 444, 446],
  [607, 602, 310, 552, 404, 372, 318, 388, 400, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 396, 398, 456, 466, 462, 492, 498, 494, 528, 530, 540, 496, 524, 544, 402, 304, 558, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 556],
  [550, 602, 326, 372, 318, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 396, 456, 466, 310, 478, 462, 492, 528, 540, 524, 526, 544, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 552, 404, 400, 406, 408, 410, 412, 414, 498, 494, 530, 496, 304, 558, 560, 562, 564, 566, 556],
  [717, 572, 304, 388, 372, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 566, 590, 418, 730, 570, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 568, 574, 606, 608, 614, 618, 604, 554, 634, 636, 638, 640, 676, 622, 632, 552, 718, 310, 746, 494, 526, 528, 530, 496, 492, 498, 562, 564, 556, 560, 650, 678, 680, 682, 644, 558, 646, 648],
  [715, 572, 304, 388, 372, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 566, 590, 418, 730, 570, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 568, 574, 606, 608, 614, 618, 604, 554, 634, 636, 638, 640, 676, 622, 632, 552, 718, 310, 746, 494, 526, 528, 530, 496, 492, 498, 562, 564, 556, 560, 650, 678, 680, 682, 644, 558, 646, 648],
  [649, 676, 622, 318, 614, 424, 426, 428, 430, 432, 434, 436, 438, 440, 388, 444, 446, 442, 414, 484, 326, 372, 454, 456, 400, 480, 482, 310, 486, 488, 396, 466, 540, 524, 544, 570, 572, 474, 576, 578, 580, 582, 584, 586, 588, 568, 592, 594, 596, 598, 590, 574, 606, 608, 478, 618, 566, 602, 630, 604, 304],
  [651, 628, 622, 318, 614, 424, 426, 428, 430, 432, 434, 436, 438, 440, 388, 444, 446, 442, 414, 484, 326, 372, 454, 456, 400, 480, 482, 310, 486, 488, 396, 466, 540, 524, 544, 570, 572, 474, 576, 578, 580, 582, 584, 586, 588, 568, 592, 594, 596, 598, 590, 574, 606, 608, 478, 618, 566, 602, 630, 604, 304, 676],
  [574, 570, 614, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 456, 466, 474, 645, 484, 486, 488, 310, 540, 524, 544, 480, 482, 462, 576, 578, 580, 582, 584, 586, 588, 572, 592, 594, 596, 598, 590, 304, 606, 608, 566, 618, 630, 602, 622, 640, 676],
  [575, 492, 404, 372, 388, 400, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 396, 398, 456, 466, 462, 310, 498, 494, 528, 530, 540, 496, 524, 544, 402, 304, 602, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598],
  [573, 552, 310, 304, 404, 372, 388, 400, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 396, 398, 456, 466, 462, 492, 498, 494, 528, 530, 540, 496, 524, 544, 402, 602, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598],
  [552, 482, 310, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 466, 462, 540, 524, 544, 602, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 614, 454, 474, 645, 484, 486, 488, 480, 304, 606, 608, 618, 630, 622, 640, 676],
  [482, 480, 606, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 456, 466, 310, 304, 484, 486, 488, 462, 540, 524, 544, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 602, 566, 614, 474, 645, 608, 618, 630, 622, 640, 676],
  [483, 462, 304, 402, 340, 376, 318, 378, 388, 342, 404, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 448, 450, 398, 400, 456, 466, 310],
  [553, 572, 606, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 456, 466, 310, 480, 484, 486, 488, 462, 490, 492, 528, 540, 524, 526, 544, 574, 304, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 476],
  [637, 650, 310, 644, 340, 404, 376, 378, 318, 388, 324, 342, 406, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 408, 450, 396, 402, 456, 474, 466, 462, 448, 600, 498, 528, 530, 540, 494, 496, 544, 492, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 476, 602, 608, 614, 618, 556, 554, 622, 648, 304, 558, 628],
  [683, 628, 304, 614, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 456, 466, 474, 568, 604, 484, 486, 488, 310, 540, 524, 544, 480, 462, 576, 578, 580, 582, 584, 586, 588, 572, 592, 594, 596, 598, 590, 570, 606, 608, 566, 618, 630, 602, 476, 574, 622, 640, 636, 676],
  [639, 650, 310, 644, 340, 404, 376, 378, 318, 388, 324, 342, 406, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 408, 450, 396, 402, 456, 474, 466, 462, 448, 600, 498, 528, 530, 540, 494, 496, 544, 492, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 476, 602, 608, 614, 618, 556, 554, 622, 648, 304, 558, 682, 628],
  [647, 628, 304, 614, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 456, 466, 474, 568, 604, 484, 486, 488, 310, 540, 524, 544, 480, 462, 576, 578, 580, 582, 584, 586, 588, 572, 592, 594, 596, 598, 590, 570, 606, 608, 566, 618, 630, 602, 476, 574, 622, 640, 636, 638, 676],
  [628, 570, 304, 614, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 456, 466, 474, 310, 540, 524, 544, 462, 576, 578, 580, 582, 584, 586, 588, 572, 592, 594, 596, 598, 590, 622, 606, 608, 566, 618, 630, 640, 676, 498, 528, 530, 494, 496, 492],
  [711, 750, 372, 304, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 456, 466, 474, 484, 486, 488, 462, 540, 524, 544, 566, 590, 480, 572, 568, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 554, 574, 606, 608, 614, 618, 604, 570, 634, 636, 638, 640, 676, 622, 632, 718, 728, 730, 734, 746, 736, 310, 552]
]

def rowsAtPart203 : Array (List ℕ) := #[
  [706, 724, 310, 304, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 474, 466, 462, 492, 498, 494, 528, 530, 540, 496, 524, 544, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 614, 618, 622, 646, 648, 650, 676, 678, 680, 682, 644, 734, 730, 718, 750, 728, 746, 454, 572, 570, 606, 634, 636, 638, 640, 632, 754, 720, 722, 736],
  [779],
  [173, 154, 222, 224, 202, 162, 160, 226],
  [165],
  [729],
  [531, 478, 474, 304, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 372, 454, 466, 482, 310],
  [631, 640, 476, 490, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 456, 474, 466, 480, 482, 484, 486, 488, 462, 494, 492, 498, 524, 526, 528, 540, 496, 576, 544, 580, 578, 584, 586, 588, 582, 592, 594, 596, 598, 304, 608, 606, 618, 590, 554, 310, 622],
  [751, 746, 718, 720, 722, 724, 726, 372, 304, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 454, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 566, 590, 570, 572, 568, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 554, 606, 608, 614, 618, 604, 632, 634, 636, 638, 640, 676, 622, 552, 310, 754, 494, 526, 528, 530, 496, 492, 498, 562, 564, 556, 560, 650, 678, 680, 682, 644, 558, 646, 648],
  [731, 726, 718, 720, 722, 724, 754],
  [747, 688, 724, 706, 718, 720, 722, 726, 754],
  [571, 552, 310, 404, 372, 388, 400, 406, 408, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 450, 396, 398, 456, 466, 462, 492, 498, 494, 528, 530, 540, 496, 524, 544, 402, 602, 304, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598],
  [395, 530, 571, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 466, 462, 492, 498, 494, 528, 310, 540, 496, 524, 544, 304, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598],
  [455, 430, 426, 428, 424, 432, 444, 446],
  [531, 478, 304, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 372, 466, 482, 310],
  [499, 478, 304, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 372, 466, 482, 310],
  [641, 622, 310, 340, 404, 376, 378, 318, 388, 324, 342, 406, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 408, 450, 396, 402, 456, 474, 466, 462, 448, 600, 498, 528, 530, 540, 494, 496, 544, 492, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 476, 602, 608, 618, 556, 554, 304, 558],
  [775],
  [753, 746, 614, 720, 722, 724, 726, 372, 304, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 632, 590, 566, 572, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 554, 574, 606, 608, 568, 618, 604, 718, 634, 636, 638, 640, 676, 622, 552, 310, 754, 494, 526, 528, 530, 496, 492, 498, 562, 564, 556, 560, 650, 678, 680, 682, 644, 558, 646, 648],
  [706, 746, 388, 372, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 466, 474, 480, 482, 484, 486, 488, 462, 540, 524, 544, 614, 590, 634, 566, 576, 578, 580, 582, 584, 586, 588, 602, 592, 594, 596, 598, 572, 574, 606, 608, 618, 604, 554, 568, 636, 638, 640, 676, 622, 632, 552, 718, 754, 720, 722, 724, 310, 304, 494, 526, 528, 530, 496, 492, 498, 562, 564, 556, 560, 650, 678, 680, 682, 644, 558, 646, 648, 726],
  [725, 718, 310, 304, 372, 388, 404, 406, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 474, 466, 462, 492, 498, 494, 528, 530, 540, 496, 544, 408, 646, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 556, 618, 552, 622, 648, 650, 676, 678, 680, 682, 644, 558, 614, 554]
]

def rowsAtPart204 : Array (List ℕ) := #[
  [723, 746, 310, 372, 388, 406, 410, 412, 414, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 474, 466, 462, 492, 498, 494, 528, 530, 540, 496, 544, 408, 556, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 614, 618, 552, 622, 646, 648, 650, 676, 678, 680, 682, 644, 558, 718, 554, 706, 404, 304],
  [735],
  [603, 490, 372, 462, 388, 590, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 310, 478, 480, 486, 484, 466, 488, 492, 528, 540, 524, 526, 544, 476, 570, 576, 578, 580, 582, 584, 586, 588, 304, 592, 594, 596, 598],
  [680, 648, 310, 304, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 474, 466, 462, 492, 498, 494, 528, 530, 540, 496, 544, 646, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 608, 618, 622, 614, 650, 682, 644, 706, 730, 718, 746, 754, 572, 606, 720],
  [609],
  [473, 528, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 466, 524, 462, 492, 310, 540, 372, 544, 304, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 676, 640, 474, 628, 572, 622, 606, 618, 630, 614],
  [497, 472, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 466, 310, 372, 474, 478, 482, 304],
  [528, 492, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 466, 310, 372, 474, 524, 462, 304, 540, 544, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 676, 640, 628, 572, 622, 606, 618, 630, 614],
  [529, 482, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 466, 310, 372, 474, 478, 304],
  [462, 628, 372, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 388, 456, 466, 474, 304, 524, 540, 544, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 676, 640, 310, 572, 622, 606, 618, 630, 614],
  [463],
  [730, 720, 310, 304, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 474, 466, 492, 498, 494, 526, 528, 530, 540, 496, 524, 544, 646, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 556, 618, 552, 622, 648, 650, 676, 678, 680, 682, 644, 558, 706, 718, 554, 746, 634, 480, 484, 486, 488, 482, 602, 568, 606, 604, 572, 640, 636, 632, 638, 614],
  [720, 746, 706, 310, 304, 372, 388, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 474, 466, 492, 498, 494, 526, 528, 530, 540, 496, 524, 544, 646, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 556, 618, 552, 622, 648, 650, 676, 678, 680, 682, 644, 558, 554, 718, 634, 480, 484, 486, 488, 482, 602, 568, 606, 604, 572, 640, 636, 632, 638, 614],
  [746, 718, 310, 388, 372, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 466, 474, 498, 492, 528, 530, 494, 496, 544, 540, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 556, 618, 552, 622, 646, 648, 650, 676, 678, 680, 682, 644, 558, 706, 614, 304, 554, 526, 524, 634, 480, 484, 486, 488, 482, 602, 568, 606, 604, 572, 640, 636, 632, 638],
  [718, 706, 310, 388, 372, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 456, 466, 474, 498, 492, 528, 530, 494, 496, 544, 540, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 556, 618, 552, 622, 646, 648, 650, 676, 678, 680, 682, 644, 558, 614, 304, 554, 526, 524, 634, 480, 484, 486, 488, 482, 602, 568, 606, 604, 572, 640, 636, 632, 638],
  [169],
  [203],
  [195],
  [205],
  [443, 432, 400, 418, 420, 422, 424, 426, 428, 430, 396, 444, 446, 448, 450]
]

def rowsAtPart205 : Array (List ℕ) := #[
  [439, 394, 400, 396, 418, 420, 422, 424, 426, 428, 430, 432, 444, 446, 448, 450],
  [437, 394, 400, 396, 416, 418, 420, 422, 424, 426, 428, 430, 432, 444, 446, 448, 450],
  [435, 394, 400, 396, 416, 398, 418, 420, 422, 424, 426, 428, 430, 432, 444, 446, 448, 450],
  [447, 420, 400, 418, 396, 422, 428, 448, 450],
  [432, 440, 400, 394, 416, 398, 430, 408, 404, 412, 414, 406, 418, 420, 422, 428, 410, 402, 384, 436, 438, 396, 448, 450, 424, 426],
  [440, 384, 400, 394, 398, 416, 404, 406, 412, 414, 410, 418, 420, 422, 428, 436, 438, 402, 396, 408, 448, 450, 430, 424, 426],
  [384, 402, 400, 394, 416, 398, 430, 404, 406, 412, 414, 410, 418, 420, 422, 424, 426, 428, 408, 396, 448, 450, 436, 438],
  [339],
  [304, 310, 372, 416, 440, 434, 424, 388, 418, 420, 422, 426, 428, 430, 432, 436, 394, 438, 414, 442, 444, 446, 450, 452, 454],
  [305],
  [316, 372],
  [397, 440, 416, 424, 372, 418, 420, 422, 426, 428, 430, 432, 436, 394, 438, 414, 444, 446, 450],
  [389, 434, 394, 416, 430, 396, 414, 418, 420, 422, 428, 432, 436, 438, 440, 450],
  [443, 396, 418, 420, 422, 424, 426, 428, 430, 444, 432, 446, 450],
  [399, 442, 432, 418, 424, 422, 426, 428, 420, 430, 372, 394, 438, 436, 444, 446],
  [435, 396, 444, 394, 398, 418, 420, 422, 424, 426, 428, 416, 430, 432, 446, 450],
  [440, 438, 424, 418, 422, 426, 428, 420, 430, 432, 394, 372, 436, 444, 446, 416, 414, 450],
  [438, 436, 394, 416, 430, 414, 418, 420, 422, 426, 428, 450, 424, 432, 372, 444, 446],
  [439, 444, 418, 420, 422, 432, 426, 428, 394, 430, 424, 446, 450],
  [444, 424, 418, 420, 422, 432, 426, 428, 416, 430, 394, 446, 450, 414, 372]
]

def rowsAtPart206 : Array (List ℕ) := #[
  [424, 426, 416, 430, 414, 418, 420, 422, 394, 428, 450, 432, 446, 372],
  [425, 414, 394, 416, 446, 418, 420, 422, 428, 450],
  [449, 414, 430, 416, 418, 420, 422, 394, 428, 450, 446, 372],
  [433, 414, 394, 416, 446, 418, 420, 422, 428, 450, 430, 372],
  [414, 450, 394, 416, 418, 420, 422, 428, 446, 430, 372],
  [415, 430, 418, 422, 428, 420, 372, 394, 446],
  [430, 446, 418, 422, 428, 420, 394, 372, 416],
  [446, 422, 416, 418, 420, 394, 428, 372],
  [422, 420, 418, 428, 416, 394, 372],
  [423, 372],
  [420, 418, 432, 372, 428, 430, 394, 438, 446],
  [421, 438, 430, 432, 394, 372, 428, 446],
  [438, 430, 372, 432, 394, 428, 446],
  [430, 432, 428, 394, 446, 372],
  [431, 372],
  [394, 446, 428, 372],
  [567, 590, 428, 478, 446, 456, 466, 480, 482, 484, 486, 488, 492, 528, 540, 524, 526, 544, 490, 576, 578, 580, 606, 372, 476],
  [575, 552, 372, 428, 446, 456, 466, 492, 498, 494, 528, 530, 540, 496, 524, 544, 602, 576, 578, 580],
  [571, 540, 428, 446, 492, 466, 456, 524, 530, 498, 494, 528, 496, 544, 372, 576, 578, 580],
  [555, 594, 428, 446, 478, 456, 466, 530, 498, 528, 540, 524, 544, 576, 578, 580, 558, 372, 590, 596, 492, 526, 602, 494, 496, 552, 560, 562, 564, 566, 556]
]

def rowsAtPart207 : Array (List ℕ) := #[
  [579],
  [589, 568, 570, 582, 556, 564, 566, 574, 562, 584, 576, 552, 580, 572, 596, 602],
  [479, 372, 428, 446],
  [599, 590, 582, 580, 602, 584, 570],
  [551, 480, 598, 428, 372, 572, 446, 456, 466, 594, 474, 544, 576, 580, 540, 628, 584, 588, 592, 582, 586, 590, 676, 566, 596, 622, 618, 640, 484, 486, 488, 492],
  [481, 528, 376, 340, 440, 318, 378, 434, 342, 388, 436, 408, 404, 410, 414, 424, 426, 428, 430, 432, 406, 412, 438, 402, 442, 444, 446, 448, 450, 398, 400, 456, 466, 530, 498, 492, 310],
  [495, 474, 456, 428, 446, 480, 372, 466],
  [628, 618, 552, 456, 466, 540, 544, 576, 580, 594, 372, 590, 596, 492, 602, 560, 566, 428, 600, 474, 582, 584, 586, 588, 592, 598, 446, 622, 572, 551, 484, 486, 488],
  [109, 88, 122, 82, 84, 126, 134, 136, 138, 140, 142, 150],
  [105, 124, 122, 82, 88, 126, 84, 132, 134, 136, 138, 140, 142, 150],
  [99, 126, 84, 134, 136, 138, 140, 142, 150],
  [109],
  [606, 640, 1666, 428, 446, 456, 466, 372, 540, 576, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 544, 474, 622, 524, 618, 630, 676, 718, 572, 1664, 492, 496, 560, 566, 614],
  [719, 1664, 1666],
  [629, 644, 706, 372, 428, 446, 456, 466, 598, 492, 528, 494, 496, 544, 540, 564, 566, 576, 580, 582, 562, 594, 592, 590, 584, 596, 558, 556, 588, 552, 718, 560, 586, 524, 606],
  [619, 636, 634, 632, 1666, 638, 1664, 678],
  [529, 372, 428, 446],
  [497, 474, 446, 456, 466, 372, 428],
  [607],
  [492, 524, 428, 446, 474, 372, 466, 552, 602, 558, 540, 496, 456, 544, 592, 550, 598, 562, 564, 566, 576, 580, 594, 554, 584, 582, 590, 588, 586, 596, 560, 556]
]

def rowsAtPart208 : Array (List ℕ) := #[
  [493, 474, 428, 446, 456, 466, 372],
  [623, 676, 644, 634, 630, 636, 638, 628, 632, 678],
  [154, 198, 160, 162, 166, 224, 222, 226, 1665],
  [199, 1666, 1670, 1668, 1654, 1656, 1658],
  [174, 172, 160, 166, 170, 162, 154, 1665, 1666],
  [175],
  [603, 572, 372, 590, 428, 446, 456, 486, 484, 466, 488, 492, 540, 524, 526, 544, 476, 570, 576, 580, 582, 584, 586, 588, 592, 594, 596, 490],
  [572, 544, 428, 446, 456, 466, 586, 594, 540, 584, 576, 580, 590, 588, 582, 592, 596, 1664, 1666, 622, 618, 474, 630, 676, 372],
  [545, 590, 582, 586, 580, 584, 588, 592],
  [541, 574, 582, 590, 552, 566, 602, 586, 580, 584, 572, 588, 592],
  [567, 590, 428, 446, 456, 466, 486, 488, 492, 524, 526, 490, 576, 580, 484, 584, 586, 588, 582, 592, 372, 596, 476],
  [589, 570, 582, 566, 584, 576, 580, 596, 602],
  [603, 590, 372, 490, 428, 446, 456, 486, 484, 466, 488, 492, 524, 526, 476, 576, 580, 582, 584, 596],
  [577],
  [111, 132, 84, 98, 100, 102, 142, 104, 128, 126, 106, 124, 134, 136, 138, 140, 82],
  [105, 124, 82, 88, 126, 84, 134, 136, 140, 142],
  [101, 116, 124, 138, 126, 82, 84, 134, 136, 140, 142, 150],
  [113],
  [89, 150, 84, 138, 98, 102, 100, 126, 124, 122, 134, 136, 140, 82, 142],
  [99, 138, 136, 134, 84, 140, 142]
]

def rowsAtPart209 : Array (List ℕ) := #[
  [101, 138, 124, 116, 84, 136, 140, 142],
  [99],
  [161],
  [899],
  [373],
  [761],
  [573, 492, 428, 446, 456, 466, 540, 494, 586, 496, 580, 582, 594, 584, 588, 590, 566, 592, 596, 598],
  [103],
  [2587, 1664, 1654, 1656, 1658, 1662, 1670],
  [2603],
  [2659, 1654, 1656, 1658, 1662, 1670, 1664],
  [2595],
  [2647, 2634, 2586, 2590, 2628, 2630, 2658, 2636, 2638, 2656],
  [2593, 2634, 2628, 2630, 2590, 2586, 2642, 2646, 2650, 2656, 2658],
  [2649, 2592, 2586, 2590, 2628, 2658, 2630, 2634, 2636, 2638, 2656],
  [2634, 2642, 2586, 2590, 2628, 2630, 2636, 2638, 2656, 2650, 2640, 2658, 2644],
  [2642, 2640, 2628, 2630, 2590, 2638, 2586, 2650, 2656, 2658, 2636, 2644],
  [2643, 2638, 2586, 2590, 2628, 2630, 2636, 2658, 2656],
  [2607, 2646, 2628, 2630, 2590, 2638, 2642, 2586, 2648, 2650, 2656, 2658],
  [2645, 2592, 2586, 2590, 2628, 2658, 2634, 2606, 2630, 2636, 2638, 2656]
]

def rowsAtPart210 : Array (List ℕ) := #[
  [2634, 2638, 2586, 2590, 2628, 2630, 2636, 2658, 2656, 2650],
  [2638, 2630, 2628, 2586, 2590, 2650, 2656, 2658, 2636],
  [2630, 2636, 2628, 2590, 2650, 2656, 2658, 2586],
  [1670, 1664, 2596, 2592, 2598, 2590, 2600, 2604, 2606, 2608, 2610, 2612, 2614, 2616, 2618, 2620, 2622, 2624, 2626, 2656],
  [619, 1666, 1664],
  [475, 446, 428],
  [541, 566, 582, 590, 602, 586, 580, 584, 588, 592],
  [429],
  [597, 586, 590, 582, 580, 584, 588, 592],
  [467, 1666, 1664],
  [456, 472, 446, 466, 480],
  [472, 480, 1664, 1666, 446],
  [595, 552, 602, 582, 590, 586, 566, 574, 580, 584, 570, 572, 588, 592],
  [628, 552, 618, 466, 676, 594, 456, 580, 492, 590, 602, 566, 582, 584, 586, 588, 592, 598, 446, 572, 551, 484, 486, 488],
  [552, 572, 1666, 676, 586, 580, 582, 584, 588, 590, 592, 446, 1664, 480],
  [572, 676, 480, 580, 582, 584, 586, 588, 590, 592, 1666, 446, 1664],
  [573, 602, 446, 456, 466, 498, 492, 530, 494, 586, 524, 496, 580, 582, 584, 588, 590, 566, 592],
  [594, 622, 466, 618, 628, 456, 580, 492, 590, 582, 584, 586, 588, 592, 446, 484, 486, 488, 480, 524, 526, 490, 476, 482, 498, 496, 530, 494],
  [480, 586, 590, 582, 580, 584, 588, 592, 446, 1666, 1664],
  [481, 446]
]

def rowsAtPart211 : Array (List ℕ) := #[
  [595],
  [618, 628, 466, 552, 456, 580, 590, 602, 582, 584, 586, 588, 592, 446, 572],
  [628, 456, 446, 466, 582, 580, 584, 586, 590, 588, 592, 602, 552, 572],
  [2631, 2596, 1670, 2592, 2590, 2598, 2604, 2606, 2600, 1664, 2656],
  [2611],
  [2651, 1658, 1662, 1654, 1664, 1670, 1656],
  [2609],
  [2637, 1662, 1654, 1664, 1670, 1656, 1658],
  [1667, 2630, 2590, 2656, 2650],
  [446, 586, 1664, 590, 582, 588, 592, 584, 580, 1666],
  [447],
  [582, 584, 580, 1664, 1666, 590, 588, 592],
  [584, 580, 590, 588, 592, 1664, 1666],
  [580, 592, 590, 588, 1664, 1666],
  [592, 588, 590, 1664, 1666],
  [593],
  [536, 554, 602, 570, 550, 572, 562, 566, 564, 552, 568, 574, 584, 560, 556, 558, 596, 598, 600, 580],
  [2656, 2590, 1664, 1667],
  [457],
  [467]
]

def rowsAtPart212 : Array (List ℕ) := #[
  [586, 582, 572, 550, 580, 570, 590, 588, 584, 596, 574, 602, 566],
  [582, 588, 602, 570, 596, 566, 574, 550, 584, 552, 572, 600, 590, 580],
  [583, 600, 570, 550, 572, 566, 552, 574, 584, 596, 602, 580],
  [600, 550, 570, 602, 572, 566, 552, 574, 584, 596, 580],
  [550, 574, 584, 596, 602, 552, 566, 570, 572, 580],
  [2727, 1602, 1596, 1668, 1670],
  [149, 94, 96, 122, 124, 104, 92, 100, 110, 106, 144],
  [2781, 146, 104, 106, 144, 110, 148, 96, 100, 2776, 2746, 2748, 2750, 2742, 2754, 2774, 2752, 2778, 2744],
  [2787],
  [2729],
  [2699],
  [2725],
  [2701],
  [2723],
  [2703],
  [2721],
  [2669],
  [2711],
  [2673],
  [2709]
]

def rowsAtPart213 : Array (List ℕ) := #[
  [2675],
  [2715],
  [2671],
  [2706, 2704, 2734, 2660],
  [1670, 1664, 2666, 1668, 2664, 2660, 2734],
  [591],
  [553],
  [1664, 1668, 588, 584, 580, 586, 2666, 582, 2664, 2660, 2734],
  [1668, 586, 2666, 2664, 2660, 588, 584, 580, 2734, 582],
  [586, 582, 588, 584, 580, 2666, 2664, 2660, 2734],
  [582, 588, 596, 574, 572, 580, 584, 2666, 2664, 2660, 2734],
  [583],
  [2665],
  [589],
  [2667],
  [580, 584, 2660, 2734],
  [584, 2734, 2660],
  [585],
  [1669, 586, 580],
  [706, 2590, 2680, 2682, 2684, 2686, 2688, 2690, 2692, 2704, 2706, 1664, 2716, 2718, 2712, 2726, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2770, 2772, 2774, 2776, 2778, 2806, 554, 566, 598, 544, 540, 580, 562, 596, 558, 556, 564, 560, 586, 602, 568, 604, 572]
]

def rowsAtPart214 : Array (List ℕ) := #[
  [763, 828, 726, 756, 718, 580, 596, 572, 696, 570, 754, 602, 720, 722, 724, 730, 738, 732, 692, 742, 746, 750, 740, 700, 566, 574, 758, 736, 784],
  [828, 784, 726, 756, 580, 596, 572, 696, 570, 754, 602, 720, 722, 724, 730, 738, 732, 692, 742, 746, 750, 740, 700, 566, 574, 758, 736, 718, 832, 2784, 1664, 2682, 2684, 2590, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2780, 2774, 2776, 2778, 2782, 2712],
  [784, 692, 572, 718, 580, 566, 742, 596, 570, 752, 726, 720, 722, 724, 754, 732, 738, 746, 730, 750, 740, 602, 756, 700, 574, 696, 758, 736, 832, 2784, 1664, 2682, 2684, 2590, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2780, 2774, 2776, 2778, 2782, 2712],
  [841, 718, 736, 726, 574, 566, 570, 720, 580, 572, 596, 602, 712, 714, 716, 834, 722, 724, 692, 730, 700, 740, 742, 746, 708, 750, 752, 754, 696, 710, 770, 832, 904],
  [900, 902, 544, 556, 560, 562, 566, 580, 586, 596, 598, 614, 618, 630, 622, 646, 648, 650, 676, 678, 680, 682, 564, 644, 558, 692, 714, 712, 718, 730, 732, 708, 738, 740, 742, 746, 710, 750, 696, 700, 736, 785, 716, 864, 870, 884, 540, 904, 1664, 840, 2684, 2590, 2726, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2774, 2776, 2778, 2780, 2782, 2784],
  [901, 870, 2596, 840, 864, 904, 1620, 1622, 1624, 1626, 1628, 1630, 1632, 1664, 1668, 2592, 2598, 2600, 2604, 2606, 2622, 2624, 2626, 2628, 2630, 2632, 2634, 2636, 2638, 2640, 2642, 2644, 2646, 2648, 2650, 2658, 2684, 2686, 2688, 2690, 2692, 2694, 2696, 2590, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2774, 2776, 2778, 2780, 2782, 2784],
  [908, 862, 2596, 840, 864, 870, 868, 1620, 1622, 1624, 1626, 1628, 1630, 1632, 1664, 1668, 866, 904, 2592, 2598, 2600, 2604, 2606, 2622, 2624, 2626, 2628, 2630, 2632, 2634, 2636, 2638, 2640, 2642, 2644, 2646, 2648, 2650, 2658, 2684, 2686, 2688, 2690, 2692, 2694, 2696, 2590, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2774, 2776, 2778, 2780, 2782, 2784, 1662, 2612, 2614, 2616, 2618, 2620, 2726],
  [862, 866, 544, 556, 560, 562, 566, 580, 586, 596, 598, 614, 618, 630, 622, 646, 648, 650, 676, 678, 680, 682, 564, 644, 558, 692, 714, 712, 718, 730, 732, 708, 738, 740, 742, 746, 710, 750, 696, 700, 736, 785, 716, 864, 540, 868, 870, 840, 1664, 904, 2684, 2686, 2688, 2690, 2692, 2694, 2696, 2590, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2774, 2776, 2778, 2780, 2782, 2784, 2726],
  [903, 870, 556, 560, 562, 566, 580, 586, 596, 598, 614, 618, 630, 622, 646, 648, 650, 676, 678, 680, 682, 564, 644, 558, 692, 714, 712, 718, 730, 732, 708, 738, 740, 742, 746, 710, 750, 696, 700, 736, 785, 716, 864, 540, 544, 840, 1664, 904, 2684, 2686, 2688, 2690, 2692, 2694, 2696, 2590, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2774, 2776, 2778, 2780, 2782, 2784, 2726],
  [870, 864, 1664, 840, 2684, 2590, 2726, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2774, 2776, 2778, 2780, 2782, 2784, 544, 556, 560, 562, 566, 580, 586, 596, 598, 614, 618, 630, 622, 646, 648, 650, 676, 678, 680, 682, 564, 644, 558, 692, 714, 712, 718, 730, 732, 708, 738, 740, 742, 746, 710, 750, 696, 700, 736, 785, 716, 904, 540, 2686, 2688, 2690, 2692, 2694, 2696],
  [871, 904, 2596, 1620, 1662, 1664, 1668, 840, 2592, 2598, 2600, 2604, 2606, 2612, 2614, 2616, 2618, 2620, 2622, 2624, 2626, 2628, 2630, 2632, 2634, 2636, 2638, 2640, 2642, 2644, 2646, 2658, 2684, 2590, 2726, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2774, 2776, 2778, 2780, 2782, 2784],
  [2590, 2784, 2684, 2726, 2742, 2744, 2746, 2748, 2750, 2752, 2754, 2774, 2776, 2778, 2780, 2782, 1664, 566, 580, 596, 2686, 2688, 2690, 2692, 2694, 2696, 574, 570, 572, 602, 832, 2682, 2712, 2680, 2704, 2706, 2716, 2718],
  [2591],
  [149, 110, 104, 100, 96, 106, 144],
  [110, 144, 96, 104, 106, 100, 2744, 2738, 2788, 2776, 2746, 2748, 2750, 2742, 2754, 2774, 2752, 2778, 2782, 2784, 2790, 2792, 2794, 2796, 2798, 2800, 2802],
  [111],
  [145, 132, 142, 84, 126, 138, 124, 128, 134, 136, 148, 140, 82],
  [145],
  [2695],
  [1664, 2626, 2624, 2622, 2734]
]

def rowsAtPart215 : Array (List ℕ) := #[
  [581],
  [207],
  [163],
  [97],
  [2751, 1602, 1670, 1596],
  [2738, 2742, 2780, 1602, 1670, 1596],
  [571],
  [1664, 832, 2782, 2784, 2742, 2748, 2754, 2774, 2776, 2778, 2726, 2744, 2752, 2746, 2780, 596, 566, 574, 572, 2750],
  [167, 1665],
  [223, 1666, 1670, 1668, 1656, 1658, 1662, 1654],
  [1665, 224, 226],
  [833],
  [575],
  [573],
  [2742, 2780, 1664, 596, 566, 1602, 1670, 1596],
  [123, 2750, 2781],
  [105],
  [100, 132, 124, 140, 84, 126, 138, 82, 150, 134, 136, 142, 122, 2738, 2744, 2788, 2776, 2746, 2748, 2750, 2742, 2754, 2774, 2752, 2778, 2782, 2784, 2790, 2792, 2794, 2796, 2798, 2800, 2802],
  [101, 150, 124, 138, 82, 84, 134, 136, 140, 142, 126],
  [150, 138, 140, 84, 126, 124, 82, 134, 136, 142, 122, 2738, 2744, 2788, 2776, 2746, 2748, 2750, 2742, 2754, 2774, 2752, 2778, 2782, 2784, 2790, 2792, 2794, 2796, 2798, 2800, 2802]
]

def rowsAtPart216 : Array (List ℕ) := #[
  [138, 134, 140, 84, 124, 136, 126, 122, 82, 142, 2738, 2744, 2788, 2776, 2746, 2748, 2750, 2742, 2754, 2774, 2752, 2778, 2782, 2784, 2790, 2792, 2794, 2796, 2798, 2800, 2802],
  [139, 2738, 2770, 2802, 2800, 2798, 2796, 2772, 2774, 2776, 2778, 2788, 2790, 2792, 2794],
  [101],
  [2793],
  [2791],
  [2801],
  [2746, 2744, 2738, 2782, 2742, 2778, 2784],
  [2747],
  [2797],
  [2745],
  [2784, 2738, 2778, 2782],
  [2738, 2778, 2782],
  [1664, 566, 2782, 596, 2778],
  [566, 596, 2782, 2778],
  [596, 2778, 2782],
  [597],
  [2782],
  [1665],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 2160 then (if i < 1080 then (if i < 540 then (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 400 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []))) else (if i < 460 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD [])) else (if i < 500 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []) else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []))))) else (if i < 800 then (if i < 660 then (if i < 600 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD [])) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD []))) else (if i < 720 then (if i < 680 then rowsAtPart33[i-660]?.getD [] else (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD [])) else (if i < 760 then (if i < 740 then rowsAtPart36[i-720]?.getD [] else rowsAtPart37[i-740]?.getD []) else (if i < 780 then rowsAtPart38[i-760]?.getD [] else rowsAtPart39[i-780]?.getD [])))) else (if i < 940 then (if i < 860 then (if i < 820 then rowsAtPart40[i-800]?.getD [] else (if i < 840 then rowsAtPart41[i-820]?.getD [] else rowsAtPart42[i-840]?.getD [])) else (if i < 900 then (if i < 880 then rowsAtPart43[i-860]?.getD [] else rowsAtPart44[i-880]?.getD []) else (if i < 920 then rowsAtPart45[i-900]?.getD [] else rowsAtPart46[i-920]?.getD []))) else (if i < 1000 then (if i < 960 then rowsAtPart47[i-940]?.getD [] else (if i < 980 then rowsAtPart48[i-960]?.getD [] else rowsAtPart49[i-980]?.getD [])) else (if i < 1040 then (if i < 1020 then rowsAtPart50[i-1000]?.getD [] else rowsAtPart51[i-1020]?.getD []) else (if i < 1060 then rowsAtPart52[i-1040]?.getD [] else rowsAtPart53[i-1060]?.getD [])))))) else (if i < 1620 then (if i < 1340 then (if i < 1200 then (if i < 1140 then (if i < 1100 then rowsAtPart54[i-1080]?.getD [] else (if i < 1120 then rowsAtPart55[i-1100]?.getD [] else rowsAtPart56[i-1120]?.getD [])) else (if i < 1160 then rowsAtPart57[i-1140]?.getD [] else (if i < 1180 then rowsAtPart58[i-1160]?.getD [] else rowsAtPart59[i-1180]?.getD []))) else (if i < 1260 then (if i < 1220 then rowsAtPart60[i-1200]?.getD [] else (if i < 1240 then rowsAtPart61[i-1220]?.getD [] else rowsAtPart62[i-1240]?.getD [])) else (if i < 1300 then (if i < 1280 then rowsAtPart63[i-1260]?.getD [] else rowsAtPart64[i-1280]?.getD []) else (if i < 1320 then rowsAtPart65[i-1300]?.getD [] else rowsAtPart66[i-1320]?.getD [])))) else (if i < 1480 then (if i < 1400 then (if i < 1360 then rowsAtPart67[i-1340]?.getD [] else (if i < 1380 then rowsAtPart68[i-1360]?.getD [] else rowsAtPart69[i-1380]?.getD [])) else (if i < 1440 then (if i < 1420 then rowsAtPart70[i-1400]?.getD [] else rowsAtPart71[i-1420]?.getD []) else (if i < 1460 then rowsAtPart72[i-1440]?.getD [] else rowsAtPart73[i-1460]?.getD []))) else (if i < 1540 then (if i < 1500 then rowsAtPart74[i-1480]?.getD [] else (if i < 1520 then rowsAtPart75[i-1500]?.getD [] else rowsAtPart76[i-1520]?.getD [])) else (if i < 1580 then (if i < 1560 then rowsAtPart77[i-1540]?.getD [] else rowsAtPart78[i-1560]?.getD []) else (if i < 1600 then rowsAtPart79[i-1580]?.getD [] else rowsAtPart80[i-1600]?.getD []))))) else (if i < 1880 then (if i < 1740 then (if i < 1680 then (if i < 1640 then rowsAtPart81[i-1620]?.getD [] else (if i < 1660 then rowsAtPart82[i-1640]?.getD [] else rowsAtPart83[i-1660]?.getD [])) else (if i < 1700 then rowsAtPart84[i-1680]?.getD [] else (if i < 1720 then rowsAtPart85[i-1700]?.getD [] else rowsAtPart86[i-1720]?.getD []))) else (if i < 1800 then (if i < 1760 then rowsAtPart87[i-1740]?.getD [] else (if i < 1780 then rowsAtPart88[i-1760]?.getD [] else rowsAtPart89[i-1780]?.getD [])) else (if i < 1840 then (if i < 1820 then rowsAtPart90[i-1800]?.getD [] else rowsAtPart91[i-1820]?.getD []) else (if i < 1860 then rowsAtPart92[i-1840]?.getD [] else rowsAtPart93[i-1860]?.getD [])))) else (if i < 2020 then (if i < 1940 then (if i < 1900 then rowsAtPart94[i-1880]?.getD [] else (if i < 1920 then rowsAtPart95[i-1900]?.getD [] else rowsAtPart96[i-1920]?.getD [])) else (if i < 1980 then (if i < 1960 then rowsAtPart97[i-1940]?.getD [] else rowsAtPart98[i-1960]?.getD []) else (if i < 2000 then rowsAtPart99[i-1980]?.getD [] else rowsAtPart100[i-2000]?.getD []))) else (if i < 2080 then (if i < 2040 then rowsAtPart101[i-2020]?.getD [] else (if i < 2060 then rowsAtPart102[i-2040]?.getD [] else rowsAtPart103[i-2060]?.getD [])) else (if i < 2120 then (if i < 2100 then rowsAtPart104[i-2080]?.getD [] else rowsAtPart105[i-2100]?.getD []) else (if i < 2140 then rowsAtPart106[i-2120]?.getD [] else rowsAtPart107[i-2140]?.getD []))))))) else (if i < 3240 then (if i < 2700 then (if i < 2420 then (if i < 2280 then (if i < 2220 then (if i < 2180 then rowsAtPart108[i-2160]?.getD [] else (if i < 2200 then rowsAtPart109[i-2180]?.getD [] else rowsAtPart110[i-2200]?.getD [])) else (if i < 2240 then rowsAtPart111[i-2220]?.getD [] else (if i < 2260 then rowsAtPart112[i-2240]?.getD [] else rowsAtPart113[i-2260]?.getD []))) else (if i < 2340 then (if i < 2300 then rowsAtPart114[i-2280]?.getD [] else (if i < 2320 then rowsAtPart115[i-2300]?.getD [] else rowsAtPart116[i-2320]?.getD [])) else (if i < 2380 then (if i < 2360 then rowsAtPart117[i-2340]?.getD [] else rowsAtPart118[i-2360]?.getD []) else (if i < 2400 then rowsAtPart119[i-2380]?.getD [] else rowsAtPart120[i-2400]?.getD [])))) else (if i < 2560 then (if i < 2480 then (if i < 2440 then rowsAtPart121[i-2420]?.getD [] else (if i < 2460 then rowsAtPart122[i-2440]?.getD [] else rowsAtPart123[i-2460]?.getD [])) else (if i < 2520 then (if i < 2500 then rowsAtPart124[i-2480]?.getD [] else rowsAtPart125[i-2500]?.getD []) else (if i < 2540 then rowsAtPart126[i-2520]?.getD [] else rowsAtPart127[i-2540]?.getD []))) else (if i < 2620 then (if i < 2580 then rowsAtPart128[i-2560]?.getD [] else (if i < 2600 then rowsAtPart129[i-2580]?.getD [] else rowsAtPart130[i-2600]?.getD [])) else (if i < 2660 then (if i < 2640 then rowsAtPart131[i-2620]?.getD [] else rowsAtPart132[i-2640]?.getD []) else (if i < 2680 then rowsAtPart133[i-2660]?.getD [] else rowsAtPart134[i-2680]?.getD []))))) else (if i < 2960 then (if i < 2820 then (if i < 2760 then (if i < 2720 then rowsAtPart135[i-2700]?.getD [] else (if i < 2740 then rowsAtPart136[i-2720]?.getD [] else rowsAtPart137[i-2740]?.getD [])) else (if i < 2780 then rowsAtPart138[i-2760]?.getD [] else (if i < 2800 then rowsAtPart139[i-2780]?.getD [] else rowsAtPart140[i-2800]?.getD []))) else (if i < 2880 then (if i < 2840 then rowsAtPart141[i-2820]?.getD [] else (if i < 2860 then rowsAtPart142[i-2840]?.getD [] else rowsAtPart143[i-2860]?.getD [])) else (if i < 2920 then (if i < 2900 then rowsAtPart144[i-2880]?.getD [] else rowsAtPart145[i-2900]?.getD []) else (if i < 2940 then rowsAtPart146[i-2920]?.getD [] else rowsAtPart147[i-2940]?.getD [])))) else (if i < 3100 then (if i < 3020 then (if i < 2980 then rowsAtPart148[i-2960]?.getD [] else (if i < 3000 then rowsAtPart149[i-2980]?.getD [] else rowsAtPart150[i-3000]?.getD [])) else (if i < 3060 then (if i < 3040 then rowsAtPart151[i-3020]?.getD [] else rowsAtPart152[i-3040]?.getD []) else (if i < 3080 then rowsAtPart153[i-3060]?.getD [] else rowsAtPart154[i-3080]?.getD []))) else (if i < 3160 then (if i < 3120 then rowsAtPart155[i-3100]?.getD [] else (if i < 3140 then rowsAtPart156[i-3120]?.getD [] else rowsAtPart157[i-3140]?.getD [])) else (if i < 3200 then (if i < 3180 then rowsAtPart158[i-3160]?.getD [] else rowsAtPart159[i-3180]?.getD []) else (if i < 3220 then rowsAtPart160[i-3200]?.getD [] else rowsAtPart161[i-3220]?.getD [])))))) else (if i < 3780 then (if i < 3500 then (if i < 3360 then (if i < 3300 then (if i < 3260 then rowsAtPart162[i-3240]?.getD [] else (if i < 3280 then rowsAtPart163[i-3260]?.getD [] else rowsAtPart164[i-3280]?.getD [])) else (if i < 3320 then rowsAtPart165[i-3300]?.getD [] else (if i < 3340 then rowsAtPart166[i-3320]?.getD [] else rowsAtPart167[i-3340]?.getD []))) else (if i < 3420 then (if i < 3380 then rowsAtPart168[i-3360]?.getD [] else (if i < 3400 then rowsAtPart169[i-3380]?.getD [] else rowsAtPart170[i-3400]?.getD [])) else (if i < 3460 then (if i < 3440 then rowsAtPart171[i-3420]?.getD [] else rowsAtPart172[i-3440]?.getD []) else (if i < 3480 then rowsAtPart173[i-3460]?.getD [] else rowsAtPart174[i-3480]?.getD [])))) else (if i < 3640 then (if i < 3560 then (if i < 3520 then rowsAtPart175[i-3500]?.getD [] else (if i < 3540 then rowsAtPart176[i-3520]?.getD [] else rowsAtPart177[i-3540]?.getD [])) else (if i < 3600 then (if i < 3580 then rowsAtPart178[i-3560]?.getD [] else rowsAtPart179[i-3580]?.getD []) else (if i < 3620 then rowsAtPart180[i-3600]?.getD [] else rowsAtPart181[i-3620]?.getD []))) else (if i < 3700 then (if i < 3660 then rowsAtPart182[i-3640]?.getD [] else (if i < 3680 then rowsAtPart183[i-3660]?.getD [] else rowsAtPart184[i-3680]?.getD [])) else (if i < 3740 then (if i < 3720 then rowsAtPart185[i-3700]?.getD [] else rowsAtPart186[i-3720]?.getD []) else (if i < 3760 then rowsAtPart187[i-3740]?.getD [] else rowsAtPart188[i-3760]?.getD []))))) else (if i < 4060 then (if i < 3920 then (if i < 3840 then (if i < 3800 then rowsAtPart189[i-3780]?.getD [] else (if i < 3820 then rowsAtPart190[i-3800]?.getD [] else rowsAtPart191[i-3820]?.getD [])) else (if i < 3880 then (if i < 3860 then rowsAtPart192[i-3840]?.getD [] else rowsAtPart193[i-3860]?.getD []) else (if i < 3900 then rowsAtPart194[i-3880]?.getD [] else rowsAtPart195[i-3900]?.getD []))) else (if i < 3980 then (if i < 3940 then rowsAtPart196[i-3920]?.getD [] else (if i < 3960 then rowsAtPart197[i-3940]?.getD [] else rowsAtPart198[i-3960]?.getD [])) else (if i < 4020 then (if i < 4000 then rowsAtPart199[i-3980]?.getD [] else rowsAtPart200[i-4000]?.getD []) else (if i < 4040 then rowsAtPart201[i-4020]?.getD [] else rowsAtPart202[i-4040]?.getD [])))) else (if i < 4200 then (if i < 4120 then (if i < 4080 then rowsAtPart203[i-4060]?.getD [] else (if i < 4100 then rowsAtPart204[i-4080]?.getD [] else rowsAtPart205[i-4100]?.getD [])) else (if i < 4160 then (if i < 4140 then rowsAtPart206[i-4120]?.getD [] else rowsAtPart207[i-4140]?.getD []) else (if i < 4180 then rowsAtPart208[i-4160]?.getD [] else rowsAtPart209[i-4180]?.getD []))) else (if i < 4260 then (if i < 4220 then rowsAtPart210[i-4200]?.getD [] else (if i < 4240 then rowsAtPart211[i-4220]?.getD [] else rowsAtPart212[i-4240]?.getD [])) else (if i < 4300 then (if i < 4280 then rowsAtPart213[i-4260]?.getD [] else rowsAtPart214[i-4280]?.getD []) else (if i < 4320 then rowsAtPart215[i-4300]?.getD [] else rowsAtPart216[i-4320]?.getD []))))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 22),
  (1, 0, 2, 23),
  (1, 0, 2, 24),
  (1, 0, 2, 25),
  (1, 0, 2, 26),
  (1, 0, 2, 27),
  (1, 0, 2, 28),
  (1, 0, 2, 29),
  (1, 0, 2, 30),
  (1, 0, 2, 31),
  (1, 0, 2, 32),
  (1, 0, 2, 33),
  (1, 0, 2, 37),
  (1, 0, 4, 6),
  (1, 0, 4, 7),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 12)
]

def keysAtPart1 : Array (Key) := #[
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
  (1, 0, 4, 26),
  (1, 0, 4, 27),
  (1, 0, 4, 28),
  (1, 0, 4, 29),
  (1, 0, 4, 30),
  (1, 0, 4, 31),
  (1, 0, 4, 32)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 4, 33),
  (1, 0, 4, 35),
  (1, 0, 5, 6),
  (1, 0, 5, 10),
  (1, 0, 5, 13),
  (1, 0, 5, 17),
  (1, 0, 5, 18),
  (1, 0, 5, 19),
  (1, 0, 5, 20),
  (1, 0, 5, 21),
  (1, 0, 5, 22),
  (1, 0, 5, 23),
  (1, 0, 5, 24),
  (1, 0, 5, 25),
  (1, 0, 5, 26),
  (1, 0, 5, 27),
  (1, 0, 5, 28),
  (1, 0, 5, 29),
  (1, 0, 5, 30),
  (1, 0, 5, 31)
]

def keysAtPart3 : Array (Key) := #[
  (1, 0, 5, 32),
  (1, 0, 5, 33),
  (1, 0, 5, 34),
  (1, 0, 5, 35),
  (1, 0, 5, 37),
  (1, 0, 6, 7),
  (1, 0, 6, 8),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 6, 12),
  (1, 0, 6, 13),
  (1, 0, 6, 14),
  (1, 0, 6, 15),
  (1, 0, 6, 16),
  (1, 0, 6, 17),
  (1, 0, 6, 22),
  (1, 0, 6, 23),
  (1, 0, 6, 24),
  (1, 0, 6, 25)
]

def keysAtPart4 : Array (Key) := #[
  (1, 0, 6, 26),
  (1, 0, 6, 27),
  (1, 0, 6, 28),
  (1, 0, 6, 29),
  (1, 0, 6, 30),
  (1, 0, 6, 31),
  (1, 0, 6, 32),
  (1, 0, 6, 33),
  (1, 0, 6, 35),
  (1, 0, 7, 9),
  (1, 0, 7, 10),
  (1, 0, 7, 11),
  (1, 0, 7, 12),
  (1, 0, 7, 13),
  (1, 0, 7, 14),
  (1, 0, 7, 15),
  (1, 0, 7, 16),
  (1, 0, 7, 18),
  (1, 0, 7, 19),
  (1, 0, 7, 20)
]

def keysAtPart5 : Array (Key) := #[
  (1, 0, 7, 21),
  (1, 0, 7, 22),
  (1, 0, 7, 23),
  (1, 0, 7, 24),
  (1, 0, 7, 25),
  (1, 0, 7, 26),
  (1, 0, 7, 27),
  (1, 0, 7, 28),
  (1, 0, 7, 29),
  (1, 0, 7, 30),
  (1, 0, 7, 31),
  (1, 0, 7, 32),
  (1, 0, 7, 33),
  (1, 0, 7, 35),
  (1, 0, 8, 13),
  (1, 0, 8, 18),
  (1, 0, 8, 19),
  (1, 0, 8, 20),
  (1, 0, 8, 21),
  (1, 0, 8, 22)
]

def keysAtPart6 : Array (Key) := #[
  (1, 0, 8, 23),
  (1, 0, 8, 24),
  (1, 0, 8, 25),
  (1, 0, 8, 26),
  (1, 0, 8, 27),
  (1, 0, 8, 28),
  (1, 0, 8, 29),
  (1, 0, 8, 30),
  (1, 0, 8, 31),
  (1, 0, 8, 32),
  (1, 0, 8, 33),
  (1, 0, 8, 37),
  (1, 0, 9, 13),
  (1, 0, 9, 18),
  (1, 0, 9, 19),
  (1, 0, 9, 20),
  (1, 0, 9, 21),
  (1, 0, 9, 22),
  (1, 0, 9, 23),
  (1, 0, 9, 24)
]

def keysAtPart7 : Array (Key) := #[
  (1, 0, 9, 25),
  (1, 0, 9, 26),
  (1, 0, 9, 27),
  (1, 0, 9, 28),
  (1, 0, 9, 29),
  (1, 0, 9, 30),
  (1, 0, 9, 31),
  (1, 0, 9, 32),
  (1, 0, 9, 33),
  (1, 0, 9, 37),
  (1, 0, 10, 13),
  (1, 0, 10, 18),
  (1, 0, 10, 19),
  (1, 0, 10, 20),
  (1, 0, 10, 21),
  (1, 0, 10, 22),
  (1, 0, 10, 23),
  (1, 0, 10, 24),
  (1, 0, 10, 25),
  (1, 0, 10, 26)
]

def keysAtPart8 : Array (Key) := #[
  (1, 0, 10, 27),
  (1, 0, 10, 28),
  (1, 0, 10, 29),
  (1, 0, 10, 30),
  (1, 0, 10, 31),
  (1, 0, 10, 32),
  (1, 0, 10, 33),
  (1, 0, 10, 37),
  (1, 0, 11, 13),
  (1, 0, 11, 18),
  (1, 0, 11, 19),
  (1, 0, 11, 20),
  (1, 0, 11, 21),
  (1, 0, 11, 22),
  (1, 0, 11, 23),
  (1, 0, 11, 24),
  (1, 0, 11, 25),
  (1, 0, 11, 26),
  (1, 0, 11, 27),
  (1, 0, 11, 28)
]

def keysAtPart9 : Array (Key) := #[
  (1, 0, 11, 29),
  (1, 0, 11, 30),
  (1, 0, 11, 31),
  (1, 0, 11, 32),
  (1, 0, 11, 33),
  (1, 0, 11, 37),
  (1, 0, 12, 13),
  (1, 0, 12, 18),
  (1, 0, 12, 19),
  (1, 0, 12, 20),
  (1, 0, 12, 21),
  (1, 0, 12, 22),
  (1, 0, 12, 23),
  (1, 0, 12, 24),
  (1, 0, 12, 25),
  (1, 0, 12, 26),
  (1, 0, 12, 27),
  (1, 0, 12, 28),
  (1, 0, 12, 29),
  (1, 0, 12, 30)
]

def keysAtPart10 : Array (Key) := #[
  (1, 0, 12, 31),
  (1, 0, 12, 32),
  (1, 0, 12, 33),
  (1, 0, 12, 37),
  (1, 0, 13, 17),
  (1, 0, 13, 18),
  (1, 0, 13, 19),
  (1, 0, 13, 20),
  (1, 0, 13, 21),
  (1, 0, 13, 22),
  (1, 0, 13, 23),
  (1, 0, 13, 24),
  (1, 0, 13, 25),
  (1, 0, 13, 26),
  (1, 0, 13, 27),
  (1, 0, 13, 28),
  (1, 0, 13, 29),
  (1, 0, 13, 30),
  (1, 0, 13, 31),
  (1, 0, 13, 32)
]

def keysAtPart11 : Array (Key) := #[
  (1, 0, 13, 33),
  (1, 0, 13, 37),
  (1, 0, 14, 18),
  (1, 0, 14, 19),
  (1, 0, 14, 20),
  (1, 0, 14, 21),
  (1, 0, 14, 22),
  (1, 0, 14, 23),
  (1, 0, 14, 24),
  (1, 0, 14, 25),
  (1, 0, 14, 26),
  (1, 0, 14, 27),
  (1, 0, 14, 28),
  (1, 0, 14, 29),
  (1, 0, 14, 30),
  (1, 0, 14, 31),
  (1, 0, 14, 32),
  (1, 0, 14, 33),
  (1, 0, 14, 34),
  (1, 0, 14, 37)
]

def keysAtPart12 : Array (Key) := #[
  (1, 0, 15, 18),
  (1, 0, 15, 19),
  (1, 0, 15, 20),
  (1, 0, 15, 21),
  (1, 0, 15, 22),
  (1, 0, 15, 23),
  (1, 0, 15, 24),
  (1, 0, 15, 25),
  (1, 0, 15, 26),
  (1, 0, 15, 27),
  (1, 0, 15, 28),
  (1, 0, 15, 29),
  (1, 0, 15, 30),
  (1, 0, 15, 31),
  (1, 0, 15, 32),
  (1, 0, 15, 33),
  (1, 0, 15, 34),
  (1, 0, 15, 37),
  (1, 0, 16, 18),
  (1, 0, 16, 19)
]

def keysAtPart13 : Array (Key) := #[
  (1, 0, 16, 20),
  (1, 0, 16, 21),
  (1, 0, 16, 22),
  (1, 0, 16, 23),
  (1, 0, 16, 24),
  (1, 0, 16, 25),
  (1, 0, 16, 26),
  (1, 0, 16, 27),
  (1, 0, 16, 28),
  (1, 0, 16, 29),
  (1, 0, 16, 30),
  (1, 0, 16, 31),
  (1, 0, 16, 32),
  (1, 0, 16, 33),
  (1, 0, 16, 34),
  (1, 0, 16, 37),
  (1, 0, 17, 18),
  (1, 0, 17, 19),
  (1, 0, 17, 20),
  (1, 0, 17, 21)
]

def keysAtPart14 : Array (Key) := #[
  (1, 0, 17, 22),
  (1, 0, 17, 23),
  (1, 0, 17, 24),
  (1, 0, 17, 25),
  (1, 0, 17, 26),
  (1, 0, 17, 27),
  (1, 0, 17, 28),
  (1, 0, 17, 29),
  (1, 0, 17, 30),
  (1, 0, 17, 31),
  (1, 0, 17, 32),
  (1, 0, 17, 33),
  (1, 0, 17, 35),
  (1, 0, 17, 36),
  (1, 0, 17, 37),
  (1, 0, 18, 22),
  (1, 0, 18, 23),
  (1, 0, 18, 24),
  (1, 0, 18, 25),
  (1, 0, 18, 26)
]

def keysAtPart15 : Array (Key) := #[
  (1, 0, 18, 27),
  (1, 0, 18, 28),
  (1, 0, 18, 29),
  (1, 0, 18, 30),
  (1, 0, 18, 31),
  (1, 0, 18, 32),
  (1, 0, 18, 33),
  (1, 0, 18, 35),
  (1, 0, 19, 22),
  (1, 0, 19, 23),
  (1, 0, 19, 24),
  (1, 0, 19, 25),
  (1, 0, 19, 26),
  (1, 0, 19, 27),
  (1, 0, 19, 28),
  (1, 0, 19, 29),
  (1, 0, 19, 30),
  (1, 0, 19, 31),
  (1, 0, 19, 32),
  (1, 0, 19, 33)
]

def keysAtPart16 : Array (Key) := #[
  (1, 0, 19, 35),
  (1, 0, 20, 22),
  (1, 0, 20, 23),
  (1, 0, 20, 24),
  (1, 0, 20, 25),
  (1, 0, 20, 26),
  (1, 0, 20, 27),
  (1, 0, 20, 28),
  (1, 0, 20, 29),
  (1, 0, 20, 30),
  (1, 0, 20, 31),
  (1, 0, 20, 32),
  (1, 0, 20, 33),
  (1, 0, 20, 35),
  (1, 0, 21, 22),
  (1, 0, 21, 23),
  (1, 0, 21, 24),
  (1, 0, 21, 25),
  (1, 0, 21, 26),
  (1, 0, 21, 27)
]

def keysAtPart17 : Array (Key) := #[
  (1, 0, 21, 28),
  (1, 0, 21, 29),
  (1, 0, 21, 30),
  (1, 0, 21, 31),
  (1, 0, 21, 32),
  (1, 0, 21, 33),
  (1, 0, 21, 35),
  (1, 0, 22, 34),
  (1, 0, 22, 35),
  (1, 0, 23, 34),
  (1, 0, 23, 35),
  (1, 0, 24, 28),
  (1, 0, 24, 29),
  (1, 0, 24, 30),
  (1, 0, 24, 34),
  (1, 0, 24, 35),
  (1, 0, 25, 28),
  (1, 0, 25, 29),
  (1, 0, 25, 30),
  (1, 0, 25, 34)
]

def keysAtPart18 : Array (Key) := #[
  (1, 0, 25, 35),
  (1, 0, 26, 28),
  (1, 0, 26, 29),
  (1, 0, 26, 30),
  (1, 0, 26, 34),
  (1, 0, 26, 35),
  (1, 0, 27, 34),
  (1, 0, 27, 35),
  (1, 0, 28, 32),
  (1, 0, 28, 33),
  (1, 0, 28, 34),
  (1, 0, 28, 35),
  (1, 0, 29, 32),
  (1, 0, 29, 33),
  (1, 0, 29, 34),
  (1, 0, 29, 35),
  (1, 0, 30, 32),
  (1, 0, 30, 33),
  (1, 0, 30, 34),
  (1, 0, 30, 35)
]

def keysAtPart19 : Array (Key) := #[
  (1, 0, 31, 34),
  (1, 0, 31, 35),
  (1, 0, 32, 34),
  (1, 0, 32, 35),
  (1, 0, 33, 34),
  (1, 0, 33, 35),
  (1, 0, 35, 37),
  (1, 1, 0, 6),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 0, 16),
  (1, 1, 0, 17),
  (1, 1, 0, 18),
  (1, 1, 0, 34),
  (1, 1, 0, 35),
  (1, 1, 0, 36)
]

def keysAtPart20 : Array (Key) := #[
  (1, 1, 3, 10),
  (1, 1, 3, 11),
  (1, 1, 3, 12),
  (1, 1, 3, 13),
  (1, 1, 3, 14),
  (1, 1, 3, 15),
  (1, 1, 3, 16),
  (1, 1, 3, 17),
  (1, 1, 3, 18),
  (1, 1, 3, 31),
  (1, 1, 3, 34),
  (1, 1, 3, 35),
  (1, 1, 3, 36),
  (1, 1, 4, 10),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 4, 13),
  (1, 1, 4, 14),
  (1, 1, 4, 15),
  (1, 1, 4, 16)
]

def keysAtPart21 : Array (Key) := #[
  (1, 1, 4, 17),
  (1, 1, 4, 18),
  (1, 1, 4, 31),
  (1, 1, 4, 34),
  (1, 1, 4, 35),
  (1, 1, 4, 36),
  (1, 1, 5, 31),
  (1, 1, 6, 8),
  (1, 1, 6, 9),
  (1, 1, 6, 10),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 6, 14),
  (1, 1, 6, 15),
  (1, 1, 6, 16),
  (1, 1, 6, 17),
  (1, 1, 6, 26),
  (1, 1, 6, 27),
  (1, 1, 6, 28),
  (1, 1, 6, 31)
]

def keysAtPart22 : Array (Key) := #[
  (1, 1, 6, 34),
  (1, 1, 7, 31),
  (1, 1, 8, 31),
  (1, 1, 8, 35),
  (1, 1, 8, 36),
  (1, 1, 9, 31),
  (1, 1, 9, 35),
  (1, 1, 9, 36),
  (1, 1, 10, 20),
  (1, 1, 10, 21),
  (1, 1, 10, 23),
  (1, 1, 10, 24),
  (1, 1, 10, 25),
  (1, 1, 10, 26),
  (1, 1, 10, 27),
  (1, 1, 10, 28),
  (1, 1, 10, 29),
  (1, 1, 10, 30),
  (1, 1, 10, 31),
  (1, 1, 10, 32)
]

def keysAtPart23 : Array (Key) := #[
  (1, 1, 10, 33),
  (1, 1, 10, 35),
  (1, 1, 10, 36),
  (1, 1, 10, 37),
  (1, 1, 11, 23),
  (1, 1, 11, 24),
  (1, 1, 11, 25),
  (1, 1, 11, 26),
  (1, 1, 11, 27),
  (1, 1, 11, 28),
  (1, 1, 11, 29),
  (1, 1, 11, 30),
  (1, 1, 11, 31),
  (1, 1, 11, 32),
  (1, 1, 11, 33),
  (1, 1, 11, 36),
  (1, 1, 11, 37),
  (1, 1, 12, 17),
  (1, 1, 12, 20),
  (1, 1, 12, 23)
]

def keysAtPart24 : Array (Key) := #[
  (1, 1, 12, 24),
  (1, 1, 12, 25),
  (1, 1, 12, 26),
  (1, 1, 12, 27),
  (1, 1, 12, 28),
  (1, 1, 12, 29),
  (1, 1, 12, 30),
  (1, 1, 12, 31),
  (1, 1, 12, 32),
  (1, 1, 12, 33),
  (1, 1, 12, 36),
  (1, 1, 12, 37),
  (1, 1, 13, 20),
  (1, 1, 13, 21),
  (1, 1, 13, 23),
  (1, 1, 13, 24),
  (1, 1, 13, 25),
  (1, 1, 13, 26),
  (1, 1, 13, 27),
  (1, 1, 13, 28)
]

def keysAtPart25 : Array (Key) := #[
  (1, 1, 13, 29),
  (1, 1, 13, 30),
  (1, 1, 13, 31),
  (1, 1, 13, 32),
  (1, 1, 13, 33),
  (1, 1, 13, 34),
  (1, 1, 13, 35),
  (1, 1, 13, 36),
  (1, 1, 13, 37),
  (1, 1, 14, 17),
  (1, 1, 14, 23),
  (1, 1, 14, 24),
  (1, 1, 14, 25),
  (1, 1, 14, 26),
  (1, 1, 14, 27),
  (1, 1, 14, 28),
  (1, 1, 14, 29),
  (1, 1, 14, 30),
  (1, 1, 14, 31),
  (1, 1, 14, 32)
]

def keysAtPart26 : Array (Key) := #[
  (1, 1, 14, 33),
  (1, 1, 14, 36),
  (1, 1, 14, 37),
  (1, 1, 15, 17),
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
  (1, 1, 15, 36),
  (1, 1, 15, 37),
  (1, 1, 16, 23),
  (1, 1, 16, 24),
  (1, 1, 16, 25)
]

def keysAtPart27 : Array (Key) := #[
  (1, 1, 16, 26),
  (1, 1, 16, 27),
  (1, 1, 16, 28),
  (1, 1, 16, 29),
  (1, 1, 16, 30),
  (1, 1, 16, 31),
  (1, 1, 16, 32),
  (1, 1, 16, 33),
  (1, 1, 16, 36),
  (1, 1, 16, 37),
  (1, 1, 17, 20),
  (1, 1, 17, 21),
  (1, 1, 17, 23),
  (1, 1, 17, 24),
  (1, 1, 17, 25),
  (1, 1, 17, 26),
  (1, 1, 17, 27),
  (1, 1, 17, 28),
  (1, 1, 17, 29),
  (1, 1, 17, 30)
]

def keysAtPart28 : Array (Key) := #[
  (1, 1, 17, 31),
  (1, 1, 17, 32),
  (1, 1, 17, 33),
  (1, 1, 17, 34),
  (1, 1, 17, 35),
  (1, 1, 17, 36),
  (1, 1, 17, 37),
  (1, 1, 18, 20),
  (1, 1, 18, 21),
  (1, 1, 18, 23),
  (1, 1, 18, 24),
  (1, 1, 18, 25),
  (1, 1, 18, 26),
  (1, 1, 18, 27),
  (1, 1, 18, 28),
  (1, 1, 18, 29),
  (1, 1, 18, 30),
  (1, 1, 18, 31),
  (1, 1, 18, 32),
  (1, 1, 18, 33)
]

def keysAtPart29 : Array (Key) := #[
  (1, 1, 18, 34),
  (1, 1, 18, 35),
  (1, 1, 18, 36),
  (1, 1, 18, 37),
  (1, 1, 23, 31),
  (1, 1, 23, 34),
  (1, 1, 23, 35),
  (1, 1, 23, 36),
  (1, 1, 24, 31),
  (1, 1, 24, 34),
  (1, 1, 24, 35),
  (1, 1, 24, 36),
  (1, 1, 25, 34),
  (1, 1, 25, 35),
  (1, 1, 25, 36),
  (1, 1, 26, 34),
  (1, 1, 26, 35),
  (1, 1, 26, 36),
  (1, 1, 27, 34),
  (1, 1, 27, 35)
]

def keysAtPart30 : Array (Key) := #[
  (1, 1, 27, 36),
  (1, 1, 28, 34),
  (1, 1, 28, 35),
  (1, 1, 28, 36),
  (1, 1, 29, 34),
  (1, 1, 29, 35),
  (1, 1, 29, 36),
  (1, 1, 30, 34),
  (1, 1, 30, 35),
  (1, 1, 30, 36),
  (1, 1, 31, 34),
  (1, 1, 31, 35),
  (1, 1, 31, 36),
  (1, 1, 32, 34),
  (1, 1, 32, 35),
  (1, 1, 32, 36),
  (1, 1, 33, 34),
  (1, 1, 33, 35),
  (1, 1, 33, 36),
  (1, 1, 34, 36)
]

def keysAtPart31 : Array (Key) := #[
  (1, 1, 34, 37),
  (1, 2, 1, 3),
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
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
  (1, 2, 1, 21)
]

def keysAtPart32 : Array (Key) := #[
  (1, 2, 1, 25),
  (1, 2, 1, 26),
  (1, 2, 1, 27),
  (1, 2, 1, 28),
  (1, 2, 1, 33),
  (1, 2, 1, 37),
  (1, 2, 3, 19),
  (1, 2, 3, 20),
  (1, 2, 3, 21),
  (1, 2, 3, 22),
  (1, 2, 3, 23),
  (1, 2, 3, 24),
  (1, 2, 3, 25),
  (1, 2, 3, 26),
  (1, 2, 3, 27),
  (1, 2, 3, 35),
  (1, 2, 3, 36),
  (1, 2, 3, 37),
  (1, 2, 4, 19),
  (1, 2, 4, 20)
]

def keysAtPart33 : Array (Key) := #[
  (1, 2, 4, 22),
  (1, 2, 4, 23),
  (1, 2, 4, 24),
  (1, 2, 4, 25),
  (1, 2, 4, 26),
  (1, 2, 4, 27),
  (1, 2, 4, 35),
  (1, 2, 4, 36),
  (1, 2, 4, 37),
  (1, 2, 5, 19),
  (1, 2, 5, 20),
  (1, 2, 5, 22),
  (1, 2, 5, 23),
  (1, 2, 5, 24),
  (1, 2, 5, 25),
  (1, 2, 5, 26),
  (1, 2, 5, 27),
  (1, 2, 5, 35),
  (1, 2, 5, 36),
  (1, 2, 5, 37)
]

def keysAtPart34 : Array (Key) := #[
  (1, 2, 6, 19),
  (1, 2, 6, 20),
  (1, 2, 6, 21),
  (1, 2, 6, 22),
  (1, 2, 6, 23),
  (1, 2, 6, 24),
  (1, 2, 6, 25),
  (1, 2, 6, 26),
  (1, 2, 6, 27),
  (1, 2, 6, 35),
  (1, 2, 6, 36),
  (1, 2, 6, 37),
  (1, 2, 7, 19),
  (1, 2, 7, 20),
  (1, 2, 7, 22),
  (1, 2, 7, 23),
  (1, 2, 7, 24),
  (1, 2, 7, 25),
  (1, 2, 7, 35),
  (1, 2, 7, 36)
]

def keysAtPart35 : Array (Key) := #[
  (1, 2, 7, 37),
  (1, 2, 8, 19),
  (1, 2, 8, 20),
  (1, 2, 8, 21),
  (1, 2, 8, 22),
  (1, 2, 8, 23),
  (1, 2, 8, 24),
  (1, 2, 8, 25),
  (1, 2, 8, 26),
  (1, 2, 8, 27),
  (1, 2, 8, 35),
  (1, 2, 8, 36),
  (1, 2, 8, 37),
  (1, 2, 9, 22),
  (1, 2, 9, 23),
  (1, 2, 9, 35),
  (1, 2, 9, 36),
  (1, 2, 9, 37),
  (1, 2, 10, 21),
  (1, 2, 10, 22)
]

def keysAtPart36 : Array (Key) := #[
  (1, 2, 10, 23),
  (1, 2, 10, 24),
  (1, 2, 10, 35),
  (1, 2, 10, 36),
  (1, 2, 10, 37),
  (1, 2, 11, 19),
  (1, 2, 11, 20),
  (1, 2, 11, 22),
  (1, 2, 11, 23),
  (1, 2, 11, 24),
  (1, 2, 11, 27),
  (1, 2, 11, 35),
  (1, 2, 11, 36),
  (1, 2, 11, 37),
  (1, 2, 12, 22),
  (1, 2, 12, 23),
  (1, 2, 12, 35),
  (1, 2, 12, 36),
  (1, 2, 12, 37),
  (1, 2, 13, 22)
]

def keysAtPart37 : Array (Key) := #[
  (1, 2, 13, 23),
  (1, 2, 13, 35),
  (1, 2, 13, 36),
  (1, 2, 13, 37),
  (1, 2, 14, 22),
  (1, 2, 14, 23),
  (1, 2, 14, 35),
  (1, 2, 14, 36),
  (1, 2, 14, 37),
  (1, 2, 15, 22),
  (1, 2, 15, 23),
  (1, 2, 15, 35),
  (1, 2, 15, 36),
  (1, 2, 15, 37),
  (1, 2, 16, 22),
  (1, 2, 16, 23),
  (1, 2, 16, 35),
  (1, 2, 16, 36),
  (1, 2, 16, 37),
  (1, 2, 17, 22)
]

def keysAtPart38 : Array (Key) := #[
  (1, 2, 17, 23),
  (1, 2, 17, 35),
  (1, 2, 17, 36),
  (1, 2, 17, 37),
  (1, 2, 18, 22),
  (1, 2, 18, 23),
  (1, 2, 18, 35),
  (1, 2, 18, 36),
  (1, 2, 18, 37),
  (1, 2, 19, 22),
  (1, 2, 19, 23),
  (1, 2, 19, 28),
  (1, 2, 19, 33),
  (1, 2, 19, 35),
  (1, 2, 19, 36),
  (1, 2, 19, 37),
  (1, 2, 20, 22),
  (1, 2, 20, 23),
  (1, 2, 20, 28),
  (1, 2, 20, 33)
]

def keysAtPart39 : Array (Key) := #[
  (1, 2, 20, 35),
  (1, 2, 20, 36),
  (1, 2, 20, 37),
  (1, 2, 21, 22),
  (1, 2, 21, 23),
  (1, 2, 21, 26),
  (1, 2, 21, 27),
  (1, 2, 21, 28),
  (1, 2, 21, 29),
  (1, 2, 21, 30),
  (1, 2, 21, 31),
  (1, 2, 21, 32),
  (1, 2, 21, 33),
  (1, 2, 21, 35),
  (1, 2, 21, 36),
  (1, 2, 21, 37),
  (1, 2, 22, 25),
  (1, 2, 22, 26),
  (1, 2, 22, 27),
  (1, 2, 22, 28)
]

def keysAtPart40 : Array (Key) := #[
  (1, 2, 22, 33),
  (1, 2, 22, 36),
  (1, 2, 23, 25),
  (1, 2, 23, 26),
  (1, 2, 23, 27),
  (1, 2, 23, 28),
  (1, 2, 23, 33),
  (1, 2, 23, 36),
  (1, 2, 24, 27),
  (1, 2, 24, 28),
  (1, 2, 24, 29),
  (1, 2, 24, 33),
  (1, 2, 25, 27),
  (1, 2, 25, 28),
  (1, 2, 25, 29),
  (1, 2, 25, 30),
  (1, 2, 25, 31),
  (1, 2, 25, 32),
  (1, 2, 25, 33),
  (1, 2, 25, 35)
]

def keysAtPart41 : Array (Key) := #[
  (1, 2, 25, 36),
  (1, 2, 25, 37),
  (1, 2, 26, 27),
  (1, 2, 26, 28),
  (1, 2, 26, 29),
  (1, 2, 26, 33),
  (1, 2, 26, 35),
  (1, 2, 26, 36),
  (1, 2, 26, 37),
  (1, 2, 27, 28),
  (1, 2, 27, 33),
  (1, 2, 27, 35),
  (1, 2, 27, 36),
  (1, 2, 27, 37),
  (1, 2, 28, 35),
  (1, 2, 28, 36),
  (1, 2, 28, 37),
  (1, 2, 33, 35),
  (1, 2, 33, 36),
  (1, 2, 33, 37)
]

def keysAtPart42 : Array (Key) := #[
  (1, 3, 2, 5),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 2, 15),
  (1, 3, 2, 16),
  (1, 3, 2, 17),
  (1, 3, 2, 22),
  (1, 3, 2, 23),
  (1, 3, 2, 24),
  (1, 3, 2, 25),
  (1, 3, 2, 26),
  (1, 3, 2, 27),
  (1, 3, 2, 28),
  (1, 3, 2, 29),
  (1, 3, 2, 30),
  (1, 3, 2, 31)
]

def keysAtPart43 : Array (Key) := #[
  (1, 3, 2, 32),
  (1, 3, 2, 33),
  (1, 3, 2, 35),
  (1, 3, 5, 6),
  (1, 3, 5, 7),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 10),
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
  (1, 3, 5, 22)
]

def keysAtPart44 : Array (Key) := #[
  (1, 3, 5, 23),
  (1, 3, 5, 24),
  (1, 3, 5, 25),
  (1, 3, 5, 26),
  (1, 3, 5, 27),
  (1, 3, 5, 28),
  (1, 3, 5, 29),
  (1, 3, 5, 30),
  (1, 3, 5, 31),
  (1, 3, 5, 32),
  (1, 3, 5, 33),
  (1, 3, 5, 34),
  (1, 3, 5, 35),
  (1, 3, 5, 36),
  (1, 3, 5, 37),
  (1, 3, 6, 17),
  (1, 3, 6, 22),
  (1, 3, 6, 23),
  (1, 3, 6, 24),
  (1, 3, 6, 25)
]

def keysAtPart45 : Array (Key) := #[
  (1, 3, 6, 26),
  (1, 3, 6, 27),
  (1, 3, 6, 28),
  (1, 3, 6, 29),
  (1, 3, 6, 30),
  (1, 3, 6, 31),
  (1, 3, 6, 32),
  (1, 3, 6, 33),
  (1, 3, 7, 22),
  (1, 3, 7, 23),
  (1, 3, 7, 24),
  (1, 3, 7, 25),
  (1, 3, 7, 26),
  (1, 3, 7, 27),
  (1, 3, 7, 28),
  (1, 3, 7, 29),
  (1, 3, 7, 30),
  (1, 3, 7, 31),
  (1, 3, 7, 32),
  (1, 3, 7, 33)
]

def keysAtPart46 : Array (Key) := #[
  (1, 3, 8, 22),
  (1, 3, 8, 23),
  (1, 3, 8, 24),
  (1, 3, 8, 25),
  (1, 3, 8, 26),
  (1, 3, 8, 27),
  (1, 3, 8, 28),
  (1, 3, 8, 29),
  (1, 3, 8, 30),
  (1, 3, 8, 31),
  (1, 3, 8, 32),
  (1, 3, 8, 33),
  (1, 3, 9, 17),
  (1, 3, 9, 21),
  (1, 3, 9, 22),
  (1, 3, 9, 23),
  (1, 3, 9, 24),
  (1, 3, 9, 25),
  (1, 3, 9, 26),
  (1, 3, 9, 27)
]

def keysAtPart47 : Array (Key) := #[
  (1, 3, 9, 28),
  (1, 3, 9, 29),
  (1, 3, 9, 30),
  (1, 3, 9, 31),
  (1, 3, 9, 32),
  (1, 3, 9, 33),
  (1, 3, 9, 37),
  (1, 3, 10, 21),
  (1, 3, 10, 22),
  (1, 3, 10, 23),
  (1, 3, 10, 24),
  (1, 3, 10, 25),
  (1, 3, 10, 26),
  (1, 3, 10, 27),
  (1, 3, 10, 28),
  (1, 3, 10, 29),
  (1, 3, 10, 30),
  (1, 3, 10, 31),
  (1, 3, 10, 32),
  (1, 3, 10, 33)
]

def keysAtPart48 : Array (Key) := #[
  (1, 3, 10, 37),
  (1, 3, 11, 21),
  (1, 3, 11, 22),
  (1, 3, 11, 23),
  (1, 3, 11, 24),
  (1, 3, 11, 25),
  (1, 3, 11, 26),
  (1, 3, 11, 27),
  (1, 3, 11, 28),
  (1, 3, 11, 29),
  (1, 3, 11, 30),
  (1, 3, 11, 31),
  (1, 3, 11, 32),
  (1, 3, 11, 33),
  (1, 3, 11, 37),
  (1, 3, 12, 17),
  (1, 3, 12, 21),
  (1, 3, 12, 22),
  (1, 3, 12, 23),
  (1, 3, 12, 24)
]

def keysAtPart49 : Array (Key) := #[
  (1, 3, 12, 25),
  (1, 3, 12, 26),
  (1, 3, 12, 27),
  (1, 3, 12, 28),
  (1, 3, 12, 29),
  (1, 3, 12, 30),
  (1, 3, 12, 31),
  (1, 3, 12, 32),
  (1, 3, 12, 33),
  (1, 3, 12, 37),
  (1, 3, 13, 17),
  (1, 3, 13, 21),
  (1, 3, 13, 22),
  (1, 3, 13, 23),
  (1, 3, 13, 24),
  (1, 3, 13, 25),
  (1, 3, 13, 26),
  (1, 3, 13, 27),
  (1, 3, 13, 28),
  (1, 3, 13, 29)
]

def keysAtPart50 : Array (Key) := #[
  (1, 3, 13, 30),
  (1, 3, 13, 31),
  (1, 3, 13, 32),
  (1, 3, 13, 33),
  (1, 3, 13, 37),
  (1, 3, 14, 21),
  (1, 3, 14, 22),
  (1, 3, 14, 23),
  (1, 3, 14, 24),
  (1, 3, 14, 25),
  (1, 3, 14, 26),
  (1, 3, 14, 27),
  (1, 3, 14, 28),
  (1, 3, 14, 29),
  (1, 3, 14, 30),
  (1, 3, 14, 31),
  (1, 3, 14, 32),
  (1, 3, 14, 33),
  (1, 3, 14, 37),
  (1, 3, 15, 21)
]

def keysAtPart51 : Array (Key) := #[
  (1, 3, 15, 22),
  (1, 3, 15, 23),
  (1, 3, 15, 24),
  (1, 3, 15, 25),
  (1, 3, 15, 26),
  (1, 3, 15, 27),
  (1, 3, 15, 28),
  (1, 3, 15, 29),
  (1, 3, 15, 30),
  (1, 3, 15, 31),
  (1, 3, 15, 32),
  (1, 3, 15, 33),
  (1, 3, 15, 37),
  (1, 3, 16, 17),
  (1, 3, 16, 21),
  (1, 3, 16, 22),
  (1, 3, 16, 23),
  (1, 3, 16, 24),
  (1, 3, 16, 25),
  (1, 3, 16, 26)
]

def keysAtPart52 : Array (Key) := #[
  (1, 3, 16, 27),
  (1, 3, 16, 28),
  (1, 3, 16, 29),
  (1, 3, 16, 30),
  (1, 3, 16, 31),
  (1, 3, 16, 32),
  (1, 3, 16, 33),
  (1, 3, 16, 37),
  (1, 3, 17, 21),
  (1, 3, 17, 22),
  (1, 3, 17, 23),
  (1, 3, 17, 24),
  (1, 3, 17, 25),
  (1, 3, 17, 26),
  (1, 3, 17, 27),
  (1, 3, 17, 28),
  (1, 3, 17, 29),
  (1, 3, 17, 30),
  (1, 3, 17, 31),
  (1, 3, 17, 32)
]

def keysAtPart53 : Array (Key) := #[
  (1, 3, 17, 33),
  (1, 3, 17, 37),
  (1, 3, 18, 22),
  (1, 3, 18, 23),
  (1, 3, 18, 24),
  (1, 3, 18, 25),
  (1, 3, 18, 26),
  (1, 3, 18, 27),
  (1, 3, 18, 28),
  (1, 3, 18, 29),
  (1, 3, 18, 30),
  (1, 3, 18, 31),
  (1, 3, 18, 32),
  (1, 3, 18, 33),
  (1, 3, 19, 22),
  (1, 3, 19, 23),
  (1, 3, 19, 24),
  (1, 3, 19, 25),
  (1, 3, 19, 26),
  (1, 3, 19, 27)
]

def keysAtPart54 : Array (Key) := #[
  (1, 3, 19, 28),
  (1, 3, 19, 29),
  (1, 3, 19, 30),
  (1, 3, 19, 31),
  (1, 3, 19, 32),
  (1, 3, 19, 33),
  (1, 3, 20, 22),
  (1, 3, 20, 23),
  (1, 3, 20, 24),
  (1, 3, 20, 25),
  (1, 3, 20, 26),
  (1, 3, 20, 27),
  (1, 3, 20, 28),
  (1, 3, 20, 29),
  (1, 3, 20, 30),
  (1, 3, 20, 31),
  (1, 3, 20, 32),
  (1, 3, 20, 33),
  (1, 3, 21, 22),
  (1, 3, 21, 23)
]

def keysAtPart55 : Array (Key) := #[
  (1, 3, 21, 24),
  (1, 3, 21, 25),
  (1, 3, 21, 26),
  (1, 3, 21, 27),
  (1, 3, 21, 28),
  (1, 3, 21, 29),
  (1, 3, 21, 30),
  (1, 3, 21, 31),
  (1, 3, 21, 32),
  (1, 3, 21, 33),
  (1, 3, 21, 35),
  (1, 3, 22, 23),
  (1, 3, 22, 24),
  (1, 3, 22, 25),
  (1, 3, 22, 26),
  (1, 3, 22, 27),
  (1, 3, 22, 32),
  (1, 3, 22, 33),
  (1, 3, 22, 34),
  (1, 3, 22, 35)
]

def keysAtPart56 : Array (Key) := #[
  (1, 3, 23, 27),
  (1, 3, 23, 34),
  (1, 3, 23, 35),
  (1, 3, 24, 27),
  (1, 3, 24, 34),
  (1, 3, 24, 35),
  (1, 3, 25, 27),
  (1, 3, 25, 34),
  (1, 3, 25, 35),
  (1, 3, 26, 27),
  (1, 3, 26, 34),
  (1, 3, 26, 35),
  (1, 3, 27, 32),
  (1, 3, 27, 33),
  (1, 3, 27, 34),
  (1, 3, 27, 35),
  (1, 3, 28, 34),
  (1, 3, 28, 35),
  (1, 3, 29, 34),
  (1, 3, 29, 35)
]

def keysAtPart57 : Array (Key) := #[
  (1, 3, 30, 34),
  (1, 3, 30, 35),
  (1, 3, 31, 34),
  (1, 3, 31, 35),
  (1, 3, 32, 34),
  (1, 3, 32, 35),
  (1, 3, 33, 34),
  (1, 3, 33, 35),
  (1, 3, 35, 37),
  (1, 4, 0, 1),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 0, 10),
  (1, 4, 0, 11),
  (1, 4, 0, 12),
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 0, 15)
]

def keysAtPart58 : Array (Key) := #[
  (1, 4, 0, 16),
  (1, 4, 0, 17),
  (1, 4, 0, 18),
  (1, 4, 0, 19),
  (1, 4, 0, 20),
  (1, 4, 0, 21),
  (1, 4, 0, 22),
  (1, 4, 0, 23),
  (1, 4, 0, 24),
  (1, 4, 0, 25),
  (1, 4, 0, 26),
  (1, 4, 0, 32),
  (1, 4, 0, 33),
  (1, 4, 0, 34),
  (1, 4, 0, 35),
  (1, 4, 1, 3),
  (1, 4, 1, 36),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8)
]

def keysAtPart59 : Array (Key) := #[
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 3, 15),
  (1, 4, 3, 16),
  (1, 4, 3, 17),
  (1, 4, 3, 18),
  (1, 4, 3, 19),
  (1, 4, 3, 20),
  (1, 4, 3, 21),
  (1, 4, 3, 22),
  (1, 4, 3, 23),
  (1, 4, 3, 24),
  (1, 4, 3, 25),
  (1, 4, 3, 26),
  (1, 4, 3, 32),
  (1, 4, 3, 33)
]

def keysAtPart60 : Array (Key) := #[
  (1, 4, 3, 34),
  (1, 4, 3, 35),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 6, 14),
  (1, 4, 6, 15),
  (1, 4, 6, 16),
  (1, 4, 6, 17),
  (1, 4, 6, 18),
  (1, 4, 6, 19),
  (1, 4, 6, 20),
  (1, 4, 6, 21),
  (1, 4, 6, 34),
  (1, 4, 6, 35),
  (1, 4, 6, 36)
]

def keysAtPart61 : Array (Key) := #[
  (1, 4, 6, 37),
  (1, 4, 7, 18),
  (1, 4, 7, 19),
  (1, 4, 7, 20),
  (1, 4, 7, 21),
  (1, 4, 7, 34),
  (1, 4, 7, 36),
  (1, 4, 7, 37),
  (1, 4, 8, 18),
  (1, 4, 8, 19),
  (1, 4, 8, 20),
  (1, 4, 8, 21),
  (1, 4, 8, 34),
  (1, 4, 8, 36),
  (1, 4, 8, 37),
  (1, 4, 9, 18),
  (1, 4, 9, 19),
  (1, 4, 9, 20),
  (1, 4, 9, 21),
  (1, 4, 9, 34)
]

def keysAtPart62 : Array (Key) := #[
  (1, 4, 9, 36),
  (1, 4, 9, 37),
  (1, 4, 10, 18),
  (1, 4, 10, 19),
  (1, 4, 10, 20),
  (1, 4, 10, 21),
  (1, 4, 10, 34),
  (1, 4, 10, 36),
  (1, 4, 10, 37),
  (1, 4, 11, 18),
  (1, 4, 11, 19),
  (1, 4, 11, 20),
  (1, 4, 11, 21),
  (1, 4, 11, 34),
  (1, 4, 11, 36),
  (1, 4, 11, 37),
  (1, 4, 12, 18),
  (1, 4, 12, 19),
  (1, 4, 12, 20),
  (1, 4, 12, 21)
]

def keysAtPart63 : Array (Key) := #[
  (1, 4, 12, 34),
  (1, 4, 12, 36),
  (1, 4, 12, 37),
  (1, 4, 13, 18),
  (1, 4, 13, 19),
  (1, 4, 13, 20),
  (1, 4, 13, 21),
  (1, 4, 13, 34),
  (1, 4, 13, 36),
  (1, 4, 13, 37),
  (1, 4, 14, 18),
  (1, 4, 14, 19),
  (1, 4, 14, 20),
  (1, 4, 14, 21),
  (1, 4, 14, 34),
  (1, 4, 14, 36),
  (1, 4, 14, 37),
  (1, 4, 15, 18),
  (1, 4, 15, 19),
  (1, 4, 15, 20)
]

def keysAtPart64 : Array (Key) := #[
  (1, 4, 15, 21),
  (1, 4, 15, 34),
  (1, 4, 15, 36),
  (1, 4, 15, 37),
  (1, 4, 16, 18),
  (1, 4, 16, 19),
  (1, 4, 16, 20),
  (1, 4, 16, 21),
  (1, 4, 16, 34),
  (1, 4, 16, 36),
  (1, 4, 16, 37),
  (1, 4, 17, 19),
  (1, 4, 17, 34),
  (1, 4, 17, 36),
  (1, 4, 18, 34),
  (1, 4, 18, 35),
  (1, 4, 18, 36),
  (1, 4, 19, 35),
  (1, 4, 20, 34),
  (1, 4, 20, 35)
]

def keysAtPart65 : Array (Key) := #[
  (1, 4, 20, 36),
  (1, 4, 21, 34),
  (1, 4, 21, 35),
  (1, 4, 21, 36),
  (1, 4, 22, 36),
  (1, 4, 23, 36),
  (1, 4, 24, 36),
  (1, 4, 25, 36),
  (1, 4, 26, 36),
  (1, 4, 32, 36),
  (1, 4, 33, 36),
  (1, 4, 34, 35),
  (1, 4, 35, 36),
  (1, 4, 35, 37),
  (1, 5, 2, 4),
  (1, 5, 2, 22),
  (1, 5, 2, 23),
  (1, 5, 2, 24),
  (1, 5, 2, 25),
  (1, 5, 2, 26)
]

def keysAtPart66 : Array (Key) := #[
  (1, 5, 2, 27),
  (1, 5, 2, 28),
  (1, 5, 2, 29),
  (1, 5, 2, 30),
  (1, 5, 2, 31),
  (1, 5, 2, 32),
  (1, 5, 2, 33),
  (1, 5, 2, 37),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 4, 15),
  (1, 5, 4, 16),
  (1, 5, 4, 17),
  (1, 5, 4, 18)
]

def keysAtPart67 : Array (Key) := #[
  (1, 5, 4, 19),
  (1, 5, 4, 20),
  (1, 5, 4, 21),
  (1, 5, 4, 34),
  (1, 5, 4, 35),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 7, 14),
  (1, 5, 7, 15),
  (1, 5, 7, 16),
  (1, 5, 7, 17),
  (1, 5, 7, 18),
  (1, 5, 7, 19),
  (1, 5, 7, 20),
  (1, 5, 7, 21),
  (1, 5, 7, 22)
]

def keysAtPart68 : Array (Key) := #[
  (1, 5, 7, 23),
  (1, 5, 7, 24),
  (1, 5, 7, 25),
  (1, 5, 7, 26),
  (1, 5, 7, 27),
  (1, 5, 7, 28),
  (1, 5, 7, 29),
  (1, 5, 7, 30),
  (1, 5, 7, 31),
  (1, 5, 7, 32),
  (1, 5, 7, 33),
  (1, 5, 7, 34),
  (1, 5, 7, 35),
  (1, 5, 7, 36),
  (1, 5, 7, 37),
  (1, 5, 8, 22),
  (1, 5, 8, 23),
  (1, 5, 8, 24),
  (1, 5, 8, 25),
  (1, 5, 8, 26)
]

def keysAtPart69 : Array (Key) := #[
  (1, 5, 8, 27),
  (1, 5, 8, 28),
  (1, 5, 8, 29),
  (1, 5, 8, 30),
  (1, 5, 8, 31),
  (1, 5, 8, 32),
  (1, 5, 8, 33),
  (1, 5, 8, 36),
  (1, 5, 8, 37),
  (1, 5, 9, 17),
  (1, 5, 9, 18),
  (1, 5, 9, 22),
  (1, 5, 9, 23),
  (1, 5, 9, 24),
  (1, 5, 9, 25),
  (1, 5, 9, 26),
  (1, 5, 9, 27),
  (1, 5, 9, 28),
  (1, 5, 9, 29),
  (1, 5, 9, 30)
]

def keysAtPart70 : Array (Key) := #[
  (1, 5, 9, 31),
  (1, 5, 9, 32),
  (1, 5, 9, 33),
  (1, 5, 9, 35),
  (1, 5, 9, 36),
  (1, 5, 9, 37),
  (1, 5, 10, 22),
  (1, 5, 10, 23),
  (1, 5, 10, 24),
  (1, 5, 10, 25),
  (1, 5, 10, 26),
  (1, 5, 10, 27),
  (1, 5, 10, 28),
  (1, 5, 10, 29),
  (1, 5, 10, 30),
  (1, 5, 10, 31),
  (1, 5, 10, 32),
  (1, 5, 10, 33),
  (1, 5, 10, 37),
  (1, 5, 11, 22)
]

def keysAtPart71 : Array (Key) := #[
  (1, 5, 11, 23),
  (1, 5, 11, 24),
  (1, 5, 11, 25),
  (1, 5, 11, 26),
  (1, 5, 11, 27),
  (1, 5, 11, 28),
  (1, 5, 11, 29),
  (1, 5, 11, 30),
  (1, 5, 11, 31),
  (1, 5, 11, 32),
  (1, 5, 11, 33),
  (1, 5, 11, 37),
  (1, 5, 12, 22),
  (1, 5, 12, 23),
  (1, 5, 12, 24),
  (1, 5, 12, 25),
  (1, 5, 12, 26),
  (1, 5, 12, 27),
  (1, 5, 12, 28),
  (1, 5, 12, 29)
]

def keysAtPart72 : Array (Key) := #[
  (1, 5, 12, 30),
  (1, 5, 12, 31),
  (1, 5, 12, 32),
  (1, 5, 12, 33),
  (1, 5, 12, 37),
  (1, 5, 13, 22),
  (1, 5, 13, 23),
  (1, 5, 13, 24),
  (1, 5, 13, 25),
  (1, 5, 13, 26),
  (1, 5, 13, 27),
  (1, 5, 13, 28),
  (1, 5, 13, 29),
  (1, 5, 13, 30),
  (1, 5, 13, 31),
  (1, 5, 13, 32),
  (1, 5, 13, 33),
  (1, 5, 13, 37),
  (1, 5, 14, 22),
  (1, 5, 14, 23)
]

def keysAtPart73 : Array (Key) := #[
  (1, 5, 14, 24),
  (1, 5, 14, 25),
  (1, 5, 14, 26),
  (1, 5, 14, 27),
  (1, 5, 14, 28),
  (1, 5, 14, 29),
  (1, 5, 14, 30),
  (1, 5, 14, 31),
  (1, 5, 14, 32),
  (1, 5, 14, 33),
  (1, 5, 14, 37),
  (1, 5, 15, 22),
  (1, 5, 15, 23),
  (1, 5, 15, 24),
  (1, 5, 15, 25),
  (1, 5, 15, 26),
  (1, 5, 15, 27),
  (1, 5, 15, 28),
  (1, 5, 15, 29),
  (1, 5, 15, 30)
]

def keysAtPart74 : Array (Key) := #[
  (1, 5, 15, 31),
  (1, 5, 15, 32),
  (1, 5, 15, 33),
  (1, 5, 15, 37),
  (1, 5, 16, 22),
  (1, 5, 16, 23),
  (1, 5, 16, 24),
  (1, 5, 16, 25),
  (1, 5, 16, 26),
  (1, 5, 16, 27),
  (1, 5, 16, 28),
  (1, 5, 16, 29),
  (1, 5, 16, 30),
  (1, 5, 16, 31),
  (1, 5, 16, 32),
  (1, 5, 16, 33),
  (1, 5, 16, 37),
  (1, 5, 17, 22),
  (1, 5, 17, 23),
  (1, 5, 17, 24)
]

def keysAtPart75 : Array (Key) := #[
  (1, 5, 17, 25),
  (1, 5, 17, 26),
  (1, 5, 17, 27),
  (1, 5, 17, 28),
  (1, 5, 17, 29),
  (1, 5, 17, 30),
  (1, 5, 17, 31),
  (1, 5, 17, 32),
  (1, 5, 17, 33),
  (1, 5, 17, 37),
  (1, 5, 18, 22),
  (1, 5, 18, 23),
  (1, 5, 18, 24),
  (1, 5, 18, 25),
  (1, 5, 18, 26),
  (1, 5, 18, 27),
  (1, 5, 18, 28),
  (1, 5, 18, 29),
  (1, 5, 18, 30),
  (1, 5, 18, 31)
]

def keysAtPart76 : Array (Key) := #[
  (1, 5, 18, 32),
  (1, 5, 18, 33),
  (1, 5, 18, 37),
  (1, 5, 19, 22),
  (1, 5, 19, 23),
  (1, 5, 19, 24),
  (1, 5, 19, 25),
  (1, 5, 19, 26),
  (1, 5, 19, 27),
  (1, 5, 19, 28),
  (1, 5, 19, 29),
  (1, 5, 19, 30),
  (1, 5, 19, 31),
  (1, 5, 19, 32),
  (1, 5, 19, 33),
  (1, 5, 19, 37),
  (1, 5, 20, 22),
  (1, 5, 20, 23),
  (1, 5, 20, 24),
  (1, 5, 20, 25)
]

def keysAtPart77 : Array (Key) := #[
  (1, 5, 20, 26),
  (1, 5, 20, 27),
  (1, 5, 20, 28),
  (1, 5, 20, 29),
  (1, 5, 20, 30),
  (1, 5, 20, 31),
  (1, 5, 20, 32),
  (1, 5, 20, 33),
  (1, 5, 20, 37),
  (1, 5, 21, 22),
  (1, 5, 21, 23),
  (1, 5, 21, 24),
  (1, 5, 21, 25),
  (1, 5, 21, 26),
  (1, 5, 21, 27),
  (1, 5, 21, 28),
  (1, 5, 21, 29),
  (1, 5, 21, 30),
  (1, 5, 21, 31),
  (1, 5, 21, 32)
]

def keysAtPart78 : Array (Key) := #[
  (1, 5, 21, 33),
  (1, 5, 21, 37),
  (1, 5, 22, 25),
  (1, 5, 22, 26),
  (1, 5, 22, 27),
  (1, 5, 22, 28),
  (1, 5, 22, 29),
  (1, 5, 22, 30),
  (1, 5, 22, 34),
  (1, 5, 22, 35),
  (1, 5, 23, 26),
  (1, 5, 23, 27),
  (1, 5, 23, 28),
  (1, 5, 23, 29),
  (1, 5, 23, 30),
  (1, 5, 23, 34),
  (1, 5, 23, 35),
  (1, 5, 24, 25),
  (1, 5, 24, 26),
  (1, 5, 24, 27)
]

def keysAtPart79 : Array (Key) := #[
  (1, 5, 24, 28),
  (1, 5, 24, 29),
  (1, 5, 24, 30),
  (1, 5, 24, 31),
  (1, 5, 24, 32),
  (1, 5, 24, 33),
  (1, 5, 24, 34),
  (1, 5, 24, 35),
  (1, 5, 25, 28),
  (1, 5, 25, 29),
  (1, 5, 25, 30),
  (1, 5, 25, 31),
  (1, 5, 25, 32),
  (1, 5, 25, 33),
  (1, 5, 25, 34),
  (1, 5, 25, 35),
  (1, 5, 26, 28),
  (1, 5, 26, 29),
  (1, 5, 26, 30),
  (1, 5, 26, 31)
]

def keysAtPart80 : Array (Key) := #[
  (1, 5, 26, 32),
  (1, 5, 26, 33),
  (1, 5, 26, 34),
  (1, 5, 26, 35),
  (1, 5, 27, 32),
  (1, 5, 27, 33),
  (1, 5, 27, 34),
  (1, 5, 27, 35),
  (1, 5, 28, 32),
  (1, 5, 28, 33),
  (1, 5, 28, 34),
  (1, 5, 28, 35),
  (1, 5, 29, 32),
  (1, 5, 29, 33),
  (1, 5, 29, 34),
  (1, 5, 29, 35),
  (1, 5, 30, 32),
  (1, 5, 30, 33),
  (1, 5, 30, 34),
  (1, 5, 30, 35)
]

def keysAtPart81 : Array (Key) := #[
  (1, 5, 31, 34),
  (1, 5, 31, 35),
  (1, 5, 32, 34),
  (1, 5, 32, 35),
  (1, 5, 33, 34),
  (1, 5, 33, 35),
  (1, 5, 34, 37),
  (1, 5, 35, 37),
  (1, 6, 0, 1),
  (1, 6, 0, 8),
  (1, 6, 0, 9),
  (1, 6, 0, 10),
  (1, 6, 0, 11),
  (1, 6, 0, 12),
  (1, 6, 0, 13),
  (1, 6, 0, 14),
  (1, 6, 0, 15),
  (1, 6, 0, 16),
  (1, 6, 0, 17),
  (1, 6, 0, 18)
]

def keysAtPart82 : Array (Key) := #[
  (1, 6, 0, 19),
  (1, 6, 0, 20),
  (1, 6, 0, 21),
  (1, 6, 0, 22),
  (1, 6, 0, 23),
  (1, 6, 0, 24),
  (1, 6, 0, 25),
  (1, 6, 0, 26),
  (1, 6, 0, 32),
  (1, 6, 0, 33),
  (1, 6, 0, 34),
  (1, 6, 0, 35),
  (1, 6, 1, 3),
  (1, 6, 1, 5),
  (1, 6, 1, 36),
  (1, 6, 1, 37),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11)
]

def keysAtPart83 : Array (Key) := #[
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 3, 14),
  (1, 6, 3, 15),
  (1, 6, 3, 16),
  (1, 6, 3, 17),
  (1, 6, 3, 18),
  (1, 6, 3, 19),
  (1, 6, 3, 20),
  (1, 6, 3, 21),
  (1, 6, 3, 22),
  (1, 6, 3, 23),
  (1, 6, 3, 24),
  (1, 6, 3, 25),
  (1, 6, 3, 26),
  (1, 6, 3, 32),
  (1, 6, 3, 33),
  (1, 6, 3, 34),
  (1, 6, 3, 35),
  (1, 6, 5, 8)
]

def keysAtPart84 : Array (Key) := #[
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 5, 15),
  (1, 6, 5, 16),
  (1, 6, 5, 17),
  (1, 6, 5, 18),
  (1, 6, 5, 19),
  (1, 6, 5, 20),
  (1, 6, 5, 21),
  (1, 6, 5, 22),
  (1, 6, 5, 23),
  (1, 6, 5, 24),
  (1, 6, 5, 25),
  (1, 6, 5, 26),
  (1, 6, 5, 32),
  (1, 6, 5, 33)
]

def keysAtPart85 : Array (Key) := #[
  (1, 6, 5, 34),
  (1, 6, 5, 35),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 8, 14),
  (1, 6, 8, 15),
  (1, 6, 8, 16),
  (1, 6, 8, 17),
  (1, 6, 8, 18),
  (1, 6, 8, 19),
  (1, 6, 8, 20),
  (1, 6, 8, 21),
  (1, 6, 8, 34),
  (1, 6, 8, 35),
  (1, 6, 8, 36),
  (1, 6, 8, 37),
  (1, 6, 9, 18)
]

def keysAtPart86 : Array (Key) := #[
  (1, 6, 9, 19),
  (1, 6, 9, 20),
  (1, 6, 9, 21),
  (1, 6, 9, 34),
  (1, 6, 9, 36),
  (1, 6, 9, 37),
  (1, 6, 10, 18),
  (1, 6, 10, 19),
  (1, 6, 10, 20),
  (1, 6, 10, 21),
  (1, 6, 10, 34),
  (1, 6, 10, 36),
  (1, 6, 10, 37),
  (1, 6, 11, 18),
  (1, 6, 11, 19),
  (1, 6, 11, 20),
  (1, 6, 11, 21),
  (1, 6, 11, 34),
  (1, 6, 11, 36),
  (1, 6, 11, 37)
]

def keysAtPart87 : Array (Key) := #[
  (1, 6, 12, 18),
  (1, 6, 12, 19),
  (1, 6, 12, 20),
  (1, 6, 12, 21),
  (1, 6, 12, 34),
  (1, 6, 12, 36),
  (1, 6, 12, 37),
  (1, 6, 13, 18),
  (1, 6, 13, 19),
  (1, 6, 13, 20),
  (1, 6, 13, 21),
  (1, 6, 13, 36),
  (1, 6, 13, 37),
  (1, 6, 14, 18),
  (1, 6, 14, 19),
  (1, 6, 14, 20),
  (1, 6, 14, 21),
  (1, 6, 14, 36),
  (1, 6, 14, 37),
  (1, 6, 15, 18)
]

def keysAtPart88 : Array (Key) := #[
  (1, 6, 15, 19),
  (1, 6, 15, 20),
  (1, 6, 15, 21),
  (1, 6, 15, 36),
  (1, 6, 15, 37),
  (1, 6, 16, 18),
  (1, 6, 16, 19),
  (1, 6, 16, 20),
  (1, 6, 16, 21),
  (1, 6, 16, 36),
  (1, 6, 16, 37),
  (1, 6, 17, 19),
  (1, 6, 17, 20),
  (1, 6, 17, 21),
  (1, 6, 17, 34),
  (1, 6, 17, 36),
  (1, 6, 17, 37),
  (1, 6, 18, 19),
  (1, 6, 18, 20),
  (1, 6, 18, 21)
]

def keysAtPart89 : Array (Key) := #[
  (1, 6, 18, 34),
  (1, 6, 18, 36),
  (1, 6, 18, 37),
  (1, 6, 19, 34),
  (1, 6, 19, 36),
  (1, 6, 19, 37),
  (1, 6, 20, 34),
  (1, 6, 20, 36),
  (1, 6, 20, 37),
  (1, 6, 21, 34),
  (1, 6, 21, 36),
  (1, 6, 21, 37),
  (1, 6, 22, 36),
  (1, 6, 22, 37),
  (1, 6, 23, 36),
  (1, 6, 23, 37),
  (1, 6, 24, 36),
  (1, 6, 24, 37),
  (1, 6, 25, 36),
  (1, 6, 25, 37)
]

def keysAtPart90 : Array (Key) := #[
  (1, 6, 26, 36),
  (1, 6, 26, 37),
  (1, 6, 32, 36),
  (1, 6, 32, 37),
  (1, 6, 33, 36),
  (1, 6, 33, 37),
  (1, 6, 34, 36),
  (1, 6, 34, 37),
  (1, 6, 35, 36),
  (1, 6, 35, 37),
  (1, 7, 2, 4),
  (1, 7, 2, 6),
  (1, 7, 2, 21),
  (1, 7, 2, 22),
  (1, 7, 2, 23),
  (1, 7, 2, 24),
  (1, 7, 2, 25),
  (1, 7, 2, 26),
  (1, 7, 2, 27),
  (1, 7, 2, 28)
]

def keysAtPart91 : Array (Key) := #[
  (1, 7, 2, 29),
  (1, 7, 2, 30),
  (1, 7, 2, 31),
  (1, 7, 2, 32),
  (1, 7, 2, 33),
  (1, 7, 2, 37),
  (1, 7, 4, 9),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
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
  (1, 7, 4, 34)
]

def keysAtPart92 : Array (Key) := #[
  (1, 7, 4, 35),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 13),
  (1, 7, 6, 14),
  (1, 7, 6, 15),
  (1, 7, 6, 16),
  (1, 7, 6, 17),
  (1, 7, 6, 18),
  (1, 7, 6, 19),
  (1, 7, 6, 20),
  (1, 7, 6, 21),
  (1, 7, 6, 22),
  (1, 7, 6, 32),
  (1, 7, 6, 33),
  (1, 7, 6, 34),
  (1, 7, 6, 35),
  (1, 7, 9, 10)
]

def keysAtPart93 : Array (Key) := #[
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 9, 14),
  (1, 7, 9, 15),
  (1, 7, 9, 16),
  (1, 7, 9, 17),
  (1, 7, 9, 18),
  (1, 7, 9, 19),
  (1, 7, 9, 20),
  (1, 7, 9, 21),
  (1, 7, 9, 22),
  (1, 7, 9, 23),
  (1, 7, 9, 24),
  (1, 7, 9, 25),
  (1, 7, 9, 26),
  (1, 7, 9, 27),
  (1, 7, 9, 28),
  (1, 7, 9, 29),
  (1, 7, 9, 30)
]

def keysAtPart94 : Array (Key) := #[
  (1, 7, 9, 31),
  (1, 7, 9, 32),
  (1, 7, 9, 33),
  (1, 7, 9, 34),
  (1, 7, 9, 35),
  (1, 7, 9, 36),
  (1, 7, 9, 37),
  (1, 7, 10, 17),
  (1, 7, 10, 19),
  (1, 7, 10, 20),
  (1, 7, 10, 21),
  (1, 7, 10, 22),
  (1, 7, 10, 23),
  (1, 7, 10, 24),
  (1, 7, 10, 25),
  (1, 7, 10, 26),
  (1, 7, 10, 27),
  (1, 7, 10, 28),
  (1, 7, 10, 29),
  (1, 7, 10, 30)
]

def keysAtPart95 : Array (Key) := #[
  (1, 7, 10, 31),
  (1, 7, 10, 32),
  (1, 7, 10, 33),
  (1, 7, 10, 34),
  (1, 7, 10, 35),
  (1, 7, 10, 36),
  (1, 7, 10, 37),
  (1, 7, 11, 19),
  (1, 7, 11, 20),
  (1, 7, 11, 21),
  (1, 7, 11, 22),
  (1, 7, 11, 23),
  (1, 7, 11, 24),
  (1, 7, 11, 25),
  (1, 7, 11, 26),
  (1, 7, 11, 27),
  (1, 7, 11, 28),
  (1, 7, 11, 29),
  (1, 7, 11, 30),
  (1, 7, 11, 31)
]

def keysAtPart96 : Array (Key) := #[
  (1, 7, 11, 32),
  (1, 7, 11, 33),
  (1, 7, 11, 37),
  (1, 7, 12, 19),
  (1, 7, 12, 20),
  (1, 7, 12, 21),
  (1, 7, 12, 22),
  (1, 7, 12, 23),
  (1, 7, 12, 24),
  (1, 7, 12, 25),
  (1, 7, 12, 26),
  (1, 7, 12, 27),
  (1, 7, 12, 28),
  (1, 7, 12, 29),
  (1, 7, 12, 30),
  (1, 7, 12, 31),
  (1, 7, 12, 32),
  (1, 7, 12, 33),
  (1, 7, 12, 37),
  (1, 7, 13, 19)
]

def keysAtPart97 : Array (Key) := #[
  (1, 7, 13, 20),
  (1, 7, 13, 21),
  (1, 7, 13, 22),
  (1, 7, 13, 23),
  (1, 7, 13, 24),
  (1, 7, 13, 25),
  (1, 7, 13, 26),
  (1, 7, 13, 27),
  (1, 7, 13, 28),
  (1, 7, 13, 29),
  (1, 7, 13, 30),
  (1, 7, 13, 31),
  (1, 7, 13, 32),
  (1, 7, 13, 33),
  (1, 7, 13, 37),
  (1, 7, 14, 19),
  (1, 7, 14, 20),
  (1, 7, 14, 21),
  (1, 7, 14, 22),
  (1, 7, 14, 23)
]

def keysAtPart98 : Array (Key) := #[
  (1, 7, 14, 24),
  (1, 7, 14, 25),
  (1, 7, 14, 26),
  (1, 7, 14, 27),
  (1, 7, 14, 28),
  (1, 7, 14, 29),
  (1, 7, 14, 30),
  (1, 7, 14, 31),
  (1, 7, 14, 32),
  (1, 7, 14, 33),
  (1, 7, 14, 37),
  (1, 7, 15, 19),
  (1, 7, 15, 20),
  (1, 7, 15, 21),
  (1, 7, 15, 22),
  (1, 7, 15, 23),
  (1, 7, 15, 24),
  (1, 7, 15, 25),
  (1, 7, 15, 26),
  (1, 7, 15, 27)
]

def keysAtPart99 : Array (Key) := #[
  (1, 7, 15, 28),
  (1, 7, 15, 29),
  (1, 7, 15, 30),
  (1, 7, 15, 31),
  (1, 7, 15, 32),
  (1, 7, 15, 33),
  (1, 7, 15, 37),
  (1, 7, 16, 19),
  (1, 7, 16, 20),
  (1, 7, 16, 21),
  (1, 7, 16, 22),
  (1, 7, 16, 23),
  (1, 7, 16, 24),
  (1, 7, 16, 25),
  (1, 7, 16, 26),
  (1, 7, 16, 27),
  (1, 7, 16, 28),
  (1, 7, 16, 29),
  (1, 7, 16, 30),
  (1, 7, 16, 31)
]

def keysAtPart100 : Array (Key) := #[
  (1, 7, 16, 32),
  (1, 7, 16, 33),
  (1, 7, 16, 37),
  (1, 7, 17, 19),
  (1, 7, 17, 20),
  (1, 7, 17, 21),
  (1, 7, 17, 22),
  (1, 7, 17, 23),
  (1, 7, 17, 24),
  (1, 7, 17, 25),
  (1, 7, 17, 26),
  (1, 7, 17, 27),
  (1, 7, 17, 28),
  (1, 7, 17, 29),
  (1, 7, 17, 30),
  (1, 7, 17, 31),
  (1, 7, 17, 32),
  (1, 7, 17, 33),
  (1, 7, 17, 34),
  (1, 7, 17, 35)
]

def keysAtPart101 : Array (Key) := #[
  (1, 7, 17, 36),
  (1, 7, 17, 37),
  (1, 7, 18, 22),
  (1, 7, 18, 23),
  (1, 7, 18, 24),
  (1, 7, 18, 25),
  (1, 7, 18, 26),
  (1, 7, 18, 27),
  (1, 7, 18, 28),
  (1, 7, 18, 29),
  (1, 7, 18, 30),
  (1, 7, 18, 31),
  (1, 7, 18, 32),
  (1, 7, 18, 33),
  (1, 7, 18, 37),
  (1, 7, 19, 22),
  (1, 7, 19, 23),
  (1, 7, 19, 24),
  (1, 7, 19, 25),
  (1, 7, 19, 26)
]

def keysAtPart102 : Array (Key) := #[
  (1, 7, 19, 27),
  (1, 7, 19, 28),
  (1, 7, 19, 29),
  (1, 7, 19, 30),
  (1, 7, 19, 31),
  (1, 7, 19, 32),
  (1, 7, 19, 33),
  (1, 7, 19, 35),
  (1, 7, 19, 37),
  (1, 7, 20, 22),
  (1, 7, 20, 23),
  (1, 7, 20, 24),
  (1, 7, 20, 25),
  (1, 7, 20, 26),
  (1, 7, 20, 27),
  (1, 7, 20, 28),
  (1, 7, 20, 29),
  (1, 7, 20, 30),
  (1, 7, 20, 31),
  (1, 7, 20, 32)
]

def keysAtPart103 : Array (Key) := #[
  (1, 7, 20, 33),
  (1, 7, 20, 35),
  (1, 7, 20, 37),
  (1, 7, 21, 22),
  (1, 7, 21, 23),
  (1, 7, 21, 24),
  (1, 7, 21, 25),
  (1, 7, 21, 26),
  (1, 7, 21, 27),
  (1, 7, 21, 28),
  (1, 7, 21, 29),
  (1, 7, 21, 30),
  (1, 7, 21, 31),
  (1, 7, 21, 32),
  (1, 7, 21, 33),
  (1, 7, 21, 35),
  (1, 7, 21, 37),
  (1, 7, 22, 24),
  (1, 7, 22, 25),
  (1, 7, 22, 26)
]

def keysAtPart104 : Array (Key) := #[
  (1, 7, 22, 27),
  (1, 7, 22, 28),
  (1, 7, 22, 29),
  (1, 7, 22, 30),
  (1, 7, 22, 34),
  (1, 7, 22, 35),
  (1, 7, 22, 37),
  (1, 7, 23, 24),
  (1, 7, 23, 25),
  (1, 7, 23, 26),
  (1, 7, 23, 27),
  (1, 7, 23, 28),
  (1, 7, 23, 29),
  (1, 7, 23, 30),
  (1, 7, 23, 34),
  (1, 7, 23, 35),
  (1, 7, 24, 25),
  (1, 7, 24, 26),
  (1, 7, 24, 27),
  (1, 7, 24, 28)
]

def keysAtPart105 : Array (Key) := #[
  (1, 7, 24, 29),
  (1, 7, 24, 30),
  (1, 7, 24, 31),
  (1, 7, 24, 32),
  (1, 7, 24, 33),
  (1, 7, 24, 34),
  (1, 7, 24, 35),
  (1, 7, 24, 37),
  (1, 7, 25, 26),
  (1, 7, 25, 27),
  (1, 7, 25, 28),
  (1, 7, 25, 29),
  (1, 7, 25, 30),
  (1, 7, 25, 31),
  (1, 7, 25, 32),
  (1, 7, 25, 33),
  (1, 7, 25, 34),
  (1, 7, 25, 35),
  (1, 7, 25, 37),
  (1, 7, 26, 28)
]

def keysAtPart106 : Array (Key) := #[
  (1, 7, 26, 29),
  (1, 7, 26, 30),
  (1, 7, 26, 31),
  (1, 7, 26, 32),
  (1, 7, 26, 33),
  (1, 7, 26, 34),
  (1, 7, 26, 35),
  (1, 7, 26, 37),
  (1, 7, 27, 31),
  (1, 7, 27, 32),
  (1, 7, 27, 33),
  (1, 7, 27, 34),
  (1, 7, 27, 35),
  (1, 7, 28, 31),
  (1, 7, 28, 32),
  (1, 7, 28, 33),
  (1, 7, 28, 34),
  (1, 7, 28, 35),
  (1, 7, 29, 31),
  (1, 7, 29, 32)
]

def keysAtPart107 : Array (Key) := #[
  (1, 7, 29, 33),
  (1, 7, 29, 34),
  (1, 7, 29, 35),
  (1, 7, 30, 31),
  (1, 7, 30, 32),
  (1, 7, 30, 33),
  (1, 7, 30, 34),
  (1, 7, 30, 35),
  (1, 7, 31, 34),
  (1, 7, 31, 35),
  (1, 7, 32, 34),
  (1, 7, 32, 35),
  (1, 7, 32, 37),
  (1, 7, 33, 34),
  (1, 7, 33, 35),
  (1, 7, 33, 37),
  (1, 7, 34, 37),
  (1, 7, 35, 37),
  (1, 8, 0, 1),
  (1, 8, 0, 10)
]

def keysAtPart108 : Array (Key) := #[
  (1, 8, 0, 11),
  (1, 8, 0, 12),
  (1, 8, 0, 13),
  (1, 8, 0, 14),
  (1, 8, 0, 15),
  (1, 8, 0, 16),
  (1, 8, 0, 17),
  (1, 8, 0, 18),
  (1, 8, 0, 19),
  (1, 8, 0, 20),
  (1, 8, 0, 21),
  (1, 8, 0, 22),
  (1, 8, 0, 23),
  (1, 8, 0, 24),
  (1, 8, 0, 25),
  (1, 8, 0, 26),
  (1, 8, 0, 32),
  (1, 8, 0, 33),
  (1, 8, 0, 34),
  (1, 8, 0, 35)
]

def keysAtPart109 : Array (Key) := #[
  (1, 8, 1, 3),
  (1, 8, 1, 5),
  (1, 8, 1, 7),
  (1, 8, 1, 37),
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
  (1, 8, 3, 22),
  (1, 8, 3, 23),
  (1, 8, 3, 24),
  (1, 8, 3, 25)
]

def keysAtPart110 : Array (Key) := #[
  (1, 8, 3, 26),
  (1, 8, 3, 32),
  (1, 8, 3, 33),
  (1, 8, 3, 34),
  (1, 8, 3, 35),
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

def keysAtPart111 : Array (Key) := #[
  (1, 8, 5, 25),
  (1, 8, 5, 26),
  (1, 8, 5, 27),
  (1, 8, 5, 28),
  (1, 8, 5, 29),
  (1, 8, 5, 30),
  (1, 8, 5, 32),
  (1, 8, 5, 33),
  (1, 8, 5, 34),
  (1, 8, 5, 35),
  (1, 8, 7, 10),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 7, 14),
  (1, 8, 7, 15),
  (1, 8, 7, 16),
  (1, 8, 7, 17),
  (1, 8, 7, 18),
  (1, 8, 7, 19)
]

def keysAtPart112 : Array (Key) := #[
  (1, 8, 7, 20),
  (1, 8, 7, 21),
  (1, 8, 7, 22),
  (1, 8, 7, 23),
  (1, 8, 7, 24),
  (1, 8, 7, 25),
  (1, 8, 7, 26),
  (1, 8, 7, 27),
  (1, 8, 7, 28),
  (1, 8, 7, 29),
  (1, 8, 7, 30),
  (1, 8, 7, 32),
  (1, 8, 7, 33),
  (1, 8, 7, 34),
  (1, 8, 7, 35),
  (1, 8, 10, 11),
  (1, 8, 10, 12),
  (1, 8, 10, 13),
  (1, 8, 10, 14),
  (1, 8, 10, 15)
]

def keysAtPart113 : Array (Key) := #[
  (1, 8, 10, 16),
  (1, 8, 10, 18),
  (1, 8, 10, 19),
  (1, 8, 10, 20),
  (1, 8, 10, 21),
  (1, 8, 10, 34),
  (1, 8, 10, 35),
  (1, 8, 10, 36),
  (1, 8, 10, 37),
  (1, 8, 11, 12),
  (1, 8, 11, 13),
  (1, 8, 11, 14),
  (1, 8, 11, 15),
  (1, 8, 11, 17),
  (1, 8, 11, 18),
  (1, 8, 11, 19),
  (1, 8, 11, 20),
  (1, 8, 11, 21),
  (1, 8, 11, 34),
  (1, 8, 11, 35)
]

def keysAtPart114 : Array (Key) := #[
  (1, 8, 11, 36),
  (1, 8, 12, 18),
  (1, 8, 12, 19),
  (1, 8, 12, 20),
  (1, 8, 12, 21),
  (1, 8, 12, 36),
  (1, 8, 12, 37),
  (1, 8, 13, 18),
  (1, 8, 13, 19),
  (1, 8, 13, 20),
  (1, 8, 13, 21),
  (1, 8, 13, 36),
  (1, 8, 13, 37),
  (1, 8, 14, 18),
  (1, 8, 14, 19),
  (1, 8, 14, 20),
  (1, 8, 14, 21),
  (1, 8, 14, 36),
  (1, 8, 14, 37),
  (1, 8, 15, 18)
]

def keysAtPart115 : Array (Key) := #[
  (1, 8, 15, 19),
  (1, 8, 15, 20),
  (1, 8, 15, 21),
  (1, 8, 15, 36),
  (1, 8, 15, 37),
  (1, 8, 16, 18),
  (1, 8, 16, 19),
  (1, 8, 16, 20),
  (1, 8, 16, 21),
  (1, 8, 16, 36),
  (1, 8, 16, 37),
  (1, 8, 17, 37),
  (1, 8, 18, 34),
  (1, 8, 18, 37),
  (1, 8, 19, 34),
  (1, 8, 19, 37),
  (1, 8, 20, 34),
  (1, 8, 20, 37),
  (1, 8, 21, 34),
  (1, 8, 21, 37)
]

def keysAtPart116 : Array (Key) := #[
  (1, 8, 22, 37),
  (1, 8, 23, 37),
  (1, 8, 24, 37),
  (1, 8, 25, 37),
  (1, 8, 26, 37),
  (1, 8, 27, 37),
  (1, 8, 28, 37),
  (1, 8, 29, 37),
  (1, 8, 30, 37),
  (1, 8, 34, 36),
  (1, 8, 34, 37),
  (1, 8, 35, 37),
  (1, 9, 2, 4),
  (1, 9, 2, 6),
  (1, 9, 2, 8),
  (1, 9, 2, 15),
  (1, 9, 2, 16),
  (1, 9, 2, 17),
  (1, 9, 2, 21),
  (1, 9, 2, 22)
]

def keysAtPart117 : Array (Key) := #[
  (1, 9, 2, 23),
  (1, 9, 2, 24),
  (1, 9, 2, 25),
  (1, 9, 2, 26),
  (1, 9, 2, 27),
  (1, 9, 2, 28),
  (1, 9, 2, 29),
  (1, 9, 2, 30),
  (1, 9, 2, 31),
  (1, 9, 2, 32),
  (1, 9, 2, 33),
  (1, 9, 2, 36),
  (1, 9, 2, 37),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 4, 15),
  (1, 9, 4, 16),
  (1, 9, 4, 18)
]

def keysAtPart118 : Array (Key) := #[
  (1, 9, 4, 19),
  (1, 9, 4, 20),
  (1, 9, 4, 21),
  (1, 9, 4, 34),
  (1, 9, 4, 35),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 6, 15),
  (1, 9, 6, 16),
  (1, 9, 6, 18),
  (1, 9, 6, 19),
  (1, 9, 6, 20),
  (1, 9, 6, 21),
  (1, 9, 6, 34),
  (1, 9, 6, 35),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13)
]

def keysAtPart119 : Array (Key) := #[
  (1, 9, 8, 14),
  (1, 9, 8, 15),
  (1, 9, 8, 16),
  (1, 9, 8, 18),
  (1, 9, 8, 19),
  (1, 9, 8, 20),
  (1, 9, 8, 21),
  (1, 9, 8, 34),
  (1, 9, 8, 35),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 11, 15),
  (1, 9, 11, 16),
  (1, 9, 11, 17),
  (1, 9, 11, 18),
  (1, 9, 11, 19),
  (1, 9, 11, 20),
  (1, 9, 11, 21),
  (1, 9, 11, 22)
]

def keysAtPart120 : Array (Key) := #[
  (1, 9, 11, 23),
  (1, 9, 11, 24),
  (1, 9, 11, 25),
  (1, 9, 11, 26),
  (1, 9, 11, 27),
  (1, 9, 11, 28),
  (1, 9, 11, 29),
  (1, 9, 11, 30),
  (1, 9, 11, 31),
  (1, 9, 11, 32),
  (1, 9, 11, 33),
  (1, 9, 11, 34),
  (1, 9, 11, 35),
  (1, 9, 11, 36),
  (1, 9, 11, 37),
  (1, 9, 12, 17),
  (1, 9, 12, 18),
  (1, 9, 12, 19),
  (1, 9, 12, 20),
  (1, 9, 12, 21)
]

def keysAtPart121 : Array (Key) := #[
  (1, 9, 12, 22),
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
  (1, 9, 12, 35),
  (1, 9, 12, 36),
  (1, 9, 12, 37),
  (1, 9, 13, 17),
  (1, 9, 13, 18),
  (1, 9, 13, 19),
  (1, 9, 13, 20),
  (1, 9, 13, 21)
]

def keysAtPart122 : Array (Key) := #[
  (1, 9, 13, 22),
  (1, 9, 13, 23),
  (1, 9, 13, 24),
  (1, 9, 13, 25),
  (1, 9, 13, 26),
  (1, 9, 13, 27),
  (1, 9, 13, 28),
  (1, 9, 13, 29),
  (1, 9, 13, 30),
  (1, 9, 13, 31),
  (1, 9, 13, 32),
  (1, 9, 13, 33),
  (1, 9, 13, 35),
  (1, 9, 13, 36),
  (1, 9, 13, 37),
  (1, 9, 14, 17),
  (1, 9, 14, 18),
  (1, 9, 14, 19),
  (1, 9, 14, 20),
  (1, 9, 14, 21)
]

def keysAtPart123 : Array (Key) := #[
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
  (1, 9, 14, 32),
  (1, 9, 14, 33),
  (1, 9, 14, 35),
  (1, 9, 14, 36),
  (1, 9, 14, 37),
  (1, 9, 15, 17),
  (1, 9, 15, 18),
  (1, 9, 15, 19),
  (1, 9, 15, 20),
  (1, 9, 15, 21)
]

def keysAtPart124 : Array (Key) := #[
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
  (1, 9, 15, 32),
  (1, 9, 15, 33),
  (1, 9, 15, 35),
  (1, 9, 15, 36),
  (1, 9, 15, 37),
  (1, 9, 16, 17),
  (1, 9, 16, 18),
  (1, 9, 16, 19),
  (1, 9, 16, 20),
  (1, 9, 16, 21)
]

def keysAtPart125 : Array (Key) := #[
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
  (1, 9, 16, 32),
  (1, 9, 16, 33),
  (1, 9, 16, 35),
  (1, 9, 16, 36),
  (1, 9, 16, 37),
  (1, 9, 17, 21),
  (1, 9, 17, 22),
  (1, 9, 17, 23),
  (1, 9, 17, 24),
  (1, 9, 17, 25)
]

def keysAtPart126 : Array (Key) := #[
  (1, 9, 17, 26),
  (1, 9, 17, 27),
  (1, 9, 17, 28),
  (1, 9, 17, 29),
  (1, 9, 17, 30),
  (1, 9, 17, 31),
  (1, 9, 17, 32),
  (1, 9, 17, 33),
  (1, 9, 17, 34),
  (1, 9, 17, 35),
  (1, 9, 17, 36),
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

def keysAtPart127 : Array (Key) := #[
  (1, 9, 18, 31),
  (1, 9, 18, 32),
  (1, 9, 18, 33),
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
  (1, 9, 19, 32),
  (1, 9, 19, 33),
  (1, 9, 20, 22),
  (1, 9, 20, 23),
  (1, 9, 20, 24),
  (1, 9, 20, 25),
  (1, 9, 20, 26)
]

def keysAtPart128 : Array (Key) := #[
  (1, 9, 20, 27),
  (1, 9, 20, 28),
  (1, 9, 20, 29),
  (1, 9, 20, 30),
  (1, 9, 20, 31),
  (1, 9, 20, 32),
  (1, 9, 20, 33),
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
  (1, 9, 21, 32),
  (1, 9, 21, 33),
  (1, 9, 21, 34)
]

def keysAtPart129 : Array (Key) := #[
  (1, 9, 21, 35),
  (1, 9, 22, 34),
  (1, 9, 22, 35),
  (1, 9, 23, 25),
  (1, 9, 23, 34),
  (1, 9, 23, 35),
  (1, 9, 24, 34),
  (1, 9, 24, 35),
  (1, 9, 25, 31),
  (1, 9, 25, 34),
  (1, 9, 25, 35),
  (1, 9, 26, 34),
  (1, 9, 26, 35),
  (1, 9, 27, 34),
  (1, 9, 27, 35),
  (1, 9, 28, 34),
  (1, 9, 28, 35),
  (1, 9, 29, 34),
  (1, 9, 29, 35),
  (1, 9, 30, 34)
]

def keysAtPart130 : Array (Key) := #[
  (1, 9, 30, 35),
  (1, 9, 31, 34),
  (1, 9, 31, 35),
  (1, 9, 32, 34),
  (1, 9, 32, 35),
  (1, 9, 33, 34),
  (1, 9, 33, 35),
  (1, 9, 34, 36),
  (1, 9, 34, 37),
  (1, 10, 0, 1),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 0, 14),
  (1, 10, 0, 15),
  (1, 10, 0, 16),
  (1, 10, 0, 17),
  (1, 10, 0, 18),
  (1, 10, 0, 19),
  (1, 10, 0, 20),
  (1, 10, 0, 21)
]

def keysAtPart131 : Array (Key) := #[
  (1, 10, 0, 22),
  (1, 10, 0, 23),
  (1, 10, 0, 24),
  (1, 10, 0, 25),
  (1, 10, 0, 26),
  (1, 10, 0, 32),
  (1, 10, 0, 33),
  (1, 10, 0, 34),
  (1, 10, 0, 35),
  (1, 10, 1, 3),
  (1, 10, 1, 5),
  (1, 10, 1, 7),
  (1, 10, 1, 9),
  (1, 10, 1, 13),
  (1, 10, 1, 14),
  (1, 10, 1, 15),
  (1, 10, 1, 16),
  (1, 10, 1, 36),
  (1, 10, 3, 12),
  (1, 10, 3, 13)
]

def keysAtPart132 : Array (Key) := #[
  (1, 10, 3, 14),
  (1, 10, 3, 15),
  (1, 10, 3, 16),
  (1, 10, 3, 17),
  (1, 10, 3, 18),
  (1, 10, 3, 19),
  (1, 10, 3, 20),
  (1, 10, 3, 21),
  (1, 10, 3, 22),
  (1, 10, 3, 23),
  (1, 10, 3, 24),
  (1, 10, 3, 25),
  (1, 10, 3, 26),
  (1, 10, 3, 32),
  (1, 10, 3, 33),
  (1, 10, 3, 34),
  (1, 10, 3, 35),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14)
]

def keysAtPart133 : Array (Key) := #[
  (1, 10, 5, 15),
  (1, 10, 5, 16),
  (1, 10, 5, 17),
  (1, 10, 5, 18),
  (1, 10, 5, 19),
  (1, 10, 5, 20),
  (1, 10, 5, 21),
  (1, 10, 5, 22),
  (1, 10, 5, 23),
  (1, 10, 5, 24),
  (1, 10, 5, 25),
  (1, 10, 5, 26),
  (1, 10, 5, 32),
  (1, 10, 5, 33),
  (1, 10, 5, 34),
  (1, 10, 5, 35),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 15)
]

def keysAtPart134 : Array (Key) := #[
  (1, 10, 7, 16),
  (1, 10, 7, 17),
  (1, 10, 7, 18),
  (1, 10, 7, 19),
  (1, 10, 7, 20),
  (1, 10, 7, 21),
  (1, 10, 7, 22),
  (1, 10, 7, 23),
  (1, 10, 7, 24),
  (1, 10, 7, 25),
  (1, 10, 7, 26),
  (1, 10, 7, 32),
  (1, 10, 7, 33),
  (1, 10, 7, 34),
  (1, 10, 7, 35),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 9, 15),
  (1, 10, 9, 16)
]

def keysAtPart135 : Array (Key) := #[
  (1, 10, 9, 17),
  (1, 10, 9, 18),
  (1, 10, 9, 19),
  (1, 10, 9, 20),
  (1, 10, 9, 21),
  (1, 10, 9, 22),
  (1, 10, 9, 23),
  (1, 10, 9, 24),
  (1, 10, 9, 25),
  (1, 10, 9, 26),
  (1, 10, 9, 32),
  (1, 10, 9, 33),
  (1, 10, 9, 34),
  (1, 10, 9, 35),
  (1, 10, 12, 18),
  (1, 10, 12, 19),
  (1, 10, 12, 20),
  (1, 10, 12, 21),
  (1, 10, 12, 34),
  (1, 10, 12, 35)
]

def keysAtPart136 : Array (Key) := #[
  (1, 10, 12, 36),
  (1, 10, 12, 37),
  (1, 10, 13, 18),
  (1, 10, 13, 19),
  (1, 10, 13, 20),
  (1, 10, 13, 21),
  (1, 10, 13, 26),
  (1, 10, 13, 34),
  (1, 10, 13, 35),
  (1, 10, 13, 36),
  (1, 10, 13, 37),
  (1, 10, 14, 18),
  (1, 10, 14, 19),
  (1, 10, 14, 20),
  (1, 10, 14, 21),
  (1, 10, 14, 26),
  (1, 10, 14, 34),
  (1, 10, 14, 35),
  (1, 10, 14, 36),
  (1, 10, 14, 37)
]

def keysAtPart137 : Array (Key) := #[
  (1, 10, 15, 18),
  (1, 10, 15, 19),
  (1, 10, 15, 20),
  (1, 10, 15, 21),
  (1, 10, 15, 26),
  (1, 10, 15, 34),
  (1, 10, 15, 35),
  (1, 10, 15, 36),
  (1, 10, 15, 37),
  (1, 10, 16, 18),
  (1, 10, 16, 19),
  (1, 10, 16, 20),
  (1, 10, 16, 21),
  (1, 10, 16, 26),
  (1, 10, 16, 34),
  (1, 10, 16, 35),
  (1, 10, 16, 36),
  (1, 10, 16, 37),
  (1, 10, 17, 36),
  (1, 10, 18, 36)
]

def keysAtPart138 : Array (Key) := #[
  (1, 10, 19, 36),
  (1, 10, 20, 36),
  (1, 10, 21, 36),
  (1, 10, 22, 36),
  (1, 10, 23, 36),
  (1, 10, 24, 36),
  (1, 10, 25, 36),
  (1, 10, 26, 36),
  (1, 10, 32, 36),
  (1, 10, 33, 36),
  (1, 10, 34, 36),
  (1, 10, 35, 36),
  (1, 11, 2, 4),
  (1, 11, 2, 6),
  (1, 11, 2, 8),
  (1, 11, 2, 10),
  (1, 11, 2, 13),
  (1, 11, 2, 14),
  (1, 11, 2, 15),
  (1, 11, 2, 16)
]

def keysAtPart139 : Array (Key) := #[
  (1, 11, 2, 17),
  (1, 11, 2, 18),
  (1, 11, 2, 19),
  (1, 11, 2, 20),
  (1, 11, 2, 21),
  (1, 11, 2, 22),
  (1, 11, 2, 23),
  (1, 11, 2, 24),
  (1, 11, 2, 25),
  (1, 11, 2, 26),
  (1, 11, 2, 27),
  (1, 11, 2, 28),
  (1, 11, 2, 29),
  (1, 11, 2, 30),
  (1, 11, 2, 31),
  (1, 11, 2, 32),
  (1, 11, 2, 33),
  (1, 11, 2, 35),
  (1, 11, 4, 34),
  (1, 11, 4, 35)
]

def keysAtPart140 : Array (Key) := #[
  (1, 11, 6, 34),
  (1, 11, 6, 35),
  (1, 11, 8, 34),
  (1, 11, 8, 35),
  (1, 11, 10, 34),
  (1, 11, 10, 35),
  (1, 11, 13, 14),
  (1, 11, 13, 22),
  (1, 11, 13, 23),
  (1, 11, 13, 24),
  (1, 11, 13, 25),
  (1, 11, 13, 26),
  (1, 11, 13, 27),
  (1, 11, 13, 28),
  (1, 11, 13, 29),
  (1, 11, 13, 30),
  (1, 11, 13, 31),
  (1, 11, 13, 32),
  (1, 11, 13, 33),
  (1, 11, 13, 34)
]

def keysAtPart141 : Array (Key) := #[
  (1, 11, 13, 35),
  (1, 11, 13, 36),
  (1, 11, 14, 22),
  (1, 11, 14, 23),
  (1, 11, 14, 24),
  (1, 11, 14, 25),
  (1, 11, 14, 26),
  (1, 11, 14, 27),
  (1, 11, 14, 28),
  (1, 11, 14, 29),
  (1, 11, 14, 30),
  (1, 11, 14, 31),
  (1, 11, 14, 32),
  (1, 11, 14, 33),
  (1, 11, 14, 34),
  (1, 11, 14, 35),
  (1, 11, 14, 36),
  (1, 11, 15, 22),
  (1, 11, 15, 23),
  (1, 11, 15, 24)
]

def keysAtPart142 : Array (Key) := #[
  (1, 11, 15, 25),
  (1, 11, 15, 26),
  (1, 11, 15, 27),
  (1, 11, 15, 28),
  (1, 11, 15, 29),
  (1, 11, 15, 30),
  (1, 11, 15, 31),
  (1, 11, 15, 32),
  (1, 11, 15, 33),
  (1, 11, 15, 34),
  (1, 11, 15, 35),
  (1, 11, 15, 36),
  (1, 11, 16, 22),
  (1, 11, 16, 31),
  (1, 11, 16, 32),
  (1, 11, 16, 33),
  (1, 11, 16, 34),
  (1, 11, 16, 35),
  (1, 11, 16, 36),
  (1, 11, 17, 22)
]

def keysAtPart143 : Array (Key) := #[
  (1, 11, 17, 23),
  (1, 11, 17, 24),
  (1, 11, 17, 25),
  (1, 11, 17, 26),
  (1, 11, 17, 27),
  (1, 11, 17, 28),
  (1, 11, 17, 29),
  (1, 11, 17, 30),
  (1, 11, 17, 31),
  (1, 11, 17, 32),
  (1, 11, 17, 33),
  (1, 11, 17, 34),
  (1, 11, 17, 35),
  (1, 11, 17, 36),
  (1, 11, 18, 22),
  (1, 11, 18, 31),
  (1, 11, 18, 32),
  (1, 11, 18, 33),
  (1, 11, 18, 36),
  (1, 11, 19, 22)
]

def keysAtPart144 : Array (Key) := #[
  (1, 11, 19, 31),
  (1, 11, 19, 36),
  (1, 11, 20, 22),
  (1, 11, 20, 31),
  (1, 11, 20, 36),
  (1, 11, 21, 22),
  (1, 11, 21, 31),
  (1, 11, 21, 36),
  (1, 11, 22, 24),
  (1, 11, 22, 25),
  (1, 11, 22, 26),
  (1, 11, 22, 27),
  (1, 11, 22, 28),
  (1, 11, 22, 29),
  (1, 11, 22, 30),
  (1, 11, 22, 31),
  (1, 11, 22, 32),
  (1, 11, 22, 33),
  (1, 11, 22, 34),
  (1, 11, 22, 35)
]

def keysAtPart145 : Array (Key) := #[
  (1, 11, 22, 36),
  (1, 11, 23, 31),
  (1, 11, 23, 34),
  (1, 11, 23, 35),
  (1, 11, 23, 36),
  (1, 11, 24, 31),
  (1, 11, 24, 34),
  (1, 11, 24, 35),
  (1, 11, 24, 36),
  (1, 11, 25, 31),
  (1, 11, 25, 34),
  (1, 11, 25, 35),
  (1, 11, 25, 36),
  (1, 11, 26, 31),
  (1, 11, 26, 34),
  (1, 11, 26, 35),
  (1, 11, 26, 36),
  (1, 11, 27, 34),
  (1, 11, 27, 35),
  (1, 11, 28, 34)
]

def keysAtPart146 : Array (Key) := #[
  (1, 11, 28, 35),
  (1, 11, 29, 34),
  (1, 11, 29, 35),
  (1, 11, 30, 34),
  (1, 11, 30, 35),
  (1, 11, 31, 32),
  (1, 11, 31, 33),
  (1, 11, 31, 34),
  (1, 11, 31, 35),
  (1, 11, 32, 34),
  (1, 11, 32, 35),
  (1, 11, 32, 36),
  (1, 11, 33, 34),
  (1, 11, 33, 35),
  (1, 11, 33, 36),
  (1, 11, 35, 36),
  (1, 21, 0, 34),
  (1, 21, 0, 35),
  (1, 21, 3, 34),
  (1, 21, 3, 35)
]

def keysAtPart147 : Array (Key) := #[
  (1, 21, 8, 37),
  (1, 21, 9, 37),
  (1, 21, 10, 35),
  (1, 21, 10, 37),
  (1, 21, 11, 35),
  (1, 21, 11, 37),
  (1, 21, 12, 35),
  (1, 21, 12, 37),
  (1, 21, 13, 35),
  (1, 21, 13, 37),
  (1, 21, 14, 35),
  (1, 21, 14, 37),
  (1, 21, 15, 35),
  (1, 21, 15, 37),
  (1, 21, 16, 35),
  (1, 21, 16, 37),
  (1, 21, 17, 35),
  (1, 21, 17, 37),
  (1, 21, 18, 35),
  (1, 21, 22, 32)
]

def keysAtPart148 : Array (Key) := #[
  (1, 21, 22, 33),
  (1, 21, 22, 34),
  (1, 21, 22, 35),
  (1, 21, 22, 36),
  (1, 21, 22, 37),
  (1, 21, 23, 32),
  (1, 21, 23, 33),
  (1, 21, 23, 34),
  (1, 21, 23, 35),
  (1, 21, 23, 36),
  (1, 21, 23, 37),
  (1, 21, 24, 32),
  (1, 21, 24, 33),
  (1, 21, 24, 34),
  (1, 21, 24, 35),
  (1, 21, 24, 36),
  (1, 21, 24, 37),
  (1, 21, 25, 30),
  (1, 21, 25, 31),
  (1, 21, 25, 32)
]

def keysAtPart149 : Array (Key) := #[
  (1, 21, 25, 33),
  (1, 21, 25, 34),
  (1, 21, 25, 35),
  (1, 21, 25, 36),
  (1, 21, 25, 37),
  (1, 21, 26, 30),
  (1, 21, 26, 31),
  (1, 21, 26, 32),
  (1, 21, 26, 33),
  (1, 21, 26, 34),
  (1, 21, 26, 35),
  (1, 21, 26, 36),
  (1, 21, 26, 37),
  (1, 21, 27, 32),
  (1, 21, 27, 33),
  (1, 21, 27, 34),
  (1, 21, 27, 35),
  (1, 21, 27, 36),
  (1, 21, 27, 37),
  (1, 21, 28, 32)
]

def keysAtPart150 : Array (Key) := #[
  (1, 21, 28, 33),
  (1, 21, 28, 34),
  (1, 21, 28, 35),
  (1, 21, 28, 36),
  (1, 21, 28, 37),
  (1, 21, 29, 34),
  (1, 21, 29, 35),
  (1, 21, 29, 37),
  (1, 21, 30, 34),
  (1, 21, 30, 35),
  (1, 21, 30, 37),
  (1, 21, 31, 34),
  (1, 21, 31, 35),
  (1, 21, 31, 37),
  (1, 21, 32, 34),
  (1, 21, 32, 35),
  (1, 21, 32, 37),
  (1, 21, 33, 34),
  (1, 21, 33, 35),
  (1, 21, 33, 37)
]

def keysAtPart151 : Array (Key) := #[
  (1, 21, 34, 35),
  (1, 21, 34, 36),
  (1, 21, 34, 37),
  (1, 21, 35, 36),
  (1, 21, 35, 37),
  (1, 33, 1, 4),
  (1, 33, 3, 4),
  (1, 33, 3, 5),
  (1, 33, 3, 6),
  (1, 33, 3, 7),
  (1, 33, 3, 8),
  (1, 33, 3, 9),
  (1, 33, 3, 10),
  (1, 33, 3, 11),
  (1, 33, 3, 12),
  (1, 33, 3, 13),
  (1, 33, 3, 14),
  (1, 33, 3, 15),
  (1, 33, 3, 16),
  (1, 33, 3, 17)
]

def keysAtPart152 : Array (Key) := #[
  (1, 33, 3, 18),
  (1, 33, 3, 19),
  (1, 33, 3, 20),
  (1, 33, 3, 21),
  (1, 33, 3, 34),
  (1, 33, 3, 35),
  (1, 33, 3, 36),
  (1, 33, 3, 37),
  (1, 33, 4, 5),
  (1, 33, 4, 6),
  (1, 33, 4, 7),
  (1, 33, 4, 8),
  (1, 33, 4, 9),
  (1, 33, 4, 10),
  (1, 33, 4, 11),
  (1, 33, 4, 12),
  (1, 33, 4, 13),
  (1, 33, 4, 14),
  (1, 33, 4, 15),
  (1, 33, 4, 16)
]

def keysAtPart153 : Array (Key) := #[
  (1, 33, 4, 17),
  (1, 33, 4, 18),
  (1, 33, 4, 19),
  (1, 33, 4, 20),
  (1, 33, 4, 21),
  (1, 33, 4, 22),
  (1, 33, 4, 34),
  (1, 33, 4, 35),
  (1, 33, 4, 36),
  (1, 33, 4, 37),
  (1, 33, 5, 18),
  (1, 33, 5, 19),
  (1, 33, 5, 20),
  (1, 33, 5, 21),
  (1, 33, 5, 36),
  (1, 33, 5, 37),
  (1, 33, 6, 18),
  (1, 33, 6, 19),
  (1, 33, 6, 20),
  (1, 33, 6, 21)
]

def keysAtPart154 : Array (Key) := #[
  (1, 33, 6, 36),
  (1, 33, 6, 37),
  (1, 33, 7, 18),
  (1, 33, 7, 19),
  (1, 33, 7, 20),
  (1, 33, 7, 21),
  (1, 33, 7, 36),
  (1, 33, 7, 37),
  (1, 33, 8, 18),
  (1, 33, 8, 19),
  (1, 33, 8, 20),
  (1, 33, 8, 21),
  (1, 33, 8, 36),
  (1, 33, 8, 37),
  (1, 33, 9, 18),
  (1, 33, 9, 19),
  (1, 33, 9, 20),
  (1, 33, 9, 21),
  (1, 33, 9, 36),
  (1, 33, 9, 37)
]

def keysAtPart155 : Array (Key) := #[
  (1, 33, 10, 18),
  (1, 33, 10, 19),
  (1, 33, 10, 20),
  (1, 33, 10, 21),
  (1, 33, 10, 36),
  (1, 33, 10, 37),
  (1, 33, 11, 18),
  (1, 33, 11, 19),
  (1, 33, 11, 20),
  (1, 33, 11, 21),
  (1, 33, 11, 36),
  (1, 33, 11, 37),
  (1, 33, 12, 18),
  (1, 33, 12, 19),
  (1, 33, 12, 20),
  (1, 33, 12, 21),
  (1, 33, 12, 36),
  (1, 33, 12, 37),
  (1, 33, 13, 18),
  (1, 33, 13, 19)
]

def keysAtPart156 : Array (Key) := #[
  (1, 33, 13, 20),
  (1, 33, 13, 21),
  (1, 33, 13, 36),
  (1, 33, 13, 37),
  (1, 33, 14, 18),
  (1, 33, 14, 19),
  (1, 33, 14, 20),
  (1, 33, 14, 21),
  (1, 33, 14, 36),
  (1, 33, 14, 37),
  (1, 33, 15, 18),
  (1, 33, 15, 19),
  (1, 33, 15, 20),
  (1, 33, 15, 21),
  (1, 33, 15, 36),
  (1, 33, 15, 37),
  (1, 33, 16, 18),
  (1, 33, 16, 19),
  (1, 33, 16, 20),
  (1, 33, 16, 21)
]

def keysAtPart157 : Array (Key) := #[
  (1, 33, 16, 36),
  (1, 33, 16, 37),
  (1, 34, 1, 3),
  (1, 34, 1, 4),
  (1, 34, 1, 5),
  (1, 34, 1, 6),
  (1, 34, 1, 7),
  (1, 34, 1, 8),
  (1, 34, 1, 9),
  (1, 34, 1, 10),
  (1, 34, 1, 11),
  (1, 34, 1, 12),
  (1, 34, 1, 13),
  (1, 34, 1, 14),
  (1, 34, 1, 15),
  (1, 34, 1, 16),
  (1, 34, 1, 17),
  (1, 34, 1, 18),
  (1, 34, 1, 19),
  (1, 34, 1, 20)
]

def keysAtPart158 : Array (Key) := #[
  (1, 34, 1, 21),
  (1, 34, 1, 36),
  (1, 34, 3, 5),
  (1, 34, 3, 9),
  (1, 34, 3, 12),
  (1, 34, 3, 13),
  (1, 34, 3, 19),
  (1, 34, 3, 20),
  (1, 34, 3, 21),
  (1, 34, 3, 22),
  (1, 34, 3, 23),
  (1, 34, 3, 24),
  (1, 34, 3, 25),
  (1, 34, 3, 26),
  (1, 34, 3, 27),
  (1, 34, 3, 28),
  (1, 34, 3, 29),
  (1, 34, 3, 30),
  (1, 34, 3, 31),
  (1, 34, 3, 32)
]

def keysAtPart159 : Array (Key) := #[
  (1, 34, 3, 33),
  (1, 34, 3, 36),
  (1, 34, 3, 37),
  (1, 34, 4, 17),
  (1, 34, 4, 18),
  (1, 34, 4, 19),
  (1, 34, 4, 20),
  (1, 34, 4, 21),
  (1, 34, 4, 22),
  (1, 34, 4, 23),
  (1, 34, 4, 24),
  (1, 34, 4, 26),
  (1, 34, 4, 29),
  (1, 34, 4, 31),
  (1, 34, 4, 32),
  (1, 34, 4, 33),
  (1, 34, 4, 36),
  (1, 34, 4, 37),
  (1, 34, 5, 22),
  (1, 34, 5, 23)
]

def keysAtPart160 : Array (Key) := #[
  (1, 34, 5, 24),
  (1, 34, 5, 25),
  (1, 34, 5, 26),
  (1, 34, 5, 27),
  (1, 34, 5, 28),
  (1, 34, 5, 29),
  (1, 34, 5, 30),
  (1, 34, 5, 31),
  (1, 34, 5, 32),
  (1, 34, 5, 33),
  (1, 34, 5, 36),
  (1, 34, 5, 37),
  (1, 34, 6, 22),
  (1, 34, 6, 23),
  (1, 34, 6, 24),
  (1, 34, 6, 26),
  (1, 34, 6, 28),
  (1, 34, 6, 29),
  (1, 34, 6, 30),
  (1, 34, 6, 31)
]

def keysAtPart161 : Array (Key) := #[
  (1, 34, 6, 32),
  (1, 34, 6, 33),
  (1, 34, 6, 36),
  (1, 34, 6, 37),
  (1, 34, 7, 22),
  (1, 34, 7, 23),
  (1, 34, 7, 24),
  (1, 34, 7, 26),
  (1, 34, 7, 28),
  (1, 34, 7, 29),
  (1, 34, 7, 30),
  (1, 34, 7, 31),
  (1, 34, 7, 32),
  (1, 34, 7, 33),
  (1, 34, 7, 36),
  (1, 34, 7, 37),
  (1, 34, 8, 22),
  (1, 34, 8, 23),
  (1, 34, 8, 24),
  (1, 34, 8, 26)
]

def keysAtPart162 : Array (Key) := #[
  (1, 34, 8, 28),
  (1, 34, 8, 29),
  (1, 34, 8, 30),
  (1, 34, 8, 31),
  (1, 34, 8, 32),
  (1, 34, 8, 33),
  (1, 34, 8, 36),
  (1, 34, 8, 37),
  (1, 34, 9, 22),
  (1, 34, 9, 23),
  (1, 34, 9, 24),
  (1, 34, 9, 25),
  (1, 34, 9, 26),
  (1, 34, 9, 27),
  (1, 34, 9, 28),
  (1, 34, 9, 29),
  (1, 34, 9, 30),
  (1, 34, 9, 31),
  (1, 34, 9, 32),
  (1, 34, 9, 33)
]

def keysAtPart163 : Array (Key) := #[
  (1, 34, 9, 36),
  (1, 34, 9, 37),
  (1, 34, 10, 22),
  (1, 34, 10, 23),
  (1, 34, 10, 24),
  (1, 34, 10, 26),
  (1, 34, 10, 28),
  (1, 34, 10, 29),
  (1, 34, 10, 30),
  (1, 34, 10, 31),
  (1, 34, 10, 32),
  (1, 34, 10, 33),
  (1, 34, 10, 36),
  (1, 34, 10, 37),
  (1, 34, 11, 17),
  (1, 34, 11, 18),
  (1, 34, 11, 19),
  (1, 34, 11, 20),
  (1, 34, 11, 21),
  (1, 34, 11, 22)
]

def keysAtPart164 : Array (Key) := #[
  (1, 34, 11, 23),
  (1, 34, 11, 24),
  (1, 34, 11, 26),
  (1, 34, 11, 28),
  (1, 34, 11, 29),
  (1, 34, 11, 31),
  (1, 34, 11, 32),
  (1, 34, 11, 33),
  (1, 34, 11, 36),
  (1, 34, 11, 37),
  (1, 34, 12, 22),
  (1, 34, 12, 23),
  (1, 34, 12, 24),
  (1, 34, 12, 25),
  (1, 34, 12, 26),
  (1, 34, 12, 27),
  (1, 34, 12, 28),
  (1, 34, 12, 29),
  (1, 34, 12, 30),
  (1, 34, 12, 31)
]

def keysAtPart165 : Array (Key) := #[
  (1, 34, 12, 32),
  (1, 34, 12, 33),
  (1, 34, 12, 36),
  (1, 34, 12, 37),
  (1, 34, 13, 22),
  (1, 34, 13, 23),
  (1, 34, 13, 24),
  (1, 34, 13, 25),
  (1, 34, 13, 26),
  (1, 34, 13, 27),
  (1, 34, 13, 28),
  (1, 34, 13, 29),
  (1, 34, 13, 30),
  (1, 34, 13, 31),
  (1, 34, 13, 32),
  (1, 34, 13, 33),
  (1, 34, 13, 36),
  (1, 34, 13, 37),
  (1, 34, 14, 22),
  (1, 34, 14, 23)
]

def keysAtPart166 : Array (Key) := #[
  (1, 34, 14, 26),
  (1, 34, 14, 33),
  (1, 34, 14, 36),
  (1, 34, 14, 37),
  (1, 34, 15, 22),
  (1, 34, 15, 23),
  (1, 34, 15, 26),
  (1, 34, 15, 33),
  (1, 34, 15, 36),
  (1, 34, 15, 37),
  (1, 34, 16, 22),
  (1, 34, 16, 23),
  (1, 34, 16, 26),
  (1, 34, 16, 33),
  (1, 34, 16, 36),
  (1, 34, 16, 37),
  (1, 34, 17, 22),
  (1, 34, 17, 23),
  (1, 34, 17, 25),
  (1, 34, 17, 26)
]

def keysAtPart167 : Array (Key) := #[
  (1, 34, 17, 27),
  (1, 34, 17, 33),
  (1, 34, 17, 36),
  (1, 34, 17, 37),
  (1, 34, 18, 22),
  (1, 34, 18, 23),
  (1, 34, 18, 25),
  (1, 34, 18, 26),
  (1, 34, 18, 27),
  (1, 34, 18, 33),
  (1, 34, 18, 36),
  (1, 34, 18, 37),
  (1, 34, 19, 22),
  (1, 34, 19, 23),
  (1, 34, 19, 25),
  (1, 34, 19, 26),
  (1, 34, 19, 27),
  (1, 34, 19, 33),
  (1, 34, 19, 36),
  (1, 34, 19, 37)
]

def keysAtPart168 : Array (Key) := #[
  (1, 34, 20, 22),
  (1, 34, 20, 23),
  (1, 34, 20, 25),
  (1, 34, 20, 26),
  (1, 34, 20, 27),
  (1, 34, 20, 33),
  (1, 34, 20, 36),
  (1, 34, 20, 37),
  (1, 34, 21, 22),
  (1, 34, 21, 23),
  (1, 34, 21, 25),
  (1, 34, 21, 26),
  (1, 34, 21, 27),
  (1, 34, 21, 33),
  (1, 34, 21, 36),
  (1, 34, 21, 37),
  (1, 34, 22, 36),
  (1, 34, 23, 36),
  (1, 34, 24, 27),
  (1, 34, 24, 36)
]

def keysAtPart169 : Array (Key) := #[
  (1, 34, 25, 27),
  (1, 34, 25, 28),
  (1, 34, 25, 29),
  (1, 34, 25, 30),
  (1, 34, 25, 31),
  (1, 34, 25, 32),
  (1, 34, 25, 36),
  (1, 34, 26, 36),
  (1, 34, 27, 29),
  (1, 34, 27, 31),
  (1, 34, 27, 32),
  (1, 34, 27, 36),
  (1, 34, 28, 36),
  (1, 34, 29, 36),
  (1, 34, 30, 36),
  (1, 34, 31, 36),
  (1, 34, 32, 36),
  (1, 34, 33, 36),
  (1, 34, 36, 37),
  (1, 35, 0, 2)
]

def keysAtPart170 : Array (Key) := #[
  (1, 35, 0, 3),
  (1, 35, 0, 4),
  (1, 35, 0, 5),
  (1, 35, 0, 6),
  (1, 35, 0, 7),
  (1, 35, 0, 17),
  (1, 35, 0, 19),
  (1, 35, 0, 20),
  (1, 35, 0, 21),
  (1, 35, 0, 22),
  (1, 35, 0, 23),
  (1, 35, 0, 24),
  (1, 35, 0, 25),
  (1, 35, 0, 26),
  (1, 35, 0, 27),
  (1, 35, 0, 28),
  (1, 35, 0, 29),
  (1, 35, 0, 30),
  (1, 35, 0, 31),
  (1, 35, 0, 32)
]

def keysAtPart171 : Array (Key) := #[
  (1, 35, 0, 33),
  (1, 35, 0, 34),
  (1, 35, 2, 3),
  (1, 35, 2, 22),
  (1, 35, 2, 23),
  (1, 35, 2, 37),
  (1, 35, 3, 22),
  (1, 35, 3, 23),
  (1, 35, 3, 24),
  (1, 35, 3, 25),
  (1, 35, 3, 26),
  (1, 35, 3, 27),
  (1, 35, 3, 28),
  (1, 35, 3, 29),
  (1, 35, 3, 30),
  (1, 35, 3, 31),
  (1, 35, 3, 32),
  (1, 35, 3, 33),
  (1, 35, 3, 34),
  (1, 35, 3, 37)
]

def keysAtPart172 : Array (Key) := #[
  (1, 35, 4, 22),
  (1, 35, 4, 23),
  (1, 35, 4, 24),
  (1, 35, 4, 25),
  (1, 35, 4, 26),
  (1, 35, 4, 27),
  (1, 35, 4, 28),
  (1, 35, 4, 29),
  (1, 35, 4, 30),
  (1, 35, 4, 31),
  (1, 35, 4, 32),
  (1, 35, 4, 33),
  (1, 35, 4, 34),
  (1, 35, 4, 37),
  (1, 35, 5, 22),
  (1, 35, 5, 23),
  (1, 35, 5, 24),
  (1, 35, 5, 25),
  (1, 35, 5, 26),
  (1, 35, 5, 27)
]

def keysAtPart173 : Array (Key) := #[
  (1, 35, 5, 28),
  (1, 35, 5, 29),
  (1, 35, 5, 30),
  (1, 35, 5, 31),
  (1, 35, 5, 32),
  (1, 35, 5, 33),
  (1, 35, 5, 34),
  (1, 35, 5, 37),
  (1, 35, 6, 22),
  (1, 35, 6, 23),
  (1, 35, 6, 24),
  (1, 35, 6, 25),
  (1, 35, 6, 26),
  (1, 35, 6, 27),
  (1, 35, 6, 28),
  (1, 35, 6, 29),
  (1, 35, 6, 30),
  (1, 35, 6, 31),
  (1, 35, 6, 32),
  (1, 35, 6, 33)
]

def keysAtPart174 : Array (Key) := #[
  (1, 35, 6, 34),
  (1, 35, 6, 37),
  (1, 35, 7, 22),
  (1, 35, 7, 23),
  (1, 35, 7, 24),
  (1, 35, 7, 25),
  (1, 35, 7, 26),
  (1, 35, 7, 27),
  (1, 35, 7, 28),
  (1, 35, 7, 29),
  (1, 35, 7, 30),
  (1, 35, 7, 31),
  (1, 35, 7, 32),
  (1, 35, 7, 33),
  (1, 35, 7, 34),
  (1, 35, 7, 37),
  (1, 35, 10, 37),
  (1, 35, 11, 37),
  (1, 35, 12, 37),
  (1, 35, 13, 37)
]

def keysAtPart175 : Array (Key) := #[
  (1, 35, 14, 37),
  (1, 35, 15, 37),
  (1, 35, 16, 37),
  (1, 35, 17, 37),
  (1, 35, 18, 37),
  (1, 35, 19, 22),
  (1, 35, 19, 23),
  (1, 35, 19, 24),
  (1, 35, 19, 25),
  (1, 35, 19, 26),
  (1, 35, 19, 27),
  (1, 35, 19, 28),
  (1, 35, 19, 29),
  (1, 35, 19, 30),
  (1, 35, 19, 31),
  (1, 35, 19, 32),
  (1, 35, 19, 33),
  (1, 35, 19, 34),
  (1, 35, 19, 37),
  (1, 35, 20, 22)
]

def keysAtPart176 : Array (Key) := #[
  (1, 35, 20, 23),
  (1, 35, 20, 24),
  (1, 35, 20, 25),
  (1, 35, 20, 26),
  (1, 35, 20, 27),
  (1, 35, 20, 28),
  (1, 35, 20, 29),
  (1, 35, 20, 30),
  (1, 35, 20, 31),
  (1, 35, 20, 32),
  (1, 35, 20, 33),
  (1, 35, 20, 34),
  (1, 35, 20, 37),
  (1, 35, 21, 22),
  (1, 35, 21, 23),
  (1, 35, 21, 24),
  (1, 35, 21, 25),
  (1, 35, 21, 26),
  (1, 35, 21, 27),
  (1, 35, 21, 28)
]

def keysAtPart177 : Array (Key) := #[
  (1, 35, 21, 29),
  (1, 35, 21, 30),
  (1, 35, 21, 31),
  (1, 35, 21, 32),
  (1, 35, 21, 33),
  (1, 35, 21, 34),
  (1, 35, 21, 37),
  (1, 35, 22, 24),
  (1, 35, 22, 25),
  (1, 35, 22, 27),
  (1, 35, 22, 30),
  (1, 35, 22, 31),
  (1, 35, 22, 32),
  (1, 35, 22, 33),
  (1, 35, 22, 34),
  (1, 35, 22, 37),
  (1, 35, 23, 24),
  (1, 35, 23, 25),
  (1, 35, 23, 27),
  (1, 35, 23, 30)
]

def keysAtPart178 : Array (Key) := #[
  (1, 35, 23, 31),
  (1, 35, 23, 32),
  (1, 35, 23, 33),
  (1, 35, 23, 34),
  (1, 35, 23, 37),
  (1, 35, 24, 37),
  (1, 35, 25, 37),
  (1, 35, 26, 37),
  (1, 35, 27, 37),
  (1, 35, 28, 37),
  (1, 35, 29, 37),
  (1, 35, 30, 37),
  (1, 35, 31, 37),
  (1, 35, 32, 37),
  (1, 35, 33, 37),
  (1, 35, 34, 37),
  (1, 36, 1, 3),
  (1, 36, 1, 4),
  (1, 36, 1, 5),
  (1, 36, 1, 6)
]

def keysAtPart179 : Array (Key) := #[
  (1, 36, 1, 7),
  (1, 36, 1, 8),
  (1, 36, 1, 9),
  (1, 36, 1, 10),
  (1, 36, 1, 11),
  (1, 36, 1, 13),
  (1, 36, 1, 14),
  (1, 36, 1, 15),
  (1, 36, 1, 16),
  (1, 36, 1, 17),
  (1, 36, 1, 18),
  (1, 36, 1, 19),
  (1, 36, 1, 20),
  (1, 36, 1, 21),
  (1, 36, 1, 22),
  (1, 36, 1, 23),
  (1, 36, 1, 24),
  (1, 36, 1, 25),
  (1, 36, 1, 26),
  (1, 36, 1, 27)
]

def keysAtPart180 : Array (Key) := #[
  (1, 36, 1, 28),
  (1, 36, 1, 29),
  (1, 36, 1, 30),
  (1, 36, 1, 31),
  (1, 36, 1, 32),
  (1, 36, 1, 33),
  (1, 36, 1, 35),
  (1, 36, 2, 4),
  (1, 36, 2, 5),
  (1, 36, 2, 21),
  (1, 36, 2, 23),
  (1, 36, 2, 24),
  (1, 36, 3, 6),
  (1, 36, 3, 7),
  (1, 36, 3, 21),
  (1, 36, 3, 22),
  (1, 36, 3, 23),
  (1, 36, 3, 26),
  (1, 36, 3, 27),
  (1, 36, 3, 28)
]

def keysAtPart181 : Array (Key) := #[
  (1, 36, 3, 29),
  (1, 36, 3, 30),
  (1, 36, 3, 31),
  (1, 36, 3, 32),
  (1, 36, 3, 33),
  (1, 36, 4, 6),
  (1, 36, 4, 7),
  (1, 36, 4, 21),
  (1, 36, 4, 22),
  (1, 36, 4, 23),
  (1, 36, 4, 24),
  (1, 36, 4, 26),
  (1, 36, 4, 27),
  (1, 36, 4, 28),
  (1, 36, 4, 29),
  (1, 36, 4, 30),
  (1, 36, 4, 31),
  (1, 36, 4, 32),
  (1, 36, 4, 33),
  (1, 36, 5, 7)
]

def keysAtPart182 : Array (Key) := #[
  (1, 36, 5, 17),
  (1, 36, 5, 18),
  (1, 36, 5, 19),
  (1, 36, 5, 20),
  (1, 36, 5, 21),
  (1, 36, 5, 22),
  (1, 36, 5, 23),
  (1, 36, 5, 24),
  (1, 36, 5, 26),
  (1, 36, 5, 27),
  (1, 36, 5, 28),
  (1, 36, 5, 29),
  (1, 36, 5, 30),
  (1, 36, 5, 31),
  (1, 36, 5, 32),
  (1, 36, 5, 33),
  (1, 36, 6, 21),
  (1, 36, 6, 22),
  (1, 36, 7, 21),
  (1, 36, 7, 22)
]

def keysAtPart183 : Array (Key) := #[
  (1, 36, 7, 23),
  (1, 36, 7, 24),
  (1, 36, 8, 22),
  (1, 36, 9, 22),
  (1, 36, 17, 22),
  (1, 36, 18, 22),
  (1, 36, 19, 22),
  (1, 36, 19, 24),
  (1, 36, 19, 25),
  (1, 36, 20, 22),
  (1, 36, 20, 24),
  (1, 36, 20, 25),
  (1, 36, 21, 22),
  (1, 36, 21, 24),
  (1, 36, 21, 25),
  (1, 36, 21, 27),
  (1, 36, 21, 28),
  (1, 36, 21, 29),
  (1, 36, 21, 30),
  (1, 36, 21, 31)
]

def keysAtPart184 : Array (Key) := #[
  (1, 36, 21, 32),
  (1, 36, 21, 33),
  (1, 36, 22, 23),
  (1, 36, 22, 24),
  (1, 36, 22, 25),
  (1, 36, 22, 26),
  (1, 36, 22, 27),
  (1, 36, 22, 28),
  (1, 36, 22, 29),
  (1, 36, 22, 30),
  (1, 36, 22, 31),
  (1, 36, 22, 32),
  (1, 36, 22, 33),
  (1, 36, 23, 25),
  (1, 36, 23, 27),
  (1, 36, 23, 28),
  (1, 36, 23, 30),
  (1, 36, 23, 32),
  (1, 36, 24, 27),
  (1, 36, 24, 28)
]

def keysAtPart185 : Array (Key) := #[
  (1, 36, 24, 29),
  (1, 36, 24, 30),
  (1, 36, 24, 31),
  (1, 36, 24, 32),
  (1, 36, 24, 33),
  (1, 36, 25, 27),
  (1, 36, 25, 28),
  (1, 36, 25, 29),
  (1, 36, 25, 30),
  (1, 36, 25, 31),
  (1, 36, 25, 32),
  (1, 36, 25, 33),
  (2, 64558726150, 0, 0),
  (2, 64558726662, 0, 0),
  (2, 64558726918, 0, 0),
  (2, 64558727046, 0, 0),
  (2, 64558727142, 0, 0),
  (2, 64558727158, 0, 0),
  (2, 64558723078, 0, 0),
  (2, 64558727110, 0, 0)
]

def keysAtPart186 : Array (Key) := #[
  (2, 64558725126, 0, 0),
  (2, 1073741817, 0, 0),
  (2, 4294967289, 0, 0),
  (2, 51535675274, 0, 0),
  (2, 51535675322, 0, 0),
  (2, 51535674938, 0, 0),
  (2, 53422850046, 0, 0),
  (2, 51535674930, 0, 0),
  (2, 64546144246, 0, 0),
  (2, 85366669305, 0, 0),
  (2, 68719607797, 0, 0),
  (2, 16911958012, 0, 0),
  (2, 16913530876, 0, 0),
  (2, 1048546, 0, 0),
  (2, 68715544546, 0, 0),
  (2, 64428703742, 0, 0),
  (2, 17196646393, 0, 0),
  (2, 120263278541, 0, 0),
  (2, 51547996150, 0, 0),
  (2, 17184063429, 0, 0)
]

def keysAtPart187 : Array (Key) := #[
  (2, 103083409401, 0, 0),
  (2, 17184063476, 0, 0),
  (2, 51543863302, 0, 0),
  (2, 34112270340, 0, 0),
  (2, 120259215341, 0, 0),
  (2, 51535675282, 0, 0),
  (2, 20971508, 0, 0),
  (2, 34356068125, 0, 0),
  (2, 16192110532, 0, 0),
  (2, 17114857412, 0, 0),
  (2, 120259608565, 0, 0),
  (2, 131069, 0, 0),
  (2, 120259215109, 0, 0),
  (2, 17180000045, 0, 0),
  (2, 68472012742, 0, 0),
  (2, 25773998073, 0, 0),
  (2, 121634564, 0, 0),
  (2, 18723504116, 0, 0),
  (2, 18371182580, 0, 0),
  (2, 51535674962, 0, 0)
]

def keysAtPart188 : Array (Key) := #[
  (2, 524269, 0, 0),
  (2, 120259608365, 0, 0),
  (2, 17180393468, 0, 0),
  (2, 68703223556, 0, 0),
  (2, 51543801852, 0, 0),
  (2, 34363932665, 0, 0),
  (2, 523437, 0, 0),
  (2, 53674508038, 0, 0),
  (2, 68702961414, 0, 0),
  (2, 68673339142, 0, 0),
  (2, 68656561926, 0, 0),
  (2, 51535675218, 0, 0),
  (2, 68715544146, 0, 0),
  (2, 68656562118, 0, 0),
  (2, 51543801762, 0, 0),
  (2, 68719476720, 0, 0),
  (2, 120330387204, 0, 0),
  (2, 120263801860, 0, 0),
  (2, 53674508230, 0, 0),
  (2, 120261181212, 0, 0)
]

def keysAtPart189 : Array (Key) := #[
  (2, 120259215356, 0, 0),
  (2, 120288575484, 0, 0),
  (2, 120377049084, 0, 0),
  (2, 68484595462, 0, 0),
  (2, 17179996845, 0, 0),
  (2, 59089353734, 0, 0),
  (2, 137373941700, 0, 0),
  (2, 120259607725, 0, 0),
  (2, 53687090694, 0, 0),
  (2, 137434759152, 0, 0),
  (2, 17180393389, 0, 0),
  (2, 120263278381, 0, 0),
  (2, 120263276205, 0, 0),
  (2, 17183145901, 0, 0),
  (2, 17179999917, 0, 0),
  (2, 68715542866, 0, 0),
  (2, 51543800838, 0, 0),
  (2, 51539868678, 0, 0),
  (2, 17179998893, 0, 0),
  (2, 68715412486, 0, 0)
]

def keysAtPart190 : Array (Key) := #[
  (2, 103075150854, 0, 0),
  (2, 51539613702, 0, 0),
  (2, 85966460934, 0, 0),
  (2, 129709, 0, 0),
  (2, 17175936338, 0, 0),
  (2, 68719474002, 0, 0),
  (2, 85899866118, 0, 0),
  (2, 98784260102, 0, 0),
  (2, 68715286534, 0, 0),
  (2, 98784251910, 0, 0),
  (2, 17175934290, 0, 0),
  (2, 68706889734, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 1900 then (if i < 940 then (if i < 460 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))))) else (if i < 340 then (if i < 280 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0))) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)))) else (if i < 400 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)))))) else (if i < 700 then (if i < 580 then (if i < 520 then (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0))) else (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0)))) else (if i < 640 then (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else keysAtPart31[i-620]?.getD (3,0,0,0))) else (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else keysAtPart34[i-680]?.getD (3,0,0,0))))) else (if i < 820 then (if i < 760 then (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else (if i < 740 then keysAtPart36[i-720]?.getD (3,0,0,0) else keysAtPart37[i-740]?.getD (3,0,0,0))) else (if i < 780 then keysAtPart38[i-760]?.getD (3,0,0,0) else (if i < 800 then keysAtPart39[i-780]?.getD (3,0,0,0) else keysAtPart40[i-800]?.getD (3,0,0,0)))) else (if i < 880 then (if i < 840 then keysAtPart41[i-820]?.getD (3,0,0,0) else (if i < 860 then keysAtPart42[i-840]?.getD (3,0,0,0) else keysAtPart43[i-860]?.getD (3,0,0,0))) else (if i < 900 then keysAtPart44[i-880]?.getD (3,0,0,0) else (if i < 920 then keysAtPart45[i-900]?.getD (3,0,0,0) else keysAtPart46[i-920]?.getD (3,0,0,0))))))) else (if i < 1420 then (if i < 1180 then (if i < 1060 then (if i < 1000 then (if i < 960 then keysAtPart47[i-940]?.getD (3,0,0,0) else (if i < 980 then keysAtPart48[i-960]?.getD (3,0,0,0) else keysAtPart49[i-980]?.getD (3,0,0,0))) else (if i < 1020 then keysAtPart50[i-1000]?.getD (3,0,0,0) else (if i < 1040 then keysAtPart51[i-1020]?.getD (3,0,0,0) else keysAtPart52[i-1040]?.getD (3,0,0,0)))) else (if i < 1120 then (if i < 1080 then keysAtPart53[i-1060]?.getD (3,0,0,0) else (if i < 1100 then keysAtPart54[i-1080]?.getD (3,0,0,0) else keysAtPart55[i-1100]?.getD (3,0,0,0))) else (if i < 1140 then keysAtPart56[i-1120]?.getD (3,0,0,0) else (if i < 1160 then keysAtPart57[i-1140]?.getD (3,0,0,0) else keysAtPart58[i-1160]?.getD (3,0,0,0))))) else (if i < 1300 then (if i < 1240 then (if i < 1200 then keysAtPart59[i-1180]?.getD (3,0,0,0) else (if i < 1220 then keysAtPart60[i-1200]?.getD (3,0,0,0) else keysAtPart61[i-1220]?.getD (3,0,0,0))) else (if i < 1260 then keysAtPart62[i-1240]?.getD (3,0,0,0) else (if i < 1280 then keysAtPart63[i-1260]?.getD (3,0,0,0) else keysAtPart64[i-1280]?.getD (3,0,0,0)))) else (if i < 1360 then (if i < 1320 then keysAtPart65[i-1300]?.getD (3,0,0,0) else (if i < 1340 then keysAtPart66[i-1320]?.getD (3,0,0,0) else keysAtPart67[i-1340]?.getD (3,0,0,0))) else (if i < 1380 then keysAtPart68[i-1360]?.getD (3,0,0,0) else (if i < 1400 then keysAtPart69[i-1380]?.getD (3,0,0,0) else keysAtPart70[i-1400]?.getD (3,0,0,0)))))) else (if i < 1660 then (if i < 1540 then (if i < 1480 then (if i < 1440 then keysAtPart71[i-1420]?.getD (3,0,0,0) else (if i < 1460 then keysAtPart72[i-1440]?.getD (3,0,0,0) else keysAtPart73[i-1460]?.getD (3,0,0,0))) else (if i < 1500 then keysAtPart74[i-1480]?.getD (3,0,0,0) else (if i < 1520 then keysAtPart75[i-1500]?.getD (3,0,0,0) else keysAtPart76[i-1520]?.getD (3,0,0,0)))) else (if i < 1600 then (if i < 1560 then keysAtPart77[i-1540]?.getD (3,0,0,0) else (if i < 1580 then keysAtPart78[i-1560]?.getD (3,0,0,0) else keysAtPart79[i-1580]?.getD (3,0,0,0))) else (if i < 1620 then keysAtPart80[i-1600]?.getD (3,0,0,0) else (if i < 1640 then keysAtPart81[i-1620]?.getD (3,0,0,0) else keysAtPart82[i-1640]?.getD (3,0,0,0))))) else (if i < 1780 then (if i < 1720 then (if i < 1680 then keysAtPart83[i-1660]?.getD (3,0,0,0) else (if i < 1700 then keysAtPart84[i-1680]?.getD (3,0,0,0) else keysAtPart85[i-1700]?.getD (3,0,0,0))) else (if i < 1740 then keysAtPart86[i-1720]?.getD (3,0,0,0) else (if i < 1760 then keysAtPart87[i-1740]?.getD (3,0,0,0) else keysAtPart88[i-1760]?.getD (3,0,0,0)))) else (if i < 1840 then (if i < 1800 then keysAtPart89[i-1780]?.getD (3,0,0,0) else (if i < 1820 then keysAtPart90[i-1800]?.getD (3,0,0,0) else keysAtPart91[i-1820]?.getD (3,0,0,0))) else (if i < 1860 then keysAtPart92[i-1840]?.getD (3,0,0,0) else (if i < 1880 then keysAtPart93[i-1860]?.getD (3,0,0,0) else keysAtPart94[i-1880]?.getD (3,0,0,0)))))))) else (if i < 2860 then (if i < 2380 then (if i < 2140 then (if i < 2020 then (if i < 1960 then (if i < 1920 then keysAtPart95[i-1900]?.getD (3,0,0,0) else (if i < 1940 then keysAtPart96[i-1920]?.getD (3,0,0,0) else keysAtPart97[i-1940]?.getD (3,0,0,0))) else (if i < 1980 then keysAtPart98[i-1960]?.getD (3,0,0,0) else (if i < 2000 then keysAtPart99[i-1980]?.getD (3,0,0,0) else keysAtPart100[i-2000]?.getD (3,0,0,0)))) else (if i < 2080 then (if i < 2040 then keysAtPart101[i-2020]?.getD (3,0,0,0) else (if i < 2060 then keysAtPart102[i-2040]?.getD (3,0,0,0) else keysAtPart103[i-2060]?.getD (3,0,0,0))) else (if i < 2100 then keysAtPart104[i-2080]?.getD (3,0,0,0) else (if i < 2120 then keysAtPart105[i-2100]?.getD (3,0,0,0) else keysAtPart106[i-2120]?.getD (3,0,0,0))))) else (if i < 2260 then (if i < 2200 then (if i < 2160 then keysAtPart107[i-2140]?.getD (3,0,0,0) else (if i < 2180 then keysAtPart108[i-2160]?.getD (3,0,0,0) else keysAtPart109[i-2180]?.getD (3,0,0,0))) else (if i < 2220 then keysAtPart110[i-2200]?.getD (3,0,0,0) else (if i < 2240 then keysAtPart111[i-2220]?.getD (3,0,0,0) else keysAtPart112[i-2240]?.getD (3,0,0,0)))) else (if i < 2320 then (if i < 2280 then keysAtPart113[i-2260]?.getD (3,0,0,0) else (if i < 2300 then keysAtPart114[i-2280]?.getD (3,0,0,0) else keysAtPart115[i-2300]?.getD (3,0,0,0))) else (if i < 2340 then keysAtPart116[i-2320]?.getD (3,0,0,0) else (if i < 2360 then keysAtPart117[i-2340]?.getD (3,0,0,0) else keysAtPart118[i-2360]?.getD (3,0,0,0)))))) else (if i < 2620 then (if i < 2500 then (if i < 2440 then (if i < 2400 then keysAtPart119[i-2380]?.getD (3,0,0,0) else (if i < 2420 then keysAtPart120[i-2400]?.getD (3,0,0,0) else keysAtPart121[i-2420]?.getD (3,0,0,0))) else (if i < 2460 then keysAtPart122[i-2440]?.getD (3,0,0,0) else (if i < 2480 then keysAtPart123[i-2460]?.getD (3,0,0,0) else keysAtPart124[i-2480]?.getD (3,0,0,0)))) else (if i < 2560 then (if i < 2520 then keysAtPart125[i-2500]?.getD (3,0,0,0) else (if i < 2540 then keysAtPart126[i-2520]?.getD (3,0,0,0) else keysAtPart127[i-2540]?.getD (3,0,0,0))) else (if i < 2580 then keysAtPart128[i-2560]?.getD (3,0,0,0) else (if i < 2600 then keysAtPart129[i-2580]?.getD (3,0,0,0) else keysAtPart130[i-2600]?.getD (3,0,0,0))))) else (if i < 2740 then (if i < 2680 then (if i < 2640 then keysAtPart131[i-2620]?.getD (3,0,0,0) else (if i < 2660 then keysAtPart132[i-2640]?.getD (3,0,0,0) else keysAtPart133[i-2660]?.getD (3,0,0,0))) else (if i < 2700 then keysAtPart134[i-2680]?.getD (3,0,0,0) else (if i < 2720 then keysAtPart135[i-2700]?.getD (3,0,0,0) else keysAtPart136[i-2720]?.getD (3,0,0,0)))) else (if i < 2800 then (if i < 2760 then keysAtPart137[i-2740]?.getD (3,0,0,0) else (if i < 2780 then keysAtPart138[i-2760]?.getD (3,0,0,0) else keysAtPart139[i-2780]?.getD (3,0,0,0))) else (if i < 2820 then keysAtPart140[i-2800]?.getD (3,0,0,0) else (if i < 2840 then keysAtPart141[i-2820]?.getD (3,0,0,0) else keysAtPart142[i-2840]?.getD (3,0,0,0))))))) else (if i < 3340 then (if i < 3100 then (if i < 2980 then (if i < 2920 then (if i < 2880 then keysAtPart143[i-2860]?.getD (3,0,0,0) else (if i < 2900 then keysAtPart144[i-2880]?.getD (3,0,0,0) else keysAtPart145[i-2900]?.getD (3,0,0,0))) else (if i < 2940 then keysAtPart146[i-2920]?.getD (3,0,0,0) else (if i < 2960 then keysAtPart147[i-2940]?.getD (3,0,0,0) else keysAtPart148[i-2960]?.getD (3,0,0,0)))) else (if i < 3040 then (if i < 3000 then keysAtPart149[i-2980]?.getD (3,0,0,0) else (if i < 3020 then keysAtPart150[i-3000]?.getD (3,0,0,0) else keysAtPart151[i-3020]?.getD (3,0,0,0))) else (if i < 3060 then keysAtPart152[i-3040]?.getD (3,0,0,0) else (if i < 3080 then keysAtPart153[i-3060]?.getD (3,0,0,0) else keysAtPart154[i-3080]?.getD (3,0,0,0))))) else (if i < 3220 then (if i < 3160 then (if i < 3120 then keysAtPart155[i-3100]?.getD (3,0,0,0) else (if i < 3140 then keysAtPart156[i-3120]?.getD (3,0,0,0) else keysAtPart157[i-3140]?.getD (3,0,0,0))) else (if i < 3180 then keysAtPart158[i-3160]?.getD (3,0,0,0) else (if i < 3200 then keysAtPart159[i-3180]?.getD (3,0,0,0) else keysAtPart160[i-3200]?.getD (3,0,0,0)))) else (if i < 3280 then (if i < 3240 then keysAtPart161[i-3220]?.getD (3,0,0,0) else (if i < 3260 then keysAtPart162[i-3240]?.getD (3,0,0,0) else keysAtPart163[i-3260]?.getD (3,0,0,0))) else (if i < 3300 then keysAtPart164[i-3280]?.getD (3,0,0,0) else (if i < 3320 then keysAtPart165[i-3300]?.getD (3,0,0,0) else keysAtPart166[i-3320]?.getD (3,0,0,0)))))) else (if i < 3580 then (if i < 3460 then (if i < 3400 then (if i < 3360 then keysAtPart167[i-3340]?.getD (3,0,0,0) else (if i < 3380 then keysAtPart168[i-3360]?.getD (3,0,0,0) else keysAtPart169[i-3380]?.getD (3,0,0,0))) else (if i < 3420 then keysAtPart170[i-3400]?.getD (3,0,0,0) else (if i < 3440 then keysAtPart171[i-3420]?.getD (3,0,0,0) else keysAtPart172[i-3440]?.getD (3,0,0,0)))) else (if i < 3520 then (if i < 3480 then keysAtPart173[i-3460]?.getD (3,0,0,0) else (if i < 3500 then keysAtPart174[i-3480]?.getD (3,0,0,0) else keysAtPart175[i-3500]?.getD (3,0,0,0))) else (if i < 3540 then keysAtPart176[i-3520]?.getD (3,0,0,0) else (if i < 3560 then keysAtPart177[i-3540]?.getD (3,0,0,0) else keysAtPart178[i-3560]?.getD (3,0,0,0))))) else (if i < 3700 then (if i < 3640 then (if i < 3600 then keysAtPart179[i-3580]?.getD (3,0,0,0) else (if i < 3620 then keysAtPart180[i-3600]?.getD (3,0,0,0) else keysAtPart181[i-3620]?.getD (3,0,0,0))) else (if i < 3660 then keysAtPart182[i-3640]?.getD (3,0,0,0) else (if i < 3680 then keysAtPart183[i-3660]?.getD (3,0,0,0) else keysAtPart184[i-3680]?.getD (3,0,0,0)))) else (if i < 3760 then (if i < 3720 then keysAtPart185[i-3700]?.getD (3,0,0,0) else (if i < 3740 then keysAtPart186[i-3720]?.getD (3,0,0,0) else keysAtPart187[i-3740]?.getD (3,0,0,0))) else (if i < 3780 then keysAtPart188[i-3760]?.getD (3,0,0,0) else (if i < 3800 then keysAtPart189[i-3780]?.getD (3,0,0,0) else keysAtPart190[i-3800]?.getD (3,0,0,0)))))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(2959, 1641), (2965, 1643), (2971, 1645), (2979, 1647), (2987, 1649), (2993, 1651), (2999, 1653), (3014, 1665), (3015, 1667), (3016, 1671), (3729, 0)],
  [(3812, 1661), (2859, 881), (2860, 883), (2861, 885), (2862, 887), (2863, 889), (2864, 891), (2865, 893), (2866, 895), (2867, 897), (2868, 899), (2869, 901), (2870, 903), (2871, 905), (2872, 907), (3808, 0)],
  [(3812, 1661), (2807, 881), (2809, 885), (2810, 887), (2811, 889), (2812, 891), (2813, 893), (2814, 895), (2815, 897), (2816, 899), (2817, 901), (2818, 903), (2819, 905), (3808, 0)],
  [(2808, 883), (3814, 0)],
  [(3812, 1661), (2837, 881), (2838, 883), (2839, 885), (2840, 887), (2841, 889), (2842, 891), (2843, 893), (2844, 895), (2845, 897), (2846, 899), (2847, 901), (2848, 903), (3808, 0)],
  [(3813, 871), (3815, 863), (3816, 867), (3742, 880), (2852, 869), (2874, 873), (2879, 875), (2882, 877), (2885, 879), (2888, 885), (2889, 887), (2890, 889), (2891, 891), (2892, 893), (2893, 895), (2894, 897), (2895, 899), (2896, 901), (2897, 903), (3811, 0)],
  [(5, 5), (81, 13), (106, 15), (249, 31), (267, 33), (3735, 0)],
  [(0, 5), (101, 15), (244, 31), (262, 33), (3735, 0)],
  [(11, 5), (255, 31), (273, 33), (369, 57), (373, 59), (377, 61), (3726, 0)],
  [(222, 29), (240, 31), (258, 33), (295, 45), (300, 55), (302, 59), (303, 61), (304, 63), (3723, 0)],
  [(3046, 2515), (3068, 2517), (3074, 2519), (3080, 2521), (3086, 2523), (3092, 2525), (3098, 2527), (3104, 2529), (3110, 2531), (3116, 2533), (3122, 2535), (3128, 2537), (3134, 2539), (3140, 2541), (3751, 0)],
  [(3812, 1661), (2985, 1657), (2986, 1659), (2988, 1663), (2989, 1665), (2990, 1667), (2991, 1669), (2992, 1671), (3721, 0)],
  [(3812, 1661), (2977, 1657), (2978, 1659), (2980, 1663), (2981, 1665), (2982, 1667), (2983, 1669), (2984, 1671), (3721, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (3722, 1668), (2963, 1641), (2969, 1643), (2975, 1645), (2997, 1651), (3003, 1653), (3729, 0)],
  [(1, 5), (30, 9), (77, 13), (102, 15), (227, 29), (245, 31), (263, 33), (281, 35), (296, 37), (309, 39), (322, 41), (335, 43), (3735, 0)],
  [(61, 11), (87, 13), (112, 15), (220, 27), (237, 29), (291, 35), (306, 37), (319, 39), (332, 41), (345, 43), (3820, 0)],
  [(3822, 2581), (3037, 2515), (3058, 2517), (3130, 2545), (3131, 2547), (3132, 2549), (3133, 2551), (3135, 2583), (3734, 0)],
  [(3822, 2581), (3828, 2539), (251, 59), (252, 61), (253, 63), (3752, 0)],
  [(3822, 2581), (3828, 2539), (3818, 55), (3819, 45), (3829, 31), (3735, 4), (7, 59), (8, 61), (9, 63), (3752, 0)],
  [(3830, 74), (12, 5), (257, 31), (3735, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(3822, 2581), (3828, 2539), (3818, 55), (3819, 45), (3831, 32), (269, 59), (270, 61), (271, 63), (275, 75), (3752, 0)],
  [(3822, 2581), (3828, 2539), (3832, 28), (226, 45), (231, 55), (233, 59), (234, 61), (235, 63), (239, 75), (3752, 0)],
  [(3822, 2581), (3734, 2514), (3027, 2519), (3028, 2521), (3030, 2525), (3031, 2527), (3032, 2529), (3033, 2531), (3034, 2533), (3035, 2535), (3036, 2537), (3038, 2541), (3044, 2577), (3045, 2579), (3833, 12), (72, 29), (73, 31), (74, 33), (76, 45), (81, 55), (83, 59), (84, 61), (85, 63), (3723, 0)],
  [(3828, 2539), (3047, 2515), (3069, 2517), (3075, 2519), (3081, 2521), (3087, 2523), (3093, 2525), (3099, 2527), (3105, 2529), (3111, 2531), (3117, 2533), (3123, 2535), (3129, 2537), (3141, 2541), (3751, 0)],
  [(3822, 2581), (3835, 2583), (3027, 2515), (3048, 2517), (3070, 2545), (3071, 2547), (3072, 2549), (3073, 2551), (3734, 0)],
  [(3822, 2581), (3835, 2583), (3029, 2515), (3050, 2517), (3082, 2545), (3083, 2547), (3084, 2549), (3085, 2551), (3734, 0)],
  [(3822, 2581), (3835, 2583), (3028, 2515), (3049, 2517), (3076, 2545), (3077, 2547), (3078, 2549), (3079, 2551), (3734, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3838, 2521), (3042, 2515), (3063, 2517), (3090, 2525), (3096, 2527), (3102, 2529), (3108, 2531), (3114, 2533), (3120, 2535), (3126, 2537), (3138, 2541), (3751, 0)],
  [(3822, 2581), (3835, 2583), (3839, 2549), (3035, 2515), (3056, 2517), (3118, 2545), (3119, 2547), (3121, 2551), (3734, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3838, 2521), (3840, 2535), (3041, 2515), (3062, 2517), (3089, 2525), (3095, 2527), (3101, 2529), (3107, 2531), (3113, 2533), (3125, 2537), (3137, 2541), (3751, 0)],
  [(3822, 2581), (3835, 2583), (3839, 2549), (3841, 2547), (3033, 2515), (3054, 2517), (3106, 2545), (3109, 2551), (3734, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3838, 2521), (3840, 2535), (3842, 2531), (3040, 2515), (3061, 2517), (3088, 2525), (3094, 2527), (3100, 2529), (3112, 2533), (3124, 2537), (3136, 2541), (3751, 0)],
  [(3822, 2581), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3838, 2521), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3734, 2550), (3091, 2525), (3097, 2527), (3103, 2529), (3115, 2533), (3127, 2537), (3139, 2541), (3751, 0)],
  [(3822, 2581), (3835, 2583), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (13, 9), (42, 11), (65, 15), (66, 17), (67, 19), (68, 21), (69, 23), (70, 25), (71, 27), (72, 29), (73, 31), (74, 33), (75, 35), (76, 45), (77, 47), (78, 49), (79, 51), (80, 53), (81, 55), (82, 57), (83, 59), (84, 61), (85, 63), (86, 65), (87, 67), (88, 71), (3724, 0)],
  [(3840, 2535), (3842, 2531), (241, 39), (242, 41), (243, 43), (257, 75), (3829, 0)],
  [(3822, 2581), (3835, 2583), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (238, 29), (274, 33), (374, 59), (378, 61), (380, 63), (3724, 0)],
  [(3835, 2583), (3839, 2549), (3841, 2547), (3843, 2545), (96, 15), (259, 39), (260, 41), (261, 43), (3844, 2514), (3834, 2550), (3043, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (3844, 2514), (3030, 2525), (3031, 2527), (3032, 2529), (3034, 2533), (3036, 2537), (3038, 2541), (3043, 2551), (3044, 2577), (3045, 2579), (3821, 37), (3845, 13), (3846, 31), (3847, 69), (3848, 33), (3723, 58), (7, 5), (315, 39), (328, 41), (341, 43), (3735, 0)],
  [(9, 5), (253, 31), (271, 33), (317, 39), (330, 41), (343, 43), (3735, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (3844, 2514), (3030, 2525), (3031, 2527), (3032, 2529), (3034, 2533), (3036, 2537), (3038, 2541), (3043, 2551), (3044, 2577), (3045, 2579), (3821, 37), (3845, 13), (3846, 31), (3847, 69), (3850, 63), (3849, 60), (8, 5), (270, 33), (316, 39), (329, 41), (342, 43), (3735, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(3840, 2535), (3842, 2531), (3844, 2514), (3851, 28), (3030, 2525), (3031, 2527), (3032, 2529), (3034, 2533), (3036, 2537), (3038, 2541), (3044, 2577), (3045, 2579), (72, 13), (222, 37), (223, 39), (224, 41), (225, 43), (238, 69), (3833, 0)],
  [(3852, 54), (5, 5), (81, 13), (231, 29), (249, 31), (267, 33), (300, 37), (313, 39), (326, 41), (339, 43), (366, 69), (3735, 0)],
  [(3822, 2581), (3828, 2539), (3840, 2535), (3842, 2531), (205, 37), (206, 39), (207, 41), (208, 43), (214, 55), (216, 59), (217, 61), (218, 63), (221, 75), (3752, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3838, 2521), (3840, 2535), (3842, 2531), (3843, 2545), (320, 39), (333, 41), (346, 43), (348, 45), (350, 47), (355, 49), (360, 51), (365, 53), (367, 55), (371, 57), (375, 59), (379, 61), (381, 63), (383, 65), (385, 67), (386, 75), (3844, 2514), (3030, 2525), (3031, 2527), (3032, 2529), (3034, 2533), (3036, 2537), (3038, 2541), (3039, 2543), (3044, 2577), (3045, 2579), (3750, 0)],
  [(3822, 2581), (3828, 2539), (3840, 2535), (3842, 2531), (180, 59), (181, 61), (182, 63), (185, 75), (3752, 0)],
  [(126, 17), (144, 19), (162, 21), (198, 25), (375, 71), (3852, 0)],
  [(3822, 2581), (3828, 2539), (3840, 2535), (3842, 2531), (145, 61), (146, 63), (149, 75), (3752, 0)],
  [(3840, 2535), (3842, 2531), (127, 17), (163, 21), (199, 25), (378, 69), (3833, 0)],
  [(128, 17), (164, 21), (200, 25), (235, 29), (380, 69), (3850, 0)],
  [(3822, 2581), (3828, 2539), (3840, 2535), (3842, 2531), (3856, 23), (3858, 19), (3859, 61), (3860, 63), (3752, 0)],
  [(3844, 2514), (3855, 71), (3030, 2525), (3031, 2527), (3032, 2529), (3034, 2533), (3036, 2537), (3038, 2541), (3043, 2551), (3044, 2577), (3045, 2579), (3845, 13), (3856, 23), (3857, 59), (3858, 19), (3861, 74), (131, 17), (167, 21), (203, 25), (3852, 0)],
  [(124, 17), (142, 19), (160, 21), (178, 23), (196, 25), (231, 29), (366, 69), (3818, 0)],
  [(119, 17), (155, 21), (191, 25), (226, 29), (347, 69), (3819, 0)],
  [(3822, 2581), (3835, 2583), (3837, 2523), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (3844, 2514), (3855, 71), (3030, 2525), (3043, 2551), (3044, 2577), (3863, 55), (3845, 13), (3864, 45), (3862, 14), (90, 21), (92, 25), (94, 29), (95, 31), (96, 33), (108, 59), (109, 61), (110, 63), (3725, 0)],
  [(91, 15), (173, 45), (3856, 0)],
  [(3844, 2514), (3855, 71), (3030, 2525), (3031, 2527), (3032, 2529), (3034, 2533), (3036, 2537), (3038, 2541), (3043, 2551), (3044, 2577), (3045, 2579), (3863, 55), (3845, 13), (3866, 23), (3865, 18), (89, 15), (137, 45), (3862, 0)],
  [(3844, 2514), (3867, 26), (3030, 2525), (3031, 2527), (3032, 2529), (3034, 2533), (3036, 2537), (3038, 2541), (3044, 2577), (3045, 2579), (71, 13), (93, 15), (209, 45), (3854, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3838, 2521), (3840, 2535), (3842, 2531), (3843, 2545), (3844, 2514), (3868, 34), (3030, 2525), (3031, 2527), (3032, 2529), (3034, 2533), (3036, 2537), (3038, 2541), (3039, 2543), (3044, 2577), (3045, 2579), (280, 45), (285, 55), (287, 59), (288, 61), (289, 63), (294, 75), (3750, 0)],
  [(10, 5), (111, 15), (129, 17), (147, 19), (165, 21), (183, 23), (201, 25), (219, 27), (236, 29), (254, 31), (272, 33), (290, 35), (372, 59), (376, 61), (382, 69), (3726, 0)],
  [(3844, 2514), (3855, 71), (3043, 2551), (3044, 2577), (3845, 13), (3870, 65), (3869, 46), (120, 17), (138, 19), (156, 21), (174, 23), (192, 25), (210, 27), (349, 69), (3826, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(3855, 71), (3871, 56), (6, 5), (82, 13), (107, 15), (125, 17), (143, 19), (161, 21), (179, 23), (197, 25), (215, 27), (232, 29), (250, 31), (268, 33), (286, 35), (368, 65), (370, 69), (3735, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (3844, 2514), (3855, 71), (3872, 8), (3043, 2551), (3044, 2577), (14, 15), (15, 17), (16, 19), (17, 21), (18, 23), (19, 25), (20, 27), (21, 29), (22, 31), (23, 33), (24, 35), (29, 45), (30, 47), (34, 55), (35, 57), (36, 59), (37, 61), (38, 63), (39, 65), (3723, 0)],
  [(3855, 71), (3873, 66), (40, 9), (130, 17), (148, 19), (166, 21), (184, 23), (202, 25), (384, 69), (3827, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3838, 2521), (3840, 2535), (3842, 2531), (45, 35), (46, 37), (47, 39), (48, 41), (49, 43), (50, 45), (51, 47), (52, 49), (53, 51), (54, 53), (55, 55), (56, 57), (57, 59), (58, 61), (59, 63), (60, 65), (61, 67), (62, 69), (63, 71), (64, 75), (3844, 2514), (3030, 2525), (3031, 2527), (3032, 2529), (3034, 2533), (3036, 2537), (3038, 2541), (3730, 0)],
  [(28, 9), (49, 11), (100, 15), (118, 17), (136, 19), (154, 21), (172, 23), (190, 25), (208, 27), (225, 29), (279, 35), (334, 45), (335, 47), (336, 49), (337, 51), (338, 53), (339, 55), (340, 57), (342, 61), (343, 63), (344, 65), (345, 67), (346, 71), (3849, 0)],
  [(47, 11), (98, 15), (308, 45), (309, 47), (320, 71), (3853, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (3844, 2514), (3855, 71), (3875, 11), (3876, 43), (3877, 39), (3043, 2551), (3044, 2577), (3853, 44), (3821, 37), (321, 41), (3865, 0)],
  [(349, 69), (3826, 0)],
  [(45, 11), (276, 37), (277, 39), (278, 41), (279, 43), (282, 49), (283, 51), (284, 53), (3874, 0)],
  [(27, 9), (99, 15), (117, 17), (135, 19), (153, 21), (171, 23), (189, 25), (207, 27), (278, 35), (322, 47), (323, 49), (324, 51), (325, 53), (327, 57), (331, 65), (332, 67), (3878, 0)],
  [(25, 9), (97, 15), (205, 27), (276, 35), (301, 57), (3878, 0)],
  [(3875, 11), (3876, 43), (3880, 35), (3881, 41), (3882, 37), (3873, 38), (26, 9), (206, 27), (314, 57), (3877, 0)],
  [(43, 11), (151, 37), (152, 39), (153, 41), (154, 43), (157, 49), (158, 51), (159, 53), (3874, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (3844, 2514), (3855, 71), (3875, 11), (3876, 43), (3880, 35), (3881, 41), (3884, 21), (3043, 2551), (3044, 2577), (3874, 38), (98, 15), (116, 17), (134, 19), (170, 23), (188, 25), (206, 27), (223, 29), (241, 31), (259, 33), (308, 45), (309, 47), (313, 55), (314, 57), (315, 59), (316, 61), (317, 63), (318, 65), (319, 67), (3723, 0)],
  [(2, 5), (31, 9), (52, 11), (78, 13), (103, 15), (121, 17), (139, 19), (157, 21), (175, 23), (193, 25), (211, 27), (228, 29), (246, 31), (264, 33), (282, 35), (297, 37), (310, 39), (323, 41), (336, 43), (351, 57), (352, 59), (353, 61), (354, 69), (355, 71), (3726, 0)],
  [(3840, 2535), (3842, 2531), (3886, 49), (3863, 55), (3879, 47), (3871, 2516), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3064, 2551), (3066, 2577), (3067, 2579), (3845, 13), (3833, 68), (3864, 45), (256, 31), (3847, 0)],
  [(3822, 2581), (3835, 2583), (3837, 2523), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (3886, 49), (3863, 55), (3879, 47), (3887, 14), (3871, 2516), (94, 29), (95, 31), (96, 33), (101, 45), (108, 59), (109, 61), (110, 63), (3051, 2525), (3064, 2551), (3066, 2577), (3725, 0)],
  [(3822, 2581), (3828, 2539), (3840, 2535), (3842, 2531), (3886, 49), (88, 13), (113, 15), (348, 45), (350, 47), (367, 55), (375, 59), (379, 61), (381, 63), (386, 75), (3855, 2516), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3066, 2577), (3067, 2579), (3752, 0)],
  [(3886, 49), (93, 15), (209, 45), (210, 47), (3854, 0)],
  [(3886, 49), (3889, 71), (3871, 2516), (3888, 26), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3066, 2577), (3067, 2579), (71, 13), (3890, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(3822, 2581), (3835, 2583), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (3886, 49), (3891, 42), (3885, 2516), (100, 15), (208, 27), (225, 29), (243, 31), (261, 33), (334, 45), (335, 47), (339, 55), (341, 59), (342, 61), (343, 63), (346, 71), (3064, 2551), (3066, 2577), (3724, 0)],
  [(3828, 2539), (3837, 2523), (3838, 2521), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3886, 49), (280, 45), (281, 47), (285, 55), (287, 59), (288, 61), (289, 63), (292, 71), (293, 73), (294, 75), (3739, 0)],
  [(3822, 2581), (3835, 2583), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (3886, 49), (3885, 2516), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3066, 2577), (3067, 2579), (3845, 13), (3893, 35), (3890, 27), (3892, 40), (99, 15), (224, 29), (242, 31), (260, 33), (321, 45), (322, 47), (326, 55), (328, 59), (329, 61), (330, 63), (333, 71), (3724, 0)],
  [(6, 5), (82, 13), (107, 15), (215, 27), (232, 29), (250, 31), (268, 33), (286, 35), (301, 37), (314, 39), (327, 41), (340, 43), (370, 69), (371, 71), (3735, 0)],
  [(3822, 2581), (3835, 2583), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (3886, 49), (98, 15), (116, 17), (223, 29), (241, 31), (259, 33), (313, 55), (315, 59), (316, 61), (317, 63), (3724, 0)],
  [(3822, 2581), (3835, 2583), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (3886, 49), (3895, 57), (3883, 2516), (3051, 2525), (3064, 2551), (3066, 2577), (3896, 39), (3894, 36), (97, 15), (222, 29), (240, 31), (258, 33), (300, 55), (302, 59), (303, 61), (304, 63), (3724, 0)],
  [(41, 9), (63, 11), (292, 35), (307, 37), (320, 39), (333, 41), (346, 43), (360, 51), (365, 53), (371, 57), (383, 65), (385, 67), (3889, 0)],
  [(3898, 71), (25, 9), (46, 11), (115, 17), (133, 19), (151, 21), (169, 23), (187, 25), (205, 27), (276, 35), (295, 45), (296, 47), (298, 51), (299, 53), (305, 65), (306, 67), (3897, 0)],
  [(3899, 37), (20, 9), (44, 11), (114, 17), (132, 19), (150, 21), (168, 23), (186, 25), (204, 35), (206, 39), (207, 41), (208, 43), (212, 51), (213, 53), (215, 57), (219, 65), (220, 67), (3891, 0)],
  [(3898, 71), (3899, 37), (3900, 27), (3, 5), (32, 9), (53, 11), (79, 13), (104, 15), (122, 17), (140, 19), (158, 21), (176, 23), (194, 25), (229, 29), (247, 31), (265, 33), (283, 35), (311, 39), (324, 41), (337, 43), (356, 57), (357, 59), (358, 61), (359, 69), (3726, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (656, 159), (667, 161), (678, 163), (690, 165), (699, 167), (711, 169), (716, 171), (723, 173), (732, 175), (737, 177), (742, 179), (747, 181), (752, 183), (757, 185), (762, 187), (767, 189), (774, 191), (781, 193), (794, 195), (801, 197), (807, 199), (3736, 0)],
  [(621, 155), (646, 191), (647, 193), (648, 195), (649, 197), (650, 199), (651, 201), (652, 203), (653, 205), (654, 207), (655, 223), (656, 225), (657, 227), (3731, 0)],
  [(3903, 159), (3732, 200), (662, 161), (673, 163), (809, 209), (810, 211), (3748, 0)],
  [(3903, 159), (3904, 206), (665, 161), (676, 163), (808, 201), (3749, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (2777, 841), (2822, 881), (2823, 883), (2824, 885), (2825, 887), (2826, 889), (2827, 891), (2828, 893), (2829, 895), (2830, 897), (2831, 899), (2832, 901), (2833, 903), (2834, 905), (2835, 907), (3808, 0)],
  [(3822, 2581), (3835, 2583), (3837, 2523), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (840, 239), (841, 247), (842, 249), (843, 251), (844, 253), (845, 255), (846, 257), (847, 259), (848, 261), (849, 263), (850, 273), (851, 275), (852, 277), (853, 279), (854, 281), (855, 283), (856, 285), (857, 287), (858, 289), (859, 291), (860, 293), (861, 295), (862, 299), (3727, 0)],
  [(905, 241), (917, 243), (929, 245), (1071, 265), (1083, 267), (1095, 269), (1107, 271), (1142, 297), (3717, 0)],
  [(3822, 2581), (3835, 2583), (3837, 2523), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (933, 247), (947, 249), (961, 251), (976, 253), (991, 255), (1005, 257), (1019, 259), (1034, 261), (1048, 263), (1103, 283), (1104, 285), (1105, 287), (1106, 289), (1110, 299), (3727, 0)],
  [(902, 241), (914, 243), (926, 245), (1068, 265), (1080, 267), (1092, 269), (1136, 297), (3717, 0)],
  [(3822, 2581), (3835, 2583), (3837, 2523), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (1134, 283), (1138, 287), (1140, 289), (1142, 291), (3727, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(900, 241), (912, 243), (924, 245), (1066, 265), (1078, 267), (1090, 269), (1102, 271), (1130, 297), (3738, 0)],
  [(898, 241), (910, 243), (922, 245), (1064, 265), (1076, 267), (1088, 269), (1100, 271), (1124, 297), (3738, 0)],
  [(3822, 2581), (3828, 2539), (3837, 2523), (3838, 2521), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (872, 239), (1020, 273), (1021, 275), (1022, 277), (1023, 279), (1024, 281), (1025, 283), (1026, 285), (1027, 287), (1028, 289), (1029, 291), (1030, 293), (1031, 295), (1032, 303), (3737, 0)],
  [(2960, 1663), (2961, 1665), (2962, 1667), (2964, 1671), (3825, 0)],
  [(2966, 1663), (2967, 1665), (2968, 1667), (2970, 1671), (3825, 0)],
  [(2994, 1663), (2995, 1665), (2996, 1667), (2998, 1671), (3825, 0)],
  [(3044, 2515), (3066, 2517), (3844, 0)],
  [(3886, 49), (3898, 71), (3899, 37), (3900, 27), (3901, 51), (3875, 11), (3876, 43), (3880, 35), (3881, 41), (3884, 21), (3885, 52), (4, 5), (33, 9), (80, 13), (105, 15), (123, 17), (141, 19), (177, 23), (195, 25), (230, 29), (248, 31), (266, 33), (312, 39), (361, 57), (362, 59), (363, 61), (364, 69), (3726, 0)],
  [(2972, 1663), (2973, 1665), (2974, 1667), (2976, 1671), (3825, 0)],
  [(3000, 1663), (3001, 1665), (3002, 1667), (3004, 1671), (3825, 0)],
  [(3822, 2581), (3828, 2539), (3837, 2523), (3838, 2521), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (1011, 283), (1012, 285), (1013, 287), (1014, 289), (1015, 291), (1018, 303), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (3737, 0)],
  [(3822, 2581), (3828, 2539), (3837, 2523), (3838, 2521), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (1139, 287), (1141, 289), (1143, 291), (1148, 303), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (3737, 0)],
  [(3822, 2581), (3828, 2539), (3835, 2583), (3837, 2523), (3838, 2521), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3922, 257), (3923, 299), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (3737, 302), (3914, 259), (946, 247), (960, 249), (974, 251), (989, 253), (1004, 255), (1047, 261), (3727, 0)],
  [(859, 233), (943, 247), (957, 249), (1015, 257), (1029, 259), (1044, 261), (3908, 0)],
  [(985, 289), (986, 291), (3924, 0)],
  [(971, 251), (1001, 255), (3925, 0)],
  [(855, 233), (884, 239), (901, 241), (913, 243), (925, 245), (939, 247), (953, 249), (967, 251), (982, 253), (997, 255), (1011, 257), (1025, 259), (1040, 261), (1054, 263), (1067, 265), (1079, 267), (1091, 269), (1103, 271), (1115, 273), (1120, 275), (1123, 277), (1126, 279), (1129, 281), (1132, 293), (1133, 295), (1134, 297), (1135, 299), (3717, 0)],
  [(932, 263), (934, 273), (935, 275), (936, 277), (938, 281), (940, 285), (941, 287), (942, 289), (3924, 0)],
  [(870, 239), (990, 263), (992, 273), (993, 275), (994, 277), (995, 279), (996, 281), (997, 283), (998, 285), (999, 287), (1000, 289), (1001, 291), (1002, 293), (1003, 295), (3924, 0)],
  [(892, 239), (1119, 273), (1122, 275), (1125, 277), (1128, 279), (1131, 281), (1135, 283), (1137, 285), (1145, 293), (1147, 295), (3923, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(3931, 299), (857, 233), (903, 241), (915, 243), (927, 245), (1027, 259), (1069, 265), (1081, 267), (1093, 269), (3738, 0)],
  [(3822, 2581), (3835, 2583), (3837, 2523), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3922, 257), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (3925, 291), (3907, 233), (3914, 259), (3909, 271), (3911, 297), (3932, 287), (3727, 288), (904, 241), (916, 243), (928, 245), (1070, 265), (1082, 267), (1094, 269), (3717, 0)],
  [(3931, 299), (3933, 260), (3925, 291), (1042, 287), (1043, 289), (3924, 0)],
  [(3931, 299), (855, 233), (901, 241), (913, 243), (925, 245), (1025, 259), (1040, 261), (1067, 265), (1079, 267), (1091, 269), (1134, 297), (3738, 0)],
  [(3918, 2577), (3919, 2516), (3931, 299), (3922, 257), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (3925, 291), (3907, 233), (3914, 259), (3909, 271), (3935, 283), (3934, 284), (1041, 261), (3910, 0)],
  [(3822, 2581), (3828, 2539), (3837, 2523), (3838, 2521), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (1054, 283), (1055, 285), (1056, 287), (1057, 289), (1058, 291), (1061, 303), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (3737, 0)],
  [(3931, 299), (3922, 257), (3937, 263), (3925, 291), (3929, 247), (3936, 248), (954, 285), (955, 287), (956, 289), (3924, 0)],
  [(975, 263), (983, 285), (984, 287), (3926, 0)],
  [(970, 251), (985, 253), (1000, 255), (3938, 0)],
  [(990, 263), (998, 285), (999, 287), (1000, 289), (1001, 291), (3924, 0)],
  [(3931, 299), (3937, 263), (3939, 253), (3940, 289), (3941, 255), (3927, 291), (3938, 250), (968, 285), (969, 287), (3924, 0)],
  [(3937, 263), (3942, 282), (939, 247), (953, 249), (967, 251), (982, 253), (997, 255), (3936, 0)],
  [(3931, 299), (3943, 280), (854, 233), (938, 247), (952, 249), (966, 251), (981, 253), (996, 255), (1010, 257), (1024, 259), (1039, 261), (1053, 263), (3912, 0)],
  [(3931, 299), (3944, 272), (850, 233), (896, 241), (908, 243), (920, 245), (934, 247), (948, 249), (962, 251), (977, 253), (992, 255), (1006, 257), (1020, 259), (1035, 261), (1049, 263), (1062, 265), (1074, 267), (1086, 269), (1098, 271), (1114, 281), (1118, 297), (3728, 0)],
  [(3931, 299), (852, 233), (881, 239), (936, 247), (950, 249), (964, 251), (979, 253), (994, 255), (1008, 257), (1022, 259), (1037, 261), (1051, 263), (1112, 273), (3913, 0)],
  [(3931, 299), (851, 233), (897, 241), (909, 243), (921, 245), (935, 247), (949, 249), (1021, 259), (1036, 261), (1063, 265), (1075, 267), (1087, 269), (1099, 271), (1121, 297), (3738, 0)],
  [(3931, 299), (860, 233), (906, 241), (918, 243), (930, 245), (1030, 259), (1072, 265), (1084, 267), (1096, 269), (1108, 271), (1144, 297), (3738, 0)],
  [(3946, 277), (863, 239), (895, 263), (896, 273), (897, 275), (899, 279), (900, 281), (901, 283), (902, 285), (903, 287), (904, 289), (905, 291), (906, 293), (907, 295), (3924, 0)],
  [(3931, 299), (3949, 241), (853, 233), (882, 239), (911, 243), (923, 245), (937, 247), (951, 249), (965, 251), (980, 253), (995, 255), (1009, 257), (1023, 259), (1038, 261), (1052, 263), (1065, 265), (1077, 267), (1089, 269), (1101, 271), (1113, 273), (1127, 297), (3738, 0)],
  [(3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3947, 275), (3948, 293), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (3944, 294), (3907, 233), (3914, 259), (919, 243), (931, 245), (1073, 265), (1085, 267), (1097, 269), (1109, 271), (1146, 297), (3738, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(3946, 277), (3950, 279), (873, 239), (1033, 263), (1035, 273), (1036, 275), (1039, 281), (1040, 283), (1041, 285), (1042, 287), (1043, 289), (1044, 291), (1045, 293), (1046, 295), (3924, 0)],
  [(880, 239), (963, 251), (978, 253), (993, 255), (1007, 257), (1050, 263), (1111, 273), (3947, 0)],
  [(3952, 261), (889, 239), (944, 247), (958, 249), (972, 251), (987, 253), (1002, 255), (1016, 257), (1059, 263), (1116, 273), (3948, 0)],
  [(3946, 277), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3945, 294), (945, 247), (959, 249), (973, 251), (988, 253), (1003, 255), (1017, 257), (1060, 263), (1117, 273), (3951, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (3903, 159), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (736, 177), (741, 179), (746, 181), (751, 183), (756, 185), (761, 187), (766, 189), (773, 191), (780, 193), (837, 219), (3755, 0)],
  [(644, 155), (772, 191), (779, 193), (792, 195), (800, 197), (806, 199), (811, 201), (818, 203), (825, 205), (830, 207), (837, 223), (838, 225), (839, 227), (3731, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3838, 2521), (3839, 2549), (3841, 2547), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (1152, 305), (1179, 311), (1203, 317), (1228, 341), (1229, 343), (1230, 345), (1231, 347), (1232, 373), (1233, 377), (1234, 379), (3026, 2515), (3064, 2551), (864, 243), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (3745, 0)],
  [(3958, 321), (1176, 307), (1226, 319), (1240, 323), (1247, 325), (1254, 327), (1261, 329), (1268, 331), (1275, 333), (1282, 335), (1289, 337), (1293, 339), (1304, 349), (1305, 351), (1306, 353), (1307, 355), (1308, 357), (1309, 369), (1310, 371), (1312, 375), (3716, 0)],
  [(3822, 2581), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3838, 2521), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3959, 377), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3745, 378), (1227, 319), (1241, 323), (1248, 325), (1255, 327), (1262, 329), (1269, 331), (1276, 333), (1283, 335), (1290, 337), (1313, 375), (3744, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3838, 2521), (3840, 2535), (3842, 2531), (3843, 2545), (3919, 2516), (3931, 299), (3946, 277), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3960, 342), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (893, 301), (894, 303), (1222, 319), (1236, 323), (1243, 325), (1250, 327), (1257, 329), (1264, 331), (1271, 333), (1278, 335), (1285, 337), (1291, 339), (3760, 0)],
  [(2180, 611), (2184, 629), (2191, 643), (2192, 645), (2193, 647), (2194, 649), (2195, 651), (2196, 653), (2197, 655), (2198, 657), (2199, 659), (2200, 661), (2201, 673), (2202, 675), (2203, 677), (2204, 679), (3713, 0)],
  [(2629, 763), (2638, 785), (2639, 787), (2640, 789), (2641, 791), (2642, 793), (2643, 795), (2644, 797), (2645, 799), (2646, 801), (2647, 803), (2648, 805), (2649, 807), (2650, 809), (2651, 811), (2652, 813), (2653, 825), (2654, 827), (2655, 829), (2656, 831), (3720, 0)],
  [(1652, 459), (1656, 473), (1658, 477), (1665, 491), (1666, 493), (1667, 495), (1668, 497), (1669, 499), (1670, 501), (1671, 503), (1672, 505), (1673, 507), (1674, 509), (1675, 521), (1676, 523), (1677, 525), (1678, 527), (3715, 0)],
  [(3822, 2581), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3964, 463), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (893, 301), (894, 303), (3790, 524), (1783, 495), (1786, 497), (1789, 499), (1806, 529), (1807, 531), (3772, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3842, 2531), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (1666, 463), (1778, 497), (1779, 499), (1780, 525), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3064, 2551), (874, 263), (875, 265), (876, 267), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (3793, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3842, 2531), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3964, 463), (3966, 493), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3064, 2551), (874, 263), (875, 265), (876, 267), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (3965, 490), (1772, 497), (1773, 499), (1774, 525), (3793, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3964, 463), (3967, 476), (3026, 2515), (3051, 2525), (3064, 2551), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (1726, 493), (1727, 495), (1728, 497), (1729, 499), (1730, 525), (1731, 529), (1732, 531), (3759, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (1812, 537), (1870, 551), (1909, 555), (1925, 557), (1941, 559), (1957, 561), (1973, 563), (1989, 565), (3729, 1670), (2940, 1613), (2941, 1615), (2943, 1617), (2945, 1619), (2947, 1621), (2949, 1623), (2951, 1625), (2953, 1627), (2955, 1629), (2957, 1631), (3007, 1655), (3010, 1657), (3013, 1659), (3019, 1663), (3768, 0)],
  [(2332, 689), (2353, 707), (2354, 709), (2355, 711), (2356, 713), (2357, 715), (2358, 717), (3712, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3963, 767), (3964, 463), (3928, 283), (3969, 575), (3026, 2515), (3052, 2527), (3055, 2533), (3057, 2537), (3059, 2541), (865, 245), (867, 249), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (3798, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (1884, 551), (2075, 575), (3026, 2515), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3067, 2579), (865, 245), (866, 247), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3787, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3964, 463), (3928, 283), (3930, 255), (3971, 758), (3026, 2515), (3052, 2527), (3064, 2551), (3067, 2579), (865, 245), (867, 249), (868, 251), (869, 253), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (2414, 707), (2434, 709), (2454, 711), (2474, 713), (2494, 715), (2514, 717), (3804, 0)],
  [(3973, 700), (2334, 689), (2377, 707), (2378, 709), (2379, 711), (2380, 713), (2381, 715), (2382, 717), (3712, 0)],
  [(2343, 689), (2403, 707), (2424, 709), (2444, 711), (2464, 713), (2484, 715), (2504, 717), (3785, 0)],
  [(3973, 700), (3974, 752), (2387, 0)],
  [(2345, 689), (2405, 707), (2426, 709), (2446, 711), (2466, 713), (2486, 715), (2506, 717), (2595, 753), (3712, 0)],
  [(2363, 753), (3970, 0)],
  [(3977, 741), (3978, 693), (3976, 744), (2347, 689), (2407, 707), (2428, 709), (2448, 711), (2468, 713), (2488, 715), (2508, 717), (2599, 753), (3712, 0)],
  [(2341, 689), (2401, 707), (2422, 709), (2442, 711), (2462, 713), (2482, 715), (2502, 717), (2586, 753), (3796, 0)],
  [(2339, 689), (2399, 707), (2420, 709), (2440, 711), (2460, 713), (2480, 715), (2500, 717), (3796, 0)],
  [(3980, 733), (3981, 729), (3979, 730), (2340, 689), (2400, 707), (2421, 709), (2441, 711), (2461, 713), (2481, 715), (2501, 717), (3796, 0)],
  [(3980, 733), (3982, 752), (2581, 729), (2584, 731), (3979, 0)],
  [(2349, 689), (2409, 707), (2430, 709), (2450, 711), (2470, 713), (2490, 715), (2510, 717), (2526, 719), (2541, 721), (2553, 723), (2565, 725), (2577, 727), (2603, 753), (2604, 755), (3796, 0)],
  [(2609, 763), (2610, 785), (2611, 787), (2612, 789), (2613, 791), (2614, 793), (2615, 795), (2616, 797), (2617, 799), (2618, 801), (2619, 803), (2620, 805), (2621, 807), (2622, 809), (2623, 811), (2624, 813), (2625, 825), (2626, 827), (2627, 829), (2628, 831), (3720, 0)],
  [(2181, 611), (2205, 629), (2211, 641), (2212, 643), (2213, 645), (2214, 647), (2215, 649), (2216, 651), (2217, 653), (2218, 655), (2219, 657), (2220, 659), (2221, 661), (2222, 663), (2223, 665), (2224, 667), (2225, 669), (3788, 0)],
  [(2631, 763), (2676, 785), (2677, 787), (2678, 789), (2679, 791), (2680, 793), (2681, 795), (2682, 797), (2683, 799), (2684, 801), (2685, 803), (2686, 805), (2687, 807), (2688, 809), (2689, 811), (2690, 813), (2691, 825), (2692, 827), (2693, 829), (2694, 831), (3720, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3961, 316), (3964, 463), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (864, 243), (865, 245), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (1205, 325), (1212, 339), (1214, 343), (1220, 379), (3753, 394), (3794, 476), (1346, 399), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1371, 449), (1703, 473), (3968, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3838, 2521), (3840, 2535), (3842, 2531), (3918, 2577), (3919, 2516), (3946, 277), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (1215, 317), (1244, 325), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3067, 2579), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3744, 0)],
  [(1174, 305), (1201, 311), (1218, 317), (1295, 341), (1297, 343), (1299, 345), (1302, 347), (1311, 373), (3960, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3838, 2521), (3840, 2535), (3842, 2531), (3918, 2577), (3919, 2516), (3946, 277), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (1245, 325), (1303, 377), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3067, 2579), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3744, 0)]
]

def hintsAtPart9 : Array (List (ℕ × ℕ)) := #[
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3838, 2521), (3840, 2535), (3842, 2531), (3918, 2577), (3919, 2516), (3946, 277), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3991, 347), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3067, 2579), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3961, 340), (1242, 325), (1296, 377), (3744, 0)],
  [(1153, 305), (1180, 311), (1204, 317), (1235, 341), (1236, 343), (1237, 345), (1238, 347), (1239, 373), (3960, 0)],
  [(3990, 375), (3993, 323), (1164, 305), (1191, 311), (1223, 319), (1251, 327), (1258, 329), (1265, 331), (1272, 333), (1279, 335), (1286, 337), (1298, 373), (1300, 377), (3989, 0)],
  [(3993, 323), (3994, 345), (3961, 340), (1221, 319), (1249, 327), (1256, 329), (1263, 331), (1270, 333), (1277, 335), (1284, 337), (3992, 0)],
  [(2344, 689), (2404, 707), (2425, 709), (2445, 711), (2465, 713), (2485, 715), (2505, 717), (2593, 753), (3796, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3984, 749), (3993, 323), (2332, 693), (2333, 697), (2334, 701), (2341, 733), (2344, 739), (2345, 741), (2346, 743), (2351, 757), (2352, 759), (3026, 2515), (3052, 2527), (3055, 2533), (3057, 2537), (3059, 2541), (865, 245), (867, 249), (868, 251), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (3784, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3984, 749), (3993, 323), (3980, 733), (3996, 739), (3997, 689), (3026, 2515), (3052, 2527), (3055, 2533), (3057, 2537), (3059, 2541), (865, 245), (867, 249), (868, 251), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (3970, 693), (3977, 741), (3712, 716), (2370, 697), (2382, 701), (2507, 743), (2513, 757), (2514, 759), (3784, 0)],
  [(2630, 763), (2657, 785), (2658, 787), (2659, 789), (2660, 791), (2661, 793), (2662, 795), (2663, 797), (2664, 799), (2665, 801), (2666, 803), (2667, 805), (2668, 807), (2669, 809), (2670, 811), (2671, 813), (2672, 825), (2673, 827), (2674, 829), (2675, 831), (3720, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (2609, 761), (2630, 771), (2631, 775), (2632, 779), (2633, 787), (2634, 789), (2635, 791), (2636, 793), (3995, 316), (3962, 615), (3928, 283), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (879, 273), (883, 281), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1357, 421), (1358, 423), (1371, 449), (1372, 451), (1373, 453), (3968, 472), (1711, 493), (1712, 495), (1713, 497), (1714, 499), (1716, 527), (1717, 529), (1718, 531), (3983, 0)],
  [(3822, 2581), (3823, 1649), (3824, 1647), (3828, 2539), (3836, 2519), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3915, 1641), (3916, 1643), (3917, 1651), (3918, 2577), (3919, 2516), (3920, 1645), (3921, 1653), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (3995, 316), (3962, 615), (3928, 283), (3985, 761), (3987, 775), (3999, 771), (4000, 763), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (3729, 1670), (864, 243), (879, 273), (883, 281), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (2945, 1619), (2947, 1621), (3791, 394), (3801, 830), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1357, 421), (1358, 423), (1371, 449), (1372, 451), (1373, 453), (2713, 779), (2728, 787), (2737, 789), (2746, 791), (2755, 793), (3968, 472), (1711, 493), (1712, 495), (1713, 497), (1714, 499), (1716, 527), (1717, 529), (1718, 531), (3983, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3963, 767), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (3964, 463), (3962, 615), (3980, 733), (3996, 739), (3995, 316), (3928, 283), (3985, 761), (3987, 775), (3999, 771), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (866, 247), (867, 249), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (893, 301), (894, 303), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1357, 421), (1358, 423), (1371, 449), (1372, 451), (1373, 453), (3968, 472), (1703, 477), (1710, 491), (1711, 493), (1716, 527), (1717, 529), (3787, 550), (1859, 553), (1860, 555), (1861, 557), (1862, 559), (1863, 561), (1864, 563), (1865, 565), (1866, 567), (1883, 601), (3794, 628), (2261, 645), (2262, 647), (2263, 649), (2264, 651), (2266, 679), (2267, 681), (2268, 683), (4001, 828), (2712, 779), (2727, 787), (2736, 789), (2745, 791), (2754, 793), (3803, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3842, 2531), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3963, 767), (3984, 749), (3993, 323), (2772, 845), (2773, 849), (2774, 853), (2775, 857), (2776, 863), (2778, 867), (2779, 869), (2780, 871), (2781, 873), (2782, 875), (2783, 877), (2784, 879), (2785, 881), (2786, 883), (2787, 885), (2788, 887), (2789, 889), (2790, 891), (2791, 893), (2792, 895), (2793, 897), (2794, 899), (2795, 901), (2796, 903), (2797, 907), (3980, 733), (3996, 739), (3026, 2515), (3052, 2527), (865, 245), (867, 249), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (3805, 0)],
  [(3822, 2581), (3823, 1649), (3824, 1647), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3842, 2531), (3843, 2545), (3915, 1641), (3916, 1643), (3917, 1651), (3918, 2577), (3919, 2516), (3920, 1645), (3921, 1653), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3963, 767), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (3995, 316), (3928, 283), (3930, 255), (3985, 761), (3987, 775), (3999, 771), (3980, 733), (3996, 739), (3026, 2515), (3052, 2527), (3064, 2551), (3067, 2579), (3729, 1670), (865, 245), (867, 249), (869, 253), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (1202, 319), (1206, 327), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (2947, 1621), (2949, 1623), (2951, 1625), (2953, 1627), (3007, 1655), (3010, 1657), (3013, 1659), (3019, 1663), (3906, 865), (4003, 841), (3813, 871), (3817, 906), (2799, 845), (2801, 849), (2803, 853), (2805, 857), (2820, 863), (2850, 867), (2857, 869), (2899, 881), (2903, 883), (2907, 885), (2911, 887), (2915, 889), (2918, 891), (2920, 893), (2922, 895), (2924, 897), (2928, 899), (2930, 901), (2933, 903), (3810, 0)],
  [(3822, 2581), (3823, 1649), (3824, 1647), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3915, 1641), (3916, 1643), (3917, 1651), (3918, 2577), (3919, 2516), (3920, 1645), (3921, 1653), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3963, 767), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (2353, 693), (2365, 697), (2377, 701), (2389, 709), (2390, 711), (2391, 713), (2392, 715), (2393, 717), (2401, 733), (2402, 735), (2403, 737), (2404, 739), (2405, 741), (2406, 743), (2410, 751), (2411, 753), (2413, 757), (2414, 759), (3995, 316), (3928, 283), (3930, 255), (3985, 761), (3987, 775), (3999, 771), (3964, 463), (3962, 615), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (3729, 1670), (864, 243), (865, 245), (866, 247), (867, 249), (869, 253), (871, 257), (872, 259), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (4002, 784), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (2947, 1621), (3007, 1655), (3010, 1657), (3013, 1659), (3019, 1663), (2695, 779), (2714, 797), (2715, 799), (2716, 801), (2717, 803), (2718, 829), (2719, 831), (2720, 833), (2721, 835), (3791, 394), (3906, 865), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1357, 421), (1358, 423), (1371, 449), (1372, 451), (1373, 453), (3968, 472), (1703, 477), (1710, 491), (1711, 493), (1712, 495), (1713, 497), (1714, 499), (1716, 527), (1717, 529), (1718, 531), (3787, 550), (1859, 553), (1861, 557), (1862, 559), (1863, 561), (1864, 563), (1865, 565), (1866, 567), (1883, 601), (3794, 628), (2261, 645), (2262, 647), (2263, 649), (2264, 651), (2266, 679), (2267, 681), (2268, 683), (4004, 904), (2798, 845), (2800, 849), (2802, 853), (2804, 857), (2819, 863), (2849, 867), (2856, 869), (2871, 871), (2898, 881), (2902, 883), (2906, 885), (2910, 887), (2914, 889), (2917, 891), (2919, 893), (2921, 895), (2923, 897), (2927, 899), (2929, 901), (2932, 903), (3810, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3984, 749), (3993, 323), (2356, 693), (2462, 733), (2465, 739), (2466, 741), (2473, 757), (2474, 759), (3026, 2515), (3052, 2527), (3055, 2533), (3057, 2537), (3059, 2541), (865, 245), (867, 249), (868, 251), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (3784, 0)],
  [(2434, 709), (2454, 711), (2494, 715), (2608, 753), (3998, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3984, 749), (3993, 323), (3980, 733), (3996, 739), (4006, 713), (3026, 2515), (3052, 2527), (3055, 2533), (3057, 2537), (3059, 2541), (865, 245), (867, 249), (868, 251), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (3977, 741), (3978, 693), (4007, 759), (3784, 756), (2433, 709), (2453, 711), (2493, 715), (2607, 753), (3998, 0)],
  [(2378, 709), (2379, 711), (2380, 713), (2381, 715), (2387, 753), (3998, 0)],
  [(2367, 697), (2379, 701), (2447, 743), (4008, 0)],
  [(2366, 709), (2367, 711), (2368, 713), (2369, 715), (2375, 753), (3998, 0)]
]

def hintsAtPart10 : Array (List (ℕ × ℕ)) := #[
  [(4009, 701), (4010, 711), (4011, 697), (4008, 742), (2427, 709), (2467, 713), (2487, 715), (2597, 753), (3998, 0)],
  [(2423, 709), (2443, 711), (2463, 713), (2483, 715), (2503, 717), (2589, 753), (3796, 0)],
  [(3984, 749), (3980, 733), (4013, 735), (3975, 737), (4012, 750), (2431, 709), (2491, 715), (2511, 717), (3785, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (3995, 316), (4013, 735), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (3791, 394), (1345, 397), (1347, 401), (1348, 403), (1354, 415), (1355, 417), (1357, 421), (1358, 423), (1372, 451), (1373, 453), (4014, 752), (2591, 737), (2605, 751), (4012, 0)],
  [(2464, 737), (2471, 751), (4012, 0)],
  [(2407, 707), (2428, 709), (2448, 711), (2468, 713), (2488, 715), (2508, 717), (2599, 753), (3796, 0)],
  [(2421, 709), (2481, 715), (2501, 717), (2584, 753), (3796, 0)],
  [(2399, 729), (2400, 731), (2408, 747), (4005, 0)],
  [(2581, 753), (3981, 0)],
  [(3823, 1649), (3824, 1647), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (2338, 689), (2398, 707), (2419, 709), (2439, 711), (2459, 713), (2479, 715), (2499, 717), (2515, 719), (2579, 753), (2580, 755), (3729, 1670), (2943, 1617), (2945, 1619), (2947, 1621), (2949, 1623), (2951, 1625), (2953, 1627), (2955, 1629), (2957, 1631), (3797, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (3984, 749), (2337, 689), (2415, 709), (2475, 715), (2495, 717), (2518, 733), (2519, 735), (2520, 737), (2521, 739), (2522, 741), (2523, 743), (2527, 751), (2528, 753), (3729, 1670), (2943, 1617), (2945, 1619), (2947, 1621), (2949, 1623), (2951, 1625), (2953, 1627), (2955, 1629), (3007, 1655), (3010, 1657), (3013, 1659), (3019, 1663), (3799, 0)],
  [(2435, 719), (2436, 721), (2437, 723), (2438, 725), (2441, 731), (2443, 735), (2444, 737), (2451, 751), (4010, 0)],
  [(2347, 689), (2524, 719), (2539, 721), (2551, 723), (2563, 725), (2575, 727), (2600, 755), (4017, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3994, 345), (1659, 463), (1704, 473), (1733, 493), (1734, 495), (1735, 497), (1736, 499), (1738, 529), (1739, 531), (3995, 316), (3026, 2515), (3051, 2525), (3064, 2551), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (1202, 319), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3759, 0)],
  [(3993, 323), (1165, 305), (1192, 311), (1216, 317), (1224, 319), (1252, 327), (1259, 329), (1266, 331), (1273, 333), (1280, 335), (1287, 337), (1301, 373), (3991, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (2185, 615), (2255, 629), (2273, 643), (2274, 645), (2275, 647), (2276, 649), (2277, 651), (2279, 679), (2280, 681), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (868, 251), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (3791, 394), (1345, 397), (1348, 403), (3792, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4024, 745), (4026, 347), (4020, 729), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3995, 316), (4013, 735), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (3791, 394), (1345, 397), (1347, 401), (1348, 403), (1354, 415), (1355, 417), (1357, 421), (1358, 423), (1372, 451), (1373, 453), (4016, 713), (4023, 711), (4015, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3963, 767), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (4024, 745), (4026, 347), (2714, 797), (2715, 799), (2716, 801), (2717, 803), (2719, 831), (2720, 833), (2721, 835), (3026, 2515), (3052, 2527), (3064, 2551), (3067, 2579), (865, 245), (867, 249), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (3995, 316), (1202, 319), (1206, 327), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3810, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3963, 767), (3984, 749), (3993, 323), (4024, 745), (2724, 787), (2733, 789), (2742, 791), (2751, 793), (3962, 615), (3980, 733), (4020, 729), (3026, 2515), (3052, 2527), (3055, 2533), (3057, 2537), (3059, 2541), (865, 245), (867, 249), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (893, 301), (894, 303), (3803, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3963, 767), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (4024, 745), (4026, 347), (2740, 797), (2741, 799), (2743, 803), (2746, 831), (2747, 833), (2748, 835), (3026, 2515), (3052, 2527), (3064, 2551), (3067, 2579), (865, 245), (867, 249), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (3995, 316), (1202, 319), (1206, 327), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3810, 0)]
]

def hintsAtPart11 : Array (List (ℕ × ℕ)) := #[
  [(3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3963, 767), (3984, 749), (3993, 323), (4024, 745), (2722, 787), (2731, 789), (2749, 793), (3962, 615), (3980, 733), (4020, 729), (3026, 2515), (3052, 2527), (3055, 2533), (3057, 2537), (3059, 2541), (865, 245), (867, 249), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (893, 301), (894, 303), (3803, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3963, 767), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (4024, 745), (4026, 347), (2723, 799), (2725, 803), (2728, 831), (2729, 833), (2730, 835), (3026, 2515), (3052, 2527), (3064, 2551), (3067, 2579), (865, 245), (867, 249), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (3995, 316), (1202, 319), (1206, 327), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3810, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3963, 767), (3984, 749), (3993, 323), (4024, 745), (2734, 789), (2752, 793), (3962, 615), (3980, 733), (4020, 729), (3026, 2515), (3052, 2527), (3055, 2533), (3057, 2537), (3059, 2541), (865, 245), (867, 249), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (893, 301), (894, 303), (3803, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3963, 767), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (4024, 745), (4026, 347), (2732, 799), (2737, 831), (2738, 833), (2739, 835), (3026, 2515), (3052, 2527), (3064, 2551), (3067, 2579), (865, 245), (867, 249), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (3995, 316), (1202, 319), (1206, 327), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3810, 0)],
  [(3822, 2581), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3963, 767), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (4024, 745), (4026, 347), (2798, 845), (2800, 849), (2802, 853), (2804, 857), (2819, 863), (2834, 865), (2849, 867), (2856, 869), (2871, 871), (2898, 881), (2902, 883), (2906, 885), (2910, 887), (2914, 889), (2917, 891), (2919, 893), (2921, 895), (2923, 897), (2927, 899), (2929, 901), (2932, 903), (3980, 733), (4020, 729), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (866, 247), (867, 249), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1357, 421), (1358, 423), (1371, 449), (1372, 451), (1373, 453), (3968, 472), (1703, 477), (1710, 491), (1711, 493), (1712, 495), (1713, 497), (1714, 499), (1716, 527), (1717, 529), (1718, 531), (3787, 550), (1859, 553), (1860, 555), (1861, 557), (1862, 559), (1863, 561), (1864, 563), (1865, 565), (1866, 567), (1883, 601), (4027, 631), (3962, 615), (3794, 628), (2261, 645), (2262, 647), (2263, 649), (2264, 651), (2266, 679), (2267, 681), (2268, 683), (4029, 785), (4030, 801), (4031, 791), (4032, 797), (4033, 787), (4034, 803), (4035, 789), (3798, 792), (2750, 799), (2755, 831), (2756, 833), (2757, 835), (3810, 0)],
  [(643, 155), (771, 191), (778, 193), (787, 195), (799, 197), (805, 199), (809, 201), (813, 203), (823, 205), (829, 207), (834, 223), (835, 225), (836, 227), (3731, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3994, 345), (4026, 347), (1870, 551), (1909, 555), (3026, 2515), (3064, 2551), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (3995, 316), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3771, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (1884, 551), (2047, 571), (2061, 573), (2075, 575), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (866, 247), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3995, 316), (1205, 325), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (3791, 394), (1346, 399), (1356, 419), (1357, 421), (1358, 423), (3787, 0)],
  [(1327, 385), (1374, 395), (1405, 399), (1431, 403), (1522, 417), (1535, 419), (1548, 421), (1561, 423), (1626, 449), (1627, 451), (3719, 0)],
  [(1825, 537), (1886, 551), (1922, 555), (2034, 569), (2048, 571), (2062, 573), (2076, 575), (2156, 601), (3714, 0)],
  [(3822, 2581), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (4040, 455), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3995, 316), (1205, 325), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1346, 399), (1348, 403), (1356, 419), (1357, 421), (1358, 423), (1372, 451), (3759, 472), (3771, 554), (4038, 575), (4041, 607), (1703, 477), (1705, 481), (1706, 483), (1707, 485), (1708, 487), (1709, 489), (1710, 491), (1907, 571), (1908, 573), (3787, 0)],
  [(2336, 689), (2393, 707), (2496, 721), (2497, 723), (2498, 725), (2499, 727), (2512, 755), (4028, 0)],
  [(2335, 689), (2392, 707), (2476, 721), (2477, 723), (2478, 725), (2479, 727), (2492, 755), (4028, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (2263, 629), (2283, 633), (2289, 635), (2295, 637), (2301, 639), (2307, 641), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3995, 316), (1205, 325), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (3791, 394), (1355, 417), (1356, 419), (1357, 421), (1358, 423), (1372, 451), (1373, 453), (3988, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (2284, 633), (2290, 635), (2296, 637), (2302, 639), (2308, 641), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3995, 316), (1205, 325), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (3791, 394), (1355, 417), (1356, 419), (1357, 421), (1358, 423), (1372, 451), (1373, 453), (3988, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (2261, 629), (2281, 633), (2287, 635), (2293, 637), (2299, 639), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (866, 247), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1356, 419), (1357, 421), (1358, 423), (1371, 449), (1372, 451), (1373, 453), (4025, 479), (3968, 472), (1703, 477), (1710, 491), (1711, 493), (1716, 527), (1717, 529), (3787, 550), (1867, 569), (1885, 605), (3794, 0)],
  [(4026, 347), (1890, 553), (1925, 557), (1941, 559), (1957, 561), (1973, 563), (1989, 565), (3995, 316), (4038, 318), (1202, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3994, 345), (4026, 347), (1869, 551), (1908, 555), (1924, 557), (1940, 559), (1956, 561), (1972, 563), (1988, 565), (3026, 2515), (3064, 2551), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (3995, 316), (1202, 319), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3771, 0)],
  [(3822, 2581), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1356, 419), (1357, 421), (1358, 423), (1371, 449), (1372, 451), (1373, 453), (4025, 479), (3968, 472), (1711, 493), (1712, 495), (1713, 497), (1714, 499), (1717, 529), (1718, 531), (4048, 575), (4049, 573), (4047, 570), (1868, 551), (1907, 555), (1923, 557), (1939, 559), (1955, 561), (1971, 563), (1987, 565), (3771, 0)],
  [(4050, 552), (1888, 571), (1889, 573), (1890, 575), (4047, 0)]
]

def hintsAtPart12 : Array (List (ℕ × ℕ)) := #[
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3994, 345), (4026, 347), (1706, 473), (1747, 493), (1748, 495), (1749, 497), (1750, 499), (1751, 529), (1752, 531), (3026, 2515), (3051, 2525), (3064, 2551), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (3772, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (1859, 551), (1888, 571), (1903, 601), (1904, 603), (1905, 605), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (866, 247), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (893, 301), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1356, 419), (1357, 421), (1358, 423), (1371, 449), (1372, 451), (1373, 453), (4025, 479), (4052, 483), (3766, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3993, 323), (3994, 345), (4026, 347), (2294, 647), (2297, 681), (2298, 683), (3026, 2515), (3052, 2527), (3053, 2529), (3064, 2551), (865, 245), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (3795, 0)],
  [(2183, 611), (2286, 633), (2292, 635), (2304, 639), (2311, 643), (2313, 645), (2315, 647), (2317, 649), (2319, 651), (2320, 653), (2321, 655), (2322, 657), (2323, 659), (2324, 661), (2325, 663), (2326, 665), (2327, 667), (2328, 669), (2331, 679), (3788, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3993, 323), (3994, 345), (4026, 347), (2300, 647), (2303, 681), (3026, 2515), (3052, 2527), (3053, 2529), (3064, 2551), (865, 245), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (3795, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (2282, 633), (2288, 635), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1356, 419), (1357, 421), (1358, 423), (1371, 449), (1372, 451), (1373, 453), (4025, 479), (4052, 483), (3794, 0)],
  [(3822, 2581), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (893, 301), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1356, 419), (1357, 421), (1358, 423), (1371, 449), (1372, 451), (1373, 453), (3759, 472), (4025, 479), (4052, 483), (1703, 477), (1705, 481), (1707, 485), (1708, 487), (1709, 489), (1710, 491), (1716, 527), (3972, 603), (4048, 575), (4051, 645), (3787, 550), (1860, 555), (1861, 557), (1862, 559), (1863, 561), (1864, 563), (1865, 565), (1867, 569), (1883, 601), (1885, 605), (4045, 649), (4046, 651), (4054, 637), (4055, 683), (4056, 639), (4057, 647), (3795, 680), (2285, 633), (2291, 635), (3794, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (4024, 745), (4026, 347), (2355, 693), (2367, 697), (2379, 701), (2390, 707), (2436, 721), (2437, 723), (2438, 725), (2439, 727), (2442, 733), (2445, 739), (2446, 741), (2447, 743), (2452, 755), (2453, 757), (2454, 759), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (867, 249), (868, 251), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1356, 419), (1357, 421), (1358, 423), (1371, 449), (1372, 451), (1373, 453), (4052, 483), (3784, 0)],
  [(3822, 2581), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (4024, 745), (4026, 347), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1356, 419), (1357, 421), (1358, 423), (1371, 449), (1372, 451), (1373, 453), (3759, 472), (4025, 479), (4052, 483), (1703, 477), (1705, 481), (1707, 485), (1708, 487), (1709, 489), (1710, 491), (1716, 527), (3972, 603), (4048, 575), (3787, 550), (4053, 553), (1860, 555), (1861, 557), (1862, 559), (1863, 561), (1864, 563), (1865, 565), (1867, 569), (1885, 605), (4012, 726), (4043, 717), (4044, 715), (4059, 711), (2362, 693), (2374, 697), (2386, 701), (2419, 709), (2459, 713), (2569, 733), (2572, 739), (2573, 741), (2574, 743), (3804, 0)],
  [(2632, 763), (2695, 785), (2696, 787), (2697, 789), (2698, 791), (2699, 793), (2700, 795), (2701, 797), (2702, 799), (2703, 801), (2704, 803), (2705, 805), (2706, 807), (2707, 809), (2708, 811), (2709, 813), (2710, 825), (2711, 827), (2712, 829), (2713, 831), (3720, 0)],
  [(3903, 159), (718, 195), (719, 197), (720, 199), (721, 201), (3749, 0)],
  [(624, 155), (680, 191), (681, 193), (682, 195), (683, 197), (684, 199), (685, 201), (686, 203), (687, 205), (688, 207), (689, 223), (690, 225), (691, 227), (3731, 0)],
  [(2516, 719), (2531, 721), (2543, 723), (2555, 725), (2567, 727), (2582, 755), (4020, 0)],
  [(1655, 459), (1718, 473), (1732, 477), (1746, 481), (1758, 485), (1764, 487), (1770, 489), (1776, 491), (1782, 493), (1785, 495), (1788, 497), (1791, 499), (1793, 501), (1795, 503), (1797, 505), (1799, 507), (1801, 509), (1803, 521), (1805, 523), (1807, 525), (1809, 527), (3715, 0)],
  [(2269, 633), (2270, 635), (2271, 637), (2272, 639), (2278, 677), (4027, 0)],
  [(2350, 689), (2410, 707), (2431, 709), (2451, 711), (2471, 713), (2491, 715), (2511, 717), (2605, 753), (3796, 0)],
  [(2340, 689), (2400, 707), (2441, 711), (2461, 713), (4018, 0)],
  [(2429, 709), (2449, 711), (2469, 713), (2489, 715), (2509, 717), (2601, 753), (3796, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3994, 345), (4026, 347), (1868, 551), (1907, 555), (1923, 557), (1939, 559), (1955, 561), (1971, 563), (1987, 565), (3026, 2515), (3064, 2551), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (3995, 316), (1202, 319), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3771, 0)],
  [(1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1372, 451), (1888, 553), (2047, 603), (4070, 0)]
]

def hintsAtPart13 : Array (List (ℕ × ℕ)) := #[
  [(1388, 397), (1418, 401), (1444, 405), (1457, 407), (1470, 409), (1483, 411), (1496, 413), (1509, 415), (4040, 0)],
  [(1725, 475), (4072, 455), (4065, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (1669, 463), (1714, 473), (1722, 475), (1729, 477), (1743, 481), (1756, 485), (1762, 487), (1768, 489), (1773, 491), (1779, 493), (1789, 525), (4072, 455), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (3791, 394), (1356, 419), (1357, 421), (1358, 423), (1372, 451), (1373, 453), (3790, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3993, 323), (3994, 345), (4026, 347), (2190, 615), (2260, 629), (2305, 645), (2306, 647), (2307, 649), (2308, 651), (2309, 681), (2310, 683), (3026, 2515), (3052, 2527), (3053, 2529), (3064, 2551), (865, 245), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (3795, 0)],
  [(2631, 763), (2676, 785), (2677, 787), (2678, 789), (2679, 791), (2680, 793), (2681, 795), (2682, 797), (2683, 799), (2684, 801), (2685, 803), (2686, 805), (2687, 807), (2688, 809), (2689, 811), (2690, 813), (2691, 825), (2692, 827), (2693, 829), (2694, 831), (3720, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (4064, 729), (2411, 707), (2584, 731), (2589, 735), (2591, 737), (2605, 751), (4072, 455), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3995, 316), (4060, 570), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (4071, 395), (3791, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (4024, 745), (4026, 347), (4064, 729), (4072, 455), (3980, 733), (4068, 731), (4077, 753), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3995, 316), (3975, 737), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (3791, 394), (1345, 397), (1347, 401), (1348, 403), (1354, 415), (1355, 417), (1356, 419), (1357, 421), (1358, 423), (1372, 451), (1373, 453), (4071, 571), (4028, 688), (4067, 751), (2342, 735), (3997, 0)],
  [(3822, 2581), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (4024, 745), (4026, 347), (4064, 729), (2361, 693), (2373, 697), (2385, 701), (2397, 707), (2418, 709), (2438, 711), (2458, 713), (2478, 715), (2498, 717), (2556, 731), (2557, 733), (2558, 735), (2559, 737), (2560, 739), (2561, 741), (2562, 743), (2564, 747), (2566, 751), (4072, 455), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1371, 449), (1372, 451), (3772, 472), (1715, 525), (1716, 527), (3804, 0)],
  [(3822, 2581), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (4024, 745), (4026, 347), (4064, 729), (2360, 693), (2372, 697), (2384, 701), (2417, 709), (2437, 711), (2457, 713), (2477, 715), (2497, 717), (2544, 731), (2545, 733), (2546, 735), (2547, 737), (2548, 739), (2549, 741), (2550, 743), (2554, 751), (4072, 455), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1371, 449), (1372, 451), (3772, 472), (1715, 525), (1716, 527), (3804, 0)],
  [(4024, 745), (4064, 729), (2342, 689), (2402, 707), (2519, 719), (2534, 721), (2546, 723), (2558, 725), (2570, 727), (2583, 731), (2588, 747), (2590, 755), (4013, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (2157, 607), (4072, 455), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1371, 449), (1372, 451), (4039, 482), (4052, 0)],
  [(3822, 2581), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (4064, 729), (4081, 735), (4072, 455), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1356, 419), (1357, 421), (1358, 423), (1371, 449), (1372, 451), (3772, 472), (4052, 483), (1703, 477), (1704, 479), (1705, 481), (1707, 485), (1708, 487), (1709, 489), (1710, 491), (1715, 525), (1716, 527), (4071, 571), (4039, 603), (4048, 575), (3787, 550), (4053, 553), (1860, 555), (1861, 557), (1862, 559), (1863, 561), (1864, 563), (1865, 565), (1867, 569), (1883, 601), (1885, 605), (3795, 628), (4075, 641), (2256, 633), (2257, 635), (2258, 637), (2259, 639), (2265, 677), (2266, 679), (4079, 725), (4080, 723), (4078, 726), (2571, 737), (2578, 751), (4060, 0)],
  [(2158, 611), (2159, 629), (2160, 631), (2161, 633), (2162, 635), (2163, 637), (2164, 639), (2165, 641), (2166, 643), (2167, 645), (2168, 647), (2169, 649), (2170, 651), (2171, 653), (2172, 655), (2173, 657), (2174, 659), (2175, 661), (2176, 673), (2177, 675), (2178, 677), (2179, 679), (3713, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (4084, 609), (1712, 495), (1713, 497), (1714, 499), (1718, 531), (4072, 455), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3995, 316), (4058, 570), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (4071, 395), (3791, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (1668, 463), (1728, 477), (1742, 481), (1755, 485), (1761, 487), (1767, 489), (1772, 491), (1778, 493), (1786, 525), (4072, 455), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (3791, 394), (1356, 419), (1357, 421), (1358, 423), (1372, 451), (1373, 453), (3790, 0)],
  [(3822, 2581), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (4072, 455), (4085, 473), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (875, 265), (876, 267), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1356, 419), (1371, 449), (1372, 451), (1373, 453), (4025, 479), (4052, 483), (4065, 531), (4074, 499), (4086, 497), (3759, 494), (1727, 477), (1741, 481), (1754, 485), (1760, 487), (1766, 489), (3793, 0)],
  [(1654, 459), (1717, 473), (1731, 477), (1745, 481), (1757, 485), (1763, 487), (1769, 489), (1775, 491), (1781, 493), (1784, 495), (1787, 497), (1790, 499), (1792, 501), (1794, 503), (1796, 505), (1798, 507), (1800, 509), (1802, 521), (1804, 523), (1806, 525), (1808, 527), (3715, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (4072, 455), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3995, 316), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1356, 419), (1371, 449), (1372, 451), (1373, 453), (4025, 479), (4052, 483), (4088, 529), (4087, 492), (1711, 473), (1726, 477), (1740, 481), (1753, 485), (1759, 487), (1765, 489), (3966, 0)],
  [(1657, 475), (1659, 479), (1660, 481), (1661, 483), (1662, 485), (1663, 487), (1664, 489), (3964, 0)],
  [(3822, 2581), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (4024, 745), (4026, 347), (4064, 729), (4081, 735), (4084, 609), (4090, 463), (4072, 455), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3995, 316), (4083, 754), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (2364, 693), (2376, 697), (2388, 701), (2432, 709), (2452, 711), (2472, 713), (2492, 715), (2512, 717), (2587, 733), (2592, 737), (2594, 739), (2596, 741), (2598, 743), (2606, 751), (3791, 394), (1345, 397), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (3804, 0)]
]

def hintsAtPart14 : Array (List (ℕ × ℕ)) := #[
  [(4091, 730), (2340, 689), (2441, 711), (2461, 713), (2544, 723), (2556, 725), (2568, 727), (2585, 755), (4018, 0)],
  [(3822, 2581), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3984, 749), (3990, 375), (3993, 323), (3994, 345), (4024, 745), (4026, 347), (4064, 729), (4081, 735), (4084, 609), (4090, 463), (4072, 455), (4092, 720), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (865, 245), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (3995, 316), (2359, 693), (2371, 697), (2383, 701), (2416, 709), (2436, 711), (2456, 713), (2476, 715), (2496, 717), (2532, 731), (2533, 733), (2535, 737), (2536, 739), (2537, 741), (2538, 743), (2542, 751), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1212, 339), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (3791, 394), (1345, 397), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (3804, 0)],
  [(4093, 746), (2348, 689), (2540, 721), (2552, 723), (2564, 725), (2576, 727), (2602, 755), (4069, 0)],
  [(626, 155), (701, 191), (702, 193), (703, 195), (704, 197), (705, 199), (706, 201), (707, 203), (708, 205), (709, 207), (710, 223), (711, 225), (712, 227), (3731, 0)],
  [(3903, 159), (3957, 219), (4037, 209), (4063, 165), (640, 155), (663, 161), (674, 163), (697, 167), (796, 197), (802, 199), (812, 207), (814, 211), (815, 213), (816, 215), (817, 217), (819, 223), (820, 225), (821, 227), (3756, 0)],
  [(3903, 159), (3957, 219), (4037, 209), (4096, 203), (639, 155), (783, 197), (784, 199), (785, 205), (786, 207), (788, 211), (789, 213), (790, 215), (791, 217), (793, 223), (794, 225), (795, 227), (3746, 0)],
  [(3903, 159), (4037, 209), (4096, 203), (4097, 195), (641, 155), (664, 161), (675, 163), (797, 197), (803, 199), (822, 207), (824, 211), (826, 223), (827, 225), (828, 227), (3748, 0)],
  [(1324, 385), (1368, 395), (1400, 399), (1428, 403), (1441, 405), (1454, 407), (1467, 409), (1480, 411), (1493, 413), (1506, 415), (1519, 417), (3719, 0)],
  [(1322, 385), (1398, 399), (1426, 403), (1439, 405), (1452, 407), (1465, 409), (1478, 411), (1491, 413), (1504, 415), (1517, 417), (3719, 0)],
  [(1321, 385), (1397, 399), (1425, 403), (1438, 405), (1451, 407), (1464, 409), (1477, 411), (1490, 413), (1503, 415), (3719, 0)],
  [(1320, 385), (1424, 403), (1437, 405), (1450, 407), (1463, 409), (1476, 411), (1489, 413), (1502, 415), (3719, 0)],
  [(1326, 385), (1370, 395), (1402, 399), (1430, 403), (1443, 405), (1456, 407), (1469, 409), (1482, 411), (1495, 413), (1508, 415), (1521, 417), (1593, 431), (1601, 433), (1605, 435), (1609, 437), (1613, 439), (1617, 441), (3778, 0)],
  [(3778, 434), (4103, 447), (1604, 445), (3719, 0)],
  [(4103, 447), (4104, 432), (1599, 443), (1600, 445), (3754, 0)],
  [(4103, 447), (4105, 440), (1598, 433), (1616, 445), (3719, 0)],
  [(4026, 347), (1161, 305), (1188, 311), (1212, 317), (1292, 373), (3995, 0)],
  [(3828, 2539), (3836, 2519), (3840, 2535), (3842, 2531), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3993, 323), (4026, 347), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (864, 243), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (3995, 316), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (3753, 0)],
  [(3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (4107, 339), (1149, 307), (1150, 317), (1151, 319), (1154, 325), (1155, 327), (1156, 329), (1157, 331), (1158, 333), (1159, 335), (1160, 337), (1162, 341), (1163, 343), (1166, 349), (1167, 351), (1168, 353), (1169, 355), (1170, 357), (1171, 369), (1172, 371), (1173, 373), (3716, 0)],
  [(3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (4107, 339), (4109, 305), (3995, 310), (1175, 307), (1178, 319), (1181, 325), (1182, 327), (1183, 329), (1184, 331), (1185, 333), (1186, 335), (1187, 337), (1189, 341), (1190, 343), (1193, 349), (1194, 351), (1195, 353), (1196, 355), (1197, 357), (1198, 369), (1199, 371), (3716, 0)],
  [(4109, 305), (1329, 389), (1380, 435), (1384, 443), (1387, 453), (1388, 455), (4110, 316), (4108, 310), (1177, 0)]
]

def hintsAtPart15 : Array (List (ℕ × ℕ)) := #[
  [(1314, 385), (1330, 399), (1331, 401), (1332, 403), (1333, 405), (1334, 407), (1335, 409), (1336, 411), (1337, 413), (1343, 449), (3778, 0)],
  [(1415, 401), (1620, 449), (4099, 0)],
  [(4109, 305), (1330, 389), (1389, 415), (1390, 417), (1396, 435), (1399, 441), (1403, 451), (1404, 453), (1405, 455), (4110, 316), (4108, 310), (1177, 0)],
  [(1411, 401), (1606, 449), (4102, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3840, 2535), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (4107, 339), (4109, 305), (4110, 316), (4072, 455), (4111, 397), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3067, 2579), (864, 243), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (1177, 311), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1219, 377), (4113, 443), (4114, 399), (4115, 435), (3761, 388), (4112, 0)],
  [(4116, 440), (1323, 385), (1383, 397), (1399, 399), (1414, 401), (1427, 403), (1440, 405), (1453, 407), (1466, 409), (1479, 411), (1492, 413), (1618, 449), (3719, 0)],
  [(1382, 397), (1413, 401), (1614, 449), (4100, 0)],
  [(4118, 439), (4117, 436), (1381, 397), (1412, 401), (1610, 449), (4101, 0)],
  [(4119, 444), (1325, 385), (1385, 397), (1401, 399), (1416, 401), (1429, 403), (1442, 405), (1455, 407), (1468, 409), (1481, 411), (1494, 413), (1608, 437), (1612, 439), (1622, 449), (4106, 0)],
  [(1315, 385), (1375, 397), (1391, 399), (1406, 401), (1419, 403), (1432, 405), (1445, 407), (1458, 409), (1471, 411), (1484, 413), (1562, 431), (1563, 433), (1564, 435), (1565, 437), (1566, 439), (1567, 441), (1568, 449), (3778, 0)],
  [(1568, 425), (1575, 427), (1602, 433), (4120, 0)],
  [(1319, 385), (1379, 397), (1395, 399), (1410, 401), (1423, 403), (1436, 405), (1449, 407), (1462, 409), (1475, 411), (1488, 413), (1563, 425), (1570, 427), (1596, 437), (1597, 439), (1602, 449), (4106, 0)],
  [(4121, 425), (4122, 449), (4123, 433), (4120, 426), (1316, 385), (1376, 397), (1392, 399), (1407, 401), (1420, 403), (1433, 405), (1446, 407), (1459, 409), (1472, 411), (1485, 413), (1571, 435), (1572, 437), (1573, 439), (1574, 441), (3778, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3840, 2535), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (4107, 339), (4109, 305), (1338, 389), (1497, 425), (1498, 427), (1501, 433), (1502, 435), (1503, 437), (1504, 439), (1505, 441), (1506, 443), (1507, 445), (1509, 455), (4110, 316), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3067, 2579), (864, 243), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (1177, 311), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1219, 377), (3761, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3840, 2535), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (4107, 339), (4109, 305), (4110, 316), (4125, 415), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3067, 2579), (864, 243), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (1177, 311), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1219, 377), (4124, 450), (1344, 389), (1569, 425), (1576, 427), (1603, 433), (1607, 435), (1611, 437), (1615, 439), (1619, 441), (1621, 443), (1623, 445), (1627, 455), (3761, 0)],
  [(4126, 430), (1318, 385), (1378, 397), (1394, 399), (1409, 401), (1422, 403), (1435, 405), (1448, 407), (1461, 409), (1474, 411), (1487, 413), (1500, 415), (1588, 437), (1589, 439), (1590, 441), (1591, 443), (1592, 445), (1594, 449), (1595, 451), (3754, 0)],
  [(4127, 446), (1326, 385), (1386, 397), (1402, 399), (1417, 401), (1430, 403), (1443, 405), (1456, 407), (1469, 409), (1482, 411), (1495, 413), (1508, 415), (1593, 431), (1601, 433), (1605, 435), (1609, 437), (1613, 439), (1617, 441), (1624, 449), (1625, 451), (3778, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (4107, 339), (4109, 305), (1342, 389), (1358, 395), (1549, 425), (1550, 427), (1551, 429), (1552, 431), (1553, 433), (1554, 435), (1555, 437), (1556, 439), (1557, 441), (1558, 443), (1559, 445), (1560, 447), (1561, 455), (4110, 316), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (1177, 311), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1214, 343), (1219, 377), (3791, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3840, 2535), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (4107, 339), (4109, 305), (4110, 316), (4129, 423), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3067, 2579), (864, 243), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (1177, 311), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1219, 377), (4126, 416), (1339, 389), (1510, 425), (1511, 427), (1515, 435), (1516, 437), (1518, 441), (1519, 443), (1520, 445), (1522, 455), (3761, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (4107, 339), (4109, 305), (1341, 389), (1536, 425), (1537, 427), (1541, 435), (1542, 437), (1544, 441), (1545, 443), (1546, 445), (1548, 455), (4110, 316), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (1177, 311), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1214, 343), (1219, 377), (3791, 0)]
]

def hintsAtPart16 : Array (List (ℕ × ℕ)) := #[
  [(3822, 2581), (3828, 2539), (3836, 2519), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3993, 323), (3994, 345), (4026, 347), (4107, 339), (4109, 305), (4110, 316), (4131, 421), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (864, 243), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (1177, 311), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1214, 343), (1219, 377), (4130, 418), (1340, 389), (1523, 425), (1524, 427), (1528, 435), (1529, 437), (1531, 441), (1532, 443), (1533, 445), (1535, 455), (3791, 0)],
  [(4129, 423), (4132, 438), (1517, 417), (1530, 419), (1543, 421), (4126, 0)],
  [(1362, 395), (1513, 417), (1526, 419), (1539, 421), (1552, 423), (1577, 429), (4128, 0)],
  [(4129, 423), (4134, 431), (4133, 432), (1514, 417), (1527, 419), (1540, 421), (4126, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3990, 375), (4090, 463), (4107, 339), (4109, 305), (1866, 551), (2003, 571), (2004, 573), (2005, 575), (2009, 583), (2010, 585), (2011, 587), (2012, 589), (2014, 593), (2015, 595), (2016, 597), (2017, 599), (4110, 316), (4129, 423), (4134, 431), (4135, 394), (3026, 2515), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3067, 2579), (865, 245), (866, 247), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (1177, 311), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1219, 377), (1328, 389), (1345, 397), (1346, 399), (1356, 419), (1357, 421), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1374, 455), (3787, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3994, 345), (4026, 347), (4090, 463), (4109, 305), (1870, 551), (1909, 555), (1925, 557), (1941, 559), (1957, 561), (1973, 563), (1989, 565), (2005, 567), (2066, 583), (2067, 585), (2068, 587), (2069, 589), (2070, 591), (2071, 593), (2072, 595), (2073, 597), (2074, 599), (4110, 316), (4134, 431), (4135, 394), (3026, 2515), (3064, 2551), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (1177, 311), (1202, 319), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1372, 451), (3771, 0)],
  [(4090, 463), (4109, 305), (2003, 567), (2038, 583), (2039, 585), (2040, 587), (2041, 589), (2042, 591), (2043, 593), (2044, 595), (2045, 597), (2046, 599), (4110, 316), (4134, 431), (4135, 394), (1177, 311), (1328, 389), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (4071, 0)],
  [(4090, 463), (4109, 305), (1860, 551), (1913, 583), (1914, 585), (1915, 587), (1916, 589), (1918, 593), (1921, 599), (4110, 316), (4134, 431), (4135, 394), (1177, 311), (1202, 319), (1206, 327), (1328, 389), (1345, 397), (1347, 401), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (4042, 0)],
  [(1814, 537), (1872, 551), (1892, 553), (1911, 555), (1927, 557), (1943, 559), (1959, 561), (1975, 563), (1991, 565), (2007, 567), (2023, 569), (2036, 571), (2050, 573), (2064, 575), (2087, 581), (2088, 583), (2089, 585), (2090, 587), (2091, 589), (2092, 591), (2093, 593), (2094, 601), (2095, 603), (3767, 0)],
  [(4140, 579), (1819, 537), (1877, 551), (1916, 555), (1948, 559), (1964, 561), (2135, 599), (2136, 601), (3714, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3994, 345), (4026, 347), (4090, 463), (4109, 305), (1632, 457), (1682, 467), (1704, 473), (1733, 493), (1734, 495), (1735, 497), (1736, 499), (1737, 525), (1738, 529), (1739, 531), (4110, 316), (4134, 431), (4135, 394), (3026, 2515), (3051, 2525), (3064, 2551), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (1177, 311), (1202, 319), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1372, 451), (3759, 0)],
  [(1824, 537), (1882, 551), (1902, 553), (1921, 555), (1937, 557), (1953, 559), (1969, 561), (1985, 563), (2001, 565), (2017, 567), (2033, 569), (2060, 573), (2074, 575), (2130, 587), (2135, 589), (2145, 593), (2153, 601), (3767, 0)],
  [(3993, 323), (3994, 345), (4026, 347), (4084, 609), (4090, 463), (4107, 339), (4109, 305), (4140, 579), (1860, 555), (1868, 571), (1886, 607), (4110, 316), (4129, 423), (4134, 431), (4135, 394), (4142, 479), (1177, 311), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1356, 419), (1357, 421), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1371, 449), (1372, 451), (1373, 453), (1374, 455), (4052, 483), (3968, 472), (4065, 531), (4074, 499), (4088, 529), (1703, 477), (1710, 491), (1712, 495), (1713, 497), (1715, 525), (1716, 527), (4066, 631), (4058, 614), (2186, 633), (2187, 635), (2188, 637), (2189, 639), (3962, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3994, 345), (4026, 347), (4090, 463), (4109, 305), (1705, 473), (1741, 495), (1742, 497), (3026, 2515), (3051, 2525), (3064, 2551), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (3772, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3993, 323), (4090, 463), (4107, 339), (4109, 305), (1712, 473), (1727, 477), (1734, 479), (1748, 483), (1754, 485), (1760, 487), (1766, 489), (1771, 491), (1777, 493), (1783, 525), (4110, 316), (4129, 423), (4134, 431), (4135, 394), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (1177, 311), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1328, 389), (1356, 419), (1357, 421), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1372, 451), (1373, 453), (1374, 455), (3790, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3993, 323), (3994, 345), (4026, 347), (4084, 609), (4090, 463), (4107, 339), (4109, 305), (4140, 579), (4110, 316), (4129, 423), (4134, 431), (4135, 394), (4142, 479), (1860, 555), (1861, 557), (1862, 559), (1864, 563), (1865, 565), (3026, 2515), (3052, 2527), (3053, 2529), (3064, 2551), (865, 245), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (1177, 311), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1356, 419), (1357, 421), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1371, 449), (1372, 451), (1373, 453), (1374, 455), (4052, 483), (4065, 531), (4074, 499), (4088, 529), (4145, 481), (3968, 472), (4146, 495), (1703, 477), (1713, 497), (4075, 641), (4144, 676), (2203, 615), (2312, 645), (2314, 647), (2316, 649), (2318, 651), (2329, 681), (2330, 683), (3795, 0)],
  [(394, 77), (538, 125), (540, 129), (541, 131), (542, 133), (548, 149), (3774, 0)],
  [(392, 77), (513, 129), (514, 131), (521, 149), (3774, 0)],
  [(389, 77), (401, 83), (430, 89), (464, 123), (465, 125), (467, 129), (468, 131), (469, 133), (475, 149), (3774, 0)],
  [(406, 83), (419, 85), (434, 89), (537, 123), (539, 127), (543, 135), (544, 137), (545, 139), (546, 141), (547, 143), (549, 151), (4148, 0)]
]

def hintsAtPart17 : Array (List (ℕ × ℕ)) := #[
  [(3822, 2581), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3994, 345), (4024, 745), (4026, 347), (4084, 609), (4090, 463), (4107, 339), (4109, 305), (4140, 579), (4110, 316), (4129, 423), (4134, 431), (4135, 394), (4142, 479), (3928, 283), (3930, 255), (4021, 727), (3026, 2515), (3051, 2525), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (871, 257), (872, 259), (874, 263), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (1177, 311), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1356, 419), (1357, 421), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1371, 449), (1372, 451), (1374, 455), (4089, 628), (4052, 483), (2256, 633), (2257, 635), (2258, 637), (2259, 639), (2261, 645), (2262, 647), (2263, 649), (2264, 651), (2266, 679), (2267, 681), (2268, 683), (4065, 531), (4074, 499), (4088, 529), (4145, 481), (4146, 495), (3759, 472), (4071, 571), (1703, 477), (1707, 485), (1708, 487), (1709, 489), (1710, 491), (1716, 527), (3972, 603), (4048, 575), (3787, 550), (4053, 553), (1860, 555), (1861, 557), (1862, 559), (1864, 563), (1865, 565), (1867, 569), (1885, 605), (4079, 725), (4094, 706), (2395, 721), (2396, 723), (2412, 755), (4019, 0)],
  [(4024, 745), (4064, 729), (2394, 707), (2435, 711), (2455, 713), (2517, 731), (2525, 747), (2529, 755), (4022, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3994, 345), (4026, 347), (4090, 463), (4109, 305), (4140, 579), (2184, 615), (2205, 619), (2230, 623), (2256, 633), (2257, 635), (2258, 637), (2259, 639), (2260, 641), (2262, 647), (2263, 649), (2264, 651), (2265, 677), (2266, 679), (2267, 681), (2268, 683), (4110, 316), (4134, 431), (4135, 394), (4142, 479), (3026, 2515), (3051, 2525), (3064, 2551), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (1177, 311), (1202, 319), (1206, 327), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1371, 449), (1372, 451), (1374, 455), (4052, 483), (4073, 531), (4074, 499), (3759, 472), (4145, 481), (1702, 475), (1703, 477), (1707, 485), (1708, 487), (1709, 489), (1710, 491), (1716, 527), (4039, 603), (4042, 550), (4049, 573), (4139, 555), (1867, 569), (1885, 605), (4094, 0)],
  [(2206, 631), (2228, 677), (3986, 0)],
  [(1654, 459), (1717, 473), (1724, 475), (1731, 477), (1738, 479), (1745, 481), (1751, 483), (1757, 485), (1763, 487), (1769, 489), (1775, 491), (1781, 493), (1784, 495), (1787, 497), (1790, 499), (1792, 501), (1794, 503), (1796, 505), (1798, 507), (1800, 509), (1802, 521), (1804, 523), (1806, 525), (1808, 527), (3715, 0)],
  [(4109, 305), (1713, 473), (1735, 479), (1749, 483), (4110, 316), (4134, 431), (4135, 394), (1177, 311), (1328, 389), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (4086, 0)],
  [(4140, 579), (1825, 537), (1886, 551), (1906, 553), (1922, 555), (1938, 557), (1954, 559), (1970, 561), (1986, 563), (2002, 565), (2021, 567), (2034, 569), (2048, 571), (2062, 573), (2076, 575), (2086, 577), (2107, 581), (2118, 583), (2127, 585), (2152, 597), (2155, 599), (2156, 601), (2157, 603), (3714, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3994, 345), (4026, 347), (4090, 463), (4109, 305), (4140, 579), (4110, 316), (4134, 431), (4135, 394), (4142, 479), (4156, 529), (3026, 2515), (3064, 2551), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (1177, 311), (1202, 319), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1371, 449), (1372, 451), (1374, 455), (4052, 483), (4065, 531), (4074, 499), (3771, 494), (4145, 481), (4146, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3842, 2531), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3993, 323), (3994, 345), (4026, 347), (4090, 463), (4109, 305), (1711, 473), (1726, 477), (1733, 479), (1740, 481), (1747, 483), (1753, 485), (1759, 487), (1765, 489), (1778, 497), (1779, 499), (1780, 525), (4110, 316), (4134, 431), (4135, 394), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3064, 2551), (874, 263), (875, 265), (876, 267), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (1177, 311), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1328, 389), (1354, 415), (1355, 417), (1356, 419), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1372, 451), (1373, 453), (1374, 455), (3793, 0)],
  [(2182, 611), (2236, 641), (2237, 643), (2239, 647), (2240, 649), (2241, 651), (2242, 653), (2243, 655), (2244, 657), (2245, 659), (2246, 661), (2247, 663), (2248, 665), (2249, 667), (2250, 669), (3788, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (3903, 159), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (3957, 219), (4063, 165), (4095, 169), (4096, 203), (4097, 195), (4098, 205), (3005, 1655), (3008, 1657), (3011, 1659), (3020, 1667), (3021, 1669), (3022, 1671), (4062, 173), (3905, 196), (713, 171), (727, 175), (734, 177), (739, 179), (744, 181), (749, 183), (754, 185), (759, 187), (764, 189), (769, 191), (776, 193), (3755, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (3903, 159), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (3957, 219), (4063, 165), (4095, 169), (4097, 195), (661, 161), (672, 163), (695, 167), (714, 171), (720, 173), (728, 175), (735, 177), (740, 179), (745, 181), (750, 183), (755, 185), (760, 187), (765, 189), (770, 191), (777, 193), (3755, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (3903, 159), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (3957, 219), (4063, 165), (4095, 169), (4097, 195), (3005, 1655), (3008, 1657), (3011, 1659), (3017, 1663), (3021, 1669), (3022, 1671), (3902, 225), (3956, 223), (4163, 199), (4162, 226), (738, 177), (743, 179), (748, 181), (753, 183), (758, 185), (763, 187), (768, 189), (775, 191), (782, 193), (3755, 0)],
  [(4096, 203), (4097, 195), (4098, 205), (629, 155), (725, 191), (726, 193), (727, 197), (728, 199), (729, 201), (730, 207), (731, 223), (732, 225), (733, 227), (3731, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3994, 345), (4026, 347), (4090, 463), (4109, 305), (4140, 579), (2154, 599), (4110, 316), (4134, 431), (4135, 394), (4142, 479), (4156, 529), (3026, 2515), (3051, 2525), (3064, 2551), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (1177, 311), (1202, 319), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1372, 451), (4082, 480), (1705, 473), (1741, 495), (1742, 497), (1743, 499), (1746, 531), (3759, 0)],
  [(3822, 2581), (3828, 2539), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3840, 2535), (3841, 2547), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3990, 375), (3994, 345), (4026, 347), (4084, 609), (4090, 463), (4107, 339), (4109, 305), (4140, 579), (4158, 607), (3928, 283), (3930, 255), (4153, 719), (4110, 316), (4129, 423), (4134, 431), (4135, 394), (4142, 479), (4156, 529), (4157, 497), (4160, 493), (3026, 2515), (3051, 2525), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3064, 2551), (3067, 2579), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (871, 257), (872, 259), (874, 263), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (894, 303), (1177, 311), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1356, 419), (1357, 421), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1371, 449), (1372, 451), (1374, 455), (4052, 483), (4065, 531), (4074, 499), (4145, 481), (4146, 495), (3772, 472), (1703, 477), (1707, 485), (1708, 487), (1709, 489), (1710, 491), (1715, 525), (1716, 527), (4138, 571), (4136, 567), (4166, 603), (4143, 599), (4048, 575), (3787, 550), (4053, 553), (1860, 555), (1861, 557), (1862, 559), (1863, 561), (1864, 563), (1865, 565), (1883, 601), (4075, 641), (4147, 628), (4152, 614), (2184, 0)],
  [(4140, 579), (1811, 537), (1841, 551), (1842, 553), (1843, 555), (1844, 557), (1845, 559), (1846, 561), (1847, 563), (1848, 565), (1849, 567), (1850, 569), (1851, 571), (1852, 573), (1853, 575), (1854, 577), (1855, 597), (1856, 599), (1857, 601), (1858, 603), (3714, 0)],
  [(1810, 537), (1826, 551), (1828, 555), (1829, 557), (1830, 559), (1831, 561), (1832, 563), (1833, 565), (1835, 569), (1836, 571), (1839, 601), (3767, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3843, 2545), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (4090, 463), (4107, 339), (4109, 305), (4140, 579), (4158, 607), (1834, 541), (1849, 545), (1866, 551), (2003, 571), (2004, 573), (2005, 575), (2015, 595), (2017, 599), (2018, 601), (2019, 603), (2020, 605), (4110, 316), (4129, 423), (4134, 431), (4135, 394), (4142, 479), (4156, 529), (3026, 2515), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (865, 245), (866, 247), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (893, 301), (894, 303), (1177, 311), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1356, 419), (1357, 421), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1371, 449), (1372, 451), (1373, 453), (1374, 455), (4052, 483), (3766, 480), (4073, 531), (4074, 499), (4145, 0)],
  [(1897, 553), (1932, 557), (1980, 563), (1996, 565), (2028, 569), (2055, 573), (2069, 575), (4141, 0)]
]

def hintsAtPart18 : Array (List (ℕ × ℕ)) := #[
  [(1840, 541), (1858, 545), (2047, 571), (2061, 573), (2132, 587), (2137, 589), (2147, 593), (2149, 595), (4166, 0)],
  [(1813, 537), (1871, 551), (1891, 553), (1910, 555), (1926, 557), (1942, 559), (1958, 561), (1974, 563), (1990, 565), (2006, 567), (2022, 569), (2035, 571), (2049, 573), (2063, 575), (2077, 581), (2078, 583), (2079, 585), (2080, 587), (2081, 589), (2082, 591), (2083, 593), (2084, 601), (2085, 603), (3767, 0)],
  [(395, 77), (550, 117), (551, 119), (552, 123), (556, 131), (563, 145), (564, 147), (565, 149), (566, 151), (3733, 0)],
  [(510, 123), (515, 133), (518, 139), (522, 151), (4149, 0)],
  [(390, 77), (431, 89), (479, 123), (482, 129), (483, 131), (484, 133), (490, 149), (3774, 0)],
  [(396, 77), (408, 83), (421, 85), (567, 117), (568, 119), (569, 123), (570, 125), (571, 127), (572, 129), (573, 131), (574, 133), (575, 135), (576, 137), (577, 139), (578, 141), (579, 143), (580, 145), (581, 147), (582, 149), (583, 151), (3733, 0)],
  [(4151, 109), (4177, 113), (387, 77), (427, 93), (428, 95), (429, 97), (432, 105), (433, 107), (435, 111), (436, 129), (437, 131), (438, 133), (440, 145), (3747, 0)],
  [(466, 127), (476, 151), (4150, 0)],
  [(402, 83), (481, 127), (485, 135), (491, 151), (4176, 0)],
  [(414, 85), (470, 135), (471, 137), (472, 139), (473, 141), (474, 143), (4179, 0)],
  [(4096, 203), (4097, 195), (4098, 205), (622, 155), (658, 191), (659, 193), (660, 197), (661, 199), (662, 201), (665, 207), (666, 223), (667, 225), (668, 227), (3731, 0)],
  [(2794, 841), (2816, 863), (2831, 865), (2846, 867), (2853, 869), (2868, 871), (2875, 873), (2880, 875), (2883, 877), (2886, 879), (2895, 881), (2901, 883), (2905, 885), (2909, 887), (2913, 889), (2925, 901), (2926, 903), (2927, 905), (2928, 907), (3718, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3838, 2521), (3840, 2535), (3842, 2531), (3843, 2545), (3919, 2516), (3931, 299), (3946, 277), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3993, 323), (4107, 339), (4109, 305), (1200, 311), (1217, 317), (1225, 319), (1246, 325), (1253, 327), (1260, 329), (1267, 331), (1274, 333), (1281, 335), (1288, 337), (1294, 341), (3026, 2515), (3051, 2525), (3052, 2527), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (893, 301), (894, 303), (3760, 0)],
  [(2609, 763), (2610, 785), (2611, 787), (2612, 789), (2613, 791), (2614, 793), (2615, 795), (2616, 797), (2617, 799), (2618, 801), (2619, 803), (2620, 805), (2621, 807), (2622, 809), (2623, 811), (2624, 813), (2625, 825), (2626, 827), (2627, 829), (2628, 831), (3720, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3994, 345), (4026, 347), (4090, 463), (4109, 305), (4140, 579), (4173, 577), (4184, 373), (1852, 545), (1869, 551), (1889, 553), (1908, 555), (1924, 557), (1940, 559), (1956, 561), (1972, 563), (1988, 565), (2061, 603), (3026, 2515), (3051, 2525), (3064, 2551), (865, 245), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (4110, 316), (4134, 431), (4135, 394), (4142, 479), (4156, 529), (1177, 311), (1202, 319), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1371, 449), (1372, 451), (4052, 483), (4073, 531), (4074, 499), (3771, 524), (3772, 472), (1715, 0)],
  [(391, 77), (403, 83), (416, 85), (492, 117), (493, 119), (494, 123), (495, 125), (496, 127), (497, 129), (498, 131), (499, 133), (500, 135), (501, 137), (502, 139), (503, 141), (504, 143), (505, 145), (506, 147), (507, 149), (508, 151), (3733, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (3142, 2591), (3143, 2593), (3144, 2595), (3145, 2597), (3146, 2599), (3147, 2601), (3148, 2603), (3149, 2605), (3150, 2607), (3151, 2609), (3152, 2611), (3153, 2613), (3154, 2615), (3155, 2617), (3156, 2619), (3157, 2621), (3158, 2623), (3159, 2625), (3160, 2627), (3161, 2657), (3740, 0)],
  [(3148, 2587), (3163, 2591), (3248, 2629), (3249, 2631), (3250, 2633), (3251, 2635), (3252, 2637), (3253, 2639), (3254, 2641), (3255, 2643), (3256, 2645), (3257, 2647), (3258, 2649), (3259, 2651), (3260, 2657), (3261, 2659), (3741, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (4189, 2603), (3182, 2591), (3197, 2593), (3211, 2595), (3223, 2597), (3235, 2599), (3247, 2601), (3273, 2605), (3289, 2607), (3303, 2609), (3317, 2611), (3323, 2613), (3329, 2615), (3335, 2617), (3343, 2619), (3351, 2621), (3359, 2623), (3367, 2625), (3375, 2627), (3398, 2657), (3740, 0)],
  [(3144, 2587), (3162, 2591), (3198, 2629), (3199, 2631), (3200, 2633), (3201, 2635), (3202, 2637), (3203, 2639), (3204, 2641), (3205, 2643), (3206, 2645), (3207, 2647), (3208, 2649), (3209, 2651), (3210, 2657), (3211, 2659), (3741, 0)]
]

def hintsAtPart19 : Array (List (ℕ × ℕ)) := #[
  [(4189, 2603), (4191, 2595), (3193, 2593), (3219, 2597), (3231, 2599), (3243, 2601), (3269, 2605), (3285, 2607), (3743, 0)],
  [(3183, 2619), (3184, 2621), (3185, 2623), (3186, 2625), (3187, 2627), (3190, 2633), (3194, 2649), (3757, 0)],
  [(4189, 2603), (4191, 2595), (3220, 2597), (3232, 2599), (3244, 2601), (3270, 2605), (3286, 2607), (3743, 0)],
  [(4189, 2603), (4191, 2595), (4192, 2647), (4193, 2593), (4194, 2649), (3741, 2632), (3214, 2597), (3226, 2599), (3238, 2601), (3264, 2605), (3281, 2607), (3743, 0)],
  [(4195, 2634), (3338, 2619), (3346, 2621), (3354, 2623), (3362, 2625), (3370, 2627), (3384, 2647), (3385, 2649), (3758, 0)],
  [(4189, 2603), (4191, 2595), (3192, 2593), (3217, 2597), (3229, 2599), (3241, 2601), (3267, 2605), (3284, 2607), (3382, 2635), (3743, 0)],
  [(3274, 2619), (3275, 2621), (3276, 2623), (3277, 2625), (3278, 2627), (3283, 2641), (3758, 0)],
  [(4189, 2603), (4191, 2595), (3218, 2597), (3230, 2599), (3242, 2601), (3268, 2605), (3743, 0)],
  [(4189, 2603), (4191, 2595), (4192, 2647), (4197, 2643), (4193, 2593), (4194, 2649), (4198, 2607), (4199, 2645), (4195, 2640), (3216, 2597), (3228, 2599), (3240, 2601), (3266, 2605), (3743, 0)],
  [(4197, 2643), (4200, 2634), (3381, 2641), (3383, 2645), (4196, 0)],
  [(4201, 2638), (3340, 2619), (3348, 2621), (3356, 2623), (3364, 2625), (3372, 2627), (3378, 2633), (3380, 2635), (3388, 2643), (3389, 2647), (3390, 2649), (3757, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (4189, 2603), (4191, 2595), (3729, 1666), (3006, 1655), (3009, 1657), (3012, 1659), (3018, 1663), (3740, 0)],
  [(2207, 633), (2208, 635), (2209, 637), (2210, 639), (2229, 679), (4155, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3994, 345), (4026, 347), (4090, 463), (4109, 305), (4184, 373), (1630, 457), (1680, 467), (1702, 473), (1719, 493), (1720, 495), (1721, 497), (1722, 499), (1723, 525), (1724, 529), (1725, 531), (3026, 2515), (3051, 2525), (3064, 2551), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (4110, 316), (4134, 431), (4135, 394), (1177, 311), (1202, 319), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1372, 451), (3759, 0)],
  [(1827, 553), (1837, 573), (1838, 575), (4169, 0)],
  [(1317, 385), (1361, 395), (1377, 397), (1393, 399), (1408, 401), (1421, 403), (1434, 405), (1447, 407), (1460, 409), (1473, 411), (1486, 413), (1499, 415), (1512, 417), (1525, 419), (1538, 421), (1551, 423), (1578, 433), (1579, 435), (1580, 437), (1581, 439), (1582, 441), (1583, 443), (1584, 445), (1585, 447), (1586, 449), (1587, 451), (3773, 0)],
  [(1823, 537), (1881, 551), (1901, 553), (1920, 555), (1936, 557), (1952, 559), (1968, 561), (1984, 563), (2000, 565), (2016, 567), (2032, 569), (2045, 571), (2059, 573), (2073, 575), (2150, 601), (2151, 603), (3767, 0)],
  [(1653, 459), (1679, 473), (1680, 475), (1681, 477), (1682, 479), (1683, 481), (1684, 483), (1685, 485), (1686, 487), (1687, 489), (1688, 491), (1689, 493), (1690, 495), (1691, 497), (1692, 499), (1693, 501), (1694, 503), (1695, 505), (1696, 507), (1697, 509), (1698, 521), (1699, 523), (1700, 525), (1701, 527), (3715, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3994, 345), (4026, 347), (4090, 463), (4109, 305), (4184, 373), (4207, 429), (3026, 2515), (3051, 2525), (3064, 2551), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (4110, 316), (4134, 431), (4135, 394), (4142, 479), (4156, 529), (4205, 475), (1177, 311), (1202, 319), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1371, 449), (1372, 451), (1374, 455), (4146, 495), (4157, 497), (4160, 493), (4052, 483), (4065, 531), (4074, 499), (3772, 0)],
  [(4184, 373), (4207, 429), (4209, 467), (4142, 479), (4205, 475), (4210, 456), (1628, 459), (1631, 477), (1634, 483), (1635, 485), (1636, 487), (1637, 489), (1638, 491), (1639, 493), (1640, 495), (1641, 497), (1642, 499), (1643, 501), (1644, 503), (1645, 505), (1646, 507), (1647, 509), (1648, 521), (1649, 523), (1650, 525), (1651, 527), (3715, 0)]
]

def hintsAtPart20 : Array (List (ℕ × ℕ)) := #[
  [(1822, 537), (1880, 551), (1919, 555), (1935, 557), (1951, 559), (1967, 561), (1983, 563), (1999, 565), (2031, 569), (2148, 601), (3767, 0)],
  [(4173, 577), (4184, 373), (4207, 429), (4168, 545), (4206, 541), (4208, 597), (1863, 561), (1883, 601), (4205, 475), (4147, 622), (2231, 631), (2232, 633), (2233, 635), (2234, 637), (2235, 639), (2238, 645), (2254, 679), (4161, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3990, 375), (4090, 463), (4107, 339), (4109, 305), (4140, 579), (4158, 607), (4173, 577), (4184, 373), (4207, 429), (4168, 545), (4208, 597), (3928, 283), (4204, 619), (4209, 467), (4211, 472), (3026, 2515), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3067, 2579), (865, 245), (866, 247), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (4110, 316), (4129, 423), (4134, 431), (4135, 394), (4142, 479), (4156, 529), (4205, 475), (1629, 457), (1703, 477), (1706, 483), (1707, 485), (1708, 487), (1709, 489), (1710, 491), (1711, 493), (1712, 495), (1713, 497), (1714, 499), (1715, 525), (1716, 527), (1718, 531), (1177, 311), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1219, 377), (1328, 389), (1345, 397), (1346, 399), (1356, 419), (1357, 421), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1374, 455), (4170, 567), (4172, 603), (4206, 541), (4137, 575), (4138, 571), (4143, 599), (4212, 595), (3787, 550), (4213, 628), (2230, 623), (2255, 631), (4167, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3990, 375), (4090, 463), (4107, 339), (4109, 305), (4140, 579), (4158, 607), (4173, 577), (4184, 373), (4207, 429), (4168, 545), (4208, 597), (3928, 283), (4209, 467), (4211, 472), (4214, 552), (3026, 2515), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3067, 2579), (865, 245), (866, 247), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (4110, 316), (4129, 423), (4134, 431), (4135, 394), (4142, 479), (4156, 529), (1629, 457), (1703, 477), (1706, 483), (1707, 485), (1708, 487), (1709, 489), (1710, 491), (1711, 493), (1715, 525), (1716, 527), (1827, 541), (1859, 551), (1888, 571), (1890, 575), (1900, 595), (1902, 599), (1177, 311), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1219, 377), (1328, 389), (1345, 397), (1346, 399), (1356, 419), (1357, 421), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1374, 455), (3787, 0)],
  [(4207, 429), (1837, 541), (2058, 595), (2059, 597), (2060, 599), (4186, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3990, 375), (4090, 463), (4107, 339), (4109, 305), (4140, 579), (4158, 607), (4173, 577), (4184, 373), (4207, 429), (4168, 545), (4208, 597), (3026, 2515), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3067, 2579), (865, 245), (866, 247), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (4110, 316), (4129, 423), (4134, 431), (4135, 394), (4142, 479), (4156, 529), (4205, 475), (4170, 567), (4172, 603), (1177, 311), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1219, 377), (1328, 389), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1356, 419), (1357, 421), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1372, 451), (1374, 455), (4206, 541), (4216, 573), (4138, 571), (4143, 599), (4048, 575), (3787, 550), (4053, 553), (1863, 561), (1883, 601), (4147, 0)],
  [(4140, 579), (4173, 577), (4184, 373), (4207, 429), (4168, 545), (4208, 597), (4204, 619), (4209, 467), (4211, 472), (4156, 529), (1629, 457), (1703, 477), (1706, 483), (1707, 485), (1708, 487), (1709, 489), (1710, 491), (1711, 493), (1712, 495), (1713, 497), (1714, 499), (1715, 525), (1716, 527), (1718, 531), (4170, 567), (4172, 603), (4206, 541), (4216, 573), (4138, 571), (4215, 676), (2253, 623), (2265, 629), (4217, 594), (1900, 553), (2072, 575), (4212, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3839, 2549), (3841, 2547), (3843, 2545), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3958, 321), (3994, 345), (4026, 347), (4090, 463), (4109, 305), (4184, 373), (4207, 429), (1633, 457), (1683, 467), (1705, 473), (1740, 493), (1741, 495), (1742, 497), (1743, 499), (1744, 525), (1745, 529), (1746, 531), (3026, 2515), (3051, 2525), (3064, 2551), (866, 247), (867, 249), (868, 251), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (4110, 316), (4134, 431), (4135, 394), (1177, 311), (1202, 319), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1372, 451), (3759, 0)],
  [(1900, 553), (2015, 567), (2044, 571), (2058, 573), (2072, 575), (2102, 581), (2113, 583), (2122, 585), (2128, 587), (2133, 589), (2138, 591), (2143, 593), (2149, 603), (4212, 0)],
  [(4184, 373), (4207, 429), (4220, 595), (4219, 481), (4205, 475), (4210, 472), (4146, 495), (4157, 497), (4160, 493), (1703, 477), (1706, 483), (1707, 485), (1708, 487), (1709, 489), (1710, 491), (1714, 499), (1715, 525), (1716, 527), (1718, 531), (4217, 622), (2182, 611), (2231, 631), (2232, 633), (2233, 635), (2234, 637), (2235, 639), (2236, 641), (2237, 643), (2238, 645), (2239, 647), (2240, 649), (2241, 651), (2242, 653), (2243, 655), (2244, 657), (2245, 659), (2246, 661), (2251, 673), (2252, 675), (2253, 677), (2254, 679), (3713, 0)],
  [(4221, 618), (2181, 611), (2206, 631), (2207, 633), (2208, 635), (2209, 637), (2210, 639), (2211, 641), (2212, 643), (2213, 645), (2214, 647), (2215, 649), (2216, 651), (2217, 653), (2218, 655), (2219, 657), (2220, 659), (2221, 661), (2226, 673), (2227, 675), (2228, 677), (2229, 679), (3713, 0)],
  [(3291, 2609), (3305, 2611), (3319, 2613), (3325, 2615), (3331, 2617), (3337, 2619), (3345, 2621), (3353, 2623), (3361, 2625), (3369, 2627), (4203, 0)],
  [(3152, 2587), (3165, 2591), (3304, 2629), (3305, 2631), (3306, 2633), (3307, 2635), (3308, 2637), (3309, 2639), (3310, 2641), (3311, 2643), (3312, 2645), (3313, 2647), (3314, 2649), (3315, 2651), (3316, 2657), (3317, 2659), (3741, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (4189, 2603), (4191, 2595), (4224, 2611), (3180, 2591), (3195, 2593), (3221, 2597), (3233, 2599), (3245, 2601), (3271, 2605), (3287, 2607), (3301, 2609), (3321, 2613), (3327, 2615), (3333, 2617), (3341, 2619), (3349, 2621), (3357, 2623), (3365, 2625), (3373, 2627), (3397, 2657), (3740, 0)],
  [(3151, 2587), (3164, 2591), (3290, 2629), (3291, 2631), (3292, 2633), (3293, 2635), (3294, 2637), (3295, 2639), (3296, 2641), (3297, 2643), (3298, 2645), (3299, 2647), (3300, 2649), (3301, 2651), (3302, 2657), (3303, 2659), (3741, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (4189, 2603), (4191, 2595), (4224, 2611), (4226, 2609), (3173, 2591), (3191, 2593), (3215, 2597), (3227, 2599), (3239, 2601), (3265, 2605), (3282, 2607), (3320, 2613), (3326, 2615), (3332, 2617), (3339, 2619), (3347, 2621), (3355, 2623), (3363, 2625), (3371, 2627), (3387, 2657), (3740, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (4189, 2603), (4191, 2595), (4224, 2611), (4226, 2609), (3006, 1655), (3009, 1657), (3012, 1659), (3018, 1663), (3020, 1665), (3024, 1671), (4188, 2587), (4190, 2659), (4227, 2637), (4202, 2628), (3188, 2593), (3212, 2597), (3224, 2599), (3236, 2601), (3262, 2605), (3279, 2607), (3318, 2613), (3324, 2615), (3330, 2617), (3336, 2619), (3344, 2621), (3352, 2623), (3360, 2625), (3368, 2627), (3740, 0)],
  [(4219, 481), (4218, 0)],
  [(4184, 373), (4207, 429), (1370, 395), (1521, 417), (1534, 419), (1547, 421), (1560, 423), (4128, 0)],
  [(4140, 579), (4173, 577), (4230, 447), (4229, 586), (1818, 537), (1876, 551), (1896, 553), (1915, 555), (1931, 557), (1947, 559), (1963, 561), (1979, 563), (1995, 565), (2011, 567), (2027, 569), (2040, 571), (2054, 573), (2068, 575), (2129, 597), (2130, 599), (2131, 601), (2132, 603), (3714, 0)]
]

def hintsAtPart21 : Array (List (ℕ × ℕ)) := #[
  [(4220, 595), (4231, 582), (1816, 537), (1874, 551), (1894, 553), (1913, 555), (1929, 557), (1945, 559), (1961, 561), (1977, 563), (1993, 565), (2009, 567), (2025, 569), (2038, 571), (2052, 573), (2066, 575), (2109, 587), (2114, 597), (2115, 599), (2116, 601), (2117, 603), (3769, 0)],
  [(4140, 579), (4173, 577), (4220, 595), (4232, 584), (1817, 537), (1875, 551), (1895, 553), (1914, 555), (1930, 557), (1946, 559), (1962, 561), (1978, 563), (1994, 565), (2010, 567), (2026, 569), (2039, 571), (2053, 573), (2067, 575), (2123, 597), (2124, 599), (2125, 601), (2126, 603), (3783, 0)],
  [(4220, 595), (4233, 580), (1815, 537), (1873, 551), (1893, 553), (1912, 555), (1928, 557), (1944, 559), (1960, 561), (1976, 563), (1992, 565), (2008, 567), (2024, 569), (2037, 571), (2051, 573), (2065, 575), (2097, 585), (2098, 587), (2103, 597), (2104, 599), (2105, 601), (2106, 603), (3770, 0)],
  [(4140, 579), (4173, 577), (1821, 537), (1879, 551), (1899, 553), (1918, 555), (1934, 557), (1950, 559), (1966, 561), (1982, 563), (1998, 565), (2014, 567), (2030, 569), (2043, 571), (2057, 573), (2071, 575), (2101, 581), (2112, 583), (2121, 585), (2144, 597), (2145, 599), (2146, 601), (2147, 603), (3714, 0)],
  [(4140, 579), (4173, 577), (4220, 595), (4235, 593), (3714, 582), (2109, 587), (2110, 589), (2111, 591), (3769, 0)],
  [(3006, 1655), (3009, 1657), (3012, 1659), (3018, 1663), (3024, 1671), (4225, 2651), (4228, 2630), (3189, 2593), (3213, 2597), (3225, 2599), (3237, 2601), (3263, 2605), (3280, 2607), (4223, 0)],
  [(1628, 459), (1629, 473), (1630, 475), (1631, 477), (1632, 479), (1633, 481), (1634, 483), (1635, 485), (1636, 487), (1637, 489), (1638, 491), (1639, 493), (1640, 495), (1641, 497), (1642, 499), (1643, 501), (1644, 503), (1645, 505), (1646, 507), (1647, 509), (1648, 521), (1649, 523), (1650, 525), (1651, 527), (3715, 0)],
  [(1653, 459), (1679, 473), (1680, 475), (1681, 477), (1682, 479), (1683, 481), (1684, 483), (1685, 485), (1686, 487), (1687, 489), (1688, 491), (1689, 493), (1690, 495), (1691, 497), (1692, 499), (1693, 501), (1694, 503), (1695, 505), (1696, 507), (1697, 509), (1698, 521), (1699, 523), (1700, 525), (1701, 527), (3715, 0)],
  [(3822, 2581), (3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3843, 2545), (3918, 2577), (3919, 2516), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3990, 375), (4090, 463), (4107, 339), (4109, 305), (4140, 579), (4158, 607), (4173, 577), (4184, 373), (4207, 429), (4220, 595), (4230, 447), (4235, 593), (4238, 457), (4239, 467), (4143, 599), (3026, 2515), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (3067, 2579), (865, 245), (866, 247), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (894, 303), (4110, 316), (4129, 423), (4134, 431), (4135, 394), (4142, 479), (4156, 529), (4205, 475), (4219, 481), (4168, 545), (4206, 541), (1177, 311), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1356, 419), (1357, 421), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1371, 449), (1372, 451), (1374, 455), (4160, 493), (4210, 472), (4052, 483), (1703, 477), (1707, 485), (1708, 487), (1709, 489), (1710, 491), (1715, 525), (1716, 527), (3787, 0)],
  [(4140, 579), (4173, 577), (4143, 599), (4240, 586), (1818, 537), (1915, 555), (1931, 557), (1947, 559), (1963, 561), (1979, 563), (1995, 565), (2027, 569), (3714, 0)],
  [(1816, 537), (1913, 555), (1929, 557), (1945, 559), (1961, 561), (1977, 563), (1993, 565), (2025, 569), (2115, 599), (4236, 0)],
  [(4140, 579), (4173, 577), (4242, 583), (4171, 589), (4241, 590), (1820, 537), (1917, 555), (1933, 557), (1949, 559), (1965, 561), (1981, 563), (1997, 565), (2029, 569), (2140, 599), (3714, 0)],
  [(4243, 600), (2116, 583), (2131, 587), (2136, 589), (2141, 591), (4240, 0)],
  [(3420, 2661), (3437, 2667), (3451, 2669), (3465, 2671), (3479, 2673), (3493, 2675), (3516, 2699), (3530, 2701), (3544, 2703), (3553, 2705), (3562, 2707), (3574, 2735), (3763, 0)],
  [(4151, 109), (4177, 113), (4181, 99), (4187, 103), (399, 77), (412, 83), (425, 85), (594, 127), (597, 129), (600, 131), (603, 133), (606, 135), (609, 137), (612, 139), (615, 141), (618, 143), (3747, 0)],
  [(4151, 109), (4177, 113), (4181, 99), (4187, 103), (3594, 2739), (3682, 2783), (3683, 2785), (3684, 2787), (3685, 2789), (3686, 2791), (3687, 2793), (3688, 2795), (3689, 2797), (3690, 2799), (3691, 2801), (3692, 2803), (3777, 0)],
  [(3597, 2739), (3668, 2775), (3671, 2777), (3674, 2779), (3684, 2781), (3693, 2783), (3705, 2791), (3706, 2793), (3707, 2795), (3708, 2797), (3709, 2799), (3710, 2801), (3711, 2803), (3782, 0)],
  [(3421, 2661), (3438, 2667), (3452, 2669), (3466, 2671), (3480, 2673), (3494, 2675), (3517, 2699), (3531, 2701), (3545, 2703), (3554, 2705), (3563, 2707), (3575, 2735), (3763, 0)],
  [(3406, 2661), (3505, 2705), (3506, 2707), (3507, 2709), (3508, 2711), (3509, 2713), (3510, 2715), (3511, 2717), (3512, 2719), (3513, 2721), (3514, 2723), (3515, 2725), (3516, 2727), (3518, 2735), (3764, 0)],
  [(4250, 2699), (3419, 2661), (3436, 2667), (3450, 2669), (3464, 2671), (3478, 2673), (3492, 2675), (3529, 2701), (3543, 2703), (3552, 2705), (3561, 2707), (3573, 2735), (3763, 0)]
]

def hintsAtPart22 : Array (List (ℕ × ℕ)) := #[
  [(4251, 2725), (3407, 2661), (3519, 2705), (3520, 2707), (3521, 2709), (3522, 2711), (3523, 2713), (3524, 2715), (3525, 2717), (3526, 2719), (3527, 2721), (3528, 2723), (3530, 2727), (3532, 2735), (3764, 0)],
  [(4250, 2699), (4252, 2701), (3418, 2661), (3435, 2667), (3449, 2669), (3463, 2671), (3477, 2673), (3491, 2675), (3542, 2703), (3551, 2705), (3560, 2707), (3572, 2735), (3763, 0)],
  [(4251, 2725), (4253, 2723), (3408, 2661), (3533, 2705), (3534, 2707), (3535, 2709), (3536, 2711), (3537, 2713), (3538, 2715), (3539, 2717), (3540, 2719), (3541, 2721), (3544, 2727), (3546, 2735), (3764, 0)],
  [(4250, 2699), (4252, 2701), (4254, 2703), (3417, 2661), (3434, 2667), (3448, 2669), (3462, 2671), (3476, 2673), (3490, 2675), (3550, 2705), (3559, 2707), (3571, 2735), (3763, 0)],
  [(4251, 2725), (4253, 2723), (4255, 2721), (3401, 2661), (3440, 2705), (3441, 2707), (3442, 2709), (3443, 2711), (3444, 2713), (3445, 2715), (3446, 2717), (3447, 2719), (3451, 2727), (3453, 2735), (3764, 0)],
  [(4250, 2699), (4252, 2701), (4254, 2703), (4256, 2669), (3412, 2661), (3429, 2667), (3457, 2671), (3471, 2673), (3485, 2675), (3548, 2705), (3557, 2707), (3566, 2735), (3763, 0)],
  [(4251, 2725), (4253, 2723), (4255, 2721), (4257, 2711), (3403, 2661), (3468, 2705), (3469, 2707), (3470, 2709), (3472, 2713), (3473, 2715), (3474, 2717), (3475, 2719), (3479, 2727), (3481, 2735), (3764, 0)],
  [(4250, 2699), (4252, 2701), (4254, 2703), (4256, 2669), (4258, 2673), (3411, 2661), (3428, 2667), (3456, 2671), (3484, 2675), (3547, 2705), (3556, 2707), (3565, 2735), (3763, 0)],
  [(4251, 2725), (4253, 2723), (4255, 2721), (4257, 2711), (4259, 2709), (3404, 2661), (3482, 2705), (3483, 2707), (3486, 2713), (3487, 2715), (3488, 2717), (3489, 2719), (3493, 2727), (3495, 2735), (3764, 0)],
  [(4250, 2699), (4252, 2701), (4254, 2703), (4256, 2669), (4258, 2673), (4260, 2675), (3414, 2661), (3431, 2667), (3459, 2671), (3549, 2705), (3558, 2707), (3568, 2735), (3763, 0)],
  [(4251, 2725), (4253, 2723), (4255, 2721), (4257, 2711), (4259, 2709), (4261, 2715), (3402, 2661), (3454, 2705), (3455, 2707), (3458, 2713), (3460, 2717), (3461, 2719), (3465, 2727), (3467, 2735), (3764, 0)],
  [(4250, 2699), (4251, 2725), (4252, 2701), (4253, 2723), (4254, 2703), (4255, 2721), (4256, 2669), (4257, 2711), (4258, 2673), (4259, 2709), (4260, 2675), (4261, 2715), (4262, 2671), (3763, 2666), (3430, 2713), (3432, 2717), (3433, 2719), (3437, 2727), (3764, 0)],
  [(3822, 2581), (3823, 1649), (3824, 1647), (3835, 2583), (3915, 1641), (3916, 1643), (3917, 1651), (3919, 2516), (3920, 1645), (3921, 1653), (3025, 2511), (3026, 2515), (3729, 1666), (2937, 1597), (2939, 1603), (3775, 0)],
  [(1878, 551), (1898, 553), (2013, 567), (2042, 571), (2056, 573), (2070, 575), (2100, 581), (2120, 585), (2139, 597), (2142, 603), (4244, 0)],
  [(4265, 591), (1859, 551), (1887, 567), (1888, 571), (1889, 573), (1890, 575), (1893, 581), (1894, 583), (1895, 585), (1896, 587), (1897, 589), (1901, 597), (1904, 603), (4240, 0)],
  [(4230, 447), (4235, 593), (4265, 591), (4264, 1670), (4229, 1666), (3024, 0)],
  [(3822, 2581), (3835, 2583), (3919, 2516), (4267, 1664), (3025, 2511), (3026, 2515), (2936, 1597), (2938, 1603), (3022, 1671), (3775, 0)],
  [(4230, 447), (4235, 593), (4265, 591), (4268, 1668), (4219, 481), (3021, 1665), (3023, 1667), (4218, 0)],
  [(4266, 553), (4269, 586), (1876, 551), (2011, 567), (2040, 571), (2132, 603), (4244, 0)],
  [(4266, 553), (1874, 551), (2009, 567), (2038, 571), (2052, 573), (2066, 575), (2096, 581), (2108, 585), (2114, 597), (2117, 603), (4244, 0)]
]

def hintsAtPart23 : Array (List (ℕ × ℕ)) := #[
  [(4250, 2699), (4252, 2701), (4254, 2703), (4256, 2669), (4258, 2673), (4260, 2675), (4262, 2671), (3399, 2661), (3422, 2667), (3423, 2705), (3424, 2707), (3425, 2735), (3763, 0)],
  [(4173, 577), (4266, 553), (4271, 583), (1932, 557), (1980, 563), (1996, 565), (2012, 567), (2028, 569), (2041, 571), (2055, 573), (2069, 575), (2099, 581), (2119, 585), (2134, 597), (2137, 603), (4141, 0)],
  [(3400, 2661), (3426, 2705), (3427, 2707), (3439, 2735), (4263, 0)],
  [(4271, 583), (4272, 2665), (4273, 589), (4274, 2667), (4269, 586), (2054, 573), (2068, 575), (2129, 597), (4270, 0)],
  [(4220, 595), (4235, 593), (4265, 591), (4266, 553), (4273, 589), (4275, 580), (1815, 537), (1873, 551), (1912, 555), (1928, 557), (1944, 559), (1960, 561), (1976, 563), (1992, 565), (2008, 567), (2024, 569), (2037, 571), (2051, 573), (2065, 575), (2098, 587), (2103, 597), (2104, 599), (2105, 601), (2106, 603), (3770, 0)],
  [(4140, 579), (4173, 577), (4220, 595), (4235, 593), (4265, 591), (4266, 553), (4273, 589), (1817, 537), (1875, 551), (1914, 555), (1930, 557), (1946, 559), (1962, 561), (1978, 563), (1994, 565), (2010, 567), (2026, 569), (2039, 571), (2053, 573), (2067, 575), (2097, 581), (2123, 597), (2124, 599), (2125, 601), (2126, 603), (3783, 0)],
  [(4230, 447), (4235, 593), (4265, 591), (4271, 583), (4273, 589), (4277, 585), (3021, 1665), (3023, 1667), (4229, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (3984, 749), (4024, 745), (4064, 729), (4081, 735), (4158, 607), (4173, 577), (4184, 373), (4189, 2603), (4191, 2595), (4207, 429), (4220, 595), (4230, 447), (4235, 593), (4238, 457), (4239, 467), (4249, 2729), (4251, 2725), (4253, 2723), (4255, 2721), (4257, 2711), (4259, 2709), (4261, 2715), (4265, 591), (4266, 553), (4271, 583), (4272, 2665), (4273, 589), (4277, 585), (4278, 1669), (4156, 529), (4205, 475), (4219, 481), (4233, 1666), (4222, 628), (4157, 497), (4160, 493), (4146, 495), (4210, 472), (2942, 1617), (2944, 1619), (2946, 1621), (2948, 1623), (2950, 1625), (2952, 1627), (2954, 1629), (3006, 1655), (3009, 1657), (3012, 1659), (3018, 1663), (3024, 1671), (4237, 2656), (2261, 645), (1715, 525), (4190, 2659), (3196, 2593), (3222, 2597), (3234, 2599), (3246, 2601), (3342, 2619), (3350, 2621), (3358, 2623), (3366, 2625), (3374, 2627), (4154, 718), (2337, 689), (2415, 709), (2435, 711), (2455, 713), (2475, 715), (2495, 717), (2517, 731), (2518, 733), (2520, 737), (2521, 739), (2522, 741), (2523, 743), (2525, 747), (2527, 751), (2528, 753), (2530, 757), (3800, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3963, 767), (3984, 749), (3993, 323), (4024, 745), (4061, 779), (4064, 729), (4076, 775), (4081, 735), (4084, 609), (4090, 463), (4109, 305), (4140, 579), (4158, 607), (4173, 577), (4184, 373), (4185, 761), (4207, 429), (4220, 595), (4230, 447), (4235, 593), (4238, 457), (4239, 467), (4265, 591), (4266, 553), (4271, 583), (4273, 589), (4277, 585), (2630, 771), (2633, 787), (2634, 789), (2635, 791), (2636, 793), (3026, 2515), (3052, 2527), (3055, 2533), (3057, 2537), (3059, 2541), (865, 245), (867, 249), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (4110, 316), (4129, 423), (4134, 431), (4135, 394), (4142, 479), (4205, 475), (4219, 481), (4143, 599), (4244, 550), (1177, 311), (1202, 319), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1356, 419), (1357, 421), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1371, 449), (1372, 451), (1373, 453), (1374, 455), (4210, 472), (1826, 541), (1841, 545), (1867, 569), (1876, 587), (1885, 605), (4052, 483), (1707, 485), (1708, 487), (1709, 489), (1715, 525), (4222, 628), (2184, 615), (2205, 619), (2230, 623), (2255, 631), (2256, 633), (2257, 635), (2258, 637), (2259, 639), (2260, 641), (2265, 677), (3798, 0)],
  [(3823, 1649), (3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3918, 2577), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3963, 767), (3984, 749), (3993, 323), (4024, 745), (4061, 779), (4064, 729), (4076, 775), (4081, 735), (4084, 609), (4090, 463), (4109, 305), (4140, 579), (4158, 607), (4173, 577), (4184, 373), (4185, 761), (4189, 2603), (4191, 2595), (4207, 429), (4220, 595), (4224, 2611), (4230, 447), (4235, 593), (4238, 457), (4239, 467), (4248, 2787), (4249, 2729), (4265, 591), (4266, 553), (4271, 583), (4272, 2665), (4273, 589), (4277, 585), (4280, 763), (3026, 2515), (3052, 2527), (3055, 2533), (3057, 2537), (3059, 2541), (865, 245), (867, 249), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (893, 301), (894, 303), (4110, 316), (4129, 423), (4134, 431), (4135, 394), (4142, 479), (4205, 475), (4219, 481), (3786, 2738), (4233, 1666), (4143, 599), (4244, 550), (1177, 311), (1202, 319), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1356, 419), (1357, 421), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1371, 449), (1372, 451), (1373, 453), (1374, 455), (4210, 472), (3583, 2757), (3585, 2763), (3586, 2765), (3587, 2767), (3588, 2769), (3589, 2771), (3590, 2773), (3599, 2791), (3600, 2793), (3601, 2795), (3602, 2797), (3603, 2799), (3604, 2801), (3605, 2803), (3606, 2807), (2944, 1619), (2946, 1621), (3006, 1655), (3009, 1657), (3012, 1659), (3018, 1663), (3023, 1669), (3024, 1671), (4237, 2656), (1826, 541), (1841, 545), (1867, 569), (1876, 587), (1885, 605), (4052, 483), (1707, 485), (1708, 487), (1709, 489), (1715, 525), (4190, 2659), (4225, 2651), (3196, 2593), (3222, 2597), (3234, 2599), (3246, 2601), (3272, 2605), (3322, 2613), (3328, 2615), (3334, 2617), (3342, 2619), (3350, 2621), (3358, 2623), (3366, 2625), (3374, 2627), (3376, 2629), (3377, 2631), (3379, 2633), (3386, 2635), (3391, 2639), (3392, 2641), (3393, 2643), (3394, 2645), (3395, 2647), (3396, 2649), (4222, 628), (3802, 812), (2184, 615), (2205, 619), (2230, 623), (2255, 631), (2256, 633), (2257, 635), (2258, 637), (2259, 639), (2260, 641), (2265, 677), (2671, 771), (2726, 787), (2735, 789), (2744, 791), (2753, 793), (3798, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (3963, 767), (3984, 749), (3993, 323), (4024, 745), (4061, 779), (4064, 729), (4076, 775), (4081, 735), (4084, 609), (4090, 463), (4109, 305), (4140, 579), (4158, 607), (4173, 577), (4184, 373), (4185, 761), (4207, 429), (4220, 595), (4230, 447), (4235, 593), (4238, 457), (4239, 467), (4265, 591), (4266, 553), (4271, 583), (4273, 589), (4277, 585), (4281, 828), (3026, 2515), (3052, 2527), (3055, 2533), (3057, 2537), (3059, 2541), (865, 245), (867, 249), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (893, 301), (894, 303), (4110, 316), (4129, 423), (4134, 431), (4135, 394), (4142, 479), (4205, 475), (4219, 481), (4143, 599), (4244, 550), (2674, 771), (2727, 787), (2736, 789), (2745, 791), (2754, 793), (1177, 311), (1202, 319), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1356, 419), (1357, 421), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1371, 449), (1372, 451), (1373, 453), (1374, 455), (4210, 472), (1826, 541), (1841, 545), (1867, 569), (1876, 587), (1883, 601), (1885, 605), (4052, 483), (1707, 485), (1708, 487), (1709, 489), (4222, 628), (2184, 615), (2205, 619), (2230, 623), (2255, 631), (2256, 633), (2257, 635), (2258, 637), (2259, 639), (2260, 641), (3803, 0)],
  [(3822, 2581), (3835, 2583), (3836, 2519), (3837, 2523), (3842, 2531), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3952, 261), (3953, 275), (3954, 293), (3955, 238), (3963, 767), (3984, 749), (3993, 323), (4024, 745), (4061, 779), (4064, 729), (4076, 775), (4081, 735), (4084, 609), (4090, 463), (4109, 305), (4140, 579), (4173, 577), (4183, 899), (4184, 373), (4185, 761), (4207, 429), (4220, 595), (4230, 447), (4235, 593), (4238, 457), (4239, 467), (4265, 591), (4266, 553), (4271, 583), (4273, 589), (4277, 585), (2772, 845), (2773, 849), (2774, 853), (2775, 857), (2776, 863), (2777, 865), (2778, 867), (2779, 869), (2780, 871), (2781, 873), (2782, 875), (2783, 877), (2784, 879), (2785, 881), (2786, 883), (2787, 885), (2788, 887), (2789, 889), (2790, 891), (2791, 893), (2792, 895), (2793, 897), (2795, 901), (2796, 903), (2797, 907), (3980, 733), (3026, 2515), (3052, 2527), (865, 245), (867, 249), (869, 253), (870, 255), (871, 257), (872, 259), (874, 263), (875, 265), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (3996, 739), (4110, 316), (4129, 423), (4134, 431), (4135, 394), (4142, 479), (4156, 529), (4205, 475), (4219, 481), (4143, 599), (4244, 550), (1177, 311), (1202, 319), (1206, 327), (1219, 377), (1220, 379), (1328, 389), (1345, 397), (1347, 401), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1355, 417), (1356, 419), (1357, 421), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1371, 449), (1372, 451), (4210, 472), (1826, 541), (1841, 545), (1861, 557), (1862, 559), (1863, 561), (1864, 563), (1865, 565), (1867, 569), (1876, 587), (1883, 601), (1718, 531), (4222, 628), (2184, 615), (2205, 619), (2230, 623), (2255, 631), (2267, 681), (2268, 683), (3805, 0)],
  [(3812, 1661), (4189, 2603), (4191, 2595), (4224, 2611), (4235, 593), (4248, 2787), (4249, 2729), (4251, 2725), (4265, 591), (4272, 2665), (4273, 589), (4278, 1669), (3786, 2738), (4233, 1666), (3583, 2757), (3584, 2759), (3585, 2763), (3586, 2765), (3587, 2767), (3588, 2769), (3589, 2771), (3590, 2773), (3598, 2789), (3599, 2791), (3600, 2793), (3601, 2795), (3602, 2797), (3603, 2799), (3606, 2807), (2946, 1621), (3006, 1655), (3009, 1657), (3012, 1659), (3018, 1663), (3024, 1671), (4237, 2656), (4190, 2659), (4227, 2637), (3196, 2593), (3222, 2597), (3234, 2599), (3246, 2601), (3272, 2605), (3288, 2607), (3322, 2613), (3328, 2615), (3334, 2617), (3342, 2619), (3350, 2621), (3358, 2623), (3366, 2625), (3374, 2627), (3376, 2629), (3377, 2631), (3379, 2633), (3386, 2635), (3391, 2639), (3392, 2641), (3393, 2643), (3394, 2645), (3395, 2647), (3809, 908), (2821, 863), (2851, 867), (2858, 869), (2878, 873), (2881, 875), (2884, 877), (2887, 879), (2900, 881), (2904, 883), (2912, 887), (2916, 889), (2935, 907), (3718, 0)],
  [(4189, 2603), (4191, 2595), (4248, 2787), (4249, 2729), (4272, 2665), (2817, 863), (2847, 867), (2854, 869), (2876, 873), (2931, 909), (3786, 2738), (3583, 2757), (3584, 2759), (3598, 2789), (3599, 2791), (3600, 2793), (3601, 2795), (3602, 2797), (3603, 2799), (3604, 2801), (3605, 2803), (3606, 2807), (3806, 0)],
  [(3812, 1661), (4189, 2603), (4191, 2595), (4248, 2787), (4249, 2729), (4251, 2725), (4272, 2665), (4285, 901), (3786, 2738), (3583, 2757), (3584, 2759), (3586, 2765), (3587, 2767), (3588, 2769), (3589, 2771), (3590, 2773), (3598, 2789), (3599, 2791), (3600, 2793), (3601, 2795), (3602, 2797), (3603, 2799), (3604, 2801), (3605, 2803), (3606, 2807), (3806, 872), (3807, 902), (2877, 0)],
  [(4235, 593), (4265, 591), (4273, 589), (4278, 1669), (4233, 1666), (2946, 1621), (2948, 1623), (2950, 1625), (2952, 1627), (2954, 1629), (2956, 1631), (2958, 1633), (3006, 1655), (3009, 1657), (3012, 1659), (3018, 1663), (3024, 1671), (4237, 2656), (4190, 2659), (4225, 2651), (4227, 2637), (3196, 2593), (3222, 2597), (3234, 2599), (3246, 2601), (3272, 2605), (3288, 2607), (3322, 2613), (3328, 2615), (3334, 2617), (3342, 2619), (3350, 2621), (3358, 2623), (3366, 2625), (3374, 2627), (3376, 2629), (3377, 2631), (3379, 2633), (3386, 2635), (3391, 2639), (3392, 2641), (3393, 2643), (3394, 2645), (3395, 2647), (3396, 2649), (4285, 901), (4286, 908), (2908, 885), (2934, 903), (4284, 0)],
  [(2818, 863), (2848, 867), (2855, 869), (4287, 0)],
  [(3812, 1661), (4189, 2603), (4191, 2595), (4224, 2611), (4235, 593), (4248, 2787), (4249, 2729), (4251, 2725), (4265, 591), (4272, 2665), (4273, 589), (4278, 1669), (4288, 903), (3786, 2738), (4233, 1666), (3583, 2757), (3584, 2759), (3585, 2763), (3586, 2765), (3587, 2767), (3588, 2769), (3589, 2771), (3590, 2773), (3598, 2789), (3599, 2791), (3600, 2793), (3601, 2795), (3602, 2797), (3603, 2799), (3606, 2807), (2946, 1621), (2948, 1623), (2950, 1625), (2952, 1627), (2954, 1629), (2956, 1631), (2958, 1633), (3006, 1655), (3009, 1657), (3012, 1659), (3018, 1663), (3024, 1671), (4237, 2656), (4190, 2659), (4225, 2651), (4227, 2637), (3196, 2593), (3222, 2597), (3234, 2599), (3246, 2601), (3272, 2605), (3288, 2607), (3322, 2613), (3328, 2615), (3334, 2617), (3342, 2619), (3350, 2621), (3358, 2623), (3366, 2625), (3374, 2627), (3376, 2629), (3377, 2631), (3379, 2633), (3386, 2635), (3391, 2639), (3392, 2641), (3393, 2643), (3394, 2645), (3395, 2647), (3396, 2649), (4285, 901), (3809, 908), (4284, 884), (2908, 0)],
  [(3812, 1661), (4189, 2603), (4191, 2595), (4224, 2611), (4248, 2787), (4249, 2729), (4251, 2725), (4272, 2665), (2869, 901), (2870, 903), (2873, 909), (3786, 2738), (3583, 2757), (3584, 2759), (3585, 2763), (3586, 2765), (3587, 2767), (3588, 2769), (3589, 2771), (3590, 2773), (3598, 2789), (3599, 2791), (3600, 2793), (3601, 2795), (3602, 2797), (3603, 2799), (3606, 2807), (3809, 0)],
  [(3812, 1661), (4061, 779), (4076, 775), (4081, 735), (4084, 609), (4090, 463), (4109, 305), (4140, 579), (4158, 607), (4173, 577), (4184, 373), (4185, 761), (4189, 2603), (4191, 2595), (4207, 429), (4220, 595), (4230, 447), (4235, 593), (4238, 457), (4239, 467), (4248, 2787), (4249, 2729), (4251, 2725), (4265, 591), (4266, 553), (4271, 583), (4272, 2665), (4273, 589), (4277, 585), (4110, 316), (4134, 431), (4135, 394), (4142, 479), (4205, 475), (4219, 481), (3786, 2738), (4233, 1666), (4143, 599), (4244, 550), (1177, 311), (1202, 319), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1356, 419), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1371, 449), (1372, 451), (1374, 455), (4210, 472), (3583, 2757), (3584, 2759), (3586, 2765), (3587, 2767), (3588, 2769), (3589, 2771), (3590, 2773), (3598, 2789), (3599, 2791), (3600, 2793), (3601, 2795), (3602, 2797), (3603, 2799), (3606, 2807), (2946, 1621), (2948, 1623), (3006, 1655), (3009, 1657), (3012, 1659), (3018, 1663), (3023, 1669), (3024, 1671), (4237, 2656), (1826, 541), (1841, 545), (1860, 555), (1861, 557), (1862, 559), (1863, 561), (1864, 563), (1865, 565), (1867, 569), (1876, 587), (1885, 605), (4052, 483), (1707, 485), (1708, 487), (1709, 489), (1715, 525), (4190, 2659), (4227, 2637), (3196, 2593), (3222, 2597), (3234, 2599), (3246, 2601), (3272, 2605), (3288, 2607), (3322, 2613), (3328, 2615), (3334, 2617), (3342, 2619), (3350, 2621), (3358, 2623), (3366, 2625), (3374, 2627), (3376, 2629), (3377, 2631), (3379, 2633), (3386, 2635), (3391, 2639), (3392, 2641), (3393, 2643), (3394, 2645), (3395, 2647), (4222, 628), (4279, 706), (2184, 615), (2205, 619), (2230, 623), (2255, 631), (2256, 633), (2257, 635), (2258, 637), (2259, 639), (2260, 641), (2261, 645), (2262, 647), (2263, 649), (2264, 651), (2265, 677), (2266, 679), (2267, 681), (2268, 683), (2353, 693), (2365, 697), (2377, 701), (2389, 709), (2390, 711), (2391, 713), (2392, 715), (2393, 717), (2394, 719), (2395, 721), (2396, 723), (2397, 725), (2398, 727), (2400, 731), (2401, 733), (2403, 737), (2404, 739), (2405, 741), (2406, 743), (2408, 747), (2410, 751), (2411, 753), (2412, 755), (2413, 757), (2414, 759), (4282, 784), (2657, 771), (2718, 829), (2721, 835), (4036, 905), (4283, 841), (4290, 871), (4289, 864), (2806, 863), (2832, 901), (2833, 903), (2836, 909), (3807, 0)]
]

def hintsAtPart24 : Array (List (ℕ × ℕ)) := #[
  [(3142, 2587), (3166, 2623), (3167, 2625), (3168, 2627), (3169, 2629), (3170, 2631), (3171, 2633), (3172, 2635), (3173, 2637), (3174, 2639), (3175, 2641), (3176, 2643), (3177, 2645), (3178, 2647), (3179, 2649), (3180, 2651), (3181, 2657), (3182, 2659), (3762, 0)],
  [(444, 93), (447, 95), (587, 123), (591, 125), (4246, 0)],
  [(4151, 109), (4177, 113), (4181, 99), (4187, 103), (4248, 2787), (4293, 149), (3777, 146), (398, 77), (411, 83), (424, 85), (443, 93), (446, 95), (586, 123), (590, 125), (593, 127), (596, 129), (599, 131), (602, 133), (605, 135), (608, 137), (611, 139), (614, 141), (617, 143), (3747, 0)],
  [(4181, 99), (4187, 103), (407, 83), (420, 85), (477, 101), (509, 105), (523, 107), (553, 125), (554, 127), (555, 129), (557, 133), (558, 135), (559, 137), (560, 139), (561, 141), (562, 143), (4174, 0)],
  [(397, 77), (440, 89), (585, 123), (598, 131), (620, 151), (3774, 0)],
  [(410, 83), (423, 85), (589, 125), (592, 127), (595, 129), (601, 133), (604, 135), (607, 137), (610, 139), (613, 141), (616, 143), (619, 149), (4296, 0)],
  [(4277, 585), (3405, 2661), (3503, 2735), (4276, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (4189, 2603), (4191, 2595), (4224, 2611), (4226, 2609), (4235, 593), (4249, 2729), (4251, 2725), (4253, 2723), (4255, 2721), (4257, 2711), (4259, 2709), (4261, 2715), (4265, 591), (4272, 2665), (4273, 589), (4277, 585), (4292, 2591), (4234, 1666), (4276, 2660), (3006, 1655), (3009, 1657), (3012, 1659), (3018, 1663), (3023, 1669), (3024, 1671), (4237, 2656), (3409, 2705), (3410, 2707), (3413, 2713), (3415, 2717), (3416, 2719), (3420, 2727), (3196, 2593), (3222, 2597), (3234, 2599), (3246, 2601), (3272, 2605), (3288, 2607), (3322, 2613), (3328, 2615), (3334, 2617), (3342, 2619), (3350, 2621), (3765, 0)],
  [(4220, 595), (4235, 593), (4265, 591), (4266, 553), (4273, 589), (4277, 585), (1815, 537), (1873, 551), (1912, 555), (1928, 557), (1944, 559), (1960, 561), (1976, 563), (1992, 565), (2008, 567), (2024, 569), (2037, 571), (2051, 573), (2065, 575), (2098, 587), (2103, 597), (2104, 599), (2105, 601), (2106, 603), (3770, 0)],
  [(3903, 159), (4096, 203), (4097, 195), (4182, 161), (642, 155), (676, 163), (798, 197), (804, 199), (808, 201), (831, 223), (832, 225), (833, 227), (3749, 0)],
  [(4096, 203), (4097, 195), (4098, 205), (4301, 207), (623, 155), (669, 191), (670, 193), (671, 197), (672, 199), (673, 201), (677, 223), (678, 225), (679, 227), (3731, 0)],
  [(4297, 145), (388, 77), (400, 83), (413, 85), (448, 117), (449, 119), (450, 123), (451, 125), (452, 127), (453, 129), (454, 131), (455, 133), (456, 135), (457, 137), (458, 139), (459, 141), (460, 143), (461, 147), (462, 149), (463, 151), (3733, 0)],
  [(4248, 2787), (3580, 2739), (3613, 2743), (3626, 2745), (3639, 2747), (3658, 2779), (3659, 2781), (3660, 2783), (3661, 2785), (3786, 0)],
  [(3835, 2583), (3915, 1641), (3919, 2516), (4248, 2787), (3025, 2511), (3026, 2515), (3065, 2553), (3789, 2740), (3607, 2745), (3608, 2747), (3609, 2779), (3610, 2783), (3611, 2785), (3786, 0)],
  [(4173, 577), (4184, 373), (4207, 429), (4220, 595), (4230, 447), (4235, 593), (4238, 457), (4239, 467), (4265, 591), (4266, 553), (4271, 583), (4273, 589), (4277, 585), (4300, 581), (1836, 541), (1851, 545), (1868, 551), (1907, 555), (1923, 557), (1939, 559), (1955, 561), (1971, 563), (1987, 565), (2003, 567), (2040, 587), (2045, 597), (2046, 599), (2047, 603), (4205, 475), (4219, 481), (4157, 497), (4160, 493), (4210, 472), (4159, 524), (1715, 0)],
  [(4173, 577), (4184, 373), (4207, 429), (4230, 447), (4235, 593), (4238, 457), (4239, 467), (4265, 591), (4271, 583), (4273, 589), (4277, 585), (4292, 2591), (4298, 2695), (4300, 581), (4306, 571), (4205, 475), (4219, 481), (4234, 1666), (4160, 493), (4210, 472), (4237, 2656), (1703, 477), (1707, 485), (1708, 487), (1709, 489), (1710, 491), (1715, 525), (1716, 527), (3358, 2623), (3366, 2625), (3374, 2627), (4172, 603), (4299, 2734), (3496, 2681), (3497, 2683), (3498, 2685), (3499, 2687), (3500, 2689), (3501, 2691), (3502, 2693), (3504, 2697), (3555, 2705), (3564, 2707), (3567, 2713), (3569, 2717), (3570, 2719), (4291, 0)],
  [(4096, 203), (4097, 195), (4098, 205), (4301, 207), (625, 155), (692, 191), (693, 193), (694, 197), (695, 199), (696, 201), (698, 223), (699, 225), (700, 227), (3731, 0)],
  [(4063, 165), (4095, 169), (4097, 195), (4165, 175), (4182, 161), (4302, 163), (698, 167), (715, 171), (722, 173), (3956, 0)],
  [(3812, 1661), (3823, 1649), (3824, 1647), (3903, 159), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (3957, 219), (4063, 165), (4095, 169), (4097, 195), (4165, 175), (4182, 161), (4302, 163), (3005, 1655), (3008, 1657), (3011, 1659), (3017, 1663), (3020, 1667), (3021, 1669), (3022, 1671), (4308, 167), (4163, 199), (4309, 223), (4162, 154), (627, 171), (628, 173), (630, 177), (631, 179), (632, 181), (633, 183), (634, 185), (635, 187), (636, 189), (637, 191), (638, 193), (3755, 0)],
  [(2637, 763), (2720, 785), (2729, 787), (2738, 789), (2747, 791), (2756, 793), (2758, 795), (2759, 797), (2760, 799), (2761, 801), (2762, 803), (2763, 805), (2764, 807), (2765, 809), (2766, 811), (2767, 813), (2768, 825), (2769, 827), (2770, 829), (2771, 831), (3720, 0)]
]

def hintsAtPart25 : Array (List (ℕ × ℕ)) := #[
  [(4173, 577), (4184, 373), (4207, 429), (4220, 595), (4230, 447), (4235, 593), (4238, 457), (4239, 467), (4265, 591), (4266, 553), (4271, 583), (4273, 589), (4277, 585), (4300, 581), (1838, 541), (1853, 545), (1870, 551), (1909, 555), (1925, 557), (1941, 559), (1957, 561), (1973, 563), (1989, 565), (2005, 567), (2068, 587), (2073, 597), (2074, 599), (2075, 603), (4205, 475), (4219, 481), (4157, 497), (4160, 493), (4210, 472), (4159, 524), (1715, 0)],
  [(4184, 373), (4207, 429), (4220, 595), (4230, 447), (4235, 593), (4238, 457), (4239, 467), (4265, 591), (4271, 583), (4273, 589), (4277, 585), (4300, 581), (1837, 541), (2004, 567), (2054, 587), (2059, 597), (2060, 599), (4205, 475), (4219, 481), (4157, 497), (4160, 493), (4146, 495), (4186, 0)],
  [(3823, 1649), (3824, 1647), (3915, 1641), (3916, 1643), (3917, 1651), (3920, 1645), (3921, 1653), (4311, 833), (4312, 575), (4313, 573), (4304, 2751), (4305, 2738), (3729, 1666), (3577, 2745), (3578, 2747), (3579, 2749), (3581, 2753), (3582, 2755), (3591, 2775), (3592, 2777), (3593, 2779), (3595, 2783), (3596, 2785), (3023, 1669), (4307, 2726), (4245, 0)],
  [(4295, 111), (4297, 145), (4303, 97), (479, 101), (510, 105), (524, 107), (586, 147), (587, 149), (3615, 2743), (3628, 2745), (3645, 2747), (3657, 2749), (3662, 2753), (3663, 2755), (3666, 2775), (3669, 2777), (3672, 2779), (4247, 0)],
  [(404, 83), (417, 85), (432, 89), (511, 125), (512, 127), (516, 135), (517, 137), (519, 141), (520, 143), (4175, 0)],
  [(4181, 99), (4187, 103), (4295, 111), (4297, 145), (4303, 97), (4316, 105), (4178, 89), (4294, 106), (393, 77), (527, 129), (528, 131), (535, 149), (3774, 0)],
  [(478, 117), (4180, 0)],
  [(4295, 111), (4297, 145), (4303, 97), (4316, 105), (4318, 101), (4294, 106), (4317, 132), (529, 0)],
  [(4295, 111), (4297, 145), (4303, 97), (4316, 105), (4319, 150), (491, 101), (536, 107), (4294, 0)],
  [(4151, 109), (4181, 99), (4187, 103), (4248, 2787), (4297, 145), (4303, 97), (4316, 105), (409, 83), (422, 85), (426, 87), (439, 89), (441, 91), (442, 93), (445, 95), (487, 101), (532, 107), (584, 123), (588, 125), (611, 147), (612, 149), (3781, 0)],
  [(415, 85), (478, 117), (480, 125), (486, 137), (487, 139), (488, 141), (489, 143), (4180, 0)],
  [(4248, 2787), (3600, 2739), (3619, 2743), (3633, 2745), (3650, 2747), (3676, 2779), (3687, 2781), (3695, 2783), (3699, 2785), (3786, 0)],
  [(4248, 2787), (3599, 2739), (3618, 2743), (3632, 2745), (3649, 2747), (3675, 2779), (3686, 2781), (3694, 2783), (3698, 2785), (3786, 0)],
  [(4248, 2787), (3604, 2739), (3623, 2743), (3637, 2745), (3654, 2747), (3680, 2779), (3691, 2781), (3697, 2783), (3703, 2785), (3786, 0)],
  [(4248, 2787), (4295, 111), (4297, 145), (4303, 97), (4316, 105), (4322, 101), (4323, 2793), (4324, 2791), (4325, 2801), (3786, 2780), (3657, 2749), (3659, 2751), (3662, 2753), (3663, 2755), (3664, 2771), (3665, 2773), (3666, 2775), (3669, 2777), (3685, 2789), (3688, 2795), (3689, 2797), (3690, 2799), (3692, 2803), (4315, 123), (4294, 106), (4321, 139), (405, 83), (418, 85), (525, 125), (526, 127), (530, 135), (531, 137), (533, 141), (534, 143), (4320, 0)],
  [(4248, 2787), (4323, 2793), (4324, 2791), (4325, 2801), (3578, 2739), (3640, 2771), (3641, 2773), (3642, 2775), (3643, 2777), (3644, 2779), (3645, 2781), (3646, 2783), (3647, 2785), (3648, 2789), (3651, 2795), (3652, 2797), (3653, 2799), (3655, 2803), (3780, 0)],
  [(4248, 2787), (4327, 2747), (3602, 2739), (3621, 2743), (3635, 2745), (3678, 2779), (3689, 2781), (3696, 2783), (3701, 2785), (3786, 0)],
  [(4248, 2787), (4323, 2793), (4324, 2791), (4325, 2801), (4327, 2747), (4328, 2797), (3577, 2739), (3625, 2749), (3626, 2751), (3627, 2779), (3628, 2781), (3629, 2783), (3630, 2785), (3631, 2789), (3634, 2795), (3636, 2799), (3638, 2803), (3779, 0)],
  [(4248, 2787), (4323, 2793), (4324, 2791), (4325, 2801), (4327, 2747), (4328, 2797), (4329, 2745), (4326, 2742), (3612, 2749), (3613, 2751), (3615, 2781), (3617, 2789), (3620, 2795), (3622, 2799), (3624, 2803), (3779, 0)],
  [(4323, 2793), (4324, 2791), (4325, 2801), (4328, 2797), (4330, 2784), (3667, 2775), (3670, 2777), (3683, 2781), (3700, 2795), (3702, 2799), (3704, 2803), (3782, 0)]
]

def hintsAtPart26 : Array (List (ℕ × ℕ)) := #[
  [(4235, 593), (4265, 591), (4273, 589), (4331, 2738), (4234, 1666), (3576, 2743), (3594, 2781), (2937, 1597), (2939, 1603), (3024, 1671), (4314, 0)],
  [(3917, 1651), (3920, 1645), (3921, 1653), (4165, 175), (4182, 161), (4302, 163), (4332, 1664), (3005, 1655), (3008, 1657), (3011, 1659), (3017, 1663), (3020, 1667), (3021, 1669), (3022, 1671), (4308, 167), (3902, 225), (4310, 226), (645, 155), (717, 171), (724, 173), (4164, 0)],
  [(3828, 2539), (3836, 2519), (3837, 2523), (3840, 2535), (3842, 2531), (3843, 2545), (3919, 2516), (3931, 299), (3946, 277), (3949, 241), (3950, 279), (3953, 275), (3954, 293), (3955, 238), (4090, 463), (4107, 339), (4109, 305), (4140, 579), (4158, 607), (4173, 577), (4184, 373), (4207, 429), (4220, 595), (4230, 447), (4235, 593), (4238, 457), (4239, 467), (4265, 591), (4271, 583), (4273, 589), (4277, 585), (4300, 581), (4306, 571), (4312, 575), (4313, 573), (4333, 566), (3026, 2515), (3053, 2529), (3055, 2533), (3057, 2537), (3059, 2541), (3060, 2543), (865, 245), (866, 247), (876, 267), (877, 269), (878, 271), (879, 273), (883, 281), (884, 283), (885, 285), (886, 287), (887, 289), (888, 291), (890, 295), (891, 297), (893, 301), (894, 303), (4110, 316), (4129, 423), (4134, 431), (4135, 394), (4142, 479), (4205, 475), (4219, 481), (1834, 541), (1849, 545), (1866, 551), (2011, 587), (2017, 599), (2018, 601), (2019, 603), (2020, 605), (1177, 311), (1202, 319), (1205, 325), (1206, 327), (1207, 329), (1208, 331), (1209, 333), (1210, 335), (1211, 337), (1213, 341), (1214, 343), (1219, 377), (1220, 379), (1328, 389), (1345, 397), (1346, 399), (1347, 401), (1348, 403), (1349, 405), (1350, 407), (1351, 409), (1352, 411), (1353, 413), (1354, 415), (1356, 419), (1357, 421), (1359, 425), (1360, 427), (1363, 433), (1364, 435), (1365, 437), (1366, 439), (1367, 441), (1368, 443), (1369, 445), (1371, 449), (1372, 451), (1373, 453), (1374, 455), (4160, 493), (4210, 472), (4052, 483), (1703, 477), (1707, 485), (1708, 487), (1709, 489), (1710, 491), (3766, 0)],
  [(4235, 593), (4265, 591), (4271, 583), (4273, 589), (4277, 585), (4300, 581), (2129, 587), (4208, 0)],
  [(4248, 2787), (4323, 2793), (4324, 2791), (4325, 2801), (4327, 2747), (4328, 2797), (4329, 2745), (4335, 597), (4334, 2778), (3593, 2739), (3614, 2743), (3656, 2749), (3658, 2751), (3672, 2781), (3673, 2785), (3677, 2795), (3679, 2799), (3681, 2803), (3776, 0)],
  [(3835, 2583), (3915, 1641), (3919, 2516), (4336, 2782), (2936, 1597), (2938, 1603), (3022, 1671), (3025, 2511), (3026, 2515), (3065, 2553), (3595, 2739), (3610, 2741), (3616, 2743), (3682, 2781), (3789, 0)],
  [(3835, 2583), (3915, 1641), (3919, 2516), (4235, 593), (4265, 591), (4271, 583), (4273, 589), (4277, 585), (4300, 581), (4336, 2782), (4337, 1665), (3025, 2511), (3026, 2515), (3065, 2553), (3595, 2739), (3610, 2741), (3616, 2743), (3682, 2781), (4231, 1666), (2937, 1597), (2939, 1603), (3024, 1671), (3789, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 4072 then (if i < 3932 then (if i < 3872 then (if i < 3832 then hintsAtPart0[i-3812]?.getD [] else (if i < 3852 then hintsAtPart1[i-3832]?.getD [] else hintsAtPart2[i-3852]?.getD [])) else (if i < 3892 then hintsAtPart3[i-3872]?.getD [] else (if i < 3912 then hintsAtPart4[i-3892]?.getD [] else hintsAtPart5[i-3912]?.getD []))) else (if i < 3992 then (if i < 3952 then hintsAtPart6[i-3932]?.getD [] else (if i < 3972 then hintsAtPart7[i-3952]?.getD [] else hintsAtPart8[i-3972]?.getD [])) else (if i < 4032 then (if i < 4012 then hintsAtPart9[i-3992]?.getD [] else hintsAtPart10[i-4012]?.getD []) else (if i < 4052 then hintsAtPart11[i-4032]?.getD [] else hintsAtPart12[i-4052]?.getD [])))) else (if i < 4212 then (if i < 4132 then (if i < 4092 then hintsAtPart13[i-4072]?.getD [] else (if i < 4112 then hintsAtPart14[i-4092]?.getD [] else hintsAtPart15[i-4112]?.getD [])) else (if i < 4172 then (if i < 4152 then hintsAtPart16[i-4132]?.getD [] else hintsAtPart17[i-4152]?.getD []) else (if i < 4192 then hintsAtPart18[i-4172]?.getD [] else hintsAtPart19[i-4192]?.getD []))) else (if i < 4272 then (if i < 4232 then hintsAtPart20[i-4212]?.getD [] else (if i < 4252 then hintsAtPart21[i-4232]?.getD [] else hintsAtPart22[i-4252]?.getD [])) else (if i < 4312 then (if i < 4292 then hintsAtPart23[i-4272]?.getD [] else hintsAtPart24[i-4292]?.getD []) else (if i < 4332 then hintsAtPart25[i-4312]?.getD [] else hintsAtPart26[i-4332]?.getD [])))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (3812+i)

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
theorem allSeedsChunk3744 : (List.range' 3744 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3760 : (List.range' 3760 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3776 : (List.range' 3776 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3792 : (List.range' 3792 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3808 : (List.range' 3808 4).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 3812) : testSeed i = true := by
  have partition : List.range 3812 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 16) ++ (List.range' 752 16) ++ (List.range' 768 16) ++ (List.range' 784 16) ++ (List.range' 800 16) ++ (List.range' 816 16) ++ (List.range' 832 16) ++ (List.range' 848 16) ++ (List.range' 864 16) ++ (List.range' 880 16) ++ (List.range' 896 16) ++ (List.range' 912 16) ++ (List.range' 928 16) ++ (List.range' 944 16) ++ (List.range' 960 16) ++ (List.range' 976 16) ++ (List.range' 992 16) ++ (List.range' 1008 16) ++ (List.range' 1024 16) ++ (List.range' 1040 16) ++ (List.range' 1056 16) ++ (List.range' 1072 16) ++ (List.range' 1088 16) ++ (List.range' 1104 16) ++ (List.range' 1120 16) ++ (List.range' 1136 16) ++ (List.range' 1152 16) ++ (List.range' 1168 16) ++ (List.range' 1184 16) ++ (List.range' 1200 16) ++ (List.range' 1216 16) ++ (List.range' 1232 16) ++ (List.range' 1248 16) ++ (List.range' 1264 16) ++ (List.range' 1280 16) ++ (List.range' 1296 16) ++ (List.range' 1312 16) ++ (List.range' 1328 16) ++ (List.range' 1344 16) ++ (List.range' 1360 16) ++ (List.range' 1376 16) ++ (List.range' 1392 16) ++ (List.range' 1408 16) ++ (List.range' 1424 16) ++ (List.range' 1440 16) ++ (List.range' 1456 16) ++ (List.range' 1472 16) ++ (List.range' 1488 16) ++ (List.range' 1504 16) ++ (List.range' 1520 16) ++ (List.range' 1536 16) ++ (List.range' 1552 16) ++ (List.range' 1568 16) ++ (List.range' 1584 16) ++ (List.range' 1600 16) ++ (List.range' 1616 16) ++ (List.range' 1632 16) ++ (List.range' 1648 16) ++ (List.range' 1664 16) ++ (List.range' 1680 16) ++ (List.range' 1696 16) ++ (List.range' 1712 16) ++ (List.range' 1728 16) ++ (List.range' 1744 16) ++ (List.range' 1760 16) ++ (List.range' 1776 16) ++ (List.range' 1792 16) ++ (List.range' 1808 16) ++ (List.range' 1824 16) ++ (List.range' 1840 16) ++ (List.range' 1856 16) ++ (List.range' 1872 16) ++ (List.range' 1888 16) ++ (List.range' 1904 16) ++ (List.range' 1920 16) ++ (List.range' 1936 16) ++ (List.range' 1952 16) ++ (List.range' 1968 16) ++ (List.range' 1984 16) ++ (List.range' 2000 16) ++ (List.range' 2016 16) ++ (List.range' 2032 16) ++ (List.range' 2048 16) ++ (List.range' 2064 16) ++ (List.range' 2080 16) ++ (List.range' 2096 16) ++ (List.range' 2112 16) ++ (List.range' 2128 16) ++ (List.range' 2144 16) ++ (List.range' 2160 16) ++ (List.range' 2176 16) ++ (List.range' 2192 16) ++ (List.range' 2208 16) ++ (List.range' 2224 16) ++ (List.range' 2240 16) ++ (List.range' 2256 16) ++ (List.range' 2272 16) ++ (List.range' 2288 16) ++ (List.range' 2304 16) ++ (List.range' 2320 16) ++ (List.range' 2336 16) ++ (List.range' 2352 16) ++ (List.range' 2368 16) ++ (List.range' 2384 16) ++ (List.range' 2400 16) ++ (List.range' 2416 16) ++ (List.range' 2432 16) ++ (List.range' 2448 16) ++ (List.range' 2464 16) ++ (List.range' 2480 16) ++ (List.range' 2496 16) ++ (List.range' 2512 16) ++ (List.range' 2528 16) ++ (List.range' 2544 16) ++ (List.range' 2560 16) ++ (List.range' 2576 16) ++ (List.range' 2592 16) ++ (List.range' 2608 16) ++ (List.range' 2624 16) ++ (List.range' 2640 16) ++ (List.range' 2656 16) ++ (List.range' 2672 16) ++ (List.range' 2688 16) ++ (List.range' 2704 16) ++ (List.range' 2720 16) ++ (List.range' 2736 16) ++ (List.range' 2752 16) ++ (List.range' 2768 16) ++ (List.range' 2784 16) ++ (List.range' 2800 16) ++ (List.range' 2816 16) ++ (List.range' 2832 16) ++ (List.range' 2848 16) ++ (List.range' 2864 16) ++ (List.range' 2880 16) ++ (List.range' 2896 16) ++ (List.range' 2912 16) ++ (List.range' 2928 16) ++ (List.range' 2944 16) ++ (List.range' 2960 16) ++ (List.range' 2976 16) ++ (List.range' 2992 16) ++ (List.range' 3008 16) ++ (List.range' 3024 16) ++ (List.range' 3040 16) ++ (List.range' 3056 16) ++ (List.range' 3072 16) ++ (List.range' 3088 16) ++ (List.range' 3104 16) ++ (List.range' 3120 16) ++ (List.range' 3136 16) ++ (List.range' 3152 16) ++ (List.range' 3168 16) ++ (List.range' 3184 16) ++ (List.range' 3200 16) ++ (List.range' 3216 16) ++ (List.range' 3232 16) ++ (List.range' 3248 16) ++ (List.range' 3264 16) ++ (List.range' 3280 16) ++ (List.range' 3296 16) ++ (List.range' 3312 16) ++ (List.range' 3328 16) ++ (List.range' 3344 16) ++ (List.range' 3360 16) ++ (List.range' 3376 16) ++ (List.range' 3392 16) ++ (List.range' 3408 16) ++ (List.range' 3424 16) ++ (List.range' 3440 16) ++ (List.range' 3456 16) ++ (List.range' 3472 16) ++ (List.range' 3488 16) ++ (List.range' 3504 16) ++ (List.range' 3520 16) ++ (List.range' 3536 16) ++ (List.range' 3552 16) ++ (List.range' 3568 16) ++ (List.range' 3584 16) ++ (List.range' 3600 16) ++ (List.range' 3616 16) ++ (List.range' 3632 16) ++ (List.range' 3648 16) ++ (List.range' 3664 16) ++ (List.range' 3680 16) ++ (List.range' 3696 16) ++ (List.range' 3712 16) ++ (List.range' 3728 16) ++ (List.range' 3744 16) ++ (List.range' 3760 16) ++ (List.range' 3776 16) ++ (List.range' 3792 16) ++ (List.range' 3808 4) := by decide +kernel
  have all : (List.range 3812).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720, allSeedsChunk736, allSeedsChunk752, allSeedsChunk768, allSeedsChunk784, allSeedsChunk800, allSeedsChunk816, allSeedsChunk832, allSeedsChunk848, allSeedsChunk864, allSeedsChunk880, allSeedsChunk896, allSeedsChunk912, allSeedsChunk928, allSeedsChunk944, allSeedsChunk960, allSeedsChunk976, allSeedsChunk992, allSeedsChunk1008, allSeedsChunk1024, allSeedsChunk1040, allSeedsChunk1056, allSeedsChunk1072, allSeedsChunk1088, allSeedsChunk1104, allSeedsChunk1120, allSeedsChunk1136, allSeedsChunk1152, allSeedsChunk1168, allSeedsChunk1184, allSeedsChunk1200, allSeedsChunk1216, allSeedsChunk1232, allSeedsChunk1248, allSeedsChunk1264, allSeedsChunk1280, allSeedsChunk1296, allSeedsChunk1312, allSeedsChunk1328, allSeedsChunk1344, allSeedsChunk1360, allSeedsChunk1376, allSeedsChunk1392, allSeedsChunk1408, allSeedsChunk1424, allSeedsChunk1440, allSeedsChunk1456, allSeedsChunk1472, allSeedsChunk1488, allSeedsChunk1504, allSeedsChunk1520, allSeedsChunk1536, allSeedsChunk1552, allSeedsChunk1568, allSeedsChunk1584, allSeedsChunk1600, allSeedsChunk1616, allSeedsChunk1632, allSeedsChunk1648, allSeedsChunk1664, allSeedsChunk1680, allSeedsChunk1696, allSeedsChunk1712, allSeedsChunk1728, allSeedsChunk1744, allSeedsChunk1760, allSeedsChunk1776, allSeedsChunk1792, allSeedsChunk1808, allSeedsChunk1824, allSeedsChunk1840, allSeedsChunk1856, allSeedsChunk1872, allSeedsChunk1888, allSeedsChunk1904, allSeedsChunk1920, allSeedsChunk1936, allSeedsChunk1952, allSeedsChunk1968, allSeedsChunk1984, allSeedsChunk2000, allSeedsChunk2016, allSeedsChunk2032, allSeedsChunk2048, allSeedsChunk2064, allSeedsChunk2080, allSeedsChunk2096, allSeedsChunk2112, allSeedsChunk2128, allSeedsChunk2144, allSeedsChunk2160, allSeedsChunk2176, allSeedsChunk2192, allSeedsChunk2208, allSeedsChunk2224, allSeedsChunk2240, allSeedsChunk2256, allSeedsChunk2272, allSeedsChunk2288, allSeedsChunk2304, allSeedsChunk2320, allSeedsChunk2336, allSeedsChunk2352, allSeedsChunk2368, allSeedsChunk2384, allSeedsChunk2400, allSeedsChunk2416, allSeedsChunk2432, allSeedsChunk2448, allSeedsChunk2464, allSeedsChunk2480, allSeedsChunk2496, allSeedsChunk2512, allSeedsChunk2528, allSeedsChunk2544, allSeedsChunk2560, allSeedsChunk2576, allSeedsChunk2592, allSeedsChunk2608, allSeedsChunk2624, allSeedsChunk2640, allSeedsChunk2656, allSeedsChunk2672, allSeedsChunk2688, allSeedsChunk2704, allSeedsChunk2720, allSeedsChunk2736, allSeedsChunk2752, allSeedsChunk2768, allSeedsChunk2784, allSeedsChunk2800, allSeedsChunk2816, allSeedsChunk2832, allSeedsChunk2848, allSeedsChunk2864, allSeedsChunk2880, allSeedsChunk2896, allSeedsChunk2912, allSeedsChunk2928, allSeedsChunk2944, allSeedsChunk2960, allSeedsChunk2976, allSeedsChunk2992, allSeedsChunk3008, allSeedsChunk3024, allSeedsChunk3040, allSeedsChunk3056, allSeedsChunk3072, allSeedsChunk3088, allSeedsChunk3104, allSeedsChunk3120, allSeedsChunk3136, allSeedsChunk3152, allSeedsChunk3168, allSeedsChunk3184, allSeedsChunk3200, allSeedsChunk3216, allSeedsChunk3232, allSeedsChunk3248, allSeedsChunk3264, allSeedsChunk3280, allSeedsChunk3296, allSeedsChunk3312, allSeedsChunk3328, allSeedsChunk3344, allSeedsChunk3360, allSeedsChunk3376, allSeedsChunk3392, allSeedsChunk3408, allSeedsChunk3424, allSeedsChunk3440, allSeedsChunk3456, allSeedsChunk3472, allSeedsChunk3488, allSeedsChunk3504, allSeedsChunk3520, allSeedsChunk3536, allSeedsChunk3552, allSeedsChunk3568, allSeedsChunk3584, allSeedsChunk3600, allSeedsChunk3616, allSeedsChunk3632, allSeedsChunk3648, allSeedsChunk3664, allSeedsChunk3680, allSeedsChunk3696, allSeedsChunk3712, allSeedsChunk3728, allSeedsChunk3744, allSeedsChunk3760, allSeedsChunk3776, allSeedsChunk3792, allSeedsChunk3808]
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
theorem allRupChunk516 : (List.range' 516 11).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 527) : testRup i = true := by
  have partition : List.range 527 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 12) ++ (List.range' 180 12) ++ (List.range' 192 12) ++ (List.range' 204 12) ++ (List.range' 216 12) ++ (List.range' 228 12) ++ (List.range' 240 12) ++ (List.range' 252 12) ++ (List.range' 264 12) ++ (List.range' 276 12) ++ (List.range' 288 12) ++ (List.range' 300 12) ++ (List.range' 312 12) ++ (List.range' 324 12) ++ (List.range' 336 12) ++ (List.range' 348 12) ++ (List.range' 360 12) ++ (List.range' 372 12) ++ (List.range' 384 12) ++ (List.range' 396 12) ++ (List.range' 408 12) ++ (List.range' 420 12) ++ (List.range' 432 12) ++ (List.range' 444 12) ++ (List.range' 456 12) ++ (List.range' 468 12) ++ (List.range' 480 12) ++ (List.range' 492 12) ++ (List.range' 504 12) ++ (List.range' 516 11) := by decide +kernel
  have all : (List.range 527).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168, allRupChunk180, allRupChunk192, allRupChunk204, allRupChunk216, allRupChunk228, allRupChunk240, allRupChunk252, allRupChunk264, allRupChunk276, allRupChunk288, allRupChunk300, allRupChunk312, allRupChunk324, allRupChunk336, allRupChunk348, allRupChunk360, allRupChunk372, allRupChunk384, allRupChunk396, allRupChunk408, allRupChunk420, allRupChunk432, allRupChunk444, allRupChunk456, allRupChunk468, allRupChunk480, allRupChunk492, allRupChunk504, allRupChunk516]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 3812 4338 allSeeds
  · intro j lo hi
    have check := allRup (j-3812) (by omega)
    have e : 3812+(j-3812) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31293_aux

theorem PEqualNP.Outside.L_lib_31293 :
    let N : List (List ℕ) := [[1, 3], [2, 22], [0, 34], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 2], [2, 23], [0, 24], [2, 25], [0, 26], [2, 27], [0, 28], [2, 29], [0, 30], [2, 31], [0, 32], [2, 33], [0, 2], [0, 35], [1, 36], [0, 37], [0, 1]]
    ∀ M : List (List ℕ), M.length = 38 →
      (∀ v : ℕ, v < 38 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 38 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 37 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31293_aux.verified M hM
