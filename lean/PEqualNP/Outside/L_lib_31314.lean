import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31314_aux
def base : List (List ℕ) := [[1, 3], [2, 11], [0, 19], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 2], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 36], [1, 37], [0, 38], [1, 39], [0, 1]]
def n : ℕ := 40
def s : ℕ := 31
def t : ℕ := 35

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
  [5, 9],
  [5, 11],
  [5, 13],
  [5, 15],
  [5, 17],
  [5, 21],
  [5, 23],
  [5, 25],
  [5, 27],
  [5, 29],
  [5, 31],
  [5, 33],
  [5, 35],
  [5, 37],
  [5, 61],
  [5, 63],
  [5, 65],
  [5, 67],
  [5, 69],
  [9, 11]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [9, 13],
  [9, 15],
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
  [9, 51]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [9, 53],
  [9, 55],
  [9, 57],
  [9, 59],
  [9, 61],
  [9, 63],
  [9, 65],
  [9, 67],
  [9, 69],
  [9, 71],
  [9, 73],
  [9, 75],
  [9, 77],
  [9, 79],
  [11, 13],
  [11, 15],
  [11, 17],
  [11, 19],
  [11, 21],
  [11, 23]
]

def rowsAtPart3 : Array (List ℕ) := #[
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
  [11, 53],
  [11, 55],
  [11, 57],
  [11, 59],
  [11, 61],
  [11, 63]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [11, 65],
  [11, 67],
  [11, 69],
  [11, 71],
  [11, 73],
  [11, 75],
  [11, 77],
  [11, 79],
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
  [13, 41]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [13, 61],
  [13, 63],
  [13, 65],
  [13, 67],
  [13, 69],
  [13, 77],
  [13, 79],
  [15, 19],
  [15, 21],
  [15, 23],
  [15, 25],
  [15, 27],
  [15, 29],
  [15, 31],
  [15, 33],
  [15, 35],
  [15, 37],
  [15, 39],
  [15, 41],
  [15, 61]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [15, 63],
  [15, 65],
  [15, 67],
  [15, 69],
  [15, 77],
  [15, 79],
  [17, 21],
  [17, 23],
  [17, 25],
  [17, 27],
  [17, 29],
  [17, 31],
  [17, 33],
  [17, 35],
  [17, 37],
  [17, 39],
  [17, 41],
  [17, 61],
  [17, 63],
  [17, 65]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [17, 67],
  [17, 69],
  [17, 77],
  [17, 79],
  [19, 23],
  [19, 25],
  [19, 27],
  [19, 29],
  [19, 31],
  [19, 33],
  [19, 35],
  [19, 37],
  [19, 39],
  [19, 41],
  [19, 61],
  [19, 63],
  [19, 65],
  [19, 67],
  [19, 69],
  [19, 79]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [21, 23],
  [21, 25],
  [21, 27],
  [21, 29],
  [21, 31],
  [21, 33],
  [21, 35],
  [21, 37],
  [21, 39],
  [21, 41],
  [21, 61],
  [21, 63],
  [21, 65],
  [21, 67],
  [21, 69],
  [21, 77],
  [21, 79],
  [23, 33],
  [23, 35],
  [23, 39]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [23, 41],
  [23, 43],
  [23, 45],
  [23, 47],
  [23, 49],
  [23, 51],
  [23, 53],
  [23, 55],
  [23, 57],
  [23, 59],
  [23, 61],
  [23, 69],
  [23, 71],
  [23, 73],
  [23, 75],
  [23, 77],
  [23, 79],
  [25, 33],
  [25, 35],
  [25, 39]
]

def rowsAtPart10 : Array (List ℕ) := #[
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
  [25, 61],
  [25, 69],
  [25, 71],
  [25, 73],
  [25, 75],
  [25, 77],
  [25, 79],
  [27, 33],
  [27, 35],
  [27, 39]
]

def rowsAtPart11 : Array (List ℕ) := #[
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
  [27, 69],
  [27, 71],
  [27, 73],
  [27, 75],
  [27, 77],
  [27, 79],
  [29, 33],
  [29, 35],
  [29, 39]
]

def rowsAtPart12 : Array (List ℕ) := #[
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
  [29, 69],
  [29, 71],
  [29, 73],
  [29, 75],
  [29, 77],
  [29, 79],
  [31, 33],
  [31, 35],
  [31, 39]
]

def rowsAtPart13 : Array (List ℕ) := #[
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
  [31, 69],
  [31, 71],
  [31, 73],
  [31, 75],
  [31, 77],
  [31, 79],
  [33, 39],
  [33, 41],
  [33, 77]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [33, 79],
  [35, 39],
  [35, 41],
  [35, 77],
  [35, 79],
  [37, 39],
  [37, 41],
  [37, 45],
  [37, 47],
  [37, 49],
  [37, 51],
  [37, 53],
  [37, 55],
  [37, 57],
  [37, 71],
  [37, 73],
  [37, 75],
  [37, 77],
  [37, 79],
  [39, 61]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [39, 63],
  [39, 65],
  [39, 67],
  [39, 69],
  [41, 61],
  [41, 63],
  [41, 65],
  [41, 67],
  [41, 69],
  [41, 77],
  [43, 61],
  [43, 63],
  [43, 65],
  [45, 61],
  [45, 63],
  [45, 65],
  [47, 61],
  [47, 63],
  [47, 65],
  [49, 61]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [49, 63],
  [49, 65],
  [51, 61],
  [51, 63],
  [51, 65],
  [53, 61],
  [53, 63],
  [53, 65],
  [55, 61],
  [55, 63],
  [55, 65],
  [57, 61],
  [57, 63],
  [57, 65],
  [59, 63],
  [59, 65],
  [61, 63],
  [61, 65],
  [61, 69],
  [61, 71]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [61, 73],
  [61, 75],
  [61, 77],
  [61, 79],
  [63, 69],
  [63, 71],
  [63, 73],
  [63, 75],
  [63, 77],
  [63, 79],
  [65, 69],
  [65, 71],
  [65, 73],
  [65, 75],
  [65, 77],
  [65, 79],
  [67, 77],
  [67, 79],
  [69, 77],
  [69, 79]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [167, 169],
  [167, 171],
  [167, 173],
  [167, 175],
  [167, 177],
  [167, 189],
  [167, 191],
  [167, 193],
  [167, 195],
  [167, 197],
  [167, 201],
  [167, 203],
  [167, 219],
  [167, 221],
  [167, 223],
  [167, 225],
  [167, 227],
  [167, 239],
  [169, 171],
  [169, 173]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [169, 175],
  [169, 177],
  [169, 179],
  [169, 181],
  [169, 193],
  [169, 195],
  [169, 197],
  [169, 201],
  [169, 203],
  [169, 219],
  [169, 221],
  [169, 223],
  [169, 225],
  [169, 227],
  [169, 239],
  [171, 173],
  [171, 175],
  [171, 177],
  [171, 179],
  [171, 181]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [171, 183],
  [171, 185],
  [171, 187],
  [171, 189],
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
  [171, 227],
  [171, 231],
  [171, 233],
  [171, 235],
  [171, 237],
  [171, 239]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [173, 175],
  [173, 177],
  [173, 179],
  [173, 181],
  [173, 183],
  [173, 185],
  [173, 187],
  [173, 189],
  [173, 201],
  [173, 203],
  [173, 205],
  [173, 207],
  [173, 209],
  [173, 211],
  [173, 213],
  [173, 215],
  [173, 217],
  [173, 219],
  [173, 227],
  [173, 231]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [173, 233],
  [173, 235],
  [173, 237],
  [173, 239],
  [175, 177],
  [175, 179],
  [175, 181],
  [175, 189],
  [175, 191],
  [175, 193],
  [175, 195],
  [175, 197],
  [175, 201],
  [175, 203],
  [175, 219],
  [175, 221],
  [175, 223],
  [175, 225],
  [175, 227],
  [175, 239]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [177, 179],
  [177, 181],
  [177, 183],
  [177, 185],
  [177, 187],
  [177, 189],
  [177, 193],
  [177, 195],
  [177, 197],
  [177, 201],
  [177, 203],
  [177, 205],
  [177, 207],
  [177, 209],
  [177, 211],
  [177, 213],
  [177, 215],
  [177, 217],
  [177, 219],
  [177, 221]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [177, 223],
  [177, 225],
  [177, 227],
  [177, 231],
  [177, 233],
  [177, 235],
  [177, 237],
  [177, 239],
  [179, 191],
  [179, 193],
  [179, 195],
  [179, 197],
  [179, 221],
  [179, 223],
  [179, 225],
  [179, 227],
  [179, 239],
  [181, 189],
  [181, 191],
  [181, 193]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [181, 195],
  [181, 197],
  [181, 219],
  [181, 221],
  [181, 223],
  [181, 225],
  [181, 227],
  [181, 239],
  [183, 191],
  [183, 193],
  [183, 195],
  [183, 197],
  [183, 221],
  [183, 223],
  [183, 225],
  [183, 227],
  [185, 191],
  [185, 193],
  [185, 195],
  [185, 197]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [185, 221],
  [185, 223],
  [185, 225],
  [185, 227],
  [187, 191],
  [187, 193],
  [187, 195],
  [187, 197],
  [187, 221],
  [187, 223],
  [187, 225],
  [187, 227],
  [189, 193],
  [189, 195],
  [189, 197],
  [189, 221],
  [189, 223],
  [189, 225],
  [189, 227],
  [189, 239]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [191, 205],
  [191, 207],
  [191, 209],
  [191, 211],
  [191, 213],
  [191, 215],
  [191, 217],
  [191, 229],
  [191, 231],
  [191, 233],
  [191, 235],
  [191, 237],
  [191, 239],
  [193, 201],
  [193, 203],
  [193, 205],
  [193, 207],
  [193, 209],
  [193, 211],
  [193, 213]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [193, 215],
  [193, 217],
  [193, 219],
  [193, 229],
  [193, 231],
  [193, 233],
  [193, 235],
  [193, 237],
  [193, 239],
  [195, 201],
  [195, 203],
  [195, 205],
  [195, 207],
  [195, 209],
  [195, 211],
  [195, 213],
  [195, 215],
  [195, 217],
  [195, 219],
  [195, 229]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [195, 231],
  [195, 233],
  [195, 235],
  [195, 237],
  [195, 239],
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
  [197, 229],
  [197, 231],
  [197, 233],
  [197, 235],
  [197, 237]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [197, 239],
  [201, 219],
  [201, 221],
  [201, 223],
  [201, 225],
  [201, 227],
  [201, 239],
  [203, 219],
  [203, 221],
  [203, 223],
  [203, 225],
  [203, 227],
  [203, 239],
  [205, 221],
  [205, 223],
  [205, 225],
  [205, 227],
  [207, 221],
  [207, 223],
  [207, 225]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [207, 227],
  [209, 221],
  [209, 223],
  [209, 225],
  [209, 227],
  [211, 221],
  [211, 223],
  [211, 225],
  [211, 227],
  [213, 221],
  [213, 223],
  [213, 225],
  [213, 227],
  [215, 221],
  [215, 223],
  [215, 225],
  [215, 227],
  [217, 221],
  [217, 223],
  [217, 225]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [217, 227],
  [219, 223],
  [219, 225],
  [219, 227],
  [219, 239],
  [221, 229],
  [221, 231],
  [221, 233],
  [221, 235],
  [221, 237],
  [221, 239],
  [223, 229],
  [223, 231],
  [223, 233],
  [223, 235],
  [223, 237],
  [223, 239],
  [225, 229],
  [225, 231],
  [225, 233]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [225, 235],
  [225, 237],
  [225, 239],
  [227, 231],
  [227, 233],
  [227, 235],
  [227, 237],
  [227, 239],
  [245, 251],
  [245, 263],
  [245, 265],
  [245, 267],
  [245, 269],
  [245, 271],
  [245, 273],
  [245, 275],
  [245, 277],
  [245, 287],
  [245, 289],
  [245, 291]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [245, 293],
  [245, 301],
  [245, 303],
  [245, 305],
  [245, 307],
  [245, 309],
  [245, 311],
  [245, 313],
  [245, 319],
  [251, 253],
  [251, 255],
  [251, 257],
  [251, 259],
  [251, 261],
  [251, 263],
  [251, 265],
  [251, 267],
  [251, 269],
  [251, 271],
  [251, 273]
]

def rowsAtPart35 : Array (List ℕ) := #[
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
  [251, 297],
  [251, 299],
  [251, 301],
  [251, 303],
  [251, 305],
  [251, 307],
  [251, 309],
  [251, 311],
  [251, 313]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [251, 315],
  [251, 317],
  [251, 319],
  [253, 263],
  [253, 265],
  [253, 267],
  [253, 269],
  [253, 271],
  [253, 273],
  [253, 275],
  [253, 277],
  [253, 287],
  [253, 289],
  [253, 291],
  [253, 293],
  [253, 301],
  [253, 303],
  [253, 305],
  [253, 307],
  [253, 309]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [253, 311],
  [253, 313],
  [253, 319],
  [255, 263],
  [255, 265],
  [255, 267],
  [255, 269],
  [255, 271],
  [255, 273],
  [255, 275],
  [255, 277],
  [255, 281],
  [255, 287],
  [255, 289],
  [255, 291],
  [255, 293],
  [255, 301],
  [255, 303],
  [255, 305],
  [255, 307]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [255, 309],
  [255, 311],
  [255, 313],
  [255, 319],
  [257, 263],
  [257, 265],
  [257, 267],
  [257, 269],
  [257, 271],
  [257, 273],
  [257, 275],
  [257, 277],
  [257, 281],
  [257, 287],
  [257, 289],
  [257, 291],
  [257, 293],
  [257, 301],
  [257, 303],
  [257, 305]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [257, 307],
  [257, 309],
  [257, 311],
  [257, 313],
  [257, 319],
  [259, 263],
  [259, 265],
  [259, 267],
  [259, 269],
  [259, 271],
  [259, 273],
  [259, 275],
  [259, 277],
  [259, 281],
  [259, 287],
  [259, 289],
  [259, 291],
  [259, 293],
  [259, 301],
  [259, 303]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [259, 305],
  [259, 307],
  [259, 309],
  [259, 311],
  [259, 313],
  [259, 319],
  [261, 263],
  [261, 265],
  [261, 267],
  [261, 269],
  [261, 271],
  [261, 273],
  [261, 275],
  [261, 277],
  [261, 281],
  [261, 287],
  [261, 289],
  [261, 291],
  [261, 293],
  [261, 301]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [261, 303],
  [261, 305],
  [261, 307],
  [261, 309],
  [261, 311],
  [261, 313],
  [261, 319],
  [263, 271],
  [263, 273],
  [263, 275],
  [263, 277],
  [263, 279],
  [263, 281],
  [263, 297],
  [263, 299],
  [263, 301],
  [263, 303],
  [263, 305],
  [263, 317],
  [265, 271]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [265, 273],
  [265, 275],
  [265, 277],
  [265, 279],
  [265, 281],
  [265, 297],
  [265, 299],
  [265, 301],
  [265, 303],
  [265, 305],
  [265, 317],
  [267, 271],
  [267, 273],
  [267, 275],
  [267, 277],
  [267, 279],
  [267, 281],
  [267, 297],
  [267, 299],
  [267, 301]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [267, 303],
  [267, 305],
  [267, 317],
  [269, 273],
  [269, 275],
  [269, 277],
  [269, 279],
  [269, 281],
  [269, 297],
  [269, 299],
  [269, 301],
  [269, 303],
  [269, 305],
  [269, 317],
  [271, 273],
  [271, 275],
  [271, 277],
  [271, 279],
  [271, 281],
  [271, 283]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [271, 285],
  [271, 287],
  [271, 289],
  [271, 291],
  [271, 293],
  [271, 295],
  [271, 297],
  [271, 301],
  [271, 303],
  [271, 305],
  [271, 309],
  [271, 311],
  [271, 313],
  [271, 315],
  [271, 317],
  [271, 319],
  [273, 279],
  [273, 281],
  [273, 283],
  [273, 285]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [273, 287],
  [273, 289],
  [273, 291],
  [273, 293],
  [273, 295],
  [273, 297],
  [273, 299],
  [273, 301],
  [273, 303],
  [273, 305],
  [273, 309],
  [273, 311],
  [273, 313],
  [273, 315],
  [273, 317],
  [273, 319],
  [275, 279],
  [275, 281],
  [275, 283],
  [275, 285]
]

def rowsAtPart46 : Array (List ℕ) := #[
  [275, 287],
  [275, 289],
  [275, 291],
  [275, 293],
  [275, 295],
  [275, 297],
  [275, 299],
  [275, 301],
  [275, 303],
  [275, 305],
  [275, 309],
  [275, 311],
  [275, 313],
  [275, 315],
  [275, 317],
  [275, 319],
  [277, 279],
  [277, 281],
  [277, 283],
  [277, 285]
]

def rowsAtPart47 : Array (List ℕ) := #[
  [277, 287],
  [277, 289],
  [277, 291],
  [277, 293],
  [277, 295],
  [277, 297],
  [277, 299],
  [277, 301],
  [277, 303],
  [277, 305],
  [277, 309],
  [277, 311],
  [277, 313],
  [277, 315],
  [277, 317],
  [277, 319],
  [279, 287],
  [279, 289],
  [279, 291],
  [279, 293]
]

def rowsAtPart48 : Array (List ℕ) := #[
  [279, 301],
  [279, 303],
  [279, 305],
  [279, 307],
  [279, 309],
  [279, 311],
  [279, 313],
  [279, 317],
  [279, 319],
  [281, 285],
  [281, 287],
  [281, 289],
  [281, 291],
  [281, 293],
  [281, 295],
  [281, 297],
  [281, 301],
  [281, 303],
  [281, 305],
  [281, 307]
]

def rowsAtPart49 : Array (List ℕ) := #[
  [281, 309],
  [281, 311],
  [281, 313],
  [281, 315],
  [281, 317],
  [281, 319],
  [285, 301],
  [285, 303],
  [285, 305],
  [285, 307],
  [287, 299],
  [287, 301],
  [287, 303],
  [287, 305],
  [287, 307],
  [289, 299],
  [289, 301],
  [289, 303],
  [289, 305],
  [289, 307]
]

def rowsAtPart50 : Array (List ℕ) := #[
  [291, 299],
  [291, 301],
  [291, 303],
  [291, 305],
  [291, 307],
  [293, 299],
  [293, 301],
  [293, 303],
  [293, 305],
  [293, 307],
  [295, 301],
  [295, 303],
  [295, 305],
  [295, 307],
  [297, 301],
  [297, 303],
  [297, 305],
  [297, 307],
  [297, 309],
  [297, 311]
]

def rowsAtPart51 : Array (List ℕ) := #[
  [297, 313],
  [297, 319],
  [299, 309],
  [299, 311],
  [299, 313],
  [299, 319],
  [301, 309],
  [301, 311],
  [301, 313],
  [301, 315],
  [301, 317],
  [301, 319],
  [303, 309],
  [303, 311],
  [303, 313],
  [303, 315],
  [303, 317],
  [303, 319],
  [305, 309],
  [305, 311]
]

def rowsAtPart52 : Array (List ℕ) := #[
  [305, 313],
  [305, 315],
  [305, 317],
  [305, 319],
  [307, 315],
  [307, 317],
  [309, 317],
  [317, 319],
  [321, 323],
  [321, 333],
  [321, 335],
  [321, 337],
  [321, 339],
  [321, 341],
  [321, 343],
  [321, 345],
  [321, 347],
  [321, 349],
  [321, 351],
  [321, 359]
]

def rowsAtPart53 : Array (List ℕ) := #[
  [321, 361],
  [321, 363],
  [321, 381],
  [321, 389],
  [323, 327],
  [323, 333],
  [323, 363],
  [323, 365],
  [323, 367],
  [323, 369],
  [323, 371],
  [323, 373],
  [323, 375],
  [323, 377],
  [323, 379],
  [323, 391],
  [323, 393],
  [323, 395],
  [323, 397],
  [323, 399]
]

def rowsAtPart54 : Array (List ℕ) := #[
  [327, 333],
  [327, 335],
  [327, 337],
  [327, 339],
  [327, 341],
  [327, 343],
  [327, 345],
  [327, 347],
  [327, 349],
  [327, 351],
  [327, 359],
  [327, 361],
  [327, 381],
  [327, 389],
  [333, 335],
  [333, 337],
  [333, 339],
  [333, 341],
  [333, 351],
  [333, 353]
]

def rowsAtPart55 : Array (List ℕ) := #[
  [333, 355],
  [333, 357],
  [333, 359],
  [333, 361],
  [333, 363],
  [333, 365],
  [333, 367],
  [333, 369],
  [333, 371],
  [333, 373],
  [333, 375],
  [333, 377],
  [333, 379],
  [333, 381],
  [333, 383],
  [333, 385],
  [333, 387],
  [333, 389],
  [333, 391],
  [333, 393]
]

def rowsAtPart56 : Array (List ℕ) := #[
  [333, 395],
  [333, 397],
  [333, 399],
  [335, 351],
  [335, 363],
  [335, 365],
  [335, 367],
  [335, 369],
  [335, 371],
  [335, 373],
  [335, 375],
  [335, 377],
  [335, 379],
  [335, 391],
  [335, 393],
  [335, 395],
  [335, 397],
  [335, 399],
  [337, 363],
  [337, 365]
]

def rowsAtPart57 : Array (List ℕ) := #[
  [337, 367],
  [337, 369],
  [337, 371],
  [337, 373],
  [337, 375],
  [337, 377],
  [337, 379],
  [337, 391],
  [337, 393],
  [337, 395],
  [337, 397],
  [337, 399],
  [339, 363],
  [339, 365],
  [339, 367],
  [339, 369],
  [339, 371],
  [339, 373],
  [339, 375],
  [339, 377]
]

def rowsAtPart58 : Array (List ℕ) := #[
  [339, 379],
  [339, 391],
  [339, 393],
  [339, 395],
  [339, 397],
  [339, 399],
  [341, 351],
  [341, 361],
  [341, 363],
  [341, 365],
  [341, 367],
  [341, 369],
  [341, 371],
  [341, 373],
  [341, 375],
  [341, 377],
  [341, 379],
  [341, 391],
  [341, 393],
  [341, 395]
]

def rowsAtPart59 : Array (List ℕ) := #[
  [341, 397],
  [341, 399],
  [343, 363],
  [343, 365],
  [343, 367],
  [345, 363],
  [345, 365],
  [345, 367],
  [347, 363],
  [347, 365],
  [347, 367],
  [349, 363],
  [349, 365],
  [349, 367],
  [351, 363],
  [351, 365],
  [351, 367],
  [351, 369],
  [351, 371],
  [351, 373]
]

def rowsAtPart60 : Array (List ℕ) := #[
  [351, 375],
  [351, 377],
  [351, 379],
  [351, 391],
  [351, 393],
  [351, 395],
  [351, 397],
  [351, 399],
  [353, 369],
  [353, 371],
  [353, 373],
  [353, 375],
  [353, 377],
  [353, 379],
  [353, 391],
  [353, 393],
  [353, 395],
  [353, 397],
  [353, 399],
  [355, 369]
]

def rowsAtPart61 : Array (List ℕ) := #[
  [355, 371],
  [355, 373],
  [355, 375],
  [355, 377],
  [355, 379],
  [355, 391],
  [355, 393],
  [355, 395],
  [355, 397],
  [355, 399],
  [357, 369],
  [357, 371],
  [357, 373],
  [357, 375],
  [357, 377],
  [357, 379],
  [357, 391],
  [357, 393],
  [357, 395],
  [357, 397]
]

def rowsAtPart62 : Array (List ℕ) := #[
  [357, 399],
  [359, 367],
  [359, 369],
  [359, 371],
  [359, 373],
  [359, 375],
  [359, 377],
  [359, 379],
  [359, 387],
  [359, 389],
  [359, 391],
  [359, 393],
  [359, 395],
  [359, 397],
  [359, 399],
  [361, 367],
  [361, 369],
  [361, 371],
  [361, 373],
  [361, 375]
]

def rowsAtPart63 : Array (List ℕ) := #[
  [361, 377],
  [361, 379],
  [361, 387],
  [361, 389],
  [361, 391],
  [361, 393],
  [361, 395],
  [361, 397],
  [361, 399],
  [363, 381],
  [363, 389],
  [365, 381],
  [365, 389],
  [367, 381],
  [367, 389],
  [369, 381],
  [369, 383],
  [369, 385],
  [371, 381],
  [371, 383]
]

def rowsAtPart64 : Array (List ℕ) := #[
  [371, 385],
  [373, 381],
  [373, 383],
  [373, 385],
  [375, 381],
  [375, 383],
  [375, 385],
  [377, 381],
  [377, 383],
  [377, 385],
  [379, 381],
  [379, 383],
  [379, 385],
  [381, 391],
  [381, 393],
  [381, 395],
  [381, 397],
  [381, 399],
  [383, 391],
  [383, 393]
]

def rowsAtPart65 : Array (List ℕ) := #[
  [383, 395],
  [383, 397],
  [383, 399],
  [385, 391],
  [385, 393],
  [385, 395],
  [385, 397],
  [385, 399],
  [405, 409],
  [405, 415],
  [405, 423],
  [405, 425],
  [405, 427],
  [405, 429],
  [405, 431],
  [405, 433],
  [405, 435],
  [405, 437],
  [405, 461],
  [405, 463]
]

def rowsAtPart66 : Array (List ℕ) := #[
  [405, 465],
  [409, 415],
  [409, 417],
  [409, 419],
  [409, 421],
  [409, 439],
  [409, 441],
  [409, 443],
  [409, 445],
  [415, 417],
  [415, 419],
  [415, 421],
  [415, 423],
  [415, 425],
  [415, 427],
  [415, 429],
  [415, 431],
  [415, 433],
  [415, 435],
  [415, 437]
]

def rowsAtPart67 : Array (List ℕ) := #[
  [415, 441],
  [415, 443],
  [415, 445],
  [415, 447],
  [415, 449],
  [415, 451],
  [415, 453],
  [415, 455],
  [415, 457],
  [415, 459],
  [415, 461],
  [415, 463],
  [415, 465],
  [415, 467],
  [415, 469],
  [415, 471],
  [415, 473],
  [415, 475],
  [415, 477],
  [415, 479]
]

def rowsAtPart68 : Array (List ℕ) := #[
  [417, 423],
  [417, 425],
  [417, 427],
  [417, 429],
  [417, 431],
  [417, 433],
  [417, 435],
  [417, 437],
  [417, 441],
  [417, 443],
  [417, 445],
  [417, 461],
  [417, 463],
  [417, 465],
  [419, 423],
  [419, 425],
  [419, 427],
  [419, 429],
  [419, 431],
  [419, 433]
]

def rowsAtPart69 : Array (List ℕ) := #[
  [419, 435],
  [419, 437],
  [419, 441],
  [419, 443],
  [419, 445],
  [419, 461],
  [419, 463],
  [419, 465],
  [421, 423],
  [421, 425],
  [421, 427],
  [421, 429],
  [421, 431],
  [421, 433],
  [421, 435],
  [421, 437],
  [421, 441],
  [421, 443],
  [421, 445],
  [421, 461]
]

def rowsAtPart70 : Array (List ℕ) := #[
  [421, 463],
  [421, 465],
  [423, 431],
  [423, 433],
  [423, 435],
  [423, 437],
  [423, 439],
  [423, 441],
  [423, 443],
  [423, 445],
  [423, 461],
  [423, 463],
  [423, 465],
  [425, 431],
  [425, 433],
  [425, 435],
  [425, 437],
  [425, 439],
  [425, 441],
  [425, 443]
]

def rowsAtPart71 : Array (List ℕ) := #[
  [425, 445],
  [425, 461],
  [425, 463],
  [425, 465],
  [427, 431],
  [427, 433],
  [427, 435],
  [427, 437],
  [427, 439],
  [427, 441],
  [427, 443],
  [427, 445],
  [427, 461],
  [427, 463],
  [427, 465],
  [429, 439],
  [429, 441],
  [429, 443],
  [429, 445],
  [431, 439]
]

def rowsAtPart72 : Array (List ℕ) := #[
  [431, 441],
  [431, 443],
  [431, 445],
  [431, 447],
  [431, 449],
  [431, 451],
  [431, 453],
  [431, 455],
  [431, 457],
  [431, 469],
  [431, 471],
  [431, 473],
  [431, 475],
  [431, 477],
  [433, 439],
  [433, 441],
  [433, 443],
  [433, 445],
  [433, 447],
  [433, 449]
]

def rowsAtPart73 : Array (List ℕ) := #[
  [433, 451],
  [433, 453],
  [433, 455],
  [433, 457],
  [433, 469],
  [433, 471],
  [433, 473],
  [433, 475],
  [433, 477],
  [435, 439],
  [435, 441],
  [435, 443],
  [435, 445],
  [435, 447],
  [435, 449],
  [435, 451],
  [435, 453],
  [435, 455],
  [435, 457],
  [435, 469]
]

def rowsAtPart74 : Array (List ℕ) := #[
  [435, 471],
  [435, 473],
  [435, 475],
  [435, 477],
  [437, 439],
  [437, 441],
  [437, 443],
  [437, 445],
  [437, 447],
  [437, 449],
  [437, 451],
  [437, 453],
  [437, 455],
  [437, 457],
  [437, 469],
  [437, 471],
  [437, 473],
  [437, 475],
  [437, 477],
  [439, 461]
]

def rowsAtPart75 : Array (List ℕ) := #[
  [439, 463],
  [439, 465],
  [441, 461],
  [441, 463],
  [441, 465],
  [443, 461],
  [443, 463],
  [443, 465],
  [445, 461],
  [445, 463],
  [445, 465],
  [447, 461],
  [447, 463],
  [447, 465],
  [449, 461],
  [449, 463],
  [449, 465],
  [451, 461],
  [451, 463],
  [451, 465]
]

def rowsAtPart76 : Array (List ℕ) := #[
  [453, 461],
  [453, 463],
  [453, 465],
  [455, 461],
  [455, 463],
  [455, 465],
  [457, 461],
  [457, 463],
  [457, 465],
  [461, 469],
  [461, 471],
  [461, 473],
  [461, 475],
  [461, 477],
  [463, 469],
  [463, 471],
  [463, 473],
  [463, 475],
  [463, 477],
  [465, 469]
]

def rowsAtPart77 : Array (List ℕ) := #[
  [465, 471],
  [465, 473],
  [465, 475],
  [465, 477],
  [481, 483],
  [481, 497],
  [481, 499],
  [481, 501],
  [481, 503],
  [481, 505],
  [481, 507],
  [481, 509],
  [481, 511],
  [481, 521],
  [481, 523],
  [481, 525],
  [481, 541],
  [481, 543],
  [481, 545],
  [483, 487]
]

def rowsAtPart78 : Array (List ℕ) := #[
  [483, 491],
  [483, 497],
  [483, 519],
  [483, 527],
  [483, 529],
  [483, 531],
  [483, 533],
  [483, 535],
  [483, 537],
  [483, 539],
  [483, 547],
  [483, 549],
  [483, 551],
  [483, 553],
  [483, 555],
  [483, 557],
  [483, 559],
  [487, 497],
  [487, 499],
  [487, 501]
]

def rowsAtPart79 : Array (List ℕ) := #[
  [487, 503],
  [487, 505],
  [487, 507],
  [487, 509],
  [487, 511],
  [487, 519],
  [487, 521],
  [487, 523],
  [487, 525],
  [487, 541],
  [487, 543],
  [487, 545],
  [489, 519],
  [491, 497],
  [491, 499],
  [491, 501],
  [491, 503],
  [491, 505],
  [491, 507],
  [491, 509]
]

def rowsAtPart80 : Array (List ℕ) := #[
  [491, 511],
  [491, 521],
  [491, 523],
  [491, 525],
  [491, 541],
  [491, 543],
  [491, 545],
  [497, 499],
  [497, 501],
  [497, 503],
  [497, 505],
  [497, 507],
  [497, 509],
  [497, 511],
  [497, 519],
  [497, 521],
  [497, 523],
  [497, 525],
  [497, 527],
  [497, 529]
]

def rowsAtPart81 : Array (List ℕ) := #[
  [497, 531],
  [497, 533],
  [497, 535],
  [497, 537],
  [497, 539],
  [497, 541],
  [497, 543],
  [497, 545],
  [497, 547],
  [497, 549],
  [497, 551],
  [497, 553],
  [497, 555],
  [497, 557],
  [497, 559],
  [499, 519],
  [499, 527],
  [499, 529],
  [499, 531],
  [499, 533]
]

def rowsAtPart82 : Array (List ℕ) := #[
  [499, 535],
  [499, 537],
  [499, 539],
  [499, 547],
  [499, 549],
  [499, 551],
  [499, 553],
  [499, 555],
  [499, 557],
  [499, 559],
  [501, 505],
  [501, 519],
  [501, 527],
  [501, 529],
  [501, 531],
  [501, 533],
  [501, 535],
  [501, 537],
  [501, 539],
  [501, 547]
]

def rowsAtPart83 : Array (List ℕ) := #[
  [501, 549],
  [501, 551],
  [501, 553],
  [501, 555],
  [501, 557],
  [501, 559],
  [503, 519],
  [503, 527],
  [503, 529],
  [503, 531],
  [503, 533],
  [503, 535],
  [503, 537],
  [503, 539],
  [503, 547],
  [503, 549],
  [503, 551],
  [503, 553],
  [503, 555],
  [503, 557]
]

def rowsAtPart84 : Array (List ℕ) := #[
  [503, 559],
  [505, 519],
  [505, 527],
  [505, 529],
  [505, 531],
  [505, 533],
  [505, 535],
  [505, 537],
  [505, 539],
  [505, 547],
  [505, 549],
  [505, 551],
  [505, 553],
  [505, 555],
  [505, 557],
  [505, 559],
  [507, 519],
  [507, 527],
  [507, 529],
  [507, 531]
]

def rowsAtPart85 : Array (List ℕ) := #[
  [507, 533],
  [507, 535],
  [507, 537],
  [507, 539],
  [507, 547],
  [507, 549],
  [507, 551],
  [507, 553],
  [507, 555],
  [507, 557],
  [507, 559],
  [509, 519],
  [509, 527],
  [509, 529],
  [509, 531],
  [509, 533],
  [509, 535],
  [509, 537],
  [509, 539],
  [509, 547]
]

def rowsAtPart86 : Array (List ℕ) := #[
  [509, 549],
  [509, 551],
  [509, 553],
  [509, 555],
  [509, 557],
  [509, 559],
  [511, 519],
  [511, 527],
  [511, 529],
  [511, 531],
  [511, 533],
  [511, 535],
  [511, 537],
  [511, 539],
  [511, 547],
  [511, 549],
  [511, 551],
  [511, 553],
  [511, 555],
  [511, 557]
]

def rowsAtPart87 : Array (List ℕ) := #[
  [511, 559],
  [519, 521],
  [519, 523],
  [519, 525],
  [519, 527],
  [519, 529],
  [519, 531],
  [519, 533],
  [519, 535],
  [519, 537],
  [519, 539],
  [519, 541],
  [519, 549],
  [519, 551],
  [519, 553],
  [519, 555],
  [519, 557],
  [519, 559],
  [521, 527],
  [521, 529]
]

def rowsAtPart88 : Array (List ℕ) := #[
  [521, 531],
  [521, 533],
  [521, 535],
  [521, 537],
  [521, 539],
  [521, 547],
  [521, 549],
  [521, 551],
  [521, 553],
  [521, 555],
  [521, 557],
  [521, 559],
  [523, 527],
  [523, 529],
  [523, 531],
  [523, 533],
  [523, 535],
  [523, 537],
  [523, 539],
  [523, 547]
]

def rowsAtPart89 : Array (List ℕ) := #[
  [523, 549],
  [523, 551],
  [523, 553],
  [523, 555],
  [523, 557],
  [523, 559],
  [525, 527],
  [525, 529],
  [525, 531],
  [525, 533],
  [525, 535],
  [525, 537],
  [525, 539],
  [525, 547],
  [525, 549],
  [525, 551],
  [525, 553],
  [525, 555],
  [525, 557],
  [525, 559]
]

def rowsAtPart90 : Array (List ℕ) := #[
  [527, 541],
  [527, 543],
  [527, 545],
  [529, 541],
  [529, 543],
  [529, 545],
  [531, 541],
  [531, 543],
  [531, 545],
  [533, 541],
  [533, 543],
  [533, 545],
  [535, 541],
  [535, 543],
  [535, 545],
  [537, 541],
  [537, 543],
  [537, 545],
  [539, 541],
  [539, 543]
]

def rowsAtPart91 : Array (List ℕ) := #[
  [539, 545],
  [541, 547],
  [541, 549],
  [541, 551],
  [541, 553],
  [541, 555],
  [541, 557],
  [541, 559],
  [543, 547],
  [543, 549],
  [543, 551],
  [543, 553],
  [543, 555],
  [543, 557],
  [543, 559],
  [545, 547],
  [545, 549],
  [545, 551],
  [545, 553],
  [545, 555]
]

def rowsAtPart92 : Array (List ℕ) := #[
  [545, 557],
  [545, 559],
  [565, 569],
  [565, 573],
  [565, 579],
  [565, 583],
  [565, 585],
  [565, 587],
  [565, 589],
  [565, 591],
  [565, 593],
  [565, 595],
  [565, 597],
  [565, 621],
  [565, 623],
  [565, 625],
  [565, 627],
  [565, 629],
  [569, 579],
  [569, 581]
]

def rowsAtPart93 : Array (List ℕ) := #[
  [569, 599],
  [569, 601],
  [569, 623],
  [569, 625],
  [569, 627],
  [573, 579],
  [573, 581],
  [573, 599],
  [573, 601],
  [573, 623],
  [573, 625],
  [573, 627],
  [579, 581],
  [579, 583],
  [579, 585],
  [579, 587],
  [579, 589],
  [579, 591],
  [579, 593],
  [579, 595]
]

def rowsAtPart94 : Array (List ℕ) := #[
  [579, 597],
  [579, 601],
  [579, 605],
  [579, 607],
  [579, 609],
  [579, 611],
  [579, 613],
  [579, 615],
  [579, 617],
  [579, 619],
  [579, 621],
  [579, 623],
  [579, 625],
  [579, 627],
  [579, 629],
  [579, 631],
  [579, 633],
  [579, 635],
  [579, 637],
  [579, 639]
]

def rowsAtPart95 : Array (List ℕ) := #[
  [581, 583],
  [581, 585],
  [581, 587],
  [581, 589],
  [581, 591],
  [581, 593],
  [581, 595],
  [581, 597],
  [581, 621],
  [581, 623],
  [581, 625],
  [581, 627],
  [581, 629],
  [583, 591],
  [583, 593],
  [583, 595],
  [583, 597],
  [583, 599],
  [583, 601],
  [583, 621]
]

def rowsAtPart96 : Array (List ℕ) := #[
  [583, 623],
  [583, 625],
  [583, 627],
  [583, 629],
  [585, 591],
  [585, 593],
  [585, 595],
  [585, 597],
  [585, 599],
  [585, 601],
  [585, 621],
  [585, 623],
  [585, 625],
  [585, 627],
  [585, 629],
  [587, 591],
  [587, 593],
  [587, 595],
  [587, 597],
  [587, 599]
]

def rowsAtPart97 : Array (List ℕ) := #[
  [587, 601],
  [587, 621],
  [587, 623],
  [587, 625],
  [587, 627],
  [587, 629],
  [589, 593],
  [589, 595],
  [589, 597],
  [589, 599],
  [589, 601],
  [589, 621],
  [589, 623],
  [589, 625],
  [589, 627],
  [591, 593],
  [591, 595],
  [591, 597],
  [591, 599],
  [591, 601]
]

def rowsAtPart98 : Array (List ℕ) := #[
  [591, 605],
  [591, 607],
  [591, 609],
  [591, 611],
  [591, 613],
  [591, 615],
  [591, 617],
  [591, 621],
  [591, 623],
  [591, 625],
  [591, 631],
  [591, 633],
  [591, 635],
  [591, 637],
  [593, 599],
  [593, 601],
  [593, 603],
  [593, 605],
  [593, 607],
  [593, 609]
]

def rowsAtPart99 : Array (List ℕ) := #[
  [593, 611],
  [593, 613],
  [593, 615],
  [593, 617],
  [593, 631],
  [593, 633],
  [593, 635],
  [593, 637],
  [595, 599],
  [595, 601],
  [595, 603],
  [595, 605],
  [595, 607],
  [595, 609],
  [595, 611],
  [595, 613],
  [595, 615],
  [595, 617],
  [595, 631],
  [595, 633]
]

def rowsAtPart100 : Array (List ℕ) := #[
  [595, 635],
  [595, 637],
  [597, 599],
  [597, 601],
  [597, 603],
  [597, 605],
  [597, 607],
  [597, 609],
  [597, 611],
  [597, 613],
  [597, 615],
  [597, 617],
  [597, 631],
  [597, 633],
  [597, 635],
  [597, 637],
  [599, 621],
  [599, 623],
  [599, 625],
  [599, 627]
]

def rowsAtPart101 : Array (List ℕ) := #[
  [599, 629],
  [601, 621],
  [601, 623],
  [601, 625],
  [601, 627],
  [601, 629],
  [603, 621],
  [603, 623],
  [603, 625],
  [603, 627],
  [603, 629],
  [605, 621],
  [605, 623],
  [605, 625],
  [605, 627],
  [605, 629],
  [607, 621],
  [607, 623],
  [607, 625],
  [607, 627]
]

def rowsAtPart102 : Array (List ℕ) := #[
  [609, 621],
  [609, 623],
  [609, 625],
  [609, 627],
  [611, 621],
  [611, 623],
  [611, 625],
  [611, 627],
  [613, 621],
  [613, 623],
  [613, 625],
  [613, 627],
  [615, 621],
  [615, 623],
  [615, 625],
  [615, 627],
  [617, 621],
  [617, 623],
  [617, 625],
  [617, 627]
]

def rowsAtPart103 : Array (List ℕ) := #[
  [621, 629],
  [621, 631],
  [621, 633],
  [621, 635],
  [621, 637],
  [623, 629],
  [623, 631],
  [623, 633],
  [623, 635],
  [623, 637],
  [625, 629],
  [625, 631],
  [625, 633],
  [625, 635],
  [625, 637],
  [627, 631],
  [627, 633],
  [627, 635],
  [627, 637],
  [629, 637]
]

def rowsAtPart104 : Array (List ℕ) := #[
  [629, 639],
  [641, 643],
  [641, 661],
  [641, 681],
  [643, 647],
  [643, 651],
  [643, 655],
  [643, 671],
  [643, 679],
  [643, 681],
  [643, 683],
  [643, 685],
  [643, 687],
  [643, 689],
  [643, 691],
  [643, 693],
  [643, 695],
  [643, 697],
  [643, 703],
  [643, 705]
]

def rowsAtPart105 : Array (List ℕ) := #[
  [643, 707],
  [643, 709],
  [643, 711],
  [643, 713],
  [643, 715],
  [643, 717],
  [643, 719],
  [647, 661],
  [647, 679],
  [647, 681],
  [649, 679],
  [651, 661],
  [651, 681],
  [655, 661],
  [655, 681],
  [661, 679],
  [661, 681],
  [661, 683],
  [661, 685],
  [661, 687]
]

def rowsAtPart106 : Array (List ℕ) := #[
  [661, 689],
  [661, 691],
  [661, 693],
  [661, 695],
  [661, 697],
  [661, 699],
  [661, 707],
  [661, 709],
  [661, 711],
  [661, 713],
  [661, 715],
  [661, 717],
  [661, 719],
  [663, 671],
  [663, 673],
  [663, 675],
  [663, 677],
  [663, 679],
  [663, 681],
  [663, 715]
]

def rowsAtPart107 : Array (List ℕ) := #[
  [665, 671],
  [665, 673],
  [665, 675],
  [665, 677],
  [665, 679],
  [665, 681],
  [665, 715],
  [667, 671],
  [667, 673],
  [667, 675],
  [667, 677],
  [667, 679],
  [667, 681],
  [667, 715],
  [669, 679],
  [669, 681],
  [671, 679],
  [671, 681],
  [671, 683],
  [671, 685]
]

def rowsAtPart108 : Array (List ℕ) := #[
  [671, 687],
  [671, 689],
  [671, 691],
  [671, 693],
  [671, 695],
  [671, 697],
  [671, 709],
  [671, 711],
  [671, 713],
  [671, 717],
  [671, 719],
  [673, 685],
  [673, 687],
  [673, 689],
  [673, 691],
  [673, 693],
  [673, 695],
  [673, 697],
  [673, 709],
  [673, 711]
]

def rowsAtPart109 : Array (List ℕ) := #[
  [673, 713],
  [673, 717],
  [673, 719],
  [675, 685],
  [675, 687],
  [675, 689],
  [675, 691],
  [675, 693],
  [675, 695],
  [675, 697],
  [675, 709],
  [675, 711],
  [675, 713],
  [675, 717],
  [675, 719],
  [677, 685],
  [677, 687],
  [677, 689],
  [677, 691],
  [677, 693]
]

def rowsAtPart110 : Array (List ℕ) := #[
  [677, 695],
  [677, 697],
  [677, 709],
  [677, 711],
  [677, 713],
  [677, 717],
  [677, 719],
  [679, 681],
  [679, 683],
  [679, 685],
  [679, 687],
  [679, 689],
  [679, 691],
  [679, 693],
  [679, 695],
  [679, 697],
  [679, 699],
  [679, 701],
  [679, 709],
  [679, 711]
]

def rowsAtPart111 : Array (List ℕ) := #[
  [679, 713],
  [679, 715],
  [679, 717],
  [679, 719],
  [681, 683],
  [681, 685],
  [681, 687],
  [681, 689],
  [681, 691],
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
  [681, 713]
]

def rowsAtPart112 : Array (List ℕ) := #[
  [681, 715],
  [681, 717],
  [681, 719],
  [685, 701],
  [685, 703],
  [685, 705],
  [687, 701],
  [687, 703],
  [687, 705],
  [689, 701],
  [689, 703],
  [689, 705],
  [691, 701],
  [691, 703],
  [691, 705],
  [693, 701],
  [693, 703],
  [693, 705],
  [695, 701],
  [695, 703]
]

def rowsAtPart113 : Array (List ℕ) := #[
  [695, 705],
  [697, 701],
  [697, 703],
  [697, 705],
  [701, 709],
  [701, 711],
  [701, 713],
  [701, 717],
  [701, 719],
  [703, 709],
  [703, 711],
  [703, 713],
  [703, 717],
  [703, 719],
  [705, 709],
  [705, 711],
  [705, 713],
  [705, 717],
  [705, 719],
  [725, 729]
]

def rowsAtPart114 : Array (List ℕ) := #[
  [725, 733],
  [725, 737],
  [725, 743],
  [725, 745],
  [725, 747],
  [725, 749],
  [725, 751],
  [725, 753],
  [725, 755],
  [725, 757],
  [725, 781],
  [725, 783],
  [725, 785],
  [725, 799],
  [729, 759],
  [729, 761],
  [729, 783],
  [729, 785],
  [729, 787],
  [729, 789]
]

def rowsAtPart115 : Array (List ℕ) := #[
  [733, 759],
  [733, 761],
  [733, 783],
  [733, 785],
  [733, 787],
  [733, 789],
  [737, 759],
  [737, 761],
  [737, 783],
  [737, 785],
  [737, 787],
  [737, 789],
  [743, 751],
  [743, 753],
  [743, 755],
  [743, 757],
  [743, 759],
  [743, 761],
  [743, 781],
  [743, 783]
]

def rowsAtPart116 : Array (List ℕ) := #[
  [743, 785],
  [743, 787],
  [743, 789],
  [745, 751],
  [745, 753],
  [745, 755],
  [745, 757],
  [745, 759],
  [745, 761],
  [745, 781],
  [745, 783],
  [745, 785],
  [745, 787],
  [745, 789],
  [747, 751],
  [747, 753],
  [747, 755],
  [747, 757],
  [747, 759],
  [747, 761]
]

def rowsAtPart117 : Array (List ℕ) := #[
  [747, 781],
  [747, 783],
  [747, 785],
  [747, 787],
  [747, 789],
  [749, 759],
  [749, 761],
  [749, 787],
  [749, 789],
  [751, 759],
  [751, 761],
  [751, 765],
  [751, 767],
  [751, 769],
  [751, 771],
  [751, 773],
  [751, 775],
  [751, 777],
  [751, 789],
  [751, 791]
]

def rowsAtPart118 : Array (List ℕ) := #[
  [751, 793],
  [751, 795],
  [751, 797],
  [751, 799],
  [753, 759],
  [753, 761],
  [753, 765],
  [753, 767],
  [753, 769],
  [753, 771],
  [753, 773],
  [753, 775],
  [753, 777],
  [753, 789],
  [753, 791],
  [753, 793],
  [753, 795],
  [753, 797],
  [753, 799],
  [755, 759]
]

def rowsAtPart119 : Array (List ℕ) := #[
  [755, 761],
  [755, 765],
  [755, 767],
  [755, 769],
  [755, 771],
  [755, 773],
  [755, 775],
  [755, 777],
  [755, 789],
  [755, 791],
  [755, 793],
  [755, 795],
  [755, 797],
  [755, 799],
  [757, 759],
  [757, 761],
  [757, 765],
  [757, 767],
  [757, 769],
  [757, 771]
]

def rowsAtPart120 : Array (List ℕ) := #[
  [757, 773],
  [757, 775],
  [757, 777],
  [757, 789],
  [757, 791],
  [757, 793],
  [757, 795],
  [757, 797],
  [757, 799],
  [759, 781],
  [759, 783],
  [759, 785],
  [759, 799],
  [761, 781],
  [761, 783],
  [761, 785],
  [761, 799],
  [765, 781],
  [767, 781],
  [769, 781]
]

def rowsAtPart121 : Array (List ℕ) := #[
  [769, 783],
  [769, 785],
  [771, 781],
  [771, 783],
  [771, 785],
  [773, 781],
  [773, 783],
  [773, 785],
  [775, 781],
  [775, 783],
  [775, 785],
  [777, 781],
  [777, 783],
  [777, 785],
  [779, 783],
  [779, 785],
  [781, 789],
  [781, 791],
  [781, 793],
  [781, 795]
]

def rowsAtPart122 : Array (List ℕ) := #[
  [781, 797],
  [781, 799],
  [783, 789],
  [783, 791],
  [783, 793],
  [783, 795],
  [783, 797],
  [783, 799],
  [785, 789],
  [785, 791],
  [785, 793],
  [785, 795],
  [785, 797],
  [785, 799],
  [787, 799],
  [789, 799],
  [809, 839],
  [809, 841],
  [811, 839],
  [811, 841]
]

def rowsAtPart123 : Array (List ℕ) := #[
  [813, 839],
  [813, 841],
  [815, 829],
  [815, 839],
  [815, 841],
  [817, 839],
  [817, 841],
  [823, 827],
  [823, 829],
  [823, 831],
  [823, 839],
  [823, 841],
  [823, 847],
  [823, 849],
  [823, 851],
  [823, 853],
  [823, 855],
  [823, 857],
  [823, 861],
  [823, 863]
]

def rowsAtPart124 : Array (List ℕ) := #[
  [823, 865],
  [823, 869],
  [823, 871],
  [823, 873],
  [823, 875],
  [823, 877],
  [823, 879],
  [825, 829],
  [825, 831],
  [825, 839],
  [825, 841],
  [825, 847],
  [825, 849],
  [825, 851],
  [825, 853],
  [825, 855],
  [825, 857],
  [825, 861],
  [825, 863],
  [825, 865]
]

def rowsAtPart125 : Array (List ℕ) := #[
  [825, 869],
  [825, 871],
  [825, 873],
  [825, 875],
  [825, 877],
  [825, 879],
  [827, 839],
  [827, 841],
  [827, 843],
  [827, 847],
  [827, 849],
  [827, 851],
  [827, 853],
  [827, 855],
  [827, 857],
  [827, 861],
  [827, 863],
  [827, 865],
  [827, 869],
  [827, 871]
]

def rowsAtPart126 : Array (List ℕ) := #[
  [827, 873],
  [827, 875],
  [827, 877],
  [827, 879],
  [829, 833],
  [829, 835],
  [829, 837],
  [829, 839],
  [829, 841],
  [829, 847],
  [829, 849],
  [829, 851],
  [829, 853],
  [829, 855],
  [829, 857],
  [829, 861],
  [829, 863],
  [829, 865],
  [829, 869],
  [829, 871]
]

def rowsAtPart127 : Array (List ℕ) := #[
  [829, 873],
  [829, 875],
  [829, 877],
  [829, 879],
  [831, 839],
  [831, 841],
  [831, 843],
  [831, 845],
  [831, 847],
  [831, 849],
  [831, 851],
  [831, 853],
  [831, 855],
  [831, 857],
  [831, 861],
  [831, 863],
  [831, 865],
  [831, 869],
  [831, 871],
  [831, 873]
]

def rowsAtPart128 : Array (List ℕ) := #[
  [831, 875],
  [831, 877],
  [831, 879],
  [833, 839],
  [833, 841],
  [833, 843],
  [833, 845],
  [835, 839],
  [835, 841],
  [835, 843],
  [835, 845],
  [837, 839],
  [837, 841],
  [837, 843],
  [837, 845],
  [839, 841],
  [839, 843],
  [839, 845],
  [839, 847],
  [839, 849]
]

def rowsAtPart129 : Array (List ℕ) := #[
  [839, 851],
  [839, 853],
  [839, 855],
  [839, 857],
  [839, 861],
  [839, 863],
  [839, 865],
  [839, 867],
  [839, 869],
  [839, 871],
  [839, 873],
  [839, 875],
  [839, 877],
  [839, 879],
  [841, 843],
  [841, 845],
  [841, 847],
  [841, 849],
  [841, 851],
  [841, 853]
]

def rowsAtPart130 : Array (List ℕ) := #[
  [841, 855],
  [841, 857],
  [841, 861],
  [841, 863],
  [841, 865],
  [841, 867],
  [841, 869],
  [841, 871],
  [841, 873],
  [841, 875],
  [841, 877],
  [841, 879],
  [843, 847],
  [843, 849],
  [843, 851],
  [843, 853],
  [843, 855],
  [843, 857],
  [843, 861],
  [843, 863]
]

def rowsAtPart131 : Array (List ℕ) := #[
  [843, 865],
  [843, 869],
  [843, 871],
  [843, 873],
  [843, 875],
  [843, 877],
  [843, 879],
  [845, 861],
  [845, 863],
  [845, 865],
  [845, 879],
  [847, 861],
  [847, 863],
  [847, 865],
  [849, 861],
  [849, 863],
  [849, 865],
  [851, 861],
  [851, 863],
  [851, 865]
]

def rowsAtPart132 : Array (List ℕ) := #[
  [853, 861],
  [853, 863],
  [853, 865],
  [855, 861],
  [855, 863],
  [855, 865],
  [857, 861],
  [857, 863],
  [857, 865],
  [861, 869],
  [861, 871],
  [861, 873],
  [861, 875],
  [861, 877],
  [861, 879],
  [863, 869],
  [863, 871],
  [863, 873],
  [863, 875],
  [863, 877]
]

def rowsAtPart133 : Array (List ℕ) := #[
  [863, 879],
  [865, 869],
  [865, 871],
  [865, 873],
  [865, 875],
  [865, 877],
  [865, 879],
  [1447, 1449],
  [1447, 1451],
  [1447, 1453],
  [1447, 1455],
  [1447, 1457],
  [1447, 1459],
  [1447, 1461],
  [1447, 1479],
  [1447, 1481],
  [1447, 1483],
  [1447, 1485],
  [1447, 1487],
  [1447, 1489]
]

def rowsAtPart134 : Array (List ℕ) := #[
  [1447, 1491],
  [1447, 1493],
  [1447, 1495],
  [1447, 1497],
  [1447, 1499],
  [1447, 1511],
  [1447, 1513],
  [1447, 1515],
  [1447, 1517],
  [1447, 1519],
  [1449, 1451],
  [1449, 1453],
  [1449, 1455],
  [1449, 1457],
  [1449, 1459],
  [1449, 1461],
  [1449, 1479],
  [1449, 1481],
  [1449, 1483],
  [1449, 1485]
]

def rowsAtPart135 : Array (List ℕ) := #[
  [1449, 1487],
  [1449, 1489],
  [1449, 1491],
  [1449, 1493],
  [1449, 1495],
  [1449, 1497],
  [1449, 1499],
  [1449, 1501],
  [1449, 1503],
  [1449, 1505],
  [1449, 1507],
  [1449, 1509],
  [1449, 1511],
  [1449, 1513],
  [1449, 1515],
  [1449, 1517],
  [1449, 1519],
  [1451, 1459],
  [1451, 1461],
  [1451, 1479]
]

def rowsAtPart136 : Array (List ℕ) := #[
  [1451, 1481],
  [1451, 1483],
  [1451, 1485],
  [1451, 1487],
  [1451, 1489],
  [1451, 1501],
  [1451, 1503],
  [1451, 1505],
  [1451, 1507],
  [1451, 1513],
  [1451, 1515],
  [1451, 1517],
  [1453, 1479],
  [1453, 1481],
  [1453, 1483],
  [1453, 1485],
  [1453, 1487],
  [1453, 1489],
  [1453, 1499],
  [1453, 1501]
]

def rowsAtPart137 : Array (List ℕ) := #[
  [1453, 1503],
  [1453, 1505],
  [1453, 1507],
  [1453, 1513],
  [1453, 1515],
  [1453, 1517],
  [1455, 1459],
  [1455, 1461],
  [1455, 1479],
  [1455, 1481],
  [1455, 1483],
  [1455, 1485],
  [1455, 1487],
  [1455, 1489],
  [1455, 1499],
  [1455, 1501],
  [1455, 1503],
  [1455, 1505],
  [1455, 1507],
  [1455, 1513]
]

def rowsAtPart138 : Array (List ℕ) := #[
  [1455, 1515],
  [1455, 1517],
  [1457, 1479],
  [1457, 1481],
  [1457, 1483],
  [1457, 1485],
  [1457, 1487],
  [1457, 1489],
  [1457, 1499],
  [1457, 1501],
  [1457, 1503],
  [1457, 1505],
  [1457, 1507],
  [1457, 1513],
  [1457, 1515],
  [1457, 1517],
  [1459, 1461],
  [1459, 1479],
  [1459, 1481],
  [1459, 1483]
]

def rowsAtPart139 : Array (List ℕ) := #[
  [1459, 1485],
  [1459, 1487],
  [1459, 1489],
  [1459, 1501],
  [1459, 1503],
  [1459, 1505],
  [1459, 1507],
  [1459, 1513],
  [1459, 1515],
  [1459, 1517],
  [1461, 1479],
  [1461, 1481],
  [1461, 1483],
  [1461, 1485],
  [1461, 1487],
  [1461, 1489],
  [1461, 1501],
  [1461, 1503],
  [1461, 1505],
  [1461, 1507]
]

def rowsAtPart140 : Array (List ℕ) := #[
  [1461, 1513],
  [1461, 1515],
  [1461, 1517],
  [1479, 1491],
  [1479, 1493],
  [1479, 1495],
  [1479, 1497],
  [1479, 1499],
  [1479, 1511],
  [1479, 1519],
  [1481, 1491],
  [1481, 1493],
  [1481, 1495],
  [1481, 1497],
  [1481, 1499],
  [1481, 1511],
  [1481, 1519],
  [1483, 1487],
  [1483, 1489],
  [1483, 1491]
]

def rowsAtPart141 : Array (List ℕ) := #[
  [1483, 1493],
  [1483, 1495],
  [1483, 1497],
  [1483, 1499],
  [1483, 1511],
  [1483, 1513],
  [1483, 1515],
  [1483, 1517],
  [1483, 1519],
  [1485, 1497],
  [1485, 1499],
  [1485, 1513],
  [1485, 1515],
  [1485, 1517],
  [1487, 1497],
  [1487, 1499],
  [1487, 1513],
  [1487, 1515],
  [1487, 1517],
  [1489, 1497]
]

def rowsAtPart142 : Array (List ℕ) := #[
  [1489, 1499],
  [1489, 1513],
  [1489, 1515],
  [1489, 1517],
  [1491, 1499],
  [1491, 1501],
  [1491, 1503],
  [1491, 1505],
  [1491, 1507],
  [1493, 1499],
  [1493, 1501],
  [1493, 1503],
  [1493, 1505],
  [1493, 1507],
  [1495, 1499],
  [1495, 1501],
  [1495, 1503],
  [1495, 1505],
  [1495, 1507],
  [1497, 1501]
]

def rowsAtPart143 : Array (List ℕ) := #[
  [1497, 1503],
  [1497, 1505],
  [1497, 1507],
  [1497, 1513],
  [1497, 1515],
  [1497, 1517],
  [1499, 1507],
  [1499, 1509],
  [1499, 1511],
  [1499, 1513],
  [1499, 1515],
  [1499, 1519],
  [1501, 1511],
  [1501, 1519],
  [1503, 1511],
  [1503, 1519],
  [1505, 1511],
  [1505, 1519],
  [1507, 1511],
  [1507, 1519]
]

def rowsAtPart144 : Array (List ℕ) := #[
  [244, 250, 252, 254, 256, 258, 260, 270, 272, 274, 276, 278, 280, 284, 286, 288, 290, 292, 294, 296, 308, 310, 312, 314, 316],
  [482, 496, 498, 500, 502, 504, 506, 508, 510, 518, 520, 522, 524, 540, 542, 544],
  [642, 660, 670, 672, 674, 676, 678, 680, 684, 686, 688, 690, 692, 694, 696, 708, 710, 712, 714, 716, 718],
  [724, 750, 752, 754, 756, 758, 760, 768, 770, 772, 774, 776, 778, 780, 788, 790, 792, 794, 796, 798],
  [822, 824, 826, 828, 830, 838, 840, 842, 844, 860, 862, 864],
  [826, 828, 830, 838, 840, 842, 844, 860, 862, 864],
  [822, 838, 840, 842, 844, 860, 862, 864],
  [166, 168, 170, 172, 174, 176, 178, 180, 188, 190, 192, 194, 196, 200, 202, 218, 220, 222, 224, 226, 822, 824, 826, 844, 846, 848, 850, 852, 854, 856, 868, 870, 872, 874, 876, 878],
  [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 60, 62, 64, 66, 68, 1478, 1480, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516, 1518],
  [1446, 1448, 1450, 1452, 1454, 1456, 1458, 1460, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516, 1518],
  [1446, 1448, 1450, 1452, 1454, 1456, 1458, 1460, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516, 1518],
  [1446, 1448, 1478, 1480, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1506, 1508, 1510, 1512, 1514],
  [1446, 1448, 1450, 1452, 1454, 1456, 1458, 1460, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1518],
  [1446, 1448, 1450, 1452, 1454, 1456, 1458, 1460, 1482, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516, 1518],
  [1446, 1448, 1478, 1480, 1482, 1498, 1500, 1502, 1504, 1506],
  [8, 10, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 60, 62, 64, 66, 68, 1452, 1454, 1456, 1478, 1480, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516, 1518],
  [4, 8, 10, 12, 14, 16, 18, 20, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 68, 70, 72, 74, 76],
  [250, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 300, 302, 304, 306, 308, 1446, 1452, 1454, 1456, 1458, 1460, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516, 1518],
  [244, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 298, 300, 308, 310, 312, 314, 316],
  [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 60, 62, 64, 66, 68, 1448, 1478, 1480, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516, 1518]
]

def rowsAtPart145 : Array (List ℕ) := #[
  [244, 250, 252, 254, 256, 258, 260, 270, 272, 274, 276, 278, 280, 296, 298, 300, 302, 304, 316],
  [4, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 38, 40, 60, 62, 64, 76, 78],
  [822, 824, 826, 828, 830, 838, 840, 842, 844, 846, 848, 850, 852, 868, 870, 872, 874, 876, 878],
  [830, 832, 834, 836, 838, 840, 860, 862, 864],
  [250, 262, 264, 266, 268, 270, 272, 274, 276, 280, 300, 302, 304, 306, 308, 1446, 1452, 1454, 1456, 1458, 1460, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516, 1518],
  [10, 12, 14, 22, 24, 26, 28, 30, 32, 34, 36, 40, 60, 62, 64, 66, 68, 1448, 1456, 1458, 1460, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516, 1518],
  [4, 8, 10, 12, 14, 16, 18, 20, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 68, 70, 72, 74, 76],
  [14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 60, 62, 64, 66, 68, 1448, 1450, 1452, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516, 1518],
  [8, 10, 12, 14, 16, 18, 22, 24, 26, 28, 30, 32, 34, 36, 40, 60, 62, 64, 66, 68, 1460, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516, 1518],
  [254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 300, 302, 304, 306, 308, 320, 326, 332, 358, 360, 362, 364, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 398, 1446, 1450, 1452, 1478, 1480, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516, 1518],
  [322, 332, 334, 336, 338, 340, 342, 344, 346, 348, 350, 358, 360, 368, 370, 372, 374, 376, 378, 380, 388, 390, 392, 394, 396],
  [244, 250, 252, 254, 256, 258, 260, 262, 264, 266, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 308, 310, 312, 314, 316],
  [250, 262, 264, 266, 268, 270, 272, 274, 276, 284, 286, 288, 290, 292, 294, 296, 308, 310, 312, 314, 316, 318, 1446, 1452, 1454, 1456, 1458, 1460, 1478, 1480, 1482, 1498, 1500, 1502, 1504, 1506],
  [166, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 206, 208, 210, 212, 214, 216, 218, 230, 232, 234, 236, 238, 830, 832, 834, 836, 840, 842, 844, 860, 862, 864, 866, 868],
  [254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 300, 302, 304, 320, 326, 332, 366, 368, 370, 372, 374, 376, 378, 386, 388, 390, 392, 394, 396, 398, 1446, 1450, 1452, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1506, 1508, 1510, 1512, 1514, 1516, 1518],
  [322, 332, 334, 336, 338, 340, 350, 352, 354, 356, 358, 360, 380, 382, 384],
  [166, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218, 226, 228, 230, 232, 234, 236, 238, 830, 832, 834, 836, 860, 862, 864],
  [166, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218, 230, 232, 234, 236, 238, 830, 832, 834, 836, 860, 862, 864, 866, 868],
  [252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 300, 302, 304, 320, 326, 358, 360, 362, 364, 366, 368, 370, 372, 374, 376, 378, 386, 388, 390, 392, 394, 396, 398, 408, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 1446, 1450, 1478, 1480, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1506, 1508, 1510, 1512, 1514, 1516, 1518],
  [404, 414, 416, 418, 420, 422, 424, 426, 438, 440, 442, 444, 446, 448, 450, 452, 454, 456, 468, 470, 472, 474, 476]
]

def rowsAtPart146 : Array (List ℕ) := #[
  [166, 168, 172, 174, 176, 178, 180, 182, 184, 186, 188, 202, 204, 206, 208, 210, 212, 214, 216, 218, 230, 232, 234, 236, 238, 322, 350, 352, 354, 356, 360, 380, 382, 384, 386, 388, 810, 830, 832, 834, 836, 840, 860, 862, 864, 866, 868],
  [166, 168, 172, 174, 176, 178, 180, 182, 184, 186, 188, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218, 230, 232, 234, 236, 238, 322, 350, 352, 354, 356, 380, 382, 384, 386, 388, 810, 830, 832, 834, 836, 860, 862, 864, 866, 868],
  [404, 414, 416, 418, 420, 430, 432, 434, 436, 438, 440, 442, 444, 460, 462, 464],
  [252, 254, 262, 264, 266, 268, 270, 272, 274, 276, 280, 282, 284, 300, 302, 304, 320, 326, 336, 338, 340, 358, 366, 368, 370, 372, 374, 376, 378, 386, 388, 390, 392, 394, 396, 398, 408, 414, 422, 424, 426, 428, 430, 432, 434, 436, 440, 442, 444, 460, 462, 464, 1446, 1450, 1456, 1458, 1460, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1506, 1508, 1510, 1512, 1514, 1516, 1518],
  [252, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 280, 282, 284, 300, 302, 304, 320, 326, 334, 336, 358, 366, 368, 370, 372, 374, 376, 378, 386, 388, 390, 392, 394, 396, 398, 408, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 440, 442, 444, 460, 462, 464, 480, 486, 490, 496, 518, 526, 528, 530, 532, 534, 536, 538, 546, 548, 550, 552, 554, 556, 558, 1446, 1450, 1454, 1456, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1506, 1508, 1510, 1512, 1514, 1516, 1518],
  [564, 578, 580, 582, 584, 586, 588, 590, 598, 600, 602, 604, 606, 608, 610, 612, 614, 616, 628, 630, 632, 634, 636],
  [564, 578, 580, 582, 584, 586, 598, 600, 604, 606, 608, 610, 612, 614, 616, 628, 630, 632, 634, 636],
  [564, 578, 580, 598, 600, 602, 604, 620, 622, 624, 636, 638],
  [166, 170, 172, 192, 194, 196, 200, 202, 222, 224, 226, 238, 244, 254, 256, 258, 260, 262, 264, 266, 268, 270, 284, 286, 288, 290, 292, 294, 296, 298, 300, 308, 310, 312, 314, 316, 482, 488, 496, 498, 500, 502, 504, 506, 508, 510, 524, 526, 528, 530, 532, 534, 536, 538, 540, 548, 550, 552, 554, 556],
  [166, 168, 170, 172, 192, 194, 196, 218, 220, 222, 224, 226, 238, 482, 496, 498, 500, 502, 504, 506, 508, 510, 520, 522, 524, 526, 528, 530, 532, 534, 536, 548, 550, 552, 554, 556],
  [564, 578, 580, 590, 592, 594, 596, 598, 600, 620, 622, 624, 626, 628],
  [4, 14, 16, 18, 20, 22, 24, 26, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 68, 70, 72, 74, 76, 168, 170, 172, 188, 190, 192, 194, 196, 222, 224, 226, 238, 482, 486, 496, 498, 500, 502, 504, 506, 520, 522, 524, 526, 528, 530, 532, 534, 536, 538, 540, 548, 550, 552, 554, 556],
  [8, 10, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 60, 62, 64, 66, 68, 1452, 1454, 1456, 1458, 1460, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516, 1518],
  [166, 168, 170, 172, 176, 178, 180, 188, 190, 192, 194, 196, 200, 202, 218, 220, 222, 224, 226, 482, 502, 504, 506, 524, 526, 528, 530, 532, 534, 536, 548, 550, 552, 554, 556, 558, 814, 822, 824, 826, 844, 846, 848, 850, 852, 854, 856, 868, 870, 872, 874, 876, 878],
  [166, 170, 172, 174, 176, 178, 180, 192, 194, 196, 200, 202, 218, 220, 222, 224, 226, 238, 244, 262, 264, 266, 268, 270, 284, 286, 288, 290, 292, 294, 296, 308, 310, 312, 314, 316, 808, 822, 824, 826, 828, 830, 844, 846, 848, 850, 852, 854, 856, 868, 870, 872, 874, 876],
  [252, 256, 258, 262, 264, 266, 268, 270, 272, 274, 276, 300, 302, 304, 306, 308, 320, 326, 334, 340, 358, 360, 362, 364, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 398, 408, 416, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 466, 468, 480, 486, 490, 500, 518, 520, 522, 524, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 558, 568, 572, 578, 582, 584, 586, 588, 590, 592, 594, 596, 620, 622, 624, 626, 628, 1446, 1450, 1454, 1460, 1478, 1480, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516, 1518],
  [252, 256, 262, 264, 266, 268, 270, 272, 274, 276, 284, 286, 288, 290, 292, 294, 296, 298, 300, 308, 310, 312, 314, 316, 318, 320, 326, 334, 338, 340, 358, 360, 362, 382, 384, 386, 408, 416, 422, 424, 426, 428, 430, 432, 434, 436, 444, 446, 448, 450, 452, 454, 456, 458, 460, 468, 470, 472, 474, 476, 478, 480, 486, 490, 498, 500, 518, 520, 522, 542, 544, 546, 568, 572, 582, 584, 586, 588, 590, 592, 594, 596, 604, 606, 608, 610, 612, 614, 616, 618, 620, 628, 630, 632, 634, 636, 638, 640, 646, 650, 654, 660, 678, 680, 682, 702, 704, 706, 1446, 1450, 1454, 1458, 1460, 1478, 1480, 1482, 1502, 1504, 1506],
  [252, 256, 260, 262, 264, 266, 268, 270, 272, 274, 276, 300, 302, 304, 320, 326, 334, 338, 358, 360, 362, 364, 366, 368, 370, 372, 374, 376, 378, 386, 388, 390, 392, 394, 396, 398, 408, 416, 420, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 480, 486, 490, 498, 518, 520, 522, 524, 526, 528, 530, 532, 534, 536, 538, 546, 548, 550, 552, 554, 556, 558, 568, 572, 580, 582, 584, 586, 588, 590, 592, 594, 596, 620, 622, 624, 640, 646, 650, 654, 678, 680, 682, 684, 686, 688, 690, 692, 694, 696, 698, 706, 708, 710, 712, 714, 716, 718, 728, 732, 736, 742, 744, 746, 748, 750, 752, 754, 756, 780, 782, 784, 1446, 1450, 1454, 1458, 1478, 1480, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1506, 1508, 1510, 1512, 1514, 1516, 1518],
  [724, 742, 744, 746, 758, 760, 764, 766, 768, 770, 772, 774, 776, 788, 790, 792, 794, 796],
  [642, 660, 662, 664, 666, 678, 680, 684, 686, 688, 690, 692, 694, 696, 708, 710, 712, 716]
]

def rowsAtPart147 : Array (List ℕ) := #[
  [724, 750, 752, 754, 756, 758, 760, 780, 782, 784, 786, 788],
  [642, 660, 670, 672, 674, 676, 678, 680, 700, 702, 704],
  [166, 168, 170, 174, 176, 178, 180, 182, 184, 186, 188, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218, 230, 232, 234, 236, 238, 404, 430, 432, 434, 436, 460, 462, 464, 466, 468, 812, 830, 832, 834, 836, 860, 862, 864, 866, 868],
  [166, 168, 170, 172, 174, 176, 188, 190, 192, 194, 196, 200, 202, 218, 220, 222, 224, 226, 238, 642, 660, 662, 664, 666, 684, 686, 688, 690, 692, 694, 696, 708, 710, 712, 714, 716],
  [166, 168, 170, 172, 174, 178, 180, 182, 184, 186, 188, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218, 230, 232, 234, 236, 238, 564, 590, 592, 594, 596, 620, 622, 624, 626, 628, 816, 830, 832, 834, 836, 860, 862, 864, 866, 868],
  [252, 256, 262, 264, 266, 268, 270, 272, 274, 276, 280, 284, 286, 288, 290, 292, 294, 296, 298, 300, 308, 310, 312, 314, 316, 318, 320, 326, 334, 338, 340, 358, 362, 382, 384, 386, 408, 416, 422, 424, 426, 428, 430, 432, 434, 436, 440, 444, 446, 448, 450, 452, 454, 456, 458, 460, 468, 470, 472, 474, 476, 478, 480, 486, 490, 498, 500, 518, 522, 542, 544, 546, 568, 572, 582, 584, 586, 588, 590, 592, 594, 596, 600, 604, 606, 608, 610, 612, 614, 616, 618, 620, 628, 630, 632, 634, 636, 638, 640, 646, 650, 654, 660, 678, 682, 702, 704, 706, 1446, 1450, 1454, 1458, 1460, 1478, 1482, 1502, 1504, 1506],
  [166, 168, 170, 172, 174, 176, 192, 194, 196, 218, 220, 222, 224, 226, 238, 642, 660, 662, 664, 666, 668, 670, 680, 682, 684, 686, 688, 690, 692, 694, 696, 708, 710, 712, 714, 716],
  [166, 168, 170, 172, 174, 176, 192, 194, 196, 200, 202, 222, 224, 226, 238, 642, 660, 662, 664, 666, 668, 670, 684, 686, 688, 690, 692, 694, 696, 698, 700, 708, 710, 712, 714, 716],
  [4, 8, 18, 20, 22, 24, 26, 28, 30, 44, 46, 48, 50, 52, 54, 56, 68, 70, 72, 74, 76, 170, 172, 174, 176, 192, 194, 196, 200, 202, 218, 220, 222, 224, 226, 238, 642, 646, 648, 660, 662, 664, 666, 668, 670, 684, 686, 688, 690, 692, 694, 696, 708, 710, 712, 714, 716],
  [4, 18, 20, 22, 24, 26, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 68, 70, 72, 74, 76, 168, 170, 172, 174, 176, 188, 190, 192, 194, 196, 222, 224, 226, 238, 642, 646, 660, 662, 664, 666, 680, 682, 684, 686, 688, 690, 692, 694, 696, 698, 700, 708, 710, 712, 714, 716],
  [1519],
  [879],
  [799],
  [719],
  [559],
  [399],
  [319],
  [845],
  [847],
  [849]
]

def rowsAtPart148 : Array (List ℕ) := #[
  [851],
  [853],
  [855],
  [857],
  [869],
  [871],
  [873],
  [875],
  [877],
  [823, 826, 842],
  [827],
  [825, 842],
  [843],
  [823],
  [825],
  [861, 838],
  [863, 838],
  [865, 838],
  [79, 1478, 1480, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [13, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 60, 62, 64, 66, 68, 1452, 1454, 1456, 1478, 1480, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516]
]

def rowsAtPart149 : Array (List ℕ) := #[
  [15, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 60, 62, 64, 66, 68, 1452, 1454, 1456, 1478, 1480, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [23, 68],
  [1453, 1448, 1478, 1480, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [1455, 1448, 1478, 1480, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [1457, 1448, 1478, 1480, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [11, 14, 20, 1452, 1448, 1450, 18, 24, 26, 28, 30, 32, 34, 36, 60, 62, 64, 66, 68, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [21, 1460, 18, 24, 26, 28, 30, 32, 34, 36, 60, 62, 64, 66, 68, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [20, 1448, 1450, 18, 24, 26, 28, 30, 32, 34, 36, 60, 62, 64, 66, 68, 1478, 1480, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [287, 296, 300, 302, 304, 316],
  [289, 296, 300, 302, 304, 316],
  [291, 296, 300, 302, 304, 316],
  [293, 296, 300, 302, 304, 316],
  [309, 316],
  [311, 316],
  [313, 316],
  [317, 1458, 1452, 1454, 1456, 1446, 1460, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [269, 250, 276, 270, 272, 274, 280, 316],
  [263, 276, 270, 272, 274, 280, 316],
  [265, 276, 270, 272, 274, 280, 316],
  [267, 276, 270, 272, 274, 280, 316]
]

def rowsAtPart150 : Array (List ℕ) := #[
  [250, 276, 270, 272, 274, 280, 300, 302, 304, 1458, 1452, 1454, 1456, 1446, 1460, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [497, 500, 520, 518, 522, 524, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 568, 572, 588, 590, 592, 594, 596, 620, 622, 624, 626, 578, 582, 584, 586, 628, 408, 466, 468, 416, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 1454, 1460, 334, 360, 326, 320, 340, 358, 362, 364, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 1450, 1480, 251, 266, 264, 262, 276, 270, 272, 274, 300, 302, 304, 308, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [500, 502, 504, 506, 508, 510, 520, 540, 542, 544, 482, 518, 522, 524, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 568, 572, 588, 590, 592, 594, 596, 620, 622, 624, 626, 578, 582, 584, 586, 628, 408, 466, 468, 416, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 1454, 1460, 334, 360, 326, 320, 340, 358, 362, 364, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 1450, 1480, 251, 266, 264, 262, 276, 270, 272, 274, 300, 302, 304, 308, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [1449, 1456, 415, 440, 501, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 1454, 333, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 1450, 251, 266, 264, 262, 276, 270, 272, 274, 280, 300, 302, 304, 1446, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [1456, 1452, 415, 440, 501, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 1454, 333, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 1460, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 1450, 1480, 251, 266, 264, 262, 276, 270, 272, 274, 280, 300, 302, 304, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [1457, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [415, 440, 501, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 1454, 333, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 1460, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 1450, 1480, 251, 276, 270, 272, 274, 280, 300, 302, 304, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [1453, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [1448, 1454, 1460, 1450, 1480, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [416, 414, 440, 1449, 333, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 1460, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 1450, 1480, 251, 276, 270, 272, 274, 280, 300, 302, 304, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [440, 501, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 1454, 333, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 1460, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 1450, 1480, 251, 276, 270, 272, 274, 280, 300, 302, 304, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [441, 1449, 333, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 1450, 1480, 251, 276, 270, 272, 274, 300, 302, 304, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [414, 1449, 333, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 1460, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 1450, 1480, 251, 276, 270, 272, 274, 280, 300, 302, 304, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [547, 496, 500, 518],
  [496, 480, 486, 490, 500, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 444, 442, 420, 440, 1508, 1506, 1454, 333, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 1450, 1456, 251, 276, 270, 272, 274, 280, 300, 302, 304, 1446, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [569, 590, 592, 594, 596, 620, 578, 628],
  [573, 590, 592, 594, 596, 620, 578, 628],
  [572, 568, 500, 506, 508, 510, 520, 540, 542, 544, 482, 518, 522, 524, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 502, 504, 1516, 590, 592, 594, 596, 620, 622, 624, 626, 578, 582, 584, 586, 628, 408, 466, 468, 416, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 1454, 1460, 334, 360, 326, 320, 340, 358, 362, 364, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 1450, 1480, 251, 266, 264, 262, 276, 270, 272, 274, 300, 302, 304, 308, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514],
  [590, 592, 594, 596, 620, 622, 624, 626, 578, 582, 584, 586, 628, 497, 500, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 468, 466, 416, 1454, 333, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 1460, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 1450, 1480, 251, 276, 270, 272, 274, 300, 302, 304, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [591, 578, 582, 584, 586, 628]
]

def rowsAtPart151 : Array (List ℕ) := #[
  [361, 332, 326, 320, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1449, 1450, 1452, 300, 302, 304, 1446, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [363, 340, 334, 360, 332, 358, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396],
  [340, 334, 360, 332, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 308, 1450, 1480, 300, 302, 304, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [341, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 308, 1450, 1480, 300, 302, 304, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [1454, 1448, 1516, 1450, 1480, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514],
  [1448, 1450, 1480, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [332, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1450, 1480, 300, 302, 304, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [503, 496, 500, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 444, 442, 420, 440, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 333, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1508, 1506, 1454, 1450, 1456, 300, 302, 304, 1446, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [505, 496, 500, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 444, 442, 420, 440, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 333, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1508, 1506, 1454, 1450, 1456, 300, 302, 304, 1446, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [507, 496, 500, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 444, 442, 420, 440, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 333, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1508, 1506, 1454, 1450, 1456, 300, 302, 304, 1446, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [509, 496, 500, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 444, 442, 420, 440, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 333, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1508, 1506, 1454, 1450, 1456, 300, 302, 304, 1446, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [511, 496, 500, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 444, 442, 420, 440, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 333, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1508, 1506, 1454, 1450, 1456, 300, 302, 304, 1446, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [541, 496, 500, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 444, 442, 420, 440, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 333, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1508, 1506, 1454, 1450, 1456, 300, 302, 304, 1446, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [543, 496, 500, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 444, 442, 420, 440, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 333, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1508, 1506, 1454, 1450, 1456, 300, 302, 304, 1446, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [545, 496, 500, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 444, 442, 420, 440, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 333, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1508, 1506, 1454, 1450, 1456, 300, 302, 304, 1446, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [483, 496, 500, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 444, 442, 420, 440, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 333, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1508, 1506, 1454, 1450, 1456, 300, 302, 304, 1446, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [521, 496, 500, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 444, 442, 420, 440, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 333, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1508, 1506, 1454, 1450, 1456, 300, 302, 304, 1446, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [523, 496, 500, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 444, 442, 420, 440, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 333, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1508, 1506, 1454, 1450, 1456, 300, 302, 304, 1446, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [592, 594, 596, 620, 622, 624, 626, 578, 582, 584, 586, 628, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1450, 1480, 300, 302, 304, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [593, 578, 582, 584, 586, 628]
]

def rowsAtPart152 : Array (List ℕ) := #[
  [595, 578, 582, 584, 586, 628],
  [597, 578, 582, 584, 586, 628],
  [621, 578, 582, 584, 586, 628],
  [623, 578, 582, 584, 586, 628],
  [625, 578, 582, 584, 586, 628],
  [578, 582, 584, 586, 628, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1450, 1480, 300, 302, 304, 1446, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [525, 496, 500, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 444, 442, 420, 440, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 333, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1508, 1506, 1454, 1450, 1456, 300, 302, 304, 1446, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [496, 500, 518, 526, 528, 530, 532, 534, 536, 538, 550, 552, 554, 556, 444, 442, 420, 440, 408, 418, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 333, 326, 320, 358, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 1508, 1506, 1454, 1450, 1456, 300, 302, 304, 1446, 1478, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514, 1516],
  [839, 227],
  [227],
  [663, 642, 660, 670, 678, 680, 684, 686, 688, 690, 692, 694, 696, 708, 710, 712, 714, 716],
  [665, 642, 660, 670, 678, 680, 684, 686, 688, 690, 692, 694, 696, 708, 710, 712, 714, 716],
  [642, 660, 716, 670, 678, 680, 684, 686, 688, 690, 692, 694, 696, 708, 710, 712, 714],
  [419, 408, 422, 424, 426, 428, 430, 432, 434, 436, 460, 462, 464, 388, 386, 338, 336, 340, 358, 326, 320, 366, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396, 251, 276, 270, 272, 274, 300, 302, 304, 1508, 1506, 1460, 1458, 1450, 1446, 1496, 1498, 1516, 1456, 1478, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [583, 564, 620, 622, 624, 578],
  [585, 564, 620, 622, 624, 578],
  [587, 564, 620, 622, 624, 578],
  [527],
  [529],
  [531]
]

def rowsAtPart153 : Array (List ℕ) := #[
  [533],
  [535],
  [537],
  [551],
  [553],
  [555],
  [557],
  [423, 430, 432, 434, 436, 460, 462, 464],
  [425, 430, 432, 434, 436, 460, 462, 464],
  [427, 430, 432, 434, 436, 460, 462, 464],
  [431],
  [433],
  [435],
  [437],
  [461],
  [463],
  [465],
  [423],
  [425],
  [427]
]

def rowsAtPart154 : Array (List ℕ) := #[
  [327, 340, 358, 368, 370, 372, 374, 376, 378, 390, 392, 394, 396],
  [369],
  [371],
  [373],
  [375],
  [377],
  [379],
  [391],
  [393],
  [395],
  [397],
  [277, 316],
  [271, 316],
  [273, 316],
  [275, 316],
  [301, 316],
  [303, 316],
  [305],
  [25, 68],
  [27, 68]
]

def rowsAtPart155 : Array (List ℕ) := #[
  [29, 68],
  [31, 68],
  [33, 60, 62, 64, 68, 78],
  [35, 60, 62, 64, 68, 78],
  [61, 68],
  [63, 68],
  [65, 68],
  [69, 78],
  [409, 416, 414, 418],
  [5, 18, 1447, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [77, 18, 1447, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [39, 18, 1447, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [41, 18, 1447, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [17, 18, 1447, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [13, 20, 18, 1454, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [14, 8, 12, 20, 16, 40, 38, 76, 4, 18, 1447, 78, 1496, 1498, 1516, 1452, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [15, 20, 18, 1454, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [9, 18, 1447, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [20, 18, 1447, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [18, 1447, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514]
]

def rowsAtPart156 : Array (List ℕ) := #[
  [1447, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [1459, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [1460, 19, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [1461, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [1448, 1446, 1480, 1516, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1510, 1512, 1514],
  [351, 362, 360, 326, 358, 366, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [320, 364, 332, 362, 360, 326, 358, 366, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [364, 332, 362, 360, 340, 358, 366, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [332, 362, 360, 340, 358, 366, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [281, 316, 1506, 1504, 1502, 1500, 1454, 1460, 1458, 1446, 1498, 1452, 1456, 1480, 1478, 1482],
  [333, 326, 358, 366, 408, 414, 418, 428, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [340, 358, 366, 408, 414, 418, 428, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [358, 366, 408, 414, 418, 428, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [366, 408, 414, 418, 428, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [367],
  [414, 418, 1514, 428, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512],
  [332, 358, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [539],
  [833, 830, 860, 862, 864],
  [835, 830, 860, 862, 864]
]

def rowsAtPart157 : Array (List ℕ) := #[
  [834, 830, 168, 172, 174, 230, 864, 832, 182, 184, 186, 188, 176, 202, 200, 206, 208, 210, 212, 214, 216, 218, 178, 180, 232, 234, 236, 238, 166, 170, 204, 228, 860, 862],
  [830, 860, 862, 864, 193, 200, 238, 168, 170, 172, 166, 174, 218],
  [861],
  [327, 340, 358],
  [833, 830, 862, 864],
  [835, 830, 862, 864],
  [231, 180, 178, 176, 202, 188, 192, 174, 200, 166, 218, 172, 170, 168],
  [233, 180, 178, 176, 202, 188, 192, 174, 200, 166, 218, 172, 170, 168],
  [235, 180, 178, 176, 202, 188, 192, 174, 200, 166, 218, 172, 170, 168],
  [237, 180, 178, 176, 202, 188, 192, 174, 200, 166, 218, 172, 170, 168],
  [519, 181, 202, 314, 298, 296, 294, 292, 290, 288, 286, 284, 268, 260, 258, 256, 254, 244, 266, 264, 262, 316, 192, 200, 166, 172, 170, 238],
  [418, 428, 358, 518, 582, 584, 586, 628, 578, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [428, 358, 518, 582, 584, 586, 628, 578, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [429],
  [359, 284, 282, 278, 268, 260, 258, 256, 254, 266, 264, 262, 280, 302, 300, 274, 272, 270, 276, 1508, 1506, 1450, 1446, 1496, 1498, 1516, 1452, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [583, 578],
  [585, 578],
  [587, 578],
  [586, 582, 518, 358, 1514, 584, 578, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512],
  [578, 518, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514]
]

def rowsAtPart158 : Array (List ℕ) := #[
  [660, 670, 678, 680, 682, 684, 686, 688, 690, 692, 694, 696, 708, 710, 712, 714, 716, 546, 544, 542, 522, 520, 498, 490, 486, 480, 500, 478, 476, 474, 472, 470, 468, 458, 456, 454, 452, 450, 448, 446, 444, 416, 408, 638, 636, 634, 632, 630, 628, 620, 618, 616, 614, 612, 610, 608, 606, 604, 596, 594, 592, 590, 588, 586, 584, 582, 572, 568, 386, 384, 382, 362, 360, 338, 334, 320, 340, 358, 518, 314, 298, 296, 294, 292, 290, 288, 286, 284, 268, 256, 252, 266, 264, 262, 316, 1506, 1504, 1502, 1454, 1450, 1460, 1458, 1446, 1480, 1478, 1482],
  [729, 750, 752, 754, 756, 780],
  [733, 750, 752, 754, 756, 780],
  [737, 750, 752, 754, 756, 780],
  [743, 750, 752, 754, 756, 780],
  [745, 750, 752, 754, 756, 780],
  [747, 750, 752, 754, 756, 780],
  [746, 728, 1458, 252, 260, 262, 264, 266, 268, 270, 272, 274, 276, 300, 302, 256, 320, 326, 338, 358, 360, 362, 364, 334, 388, 416, 408, 420, 490, 498, 518, 520, 522, 524, 546, 548, 568, 572, 580, 582, 584, 586, 588, 590, 592, 594, 596, 620, 622, 624, 480, 486, 650, 654, 678, 680, 682, 684, 686, 688, 690, 692, 694, 696, 698, 706, 708, 710, 712, 714, 716, 640, 646, 1516, 732, 736, 742, 744, 750, 752, 754, 756, 780, 782, 784, 386, 1450, 1454, 1446, 1478, 1480, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1496, 1498, 1506, 1508, 1510, 1512, 1514],
  [750, 752, 754, 756, 780, 782, 784, 661, 678, 680, 682, 684, 686, 688, 690, 692, 694, 696, 708, 710, 712, 714, 716, 418, 518, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [751],
  [753],
  [755],
  [757],
  [781],
  [783],
  [785],
  [678, 680, 682, 684, 686, 688, 690, 692, 694, 696, 708, 710, 712, 714, 716, 408, 518, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [679, 684, 686, 688, 690, 692, 694, 696, 708, 710, 712, 714, 716, 181, 202, 192, 200, 166, 172, 170, 238, 168],
  [681, 684, 686, 688, 690, 692, 694, 696, 708, 710, 712, 714, 716, 181, 202, 192, 200, 166, 172, 170, 238, 168],
  [684, 686, 688, 690, 692, 694, 696, 708, 710, 712, 714, 716, 408, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514, 181, 202, 192, 200, 166, 172, 170, 238, 168]
]

def rowsAtPart159 : Array (List ℕ) := #[
  [685],
  [687],
  [689],
  [691],
  [693],
  [695],
  [697],
  [709],
  [711],
  [713],
  [716, 408, 168, 1496, 1498, 1516, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514, 181, 202, 192, 200, 166, 172, 170, 238],
  [717],
  [409],
  [1498, 1516, 168, 1488, 238, 1480, 1478, 1482, 1484, 1486, 1490, 1492, 1494, 1510, 1512, 1514, 181, 202, 192, 200, 166, 172, 170],
  [1499, 1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [1480, 1478, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514, 181, 202, 192, 200, 166, 172, 170, 238, 168],
  [1481, 1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514],
  [1480, 1482, 168, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514, 181, 202, 192, 200, 166, 172, 170, 238],
  [1482, 1484, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514, 181, 202, 192, 200, 166, 172, 170, 238, 168],
  [1483, 1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514]
]

def rowsAtPart160 : Array (List ℕ) := #[
  [1482, 1486, 168, 1488, 1490, 1492, 1494, 1510, 1512, 1514, 181, 202, 192, 200, 166, 172, 170, 238],
  [1486, 1488, 1490, 1492, 1494, 1510, 1512, 1514, 181, 202, 192, 200, 166, 172, 170, 238, 168],
  [1487, 1490, 1492, 1494, 1510, 1512, 1514],
  [1486, 1490, 168, 1492, 1494, 1510, 1512, 1514, 181, 202, 192, 200, 166, 172, 170, 238],
  [1490, 1492, 1494, 1510, 1512, 1514, 181, 202, 192, 200, 166, 172, 170, 238, 168],
  [1491],
  [1493],
  [1495],
  [1511],
  [1513],
  [1515],
  [1487],
  [1457, 1448, 1488],
  [1453, 1448, 1488],
  [1461, 1496, 1498, 1516, 1488],
  [1455, 1448, 1488],
  [1459, 1496, 1498, 1516, 1488],
  [1496, 1448, 1446, 1498, 1516, 1488],
  [1448, 1446, 1498, 1516, 1488],
  [642, 660, 714, 678, 680]
]

def rowsAtPart161 : Array (List ℕ) := #[
  [830, 862, 864, 195, 188, 218, 180, 202, 200, 166, 172, 170, 238, 168],
  [863],
  [865],
  [221, 830, 188, 218, 180, 202, 200, 166, 172, 170, 238, 168],
  [1449, 1498, 1516, 1488, 682, 678, 680, 714, 518],
  [1498, 1516, 1488, 682, 678, 680, 714, 518],
  [1499, 1488],
  [1488, 682, 678, 680, 714, 518],
  [1489],
  [1483],
  [1499],
  [678, 680, 518, 714],
  [1446, 1484, 1516, 509, 496, 548, 294, 296, 314, 316, 258, 254, 284, 256, 260, 268, 262, 264, 266],
  [1484, 1516, 509, 496, 548, 294, 296, 314, 316, 258, 254, 284, 256, 260, 268, 262, 264, 266],
  [1516, 509, 266, 496, 548, 294, 296, 314, 316, 258, 254, 284, 256, 260, 268, 262, 264],
  [1517],
  [1446, 1484, 511, 496, 548, 294, 296, 314, 316, 258, 254, 284, 256, 260, 268, 262, 264, 266],
  [1484, 511, 496, 548, 294, 296, 314, 316, 258, 254, 284, 256, 260, 268, 262, 264, 266],
  [1485],
  [1481]
]

def rowsAtPart162 : Array (List ℕ) := #[
  [1446, 503, 496, 548, 294, 296, 314, 316, 258, 254, 284, 256, 260, 268, 262, 264, 266],
  [1447],
  [1448],
  [1451],
  [1453],
  [1455],
  [1457],
  [1459],
  [1461],
  [1479],
  [1497],
  [1501],
  [1503],
  [1505],
  [1507],
  [1509],
  [79],
  [19],
  [69],
  [23]
]

def rowsAtPart163 : Array (List ℕ) := #[
  [25],
  [27],
  [29],
  [31],
  [61],
  [63],
  [65],
  [33],
  [35],
  [505, 496, 548, 440, 418, 326, 358, 282, 252, 316, 258, 284, 260, 268, 262, 264, 266],
  [496, 548, 524, 500, 298, 244, 294, 296, 314, 316, 258, 254, 284, 498, 256, 260, 268, 262, 264, 266, 196, 222, 224, 194, 202, 192, 200, 166, 172, 170, 238],
  [831],
  [833],
  [835],
  [839, 236, 234, 232, 230, 216, 214, 212, 210, 208, 206, 204, 186, 184, 182, 178, 174, 579, 188, 218, 180, 202, 200, 166, 172, 170, 238, 168],
  [815],
  [317],
  [281],
  [309],
  [311]
]

def rowsAtPart164 : Array (List ℕ) := #[
  [313],
  [277],
  [271],
  [273],
  [275],
  [301],
  [303],
  [250],
  [263],
  [265],
  [267],
  [245],
  [253],
  [255],
  [257],
  [259],
  [261],
  [269],
  [279],
  [283]
]

def rowsAtPart165 : Array (List ℕ) := #[
  [285],
  [287],
  [289],
  [291],
  [293],
  [295],
  [297],
  [299],
  [315],
  [359],
  [341],
  [332],
  [327],
  [321],
  [323],
  [335],
  [337],
  [339],
  [351],
  [353]
]

def rowsAtPart166 : Array (List ℕ) := #[
  [355],
  [357],
  [361],
  [363],
  [381],
  [383],
  [385],
  [387],
  [389],
  [419],
  [414],
  [441],
  [405],
  [417],
  [421],
  [443],
  [445],
  [447],
  [449],
  [451]
]

def rowsAtPart167 : Array (List ℕ) := #[
  [453],
  [455],
  [457],
  [459],
  [467],
  [469],
  [471],
  [473],
  [475],
  [477],
  [479],
  [175, 220, 194, 188, 497, 218, 180, 202, 192, 200, 166, 172, 170, 168],
  [191, 236, 234, 232, 230, 178, 176, 174, 188, 218, 180, 202, 200, 166, 172, 170, 238, 168],
  [197, 236, 234, 232, 230, 178, 176, 174, 188, 218, 180, 202, 200, 166, 172, 170, 238, 168],
  [223, 236, 234, 232, 230, 178, 176, 174, 188, 218, 180, 202, 200, 166, 172, 170, 238, 168],
  [178, 176, 174, 188, 218, 202, 192, 200, 166, 172, 170, 238, 168],
  [680, 714, 224, 222, 196, 176, 174, 220, 194, 518, 218, 192, 166, 172, 170, 238, 168],
  [714, 176, 188, 518, 218, 202, 192, 200, 166, 172, 170, 238, 168],
  [715],
  [176, 174, 188, 218, 202, 192, 200, 166, 172, 170, 238, 168]
]

def rowsAtPart168 : Array (List ℕ) := #[
  [519, 177, 194, 202, 192, 200, 166, 172, 170, 238],
  [174, 188, 218, 202, 192, 200, 166, 172, 170, 238, 168],
  [188, 218, 202, 192, 200, 166, 172, 170, 238, 168],
  [519, 224, 222, 220, 196, 194, 218, 192, 166, 172, 170, 238, 168],
  [218, 202, 168, 192, 200, 166, 172, 170, 238],
  [681, 202, 192, 200, 166, 172, 170, 238, 168],
  [679, 219, 238],
  [202, 192, 168, 238, 200, 166, 172, 170],
  [192, 200, 168, 238, 170, 166, 172],
  [200, 166, 168, 238, 170, 172],
  [166, 172, 168, 238, 170],
  [518, 681],
  [9, 40, 14, 20, 519, 172, 170, 238, 168],
  [40, 36, 66, 519, 172, 170, 238, 168],
  [36, 66, 519, 172, 170, 238, 168],
  [37, 519, 172, 170, 238, 168],
  [519, 172, 170, 238, 168],
  [67, 172, 170, 238, 168],
  [44, 46, 48, 50, 52, 54, 56, 70, 72, 74, 4, 76, 20, 40, 172, 170, 238, 168],
  [45, 20, 66]
]

def rowsAtPart169 : Array (List ℕ) := #[
  [47, 20, 66],
  [49, 20, 66],
  [51, 20, 66],
  [53, 20, 66],
  [55, 20, 66],
  [57, 20, 66],
  [71, 20, 66],
  [73, 20, 66],
  [75, 20, 66],
  [5, 20, 66],
  [20, 40, 172, 170, 238, 168],
  [21, 66],
  [172, 170, 168, 238],
  [841, 170, 238, 168],
  [170, 238, 168],
  [839, 238, 168],
  [238, 168],
  [168],
  [167],
  [171]
]

def rowsAtPart170 : Array (List ℕ) := #[
  [173],
  [175],
  [177],
  [179],
  [181],
  [193],
  [195],
  [197],
  [201],
  [203],
  [219],
  [221],
  [223],
  [225],
  [239],
  [841],
  [838],
  [809],
  [829],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 1700 then (if i < 840 then (if i < 420 then (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])))) else (if i < 300 then (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))) else (if i < 360 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD [])) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))))) else (if i < 620 then (if i < 520 then (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []))) else (if i < 560 then (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD []) else (if i < 580 then rowsAtPart28[i-560]?.getD [] else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD [])))) else (if i < 720 then (if i < 660 then (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD []) else (if i < 680 then rowsAtPart33[i-660]?.getD [] else (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD []))) else (if i < 780 then (if i < 740 then rowsAtPart36[i-720]?.getD [] else (if i < 760 then rowsAtPart37[i-740]?.getD [] else rowsAtPart38[i-760]?.getD [])) else (if i < 800 then rowsAtPart39[i-780]?.getD [] else (if i < 820 then rowsAtPart40[i-800]?.getD [] else rowsAtPart41[i-820]?.getD [])))))) else (if i < 1260 then (if i < 1040 then (if i < 940 then (if i < 880 then (if i < 860 then rowsAtPart42[i-840]?.getD [] else rowsAtPart43[i-860]?.getD []) else (if i < 900 then rowsAtPart44[i-880]?.getD [] else (if i < 920 then rowsAtPart45[i-900]?.getD [] else rowsAtPart46[i-920]?.getD []))) else (if i < 980 then (if i < 960 then rowsAtPart47[i-940]?.getD [] else rowsAtPart48[i-960]?.getD []) else (if i < 1000 then rowsAtPart49[i-980]?.getD [] else (if i < 1020 then rowsAtPart50[i-1000]?.getD [] else rowsAtPart51[i-1020]?.getD [])))) else (if i < 1140 then (if i < 1080 then (if i < 1060 then rowsAtPart52[i-1040]?.getD [] else rowsAtPart53[i-1060]?.getD []) else (if i < 1100 then rowsAtPart54[i-1080]?.getD [] else (if i < 1120 then rowsAtPart55[i-1100]?.getD [] else rowsAtPart56[i-1120]?.getD []))) else (if i < 1200 then (if i < 1160 then rowsAtPart57[i-1140]?.getD [] else (if i < 1180 then rowsAtPart58[i-1160]?.getD [] else rowsAtPart59[i-1180]?.getD [])) else (if i < 1220 then rowsAtPart60[i-1200]?.getD [] else (if i < 1240 then rowsAtPart61[i-1220]?.getD [] else rowsAtPart62[i-1240]?.getD []))))) else (if i < 1480 then (if i < 1360 then (if i < 1300 then (if i < 1280 then rowsAtPart63[i-1260]?.getD [] else rowsAtPart64[i-1280]?.getD []) else (if i < 1320 then rowsAtPart65[i-1300]?.getD [] else (if i < 1340 then rowsAtPart66[i-1320]?.getD [] else rowsAtPart67[i-1340]?.getD []))) else (if i < 1420 then (if i < 1380 then rowsAtPart68[i-1360]?.getD [] else (if i < 1400 then rowsAtPart69[i-1380]?.getD [] else rowsAtPart70[i-1400]?.getD [])) else (if i < 1440 then rowsAtPart71[i-1420]?.getD [] else (if i < 1460 then rowsAtPart72[i-1440]?.getD [] else rowsAtPart73[i-1460]?.getD [])))) else (if i < 1580 then (if i < 1520 then (if i < 1500 then rowsAtPart74[i-1480]?.getD [] else rowsAtPart75[i-1500]?.getD []) else (if i < 1540 then rowsAtPart76[i-1520]?.getD [] else (if i < 1560 then rowsAtPart77[i-1540]?.getD [] else rowsAtPart78[i-1560]?.getD []))) else (if i < 1640 then (if i < 1600 then rowsAtPart79[i-1580]?.getD [] else (if i < 1620 then rowsAtPart80[i-1600]?.getD [] else rowsAtPart81[i-1620]?.getD [])) else (if i < 1660 then rowsAtPart82[i-1640]?.getD [] else (if i < 1680 then rowsAtPart83[i-1660]?.getD [] else rowsAtPart84[i-1680]?.getD []))))))) else (if i < 2560 then (if i < 2120 then (if i < 1900 then (if i < 1800 then (if i < 1740 then (if i < 1720 then rowsAtPart85[i-1700]?.getD [] else rowsAtPart86[i-1720]?.getD []) else (if i < 1760 then rowsAtPart87[i-1740]?.getD [] else (if i < 1780 then rowsAtPart88[i-1760]?.getD [] else rowsAtPart89[i-1780]?.getD []))) else (if i < 1840 then (if i < 1820 then rowsAtPart90[i-1800]?.getD [] else rowsAtPart91[i-1820]?.getD []) else (if i < 1860 then rowsAtPart92[i-1840]?.getD [] else (if i < 1880 then rowsAtPart93[i-1860]?.getD [] else rowsAtPart94[i-1880]?.getD [])))) else (if i < 2000 then (if i < 1940 then (if i < 1920 then rowsAtPart95[i-1900]?.getD [] else rowsAtPart96[i-1920]?.getD []) else (if i < 1960 then rowsAtPart97[i-1940]?.getD [] else (if i < 1980 then rowsAtPart98[i-1960]?.getD [] else rowsAtPart99[i-1980]?.getD []))) else (if i < 2060 then (if i < 2020 then rowsAtPart100[i-2000]?.getD [] else (if i < 2040 then rowsAtPart101[i-2020]?.getD [] else rowsAtPart102[i-2040]?.getD [])) else (if i < 2080 then rowsAtPart103[i-2060]?.getD [] else (if i < 2100 then rowsAtPart104[i-2080]?.getD [] else rowsAtPart105[i-2100]?.getD []))))) else (if i < 2340 then (if i < 2220 then (if i < 2160 then (if i < 2140 then rowsAtPart106[i-2120]?.getD [] else rowsAtPart107[i-2140]?.getD []) else (if i < 2180 then rowsAtPart108[i-2160]?.getD [] else (if i < 2200 then rowsAtPart109[i-2180]?.getD [] else rowsAtPart110[i-2200]?.getD []))) else (if i < 2280 then (if i < 2240 then rowsAtPart111[i-2220]?.getD [] else (if i < 2260 then rowsAtPart112[i-2240]?.getD [] else rowsAtPart113[i-2260]?.getD [])) else (if i < 2300 then rowsAtPart114[i-2280]?.getD [] else (if i < 2320 then rowsAtPart115[i-2300]?.getD [] else rowsAtPart116[i-2320]?.getD [])))) else (if i < 2440 then (if i < 2380 then (if i < 2360 then rowsAtPart117[i-2340]?.getD [] else rowsAtPart118[i-2360]?.getD []) else (if i < 2400 then rowsAtPart119[i-2380]?.getD [] else (if i < 2420 then rowsAtPart120[i-2400]?.getD [] else rowsAtPart121[i-2420]?.getD []))) else (if i < 2500 then (if i < 2460 then rowsAtPart122[i-2440]?.getD [] else (if i < 2480 then rowsAtPart123[i-2460]?.getD [] else rowsAtPart124[i-2480]?.getD [])) else (if i < 2520 then rowsAtPart125[i-2500]?.getD [] else (if i < 2540 then rowsAtPart126[i-2520]?.getD [] else rowsAtPart127[i-2540]?.getD [])))))) else (if i < 2980 then (if i < 2760 then (if i < 2660 then (if i < 2600 then (if i < 2580 then rowsAtPart128[i-2560]?.getD [] else rowsAtPart129[i-2580]?.getD []) else (if i < 2620 then rowsAtPart130[i-2600]?.getD [] else (if i < 2640 then rowsAtPart131[i-2620]?.getD [] else rowsAtPart132[i-2640]?.getD []))) else (if i < 2700 then (if i < 2680 then rowsAtPart133[i-2660]?.getD [] else rowsAtPart134[i-2680]?.getD []) else (if i < 2720 then rowsAtPart135[i-2700]?.getD [] else (if i < 2740 then rowsAtPart136[i-2720]?.getD [] else rowsAtPart137[i-2740]?.getD [])))) else (if i < 2860 then (if i < 2800 then (if i < 2780 then rowsAtPart138[i-2760]?.getD [] else rowsAtPart139[i-2780]?.getD []) else (if i < 2820 then rowsAtPart140[i-2800]?.getD [] else (if i < 2840 then rowsAtPart141[i-2820]?.getD [] else rowsAtPart142[i-2840]?.getD []))) else (if i < 2920 then (if i < 2880 then rowsAtPart143[i-2860]?.getD [] else (if i < 2900 then rowsAtPart144[i-2880]?.getD [] else rowsAtPart145[i-2900]?.getD [])) else (if i < 2940 then rowsAtPart146[i-2920]?.getD [] else (if i < 2960 then rowsAtPart147[i-2940]?.getD [] else rowsAtPart148[i-2960]?.getD []))))) else (if i < 3200 then (if i < 3080 then (if i < 3020 then (if i < 3000 then rowsAtPart149[i-2980]?.getD [] else rowsAtPart150[i-3000]?.getD []) else (if i < 3040 then rowsAtPart151[i-3020]?.getD [] else (if i < 3060 then rowsAtPart152[i-3040]?.getD [] else rowsAtPart153[i-3060]?.getD []))) else (if i < 3140 then (if i < 3100 then rowsAtPart154[i-3080]?.getD [] else (if i < 3120 then rowsAtPart155[i-3100]?.getD [] else rowsAtPart156[i-3120]?.getD [])) else (if i < 3160 then rowsAtPart157[i-3140]?.getD [] else (if i < 3180 then rowsAtPart158[i-3160]?.getD [] else rowsAtPart159[i-3180]?.getD [])))) else (if i < 3300 then (if i < 3240 then (if i < 3220 then rowsAtPart160[i-3200]?.getD [] else rowsAtPart161[i-3220]?.getD []) else (if i < 3260 then rowsAtPart162[i-3240]?.getD [] else (if i < 3280 then rowsAtPart163[i-3260]?.getD [] else rowsAtPart164[i-3280]?.getD []))) else (if i < 3360 then (if i < 3320 then rowsAtPart165[i-3300]?.getD [] else (if i < 3340 then rowsAtPart166[i-3320]?.getD [] else rowsAtPart167[i-3340]?.getD [])) else (if i < 3380 then rowsAtPart168[i-3360]?.getD [] else (if i < 3400 then rowsAtPart169[i-3380]?.getD [] else rowsAtPart170[i-3400]?.getD []))))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 4),
  (1, 0, 2, 5),
  (1, 0, 2, 6),
  (1, 0, 2, 7),
  (1, 0, 2, 8),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 2, 14),
  (1, 0, 2, 15),
  (1, 0, 2, 16),
  (1, 0, 2, 17),
  (1, 0, 2, 18),
  (1, 0, 2, 30),
  (1, 0, 2, 31),
  (1, 0, 2, 32),
  (1, 0, 2, 33),
  (1, 0, 2, 34),
  (1, 0, 4, 5)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 4, 6),
  (1, 0, 4, 7),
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
  (1, 0, 4, 25)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 4, 26),
  (1, 0, 4, 27),
  (1, 0, 4, 28),
  (1, 0, 4, 29),
  (1, 0, 4, 30),
  (1, 0, 4, 31),
  (1, 0, 4, 32),
  (1, 0, 4, 33),
  (1, 0, 4, 34),
  (1, 0, 4, 35),
  (1, 0, 4, 36),
  (1, 0, 4, 37),
  (1, 0, 4, 38),
  (1, 0, 4, 39),
  (1, 0, 5, 6),
  (1, 0, 5, 7),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 11)
]

def keysAtPart3 : Array (Key) := #[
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
  (1, 0, 5, 26),
  (1, 0, 5, 27),
  (1, 0, 5, 28),
  (1, 0, 5, 29),
  (1, 0, 5, 30),
  (1, 0, 5, 31)
]

def keysAtPart4 : Array (Key) := #[
  (1, 0, 5, 32),
  (1, 0, 5, 33),
  (1, 0, 5, 34),
  (1, 0, 5, 35),
  (1, 0, 5, 36),
  (1, 0, 5, 37),
  (1, 0, 5, 38),
  (1, 0, 5, 39),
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
  (1, 0, 6, 20)
]

def keysAtPart5 : Array (Key) := #[
  (1, 0, 6, 30),
  (1, 0, 6, 31),
  (1, 0, 6, 32),
  (1, 0, 6, 33),
  (1, 0, 6, 34),
  (1, 0, 6, 38),
  (1, 0, 6, 39),
  (1, 0, 7, 9),
  (1, 0, 7, 10),
  (1, 0, 7, 11),
  (1, 0, 7, 12),
  (1, 0, 7, 13),
  (1, 0, 7, 14),
  (1, 0, 7, 15),
  (1, 0, 7, 16),
  (1, 0, 7, 17),
  (1, 0, 7, 18),
  (1, 0, 7, 19),
  (1, 0, 7, 20),
  (1, 0, 7, 30)
]

def keysAtPart6 : Array (Key) := #[
  (1, 0, 7, 31),
  (1, 0, 7, 32),
  (1, 0, 7, 33),
  (1, 0, 7, 34),
  (1, 0, 7, 38),
  (1, 0, 7, 39),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 8, 14),
  (1, 0, 8, 15),
  (1, 0, 8, 16),
  (1, 0, 8, 17),
  (1, 0, 8, 18),
  (1, 0, 8, 19),
  (1, 0, 8, 20),
  (1, 0, 8, 30),
  (1, 0, 8, 31),
  (1, 0, 8, 32)
]

def keysAtPart7 : Array (Key) := #[
  (1, 0, 8, 33),
  (1, 0, 8, 34),
  (1, 0, 8, 38),
  (1, 0, 8, 39),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 9, 14),
  (1, 0, 9, 15),
  (1, 0, 9, 16),
  (1, 0, 9, 17),
  (1, 0, 9, 18),
  (1, 0, 9, 19),
  (1, 0, 9, 20),
  (1, 0, 9, 30),
  (1, 0, 9, 31),
  (1, 0, 9, 32),
  (1, 0, 9, 33),
  (1, 0, 9, 34),
  (1, 0, 9, 39)
]

def keysAtPart8 : Array (Key) := #[
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 10, 14),
  (1, 0, 10, 15),
  (1, 0, 10, 16),
  (1, 0, 10, 17),
  (1, 0, 10, 18),
  (1, 0, 10, 19),
  (1, 0, 10, 20),
  (1, 0, 10, 30),
  (1, 0, 10, 31),
  (1, 0, 10, 32),
  (1, 0, 10, 33),
  (1, 0, 10, 34),
  (1, 0, 10, 38),
  (1, 0, 10, 39),
  (1, 0, 11, 16),
  (1, 0, 11, 17),
  (1, 0, 11, 19)
]

def keysAtPart9 : Array (Key) := #[
  (1, 0, 11, 20),
  (1, 0, 11, 21),
  (1, 0, 11, 22),
  (1, 0, 11, 23),
  (1, 0, 11, 24),
  (1, 0, 11, 25),
  (1, 0, 11, 26),
  (1, 0, 11, 27),
  (1, 0, 11, 28),
  (1, 0, 11, 29),
  (1, 0, 11, 30),
  (1, 0, 11, 34),
  (1, 0, 11, 35),
  (1, 0, 11, 36),
  (1, 0, 11, 37),
  (1, 0, 11, 38),
  (1, 0, 11, 39),
  (1, 0, 12, 16),
  (1, 0, 12, 17),
  (1, 0, 12, 19)
]

def keysAtPart10 : Array (Key) := #[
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
  (1, 0, 12, 30),
  (1, 0, 12, 34),
  (1, 0, 12, 35),
  (1, 0, 12, 36),
  (1, 0, 12, 37),
  (1, 0, 12, 38),
  (1, 0, 12, 39),
  (1, 0, 13, 16),
  (1, 0, 13, 17),
  (1, 0, 13, 19)
]

def keysAtPart11 : Array (Key) := #[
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
  (1, 0, 13, 34),
  (1, 0, 13, 35),
  (1, 0, 13, 36),
  (1, 0, 13, 37),
  (1, 0, 13, 38),
  (1, 0, 13, 39),
  (1, 0, 14, 16),
  (1, 0, 14, 17),
  (1, 0, 14, 19)
]

def keysAtPart12 : Array (Key) := #[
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
  (1, 0, 14, 34),
  (1, 0, 14, 35),
  (1, 0, 14, 36),
  (1, 0, 14, 37),
  (1, 0, 14, 38),
  (1, 0, 14, 39),
  (1, 0, 15, 16),
  (1, 0, 15, 17),
  (1, 0, 15, 19)
]

def keysAtPart13 : Array (Key) := #[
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
  (1, 0, 15, 34),
  (1, 0, 15, 35),
  (1, 0, 15, 36),
  (1, 0, 15, 37),
  (1, 0, 15, 38),
  (1, 0, 15, 39),
  (1, 0, 16, 19),
  (1, 0, 16, 20),
  (1, 0, 16, 38)
]

def keysAtPart14 : Array (Key) := #[
  (1, 0, 16, 39),
  (1, 0, 17, 19),
  (1, 0, 17, 20),
  (1, 0, 17, 38),
  (1, 0, 17, 39),
  (1, 0, 18, 19),
  (1, 0, 18, 20),
  (1, 0, 18, 22),
  (1, 0, 18, 23),
  (1, 0, 18, 24),
  (1, 0, 18, 25),
  (1, 0, 18, 26),
  (1, 0, 18, 27),
  (1, 0, 18, 28),
  (1, 0, 18, 35),
  (1, 0, 18, 36),
  (1, 0, 18, 37),
  (1, 0, 18, 38),
  (1, 0, 18, 39),
  (1, 0, 19, 30)
]

def keysAtPart15 : Array (Key) := #[
  (1, 0, 19, 31),
  (1, 0, 19, 32),
  (1, 0, 19, 33),
  (1, 0, 19, 34),
  (1, 0, 20, 30),
  (1, 0, 20, 31),
  (1, 0, 20, 32),
  (1, 0, 20, 33),
  (1, 0, 20, 34),
  (1, 0, 20, 38),
  (1, 0, 21, 30),
  (1, 0, 21, 31),
  (1, 0, 21, 32),
  (1, 0, 22, 30),
  (1, 0, 22, 31),
  (1, 0, 22, 32),
  (1, 0, 23, 30),
  (1, 0, 23, 31),
  (1, 0, 23, 32),
  (1, 0, 24, 30)
]

def keysAtPart16 : Array (Key) := #[
  (1, 0, 24, 31),
  (1, 0, 24, 32),
  (1, 0, 25, 30),
  (1, 0, 25, 31),
  (1, 0, 25, 32),
  (1, 0, 26, 30),
  (1, 0, 26, 31),
  (1, 0, 26, 32),
  (1, 0, 27, 30),
  (1, 0, 27, 31),
  (1, 0, 27, 32),
  (1, 0, 28, 30),
  (1, 0, 28, 31),
  (1, 0, 28, 32),
  (1, 0, 29, 31),
  (1, 0, 29, 32),
  (1, 0, 30, 31),
  (1, 0, 30, 32),
  (1, 0, 30, 34),
  (1, 0, 30, 35)
]

def keysAtPart17 : Array (Key) := #[
  (1, 0, 30, 36),
  (1, 0, 30, 37),
  (1, 0, 30, 38),
  (1, 0, 30, 39),
  (1, 0, 31, 34),
  (1, 0, 31, 35),
  (1, 0, 31, 36),
  (1, 0, 31, 37),
  (1, 0, 31, 38),
  (1, 0, 31, 39),
  (1, 0, 32, 34),
  (1, 0, 32, 35),
  (1, 0, 32, 36),
  (1, 0, 32, 37),
  (1, 0, 32, 38),
  (1, 0, 32, 39),
  (1, 0, 33, 38),
  (1, 0, 33, 39),
  (1, 0, 34, 38),
  (1, 0, 34, 39)
]

def keysAtPart18 : Array (Key) := #[
  (1, 2, 3, 4),
  (1, 2, 3, 5),
  (1, 2, 3, 6),
  (1, 2, 3, 7),
  (1, 2, 3, 8),
  (1, 2, 3, 14),
  (1, 2, 3, 15),
  (1, 2, 3, 16),
  (1, 2, 3, 17),
  (1, 2, 3, 18),
  (1, 2, 3, 20),
  (1, 2, 3, 21),
  (1, 2, 3, 29),
  (1, 2, 3, 30),
  (1, 2, 3, 31),
  (1, 2, 3, 32),
  (1, 2, 3, 33),
  (1, 2, 3, 39),
  (1, 2, 4, 5),
  (1, 2, 4, 6)
]

def keysAtPart19 : Array (Key) := #[
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 10),
  (1, 2, 4, 16),
  (1, 2, 4, 17),
  (1, 2, 4, 18),
  (1, 2, 4, 20),
  (1, 2, 4, 21),
  (1, 2, 4, 29),
  (1, 2, 4, 30),
  (1, 2, 4, 31),
  (1, 2, 4, 32),
  (1, 2, 4, 33),
  (1, 2, 4, 39),
  (1, 2, 5, 6),
  (1, 2, 5, 7),
  (1, 2, 5, 8),
  (1, 2, 5, 9),
  (1, 2, 5, 10)
]

def keysAtPart20 : Array (Key) := #[
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 5, 20),
  (1, 2, 5, 21),
  (1, 2, 5, 22),
  (1, 2, 5, 23),
  (1, 2, 5, 24),
  (1, 2, 5, 25),
  (1, 2, 5, 26),
  (1, 2, 5, 27),
  (1, 2, 5, 28),
  (1, 2, 5, 29),
  (1, 2, 5, 33),
  (1, 2, 5, 35),
  (1, 2, 5, 36),
  (1, 2, 5, 37),
  (1, 2, 5, 38),
  (1, 2, 5, 39)
]

def keysAtPart21 : Array (Key) := #[
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 6, 20),
  (1, 2, 6, 21),
  (1, 2, 6, 22),
  (1, 2, 6, 23),
  (1, 2, 6, 24),
  (1, 2, 6, 25),
  (1, 2, 6, 26),
  (1, 2, 6, 27),
  (1, 2, 6, 28),
  (1, 2, 6, 29),
  (1, 2, 6, 33),
  (1, 2, 6, 35)
]

def keysAtPart22 : Array (Key) := #[
  (1, 2, 6, 36),
  (1, 2, 6, 37),
  (1, 2, 6, 38),
  (1, 2, 6, 39),
  (1, 2, 7, 8),
  (1, 2, 7, 9),
  (1, 2, 7, 10),
  (1, 2, 7, 14),
  (1, 2, 7, 15),
  (1, 2, 7, 16),
  (1, 2, 7, 17),
  (1, 2, 7, 18),
  (1, 2, 7, 20),
  (1, 2, 7, 21),
  (1, 2, 7, 29),
  (1, 2, 7, 30),
  (1, 2, 7, 31),
  (1, 2, 7, 32),
  (1, 2, 7, 33),
  (1, 2, 7, 39)
]

def keysAtPart23 : Array (Key) := #[
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 8, 14),
  (1, 2, 8, 16),
  (1, 2, 8, 17),
  (1, 2, 8, 18),
  (1, 2, 8, 20),
  (1, 2, 8, 21),
  (1, 2, 8, 22),
  (1, 2, 8, 23),
  (1, 2, 8, 24),
  (1, 2, 8, 25),
  (1, 2, 8, 26),
  (1, 2, 8, 27),
  (1, 2, 8, 28),
  (1, 2, 8, 29),
  (1, 2, 8, 30)
]

def keysAtPart24 : Array (Key) := #[
  (1, 2, 8, 31),
  (1, 2, 8, 32),
  (1, 2, 8, 33),
  (1, 2, 8, 35),
  (1, 2, 8, 36),
  (1, 2, 8, 37),
  (1, 2, 8, 38),
  (1, 2, 8, 39),
  (1, 2, 9, 15),
  (1, 2, 9, 16),
  (1, 2, 9, 17),
  (1, 2, 9, 18),
  (1, 2, 9, 30),
  (1, 2, 9, 31),
  (1, 2, 9, 32),
  (1, 2, 9, 33),
  (1, 2, 9, 39),
  (1, 2, 10, 14),
  (1, 2, 10, 15),
  (1, 2, 10, 16)
]

def keysAtPart25 : Array (Key) := #[
  (1, 2, 10, 17),
  (1, 2, 10, 18),
  (1, 2, 10, 29),
  (1, 2, 10, 30),
  (1, 2, 10, 31),
  (1, 2, 10, 32),
  (1, 2, 10, 33),
  (1, 2, 10, 39),
  (1, 2, 11, 15),
  (1, 2, 11, 16),
  (1, 2, 11, 17),
  (1, 2, 11, 18),
  (1, 2, 11, 30),
  (1, 2, 11, 31),
  (1, 2, 11, 32),
  (1, 2, 11, 33),
  (1, 2, 12, 15),
  (1, 2, 12, 16),
  (1, 2, 12, 17),
  (1, 2, 12, 18)
]

def keysAtPart26 : Array (Key) := #[
  (1, 2, 12, 30),
  (1, 2, 12, 31),
  (1, 2, 12, 32),
  (1, 2, 12, 33),
  (1, 2, 13, 15),
  (1, 2, 13, 16),
  (1, 2, 13, 17),
  (1, 2, 13, 18),
  (1, 2, 13, 30),
  (1, 2, 13, 31),
  (1, 2, 13, 32),
  (1, 2, 13, 33),
  (1, 2, 14, 16),
  (1, 2, 14, 17),
  (1, 2, 14, 18),
  (1, 2, 14, 30),
  (1, 2, 14, 31),
  (1, 2, 14, 32),
  (1, 2, 14, 33),
  (1, 2, 14, 39)
]

def keysAtPart27 : Array (Key) := #[
  (1, 2, 15, 22),
  (1, 2, 15, 23),
  (1, 2, 15, 24),
  (1, 2, 15, 25),
  (1, 2, 15, 26),
  (1, 2, 15, 27),
  (1, 2, 15, 28),
  (1, 2, 15, 34),
  (1, 2, 15, 35),
  (1, 2, 15, 36),
  (1, 2, 15, 37),
  (1, 2, 15, 38),
  (1, 2, 15, 39),
  (1, 2, 16, 20),
  (1, 2, 16, 21),
  (1, 2, 16, 22),
  (1, 2, 16, 23),
  (1, 2, 16, 24),
  (1, 2, 16, 25),
  (1, 2, 16, 26)
]

def keysAtPart28 : Array (Key) := #[
  (1, 2, 16, 27),
  (1, 2, 16, 28),
  (1, 2, 16, 29),
  (1, 2, 16, 34),
  (1, 2, 16, 35),
  (1, 2, 16, 36),
  (1, 2, 16, 37),
  (1, 2, 16, 38),
  (1, 2, 16, 39),
  (1, 2, 17, 20),
  (1, 2, 17, 21),
  (1, 2, 17, 22),
  (1, 2, 17, 23),
  (1, 2, 17, 24),
  (1, 2, 17, 25),
  (1, 2, 17, 26),
  (1, 2, 17, 27),
  (1, 2, 17, 28),
  (1, 2, 17, 29),
  (1, 2, 17, 34)
]

def keysAtPart29 : Array (Key) := #[
  (1, 2, 17, 35),
  (1, 2, 17, 36),
  (1, 2, 17, 37),
  (1, 2, 17, 38),
  (1, 2, 17, 39),
  (1, 2, 18, 20),
  (1, 2, 18, 21),
  (1, 2, 18, 22),
  (1, 2, 18, 23),
  (1, 2, 18, 24),
  (1, 2, 18, 25),
  (1, 2, 18, 26),
  (1, 2, 18, 27),
  (1, 2, 18, 28),
  (1, 2, 18, 29),
  (1, 2, 18, 34),
  (1, 2, 18, 35),
  (1, 2, 18, 36),
  (1, 2, 18, 37),
  (1, 2, 18, 38)
]

def keysAtPart30 : Array (Key) := #[
  (1, 2, 18, 39),
  (1, 2, 20, 29),
  (1, 2, 20, 30),
  (1, 2, 20, 31),
  (1, 2, 20, 32),
  (1, 2, 20, 33),
  (1, 2, 20, 39),
  (1, 2, 21, 29),
  (1, 2, 21, 30),
  (1, 2, 21, 31),
  (1, 2, 21, 32),
  (1, 2, 21, 33),
  (1, 2, 21, 39),
  (1, 2, 22, 30),
  (1, 2, 22, 31),
  (1, 2, 22, 32),
  (1, 2, 22, 33),
  (1, 2, 23, 30),
  (1, 2, 23, 31),
  (1, 2, 23, 32)
]

def keysAtPart31 : Array (Key) := #[
  (1, 2, 23, 33),
  (1, 2, 24, 30),
  (1, 2, 24, 31),
  (1, 2, 24, 32),
  (1, 2, 24, 33),
  (1, 2, 25, 30),
  (1, 2, 25, 31),
  (1, 2, 25, 32),
  (1, 2, 25, 33),
  (1, 2, 26, 30),
  (1, 2, 26, 31),
  (1, 2, 26, 32),
  (1, 2, 26, 33),
  (1, 2, 27, 30),
  (1, 2, 27, 31),
  (1, 2, 27, 32),
  (1, 2, 27, 33),
  (1, 2, 28, 30),
  (1, 2, 28, 31),
  (1, 2, 28, 32)
]

def keysAtPart32 : Array (Key) := #[
  (1, 2, 28, 33),
  (1, 2, 29, 31),
  (1, 2, 29, 32),
  (1, 2, 29, 33),
  (1, 2, 29, 39),
  (1, 2, 30, 34),
  (1, 2, 30, 35),
  (1, 2, 30, 36),
  (1, 2, 30, 37),
  (1, 2, 30, 38),
  (1, 2, 30, 39),
  (1, 2, 31, 34),
  (1, 2, 31, 35),
  (1, 2, 31, 36),
  (1, 2, 31, 37),
  (1, 2, 31, 38),
  (1, 2, 31, 39),
  (1, 2, 32, 34),
  (1, 2, 32, 35),
  (1, 2, 32, 36)
]

def keysAtPart33 : Array (Key) := #[
  (1, 2, 32, 37),
  (1, 2, 32, 38),
  (1, 2, 32, 39),
  (1, 2, 33, 35),
  (1, 2, 33, 36),
  (1, 2, 33, 37),
  (1, 2, 33, 38),
  (1, 2, 33, 39),
  (1, 3, 2, 5),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 2, 15),
  (1, 3, 2, 16),
  (1, 3, 2, 17),
  (1, 3, 2, 18),
  (1, 3, 2, 23),
  (1, 3, 2, 24),
  (1, 3, 2, 25)
]

def keysAtPart34 : Array (Key) := #[
  (1, 3, 2, 26),
  (1, 3, 2, 30),
  (1, 3, 2, 31),
  (1, 3, 2, 32),
  (1, 3, 2, 33),
  (1, 3, 2, 34),
  (1, 3, 2, 35),
  (1, 3, 2, 36),
  (1, 3, 2, 39),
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
  (1, 3, 5, 16)
]

def keysAtPart35 : Array (Key) := #[
  (1, 3, 5, 17),
  (1, 3, 5, 18),
  (1, 3, 5, 19),
  (1, 3, 5, 20),
  (1, 3, 5, 21),
  (1, 3, 5, 22),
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
  (1, 3, 5, 36)
]

def keysAtPart36 : Array (Key) := #[
  (1, 3, 5, 37),
  (1, 3, 5, 38),
  (1, 3, 5, 39),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 6, 14),
  (1, 3, 6, 15),
  (1, 3, 6, 16),
  (1, 3, 6, 17),
  (1, 3, 6, 18),
  (1, 3, 6, 23),
  (1, 3, 6, 24),
  (1, 3, 6, 25),
  (1, 3, 6, 26),
  (1, 3, 6, 30),
  (1, 3, 6, 31),
  (1, 3, 6, 32),
  (1, 3, 6, 33),
  (1, 3, 6, 34)
]

def keysAtPart37 : Array (Key) := #[
  (1, 3, 6, 35),
  (1, 3, 6, 36),
  (1, 3, 6, 39),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 7, 15),
  (1, 3, 7, 16),
  (1, 3, 7, 17),
  (1, 3, 7, 18),
  (1, 3, 7, 20),
  (1, 3, 7, 23),
  (1, 3, 7, 24),
  (1, 3, 7, 25),
  (1, 3, 7, 26),
  (1, 3, 7, 30),
  (1, 3, 7, 31),
  (1, 3, 7, 32),
  (1, 3, 7, 33)
]

def keysAtPart38 : Array (Key) := #[
  (1, 3, 7, 34),
  (1, 3, 7, 35),
  (1, 3, 7, 36),
  (1, 3, 7, 39),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 8, 14),
  (1, 3, 8, 15),
  (1, 3, 8, 16),
  (1, 3, 8, 17),
  (1, 3, 8, 18),
  (1, 3, 8, 20),
  (1, 3, 8, 23),
  (1, 3, 8, 24),
  (1, 3, 8, 25),
  (1, 3, 8, 26),
  (1, 3, 8, 30),
  (1, 3, 8, 31),
  (1, 3, 8, 32)
]

def keysAtPart39 : Array (Key) := #[
  (1, 3, 8, 33),
  (1, 3, 8, 34),
  (1, 3, 8, 35),
  (1, 3, 8, 36),
  (1, 3, 8, 39),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 9, 14),
  (1, 3, 9, 15),
  (1, 3, 9, 16),
  (1, 3, 9, 17),
  (1, 3, 9, 18),
  (1, 3, 9, 20),
  (1, 3, 9, 23),
  (1, 3, 9, 24),
  (1, 3, 9, 25),
  (1, 3, 9, 26),
  (1, 3, 9, 30),
  (1, 3, 9, 31)
]

def keysAtPart40 : Array (Key) := #[
  (1, 3, 9, 32),
  (1, 3, 9, 33),
  (1, 3, 9, 34),
  (1, 3, 9, 35),
  (1, 3, 9, 36),
  (1, 3, 9, 39),
  (1, 3, 10, 11),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 10, 14),
  (1, 3, 10, 15),
  (1, 3, 10, 16),
  (1, 3, 10, 17),
  (1, 3, 10, 18),
  (1, 3, 10, 20),
  (1, 3, 10, 23),
  (1, 3, 10, 24),
  (1, 3, 10, 25),
  (1, 3, 10, 26),
  (1, 3, 10, 30)
]

def keysAtPart41 : Array (Key) := #[
  (1, 3, 10, 31),
  (1, 3, 10, 32),
  (1, 3, 10, 33),
  (1, 3, 10, 34),
  (1, 3, 10, 35),
  (1, 3, 10, 36),
  (1, 3, 10, 39),
  (1, 3, 11, 15),
  (1, 3, 11, 16),
  (1, 3, 11, 17),
  (1, 3, 11, 18),
  (1, 3, 11, 19),
  (1, 3, 11, 20),
  (1, 3, 11, 28),
  (1, 3, 11, 29),
  (1, 3, 11, 30),
  (1, 3, 11, 31),
  (1, 3, 11, 32),
  (1, 3, 11, 38),
  (1, 3, 12, 15)
]

def keysAtPart42 : Array (Key) := #[
  (1, 3, 12, 16),
  (1, 3, 12, 17),
  (1, 3, 12, 18),
  (1, 3, 12, 19),
  (1, 3, 12, 20),
  (1, 3, 12, 28),
  (1, 3, 12, 29),
  (1, 3, 12, 30),
  (1, 3, 12, 31),
  (1, 3, 12, 32),
  (1, 3, 12, 38),
  (1, 3, 13, 15),
  (1, 3, 13, 16),
  (1, 3, 13, 17),
  (1, 3, 13, 18),
  (1, 3, 13, 19),
  (1, 3, 13, 20),
  (1, 3, 13, 28),
  (1, 3, 13, 29),
  (1, 3, 13, 30)
]

def keysAtPart43 : Array (Key) := #[
  (1, 3, 13, 31),
  (1, 3, 13, 32),
  (1, 3, 13, 38),
  (1, 3, 14, 16),
  (1, 3, 14, 17),
  (1, 3, 14, 18),
  (1, 3, 14, 19),
  (1, 3, 14, 20),
  (1, 3, 14, 28),
  (1, 3, 14, 29),
  (1, 3, 14, 30),
  (1, 3, 14, 31),
  (1, 3, 14, 32),
  (1, 3, 14, 38),
  (1, 3, 15, 16),
  (1, 3, 15, 17),
  (1, 3, 15, 18),
  (1, 3, 15, 19),
  (1, 3, 15, 20),
  (1, 3, 15, 21)
]

def keysAtPart44 : Array (Key) := #[
  (1, 3, 15, 22),
  (1, 3, 15, 23),
  (1, 3, 15, 24),
  (1, 3, 15, 25),
  (1, 3, 15, 26),
  (1, 3, 15, 27),
  (1, 3, 15, 28),
  (1, 3, 15, 30),
  (1, 3, 15, 31),
  (1, 3, 15, 32),
  (1, 3, 15, 34),
  (1, 3, 15, 35),
  (1, 3, 15, 36),
  (1, 3, 15, 37),
  (1, 3, 15, 38),
  (1, 3, 15, 39),
  (1, 3, 16, 19),
  (1, 3, 16, 20),
  (1, 3, 16, 21),
  (1, 3, 16, 22)
]

def keysAtPart45 : Array (Key) := #[
  (1, 3, 16, 23),
  (1, 3, 16, 24),
  (1, 3, 16, 25),
  (1, 3, 16, 26),
  (1, 3, 16, 27),
  (1, 3, 16, 28),
  (1, 3, 16, 29),
  (1, 3, 16, 30),
  (1, 3, 16, 31),
  (1, 3, 16, 32),
  (1, 3, 16, 34),
  (1, 3, 16, 35),
  (1, 3, 16, 36),
  (1, 3, 16, 37),
  (1, 3, 16, 38),
  (1, 3, 16, 39),
  (1, 3, 17, 19),
  (1, 3, 17, 20),
  (1, 3, 17, 21),
  (1, 3, 17, 22)
]

def keysAtPart46 : Array (Key) := #[
  (1, 3, 17, 23),
  (1, 3, 17, 24),
  (1, 3, 17, 25),
  (1, 3, 17, 26),
  (1, 3, 17, 27),
  (1, 3, 17, 28),
  (1, 3, 17, 29),
  (1, 3, 17, 30),
  (1, 3, 17, 31),
  (1, 3, 17, 32),
  (1, 3, 17, 34),
  (1, 3, 17, 35),
  (1, 3, 17, 36),
  (1, 3, 17, 37),
  (1, 3, 17, 38),
  (1, 3, 17, 39),
  (1, 3, 18, 19),
  (1, 3, 18, 20),
  (1, 3, 18, 21),
  (1, 3, 18, 22)
]

def keysAtPart47 : Array (Key) := #[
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
  (1, 3, 18, 34),
  (1, 3, 18, 35),
  (1, 3, 18, 36),
  (1, 3, 18, 37),
  (1, 3, 18, 38),
  (1, 3, 18, 39),
  (1, 3, 19, 23),
  (1, 3, 19, 24),
  (1, 3, 19, 25),
  (1, 3, 19, 26)
]

def keysAtPart48 : Array (Key) := #[
  (1, 3, 19, 30),
  (1, 3, 19, 31),
  (1, 3, 19, 32),
  (1, 3, 19, 33),
  (1, 3, 19, 34),
  (1, 3, 19, 35),
  (1, 3, 19, 36),
  (1, 3, 19, 38),
  (1, 3, 19, 39),
  (1, 3, 20, 22),
  (1, 3, 20, 23),
  (1, 3, 20, 24),
  (1, 3, 20, 25),
  (1, 3, 20, 26),
  (1, 3, 20, 27),
  (1, 3, 20, 28),
  (1, 3, 20, 30),
  (1, 3, 20, 31),
  (1, 3, 20, 32),
  (1, 3, 20, 33)
]

def keysAtPart49 : Array (Key) := #[
  (1, 3, 20, 34),
  (1, 3, 20, 35),
  (1, 3, 20, 36),
  (1, 3, 20, 37),
  (1, 3, 20, 38),
  (1, 3, 20, 39),
  (1, 3, 22, 30),
  (1, 3, 22, 31),
  (1, 3, 22, 32),
  (1, 3, 22, 33),
  (1, 3, 23, 29),
  (1, 3, 23, 30),
  (1, 3, 23, 31),
  (1, 3, 23, 32),
  (1, 3, 23, 33),
  (1, 3, 24, 29),
  (1, 3, 24, 30),
  (1, 3, 24, 31),
  (1, 3, 24, 32),
  (1, 3, 24, 33)
]

def keysAtPart50 : Array (Key) := #[
  (1, 3, 25, 29),
  (1, 3, 25, 30),
  (1, 3, 25, 31),
  (1, 3, 25, 32),
  (1, 3, 25, 33),
  (1, 3, 26, 29),
  (1, 3, 26, 30),
  (1, 3, 26, 31),
  (1, 3, 26, 32),
  (1, 3, 26, 33),
  (1, 3, 27, 30),
  (1, 3, 27, 31),
  (1, 3, 27, 32),
  (1, 3, 27, 33),
  (1, 3, 28, 30),
  (1, 3, 28, 31),
  (1, 3, 28, 32),
  (1, 3, 28, 33),
  (1, 3, 28, 34),
  (1, 3, 28, 35)
]

def keysAtPart51 : Array (Key) := #[
  (1, 3, 28, 36),
  (1, 3, 28, 39),
  (1, 3, 29, 34),
  (1, 3, 29, 35),
  (1, 3, 29, 36),
  (1, 3, 29, 39),
  (1, 3, 30, 34),
  (1, 3, 30, 35),
  (1, 3, 30, 36),
  (1, 3, 30, 37),
  (1, 3, 30, 38),
  (1, 3, 30, 39),
  (1, 3, 31, 34),
  (1, 3, 31, 35),
  (1, 3, 31, 36),
  (1, 3, 31, 37),
  (1, 3, 31, 38),
  (1, 3, 31, 39),
  (1, 3, 32, 34),
  (1, 3, 32, 35)
]

def keysAtPart52 : Array (Key) := #[
  (1, 3, 32, 36),
  (1, 3, 32, 37),
  (1, 3, 32, 38),
  (1, 3, 32, 39),
  (1, 3, 33, 37),
  (1, 3, 33, 38),
  (1, 3, 34, 38),
  (1, 3, 38, 39),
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
  (1, 4, 0, 15),
  (1, 4, 0, 19)
]

def keysAtPart53 : Array (Key) := #[
  (1, 4, 0, 20),
  (1, 4, 0, 21),
  (1, 4, 0, 30),
  (1, 4, 0, 34),
  (1, 4, 1, 3),
  (1, 4, 1, 6),
  (1, 4, 1, 21),
  (1, 4, 1, 22),
  (1, 4, 1, 23),
  (1, 4, 1, 24),
  (1, 4, 1, 25),
  (1, 4, 1, 26),
  (1, 4, 1, 27),
  (1, 4, 1, 28),
  (1, 4, 1, 29),
  (1, 4, 1, 35),
  (1, 4, 1, 36),
  (1, 4, 1, 37),
  (1, 4, 1, 38),
  (1, 4, 1, 39)
]

def keysAtPart54 : Array (Key) := #[
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 3, 15),
  (1, 4, 3, 19),
  (1, 4, 3, 20),
  (1, 4, 3, 30),
  (1, 4, 3, 34),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 15),
  (1, 4, 6, 16)
]

def keysAtPart55 : Array (Key) := #[
  (1, 4, 6, 17),
  (1, 4, 6, 18),
  (1, 4, 6, 19),
  (1, 4, 6, 20),
  (1, 4, 6, 21),
  (1, 4, 6, 22),
  (1, 4, 6, 23),
  (1, 4, 6, 24),
  (1, 4, 6, 25),
  (1, 4, 6, 26),
  (1, 4, 6, 27),
  (1, 4, 6, 28),
  (1, 4, 6, 29),
  (1, 4, 6, 30),
  (1, 4, 6, 31),
  (1, 4, 6, 32),
  (1, 4, 6, 33),
  (1, 4, 6, 34),
  (1, 4, 6, 35),
  (1, 4, 6, 36)
]

def keysAtPart56 : Array (Key) := #[
  (1, 4, 6, 37),
  (1, 4, 6, 38),
  (1, 4, 6, 39),
  (1, 4, 7, 15),
  (1, 4, 7, 21),
  (1, 4, 7, 22),
  (1, 4, 7, 23),
  (1, 4, 7, 24),
  (1, 4, 7, 25),
  (1, 4, 7, 26),
  (1, 4, 7, 27),
  (1, 4, 7, 28),
  (1, 4, 7, 29),
  (1, 4, 7, 35),
  (1, 4, 7, 36),
  (1, 4, 7, 37),
  (1, 4, 7, 38),
  (1, 4, 7, 39),
  (1, 4, 8, 21),
  (1, 4, 8, 22)
]

def keysAtPart57 : Array (Key) := #[
  (1, 4, 8, 23),
  (1, 4, 8, 24),
  (1, 4, 8, 25),
  (1, 4, 8, 26),
  (1, 4, 8, 27),
  (1, 4, 8, 28),
  (1, 4, 8, 29),
  (1, 4, 8, 35),
  (1, 4, 8, 36),
  (1, 4, 8, 37),
  (1, 4, 8, 38),
  (1, 4, 8, 39),
  (1, 4, 9, 21),
  (1, 4, 9, 22),
  (1, 4, 9, 23),
  (1, 4, 9, 24),
  (1, 4, 9, 25),
  (1, 4, 9, 26),
  (1, 4, 9, 27),
  (1, 4, 9, 28)
]

def keysAtPart58 : Array (Key) := #[
  (1, 4, 9, 29),
  (1, 4, 9, 35),
  (1, 4, 9, 36),
  (1, 4, 9, 37),
  (1, 4, 9, 38),
  (1, 4, 9, 39),
  (1, 4, 10, 15),
  (1, 4, 10, 20),
  (1, 4, 10, 21),
  (1, 4, 10, 22),
  (1, 4, 10, 23),
  (1, 4, 10, 24),
  (1, 4, 10, 25),
  (1, 4, 10, 26),
  (1, 4, 10, 27),
  (1, 4, 10, 28),
  (1, 4, 10, 29),
  (1, 4, 10, 35),
  (1, 4, 10, 36),
  (1, 4, 10, 37)
]

def keysAtPart59 : Array (Key) := #[
  (1, 4, 10, 38),
  (1, 4, 10, 39),
  (1, 4, 11, 21),
  (1, 4, 11, 22),
  (1, 4, 11, 23),
  (1, 4, 12, 21),
  (1, 4, 12, 22),
  (1, 4, 12, 23),
  (1, 4, 13, 21),
  (1, 4, 13, 22),
  (1, 4, 13, 23),
  (1, 4, 14, 21),
  (1, 4, 14, 22),
  (1, 4, 14, 23),
  (1, 4, 15, 21),
  (1, 4, 15, 22),
  (1, 4, 15, 23),
  (1, 4, 15, 24),
  (1, 4, 15, 25),
  (1, 4, 15, 26)
]

def keysAtPart60 : Array (Key) := #[
  (1, 4, 15, 27),
  (1, 4, 15, 28),
  (1, 4, 15, 29),
  (1, 4, 15, 35),
  (1, 4, 15, 36),
  (1, 4, 15, 37),
  (1, 4, 15, 38),
  (1, 4, 15, 39),
  (1, 4, 16, 24),
  (1, 4, 16, 25),
  (1, 4, 16, 26),
  (1, 4, 16, 27),
  (1, 4, 16, 28),
  (1, 4, 16, 29),
  (1, 4, 16, 35),
  (1, 4, 16, 36),
  (1, 4, 16, 37),
  (1, 4, 16, 38),
  (1, 4, 16, 39),
  (1, 4, 17, 24)
]

def keysAtPart61 : Array (Key) := #[
  (1, 4, 17, 25),
  (1, 4, 17, 26),
  (1, 4, 17, 27),
  (1, 4, 17, 28),
  (1, 4, 17, 29),
  (1, 4, 17, 35),
  (1, 4, 17, 36),
  (1, 4, 17, 37),
  (1, 4, 17, 38),
  (1, 4, 17, 39),
  (1, 4, 18, 24),
  (1, 4, 18, 25),
  (1, 4, 18, 26),
  (1, 4, 18, 27),
  (1, 4, 18, 28),
  (1, 4, 18, 29),
  (1, 4, 18, 35),
  (1, 4, 18, 36),
  (1, 4, 18, 37),
  (1, 4, 18, 38)
]

def keysAtPart62 : Array (Key) := #[
  (1, 4, 18, 39),
  (1, 4, 19, 23),
  (1, 4, 19, 24),
  (1, 4, 19, 25),
  (1, 4, 19, 26),
  (1, 4, 19, 27),
  (1, 4, 19, 28),
  (1, 4, 19, 29),
  (1, 4, 19, 33),
  (1, 4, 19, 34),
  (1, 4, 19, 35),
  (1, 4, 19, 36),
  (1, 4, 19, 37),
  (1, 4, 19, 38),
  (1, 4, 19, 39),
  (1, 4, 20, 23),
  (1, 4, 20, 24),
  (1, 4, 20, 25),
  (1, 4, 20, 26),
  (1, 4, 20, 27)
]

def keysAtPart63 : Array (Key) := #[
  (1, 4, 20, 28),
  (1, 4, 20, 29),
  (1, 4, 20, 33),
  (1, 4, 20, 34),
  (1, 4, 20, 35),
  (1, 4, 20, 36),
  (1, 4, 20, 37),
  (1, 4, 20, 38),
  (1, 4, 20, 39),
  (1, 4, 21, 30),
  (1, 4, 21, 34),
  (1, 4, 22, 30),
  (1, 4, 22, 34),
  (1, 4, 23, 30),
  (1, 4, 23, 34),
  (1, 4, 24, 30),
  (1, 4, 24, 31),
  (1, 4, 24, 32),
  (1, 4, 25, 30),
  (1, 4, 25, 31)
]

def keysAtPart64 : Array (Key) := #[
  (1, 4, 25, 32),
  (1, 4, 26, 30),
  (1, 4, 26, 31),
  (1, 4, 26, 32),
  (1, 4, 27, 30),
  (1, 4, 27, 31),
  (1, 4, 27, 32),
  (1, 4, 28, 30),
  (1, 4, 28, 31),
  (1, 4, 28, 32),
  (1, 4, 29, 30),
  (1, 4, 29, 31),
  (1, 4, 29, 32),
  (1, 4, 30, 35),
  (1, 4, 30, 36),
  (1, 4, 30, 37),
  (1, 4, 30, 38),
  (1, 4, 30, 39),
  (1, 4, 31, 35),
  (1, 4, 31, 36)
]

def keysAtPart65 : Array (Key) := #[
  (1, 4, 31, 37),
  (1, 4, 31, 38),
  (1, 4, 31, 39),
  (1, 4, 32, 35),
  (1, 4, 32, 36),
  (1, 4, 32, 37),
  (1, 4, 32, 38),
  (1, 4, 32, 39),
  (1, 5, 2, 4),
  (1, 5, 2, 7),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 2, 15),
  (1, 5, 2, 16),
  (1, 5, 2, 17),
  (1, 5, 2, 18),
  (1, 5, 2, 30),
  (1, 5, 2, 31)
]

def keysAtPart66 : Array (Key) := #[
  (1, 5, 2, 32),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 19),
  (1, 5, 4, 20),
  (1, 5, 4, 21),
  (1, 5, 4, 22),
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
  (1, 5, 7, 18)
]

def keysAtPart67 : Array (Key) := #[
  (1, 5, 7, 20),
  (1, 5, 7, 21),
  (1, 5, 7, 22),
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
  (1, 5, 7, 38),
  (1, 5, 7, 39)
]

def keysAtPart68 : Array (Key) := #[
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 8, 14),
  (1, 5, 8, 15),
  (1, 5, 8, 16),
  (1, 5, 8, 17),
  (1, 5, 8, 18),
  (1, 5, 8, 20),
  (1, 5, 8, 21),
  (1, 5, 8, 22),
  (1, 5, 8, 30),
  (1, 5, 8, 31),
  (1, 5, 8, 32),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 9, 15),
  (1, 5, 9, 16)
]

def keysAtPart69 : Array (Key) := #[
  (1, 5, 9, 17),
  (1, 5, 9, 18),
  (1, 5, 9, 20),
  (1, 5, 9, 21),
  (1, 5, 9, 22),
  (1, 5, 9, 30),
  (1, 5, 9, 31),
  (1, 5, 9, 32),
  (1, 5, 10, 11),
  (1, 5, 10, 12),
  (1, 5, 10, 13),
  (1, 5, 10, 14),
  (1, 5, 10, 15),
  (1, 5, 10, 16),
  (1, 5, 10, 17),
  (1, 5, 10, 18),
  (1, 5, 10, 20),
  (1, 5, 10, 21),
  (1, 5, 10, 22),
  (1, 5, 10, 30)
]

def keysAtPart70 : Array (Key) := #[
  (1, 5, 10, 31),
  (1, 5, 10, 32),
  (1, 5, 11, 15),
  (1, 5, 11, 16),
  (1, 5, 11, 17),
  (1, 5, 11, 18),
  (1, 5, 11, 19),
  (1, 5, 11, 20),
  (1, 5, 11, 21),
  (1, 5, 11, 22),
  (1, 5, 11, 30),
  (1, 5, 11, 31),
  (1, 5, 11, 32),
  (1, 5, 12, 15),
  (1, 5, 12, 16),
  (1, 5, 12, 17),
  (1, 5, 12, 18),
  (1, 5, 12, 19),
  (1, 5, 12, 20),
  (1, 5, 12, 21)
]

def keysAtPart71 : Array (Key) := #[
  (1, 5, 12, 22),
  (1, 5, 12, 30),
  (1, 5, 12, 31),
  (1, 5, 12, 32),
  (1, 5, 13, 15),
  (1, 5, 13, 16),
  (1, 5, 13, 17),
  (1, 5, 13, 18),
  (1, 5, 13, 19),
  (1, 5, 13, 20),
  (1, 5, 13, 21),
  (1, 5, 13, 22),
  (1, 5, 13, 30),
  (1, 5, 13, 31),
  (1, 5, 13, 32),
  (1, 5, 14, 19),
  (1, 5, 14, 20),
  (1, 5, 14, 21),
  (1, 5, 14, 22),
  (1, 5, 15, 19)
]

def keysAtPart72 : Array (Key) := #[
  (1, 5, 15, 20),
  (1, 5, 15, 21),
  (1, 5, 15, 22),
  (1, 5, 15, 23),
  (1, 5, 15, 24),
  (1, 5, 15, 25),
  (1, 5, 15, 26),
  (1, 5, 15, 27),
  (1, 5, 15, 28),
  (1, 5, 15, 34),
  (1, 5, 15, 35),
  (1, 5, 15, 36),
  (1, 5, 15, 37),
  (1, 5, 15, 38),
  (1, 5, 16, 19),
  (1, 5, 16, 20),
  (1, 5, 16, 21),
  (1, 5, 16, 22),
  (1, 5, 16, 23),
  (1, 5, 16, 24)
]

def keysAtPart73 : Array (Key) := #[
  (1, 5, 16, 25),
  (1, 5, 16, 26),
  (1, 5, 16, 27),
  (1, 5, 16, 28),
  (1, 5, 16, 34),
  (1, 5, 16, 35),
  (1, 5, 16, 36),
  (1, 5, 16, 37),
  (1, 5, 16, 38),
  (1, 5, 17, 19),
  (1, 5, 17, 20),
  (1, 5, 17, 21),
  (1, 5, 17, 22),
  (1, 5, 17, 23),
  (1, 5, 17, 24),
  (1, 5, 17, 25),
  (1, 5, 17, 26),
  (1, 5, 17, 27),
  (1, 5, 17, 28),
  (1, 5, 17, 34)
]

def keysAtPart74 : Array (Key) := #[
  (1, 5, 17, 35),
  (1, 5, 17, 36),
  (1, 5, 17, 37),
  (1, 5, 17, 38),
  (1, 5, 18, 19),
  (1, 5, 18, 20),
  (1, 5, 18, 21),
  (1, 5, 18, 22),
  (1, 5, 18, 23),
  (1, 5, 18, 24),
  (1, 5, 18, 25),
  (1, 5, 18, 26),
  (1, 5, 18, 27),
  (1, 5, 18, 28),
  (1, 5, 18, 34),
  (1, 5, 18, 35),
  (1, 5, 18, 36),
  (1, 5, 18, 37),
  (1, 5, 18, 38),
  (1, 5, 19, 30)
]

def keysAtPart75 : Array (Key) := #[
  (1, 5, 19, 31),
  (1, 5, 19, 32),
  (1, 5, 20, 30),
  (1, 5, 20, 31),
  (1, 5, 20, 32),
  (1, 5, 21, 30),
  (1, 5, 21, 31),
  (1, 5, 21, 32),
  (1, 5, 22, 30),
  (1, 5, 22, 31),
  (1, 5, 22, 32),
  (1, 5, 23, 30),
  (1, 5, 23, 31),
  (1, 5, 23, 32),
  (1, 5, 24, 30),
  (1, 5, 24, 31),
  (1, 5, 24, 32),
  (1, 5, 25, 30),
  (1, 5, 25, 31),
  (1, 5, 25, 32)
]

def keysAtPart76 : Array (Key) := #[
  (1, 5, 26, 30),
  (1, 5, 26, 31),
  (1, 5, 26, 32),
  (1, 5, 27, 30),
  (1, 5, 27, 31),
  (1, 5, 27, 32),
  (1, 5, 28, 30),
  (1, 5, 28, 31),
  (1, 5, 28, 32),
  (1, 5, 30, 34),
  (1, 5, 30, 35),
  (1, 5, 30, 36),
  (1, 5, 30, 37),
  (1, 5, 30, 38),
  (1, 5, 31, 34),
  (1, 5, 31, 35),
  (1, 5, 31, 36),
  (1, 5, 31, 37),
  (1, 5, 31, 38),
  (1, 5, 32, 34)
]

def keysAtPart77 : Array (Key) := #[
  (1, 5, 32, 35),
  (1, 5, 32, 36),
  (1, 5, 32, 37),
  (1, 5, 32, 38),
  (1, 6, 0, 1),
  (1, 6, 0, 8),
  (1, 6, 0, 9),
  (1, 6, 0, 10),
  (1, 6, 0, 11),
  (1, 6, 0, 12),
  (1, 6, 0, 13),
  (1, 6, 0, 14),
  (1, 6, 0, 15),
  (1, 6, 0, 20),
  (1, 6, 0, 21),
  (1, 6, 0, 22),
  (1, 6, 0, 30),
  (1, 6, 0, 31),
  (1, 6, 0, 32),
  (1, 6, 1, 3)
]

def keysAtPart78 : Array (Key) := #[
  (1, 6, 1, 5),
  (1, 6, 1, 8),
  (1, 6, 1, 19),
  (1, 6, 1, 23),
  (1, 6, 1, 24),
  (1, 6, 1, 25),
  (1, 6, 1, 26),
  (1, 6, 1, 27),
  (1, 6, 1, 28),
  (1, 6, 1, 29),
  (1, 6, 1, 33),
  (1, 6, 1, 34),
  (1, 6, 1, 35),
  (1, 6, 1, 36),
  (1, 6, 1, 37),
  (1, 6, 1, 38),
  (1, 6, 1, 39),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 10)
]

def keysAtPart79 : Array (Key) := #[
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 3, 14),
  (1, 6, 3, 15),
  (1, 6, 3, 19),
  (1, 6, 3, 20),
  (1, 6, 3, 21),
  (1, 6, 3, 22),
  (1, 6, 3, 30),
  (1, 6, 3, 31),
  (1, 6, 3, 32),
  (1, 6, 4, 19),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14)
]

def keysAtPart80 : Array (Key) := #[
  (1, 6, 5, 15),
  (1, 6, 5, 20),
  (1, 6, 5, 21),
  (1, 6, 5, 22),
  (1, 6, 5, 30),
  (1, 6, 5, 31),
  (1, 6, 5, 32),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 8, 14),
  (1, 6, 8, 15),
  (1, 6, 8, 19),
  (1, 6, 8, 20),
  (1, 6, 8, 21),
  (1, 6, 8, 22),
  (1, 6, 8, 23),
  (1, 6, 8, 24)
]

def keysAtPart81 : Array (Key) := #[
  (1, 6, 8, 25),
  (1, 6, 8, 26),
  (1, 6, 8, 27),
  (1, 6, 8, 28),
  (1, 6, 8, 29),
  (1, 6, 8, 30),
  (1, 6, 8, 31),
  (1, 6, 8, 32),
  (1, 6, 8, 33),
  (1, 6, 8, 34),
  (1, 6, 8, 35),
  (1, 6, 8, 36),
  (1, 6, 8, 37),
  (1, 6, 8, 38),
  (1, 6, 8, 39),
  (1, 6, 9, 19),
  (1, 6, 9, 23),
  (1, 6, 9, 24),
  (1, 6, 9, 25),
  (1, 6, 9, 26)
]

def keysAtPart82 : Array (Key) := #[
  (1, 6, 9, 27),
  (1, 6, 9, 28),
  (1, 6, 9, 29),
  (1, 6, 9, 33),
  (1, 6, 9, 34),
  (1, 6, 9, 35),
  (1, 6, 9, 36),
  (1, 6, 9, 37),
  (1, 6, 9, 38),
  (1, 6, 9, 39),
  (1, 6, 10, 12),
  (1, 6, 10, 19),
  (1, 6, 10, 23),
  (1, 6, 10, 24),
  (1, 6, 10, 25),
  (1, 6, 10, 26),
  (1, 6, 10, 27),
  (1, 6, 10, 28),
  (1, 6, 10, 29),
  (1, 6, 10, 33)
]

def keysAtPart83 : Array (Key) := #[
  (1, 6, 10, 34),
  (1, 6, 10, 35),
  (1, 6, 10, 36),
  (1, 6, 10, 37),
  (1, 6, 10, 38),
  (1, 6, 10, 39),
  (1, 6, 11, 19),
  (1, 6, 11, 23),
  (1, 6, 11, 24),
  (1, 6, 11, 25),
  (1, 6, 11, 26),
  (1, 6, 11, 27),
  (1, 6, 11, 28),
  (1, 6, 11, 29),
  (1, 6, 11, 33),
  (1, 6, 11, 34),
  (1, 6, 11, 35),
  (1, 6, 11, 36),
  (1, 6, 11, 37),
  (1, 6, 11, 38)
]

def keysAtPart84 : Array (Key) := #[
  (1, 6, 11, 39),
  (1, 6, 12, 19),
  (1, 6, 12, 23),
  (1, 6, 12, 24),
  (1, 6, 12, 25),
  (1, 6, 12, 26),
  (1, 6, 12, 27),
  (1, 6, 12, 28),
  (1, 6, 12, 29),
  (1, 6, 12, 33),
  (1, 6, 12, 34),
  (1, 6, 12, 35),
  (1, 6, 12, 36),
  (1, 6, 12, 37),
  (1, 6, 12, 38),
  (1, 6, 12, 39),
  (1, 6, 13, 19),
  (1, 6, 13, 23),
  (1, 6, 13, 24),
  (1, 6, 13, 25)
]

def keysAtPart85 : Array (Key) := #[
  (1, 6, 13, 26),
  (1, 6, 13, 27),
  (1, 6, 13, 28),
  (1, 6, 13, 29),
  (1, 6, 13, 33),
  (1, 6, 13, 34),
  (1, 6, 13, 35),
  (1, 6, 13, 36),
  (1, 6, 13, 37),
  (1, 6, 13, 38),
  (1, 6, 13, 39),
  (1, 6, 14, 19),
  (1, 6, 14, 23),
  (1, 6, 14, 24),
  (1, 6, 14, 25),
  (1, 6, 14, 26),
  (1, 6, 14, 27),
  (1, 6, 14, 28),
  (1, 6, 14, 29),
  (1, 6, 14, 33)
]

def keysAtPart86 : Array (Key) := #[
  (1, 6, 14, 34),
  (1, 6, 14, 35),
  (1, 6, 14, 36),
  (1, 6, 14, 37),
  (1, 6, 14, 38),
  (1, 6, 14, 39),
  (1, 6, 15, 19),
  (1, 6, 15, 23),
  (1, 6, 15, 24),
  (1, 6, 15, 25),
  (1, 6, 15, 26),
  (1, 6, 15, 27),
  (1, 6, 15, 28),
  (1, 6, 15, 29),
  (1, 6, 15, 33),
  (1, 6, 15, 34),
  (1, 6, 15, 35),
  (1, 6, 15, 36),
  (1, 6, 15, 37),
  (1, 6, 15, 38)
]

def keysAtPart87 : Array (Key) := #[
  (1, 6, 15, 39),
  (1, 6, 19, 20),
  (1, 6, 19, 21),
  (1, 6, 19, 22),
  (1, 6, 19, 23),
  (1, 6, 19, 24),
  (1, 6, 19, 25),
  (1, 6, 19, 26),
  (1, 6, 19, 27),
  (1, 6, 19, 28),
  (1, 6, 19, 29),
  (1, 6, 19, 30),
  (1, 6, 19, 34),
  (1, 6, 19, 35),
  (1, 6, 19, 36),
  (1, 6, 19, 37),
  (1, 6, 19, 38),
  (1, 6, 19, 39),
  (1, 6, 20, 23),
  (1, 6, 20, 24)
]

def keysAtPart88 : Array (Key) := #[
  (1, 6, 20, 25),
  (1, 6, 20, 26),
  (1, 6, 20, 27),
  (1, 6, 20, 28),
  (1, 6, 20, 29),
  (1, 6, 20, 33),
  (1, 6, 20, 34),
  (1, 6, 20, 35),
  (1, 6, 20, 36),
  (1, 6, 20, 37),
  (1, 6, 20, 38),
  (1, 6, 20, 39),
  (1, 6, 21, 23),
  (1, 6, 21, 24),
  (1, 6, 21, 25),
  (1, 6, 21, 26),
  (1, 6, 21, 27),
  (1, 6, 21, 28),
  (1, 6, 21, 29),
  (1, 6, 21, 33)
]

def keysAtPart89 : Array (Key) := #[
  (1, 6, 21, 34),
  (1, 6, 21, 35),
  (1, 6, 21, 36),
  (1, 6, 21, 37),
  (1, 6, 21, 38),
  (1, 6, 21, 39),
  (1, 6, 22, 23),
  (1, 6, 22, 24),
  (1, 6, 22, 25),
  (1, 6, 22, 26),
  (1, 6, 22, 27),
  (1, 6, 22, 28),
  (1, 6, 22, 29),
  (1, 6, 22, 33),
  (1, 6, 22, 34),
  (1, 6, 22, 35),
  (1, 6, 22, 36),
  (1, 6, 22, 37),
  (1, 6, 22, 38),
  (1, 6, 22, 39)
]

def keysAtPart90 : Array (Key) := #[
  (1, 6, 23, 30),
  (1, 6, 23, 31),
  (1, 6, 23, 32),
  (1, 6, 24, 30),
  (1, 6, 24, 31),
  (1, 6, 24, 32),
  (1, 6, 25, 30),
  (1, 6, 25, 31),
  (1, 6, 25, 32),
  (1, 6, 26, 30),
  (1, 6, 26, 31),
  (1, 6, 26, 32),
  (1, 6, 27, 30),
  (1, 6, 27, 31),
  (1, 6, 27, 32),
  (1, 6, 28, 30),
  (1, 6, 28, 31),
  (1, 6, 28, 32),
  (1, 6, 29, 30),
  (1, 6, 29, 31)
]

def keysAtPart91 : Array (Key) := #[
  (1, 6, 29, 32),
  (1, 6, 30, 33),
  (1, 6, 30, 34),
  (1, 6, 30, 35),
  (1, 6, 30, 36),
  (1, 6, 30, 37),
  (1, 6, 30, 38),
  (1, 6, 30, 39),
  (1, 6, 31, 33),
  (1, 6, 31, 34),
  (1, 6, 31, 35),
  (1, 6, 31, 36),
  (1, 6, 31, 37),
  (1, 6, 31, 38),
  (1, 6, 31, 39),
  (1, 6, 32, 33),
  (1, 6, 32, 34),
  (1, 6, 32, 35),
  (1, 6, 32, 36),
  (1, 6, 32, 37)
]

def keysAtPart92 : Array (Key) := #[
  (1, 6, 32, 38),
  (1, 6, 32, 39),
  (1, 7, 2, 4),
  (1, 7, 2, 6),
  (1, 7, 2, 9),
  (1, 7, 2, 11),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 2, 14),
  (1, 7, 2, 15),
  (1, 7, 2, 16),
  (1, 7, 2, 17),
  (1, 7, 2, 18),
  (1, 7, 2, 30),
  (1, 7, 2, 31),
  (1, 7, 2, 32),
  (1, 7, 2, 33),
  (1, 7, 2, 34),
  (1, 7, 4, 9),
  (1, 7, 4, 10)
]

def keysAtPart93 : Array (Key) := #[
  (1, 7, 4, 19),
  (1, 7, 4, 20),
  (1, 7, 4, 31),
  (1, 7, 4, 32),
  (1, 7, 4, 33),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 6, 19),
  (1, 7, 6, 20),
  (1, 7, 6, 31),
  (1, 7, 6, 32),
  (1, 7, 6, 33),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 9, 14),
  (1, 7, 9, 15),
  (1, 7, 9, 16),
  (1, 7, 9, 17)
]

def keysAtPart94 : Array (Key) := #[
  (1, 7, 9, 18),
  (1, 7, 9, 20),
  (1, 7, 9, 22),
  (1, 7, 9, 23),
  (1, 7, 9, 24),
  (1, 7, 9, 25),
  (1, 7, 9, 26),
  (1, 7, 9, 27),
  (1, 7, 9, 28),
  (1, 7, 9, 29),
  (1, 7, 9, 30),
  (1, 7, 9, 31),
  (1, 7, 9, 32),
  (1, 7, 9, 33),
  (1, 7, 9, 34),
  (1, 7, 9, 35),
  (1, 7, 9, 36),
  (1, 7, 9, 37),
  (1, 7, 9, 38),
  (1, 7, 9, 39)
]

def keysAtPart95 : Array (Key) := #[
  (1, 7, 10, 11),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 10, 15),
  (1, 7, 10, 16),
  (1, 7, 10, 17),
  (1, 7, 10, 18),
  (1, 7, 10, 30),
  (1, 7, 10, 31),
  (1, 7, 10, 32),
  (1, 7, 10, 33),
  (1, 7, 10, 34),
  (1, 7, 11, 15),
  (1, 7, 11, 16),
  (1, 7, 11, 17),
  (1, 7, 11, 18),
  (1, 7, 11, 19),
  (1, 7, 11, 20),
  (1, 7, 11, 30)
]

def keysAtPart96 : Array (Key) := #[
  (1, 7, 11, 31),
  (1, 7, 11, 32),
  (1, 7, 11, 33),
  (1, 7, 11, 34),
  (1, 7, 12, 15),
  (1, 7, 12, 16),
  (1, 7, 12, 17),
  (1, 7, 12, 18),
  (1, 7, 12, 19),
  (1, 7, 12, 20),
  (1, 7, 12, 30),
  (1, 7, 12, 31),
  (1, 7, 12, 32),
  (1, 7, 12, 33),
  (1, 7, 12, 34),
  (1, 7, 13, 15),
  (1, 7, 13, 16),
  (1, 7, 13, 17),
  (1, 7, 13, 18),
  (1, 7, 13, 19)
]

def keysAtPart97 : Array (Key) := #[
  (1, 7, 13, 20),
  (1, 7, 13, 30),
  (1, 7, 13, 31),
  (1, 7, 13, 32),
  (1, 7, 13, 33),
  (1, 7, 13, 34),
  (1, 7, 14, 16),
  (1, 7, 14, 17),
  (1, 7, 14, 18),
  (1, 7, 14, 19),
  (1, 7, 14, 20),
  (1, 7, 14, 30),
  (1, 7, 14, 31),
  (1, 7, 14, 32),
  (1, 7, 14, 33),
  (1, 7, 15, 16),
  (1, 7, 15, 17),
  (1, 7, 15, 18),
  (1, 7, 15, 19),
  (1, 7, 15, 20)
]

def keysAtPart98 : Array (Key) := #[
  (1, 7, 15, 22),
  (1, 7, 15, 23),
  (1, 7, 15, 24),
  (1, 7, 15, 25),
  (1, 7, 15, 26),
  (1, 7, 15, 27),
  (1, 7, 15, 28),
  (1, 7, 15, 30),
  (1, 7, 15, 31),
  (1, 7, 15, 32),
  (1, 7, 15, 35),
  (1, 7, 15, 36),
  (1, 7, 15, 37),
  (1, 7, 15, 38),
  (1, 7, 16, 19),
  (1, 7, 16, 20),
  (1, 7, 16, 21),
  (1, 7, 16, 22),
  (1, 7, 16, 23),
  (1, 7, 16, 24)
]

def keysAtPart99 : Array (Key) := #[
  (1, 7, 16, 25),
  (1, 7, 16, 26),
  (1, 7, 16, 27),
  (1, 7, 16, 28),
  (1, 7, 16, 35),
  (1, 7, 16, 36),
  (1, 7, 16, 37),
  (1, 7, 16, 38),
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
  (1, 7, 17, 35),
  (1, 7, 17, 36)
]

def keysAtPart100 : Array (Key) := #[
  (1, 7, 17, 37),
  (1, 7, 17, 38),
  (1, 7, 18, 19),
  (1, 7, 18, 20),
  (1, 7, 18, 21),
  (1, 7, 18, 22),
  (1, 7, 18, 23),
  (1, 7, 18, 24),
  (1, 7, 18, 25),
  (1, 7, 18, 26),
  (1, 7, 18, 27),
  (1, 7, 18, 28),
  (1, 7, 18, 35),
  (1, 7, 18, 36),
  (1, 7, 18, 37),
  (1, 7, 18, 38),
  (1, 7, 19, 30),
  (1, 7, 19, 31),
  (1, 7, 19, 32),
  (1, 7, 19, 33)
]

def keysAtPart101 : Array (Key) := #[
  (1, 7, 19, 34),
  (1, 7, 20, 30),
  (1, 7, 20, 31),
  (1, 7, 20, 32),
  (1, 7, 20, 33),
  (1, 7, 20, 34),
  (1, 7, 21, 30),
  (1, 7, 21, 31),
  (1, 7, 21, 32),
  (1, 7, 21, 33),
  (1, 7, 21, 34),
  (1, 7, 22, 30),
  (1, 7, 22, 31),
  (1, 7, 22, 32),
  (1, 7, 22, 33),
  (1, 7, 22, 34),
  (1, 7, 23, 30),
  (1, 7, 23, 31),
  (1, 7, 23, 32),
  (1, 7, 23, 33)
]

def keysAtPart102 : Array (Key) := #[
  (1, 7, 24, 30),
  (1, 7, 24, 31),
  (1, 7, 24, 32),
  (1, 7, 24, 33),
  (1, 7, 25, 30),
  (1, 7, 25, 31),
  (1, 7, 25, 32),
  (1, 7, 25, 33),
  (1, 7, 26, 30),
  (1, 7, 26, 31),
  (1, 7, 26, 32),
  (1, 7, 26, 33),
  (1, 7, 27, 30),
  (1, 7, 27, 31),
  (1, 7, 27, 32),
  (1, 7, 27, 33),
  (1, 7, 28, 30),
  (1, 7, 28, 31),
  (1, 7, 28, 32),
  (1, 7, 28, 33)
]

def keysAtPart103 : Array (Key) := #[
  (1, 7, 30, 34),
  (1, 7, 30, 35),
  (1, 7, 30, 36),
  (1, 7, 30, 37),
  (1, 7, 30, 38),
  (1, 7, 31, 34),
  (1, 7, 31, 35),
  (1, 7, 31, 36),
  (1, 7, 31, 37),
  (1, 7, 31, 38),
  (1, 7, 32, 34),
  (1, 7, 32, 35),
  (1, 7, 32, 36),
  (1, 7, 32, 37),
  (1, 7, 32, 38),
  (1, 7, 33, 35),
  (1, 7, 33, 36),
  (1, 7, 33, 37),
  (1, 7, 33, 38),
  (1, 7, 34, 38)
]

def keysAtPart104 : Array (Key) := #[
  (1, 7, 34, 39),
  (1, 8, 0, 1),
  (1, 8, 0, 10),
  (1, 8, 0, 20),
  (1, 8, 1, 3),
  (1, 8, 1, 5),
  (1, 8, 1, 7),
  (1, 8, 1, 15),
  (1, 8, 1, 19),
  (1, 8, 1, 20),
  (1, 8, 1, 21),
  (1, 8, 1, 22),
  (1, 8, 1, 23),
  (1, 8, 1, 24),
  (1, 8, 1, 25),
  (1, 8, 1, 26),
  (1, 8, 1, 27),
  (1, 8, 1, 28),
  (1, 8, 1, 31),
  (1, 8, 1, 32)
]

def keysAtPart105 : Array (Key) := #[
  (1, 8, 1, 33),
  (1, 8, 1, 34),
  (1, 8, 1, 35),
  (1, 8, 1, 36),
  (1, 8, 1, 37),
  (1, 8, 1, 38),
  (1, 8, 1, 39),
  (1, 8, 3, 10),
  (1, 8, 3, 19),
  (1, 8, 3, 20),
  (1, 8, 4, 19),
  (1, 8, 5, 10),
  (1, 8, 5, 20),
  (1, 8, 7, 10),
  (1, 8, 7, 20),
  (1, 8, 10, 19),
  (1, 8, 10, 20),
  (1, 8, 10, 21),
  (1, 8, 10, 22),
  (1, 8, 10, 23)
]

def keysAtPart106 : Array (Key) := #[
  (1, 8, 10, 24),
  (1, 8, 10, 25),
  (1, 8, 10, 26),
  (1, 8, 10, 27),
  (1, 8, 10, 28),
  (1, 8, 10, 29),
  (1, 8, 10, 33),
  (1, 8, 10, 34),
  (1, 8, 10, 35),
  (1, 8, 10, 36),
  (1, 8, 10, 37),
  (1, 8, 10, 38),
  (1, 8, 10, 39),
  (1, 8, 11, 15),
  (1, 8, 11, 16),
  (1, 8, 11, 17),
  (1, 8, 11, 18),
  (1, 8, 11, 19),
  (1, 8, 11, 20),
  (1, 8, 11, 37)
]

def keysAtPart107 : Array (Key) := #[
  (1, 8, 12, 15),
  (1, 8, 12, 16),
  (1, 8, 12, 17),
  (1, 8, 12, 18),
  (1, 8, 12, 19),
  (1, 8, 12, 20),
  (1, 8, 12, 37),
  (1, 8, 13, 15),
  (1, 8, 13, 16),
  (1, 8, 13, 17),
  (1, 8, 13, 18),
  (1, 8, 13, 19),
  (1, 8, 13, 20),
  (1, 8, 13, 37),
  (1, 8, 14, 19),
  (1, 8, 14, 20),
  (1, 8, 15, 19),
  (1, 8, 15, 20),
  (1, 8, 15, 21),
  (1, 8, 15, 22)
]

def keysAtPart108 : Array (Key) := #[
  (1, 8, 15, 23),
  (1, 8, 15, 24),
  (1, 8, 15, 25),
  (1, 8, 15, 26),
  (1, 8, 15, 27),
  (1, 8, 15, 28),
  (1, 8, 15, 34),
  (1, 8, 15, 35),
  (1, 8, 15, 36),
  (1, 8, 15, 38),
  (1, 8, 15, 39),
  (1, 8, 16, 22),
  (1, 8, 16, 23),
  (1, 8, 16, 24),
  (1, 8, 16, 25),
  (1, 8, 16, 26),
  (1, 8, 16, 27),
  (1, 8, 16, 28),
  (1, 8, 16, 34),
  (1, 8, 16, 35)
]

def keysAtPart109 : Array (Key) := #[
  (1, 8, 16, 36),
  (1, 8, 16, 38),
  (1, 8, 16, 39),
  (1, 8, 17, 22),
  (1, 8, 17, 23),
  (1, 8, 17, 24),
  (1, 8, 17, 25),
  (1, 8, 17, 26),
  (1, 8, 17, 27),
  (1, 8, 17, 28),
  (1, 8, 17, 34),
  (1, 8, 17, 35),
  (1, 8, 17, 36),
  (1, 8, 17, 38),
  (1, 8, 17, 39),
  (1, 8, 18, 22),
  (1, 8, 18, 23),
  (1, 8, 18, 24),
  (1, 8, 18, 25),
  (1, 8, 18, 26)
]

def keysAtPart110 : Array (Key) := #[
  (1, 8, 18, 27),
  (1, 8, 18, 28),
  (1, 8, 18, 34),
  (1, 8, 18, 35),
  (1, 8, 18, 36),
  (1, 8, 18, 38),
  (1, 8, 18, 39),
  (1, 8, 19, 20),
  (1, 8, 19, 21),
  (1, 8, 19, 22),
  (1, 8, 19, 23),
  (1, 8, 19, 24),
  (1, 8, 19, 25),
  (1, 8, 19, 26),
  (1, 8, 19, 27),
  (1, 8, 19, 28),
  (1, 8, 19, 29),
  (1, 8, 19, 30),
  (1, 8, 19, 34),
  (1, 8, 19, 35)
]

def keysAtPart111 : Array (Key) := #[
  (1, 8, 19, 36),
  (1, 8, 19, 37),
  (1, 8, 19, 38),
  (1, 8, 19, 39),
  (1, 8, 20, 21),
  (1, 8, 20, 22),
  (1, 8, 20, 23),
  (1, 8, 20, 24),
  (1, 8, 20, 25),
  (1, 8, 20, 26),
  (1, 8, 20, 27),
  (1, 8, 20, 28),
  (1, 8, 20, 29),
  (1, 8, 20, 30),
  (1, 8, 20, 31),
  (1, 8, 20, 32),
  (1, 8, 20, 33),
  (1, 8, 20, 34),
  (1, 8, 20, 35),
  (1, 8, 20, 36)
]

def keysAtPart112 : Array (Key) := #[
  (1, 8, 20, 37),
  (1, 8, 20, 38),
  (1, 8, 20, 39),
  (1, 8, 22, 30),
  (1, 8, 22, 31),
  (1, 8, 22, 32),
  (1, 8, 23, 30),
  (1, 8, 23, 31),
  (1, 8, 23, 32),
  (1, 8, 24, 30),
  (1, 8, 24, 31),
  (1, 8, 24, 32),
  (1, 8, 25, 30),
  (1, 8, 25, 31),
  (1, 8, 25, 32),
  (1, 8, 26, 30),
  (1, 8, 26, 31),
  (1, 8, 26, 32),
  (1, 8, 27, 30),
  (1, 8, 27, 31)
]

def keysAtPart113 : Array (Key) := #[
  (1, 8, 27, 32),
  (1, 8, 28, 30),
  (1, 8, 28, 31),
  (1, 8, 28, 32),
  (1, 8, 30, 34),
  (1, 8, 30, 35),
  (1, 8, 30, 36),
  (1, 8, 30, 38),
  (1, 8, 30, 39),
  (1, 8, 31, 34),
  (1, 8, 31, 35),
  (1, 8, 31, 36),
  (1, 8, 31, 38),
  (1, 8, 31, 39),
  (1, 8, 32, 34),
  (1, 8, 32, 35),
  (1, 8, 32, 36),
  (1, 8, 32, 38),
  (1, 8, 32, 39),
  (1, 9, 2, 4)
]

def keysAtPart114 : Array (Key) := #[
  (1, 9, 2, 6),
  (1, 9, 2, 8),
  (1, 9, 2, 11),
  (1, 9, 2, 12),
  (1, 9, 2, 13),
  (1, 9, 2, 14),
  (1, 9, 2, 15),
  (1, 9, 2, 16),
  (1, 9, 2, 17),
  (1, 9, 2, 18),
  (1, 9, 2, 30),
  (1, 9, 2, 31),
  (1, 9, 2, 32),
  (1, 9, 2, 39),
  (1, 9, 4, 19),
  (1, 9, 4, 20),
  (1, 9, 4, 31),
  (1, 9, 4, 32),
  (1, 9, 4, 33),
  (1, 9, 4, 34)
]

def keysAtPart115 : Array (Key) := #[
  (1, 9, 6, 19),
  (1, 9, 6, 20),
  (1, 9, 6, 31),
  (1, 9, 6, 32),
  (1, 9, 6, 33),
  (1, 9, 6, 34),
  (1, 9, 8, 19),
  (1, 9, 8, 20),
  (1, 9, 8, 31),
  (1, 9, 8, 32),
  (1, 9, 8, 33),
  (1, 9, 8, 34),
  (1, 9, 11, 15),
  (1, 9, 11, 16),
  (1, 9, 11, 17),
  (1, 9, 11, 18),
  (1, 9, 11, 19),
  (1, 9, 11, 20),
  (1, 9, 11, 30),
  (1, 9, 11, 31)
]

def keysAtPart116 : Array (Key) := #[
  (1, 9, 11, 32),
  (1, 9, 11, 33),
  (1, 9, 11, 34),
  (1, 9, 12, 15),
  (1, 9, 12, 16),
  (1, 9, 12, 17),
  (1, 9, 12, 18),
  (1, 9, 12, 19),
  (1, 9, 12, 20),
  (1, 9, 12, 30),
  (1, 9, 12, 31),
  (1, 9, 12, 32),
  (1, 9, 12, 33),
  (1, 9, 12, 34),
  (1, 9, 13, 15),
  (1, 9, 13, 16),
  (1, 9, 13, 17),
  (1, 9, 13, 18),
  (1, 9, 13, 19),
  (1, 9, 13, 20)
]

def keysAtPart117 : Array (Key) := #[
  (1, 9, 13, 30),
  (1, 9, 13, 31),
  (1, 9, 13, 32),
  (1, 9, 13, 33),
  (1, 9, 13, 34),
  (1, 9, 14, 19),
  (1, 9, 14, 20),
  (1, 9, 14, 33),
  (1, 9, 14, 34),
  (1, 9, 15, 19),
  (1, 9, 15, 20),
  (1, 9, 15, 22),
  (1, 9, 15, 23),
  (1, 9, 15, 24),
  (1, 9, 15, 25),
  (1, 9, 15, 26),
  (1, 9, 15, 27),
  (1, 9, 15, 28),
  (1, 9, 15, 34),
  (1, 9, 15, 35)
]

def keysAtPart118 : Array (Key) := #[
  (1, 9, 15, 36),
  (1, 9, 15, 37),
  (1, 9, 15, 38),
  (1, 9, 15, 39),
  (1, 9, 16, 19),
  (1, 9, 16, 20),
  (1, 9, 16, 22),
  (1, 9, 16, 23),
  (1, 9, 16, 24),
  (1, 9, 16, 25),
  (1, 9, 16, 26),
  (1, 9, 16, 27),
  (1, 9, 16, 28),
  (1, 9, 16, 34),
  (1, 9, 16, 35),
  (1, 9, 16, 36),
  (1, 9, 16, 37),
  (1, 9, 16, 38),
  (1, 9, 16, 39),
  (1, 9, 17, 19)
]

def keysAtPart119 : Array (Key) := #[
  (1, 9, 17, 20),
  (1, 9, 17, 22),
  (1, 9, 17, 23),
  (1, 9, 17, 24),
  (1, 9, 17, 25),
  (1, 9, 17, 26),
  (1, 9, 17, 27),
  (1, 9, 17, 28),
  (1, 9, 17, 34),
  (1, 9, 17, 35),
  (1, 9, 17, 36),
  (1, 9, 17, 37),
  (1, 9, 17, 38),
  (1, 9, 17, 39),
  (1, 9, 18, 19),
  (1, 9, 18, 20),
  (1, 9, 18, 22),
  (1, 9, 18, 23),
  (1, 9, 18, 24),
  (1, 9, 18, 25)
]

def keysAtPart120 : Array (Key) := #[
  (1, 9, 18, 26),
  (1, 9, 18, 27),
  (1, 9, 18, 28),
  (1, 9, 18, 34),
  (1, 9, 18, 35),
  (1, 9, 18, 36),
  (1, 9, 18, 37),
  (1, 9, 18, 38),
  (1, 9, 18, 39),
  (1, 9, 19, 30),
  (1, 9, 19, 31),
  (1, 9, 19, 32),
  (1, 9, 19, 39),
  (1, 9, 20, 30),
  (1, 9, 20, 31),
  (1, 9, 20, 32),
  (1, 9, 20, 39),
  (1, 9, 22, 30),
  (1, 9, 23, 30),
  (1, 9, 24, 30)
]

def keysAtPart121 : Array (Key) := #[
  (1, 9, 24, 31),
  (1, 9, 24, 32),
  (1, 9, 25, 30),
  (1, 9, 25, 31),
  (1, 9, 25, 32),
  (1, 9, 26, 30),
  (1, 9, 26, 31),
  (1, 9, 26, 32),
  (1, 9, 27, 30),
  (1, 9, 27, 31),
  (1, 9, 27, 32),
  (1, 9, 28, 30),
  (1, 9, 28, 31),
  (1, 9, 28, 32),
  (1, 9, 29, 31),
  (1, 9, 29, 32),
  (1, 9, 30, 34),
  (1, 9, 30, 35),
  (1, 9, 30, 36),
  (1, 9, 30, 37)
]

def keysAtPart122 : Array (Key) := #[
  (1, 9, 30, 38),
  (1, 9, 30, 39),
  (1, 9, 31, 34),
  (1, 9, 31, 35),
  (1, 9, 31, 36),
  (1, 9, 31, 37),
  (1, 9, 31, 38),
  (1, 9, 31, 39),
  (1, 9, 32, 34),
  (1, 9, 32, 35),
  (1, 9, 32, 36),
  (1, 9, 32, 37),
  (1, 9, 32, 38),
  (1, 9, 32, 39),
  (1, 9, 33, 39),
  (1, 9, 34, 39),
  (1, 10, 4, 19),
  (1, 10, 4, 20),
  (1, 10, 5, 19),
  (1, 10, 5, 20)
]

def keysAtPart123 : Array (Key) := #[
  (1, 10, 6, 19),
  (1, 10, 6, 20),
  (1, 10, 7, 14),
  (1, 10, 7, 19),
  (1, 10, 7, 20),
  (1, 10, 8, 19),
  (1, 10, 8, 20),
  (1, 10, 11, 13),
  (1, 10, 11, 14),
  (1, 10, 11, 15),
  (1, 10, 11, 19),
  (1, 10, 11, 20),
  (1, 10, 11, 23),
  (1, 10, 11, 24),
  (1, 10, 11, 25),
  (1, 10, 11, 26),
  (1, 10, 11, 27),
  (1, 10, 11, 28),
  (1, 10, 11, 30),
  (1, 10, 11, 31)
]

def keysAtPart124 : Array (Key) := #[
  (1, 10, 11, 32),
  (1, 10, 11, 34),
  (1, 10, 11, 35),
  (1, 10, 11, 36),
  (1, 10, 11, 37),
  (1, 10, 11, 38),
  (1, 10, 11, 39),
  (1, 10, 12, 14),
  (1, 10, 12, 15),
  (1, 10, 12, 19),
  (1, 10, 12, 20),
  (1, 10, 12, 23),
  (1, 10, 12, 24),
  (1, 10, 12, 25),
  (1, 10, 12, 26),
  (1, 10, 12, 27),
  (1, 10, 12, 28),
  (1, 10, 12, 30),
  (1, 10, 12, 31),
  (1, 10, 12, 32)
]

def keysAtPart125 : Array (Key) := #[
  (1, 10, 12, 34),
  (1, 10, 12, 35),
  (1, 10, 12, 36),
  (1, 10, 12, 37),
  (1, 10, 12, 38),
  (1, 10, 12, 39),
  (1, 10, 13, 19),
  (1, 10, 13, 20),
  (1, 10, 13, 21),
  (1, 10, 13, 23),
  (1, 10, 13, 24),
  (1, 10, 13, 25),
  (1, 10, 13, 26),
  (1, 10, 13, 27),
  (1, 10, 13, 28),
  (1, 10, 13, 30),
  (1, 10, 13, 31),
  (1, 10, 13, 32),
  (1, 10, 13, 34),
  (1, 10, 13, 35)
]

def keysAtPart126 : Array (Key) := #[
  (1, 10, 13, 36),
  (1, 10, 13, 37),
  (1, 10, 13, 38),
  (1, 10, 13, 39),
  (1, 10, 14, 16),
  (1, 10, 14, 17),
  (1, 10, 14, 18),
  (1, 10, 14, 19),
  (1, 10, 14, 20),
  (1, 10, 14, 23),
  (1, 10, 14, 24),
  (1, 10, 14, 25),
  (1, 10, 14, 26),
  (1, 10, 14, 27),
  (1, 10, 14, 28),
  (1, 10, 14, 30),
  (1, 10, 14, 31),
  (1, 10, 14, 32),
  (1, 10, 14, 34),
  (1, 10, 14, 35)
]

def keysAtPart127 : Array (Key) := #[
  (1, 10, 14, 36),
  (1, 10, 14, 37),
  (1, 10, 14, 38),
  (1, 10, 14, 39),
  (1, 10, 15, 19),
  (1, 10, 15, 20),
  (1, 10, 15, 21),
  (1, 10, 15, 22),
  (1, 10, 15, 23),
  (1, 10, 15, 24),
  (1, 10, 15, 25),
  (1, 10, 15, 26),
  (1, 10, 15, 27),
  (1, 10, 15, 28),
  (1, 10, 15, 30),
  (1, 10, 15, 31),
  (1, 10, 15, 32),
  (1, 10, 15, 34),
  (1, 10, 15, 35),
  (1, 10, 15, 36)
]

def keysAtPart128 : Array (Key) := #[
  (1, 10, 15, 37),
  (1, 10, 15, 38),
  (1, 10, 15, 39),
  (1, 10, 16, 19),
  (1, 10, 16, 20),
  (1, 10, 16, 21),
  (1, 10, 16, 22),
  (1, 10, 17, 19),
  (1, 10, 17, 20),
  (1, 10, 17, 21),
  (1, 10, 17, 22),
  (1, 10, 18, 19),
  (1, 10, 18, 20),
  (1, 10, 18, 21),
  (1, 10, 18, 22),
  (1, 10, 19, 20),
  (1, 10, 19, 21),
  (1, 10, 19, 22),
  (1, 10, 19, 23),
  (1, 10, 19, 24)
]

def keysAtPart129 : Array (Key) := #[
  (1, 10, 19, 25),
  (1, 10, 19, 26),
  (1, 10, 19, 27),
  (1, 10, 19, 28),
  (1, 10, 19, 30),
  (1, 10, 19, 31),
  (1, 10, 19, 32),
  (1, 10, 19, 33),
  (1, 10, 19, 34),
  (1, 10, 19, 35),
  (1, 10, 19, 36),
  (1, 10, 19, 37),
  (1, 10, 19, 38),
  (1, 10, 19, 39),
  (1, 10, 20, 21),
  (1, 10, 20, 22),
  (1, 10, 20, 23),
  (1, 10, 20, 24),
  (1, 10, 20, 25),
  (1, 10, 20, 26)
]

def keysAtPart130 : Array (Key) := #[
  (1, 10, 20, 27),
  (1, 10, 20, 28),
  (1, 10, 20, 30),
  (1, 10, 20, 31),
  (1, 10, 20, 32),
  (1, 10, 20, 33),
  (1, 10, 20, 34),
  (1, 10, 20, 35),
  (1, 10, 20, 36),
  (1, 10, 20, 37),
  (1, 10, 20, 38),
  (1, 10, 20, 39),
  (1, 10, 21, 23),
  (1, 10, 21, 24),
  (1, 10, 21, 25),
  (1, 10, 21, 26),
  (1, 10, 21, 27),
  (1, 10, 21, 28),
  (1, 10, 21, 30),
  (1, 10, 21, 31)
]

def keysAtPart131 : Array (Key) := #[
  (1, 10, 21, 32),
  (1, 10, 21, 34),
  (1, 10, 21, 35),
  (1, 10, 21, 36),
  (1, 10, 21, 37),
  (1, 10, 21, 38),
  (1, 10, 21, 39),
  (1, 10, 22, 30),
  (1, 10, 22, 31),
  (1, 10, 22, 32),
  (1, 10, 22, 39),
  (1, 10, 23, 30),
  (1, 10, 23, 31),
  (1, 10, 23, 32),
  (1, 10, 24, 30),
  (1, 10, 24, 31),
  (1, 10, 24, 32),
  (1, 10, 25, 30),
  (1, 10, 25, 31),
  (1, 10, 25, 32)
]

def keysAtPart132 : Array (Key) := #[
  (1, 10, 26, 30),
  (1, 10, 26, 31),
  (1, 10, 26, 32),
  (1, 10, 27, 30),
  (1, 10, 27, 31),
  (1, 10, 27, 32),
  (1, 10, 28, 30),
  (1, 10, 28, 31),
  (1, 10, 28, 32),
  (1, 10, 30, 34),
  (1, 10, 30, 35),
  (1, 10, 30, 36),
  (1, 10, 30, 37),
  (1, 10, 30, 38),
  (1, 10, 30, 39),
  (1, 10, 31, 34),
  (1, 10, 31, 35),
  (1, 10, 31, 36),
  (1, 10, 31, 37),
  (1, 10, 31, 38)
]

def keysAtPart133 : Array (Key) := #[
  (1, 10, 31, 39),
  (1, 10, 32, 34),
  (1, 10, 32, 35),
  (1, 10, 32, 36),
  (1, 10, 32, 37),
  (1, 10, 32, 38),
  (1, 10, 32, 39),
  (1, 18, 3, 4),
  (1, 18, 3, 5),
  (1, 18, 3, 6),
  (1, 18, 3, 7),
  (1, 18, 3, 8),
  (1, 18, 3, 9),
  (1, 18, 3, 10),
  (1, 18, 3, 19),
  (1, 18, 3, 20),
  (1, 18, 3, 21),
  (1, 18, 3, 22),
  (1, 18, 3, 23),
  (1, 18, 3, 24)
]

def keysAtPart134 : Array (Key) := #[
  (1, 18, 3, 25),
  (1, 18, 3, 26),
  (1, 18, 3, 27),
  (1, 18, 3, 28),
  (1, 18, 3, 29),
  (1, 18, 3, 35),
  (1, 18, 3, 36),
  (1, 18, 3, 37),
  (1, 18, 3, 38),
  (1, 18, 3, 39),
  (1, 18, 4, 5),
  (1, 18, 4, 6),
  (1, 18, 4, 7),
  (1, 18, 4, 8),
  (1, 18, 4, 9),
  (1, 18, 4, 10),
  (1, 18, 4, 19),
  (1, 18, 4, 20),
  (1, 18, 4, 21),
  (1, 18, 4, 22)
]

def keysAtPart135 : Array (Key) := #[
  (1, 18, 4, 23),
  (1, 18, 4, 24),
  (1, 18, 4, 25),
  (1, 18, 4, 26),
  (1, 18, 4, 27),
  (1, 18, 4, 28),
  (1, 18, 4, 29),
  (1, 18, 4, 30),
  (1, 18, 4, 31),
  (1, 18, 4, 32),
  (1, 18, 4, 33),
  (1, 18, 4, 34),
  (1, 18, 4, 35),
  (1, 18, 4, 36),
  (1, 18, 4, 37),
  (1, 18, 4, 38),
  (1, 18, 4, 39),
  (1, 18, 5, 9),
  (1, 18, 5, 10),
  (1, 18, 5, 19)
]

def keysAtPart136 : Array (Key) := #[
  (1, 18, 5, 20),
  (1, 18, 5, 21),
  (1, 18, 5, 22),
  (1, 18, 5, 23),
  (1, 18, 5, 24),
  (1, 18, 5, 30),
  (1, 18, 5, 31),
  (1, 18, 5, 32),
  (1, 18, 5, 33),
  (1, 18, 5, 36),
  (1, 18, 5, 37),
  (1, 18, 5, 38),
  (1, 18, 6, 19),
  (1, 18, 6, 20),
  (1, 18, 6, 21),
  (1, 18, 6, 22),
  (1, 18, 6, 23),
  (1, 18, 6, 24),
  (1, 18, 6, 29),
  (1, 18, 6, 30)
]

def keysAtPart137 : Array (Key) := #[
  (1, 18, 6, 31),
  (1, 18, 6, 32),
  (1, 18, 6, 33),
  (1, 18, 6, 36),
  (1, 18, 6, 37),
  (1, 18, 6, 38),
  (1, 18, 7, 9),
  (1, 18, 7, 10),
  (1, 18, 7, 19),
  (1, 18, 7, 20),
  (1, 18, 7, 21),
  (1, 18, 7, 22),
  (1, 18, 7, 23),
  (1, 18, 7, 24),
  (1, 18, 7, 29),
  (1, 18, 7, 30),
  (1, 18, 7, 31),
  (1, 18, 7, 32),
  (1, 18, 7, 33),
  (1, 18, 7, 36)
]

def keysAtPart138 : Array (Key) := #[
  (1, 18, 7, 37),
  (1, 18, 7, 38),
  (1, 18, 8, 19),
  (1, 18, 8, 20),
  (1, 18, 8, 21),
  (1, 18, 8, 22),
  (1, 18, 8, 23),
  (1, 18, 8, 24),
  (1, 18, 8, 29),
  (1, 18, 8, 30),
  (1, 18, 8, 31),
  (1, 18, 8, 32),
  (1, 18, 8, 33),
  (1, 18, 8, 36),
  (1, 18, 8, 37),
  (1, 18, 8, 38),
  (1, 18, 9, 10),
  (1, 18, 9, 19),
  (1, 18, 9, 20),
  (1, 18, 9, 21)
]

def keysAtPart139 : Array (Key) := #[
  (1, 18, 9, 22),
  (1, 18, 9, 23),
  (1, 18, 9, 24),
  (1, 18, 9, 30),
  (1, 18, 9, 31),
  (1, 18, 9, 32),
  (1, 18, 9, 33),
  (1, 18, 9, 36),
  (1, 18, 9, 37),
  (1, 18, 9, 38),
  (1, 18, 10, 19),
  (1, 18, 10, 20),
  (1, 18, 10, 21),
  (1, 18, 10, 22),
  (1, 18, 10, 23),
  (1, 18, 10, 24),
  (1, 18, 10, 30),
  (1, 18, 10, 31),
  (1, 18, 10, 32),
  (1, 18, 10, 33)
]

def keysAtPart140 : Array (Key) := #[
  (1, 18, 10, 36),
  (1, 18, 10, 37),
  (1, 18, 10, 38),
  (1, 18, 19, 25),
  (1, 18, 19, 26),
  (1, 18, 19, 27),
  (1, 18, 19, 28),
  (1, 18, 19, 29),
  (1, 18, 19, 35),
  (1, 18, 19, 39),
  (1, 18, 20, 25),
  (1, 18, 20, 26),
  (1, 18, 20, 27),
  (1, 18, 20, 28),
  (1, 18, 20, 29),
  (1, 18, 20, 35),
  (1, 18, 20, 39),
  (1, 18, 21, 23),
  (1, 18, 21, 24),
  (1, 18, 21, 25)
]

def keysAtPart141 : Array (Key) := #[
  (1, 18, 21, 26),
  (1, 18, 21, 27),
  (1, 18, 21, 28),
  (1, 18, 21, 29),
  (1, 18, 21, 35),
  (1, 18, 21, 36),
  (1, 18, 21, 37),
  (1, 18, 21, 38),
  (1, 18, 21, 39),
  (1, 18, 22, 28),
  (1, 18, 22, 29),
  (1, 18, 22, 36),
  (1, 18, 22, 37),
  (1, 18, 22, 38),
  (1, 18, 23, 28),
  (1, 18, 23, 29),
  (1, 18, 23, 36),
  (1, 18, 23, 37),
  (1, 18, 23, 38),
  (1, 18, 24, 28)
]

def keysAtPart142 : Array (Key) := #[
  (1, 18, 24, 29),
  (1, 18, 24, 36),
  (1, 18, 24, 37),
  (1, 18, 24, 38),
  (1, 18, 25, 29),
  (1, 18, 25, 30),
  (1, 18, 25, 31),
  (1, 18, 25, 32),
  (1, 18, 25, 33),
  (1, 18, 26, 29),
  (1, 18, 26, 30),
  (1, 18, 26, 31),
  (1, 18, 26, 32),
  (1, 18, 26, 33),
  (1, 18, 27, 29),
  (1, 18, 27, 30),
  (1, 18, 27, 31),
  (1, 18, 27, 32),
  (1, 18, 27, 33),
  (1, 18, 28, 30)
]

def keysAtPart143 : Array (Key) := #[
  (1, 18, 28, 31),
  (1, 18, 28, 32),
  (1, 18, 28, 33),
  (1, 18, 28, 36),
  (1, 18, 28, 37),
  (1, 18, 28, 38),
  (1, 18, 29, 33),
  (1, 18, 29, 34),
  (1, 18, 29, 35),
  (1, 18, 29, 36),
  (1, 18, 29, 37),
  (1, 18, 29, 39),
  (1, 18, 30, 35),
  (1, 18, 30, 39),
  (1, 18, 31, 35),
  (1, 18, 31, 39),
  (1, 18, 32, 35),
  (1, 18, 32, 39),
  (1, 18, 33, 35),
  (1, 18, 33, 39)
]

def keysAtPart144 : Array (Key) := #[
  (2, 566400940041, 0, 0),
  (2, 7524122502, 0, 0),
  (2, 16645126649, 0, 0),
  (2, 15047097337, 0, 0),
  (2, 7524120582, 0, 0),
  (2, 7524114438, 0, 0),
  (2, 7524059142, 0, 0),
  (2, 16647178233, 0, 0),
  (2, 33286520826, 0, 0),
  (2, 33288091650, 0, 0),
  (2, 33294383106, 0, 0),
  (2, 832955744226, 0, 0),
  (2, 514324428802, 0, 0),
  (2, 33317451778, 0, 0),
  (2, 16646668317, 0, 0),
  (2, 33286520378, 0, 0),
  (2, 564788721665, 0, 0),
  (2, 33288091698, 0, 0),
  (2, 564788658185, 0, 0),
  (2, 33286520810, 0, 0)
]

def keysAtPart145 : Array (Key) := #[
  (2, 283201472502, 0, 0),
  (2, 832151551998, 0, 0),
  (2, 17046112249, 0, 0),
  (2, 7518257158, 0, 0),
  (2, 33287567410, 0, 0),
  (2, 33287567594, 0, 0),
  (2, 566399334401, 0, 0),
  (2, 33288093578, 0, 0),
  (2, 33287568378, 0, 0),
  (2, 33286520722, 0, 0),
  (2, 564803338265, 0, 0),
  (2, 566399320073, 0, 0),
  (2, 16646670285, 0, 0),
  (2, 33293828102, 0, 0),
  (2, 7524581266, 0, 0),
  (2, 7518259174, 0, 0),
  (2, 7516684294, 0, 0),
  (2, 33286488070, 0, 0),
  (2, 7516717010, 0, 0),
  (2, 566399320121, 0, 0)
]

def keysAtPart146 : Array (Key) := #[
  (2, 33287536678, 0, 0),
  (2, 33286488102, 0, 0),
  (2, 7524550598, 0, 0),
  (2, 7524055250, 0, 0),
  (2, 7524056658, 0, 0),
  (2, 566399271161, 0, 0),
  (2, 566401417465, 0, 0),
  (2, 832157779718, 0, 0),
  (2, 564792328297, 0, 0),
  (2, 566399795321, 0, 0),
  (2, 33288062726, 0, 0),
  (2, 564789231729, 0, 0),
  (2, 33288091706, 0, 0),
  (2, 16647178105, 0, 0),
  (2, 566402942953, 0, 0),
  (2, 33286519634, 0, 0),
  (2, 15036057261, 0, 0),
  (2, 7516716370, 0, 0),
  (2, 566401418233, 0, 0),
  (2, 703840371193, 0, 0)
]

def keysAtPart147 : Array (Key) := #[
  (2, 33288061958, 0, 0),
  (2, 7518258694, 0, 0),
  (2, 33286488134, 0, 0),
  (2, 566402990585, 0, 0),
  (2, 33286488326, 0, 0),
  (2, 15035008685, 0, 0),
  (2, 566399795705, 0, 0),
  (2, 564792328697, 0, 0),
  (2, 566402941409, 0, 0),
  (2, 564789232113, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 1480 then (if i < 740 then (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 260 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))) else (if i < 300 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))) else (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))))) else (if i < 640 then (if i < 580 then (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0)) else (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else keysAtPart31[i-620]?.getD (3,0,0,0)))) else (if i < 680 then (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else keysAtPart33[i-660]?.getD (3,0,0,0)) else (if i < 700 then keysAtPart34[i-680]?.getD (3,0,0,0) else (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else keysAtPart36[i-720]?.getD (3,0,0,0))))))) else (if i < 1100 then (if i < 920 then (if i < 820 then (if i < 780 then (if i < 760 then keysAtPart37[i-740]?.getD (3,0,0,0) else keysAtPart38[i-760]?.getD (3,0,0,0)) else (if i < 800 then keysAtPart39[i-780]?.getD (3,0,0,0) else keysAtPart40[i-800]?.getD (3,0,0,0))) else (if i < 860 then (if i < 840 then keysAtPart41[i-820]?.getD (3,0,0,0) else keysAtPart42[i-840]?.getD (3,0,0,0)) else (if i < 880 then keysAtPart43[i-860]?.getD (3,0,0,0) else (if i < 900 then keysAtPart44[i-880]?.getD (3,0,0,0) else keysAtPart45[i-900]?.getD (3,0,0,0))))) else (if i < 1000 then (if i < 960 then (if i < 940 then keysAtPart46[i-920]?.getD (3,0,0,0) else keysAtPart47[i-940]?.getD (3,0,0,0)) else (if i < 980 then keysAtPart48[i-960]?.getD (3,0,0,0) else keysAtPart49[i-980]?.getD (3,0,0,0))) else (if i < 1040 then (if i < 1020 then keysAtPart50[i-1000]?.getD (3,0,0,0) else keysAtPart51[i-1020]?.getD (3,0,0,0)) else (if i < 1060 then keysAtPart52[i-1040]?.getD (3,0,0,0) else (if i < 1080 then keysAtPart53[i-1060]?.getD (3,0,0,0) else keysAtPart54[i-1080]?.getD (3,0,0,0)))))) else (if i < 1280 then (if i < 1180 then (if i < 1140 then (if i < 1120 then keysAtPart55[i-1100]?.getD (3,0,0,0) else keysAtPart56[i-1120]?.getD (3,0,0,0)) else (if i < 1160 then keysAtPart57[i-1140]?.getD (3,0,0,0) else keysAtPart58[i-1160]?.getD (3,0,0,0))) else (if i < 1220 then (if i < 1200 then keysAtPart59[i-1180]?.getD (3,0,0,0) else keysAtPart60[i-1200]?.getD (3,0,0,0)) else (if i < 1240 then keysAtPart61[i-1220]?.getD (3,0,0,0) else (if i < 1260 then keysAtPart62[i-1240]?.getD (3,0,0,0) else keysAtPart63[i-1260]?.getD (3,0,0,0))))) else (if i < 1380 then (if i < 1320 then (if i < 1300 then keysAtPart64[i-1280]?.getD (3,0,0,0) else keysAtPart65[i-1300]?.getD (3,0,0,0)) else (if i < 1340 then keysAtPart66[i-1320]?.getD (3,0,0,0) else (if i < 1360 then keysAtPart67[i-1340]?.getD (3,0,0,0) else keysAtPart68[i-1360]?.getD (3,0,0,0)))) else (if i < 1420 then (if i < 1400 then keysAtPart69[i-1380]?.getD (3,0,0,0) else keysAtPart70[i-1400]?.getD (3,0,0,0)) else (if i < 1440 then keysAtPart71[i-1420]?.getD (3,0,0,0) else (if i < 1460 then keysAtPart72[i-1440]?.getD (3,0,0,0) else keysAtPart73[i-1460]?.getD (3,0,0,0)))))))) else (if i < 2220 then (if i < 1840 then (if i < 1660 then (if i < 1560 then (if i < 1520 then (if i < 1500 then keysAtPart74[i-1480]?.getD (3,0,0,0) else keysAtPart75[i-1500]?.getD (3,0,0,0)) else (if i < 1540 then keysAtPart76[i-1520]?.getD (3,0,0,0) else keysAtPart77[i-1540]?.getD (3,0,0,0))) else (if i < 1600 then (if i < 1580 then keysAtPart78[i-1560]?.getD (3,0,0,0) else keysAtPart79[i-1580]?.getD (3,0,0,0)) else (if i < 1620 then keysAtPart80[i-1600]?.getD (3,0,0,0) else (if i < 1640 then keysAtPart81[i-1620]?.getD (3,0,0,0) else keysAtPart82[i-1640]?.getD (3,0,0,0))))) else (if i < 1740 then (if i < 1700 then (if i < 1680 then keysAtPart83[i-1660]?.getD (3,0,0,0) else keysAtPart84[i-1680]?.getD (3,0,0,0)) else (if i < 1720 then keysAtPart85[i-1700]?.getD (3,0,0,0) else keysAtPart86[i-1720]?.getD (3,0,0,0))) else (if i < 1780 then (if i < 1760 then keysAtPart87[i-1740]?.getD (3,0,0,0) else keysAtPart88[i-1760]?.getD (3,0,0,0)) else (if i < 1800 then keysAtPart89[i-1780]?.getD (3,0,0,0) else (if i < 1820 then keysAtPart90[i-1800]?.getD (3,0,0,0) else keysAtPart91[i-1820]?.getD (3,0,0,0)))))) else (if i < 2020 then (if i < 1920 then (if i < 1880 then (if i < 1860 then keysAtPart92[i-1840]?.getD (3,0,0,0) else keysAtPart93[i-1860]?.getD (3,0,0,0)) else (if i < 1900 then keysAtPart94[i-1880]?.getD (3,0,0,0) else keysAtPart95[i-1900]?.getD (3,0,0,0))) else (if i < 1960 then (if i < 1940 then keysAtPart96[i-1920]?.getD (3,0,0,0) else keysAtPart97[i-1940]?.getD (3,0,0,0)) else (if i < 1980 then keysAtPart98[i-1960]?.getD (3,0,0,0) else (if i < 2000 then keysAtPart99[i-1980]?.getD (3,0,0,0) else keysAtPart100[i-2000]?.getD (3,0,0,0))))) else (if i < 2120 then (if i < 2060 then (if i < 2040 then keysAtPart101[i-2020]?.getD (3,0,0,0) else keysAtPart102[i-2040]?.getD (3,0,0,0)) else (if i < 2080 then keysAtPart103[i-2060]?.getD (3,0,0,0) else (if i < 2100 then keysAtPart104[i-2080]?.getD (3,0,0,0) else keysAtPart105[i-2100]?.getD (3,0,0,0)))) else (if i < 2160 then (if i < 2140 then keysAtPart106[i-2120]?.getD (3,0,0,0) else keysAtPart107[i-2140]?.getD (3,0,0,0)) else (if i < 2180 then keysAtPart108[i-2160]?.getD (3,0,0,0) else (if i < 2200 then keysAtPart109[i-2180]?.getD (3,0,0,0) else keysAtPart110[i-2200]?.getD (3,0,0,0))))))) else (if i < 2580 then (if i < 2400 then (if i < 2300 then (if i < 2260 then (if i < 2240 then keysAtPart111[i-2220]?.getD (3,0,0,0) else keysAtPart112[i-2240]?.getD (3,0,0,0)) else (if i < 2280 then keysAtPart113[i-2260]?.getD (3,0,0,0) else keysAtPart114[i-2280]?.getD (3,0,0,0))) else (if i < 2340 then (if i < 2320 then keysAtPart115[i-2300]?.getD (3,0,0,0) else keysAtPart116[i-2320]?.getD (3,0,0,0)) else (if i < 2360 then keysAtPart117[i-2340]?.getD (3,0,0,0) else (if i < 2380 then keysAtPart118[i-2360]?.getD (3,0,0,0) else keysAtPart119[i-2380]?.getD (3,0,0,0))))) else (if i < 2480 then (if i < 2440 then (if i < 2420 then keysAtPart120[i-2400]?.getD (3,0,0,0) else keysAtPart121[i-2420]?.getD (3,0,0,0)) else (if i < 2460 then keysAtPart122[i-2440]?.getD (3,0,0,0) else keysAtPart123[i-2460]?.getD (3,0,0,0))) else (if i < 2520 then (if i < 2500 then keysAtPart124[i-2480]?.getD (3,0,0,0) else keysAtPart125[i-2500]?.getD (3,0,0,0)) else (if i < 2540 then keysAtPart126[i-2520]?.getD (3,0,0,0) else (if i < 2560 then keysAtPart127[i-2540]?.getD (3,0,0,0) else keysAtPart128[i-2560]?.getD (3,0,0,0)))))) else (if i < 2760 then (if i < 2660 then (if i < 2620 then (if i < 2600 then keysAtPart129[i-2580]?.getD (3,0,0,0) else keysAtPart130[i-2600]?.getD (3,0,0,0)) else (if i < 2640 then keysAtPart131[i-2620]?.getD (3,0,0,0) else keysAtPart132[i-2640]?.getD (3,0,0,0))) else (if i < 2700 then (if i < 2680 then keysAtPart133[i-2660]?.getD (3,0,0,0) else keysAtPart134[i-2680]?.getD (3,0,0,0)) else (if i < 2720 then keysAtPart135[i-2700]?.getD (3,0,0,0) else (if i < 2740 then keysAtPart136[i-2720]?.getD (3,0,0,0) else keysAtPart137[i-2740]?.getD (3,0,0,0))))) else (if i < 2860 then (if i < 2800 then (if i < 2780 then keysAtPart138[i-2760]?.getD (3,0,0,0) else keysAtPart139[i-2780]?.getD (3,0,0,0)) else (if i < 2820 then keysAtPart140[i-2800]?.getD (3,0,0,0) else (if i < 2840 then keysAtPart141[i-2820]?.getD (3,0,0,0) else keysAtPart142[i-2840]?.getD (3,0,0,0)))) else (if i < 2900 then (if i < 2880 then keysAtPart143[i-2860]?.getD (3,0,0,0) else keysAtPart144[i-2880]?.getD (3,0,0,0)) else (if i < 2920 then keysAtPart145[i-2900]?.getD (3,0,0,0) else (if i < 2940 then keysAtPart146[i-2920]?.getD (3,0,0,0) else keysAtPart147[i-2940]?.getD (3,0,0,0)))))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(2689, 1447), (2716, 1449), (2809, 1479), (2816, 1481), (2828, 1483), (2871, 1499), (2873, 1501), (2875, 1503), (2877, 1505), (2879, 1507), (2894, 0)],
  [(2486, 823), (2505, 825), (2523, 827), (2543, 829), (2562, 831), (2593, 839), (2611, 841), (2626, 843), (2630, 845), (2654, 861), (2660, 863), (2666, 865), (2884, 0)],
  [(2293, 725), (2363, 751), (2378, 753), (2393, 755), (2408, 757), (2412, 759), (2416, 761), (2441, 781), (2447, 783), (2453, 785), (2454, 787), (2455, 789), (2940, 0)],
  [(2106, 643), (2132, 661), (2170, 671), (2182, 673), (2194, 675), (2206, 677), (2223, 679), (2242, 681), (2268, 701), (2273, 703), (2278, 705), (2941, 0)],
  [(1576, 483), (1634, 497), (1649, 499), (1665, 501), (1680, 503), (1695, 505), (1710, 507), (1725, 509), (1740, 511), (1757, 519), (1771, 521), (1785, 523), (1799, 525), (1827, 541), (1834, 543), (1841, 545), (2881, 0)],
  [(1079, 323), (1122, 333), (1137, 335), (1151, 337), (1165, 339), (1181, 341), (1207, 351), (1218, 353), (1229, 355), (1240, 357), (1254, 359), (1268, 361), (1297, 381), (1302, 383), (1307, 385), (2915, 0)],
  [(688, 245), (722, 251), (742, 253), (763, 255), (784, 257), (805, 259), (826, 261), (895, 271), (915, 273), (935, 275), (955, 277), (968, 279), (985, 281), (1021, 297), (1025, 299), (1031, 301), (1037, 303), (1043, 305), (1047, 317), (2900, 0)],
  [(2547, 831), (2566, 833), (2570, 835), (2574, 837), (2577, 839), (2595, 841), (2627, 861), (2628, 863), (2629, 865), (2903, 0)],
  [(2957, 845), (2472, 823), (2491, 825), (2509, 827), (2529, 829), (2548, 831), (2578, 839), (2596, 841), (2612, 843), (2631, 861), (2632, 863), (2633, 865), (2884, 0)],
  [(2957, 845), (2473, 823), (2492, 825), (2510, 827), (2530, 829), (2549, 831), (2579, 839), (2597, 841), (2613, 843), (2634, 861), (2635, 863), (2636, 865), (2884, 0)],
  [(2957, 845), (2474, 823), (2493, 825), (2511, 827), (2531, 829), (2550, 831), (2580, 839), (2598, 841), (2614, 843), (2637, 861), (2638, 863), (2639, 865), (2884, 0)],
  [(2957, 845), (2475, 823), (2494, 825), (2512, 827), (2532, 829), (2551, 831), (2581, 839), (2599, 841), (2615, 843), (2640, 861), (2641, 863), (2642, 865), (2884, 0)],
  [(2957, 845), (2476, 823), (2495, 825), (2513, 827), (2533, 829), (2552, 831), (2582, 839), (2600, 841), (2616, 843), (2643, 861), (2644, 863), (2645, 865), (2884, 0)],
  [(2957, 845), (2477, 823), (2496, 825), (2514, 827), (2534, 829), (2553, 831), (2583, 839), (2601, 841), (2617, 843), (2646, 861), (2647, 863), (2648, 865), (2884, 0)],
  [(2957, 845), (2481, 823), (2500, 825), (2518, 827), (2538, 829), (2557, 831), (2588, 839), (2606, 841), (2621, 843), (2649, 861), (2655, 863), (2661, 865), (2884, 0)],
  [(2957, 845), (2482, 823), (2501, 825), (2519, 827), (2539, 829), (2558, 831), (2589, 839), (2607, 841), (2622, 843), (2650, 861), (2656, 863), (2662, 865), (2884, 0)],
  [(2957, 845), (2483, 823), (2502, 825), (2520, 827), (2540, 829), (2559, 831), (2590, 839), (2608, 841), (2623, 843), (2651, 861), (2657, 863), (2663, 865), (2884, 0)],
  [(2957, 845), (2484, 823), (2503, 825), (2521, 827), (2541, 829), (2560, 831), (2591, 839), (2609, 841), (2624, 843), (2652, 861), (2658, 863), (2664, 865), (2884, 0)],
  [(2957, 845), (2485, 823), (2504, 825), (2522, 827), (2542, 829), (2561, 831), (2592, 839), (2610, 841), (2625, 843), (2653, 861), (2659, 863), (2665, 865), (2884, 0)],
  [(2957, 845), (2468, 829), (2469, 831), (2470, 839), (2471, 841), (2478, 861), (2479, 863), (2480, 865), (2885, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(2957, 845), (2467, 823), (2506, 839), (2507, 841), (2508, 843), (2515, 861), (2516, 863), (2517, 865), (2886, 0)],
  [(2957, 845), (2970, 827), (2487, 829), (2488, 831), (2489, 839), (2490, 841), (2497, 861), (2498, 863), (2499, 865), (2885, 0)],
  [(2546, 831), (2565, 833), (2569, 835), (2573, 837), (2576, 839), (2594, 841), (2618, 861), (2619, 863), (2620, 865), (2903, 0)],
  [(2970, 827), (2972, 843), (2969, 0)],
  [(2972, 843), (2971, 0)],
  [(2951, 879), (2957, 845), (2958, 847), (2959, 849), (2960, 851), (2961, 853), (2964, 869), (2965, 871), (2966, 873), (2967, 875), (2968, 877), (2970, 827), (2972, 843), (2973, 823), (2974, 825), (2535, 829), (2554, 831), (2602, 841), (2902, 0)],
  [(2951, 879), (2957, 845), (2958, 847), (2959, 849), (2960, 851), (2961, 853), (2964, 869), (2965, 871), (2966, 873), (2967, 875), (2968, 877), (2970, 827), (2972, 843), (2973, 823), (2974, 825), (2536, 829), (2555, 831), (2603, 841), (2902, 0)],
  [(2951, 879), (2957, 845), (2958, 847), (2959, 849), (2960, 851), (2961, 853), (2964, 869), (2965, 871), (2966, 873), (2967, 875), (2968, 877), (2970, 827), (2972, 843), (2973, 823), (2974, 825), (2537, 829), (2556, 831), (2604, 841), (2902, 0)],
  [(2950, 1519), (53, 9), (87, 11), (106, 13), (125, 15), (143, 17), (159, 19), (176, 21), (196, 23), (216, 25), (236, 27), (256, 29), (276, 31), (280, 33), (284, 35), (298, 37), (343, 61), (349, 63), (355, 65), (357, 67), (359, 69), (2888, 0)],
  [(2950, 1519), (20, 9), (54, 11), (2895, 0)],
  [(2950, 1519), (21, 9), (55, 11), (2895, 0)],
  [(6, 5), (25, 9), (59, 11), (90, 13), (109, 15), (127, 17), (144, 19), (160, 21), (179, 39), (180, 41), (181, 43), (182, 45), (183, 47), (184, 49), (185, 51), (186, 53), (187, 55), (188, 57), (189, 59), (190, 61), (192, 71), (193, 73), (194, 75), (195, 77), (2896, 0)],
  [(2669, 1447), (2738, 1499), (2739, 1501), (2740, 1503), (2741, 1505), (2742, 1507), (2894, 0)],
  [(2670, 1447), (2754, 1499), (2755, 1501), (2756, 1503), (2757, 1505), (2758, 1507), (2894, 0)],
  [(2671, 1447), (2768, 1499), (2769, 1501), (2770, 1503), (2771, 1505), (2772, 1507), (2894, 0)],
  [(2950, 1519), (56, 17), (59, 23), (67, 39), (68, 41), (2907, 0)],
  [(2950, 1519), (24, 9), (58, 11), (89, 13), (108, 15), (126, 17), (160, 23), (169, 41), (2908, 0)],
  [(2950, 1519), (2981, 23), (2982, 1453), (2983, 1455), (2984, 1457), (2979, 13), (2980, 15), (2985, 11), (2895, 8), (2899, 16), (22, 0)],
  [(677, 245), (706, 251), (731, 253), (752, 255), (773, 257), (794, 259), (815, 261), (881, 271), (900, 273), (920, 275), (940, 277), (956, 279), (970, 281), (990, 299), (2900, 0)],
  [(678, 245), (707, 251), (732, 253), (753, 255), (774, 257), (795, 259), (816, 261), (882, 271), (901, 273), (921, 275), (941, 277), (957, 279), (971, 281), (995, 299), (2900, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(679, 245), (708, 251), (733, 253), (754, 255), (775, 257), (796, 259), (817, 261), (883, 271), (902, 273), (922, 275), (942, 277), (958, 279), (972, 281), (1000, 299), (2900, 0)],
  [(680, 245), (709, 251), (734, 253), (755, 255), (776, 257), (797, 259), (818, 261), (884, 271), (903, 273), (923, 275), (943, 277), (959, 279), (973, 281), (1005, 299), (2900, 0)],
  [(685, 245), (717, 251), (739, 253), (760, 255), (781, 257), (802, 259), (823, 261), (890, 271), (910, 273), (930, 275), (950, 277), (964, 279), (980, 281), (1018, 297), (1022, 299), (1026, 301), (1032, 303), (1038, 305), (2900, 0)],
  [(686, 245), (718, 251), (740, 253), (761, 255), (782, 257), (803, 259), (824, 261), (891, 271), (911, 273), (931, 275), (951, 277), (965, 279), (981, 281), (1019, 297), (1023, 299), (1027, 301), (1033, 303), (1039, 305), (2900, 0)],
  [(687, 245), (719, 251), (741, 253), (762, 255), (783, 257), (804, 259), (825, 261), (892, 271), (912, 273), (932, 275), (952, 277), (966, 279), (982, 281), (1020, 297), (1024, 299), (1028, 301), (1034, 303), (1040, 305), (2900, 0)],
  [(2950, 1519), (721, 251), (838, 263), (850, 265), (862, 267), (873, 269), (894, 271), (914, 273), (934, 275), (954, 277), (967, 279), (984, 281), (1030, 301), (1036, 303), (1042, 305), (1045, 307), (1046, 309), (2897, 0)],
  [(672, 245), (726, 253), (746, 255), (767, 257), (788, 259), (809, 261), (866, 279), (868, 297), (869, 299), (870, 301), (871, 303), (872, 305), (2900, 0)],
  [(669, 245), (694, 251), (723, 253), (743, 255), (764, 257), (785, 259), (806, 261), (831, 279), (833, 297), (834, 299), (835, 301), (836, 303), (837, 305), (2900, 0)],
  [(670, 245), (695, 251), (724, 253), (744, 255), (765, 257), (786, 259), (807, 261), (843, 279), (845, 297), (846, 299), (847, 301), (848, 303), (849, 305), (2900, 0)],
  [(671, 245), (696, 251), (725, 253), (745, 255), (766, 257), (787, 259), (808, 261), (855, 279), (857, 297), (858, 299), (859, 301), (860, 303), (861, 305), (2900, 0)],
  [(2950, 1519), (2995, 317), (2992, 309), (2993, 311), (2994, 313), (2996, 269), (2997, 263), (2998, 265), (2999, 267), (2904, 306), (684, 245), (738, 253), (759, 255), (780, 257), (801, 259), (822, 261), (963, 279), (989, 285), (994, 287), (999, 289), (1004, 291), (1009, 293), (1013, 295), (1017, 297), (1044, 315), (2880, 0)],
  [(2950, 1519), (2954, 559), (2955, 399), (1545, 481), (1577, 487), (1593, 491), (689, 253), (691, 257), (692, 259), (697, 269), (716, 307), (2935, 0)],
  [(2950, 1519), (2954, 559), (2955, 399), (689, 253), (691, 257), (692, 259), (697, 269), (716, 307), (3001, 497), (2881, 498), (1546, 481), (1578, 487), (1594, 491), (2935, 0)],
  [(2950, 1519), (2954, 559), (2955, 399), (2710, 1507), (2711, 1509), (1331, 421), (1341, 443), (1342, 445), (1547, 481), (1579, 487), (1595, 491), (1608, 497), (1659, 547), (1660, 549), (1094, 335), (1095, 337), (1116, 387), (1117, 389), (689, 253), (692, 259), (693, 261), (697, 269), (704, 283), (705, 285), (2924, 0)],
  [(2950, 1519), (3003, 1449), (2889, 1458), (2783, 1501), (2784, 1503), (2785, 1505), (2786, 1507), (2894, 0)],
  [(2693, 1449), (2984, 0)],
  [(694, 263), (695, 265), (696, 267), (3005, 1457), (3003, 1449), (3004, 1452), (2982, 0)],
  [(2691, 1449), (2982, 0)],
  [(2950, 1519), (2982, 1453), (2984, 1457), (2889, 1458), (2783, 1501), (2784, 1503), (2785, 1505), (2786, 1507), (2894, 0)],
  [(2950, 1519), (2955, 399), (2693, 1457), (2694, 1459), (2710, 1507), (2711, 1509), (1095, 337), (1096, 339), (1097, 341), (1103, 361), (1104, 363), (1105, 365), (1116, 387), (1117, 389), (689, 253), (690, 255), (691, 257), (692, 259), (693, 261), (694, 263), (695, 265), (696, 267), (697, 269), (704, 283), (705, 285), (2918, 420), (1397, 443), (1398, 445), (2923, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(2950, 1519), (2955, 399), (1095, 337), (1096, 339), (1097, 341), (1116, 387), (1117, 389), (689, 253), (690, 255), (694, 263), (695, 265), (696, 267), (697, 269), (704, 283), (705, 285), (3005, 1457), (3006, 415), (3008, 1448), (2694, 1459), (2710, 1507), (2711, 1509), (3009, 416), (1369, 443), (1370, 445), (2923, 0)],
  [(2950, 1519), (2955, 399), (1340, 415), (1368, 417), (1396, 421), (2710, 1507), (2711, 1509), (1103, 361), (1104, 363), (1105, 365), (1116, 387), (1117, 389), (689, 253), (690, 255), (691, 257), (692, 259), (693, 261), (694, 263), (695, 265), (696, 267), (697, 269), (2918, 0)],
  [(2950, 1519), (2955, 399), (2693, 1457), (2694, 1459), (2710, 1507), (2711, 1509), (1095, 337), (1096, 339), (1097, 341), (1116, 387), (1117, 389), (689, 253), (690, 255), (694, 263), (695, 265), (696, 267), (697, 269), (704, 283), (705, 285), (3011, 441), (3009, 416), (1369, 443), (1370, 445), (2923, 0)],
  [(1570, 483), (1643, 499), (1674, 503), (1689, 505), (1704, 507), (1719, 509), (1734, 511), (1765, 521), (1779, 523), (1793, 525), (1821, 541), (1828, 543), (1835, 545), (2881, 0)],
  [(2950, 1519), (2954, 559), (2955, 399), (3013, 547), (1094, 335), (1095, 337), (1116, 387), (1117, 389), (689, 253), (692, 259), (693, 261), (694, 263), (695, 265), (696, 267), (697, 269), (704, 283), (705, 285), (2924, 548), (1571, 483), (1644, 499), (1675, 503), (1690, 505), (1705, 507), (1720, 509), (1735, 511), (1766, 521), (1780, 523), (1794, 525), (1822, 541), (1829, 543), (1836, 545), (2881, 0)],
  [(1842, 565), (1859, 581), (1860, 599), (1861, 601), (1862, 623), (1863, 625), (1864, 627), (2930, 0)],
  [(1843, 565), (1866, 581), (1867, 599), (1868, 601), (1869, 623), (1870, 625), (1871, 627), (2930, 0)],
  [(3002, 588), (1848, 565), (1903, 581), (1949, 599), (1950, 601), (2930, 0)],
  [(3015, 569), (3016, 573), (1561, 483), (1609, 503), (1610, 505), (1611, 507), (1612, 509), (1613, 511), (1615, 521), (1616, 523), (1617, 525), (1625, 541), (1626, 543), (1627, 545), (1094, 335), (1097, 341), (1103, 361), (1104, 363), (1105, 365), (694, 263), (695, 265), (696, 267), (717, 309), (3017, 0)],
  [(1849, 565), (1904, 581), (1958, 599), (1959, 601), (1960, 605), (1961, 607), (1962, 609), (1963, 611), (1964, 613), (1965, 615), (1966, 617), (1970, 631), (1971, 633), (1972, 635), (1973, 637), (2926, 0)],
  [(2950, 1519), (2955, 399), (1262, 387), (1263, 389), (690, 255), (691, 257), (692, 259), (693, 261), (694, 263), (695, 265), (696, 267), (697, 269), (702, 279), (703, 281), (704, 283), (705, 285), (2710, 1507), (2711, 1509), (2914, 0)],
  [(1066, 323), (1138, 337), (1152, 339), (1182, 343), (1185, 345), (1188, 347), (1191, 349), (1194, 351), (1269, 381), (1270, 389), (2910, 0)],
  [(2950, 1519), (2955, 399), (3021, 363), (690, 255), (691, 257), (692, 259), (693, 261), (694, 263), (695, 265), (696, 267), (697, 269), (716, 307), (3007, 1453), (2909, 364), (1067, 323), (1139, 337), (1153, 339), (1183, 343), (1186, 345), (1189, 347), (1192, 349), (1195, 351), (1271, 381), (1272, 389), (2910, 0)],
  [(2950, 1519), (2955, 399), (1053, 321), (1084, 327), (1097, 333), (1167, 361), (1168, 363), (1169, 365), (690, 255), (691, 257), (692, 259), (693, 261), (694, 263), (695, 265), (696, 267), (697, 269), (716, 307), (3007, 1453), (2909, 0)],
  [(3008, 1460), (2796, 1501), (2797, 1503), (2798, 1505), (2799, 1507), (2894, 0)],
  [(2983, 1455), (3024, 0)],
  [(2950, 1519), (2955, 399), (690, 255), (691, 257), (692, 259), (693, 261), (694, 263), (695, 265), (696, 267), (697, 269), (716, 307), (717, 309), (3007, 1453), (3025, 1448), (3023, 341), (3020, 361), (3022, 334), (1124, 363), (1125, 365), (2909, 0)],
  [(1548, 481), (1580, 487), (1596, 491), (703, 281), (3014, 0)],
  [(1549, 481), (1581, 487), (1597, 491), (703, 281), (3014, 0)],
  [(1550, 481), (1582, 487), (1598, 491), (703, 281), (3014, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(1551, 481), (1583, 487), (1599, 491), (703, 281), (3014, 0)],
  [(1552, 481), (1584, 487), (1600, 491), (703, 281), (3014, 0)],
  [(1556, 481), (1589, 487), (1604, 491), (703, 281), (3014, 0)],
  [(1557, 481), (1590, 487), (1605, 491), (703, 281), (3014, 0)],
  [(1558, 481), (1591, 487), (1606, 491), (703, 281), (3014, 0)],
  [(1544, 481), (1559, 487), (1560, 491), (703, 281), (3014, 0)],
  [(1553, 481), (1586, 487), (1601, 491), (703, 281), (3014, 0)],
  [(1554, 481), (1587, 487), (1602, 491), (703, 281), (3014, 0)],
  [(3019, 591), (694, 263), (695, 265), (696, 267), (703, 281), (717, 309), (3005, 1457), (3025, 1448), (3026, 332), (3015, 569), (3016, 573), (3023, 341), (2692, 1455), (2695, 1461), (2710, 1507), (2711, 1509), (1094, 335), (1103, 361), (1104, 363), (1105, 365), (3011, 441), (3012, 414), (3010, 501), (1329, 417), (1331, 421), (1341, 443), (1342, 445), (1353, 467), (1354, 469), (3018, 497), (3027, 503), (3028, 505), (3029, 507), (3030, 509), (3031, 511), (3032, 541), (3033, 543), (3034, 545), (3035, 483), (3036, 521), (3037, 523), (3017, 524), (1555, 481), (1588, 487), (1603, 491), (3014, 0)],
  [(1850, 565), (1905, 581), (1946, 589), (1955, 591), (1974, 599), (1975, 601), (1976, 603), (1977, 605), (1978, 607), (1979, 609), (1980, 611), (1981, 613), (1982, 615), (1983, 617), (1984, 631), (1985, 633), (1986, 635), (1987, 637), (2925, 0)],
  [(1851, 565), (1906, 581), (1947, 589), (1956, 591), (1988, 599), (1989, 601), (1990, 603), (1991, 605), (1992, 607), (1993, 609), (1994, 611), (1995, 613), (1996, 615), (1997, 617), (1998, 631), (1999, 633), (2000, 635), (2001, 637), (2925, 0)],
  [(1852, 565), (1907, 581), (1948, 589), (1957, 591), (2002, 599), (2003, 601), (2004, 603), (2005, 605), (2006, 607), (2007, 609), (2008, 611), (2009, 613), (2010, 615), (2011, 617), (2012, 631), (2013, 633), (2014, 635), (2015, 637), (2925, 0)],
  [(1853, 565), (1908, 581), (1951, 589), (1967, 591), (2016, 599), (2021, 601), (2026, 603), (2031, 605), (2036, 607), (2040, 609), (2044, 611), (2048, 613), (2052, 615), (2056, 617), (2061, 631), (2062, 633), (2063, 635), (2064, 637), (2925, 0)],
  [(1854, 565), (1909, 581), (1952, 589), (1968, 591), (2017, 599), (2022, 601), (2027, 603), (2032, 605), (2037, 607), (2041, 609), (2045, 611), (2049, 613), (2053, 615), (2057, 617), (2066, 631), (2067, 633), (2068, 635), (2069, 637), (2925, 0)],
  [(1855, 565), (1910, 581), (1953, 589), (1969, 591), (2018, 599), (2023, 601), (2028, 603), (2033, 605), (2038, 607), (2042, 609), (2046, 611), (2050, 613), (2054, 615), (2058, 617), (2071, 631), (2072, 633), (2073, 635), (2074, 637), (2925, 0)],
  [(3019, 591), (3039, 593), (3040, 595), (3041, 597), (3042, 621), (3043, 623), (3044, 625), (3038, 626), (1856, 565), (1911, 581), (1954, 589), (2019, 599), (2024, 601), (2029, 603), (2034, 605), (2039, 607), (2043, 609), (2047, 611), (2051, 613), (2055, 615), (2059, 617), (2075, 631), (2076, 633), (2077, 635), (2078, 637), (2925, 0)],
  [(1555, 481), (1588, 487), (1603, 491), (703, 281), (3014, 0)],
  [(703, 281), (3027, 503), (3028, 505), (3029, 507), (3030, 509), (3031, 511), (3032, 541), (3033, 543), (3034, 545), (3035, 483), (3036, 521), (3037, 523), (3046, 525), (2881, 498), (1546, 481), (1578, 487), (1594, 491), (3014, 0)],
  [(2957, 845), (2964, 869), (2972, 843), (2544, 831), (2563, 833), (2567, 835), (2571, 837), (2575, 841), (2584, 861), (2585, 863), (2586, 865), (2587, 867), (376, 167), (393, 169), (414, 171), (438, 173), (458, 175), (482, 177), (495, 179), (506, 181), (515, 183), (523, 185), (531, 187), (538, 189), (620, 207), (624, 209), (628, 211), (632, 213), (636, 215), (640, 217), (643, 219), (663, 231), (664, 233), (665, 235), (666, 237), (667, 239), (2913, 0)],
  [(2957, 845), (2964, 869), (2972, 843), (2973, 823), (376, 167), (393, 169), (414, 171), (438, 173), (458, 175), (482, 177), (495, 179), (506, 181), (515, 183), (523, 185), (531, 187), (538, 189), (605, 201), (611, 203), (616, 205), (620, 207), (624, 209), (628, 211), (632, 213), (636, 215), (640, 217), (643, 219), (663, 231), (664, 233), (665, 235), (666, 237), (667, 239), (3048, 839), (2975, 861), (2976, 863), (2977, 865), (2886, 840), (2545, 831), (2564, 833), (2568, 835), (2572, 837), (2605, 867), (2917, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(2953, 719), (2134, 673), (2135, 675), (2136, 677), (2882, 0)],
  [(2953, 719), (2141, 673), (2142, 675), (2143, 677), (2882, 0)],
  [(2953, 719), (3050, 663), (3051, 665), (2939, 666), (2148, 673), (2149, 675), (2150, 677), (2882, 0)],
  [(2950, 1519), (2955, 399), (1330, 415), (1382, 441), (1383, 443), (1384, 445), (689, 253), (690, 255), (694, 263), (695, 265), (696, 267), (697, 269), (703, 281), (704, 283), (705, 285), (2923, 0)],
  [(1900, 581), (1913, 591), (1914, 593), (1915, 595), (1916, 597), (1917, 599), (1918, 601), (1922, 627), (1923, 629), (2930, 0)],
  [(1901, 581), (1924, 591), (1925, 593), (1926, 595), (1927, 597), (1928, 599), (1929, 601), (1933, 627), (1934, 629), (2930, 0)],
  [(1902, 581), (1935, 591), (1936, 593), (1937, 595), (1938, 597), (1939, 599), (1940, 601), (1944, 627), (1945, 629), (2930, 0)],
  [(1563, 483), (1618, 497), (1636, 499), (1652, 501), (1667, 503), (1682, 505), (1697, 507), (1712, 509), (1727, 511), (1744, 519), (1758, 521), (1772, 523), (1786, 525), (1800, 541), (1801, 543), (1802, 545), (2881, 0)],
  [(1564, 483), (1619, 497), (1637, 499), (1653, 501), (1668, 503), (1683, 505), (1698, 507), (1713, 509), (1728, 511), (1745, 519), (1759, 521), (1773, 523), (1787, 525), (1803, 541), (1804, 543), (1805, 545), (2881, 0)],
  [(1565, 483), (1620, 497), (1638, 499), (1654, 501), (1669, 503), (1684, 505), (1699, 507), (1714, 509), (1729, 511), (1746, 519), (1760, 521), (1774, 523), (1788, 525), (1806, 541), (1807, 543), (1808, 545), (2881, 0)],
  [(1566, 483), (1621, 497), (1639, 499), (1655, 501), (1670, 503), (1685, 505), (1700, 507), (1715, 509), (1730, 511), (1747, 519), (1761, 521), (1775, 523), (1789, 525), (1809, 541), (1810, 543), (1811, 545), (2881, 0)],
  [(1567, 483), (1622, 497), (1640, 499), (1656, 501), (1671, 503), (1686, 505), (1701, 507), (1716, 509), (1731, 511), (1748, 519), (1762, 521), (1776, 523), (1790, 525), (1812, 541), (1813, 543), (1814, 545), (2881, 0)],
  [(1568, 483), (1623, 497), (1641, 499), (1657, 501), (1672, 503), (1687, 505), (1702, 507), (1717, 509), (1732, 511), (1749, 519), (1763, 521), (1777, 523), (1791, 525), (1815, 541), (1816, 543), (1817, 545), (2881, 0)],
  [(1572, 483), (1630, 497), (1645, 499), (1661, 501), (1676, 503), (1691, 505), (1706, 507), (1721, 509), (1736, 511), (1753, 519), (1767, 521), (1781, 523), (1795, 525), (1823, 541), (1830, 543), (1837, 545), (2881, 0)],
  [(1573, 483), (1631, 497), (1646, 499), (1662, 501), (1677, 503), (1692, 505), (1707, 507), (1722, 509), (1737, 511), (1754, 519), (1768, 521), (1782, 523), (1796, 525), (1824, 541), (1831, 543), (1838, 545), (2881, 0)],
  [(1574, 483), (1632, 497), (1647, 499), (1663, 501), (1678, 503), (1693, 505), (1708, 507), (1723, 509), (1738, 511), (1755, 519), (1769, 521), (1783, 523), (1797, 525), (1825, 541), (1832, 543), (1839, 545), (2881, 0)],
  [(1575, 483), (1633, 497), (1648, 499), (1664, 501), (1679, 503), (1694, 505), (1709, 507), (1724, 509), (1739, 511), (1756, 519), (1770, 521), (1784, 523), (1798, 525), (1826, 541), (1833, 543), (1840, 545), (2881, 0)],
  [(1310, 405), (1332, 415), (1360, 417), (1374, 419), (1388, 421), (1406, 439), (1407, 441), (1408, 443), (1409, 445), (2922, 0)],
  [(1311, 405), (1333, 415), (1361, 417), (1375, 419), (1389, 421), (1417, 439), (1418, 441), (1419, 443), (1420, 445), (2922, 0)],
  [(1312, 405), (1334, 415), (1362, 417), (1376, 419), (1390, 421), (1428, 439), (1429, 441), (1430, 443), (1431, 445), (2922, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(1314, 405), (1336, 415), (1364, 417), (1378, 419), (1392, 421), (1402, 423), (1413, 425), (1424, 427), (1439, 439), (1440, 441), (1441, 443), (1442, 445), (1443, 447), (1444, 449), (1445, 451), (1446, 453), (1447, 455), (1448, 457), (1449, 469), (1450, 471), (1451, 473), (1452, 475), (1453, 477), (2919, 0)],
  [(1315, 405), (1337, 415), (1365, 417), (1379, 419), (1393, 421), (1403, 423), (1414, 425), (1425, 427), (1454, 439), (1455, 441), (1456, 443), (1457, 445), (1458, 447), (1459, 449), (1460, 451), (1461, 453), (1462, 455), (1463, 457), (1464, 469), (1465, 471), (1466, 473), (1467, 475), (1468, 477), (2919, 0)],
  [(1316, 405), (1338, 415), (1366, 417), (1380, 419), (1394, 421), (1404, 423), (1415, 425), (1426, 427), (1469, 439), (1470, 441), (1471, 443), (1472, 445), (1473, 447), (1474, 449), (1475, 451), (1476, 453), (1477, 455), (1478, 457), (1479, 469), (1480, 471), (1481, 473), (1482, 475), (1483, 477), (2919, 0)],
  [(1317, 405), (1339, 415), (1367, 417), (1381, 419), (1395, 421), (1405, 423), (1416, 425), (1427, 427), (1484, 439), (1485, 441), (1486, 443), (1487, 445), (1488, 447), (1489, 449), (1490, 451), (1491, 453), (1492, 455), (1493, 457), (1494, 469), (1495, 471), (1496, 473), (1497, 475), (1498, 477), (2919, 0)],
  [(1318, 405), (1350, 415), (1371, 417), (1385, 419), (1399, 421), (1410, 423), (1421, 425), (1432, 427), (1499, 439), (1502, 441), (1505, 443), (1508, 445), (1511, 447), (1514, 449), (1517, 451), (1520, 453), (1523, 455), (1526, 457), (1529, 469), (1530, 471), (1531, 473), (1532, 475), (1533, 477), (2919, 0)],
  [(1319, 405), (1351, 415), (1372, 417), (1386, 419), (1400, 421), (1411, 423), (1422, 425), (1433, 427), (1500, 439), (1503, 441), (1506, 443), (1509, 445), (1512, 447), (1515, 449), (1518, 451), (1521, 453), (1524, 455), (1527, 457), (1534, 469), (1535, 471), (1536, 473), (1537, 475), (1538, 477), (2919, 0)],
  [(1320, 405), (1352, 415), (1373, 417), (1387, 419), (1401, 421), (1412, 423), (1423, 425), (1434, 427), (1501, 439), (1504, 441), (1507, 443), (1510, 445), (1513, 447), (1516, 449), (1519, 451), (1522, 453), (1525, 455), (1528, 457), (1539, 469), (1540, 471), (1541, 473), (1542, 475), (1543, 477), (2919, 0)],
  [(3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3067, 0)],
  [(3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3068, 0)],
  [(3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3069, 0)],
  [(1064, 323), (1080, 333), (1081, 335), (1082, 337), (1083, 339), (1085, 343), (1086, 345), (1087, 347), (1088, 349), (1089, 351), (1091, 361), (1092, 381), (1093, 389), (2910, 0)],
  [(1069, 323), (1107, 333), (1127, 335), (1141, 337), (1155, 339), (1171, 341), (1197, 351), (1208, 353), (1219, 355), (1230, 357), (1242, 359), (1256, 361), (1275, 381), (1276, 383), (1277, 385), (2915, 0)],
  [(1070, 323), (1108, 333), (1128, 335), (1142, 337), (1156, 339), (1172, 341), (1198, 351), (1209, 353), (1220, 355), (1231, 357), (1243, 359), (1257, 361), (1278, 381), (1279, 383), (1280, 385), (2915, 0)],
  [(1071, 323), (1109, 333), (1129, 335), (1143, 337), (1157, 339), (1173, 341), (1199, 351), (1210, 353), (1221, 355), (1232, 357), (1244, 359), (1258, 361), (1281, 381), (1282, 383), (1283, 385), (2915, 0)],
  [(1072, 323), (1110, 333), (1130, 335), (1144, 337), (1158, 339), (1174, 341), (1200, 351), (1211, 353), (1222, 355), (1233, 357), (1245, 359), (1259, 361), (1284, 381), (1285, 383), (1286, 385), (2915, 0)],
  [(1073, 323), (1111, 333), (1131, 335), (1145, 337), (1159, 339), (1175, 341), (1201, 351), (1212, 353), (1223, 355), (1234, 357), (1246, 359), (1260, 361), (1287, 381), (1288, 383), (1289, 385), (2915, 0)],
  [(1074, 323), (1112, 333), (1132, 335), (1146, 337), (1160, 339), (1176, 341), (1202, 351), (1213, 353), (1224, 355), (1235, 357), (1247, 359), (1261, 361), (1290, 381), (1291, 383), (1292, 385), (2915, 0)],
  [(1075, 323), (1118, 333), (1133, 335), (1147, 337), (1161, 339), (1177, 341), (1203, 351), (1214, 353), (1225, 355), (1236, 357), (1250, 359), (1264, 361), (1293, 381), (1298, 383), (1303, 385), (2915, 0)],
  [(1076, 323), (1119, 333), (1134, 335), (1148, 337), (1162, 339), (1178, 341), (1204, 351), (1215, 353), (1226, 355), (1237, 357), (1251, 359), (1265, 361), (1294, 381), (1299, 383), (1304, 385), (2915, 0)],
  [(1077, 323), (1120, 333), (1135, 335), (1149, 337), (1163, 339), (1179, 341), (1205, 351), (1216, 353), (1227, 355), (1238, 357), (1252, 359), (1266, 361), (1295, 381), (1300, 383), (1305, 385), (2915, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(1078, 323), (1121, 333), (1136, 335), (1150, 337), (1164, 339), (1180, 341), (1206, 351), (1217, 353), (1228, 355), (1239, 357), (1253, 359), (1267, 361), (1296, 381), (1301, 383), (1306, 385), (2915, 0)],
  [(676, 245), (701, 251), (730, 253), (750, 255), (771, 257), (792, 259), (813, 261), (830, 263), (842, 265), (854, 267), (865, 269), (876, 271), (936, 279), (937, 281), (938, 283), (939, 285), (940, 287), (941, 289), (942, 291), (943, 293), (944, 295), (945, 297), (946, 299), (947, 301), (950, 309), (951, 311), (952, 313), (953, 315), (2898, 0)],
  [(673, 245), (698, 251), (727, 253), (747, 255), (768, 257), (789, 259), (810, 261), (827, 263), (839, 265), (851, 267), (877, 279), (878, 281), (879, 283), (880, 285), (881, 287), (882, 289), (883, 291), (884, 293), (885, 295), (886, 297), (890, 309), (891, 311), (892, 313), (893, 315), (2911, 0)],
  [(674, 245), (699, 251), (728, 253), (748, 255), (769, 257), (790, 259), (811, 261), (828, 263), (840, 265), (852, 267), (863, 269), (874, 271), (896, 279), (897, 281), (898, 283), (899, 285), (900, 287), (901, 289), (902, 291), (903, 293), (904, 295), (905, 297), (906, 299), (907, 301), (910, 309), (911, 311), (912, 313), (913, 315), (2898, 0)],
  [(675, 245), (700, 251), (729, 253), (749, 255), (770, 257), (791, 259), (812, 261), (829, 263), (841, 265), (853, 267), (864, 269), (875, 271), (916, 279), (917, 281), (918, 283), (919, 285), (920, 287), (921, 289), (922, 291), (923, 293), (924, 295), (925, 297), (926, 299), (927, 301), (930, 309), (931, 311), (932, 313), (933, 315), (2898, 0)],
  [(681, 245), (713, 251), (735, 253), (756, 255), (777, 257), (798, 259), (819, 261), (887, 271), (907, 273), (927, 275), (947, 277), (960, 279), (976, 281), (986, 285), (991, 287), (996, 289), (1001, 291), (1006, 293), (1010, 295), (1014, 297), (1026, 309), (1027, 311), (1028, 313), (1029, 315), (2880, 0)],
  [(682, 245), (714, 251), (736, 253), (757, 255), (778, 257), (799, 259), (820, 261), (888, 271), (908, 273), (928, 275), (948, 277), (961, 279), (977, 281), (987, 285), (992, 287), (997, 289), (1002, 291), (1007, 293), (1011, 295), (1015, 297), (1032, 309), (1033, 311), (1034, 313), (1035, 315), (2880, 0)],
  [(683, 245), (715, 251), (737, 253), (758, 255), (779, 257), (800, 259), (821, 261), (889, 271), (909, 273), (929, 275), (949, 277), (962, 279), (978, 281), (988, 285), (993, 287), (998, 289), (1003, 291), (1008, 293), (1012, 295), (1016, 297), (1038, 309), (1039, 311), (1040, 313), (1041, 315), (1042, 317), (2880, 0)],
  [(7, 5), (26, 9), (60, 11), (91, 13), (110, 15), (128, 17), (145, 19), (161, 21), (199, 39), (200, 41), (201, 43), (202, 45), (203, 47), (204, 49), (205, 51), (206, 53), (207, 55), (208, 57), (209, 59), (210, 61), (212, 71), (213, 73), (214, 75), (215, 77), (2896, 0)],
  [(8, 5), (27, 9), (61, 11), (92, 13), (111, 15), (129, 17), (146, 19), (162, 21), (219, 39), (220, 41), (221, 43), (222, 45), (223, 47), (224, 49), (225, 51), (226, 53), (227, 55), (228, 57), (229, 59), (230, 61), (232, 71), (233, 73), (234, 75), (235, 77), (2896, 0)],
  [(9, 5), (28, 9), (62, 11), (93, 13), (112, 15), (130, 17), (147, 19), (163, 21), (239, 39), (240, 41), (241, 43), (242, 45), (243, 47), (244, 49), (245, 51), (246, 53), (247, 55), (248, 57), (249, 59), (250, 61), (252, 71), (253, 73), (254, 75), (255, 77), (2896, 0)],
  [(10, 5), (29, 9), (63, 11), (94, 13), (113, 15), (131, 17), (148, 19), (164, 21), (259, 39), (260, 41), (261, 43), (262, 45), (263, 47), (264, 49), (265, 51), (266, 53), (267, 55), (268, 57), (269, 59), (270, 61), (272, 71), (273, 73), (274, 75), (275, 77), (2896, 0)],
  [(11, 5), (30, 9), (64, 11), (95, 13), (114, 15), (132, 17), (149, 19), (165, 21), (177, 23), (197, 25), (217, 27), (237, 29), (257, 31), (277, 39), (278, 41), (279, 77), (2901, 0)],
  [(12, 5), (31, 9), (65, 11), (96, 13), (115, 15), (133, 17), (150, 19), (166, 21), (178, 23), (198, 25), (218, 27), (238, 29), (258, 31), (281, 39), (282, 41), (283, 77), (2901, 0)],
  [(14, 5), (44, 9), (78, 11), (100, 13), (119, 15), (137, 17), (154, 19), (170, 21), (299, 39), (304, 41), (310, 43), (313, 45), (316, 47), (319, 49), (322, 51), (325, 53), (328, 55), (331, 57), (339, 71), (340, 73), (341, 75), (342, 77), (2906, 0)],
  [(15, 5), (45, 9), (79, 11), (101, 13), (120, 15), (138, 17), (155, 19), (171, 21), (300, 39), (305, 41), (311, 43), (314, 45), (317, 47), (320, 49), (323, 51), (326, 53), (329, 55), (332, 57), (334, 59), (336, 61), (345, 71), (346, 73), (347, 75), (348, 77), (2896, 0)],
  [(16, 5), (46, 9), (80, 11), (102, 13), (121, 15), (139, 17), (156, 19), (172, 21), (301, 39), (306, 41), (312, 43), (315, 45), (318, 47), (321, 49), (324, 51), (327, 53), (330, 55), (333, 57), (335, 59), (337, 61), (351, 71), (352, 73), (353, 75), (354, 77), (2896, 0)],
  [(18, 5), (48, 9), (82, 11), (104, 13), (123, 15), (141, 17), (158, 19), (174, 21), (191, 23), (211, 25), (231, 27), (251, 29), (271, 31), (303, 39), (308, 41), (338, 61), (344, 63), (350, 65), (358, 77), (2901, 0)],
  [(3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (1308, 405), (1324, 421), (1325, 439), (1326, 441), (1327, 443), (1328, 445), (2922, 0)],
  [(2950, 1519), (0, 9), (1, 11), (2, 13), (3, 15), (4, 17), (5, 21), (6, 23), (7, 25), (8, 27), (9, 29), (10, 31), (11, 33), (12, 35), (13, 37), (14, 61), (15, 63), (16, 65), (17, 67), (18, 69), (2888, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(2950, 1519), (52, 9), (86, 11), (105, 13), (124, 15), (142, 17), (175, 21), (195, 23), (215, 25), (235, 27), (255, 29), (275, 31), (279, 33), (283, 35), (297, 37), (342, 61), (348, 63), (354, 65), (356, 67), (358, 69), (2888, 0)],
  [(2950, 1519), (33, 9), (67, 11), (98, 13), (117, 15), (135, 17), (168, 21), (179, 23), (199, 25), (219, 27), (239, 29), (259, 31), (277, 33), (281, 35), (285, 37), (299, 61), (300, 63), (301, 65), (302, 67), (303, 69), (2888, 0)],
  [(2950, 1519), (34, 9), (68, 11), (99, 13), (118, 15), (136, 17), (169, 21), (180, 23), (200, 25), (220, 27), (240, 29), (260, 31), (278, 33), (282, 35), (286, 37), (304, 61), (305, 63), (306, 65), (307, 67), (308, 69), (2888, 0)],
  [(126, 21), (128, 25), (129, 27), (130, 29), (131, 31), (132, 33), (133, 35), (134, 37), (137, 61), (138, 63), (139, 65), (140, 67), (141, 69), (2667, 1449), (2668, 1451), (2987, 0)],
  [(2950, 1519), (20, 9), (54, 11), (90, 23), (91, 25), (92, 27), (93, 29), (94, 31), (95, 33), (96, 35), (97, 37), (100, 61), (101, 63), (102, 65), (103, 67), (104, 69), (3005, 1457), (3007, 1453), (2895, 0)],
  [(2950, 1519), (2667, 1449), (2668, 1451), (3107, 69), (2981, 23), (3098, 25), (3099, 27), (3100, 29), (3101, 31), (3104, 61), (3105, 63), (3106, 65), (2901, 10), (3102, 33), (3103, 35), (66, 37), (81, 67), (2907, 0)],
  [(2950, 1519), (21, 9), (55, 11), (109, 23), (110, 25), (111, 27), (112, 29), (113, 31), (114, 33), (115, 35), (116, 37), (119, 61), (120, 63), (121, 65), (122, 67), (123, 69), (3005, 1457), (3007, 1453), (2895, 0)],
  [(2950, 1519), (19, 11), (20, 13), (21, 15), (22, 17), (24, 21), (25, 23), (26, 25), (27, 27), (28, 29), (29, 31), (30, 33), (31, 35), (32, 37), (44, 61), (45, 63), (46, 65), (47, 67), (48, 69), (2667, 1449), (2899, 0)],
  [(2669, 1453), (2670, 1455), (2978, 79), (3109, 5), (3110, 77), (3111, 39), (3112, 41), (3113, 17), (3117, 9), (3114, 13), (3116, 15), (3115, 0)],
  [(2950, 1519), (2667, 1449), (2671, 1457), (2672, 1459), (2673, 1461), (2978, 79), (3112, 41), (3118, 20), (3107, 69), (58, 11), (89, 13), (108, 15), (160, 23), (161, 25), (162, 27), (163, 29), (164, 31), (165, 33), (166, 35), (167, 37), (170, 61), (171, 63), (172, 65), (173, 67), (2905, 0)],
  [(2950, 1519), (2667, 1449), (2671, 1457), (2672, 1459), (2673, 1461), (2978, 79), (3119, 18), (3107, 69), (57, 11), (88, 13), (107, 15), (144, 23), (145, 25), (146, 27), (147, 29), (148, 31), (149, 33), (150, 35), (151, 37), (153, 41), (154, 61), (155, 63), (156, 65), (157, 67), (2905, 0)],
  [(2672, 1447), (2694, 1449), (2717, 1451), (3025, 0)],
  [(2950, 1519), (23, 9), (57, 11), (88, 13), (107, 15), (144, 23), (145, 25), (146, 27), (147, 29), (148, 31), (149, 33), (150, 35), (151, 37), (152, 39), (153, 41), (154, 61), (155, 63), (156, 65), (157, 67), (158, 69), (3005, 1457), (3007, 1453), (3121, 1459), (2905, 1448), (2932, 1454), (2692, 0)],
  [(2673, 1447), (2695, 1449), (2718, 1451), (3025, 0)],
  [(3025, 1450), (2725, 1501), (2726, 1503), (2727, 1505), (2728, 1507), (2894, 0)],
  [(2950, 1519), (2955, 399), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (1058, 321), (1098, 333), (1123, 335), (1166, 341), (1195, 365), (3005, 1457), (3007, 1453), (3120, 1447), (3121, 1459), (3123, 1461), (3124, 1448), (2690, 1451), (2692, 1455), (2995, 317), (2992, 309), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3022, 251), (3000, 280), (751, 255), (772, 257), (793, 259), (814, 261), (832, 263), (844, 265), (856, 267), (867, 269), (979, 307), (2909, 0)],
  [(2950, 1519), (2955, 399), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3005, 1457), (3007, 1453), (3120, 1447), (3121, 1459), (3123, 1461), (3124, 1448), (2690, 1451), (2692, 1455), (2995, 317), (2992, 309), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3026, 251), (3000, 280), (751, 255), (772, 257), (793, 259), (814, 261), (832, 263), (844, 265), (856, 267), (867, 269), (979, 307), (2909, 0)],
  [(3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3080, 327), (3125, 351), (3126, 320), (1048, 323), (1050, 335), (1051, 337), (1052, 339), (1054, 343), (1055, 345), (1056, 347), (1057, 349), (1062, 381), (1063, 389), (2910, 0)],
  [(3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3127, 364), (1067, 323), (1125, 335), (1139, 337), (1153, 339), (1183, 343), (1186, 345), (1189, 347), (1192, 349), (1195, 351), (1271, 381), (1272, 389), (2910, 0)],
  [(2956, 319), (703, 251), (832, 263), (844, 265), (856, 267), (867, 269), (878, 271), (897, 273), (917, 275), (937, 277), (969, 285), (970, 287), (971, 289), (972, 291), (973, 293), (974, 295), (975, 297), (980, 309), (981, 311), (982, 313), (983, 315), (2912, 0)]
]

def hintsAtPart9 : Array (List (ℕ × ℕ)) := #[
  [(3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3077, 423), (3078, 425), (3079, 427), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (1049, 321), (3005, 1457), (3007, 1453), (3120, 1447), (3121, 1459), (3123, 1461), (3124, 1448), (2690, 1451), (2692, 1455), (2707, 1501), (2708, 1503), (2709, 1505), (2710, 1507), (2995, 317), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3129, 281), (3000, 250), (3012, 0)],
  [(3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3005, 1457), (3007, 1453), (3120, 1447), (3121, 1459), (3123, 1461), (3080, 327), (3124, 1448), (3130, 333), (2690, 1451), (2692, 1455), (2707, 1501), (2708, 1503), (2709, 1505), (2710, 1507), (2995, 317), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3129, 281), (3000, 250), (3026, 320), (1060, 361), (1061, 363), (3128, 0)],
  [(3131, 340), (1053, 321), (1084, 327), (1097, 333), (1167, 361), (1168, 363), (1169, 365), (3126, 0)],
  [(2950, 1519), (2955, 399), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3005, 1457), (3007, 1453), (3120, 1447), (3121, 1459), (3123, 1461), (3132, 358), (3124, 1448), (1059, 321), (1090, 327), (1102, 333), (1248, 387), (1249, 389), (2690, 1451), (2692, 1455), (2707, 1501), (2708, 1503), (2709, 1505), (2710, 1507), (2711, 1509), (2995, 317), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3129, 281), (2997, 263), (2998, 265), (2999, 267), (3000, 250), (690, 255), (691, 257), (692, 259), (693, 261), (697, 269), (702, 279), (704, 283), (705, 285), (2914, 0)],
  [(3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (1068, 323), (1106, 333), (1126, 335), (1140, 337), (1154, 339), (1170, 341), (1184, 343), (1187, 345), (1190, 347), (1193, 349), (1196, 351), (1241, 359), (1255, 361), (1273, 381), (1274, 389), (2910, 0)],
  [(3134, 367), (3133, 408), (1322, 417), (3108, 0)],
  [(3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3005, 1457), (3007, 1453), (3120, 1447), (3121, 1459), (3123, 1461), (3124, 1448), (2690, 1451), (2692, 1455), (2707, 1501), (2708, 1503), (2709, 1505), (2710, 1507), (2995, 317), (2992, 309), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3129, 281), (3000, 250), (3023, 341), (3080, 327), (3026, 320), (1060, 361), (1061, 363), (3128, 0)],
  [(1569, 483), (1624, 497), (1642, 499), (1658, 501), (1673, 503), (1688, 505), (1703, 507), (1718, 509), (1733, 511), (1750, 519), (1764, 521), (1778, 523), (1792, 525), (1818, 541), (1819, 543), (1820, 545), (2881, 0)],
  [(2957, 845), (2970, 827), (2972, 843), (2973, 823), (2974, 825), (2524, 829), (2563, 839), (2564, 841), (2884, 0)],
  [(2957, 845), (2970, 827), (2972, 843), (2973, 823), (2974, 825), (2525, 829), (2567, 839), (2568, 841), (2884, 0)],
  [(2957, 845), (2970, 827), (2972, 843), (2973, 823), (2974, 825), (3049, 227), (2916, 836), (2526, 829), (2571, 839), (2572, 841), (2884, 0)],
  [(3138, 833), (3139, 835), (466, 177), (489, 179), (499, 181), (509, 183), (517, 185), (525, 187), (532, 189), (554, 203), (555, 205), (556, 207), (557, 209), (558, 211), (559, 213), (560, 215), (561, 217), (563, 229), (564, 231), (565, 233), (566, 235), (567, 237), (3140, 0)],
  [(2584, 839), (2975, 0)],
  [(3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3080, 0)],
  [(3142, 861), (3138, 0)],
  [(3142, 861), (3139, 0)],
  [(2951, 879), (2957, 845), (2958, 847), (2959, 849), (2960, 851), (2961, 853), (2962, 855), (2963, 857), (2964, 869), (2965, 871), (2966, 873), (2967, 875), (2968, 877), (2970, 827), (2973, 823), (2974, 825), (3049, 227), (548, 191), (580, 195), (596, 197), (646, 221), (652, 223), (658, 225), (2887, 0)],
  [(2951, 879), (2957, 845), (2958, 847), (2959, 849), (2960, 851), (2961, 853), (2962, 855), (2963, 857), (2964, 869), (2965, 871), (2966, 873), (2967, 875), (2968, 877), (2970, 827), (2973, 823), (2974, 825), (3049, 227), (549, 191), (581, 195), (597, 197), (647, 221), (653, 223), (659, 225), (2887, 0)],
  [(2951, 879), (2957, 845), (2958, 847), (2959, 849), (2960, 851), (2961, 853), (2962, 855), (2963, 857), (2964, 869), (2965, 871), (2966, 873), (2967, 875), (2968, 877), (2970, 827), (2973, 823), (2974, 825), (3049, 227), (550, 191), (582, 195), (598, 197), (648, 221), (654, 223), (660, 225), (2887, 0)],
  [(2951, 879), (2957, 845), (2958, 847), (2959, 849), (2960, 851), (2961, 853), (2962, 855), (2963, 857), (2964, 869), (2965, 871), (2966, 873), (2967, 875), (2968, 877), (2970, 827), (2973, 823), (2974, 825), (3049, 227), (551, 191), (583, 195), (599, 197), (649, 221), (655, 223), (661, 225), (2887, 0)]
]

def hintsAtPart10 : Array (List (ℕ × ℕ)) := #[
  [(3049, 227), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (1562, 483), (1614, 497), (1635, 499), (1651, 501), (1666, 503), (1681, 505), (1696, 507), (1711, 509), (1726, 511), (1741, 521), (1742, 523), (1743, 525), (1752, 549), (383, 169), (500, 195), (501, 197), (502, 219), (503, 221), (504, 223), (505, 225), (2929, 0)],
  [(3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3077, 423), (3078, 425), (3079, 427), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3137, 539), (3005, 1457), (3007, 1453), (3120, 1447), (3121, 1459), (3123, 1461), (3135, 414), (3136, 332), (3124, 1448), (1321, 409), (1049, 321), (1080, 327), (2690, 1451), (2692, 1455), (2707, 1501), (2708, 1503), (2709, 1505), (2710, 1507), (2995, 317), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3129, 281), (3045, 251), (3000, 0)],
  [(3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3077, 423), (3078, 425), (3079, 427), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3005, 1457), (3007, 1453), (3120, 1447), (3121, 1459), (3123, 1461), (3136, 332), (3151, 418), (3124, 1448), (1049, 321), (1080, 327), (1095, 337), (1096, 339), (1097, 341), (1116, 387), (1117, 389), (1323, 409), (2690, 1451), (2692, 1455), (2707, 1501), (2708, 1503), (2709, 1505), (2710, 1507), (2711, 1509), (2995, 317), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3129, 281), (3053, 251), (3000, 0)],
  [(3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (1313, 405), (1335, 415), (1363, 417), (1377, 419), (1391, 421), (1435, 439), (1436, 441), (1437, 443), (1438, 445), (2922, 0)],
  [(2950, 1519), (2955, 399), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (1059, 321), (1090, 327), (1102, 333), (1248, 387), (1249, 389), (2914, 0)],
  [(1845, 565), (1919, 621), (1920, 623), (1921, 625), (3054, 0)],
  [(1846, 565), (1930, 621), (1931, 623), (1932, 625), (3055, 0)],
  [(1847, 565), (1941, 621), (1942, 623), (1943, 625), (3056, 0)],
  [(3153, 429), (3152, 628), (1857, 565), (1912, 581), (2020, 599), (2025, 601), (2030, 603), (2035, 605), (2060, 621), (2065, 623), (2070, 625), (2079, 637), (2080, 639), (2927, 0)],
  [(2950, 1519), (2955, 399), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3155, 583), (3156, 585), (3157, 587), (3005, 1457), (3007, 1453), (3120, 1447), (3121, 1459), (3123, 1461), (3158, 358), (3124, 1448), (1059, 321), (1090, 327), (1102, 333), (1248, 387), (1249, 389), (2690, 1451), (2692, 1455), (2707, 1501), (2708, 1503), (2709, 1505), (2710, 1507), (2711, 1509), (2995, 317), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3129, 281), (2997, 263), (2998, 265), (2999, 267), (3000, 250), (690, 255), (691, 257), (692, 259), (693, 261), (697, 269), (702, 279), (704, 283), (705, 285), (2914, 0)],
  [(2956, 319), (3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3077, 423), (3078, 425), (3079, 427), (3153, 429), (3052, 642), (3143, 327), (2992, 309), (2993, 311), (2994, 313), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (2081, 641), (2084, 647), (2085, 651), (2086, 655), (2098, 703), (2099, 705), (2100, 707), (2936, 0)],
  [(2279, 725), (2294, 759), (2295, 761), (2296, 783), (2297, 785), (2298, 787), (2299, 789), (2940, 0)],
  [(2280, 725), (2300, 759), (2301, 761), (2302, 783), (2303, 785), (2304, 787), (2305, 789), (2940, 0)],
  [(2281, 725), (2306, 759), (2307, 761), (2308, 783), (2309, 785), (2310, 787), (2311, 789), (2940, 0)],
  [(2282, 725), (2316, 759), (2317, 761), (2319, 783), (2320, 785), (2321, 787), (2322, 789), (2940, 0)],
  [(2283, 725), (2327, 759), (2328, 761), (2330, 783), (2331, 785), (2332, 787), (2333, 789), (2940, 0)],
  [(2284, 725), (2338, 759), (2339, 761), (2341, 783), (2342, 785), (2343, 787), (2344, 789), (2940, 0)],
  [(2950, 1519), (2953, 719), (2954, 559), (2955, 399), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3077, 423), (3078, 425), (3079, 427), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3137, 539), (3153, 429), (2937, 748), (2285, 725), (2345, 759), (2346, 761), (2347, 787), (2348, 789), (2940, 0)],
  [(3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3077, 423), (3078, 425), (3079, 427), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3137, 539), (3153, 429), (3161, 729), (3162, 733), (3163, 737), (3164, 743), (3165, 745), (3166, 747), (2082, 641), (2107, 647), (2111, 651), (2113, 655), (2125, 699), (2126, 707), (3005, 1457), (3007, 1453), (3120, 1447), (3121, 1459), (3123, 1461), (3159, 578), (3135, 414), (3124, 1448), (1858, 569), (1865, 573), (1872, 581), (1873, 583), (1874, 585), (1875, 587), (1876, 589), (1877, 591), (1878, 593), (1879, 595), (1880, 597), (1890, 621), (1891, 623), (1892, 625), (1321, 409), (1329, 417), (1331, 421), (1340, 441), (1341, 443), (1342, 445), (2690, 1451), (2692, 1455), (2707, 1501), (2708, 1503), (2709, 1505), (2710, 1507), (2711, 1509), (2995, 317), (2992, 309), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3129, 281), (2997, 263), (2998, 265), (2999, 267), (3000, 250), (689, 253), (690, 255), (691, 257), (692, 259), (693, 261), (697, 269), (702, 279), (704, 283), (705, 285), (3154, 359), (3023, 341), (3136, 332), (3080, 327), (1049, 321), (1094, 335), (1096, 339), (1103, 361), (1104, 363), (1105, 365), (1116, 387), (1117, 389), (3003, 501), (3047, 496), (1545, 481), (1577, 487), (1593, 491), (1607, 499), (1615, 521), (1616, 523), (1617, 525), (1628, 547), (1629, 549), (3167, 0)],
  [(2286, 725), (2312, 743), (2323, 745), (2334, 747), (2349, 759), (2350, 761), (2351, 765), (2352, 767), (2353, 769), (2354, 771), (2355, 773), (2356, 775), (2357, 777), (2358, 789), (2359, 791), (2360, 793), (2361, 795), (2362, 797), (2938, 0)]
]

def hintsAtPart11 : Array (List (ℕ × ℕ)) := #[
  [(2287, 725), (2313, 743), (2324, 745), (2335, 747), (2364, 759), (2365, 761), (2366, 765), (2367, 767), (2368, 769), (2369, 771), (2370, 773), (2371, 775), (2372, 777), (2373, 789), (2374, 791), (2375, 793), (2376, 795), (2377, 797), (2938, 0)],
  [(2288, 725), (2314, 743), (2325, 745), (2336, 747), (2379, 759), (2380, 761), (2381, 765), (2382, 767), (2383, 769), (2384, 771), (2385, 773), (2386, 775), (2387, 777), (2388, 789), (2389, 791), (2390, 793), (2391, 795), (2392, 797), (2938, 0)],
  [(2289, 725), (2315, 743), (2326, 745), (2337, 747), (2394, 759), (2395, 761), (2396, 765), (2397, 767), (2398, 769), (2399, 771), (2400, 773), (2401, 775), (2402, 777), (2403, 789), (2404, 791), (2405, 793), (2406, 795), (2407, 797), (2938, 0)],
  [(2290, 725), (2318, 743), (2329, 745), (2340, 747), (2409, 759), (2413, 761), (2417, 765), (2418, 767), (2419, 769), (2422, 771), (2425, 773), (2428, 775), (2431, 777), (2436, 789), (2437, 791), (2438, 793), (2439, 795), (2440, 797), (2938, 0)],
  [(2952, 799), (3169, 751), (3170, 753), (3171, 755), (3172, 757), (3173, 781), (2291, 725), (2410, 759), (2414, 761), (2420, 769), (2423, 771), (2426, 773), (2429, 775), (2432, 777), (2434, 779), (2442, 789), (2443, 791), (2444, 793), (2445, 795), (2446, 797), (2883, 0)],
  [(2952, 799), (3169, 751), (3170, 753), (3171, 755), (3172, 757), (3173, 781), (2292, 725), (2411, 759), (2415, 761), (2421, 769), (2424, 771), (2427, 773), (2430, 775), (2433, 777), (2435, 779), (2448, 789), (2449, 791), (2450, 793), (2451, 795), (2452, 797), (2883, 0)],
  [(3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3077, 423), (3078, 425), (3079, 427), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3137, 539), (3153, 429), (3169, 751), (3170, 753), (3171, 755), (3172, 757), (3173, 781), (3174, 783), (3175, 785), (3005, 1457), (3007, 1453), (3120, 1447), (3121, 1459), (3123, 1461), (3159, 578), (3124, 1448), (1858, 569), (1865, 573), (1873, 583), (1874, 585), (1875, 587), (1876, 589), (1877, 591), (1878, 593), (1879, 595), (1880, 597), (1882, 605), (1883, 607), (1884, 609), (1885, 611), (1886, 613), (1887, 615), (1888, 617), (1889, 619), (1890, 621), (1894, 629), (1895, 631), (1896, 633), (1897, 635), (1898, 637), (1899, 639), (2690, 1451), (2692, 1455), (2707, 1501), (2708, 1503), (2709, 1505), (2710, 1507), (2711, 1509), (2995, 317), (2992, 309), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3129, 281), (2997, 263), (2998, 265), (2999, 267), (3000, 250), (689, 253), (690, 255), (691, 257), (692, 259), (693, 261), (697, 269), (702, 279), (704, 283), (705, 285), (706, 287), (707, 289), (708, 291), (709, 293), (710, 295), (711, 297), (712, 299), (720, 315), (3154, 359), (3023, 341), (3136, 332), (3080, 327), (1049, 321), (1094, 335), (1095, 337), (1096, 339), (1103, 361), (1104, 363), (1114, 383), (1115, 385), (1116, 387), (1117, 389), (3053, 419), (3011, 441), (3012, 414), (3168, 661), (3010, 501), (1329, 417), (1331, 421), (1341, 443), (1342, 445), (1343, 447), (1344, 449), (1345, 451), (1346, 453), (1347, 455), (1348, 457), (1349, 459), (1354, 469), (1355, 471), (1356, 473), (1357, 475), (1358, 477), (1359, 479), (3047, 496), (1545, 481), (1577, 487), (1593, 491), (1607, 499), (1615, 521), (1616, 523), (1626, 543), (1627, 545), (1628, 547), (3160, 670), (2087, 643), (2133, 663), (2140, 665), (2147, 667), (2939, 0)],
  [(3049, 227), (2088, 643), (2115, 661), (2137, 663), (2144, 665), (2151, 667), (446, 175), (461, 177), (497, 189), (498, 191), (500, 195), (501, 197), (502, 219), (503, 221), (504, 223), (505, 225), (2943, 0)],
  [(3049, 227), (2089, 643), (2116, 661), (2138, 663), (2145, 665), (2152, 667), (446, 175), (461, 177), (497, 189), (498, 191), (500, 195), (501, 197), (502, 219), (503, 221), (504, 223), (505, 225), (2943, 0)],
  [(3097, 305), (3005, 1457), (3007, 1453), (3120, 1447), (3121, 1459), (3123, 1461), (3177, 679), (3178, 681), (3124, 1448), (2692, 1455), (2707, 1501), (2708, 1503), (2709, 1505), (2710, 1507), (2995, 317), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3129, 281), (2997, 263), (2998, 265), (2999, 267), (3000, 250), (668, 245), (690, 255), (691, 257), (692, 259), (693, 261), (697, 269), (705, 285), (706, 287), (707, 289), (708, 291), (709, 293), (710, 295), (711, 297), (712, 299), (720, 315), (3150, 519), (3176, 682), (2090, 643), (2117, 661), (2158, 671), (3052, 0)],
  [(2091, 643), (2118, 661), (2159, 671), (2171, 673), (2183, 675), (2195, 677), (2209, 679), (2225, 681), (2243, 701), (2244, 703), (2245, 705), (2941, 0)],
  [(2092, 643), (2119, 661), (2160, 671), (2172, 673), (2184, 675), (2196, 677), (2210, 679), (2226, 681), (2246, 701), (2247, 703), (2248, 705), (2941, 0)],
  [(2093, 643), (2120, 661), (2161, 671), (2173, 673), (2185, 675), (2197, 677), (2211, 679), (2227, 681), (2249, 701), (2250, 703), (2251, 705), (2941, 0)],
  [(2094, 643), (2121, 661), (2162, 671), (2174, 673), (2186, 675), (2198, 677), (2212, 679), (2228, 681), (2252, 701), (2253, 703), (2254, 705), (2941, 0)],
  [(2095, 643), (2122, 661), (2163, 671), (2175, 673), (2187, 675), (2199, 677), (2213, 679), (2229, 681), (2255, 701), (2256, 703), (2257, 705), (2941, 0)],
  [(2096, 643), (2123, 661), (2164, 671), (2176, 673), (2188, 675), (2200, 677), (2214, 679), (2230, 681), (2258, 701), (2259, 703), (2260, 705), (2941, 0)],
  [(2097, 643), (2124, 661), (2165, 671), (2177, 673), (2189, 675), (2201, 677), (2215, 679), (2231, 681), (2261, 701), (2262, 703), (2263, 705), (2941, 0)],
  [(2101, 643), (2127, 661), (2166, 671), (2178, 673), (2190, 675), (2202, 677), (2218, 679), (2237, 681), (2264, 701), (2269, 703), (2274, 705), (2941, 0)],
  [(2102, 643), (2128, 661), (2167, 671), (2179, 673), (2191, 675), (2203, 677), (2219, 679), (2238, 681), (2265, 701), (2270, 703), (2275, 705), (2941, 0)],
  [(2103, 643), (2129, 661), (2168, 671), (2180, 673), (2192, 675), (2204, 677), (2220, 679), (2239, 681), (2266, 701), (2271, 703), (2276, 705), (2941, 0)]
]

def hintsAtPart12 : Array (List (ℕ × ℕ)) := #[
  [(3180, 685), (3181, 687), (3182, 689), (3183, 691), (3184, 693), (3185, 695), (3186, 697), (3187, 709), (3188, 711), (3189, 713), (3179, 714), (2104, 643), (2130, 661), (2139, 663), (2146, 665), (2153, 667), (2221, 679), (2240, 681), (2939, 0)],
  [(2105, 643), (2131, 661), (2169, 671), (2181, 673), (2193, 675), (2205, 677), (2222, 679), (2241, 681), (2267, 701), (2272, 703), (2277, 705), (2941, 0)],
  [(1321, 415), (1322, 417), (1323, 419), (3108, 0)],
  [(3191, 717), (3192, 409), (3190, 1496), (2683, 1447), (2705, 1449), (2859, 1501), (2860, 1503), (2861, 1505), (2862, 1507), (2894, 0)],
  [(2684, 1447), (2706, 1449), (2866, 1507), (2867, 1509), (2891, 0)],
  [(2950, 1519), (3005, 1457), (3007, 1453), (3194, 1499), (3193, 1516), (2688, 1447), (2715, 1449), (2731, 1451), (2761, 1455), (2789, 1459), (2802, 1461), (2865, 1497), (2892, 0)],
  [(2950, 1519), (2675, 1447), (2697, 1449), (2720, 1451), (2733, 1453), (2749, 1455), (2763, 1457), (2778, 1459), (2791, 1461), (2813, 1497), (2814, 1499), (2892, 0)],
  [(2950, 1519), (3195, 1478), (2674, 1447), (2696, 1449), (2719, 1451), (2732, 1453), (2748, 1455), (2762, 1457), (2777, 1459), (2790, 1461), (2806, 1497), (2807, 1499), (2892, 0)],
  [(3196, 1481), (3197, 0)],
  [(2950, 1519), (2676, 1447), (2698, 1449), (2721, 1451), (2734, 1453), (2750, 1455), (2764, 1457), (2779, 1459), (2792, 1461), (2822, 1497), (2823, 1499), (2827, 1517), (2890, 0)],
  [(2950, 1519), (3198, 1484), (2677, 1447), (2699, 1449), (2722, 1451), (2735, 1453), (2751, 1455), (2765, 1457), (2780, 1459), (2793, 1461), (2829, 1497), (2830, 1499), (2833, 1517), (2890, 0)],
  [(3199, 1483), (3200, 0)],
  [(2950, 1519), (2678, 1447), (2700, 1449), (2723, 1451), (2736, 1453), (2752, 1455), (2766, 1457), (2781, 1459), (2794, 1461), (2817, 1483), (2834, 1497), (2835, 1499), (2838, 1517), (2893, 0)],
  [(2950, 1519), (3201, 1488), (2679, 1447), (2701, 1449), (2724, 1451), (2737, 1453), (2753, 1455), (2767, 1457), (2782, 1459), (2795, 1461), (2818, 1483), (2839, 1497), (2840, 1499), (2843, 1517), (2893, 0)],
  [(3202, 1487), (3203, 0)],
  [(2680, 1447), (2702, 1449), (2803, 1479), (2810, 1481), (2819, 1483), (2844, 1499), (2845, 1501), (2846, 1503), (2847, 1505), (2848, 1507), (2894, 0)],
  [(2681, 1447), (2703, 1449), (2804, 1479), (2811, 1481), (2820, 1483), (2849, 1499), (2850, 1501), (2851, 1503), (2852, 1505), (2853, 1507), (2894, 0)],
  [(2682, 1447), (2704, 1449), (2805, 1479), (2812, 1481), (2821, 1483), (2854, 1499), (2855, 1501), (2856, 1503), (2857, 1505), (2858, 1507), (2894, 0)],
  [(2685, 1447), (2712, 1449), (2808, 1479), (2815, 1481), (2824, 1483), (2868, 1499), (2872, 1501), (2874, 1503), (2876, 1505), (2878, 1507), (2894, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (2686, 1447), (2713, 1449), (2729, 1451), (2743, 1453), (2759, 1455), (2773, 1457), (2787, 1459), (2800, 1461), (2825, 1483), (2831, 1485), (2836, 1487), (2841, 1489), (2863, 1497), (2869, 1499), (2892, 0)]
]

def hintsAtPart13 : Array (List (ℕ × ℕ)) := #[
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (2687, 1447), (2714, 1449), (2730, 1451), (2744, 1453), (2760, 1455), (2774, 1457), (2788, 1459), (2801, 1461), (2826, 1483), (2832, 1485), (2837, 1487), (2842, 1489), (2864, 1497), (2870, 1499), (2892, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3202, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (2762, 1479), (2763, 1481), (2764, 1483), (2765, 1485), (2984, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (2732, 1479), (2733, 1481), (2734, 1483), (2735, 1485), (2982, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (2673, 1447), (2695, 1449), (2718, 1451), (2747, 1455), (2790, 1479), (2791, 1481), (2792, 1483), (2793, 1485), (3024, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (2748, 1479), (2749, 1481), (2750, 1483), (2751, 1485), (2983, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (2672, 1447), (2694, 1449), (2717, 1451), (2746, 1455), (2776, 1461), (2777, 1479), (2778, 1481), (2779, 1483), (2780, 1485), (3008, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3212, 1457), (3213, 1453), (3214, 1461), (3215, 1455), (3216, 1459), (3199, 1483), (2890, 1450), (2719, 1479), (2720, 1481), (2722, 1485), (3124, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3217, 1496), (3199, 1483), (2806, 1479), (2813, 1481), (2859, 1501), (2860, 1503), (2861, 1505), (2862, 1507), (2894, 0)],
  [(3180, 685), (3181, 687), (3182, 689), (3183, 691), (3184, 693), (3185, 695), (3186, 697), (3187, 709), (3188, 711), (3189, 713), (3191, 717), (3052, 670), (2133, 663), (2140, 665), (2147, 667), (2939, 0)],
  [(3142, 861), (3144, 833), (3145, 835), (450, 175), (467, 177), (490, 179), (510, 183), (518, 185), (526, 187), (571, 205), (572, 207), (573, 209), (574, 211), (575, 213), (576, 215), (577, 217), (579, 229), (580, 231), (581, 233), (582, 235), (583, 237), (3140, 0)],
  [(2585, 839), (2976, 0)],
  [(2586, 839), (2977, 0)],
  [(3142, 861), (3221, 863), (3222, 865), (455, 175), (479, 177), (492, 179), (512, 183), (520, 185), (528, 187), (613, 205), (617, 207), (621, 209), (625, 211), (629, 213), (633, 215), (637, 217), (645, 229), (646, 231), (647, 233), (648, 235), (649, 237), (3138, 833), (3139, 835), (3140, 0)],
  [(3180, 685), (3181, 687), (3182, 689), (3183, 691), (3184, 693), (3185, 695), (3186, 697), (3187, 709), (3188, 711), (3189, 713), (3191, 717), (3192, 409), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (2696, 1479), (2697, 1481), (2698, 1483), (2699, 1485), (2705, 1497), (3176, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3224, 1449), (3199, 1483), (3218, 1446), (2674, 1479), (2675, 1481), (2677, 1485), (2683, 1497), (3120, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (2807, 1479), (2814, 1481), (2823, 1483), (2830, 1485), (3194, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3226, 1499), (3199, 1483), (3225, 1516), (2688, 1447), (2715, 1449), (2731, 1451), (2745, 1453), (2761, 1455), (2775, 1457), (2789, 1459), (2802, 1461), (2833, 1485), (2865, 1497), (2892, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (2679, 1447), (2701, 1449), (2724, 1451), (2737, 1453), (2753, 1455), (2767, 1457), (2782, 1459), (2795, 1461), (2818, 1483), (2839, 1497), (2840, 1499), (2843, 1517), (2893, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3199, 0)]
]

def hintsAtPart14 : Array (List (ℕ × ℕ)) := #[
  [(3228, 1489), (3226, 0)],
  [(3228, 1489), (3227, 682), (2090, 643), (2117, 661), (3219, 0)],
  [(2950, 1519), (2954, 559), (2955, 399), (2956, 319), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3077, 423), (3078, 425), (3079, 427), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3137, 539), (3153, 429), (3192, 409), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (1551, 481), (1583, 487), (1599, 491), (1711, 519), (1719, 547), (2992, 309), (2993, 311), (2994, 313), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3196, 1481), (3218, 1448), (2988, 287), (2989, 289), (2990, 291), (2991, 293), (2690, 1451), (2691, 1453), (2692, 1455), (2693, 1457), (2694, 1459), (2695, 1461), (2696, 1479), (2705, 1497), (2707, 1501), (2708, 1503), (2709, 1505), (2710, 1507), (2711, 1509), (2912, 250), (3129, 281), (689, 253), (702, 279), (704, 283), (3154, 359), (3023, 341), (3136, 332), (3080, 327), (1049, 321), (1094, 335), (1095, 337), (1096, 339), (1116, 387), (1117, 389), (3053, 419), (3011, 441), (3012, 414), (1331, 421), (1341, 443), (1342, 445), (2924, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3232, 1446), (3196, 1481), (2674, 1479), (2683, 1497), (3120, 0)],
  [(3228, 1489), (3230, 1499), (3233, 1484), (2677, 1447), (2699, 1449), (3218, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (2688, 1447), (2715, 1449), (2731, 1451), (2745, 1453), (2761, 1455), (2775, 1457), (2789, 1459), (2802, 1461), (2833, 1485), (2865, 1497), (2892, 0)],
  [(2950, 1519), (2954, 559), (2955, 399), (2956, 319), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3077, 423), (3078, 425), (3079, 427), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3137, 539), (3153, 429), (3192, 409), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (1552, 481), (1584, 487), (1600, 491), (1726, 519), (1734, 547), (2992, 309), (2993, 311), (2994, 313), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3196, 1481), (3218, 1448), (2988, 287), (2989, 289), (2990, 291), (2991, 293), (2690, 1451), (2691, 1453), (2692, 1455), (2693, 1457), (2694, 1459), (2695, 1461), (2696, 1479), (2705, 1497), (2707, 1501), (2708, 1503), (2709, 1505), (2710, 1507), (2711, 1509), (2912, 250), (3129, 281), (689, 253), (702, 279), (704, 283), (3154, 359), (3023, 341), (3136, 332), (3080, 327), (1049, 321), (1094, 335), (1095, 337), (1096, 339), (1116, 387), (1117, 389), (3053, 419), (3011, 441), (3012, 414), (1331, 421), (1341, 443), (1342, 445), (2924, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3236, 1446), (3196, 1481), (2674, 1479), (2683, 1497), (3120, 0)],
  [(3228, 1489), (3230, 1499), (3235, 1517), (2677, 1447), (2699, 1449), (3218, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3238, 1485), (3196, 0)],
  [(2950, 1519), (2954, 559), (2955, 399), (2956, 319), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3077, 423), (3078, 425), (3079, 427), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3137, 539), (3153, 429), (3192, 409), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (1548, 481), (1580, 487), (1596, 491), (1666, 519), (1674, 547), (2992, 309), (2993, 311), (2994, 313), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3218, 1448), (2988, 287), (2989, 289), (2990, 291), (2991, 293), (2690, 1451), (2691, 1453), (2692, 1455), (2693, 1457), (2694, 1459), (2695, 1461), (2696, 1479), (2705, 1497), (2707, 1501), (2708, 1503), (2709, 1505), (2710, 1507), (2711, 1509), (2912, 250), (3129, 281), (689, 253), (702, 279), (704, 283), (3154, 359), (3023, 341), (3136, 332), (3080, 327), (1049, 321), (1094, 335), (1095, 337), (1096, 339), (1116, 387), (1117, 389), (3053, 419), (3011, 441), (3012, 414), (1331, 421), (1341, 443), (1342, 445), (2924, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (2674, 1479), (2683, 1497), (3120, 0)],
  [(3228, 1489), (3230, 1499), (3235, 1517), (3241, 1447), (3218, 0)],
  [(3242, 1448), (2690, 0)],
  [(3242, 1448), (2691, 0)],
  [(3242, 1448), (2692, 0)],
  [(3242, 1448), (2693, 0)],
  [(3242, 1448), (2694, 0)],
  [(3242, 1448), (2695, 0)],
  [(3242, 1448), (2696, 0)]
]

def hintsAtPart15 : Array (List (ℕ × ℕ)) := #[
  [(3242, 1448), (2705, 0)],
  [(3242, 1448), (2707, 0)],
  [(3242, 1448), (2708, 0)],
  [(3242, 1448), (2709, 0)],
  [(3242, 1448), (2710, 0)],
  [(3242, 1448), (2711, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3249, 1479), (3250, 1497), (2978, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3248, 1461), (3249, 1479), (3250, 1497), (3122, 0)],
  [(3256, 79), (3107, 0)],
  [(3258, 69), (2981, 0)],
  [(3258, 69), (3098, 0)],
  [(3258, 69), (3099, 0)],
  [(3258, 69), (3100, 0)],
  [(3258, 69), (3101, 0)],
  [(3258, 69), (3104, 0)],
  [(3258, 69), (3105, 0)],
  [(3258, 69), (3106, 0)],
  [(3256, 79), (3258, 69), (3264, 61), (3265, 63), (3266, 65), (3102, 0)],
  [(3256, 79), (3258, 69), (3264, 61), (3265, 63), (3266, 65), (3103, 0)],
  [(3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3077, 423), (3078, 425), (3079, 427), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3137, 539), (3153, 429), (3192, 409), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3241, 1447), (3243, 1451), (3244, 1453), (3245, 1455), (3246, 1457), (3247, 1459), (3248, 1461), (3249, 1479), (3250, 1497), (3251, 1501), (3252, 1503), (3253, 1505), (3254, 1507), (3255, 1509), (1549, 481), (1581, 487), (1597, 491), (1650, 501), (1681, 519), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3132, 414), (3136, 332), (3129, 281), (1331, 421), (1341, 443), (1342, 445), (1049, 321), (3000, 250), (3014, 0)]
]

def hintsAtPart16 : Array (List (ℕ × ℕ)) := #[
  [(3049, 227), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3077, 423), (3078, 425), (3079, 427), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3137, 539), (3153, 429), (3192, 409), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3241, 1447), (3242, 1448), (3243, 1451), (3244, 1453), (3245, 1455), (3246, 1457), (3247, 1459), (3248, 1461), (3249, 1479), (3250, 1497), (3251, 1501), (3252, 1503), (3253, 1505), (3254, 1507), (3255, 1509), (2992, 309), (2993, 311), (2994, 313), (3091, 277), (3092, 271), (3093, 273), (3094, 275), (3095, 301), (3096, 303), (3234, 509), (3237, 511), (3240, 503), (3129, 281), (2988, 287), (2989, 289), (2990, 291), (2991, 293), (3000, 250), (689, 253), (702, 279), (704, 283), (3154, 359), (3023, 341), (3136, 332), (3080, 327), (1049, 321), (1095, 337), (1096, 339), (1116, 387), (1117, 389), (3053, 419), (3011, 441), (3012, 414), (3269, 505), (1331, 421), (1341, 443), (1342, 445), (3047, 518), (1562, 483), (1592, 489), (1696, 507), (1751, 541), (2928, 0)],
  [(2957, 845), (2972, 843), (2973, 823), (3142, 861), (3221, 863), (3222, 865), (2544, 839), (2545, 841), (2886, 0)],
  [(3142, 861), (3221, 863), (3222, 865), (3271, 831), (3138, 0)],
  [(3142, 861), (3221, 863), (3222, 865), (3271, 831), (3139, 0)],
  [(2964, 869), (3142, 861), (3221, 863), (3222, 865), (3271, 831), (3272, 833), (3273, 835), (2465, 817), (2571, 837), (2587, 867), (1844, 565), (1877, 591), (1878, 593), (1879, 595), (1880, 597), (1890, 621), (1891, 623), (1892, 625), (1893, 627), (1894, 629), (2944, 0)],
  [(2957, 845), (2970, 827), (2972, 843), (2973, 823), (2974, 825), (3142, 861), (3221, 863), (3222, 865), (3271, 831), (2462, 829), (2463, 839), (2464, 841), (2884, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3241, 1447), (3244, 1453), (3245, 1455), (3246, 1457), (3247, 1459), (3248, 1461), (3249, 1479), (3250, 1497), (2995, 0)],
  [(3229, 1483), (3230, 1499), (3239, 1481), (3241, 1447), (3244, 1453), (3245, 1455), (3246, 1457), (3247, 1459), (3248, 1461), (3249, 1479), (3251, 1501), (3252, 1503), (3253, 1505), (3254, 1507), (3276, 317), (3129, 0)],
  [(3276, 317), (2992, 0)],
  [(3276, 317), (2993, 0)],
  [(3276, 317), (2994, 0)],
  [(3276, 317), (3091, 0)],
  [(3276, 317), (3092, 0)],
  [(3276, 317), (3093, 0)],
  [(3276, 317), (3094, 0)],
  [(3276, 317), (3095, 0)],
  [(3276, 317), (3096, 0)],
  [(3097, 305), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3241, 1447), (3244, 1453), (3245, 1455), (3246, 1457), (3247, 1459), (3248, 1461), (3249, 1479), (3250, 1497), (3277, 281), (3281, 277), (3282, 271), (3283, 273), (3284, 275), (3285, 301), (3286, 303), (3000, 0)],
  [(3287, 250), (694, 0)],
  [(3287, 250), (695, 0)]
]

def hintsAtPart17 : Array (List (ℕ × ℕ)) := #[
  [(3287, 250), (696, 0)],
  [(3287, 250), (668, 0)],
  [(3287, 250), (689, 0)],
  [(3287, 250), (690, 0)],
  [(3287, 250), (691, 0)],
  [(3287, 250), (692, 0)],
  [(3287, 250), (693, 0)],
  [(3287, 250), (697, 0)],
  [(3287, 250), (702, 0)],
  [(3287, 250), (704, 0)],
  [(3287, 250), (705, 0)],
  [(3287, 250), (706, 0)],
  [(3287, 250), (707, 0)],
  [(3287, 250), (708, 0)],
  [(3287, 250), (709, 0)],
  [(3287, 250), (710, 0)],
  [(3287, 250), (711, 0)],
  [(3287, 250), (712, 0)],
  [(3287, 250), (720, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3230, 1499), (3235, 1517), (3241, 1447), (3243, 1451), (3244, 1453), (3250, 1497), (3254, 1507), (3255, 1509), (3277, 281), (3281, 277), (3282, 271), (3283, 273), (3284, 275), (3285, 301), (3286, 303), (3288, 263), (3289, 265), (3290, 267), (3293, 255), (3294, 257), (3295, 259), (3296, 261), (3297, 269), (3298, 279), (3299, 283), (3300, 285), (3154, 0)]
]

def hintsAtPart18 : Array (List (ℕ × ℕ)) := #[
  [(3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3241, 1447), (3243, 1451), (3249, 1479), (3250, 1497), (3278, 309), (3281, 277), (3282, 271), (3283, 273), (3284, 275), (3285, 301), (3286, 303), (3287, 250), (3309, 359), (3023, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3249, 1479), (3250, 1497), (3309, 359), (3136, 0)],
  [(3311, 332), (1080, 0)],
  [(3311, 332), (1049, 0)],
  [(3311, 332), (1065, 0)],
  [(3311, 332), (1094, 0)],
  [(3311, 332), (1095, 0)],
  [(3311, 332), (1096, 0)],
  [(3311, 332), (1098, 0)],
  [(3311, 332), (1099, 0)],
  [(3311, 332), (1100, 0)],
  [(3311, 332), (1101, 0)],
  [(3311, 332), (1103, 0)],
  [(3311, 332), (1104, 0)],
  [(3311, 332), (1113, 0)],
  [(3311, 332), (1114, 0)],
  [(3311, 332), (1115, 0)],
  [(3311, 332), (1116, 0)],
  [(3311, 332), (1117, 0)],
  [(3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3077, 423), (3078, 425), (3079, 427), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3153, 429), (3192, 409), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3230, 1499), (3235, 1517), (3241, 1447), (3243, 1451), (3246, 1457), (3247, 1459), (3248, 1461), (3249, 1479), (3250, 1497), (3254, 1507), (3255, 1509), (3281, 277), (3282, 271), (3283, 273), (3284, 275), (3285, 301), (3286, 303), (3287, 250), (3309, 359), (3310, 341), (3312, 327), (3313, 321), (3316, 337), (3317, 339), (3327, 387), (3328, 389), (3053, 0)]
]

def hintsAtPart19 : Array (List (ℕ × ℕ)) := #[
  [(3134, 367), (3153, 429), (3192, 409), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3249, 1479), (3250, 1497), (3329, 419), (3133, 0)],
  [(3330, 414), (1340, 0)],
  [(3330, 414), (1309, 0)],
  [(3330, 414), (1329, 0)],
  [(3330, 414), (1331, 0)],
  [(3330, 414), (1341, 0)],
  [(3330, 414), (1342, 0)],
  [(3330, 414), (1343, 0)],
  [(3330, 414), (1344, 0)],
  [(3330, 414), (1345, 0)],
  [(3330, 414), (1346, 0)],
  [(3330, 414), (1347, 0)],
  [(3330, 414), (1348, 0)],
  [(3330, 414), (1349, 0)],
  [(3330, 414), (1353, 0)],
  [(3330, 414), (1354, 0)],
  [(3330, 414), (1355, 0)],
  [(3330, 414), (1356, 0)],
  [(3330, 414), (1357, 0)],
  [(3330, 414), (1358, 0)]
]

def hintsAtPart20 : Array (List (ℕ × ℕ)) := #[
  [(3330, 414), (1359, 0)],
  [(2951, 879), (2954, 559), (2957, 845), (2958, 847), (2959, 849), (2960, 851), (2961, 853), (2962, 855), (2963, 857), (2964, 869), (2965, 871), (2966, 873), (2967, 875), (2968, 877), (2970, 827), (2973, 823), (2974, 825), (3049, 227), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3275, 815), (444, 177), (445, 179), (448, 191), (451, 197), (456, 223), (457, 225), (1561, 483), (1609, 503), (1610, 505), (1611, 507), (1617, 525), (1629, 549), (2933, 0)],
  [(3142, 861), (3221, 863), (3222, 865), (3271, 831), (3272, 833), (3273, 835), (508, 183), (516, 185), (524, 187), (540, 205), (541, 207), (542, 209), (543, 211), (544, 213), (545, 215), (546, 217), (547, 229), (3140, 0)],
  [(3142, 861), (3221, 863), (3222, 865), (3271, 831), (3272, 833), (3273, 835), (511, 183), (519, 185), (527, 187), (587, 205), (588, 207), (589, 209), (590, 211), (591, 213), (592, 215), (593, 217), (595, 229), (3140, 0)],
  [(3142, 861), (3221, 863), (3222, 865), (3271, 831), (3272, 833), (3273, 835), (513, 183), (521, 185), (529, 187), (614, 205), (618, 207), (622, 209), (626, 211), (630, 213), (634, 215), (638, 217), (651, 229), (3140, 0)],
  [(2951, 879), (2957, 845), (2958, 847), (2959, 849), (2960, 851), (2961, 853), (2962, 855), (2963, 857), (2964, 869), (2965, 871), (2966, 873), (2967, 875), (2968, 877), (2970, 827), (2973, 823), (2974, 825), (3049, 227), (3142, 861), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3221, 863), (3222, 865), (3271, 831), (3272, 833), (3273, 835), (3204, 181), (3146, 231), (3147, 233), (3148, 235), (3149, 237), (3220, 195), (3223, 221), (3352, 191), (3353, 197), (3354, 223), (2887, 224), (514, 183), (522, 185), (530, 187), (615, 205), (619, 207), (623, 209), (627, 211), (631, 213), (635, 215), (639, 217), (657, 229), (3140, 0)],
  [(3049, 227), (3180, 685), (3181, 687), (3182, 689), (3183, 691), (3184, 693), (3185, 695), (3186, 697), (3187, 709), (3188, 711), (3189, 713), (3191, 717), (3231, 678), (2088, 643), (2115, 661), (2137, 663), (2144, 665), (2151, 667), (2154, 669), (2156, 671), (2208, 683), (2946, 0)],
  [(3049, 227), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3077, 423), (3078, 425), (3079, 427), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3137, 539), (3153, 429), (3180, 685), (3181, 687), (3182, 689), (3183, 691), (3184, 693), (3185, 695), (3186, 697), (3187, 709), (3188, 711), (3189, 713), (3191, 717), (3192, 409), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3221, 863), (3222, 865), (3228, 1489), (3230, 1499), (3235, 1517), (3241, 1447), (3242, 1448), (3243, 1451), (3245, 1455), (3246, 1457), (3249, 1479), (3250, 1497), (3254, 1507), (3255, 1509), (3271, 831), (3277, 281), (3281, 277), (3282, 271), (3283, 273), (3284, 275), (3285, 301), (3286, 303), (3287, 250), (3288, 263), (3289, 265), (3290, 267), (3309, 359), (3311, 332), (3312, 327), (3313, 321), (3329, 419), (3330, 414), (3331, 441), (3334, 421), (3335, 443), (3336, 445), (3204, 181), (3003, 501), (3220, 195), (3223, 221), (3047, 496), (3351, 175), (3355, 178), (488, 191), (491, 197), (493, 223), (494, 225), (3356, 680), (2089, 643), (2116, 661), (2138, 663), (2145, 665), (2152, 667), (2943, 0)],
  [(3180, 685), (3181, 687), (3182, 689), (3183, 691), (3184, 693), (3185, 695), (3186, 697), (3187, 709), (3188, 711), (3189, 713), (3191, 717), (2104, 643), (2130, 661), (2139, 663), (2146, 665), (2153, 667), (2221, 679), (2240, 681), (2939, 0)],
  [(3049, 227), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3358, 715), (3355, 178), (3357, 518), (490, 195), (491, 197), (492, 221), (493, 223), (494, 225), (1562, 483), (1614, 497), (1635, 499), (1651, 501), (1666, 503), (1681, 505), (1696, 507), (1711, 509), (1726, 511), (1741, 521), (1742, 523), (1743, 525), (1752, 549), (2929, 0)],
  [(3049, 227), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3137, 539), (3276, 317), (3278, 309), (3279, 311), (3280, 313), (3282, 271), (3285, 301), (3288, 263), (3289, 265), (3290, 267), (3291, 245), (3293, 255), (3294, 257), (3295, 259), (3296, 261), (3297, 269), (3300, 285), (3301, 287), (3302, 289), (3303, 291), (3304, 293), (3305, 295), (3306, 297), (3307, 299), (3308, 315), (1562, 483), (1592, 489), (1614, 497), (1635, 499), (1651, 501), (1666, 503), (1681, 505), (1696, 507), (1711, 509), (1726, 511), (1743, 525), (1751, 541), (1752, 549), (468, 197), (480, 223), (481, 225), (2928, 0)],
  [(2957, 845), (2964, 869), (2972, 843), (2973, 823), (3142, 861), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3221, 863), (3222, 865), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3249, 1479), (3250, 1497), (3271, 831), (3272, 833), (3273, 835), (3359, 176), (3204, 181), (460, 179), (462, 183), (463, 185), (464, 187), (467, 195), (471, 205), (472, 207), (473, 209), (474, 211), (475, 213), (476, 215), (477, 217), (483, 231), (484, 233), (485, 235), (486, 237), (3360, 519), (3159, 578), (1844, 565), (1877, 591), (1878, 593), (1879, 595), (1880, 597), (1890, 621), (1891, 623), (1892, 625), (1893, 627), (1894, 629), (3274, 839), (2886, 840), (2466, 817), (2572, 837), (2605, 867), (2944, 0)],
  [(3049, 227), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3358, 715), (3361, 174), (3204, 181), (444, 177), (450, 195), (451, 197), (455, 221), (456, 223), (457, 225), (3357, 518), (3351, 497), (1562, 483), (1635, 499), (1651, 501), (1666, 503), (1681, 505), (1696, 507), (1711, 509), (1726, 511), (1741, 521), (1742, 523), (1743, 525), (1752, 549), (2929, 0)],
  [(3049, 227), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (1562, 483), (1614, 497), (1635, 499), (1651, 501), (1666, 503), (1681, 505), (1696, 507), (1711, 509), (1726, 511), (1741, 521), (1742, 523), (1743, 525), (1752, 549), (2929, 0)],
  [(3049, 227), (3180, 685), (3181, 687), (3182, 689), (3183, 691), (3184, 693), (3185, 695), (3186, 697), (3187, 709), (3188, 711), (3189, 713), (3191, 717), (3358, 715), (3362, 188), (447, 175), (465, 177), (533, 195), (534, 197), (535, 221), (536, 223), (537, 225), (3363, 519), (3356, 680), (2089, 643), (2116, 661), (2138, 663), (2145, 665), (2152, 667), (2155, 669), (2157, 671), (2232, 699), (2233, 701), (2947, 0)],
  [(3049, 227), (3180, 685), (3181, 687), (3182, 689), (3183, 691), (3184, 693), (3185, 695), (3186, 697), (3187, 709), (3188, 711), (3189, 713), (3191, 717), (3358, 715), (2089, 643), (2116, 661), (2138, 663), (2145, 665), (2152, 667), (2155, 669), (2157, 671), (2232, 699), (2233, 701), (3364, 218), (454, 175), (478, 177), (578, 195), (594, 197), (641, 223), (642, 225), (2947, 0)],
  [(3049, 227), (3180, 685), (3181, 687), (3182, 689), (3183, 691), (3184, 693), (3185, 695), (3186, 697), (3187, 709), (3188, 711), (3189, 713), (3191, 717), (3358, 715), (2088, 643), (2115, 661), (2137, 663), (2144, 665), (2151, 667), (2154, 669), (2156, 671), (2216, 699), (2217, 701), (372, 167), (389, 169), (413, 171), (437, 173), (454, 175), (478, 177), (562, 193), (578, 195), (594, 197), (601, 201), (607, 203), (641, 223), (642, 225), (2947, 0)],
  [(3276, 317), (3288, 263), (3289, 265), (3290, 267), (3291, 245), (3293, 255), (3294, 257), (3295, 259), (3296, 261), (3297, 269), (3300, 285), (3305, 295), (3306, 297), (3307, 299), (3308, 315), (3358, 715), (3364, 218), (3365, 681), (578, 195), (594, 197), (641, 223), (642, 225), (3366, 679), (3231, 518), (1614, 497), (1635, 499), (1651, 501), (1743, 525), (1752, 549), (3270, 0)],
  [(2956, 319), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3077, 423), (3078, 425), (3079, 427), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3137, 539), (3153, 429), (3192, 409), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3241, 1447), (3242, 1448), (3243, 1451), (3245, 1455), (3246, 1457), (3247, 1459), (3248, 1461), (3249, 1479), (3250, 1497), (3252, 1503), (3253, 1505), (3254, 1507), (3255, 1509), (3276, 317), (3277, 281), (3278, 309), (3279, 311), (3280, 313), (3281, 277), (3282, 271), (3283, 273), (3284, 275), (3285, 301), (3286, 303), (3287, 250), (3288, 263), (3289, 265), (3290, 267), (3292, 253), (3294, 257), (3297, 269), (3300, 285), (3301, 287), (3302, 289), (3303, 291), (3304, 293), (3305, 295), (3306, 297), (3307, 299), (3308, 315), (3309, 359), (3310, 341), (3311, 332), (3312, 327), (3313, 321), (3315, 335), (3317, 339), (3323, 363), (3325, 383), (3326, 385), (3327, 387), (3329, 419), (3330, 414), (3331, 441), (3333, 417), (3334, 421), (3335, 443), (3336, 445), (3337, 447), (3338, 449), (3339, 451), (3340, 453), (3341, 455), (3342, 457), (3343, 459), (3345, 469), (3346, 471), (3347, 473), (3348, 475), (3349, 477), (3350, 479), (3358, 715), (3367, 202), (453, 175), (470, 177), (570, 195), (586, 197), (607, 219), (608, 221), (609, 223), (610, 225), (3363, 519), (3003, 501), (3159, 578), (3356, 680), (3047, 496), (1858, 569), (1865, 573), (1873, 583), (1874, 585), (1875, 587), (1876, 589), (1877, 591), (1878, 593), (1879, 595), (1880, 597), (1881, 601), (1882, 605), (1883, 607), (1884, 609), (1885, 611), (1886, 613), (1887, 615), (1888, 617), (1889, 619), (1890, 621), (1894, 629), (1895, 631), (1896, 633), (1897, 635), (1898, 637), (1899, 639), (2083, 641), (2109, 647), (2112, 651), (2114, 655), (2116, 661), (2207, 679), (2224, 683), (2234, 703), (2235, 705), (2236, 707), (1545, 481), (1577, 487), (1593, 491), (1607, 499), (1616, 523), (1626, 543), (1627, 545), (1628, 547), (2945, 0)],
  [(3142, 861), (3221, 863), (3222, 865), (3271, 831), (3368, 192), (449, 175), (562, 219), (3141, 0)]
]

def hintsAtPart21 : Array (List (ℕ × ℕ)) := #[
  [(2956, 319), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3077, 423), (3078, 425), (3079, 427), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3137, 539), (3153, 429), (3192, 409), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3241, 1447), (3242, 1448), (3243, 1451), (3245, 1455), (3246, 1457), (3247, 1459), (3248, 1461), (3249, 1479), (3250, 1497), (3252, 1503), (3253, 1505), (3254, 1507), (3255, 1509), (3276, 317), (3277, 281), (3278, 309), (3279, 311), (3280, 313), (3281, 277), (3282, 271), (3283, 273), (3284, 275), (3285, 301), (3286, 303), (3287, 250), (3288, 263), (3289, 265), (3290, 267), (3292, 253), (3294, 257), (3297, 269), (3300, 285), (3301, 287), (3302, 289), (3303, 291), (3304, 293), (3305, 295), (3306, 297), (3307, 299), (3308, 315), (3309, 359), (3310, 341), (3311, 332), (3312, 327), (3313, 321), (3315, 335), (3317, 339), (3323, 363), (3325, 383), (3326, 385), (3327, 387), (3329, 419), (3330, 414), (3331, 441), (3333, 417), (3334, 421), (3335, 443), (3336, 445), (3337, 447), (3338, 449), (3339, 451), (3340, 453), (3341, 455), (3342, 457), (3343, 459), (3345, 469), (3346, 471), (3347, 473), (3348, 475), (3349, 477), (3350, 479), (3358, 715), (3369, 200), (452, 175), (469, 177), (553, 193), (569, 195), (585, 197), (601, 219), (602, 221), (603, 223), (604, 225), (3363, 519), (3003, 501), (3159, 578), (3356, 680), (3047, 496), (1858, 569), (1865, 573), (1873, 583), (1874, 585), (1875, 587), (1876, 589), (1877, 591), (1878, 593), (1879, 595), (1880, 597), (1881, 601), (1882, 605), (1883, 607), (1884, 609), (1885, 611), (1886, 613), (1887, 615), (1888, 617), (1889, 619), (1890, 621), (1894, 629), (1895, 631), (1896, 633), (1897, 635), (1898, 637), (1899, 639), (2083, 641), (2109, 647), (2112, 651), (2114, 655), (2116, 661), (2207, 679), (2224, 683), (2234, 703), (2235, 705), (2236, 707), (1545, 481), (1577, 487), (1593, 491), (1607, 499), (1616, 523), (1626, 543), (1627, 545), (1628, 547), (2945, 0)],
  [(2956, 319), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3077, 423), (3078, 425), (3079, 427), (3081, 369), (3082, 371), (3083, 373), (3084, 375), (3085, 377), (3086, 379), (3087, 391), (3088, 393), (3089, 395), (3090, 397), (3097, 305), (3134, 367), (3137, 539), (3153, 429), (3192, 409), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3241, 1447), (3242, 1448), (3243, 1451), (3245, 1455), (3246, 1457), (3247, 1459), (3248, 1461), (3249, 1479), (3250, 1497), (3252, 1503), (3253, 1505), (3254, 1507), (3255, 1509), (3276, 317), (3277, 281), (3278, 309), (3279, 311), (3280, 313), (3281, 277), (3282, 271), (3283, 273), (3284, 275), (3285, 301), (3286, 303), (3287, 250), (3288, 263), (3289, 265), (3290, 267), (3292, 253), (3294, 257), (3297, 269), (3300, 285), (3301, 287), (3302, 289), (3303, 291), (3304, 293), (3305, 295), (3306, 297), (3307, 299), (3308, 315), (3309, 359), (3310, 341), (3311, 332), (3312, 327), (3313, 321), (3315, 335), (3317, 339), (3323, 363), (3325, 383), (3326, 385), (3327, 387), (3329, 419), (3330, 414), (3331, 441), (3333, 417), (3334, 421), (3335, 443), (3336, 445), (3337, 447), (3338, 449), (3339, 451), (3340, 453), (3341, 455), (3342, 457), (3343, 459), (3345, 469), (3346, 471), (3347, 473), (3348, 475), (3349, 477), (3350, 479), (2083, 641), (2109, 647), (2112, 651), (2114, 655), (2116, 661), (2207, 679), (2224, 683), (2234, 703), (2235, 705), (2236, 707), (3159, 578), (3003, 501), (1858, 569), (1865, 573), (1873, 583), (1874, 585), (1875, 587), (1876, 589), (1877, 591), (1878, 593), (1879, 595), (1880, 597), (1881, 601), (1882, 605), (1883, 607), (1884, 609), (1885, 611), (1886, 613), (1887, 615), (1888, 617), (1889, 619), (1890, 621), (1894, 629), (1895, 631), (1896, 633), (1897, 635), (1898, 637), (1899, 639), (3047, 496), (1545, 481), (1577, 487), (1593, 491), (1607, 499), (1616, 523), (1626, 543), (1627, 545), (1628, 547), (2945, 0)],
  [(3049, 227), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3137, 539), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3264, 61), (0, 5), (22, 17), (35, 43), (36, 45), (37, 47), (38, 49), (39, 51), (40, 53), (41, 55), (42, 57), (43, 59), (49, 71), (50, 73), (51, 75), (52, 77), (1562, 483), (1585, 487), (1614, 497), (1635, 499), (1651, 501), (1666, 503), (1681, 505), (1696, 507), (1741, 521), (1742, 523), (1743, 525), (1751, 541), (1752, 549), (3370, 166), (365, 189), (366, 191), (367, 193), (368, 195), (369, 197), (374, 223), (375, 225), (2931, 0)],
  [(2950, 1519), (3049, 227), (3057, 527), (3058, 529), (3059, 531), (3060, 533), (3061, 535), (3062, 537), (3063, 551), (3064, 553), (3065, 555), (3066, 557), (3137, 539), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3244, 1453), (3245, 1455), (3246, 1457), (3248, 1461), (3249, 1479), (3250, 1497), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (3267, 33), (3268, 35), (1562, 483), (1585, 487), (1614, 497), (1635, 499), (1651, 501), (1666, 503), (1681, 505), (1696, 507), (1741, 521), (1742, 523), (1743, 525), (1751, 541), (1752, 549), (3370, 166), (2986, 21), (365, 189), (366, 191), (367, 193), (368, 195), (369, 197), (374, 223), (375, 225), (2980, 15), (3372, 9), (2895, 10), (1, 5), (56, 17), (69, 43), (70, 45), (71, 47), (72, 49), (73, 51), (74, 53), (75, 55), (76, 57), (77, 59), (83, 71), (84, 73), (85, 75), (86, 77), (2931, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3244, 1453), (3245, 1455), (3246, 1457), (3248, 1461), (3249, 1479), (3250, 1497), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (3267, 33), (3268, 35), (3373, 40), (2986, 21), (34, 9), (68, 11), (2895, 0)],
  [(3256, 79), (3257, 19), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (13, 5), (32, 9), (66, 11), (97, 13), (116, 15), (134, 17), (167, 21), (285, 39), (286, 41), (297, 77), (2901, 0)],
  [(3256, 79), (3257, 19), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (3375, 37), (3374, 66), (17, 5), (47, 9), (81, 11), (103, 13), (122, 15), (140, 17), (173, 21), (302, 39), (307, 41), (356, 77), (2901, 0)],
  [(3256, 79), (3257, 19), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (17, 5), (47, 9), (81, 11), (103, 13), (122, 15), (140, 17), (173, 21), (302, 39), (307, 41), (356, 77), (2901, 0)],
  [(3049, 227), (3180, 685), (3181, 687), (3182, 689), (3183, 691), (3184, 693), (3185, 695), (3186, 697), (3187, 709), (3188, 711), (3189, 713), (3191, 717), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3358, 715), (3370, 166), (3376, 519), (363, 175), (364, 177), (365, 189), (366, 191), (367, 193), (368, 195), (369, 197), (370, 201), (371, 203), (372, 219), (373, 221), (374, 223), (375, 225), (3371, 681), (3231, 678), (2088, 643), (2108, 647), (2110, 649), (2115, 661), (2137, 663), (2144, 665), (2151, 667), (2154, 669), (2156, 671), (2208, 683), (2216, 699), (2217, 701), (2948, 8), (35, 43), (43, 59), (2949, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3244, 1453), (3245, 1455), (3246, 1457), (3249, 1479), (3250, 1497), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (3267, 33), (3268, 35), (36, 9), (70, 11), (287, 37), (2895, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3244, 1453), (3245, 1455), (3246, 1457), (3249, 1479), (3250, 1497), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (3267, 33), (3268, 35), (37, 9), (71, 11), (288, 37), (2895, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3244, 1453), (3245, 1455), (3246, 1457), (3249, 1479), (3250, 1497), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (3267, 33), (3268, 35), (38, 9), (72, 11), (289, 37), (2895, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3244, 1453), (3245, 1455), (3246, 1457), (3249, 1479), (3250, 1497), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (3267, 33), (3268, 35), (39, 9), (73, 11), (290, 37), (2895, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3244, 1453), (3245, 1455), (3246, 1457), (3249, 1479), (3250, 1497), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (3267, 33), (3268, 35), (40, 9), (74, 11), (291, 37), (2895, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3244, 1453), (3245, 1455), (3246, 1457), (3249, 1479), (3250, 1497), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (3267, 33), (3268, 35), (41, 9), (75, 11), (292, 37), (2895, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3244, 1453), (3245, 1455), (3246, 1457), (3249, 1479), (3250, 1497), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (3267, 33), (3268, 35), (42, 9), (76, 11), (293, 37), (2895, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3244, 1453), (3245, 1455), (3246, 1457), (3249, 1479), (3250, 1497), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (3267, 33), (3268, 35), (49, 9), (83, 11), (294, 37), (2895, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3244, 1453), (3245, 1455), (3246, 1457), (3249, 1479), (3250, 1497), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (3267, 33), (3268, 35), (50, 9), (84, 11), (295, 37), (2895, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3244, 1453), (3245, 1455), (3246, 1457), (3249, 1479), (3250, 1497), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (3267, 33), (3268, 35), (51, 9), (85, 11), (296, 37), (2895, 0)],
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3244, 1453), (3245, 1455), (3246, 1457), (3249, 1479), (3250, 1497), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (3267, 33), (3268, 35), (0, 9), (1, 11), (13, 37), (2895, 0)]
]

def hintsAtPart22 : Array (List (ℕ × ℕ)) := #[
  [(2950, 1519), (3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3239, 1481), (3244, 1453), (3245, 1455), (3246, 1457), (3249, 1479), (3250, 1497), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (3267, 33), (3268, 35), (3377, 67), (3379, 45), (3380, 47), (3381, 49), (3382, 51), (3383, 53), (3384, 55), (3385, 57), (3386, 71), (3387, 73), (3388, 75), (3389, 5), (3378, 76), (52, 9), (86, 11), (297, 37), (2895, 0)],
  [(3205, 1491), (3206, 1493), (3207, 1495), (3208, 1511), (3209, 1513), (3210, 1515), (3211, 1487), (3228, 1489), (3229, 1483), (3230, 1499), (3235, 1517), (3238, 1485), (3248, 1461), (3249, 1479), (3250, 1497), (3257, 19), (3258, 69), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3264, 61), (3265, 63), (3266, 65), (3267, 33), (3268, 35), (167, 37), (2986, 0)],
  [(3049, 227), (3180, 685), (3181, 687), (3182, 689), (3183, 691), (3184, 693), (3185, 695), (3186, 697), (3187, 709), (3188, 711), (3189, 713), (3191, 717), (3257, 19), (3258, 69), (3259, 23), (3260, 25), (3261, 27), (3262, 29), (3263, 31), (3358, 715), (3370, 166), (3376, 519), (3377, 67), (363, 175), (364, 177), (367, 193), (368, 195), (369, 197), (370, 201), (371, 203), (372, 219), (373, 221), (374, 223), (375, 225), (3371, 681), (3391, 21), (3231, 678), (3379, 45), (3380, 47), (3381, 49), (3382, 51), (3383, 53), (3384, 55), (3385, 57), (3386, 71), (3387, 73), (3388, 75), (3389, 5), (3390, 40), (2088, 643), (2108, 647), (2110, 649), (2115, 661), (2137, 663), (2144, 665), (2151, 667), (2154, 669), (2156, 671), (34, 9), (309, 77), (2948, 0)],
  [(2964, 869), (3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3142, 861), (3221, 863), (3222, 865), (3271, 831), (3272, 833), (3273, 835), (3332, 405), (3344, 467), (3345, 469), (2461, 813), (2572, 837), (2605, 867), (3392, 172), (362, 167), (420, 175), (421, 177), (422, 179), (423, 181), (424, 183), (425, 185), (426, 187), (427, 189), (428, 201), (429, 203), (430, 205), (431, 207), (432, 209), (433, 211), (434, 213), (435, 215), (436, 217), (437, 219), (439, 231), (440, 233), (441, 235), (442, 237), (2942, 0)],
  [(2957, 845), (2964, 869), (2972, 843), (2973, 823), (3070, 431), (3071, 433), (3072, 435), (3073, 437), (3074, 461), (3075, 463), (3076, 465), (3142, 861), (3221, 863), (3222, 865), (3271, 831), (3272, 833), (3273, 835), (3332, 405), (3344, 467), (3345, 469), (3392, 172), (3393, 841), (362, 167), (420, 175), (421, 177), (422, 179), (423, 181), (424, 183), (425, 185), (426, 187), (427, 189), (428, 201), (429, 203), (430, 205), (431, 207), (432, 209), (433, 211), (434, 213), (435, 215), (436, 217), (437, 219), (439, 231), (440, 233), (441, 235), (442, 237), (2886, 838), (2460, 813), (2571, 837), (2587, 867), (2942, 0)],
  [(2964, 869), (3142, 861), (3221, 863), (3222, 865), (3271, 831), (3272, 833), (3273, 835), (3314, 323), (3318, 351), (3319, 353), (3320, 355), (3321, 357), (3322, 361), (3324, 381), (3325, 383), (3326, 385), (3327, 387), (3328, 389), (2458, 811), (2571, 837), (2575, 841), (2587, 867), (3394, 170), (361, 167), (395, 173), (396, 175), (397, 177), (398, 179), (399, 181), (400, 183), (401, 185), (402, 187), (403, 189), (405, 203), (406, 205), (407, 207), (408, 209), (409, 211), (410, 213), (411, 215), (412, 217), (413, 219), (415, 231), (416, 233), (417, 235), (418, 237), (2920, 0)],
  [(2957, 845), (2964, 869), (2972, 843), (2973, 823), (3142, 861), (3221, 863), (3222, 865), (3271, 831), (3272, 833), (3273, 835), (3314, 323), (3318, 351), (3319, 353), (3320, 355), (3321, 357), (3324, 381), (3325, 383), (3326, 385), (3327, 387), (3328, 389), (3394, 170), (3395, 839), (361, 167), (395, 173), (396, 175), (397, 177), (398, 179), (399, 181), (400, 183), (401, 185), (402, 187), (403, 189), (404, 201), (405, 203), (406, 205), (407, 207), (408, 209), (409, 211), (410, 213), (411, 215), (412, 217), (413, 219), (415, 231), (416, 233), (417, 235), (418, 237), (2886, 840), (2459, 811), (2572, 837), (2605, 867), (2921, 0)],
  [(2951, 879), (2957, 845), (2958, 847), (2959, 849), (2960, 851), (2961, 853), (2962, 855), (2963, 857), (2964, 869), (2965, 871), (2966, 873), (2967, 875), (2968, 877), (2970, 827), (2973, 823), (2974, 825), (3049, 227), (3396, 238), (377, 167), (419, 171), (443, 173), (459, 175), (487, 177), (496, 179), (507, 181), (539, 189), (552, 191), (568, 193), (584, 195), (600, 197), (606, 201), (612, 203), (644, 219), (650, 221), (656, 223), (662, 225), (2887, 0)],
  [(3397, 168), (360, 0)],
  [(3397, 168), (378, 0)],
  [(3397, 168), (379, 0)],
  [(3397, 168), (380, 0)],
  [(3397, 168), (381, 0)],
  [(3397, 168), (382, 0)],
  [(3397, 168), (383, 0)],
  [(3397, 168), (384, 0)],
  [(3397, 168), (385, 0)],
  [(3397, 168), (386, 0)],
  [(3397, 168), (387, 0)],
  [(3397, 168), (388, 0)]
]

def hintsAtPart23 : Array (List (ℕ × ℕ)) := #[
  [(3397, 168), (389, 0)],
  [(3397, 168), (390, 0)],
  [(3397, 168), (391, 0)],
  [(3397, 168), (392, 0)],
  [(3397, 168), (394, 0)],
  [(2957, 845), (2958, 847), (2959, 849), (2960, 851), (2961, 853), (2962, 855), (2963, 857), (2964, 869), (2965, 871), (2966, 873), (2967, 875), (2968, 877), (2970, 827), (2973, 823), (2974, 825), (3049, 227), (3271, 831), (3276, 317), (3278, 309), (3279, 311), (3280, 313), (3282, 271), (3288, 263), (3289, 265), (3290, 267), (3291, 245), (3297, 269), (3300, 285), (3301, 287), (3302, 289), (3303, 291), (3304, 293), (3305, 295), (3306, 297), (3308, 315), (3398, 167), (3399, 171), (3400, 173), (3401, 175), (3402, 177), (3403, 179), (3404, 181), (3405, 193), (3406, 195), (3407, 197), (3408, 201), (3409, 203), (3410, 219), (3411, 221), (3412, 223), (3413, 225), (3414, 239), (2457, 809), (2528, 829), (2934, 0)],
  [(2957, 845), (2972, 843), (2973, 823), (3142, 861), (3221, 863), (3222, 865), (3415, 841), (2886, 0)],
  [(3416, 838), (2456, 0)],
  [(3416, 838), (2527, 0)],
  [(2957, 845), (2958, 847), (2959, 849), (2960, 851), (2961, 853), (2962, 855), (2963, 857), (2964, 869), (2965, 871), (2966, 873), (2967, 875), (2968, 877), (2970, 827), (2973, 823), (2974, 825), (3049, 227), (3271, 831), (3276, 317), (3278, 309), (3279, 311), (3280, 313), (3282, 271), (3288, 263), (3289, 265), (3290, 267), (3291, 245), (3297, 269), (3300, 285), (3301, 287), (3302, 289), (3303, 291), (3304, 293), (3305, 295), (3306, 297), (3308, 315), (3398, 167), (3399, 171), (3400, 173), (3401, 175), (3402, 177), (3403, 179), (3404, 181), (3405, 193), (3406, 195), (3407, 197), (3408, 201), (3409, 203), (3410, 219), (3411, 221), (3412, 223), (3413, 225), (3414, 239), (3417, 809), (3418, 829), (2934, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 3190 then (if i < 3070 then (if i < 3010 then (if i < 2970 then hintsAtPart0[i-2950]?.getD [] else (if i < 2990 then hintsAtPart1[i-2970]?.getD [] else hintsAtPart2[i-2990]?.getD [])) else (if i < 3030 then hintsAtPart3[i-3010]?.getD [] else (if i < 3050 then hintsAtPart4[i-3030]?.getD [] else hintsAtPart5[i-3050]?.getD []))) else (if i < 3130 then (if i < 3090 then hintsAtPart6[i-3070]?.getD [] else (if i < 3110 then hintsAtPart7[i-3090]?.getD [] else hintsAtPart8[i-3110]?.getD [])) else (if i < 3150 then hintsAtPart9[i-3130]?.getD [] else (if i < 3170 then hintsAtPart10[i-3150]?.getD [] else hintsAtPart11[i-3170]?.getD [])))) else (if i < 3310 then (if i < 3250 then (if i < 3210 then hintsAtPart12[i-3190]?.getD [] else (if i < 3230 then hintsAtPart13[i-3210]?.getD [] else hintsAtPart14[i-3230]?.getD [])) else (if i < 3270 then hintsAtPart15[i-3250]?.getD [] else (if i < 3290 then hintsAtPart16[i-3270]?.getD [] else hintsAtPart17[i-3290]?.getD []))) else (if i < 3370 then (if i < 3330 then hintsAtPart18[i-3310]?.getD [] else (if i < 3350 then hintsAtPart19[i-3330]?.getD [] else hintsAtPart20[i-3350]?.getD [])) else (if i < 3390 then hintsAtPart21[i-3370]?.getD [] else (if i < 3410 then hintsAtPart22[i-3390]?.getD [] else hintsAtPart23[i-3410]?.getD [])))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (2950+i)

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
theorem allSeedsChunk2944 : (List.range' 2944 6).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 2950) : testSeed i = true := by
  have partition : List.range 2950 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 16) ++ (List.range' 752 16) ++ (List.range' 768 16) ++ (List.range' 784 16) ++ (List.range' 800 16) ++ (List.range' 816 16) ++ (List.range' 832 16) ++ (List.range' 848 16) ++ (List.range' 864 16) ++ (List.range' 880 16) ++ (List.range' 896 16) ++ (List.range' 912 16) ++ (List.range' 928 16) ++ (List.range' 944 16) ++ (List.range' 960 16) ++ (List.range' 976 16) ++ (List.range' 992 16) ++ (List.range' 1008 16) ++ (List.range' 1024 16) ++ (List.range' 1040 16) ++ (List.range' 1056 16) ++ (List.range' 1072 16) ++ (List.range' 1088 16) ++ (List.range' 1104 16) ++ (List.range' 1120 16) ++ (List.range' 1136 16) ++ (List.range' 1152 16) ++ (List.range' 1168 16) ++ (List.range' 1184 16) ++ (List.range' 1200 16) ++ (List.range' 1216 16) ++ (List.range' 1232 16) ++ (List.range' 1248 16) ++ (List.range' 1264 16) ++ (List.range' 1280 16) ++ (List.range' 1296 16) ++ (List.range' 1312 16) ++ (List.range' 1328 16) ++ (List.range' 1344 16) ++ (List.range' 1360 16) ++ (List.range' 1376 16) ++ (List.range' 1392 16) ++ (List.range' 1408 16) ++ (List.range' 1424 16) ++ (List.range' 1440 16) ++ (List.range' 1456 16) ++ (List.range' 1472 16) ++ (List.range' 1488 16) ++ (List.range' 1504 16) ++ (List.range' 1520 16) ++ (List.range' 1536 16) ++ (List.range' 1552 16) ++ (List.range' 1568 16) ++ (List.range' 1584 16) ++ (List.range' 1600 16) ++ (List.range' 1616 16) ++ (List.range' 1632 16) ++ (List.range' 1648 16) ++ (List.range' 1664 16) ++ (List.range' 1680 16) ++ (List.range' 1696 16) ++ (List.range' 1712 16) ++ (List.range' 1728 16) ++ (List.range' 1744 16) ++ (List.range' 1760 16) ++ (List.range' 1776 16) ++ (List.range' 1792 16) ++ (List.range' 1808 16) ++ (List.range' 1824 16) ++ (List.range' 1840 16) ++ (List.range' 1856 16) ++ (List.range' 1872 16) ++ (List.range' 1888 16) ++ (List.range' 1904 16) ++ (List.range' 1920 16) ++ (List.range' 1936 16) ++ (List.range' 1952 16) ++ (List.range' 1968 16) ++ (List.range' 1984 16) ++ (List.range' 2000 16) ++ (List.range' 2016 16) ++ (List.range' 2032 16) ++ (List.range' 2048 16) ++ (List.range' 2064 16) ++ (List.range' 2080 16) ++ (List.range' 2096 16) ++ (List.range' 2112 16) ++ (List.range' 2128 16) ++ (List.range' 2144 16) ++ (List.range' 2160 16) ++ (List.range' 2176 16) ++ (List.range' 2192 16) ++ (List.range' 2208 16) ++ (List.range' 2224 16) ++ (List.range' 2240 16) ++ (List.range' 2256 16) ++ (List.range' 2272 16) ++ (List.range' 2288 16) ++ (List.range' 2304 16) ++ (List.range' 2320 16) ++ (List.range' 2336 16) ++ (List.range' 2352 16) ++ (List.range' 2368 16) ++ (List.range' 2384 16) ++ (List.range' 2400 16) ++ (List.range' 2416 16) ++ (List.range' 2432 16) ++ (List.range' 2448 16) ++ (List.range' 2464 16) ++ (List.range' 2480 16) ++ (List.range' 2496 16) ++ (List.range' 2512 16) ++ (List.range' 2528 16) ++ (List.range' 2544 16) ++ (List.range' 2560 16) ++ (List.range' 2576 16) ++ (List.range' 2592 16) ++ (List.range' 2608 16) ++ (List.range' 2624 16) ++ (List.range' 2640 16) ++ (List.range' 2656 16) ++ (List.range' 2672 16) ++ (List.range' 2688 16) ++ (List.range' 2704 16) ++ (List.range' 2720 16) ++ (List.range' 2736 16) ++ (List.range' 2752 16) ++ (List.range' 2768 16) ++ (List.range' 2784 16) ++ (List.range' 2800 16) ++ (List.range' 2816 16) ++ (List.range' 2832 16) ++ (List.range' 2848 16) ++ (List.range' 2864 16) ++ (List.range' 2880 16) ++ (List.range' 2896 16) ++ (List.range' 2912 16) ++ (List.range' 2928 16) ++ (List.range' 2944 6) := by decide +kernel
  have all : (List.range 2950).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720, allSeedsChunk736, allSeedsChunk752, allSeedsChunk768, allSeedsChunk784, allSeedsChunk800, allSeedsChunk816, allSeedsChunk832, allSeedsChunk848, allSeedsChunk864, allSeedsChunk880, allSeedsChunk896, allSeedsChunk912, allSeedsChunk928, allSeedsChunk944, allSeedsChunk960, allSeedsChunk976, allSeedsChunk992, allSeedsChunk1008, allSeedsChunk1024, allSeedsChunk1040, allSeedsChunk1056, allSeedsChunk1072, allSeedsChunk1088, allSeedsChunk1104, allSeedsChunk1120, allSeedsChunk1136, allSeedsChunk1152, allSeedsChunk1168, allSeedsChunk1184, allSeedsChunk1200, allSeedsChunk1216, allSeedsChunk1232, allSeedsChunk1248, allSeedsChunk1264, allSeedsChunk1280, allSeedsChunk1296, allSeedsChunk1312, allSeedsChunk1328, allSeedsChunk1344, allSeedsChunk1360, allSeedsChunk1376, allSeedsChunk1392, allSeedsChunk1408, allSeedsChunk1424, allSeedsChunk1440, allSeedsChunk1456, allSeedsChunk1472, allSeedsChunk1488, allSeedsChunk1504, allSeedsChunk1520, allSeedsChunk1536, allSeedsChunk1552, allSeedsChunk1568, allSeedsChunk1584, allSeedsChunk1600, allSeedsChunk1616, allSeedsChunk1632, allSeedsChunk1648, allSeedsChunk1664, allSeedsChunk1680, allSeedsChunk1696, allSeedsChunk1712, allSeedsChunk1728, allSeedsChunk1744, allSeedsChunk1760, allSeedsChunk1776, allSeedsChunk1792, allSeedsChunk1808, allSeedsChunk1824, allSeedsChunk1840, allSeedsChunk1856, allSeedsChunk1872, allSeedsChunk1888, allSeedsChunk1904, allSeedsChunk1920, allSeedsChunk1936, allSeedsChunk1952, allSeedsChunk1968, allSeedsChunk1984, allSeedsChunk2000, allSeedsChunk2016, allSeedsChunk2032, allSeedsChunk2048, allSeedsChunk2064, allSeedsChunk2080, allSeedsChunk2096, allSeedsChunk2112, allSeedsChunk2128, allSeedsChunk2144, allSeedsChunk2160, allSeedsChunk2176, allSeedsChunk2192, allSeedsChunk2208, allSeedsChunk2224, allSeedsChunk2240, allSeedsChunk2256, allSeedsChunk2272, allSeedsChunk2288, allSeedsChunk2304, allSeedsChunk2320, allSeedsChunk2336, allSeedsChunk2352, allSeedsChunk2368, allSeedsChunk2384, allSeedsChunk2400, allSeedsChunk2416, allSeedsChunk2432, allSeedsChunk2448, allSeedsChunk2464, allSeedsChunk2480, allSeedsChunk2496, allSeedsChunk2512, allSeedsChunk2528, allSeedsChunk2544, allSeedsChunk2560, allSeedsChunk2576, allSeedsChunk2592, allSeedsChunk2608, allSeedsChunk2624, allSeedsChunk2640, allSeedsChunk2656, allSeedsChunk2672, allSeedsChunk2688, allSeedsChunk2704, allSeedsChunk2720, allSeedsChunk2736, allSeedsChunk2752, allSeedsChunk2768, allSeedsChunk2784, allSeedsChunk2800, allSeedsChunk2816, allSeedsChunk2832, allSeedsChunk2848, allSeedsChunk2864, allSeedsChunk2880, allSeedsChunk2896, allSeedsChunk2912, allSeedsChunk2928, allSeedsChunk2944]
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
theorem allRupChunk468 : (List.range' 468 2).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 470) : testRup i = true := by
  have partition : List.range 470 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 12) ++ (List.range' 180 12) ++ (List.range' 192 12) ++ (List.range' 204 12) ++ (List.range' 216 12) ++ (List.range' 228 12) ++ (List.range' 240 12) ++ (List.range' 252 12) ++ (List.range' 264 12) ++ (List.range' 276 12) ++ (List.range' 288 12) ++ (List.range' 300 12) ++ (List.range' 312 12) ++ (List.range' 324 12) ++ (List.range' 336 12) ++ (List.range' 348 12) ++ (List.range' 360 12) ++ (List.range' 372 12) ++ (List.range' 384 12) ++ (List.range' 396 12) ++ (List.range' 408 12) ++ (List.range' 420 12) ++ (List.range' 432 12) ++ (List.range' 444 12) ++ (List.range' 456 12) ++ (List.range' 468 2) := by decide +kernel
  have all : (List.range 470).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168, allRupChunk180, allRupChunk192, allRupChunk204, allRupChunk216, allRupChunk228, allRupChunk240, allRupChunk252, allRupChunk264, allRupChunk276, allRupChunk288, allRupChunk300, allRupChunk312, allRupChunk324, allRupChunk336, allRupChunk348, allRupChunk360, allRupChunk372, allRupChunk384, allRupChunk396, allRupChunk408, allRupChunk420, allRupChunk432, allRupChunk444, allRupChunk456, allRupChunk468]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 2950 3419 allSeeds
  · intro j lo hi
    have check := allRup (j-2950) (by omega)
    have e : 2950+(j-2950) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31314_aux

theorem PEqualNP.Outside.L_lib_31314 :
    let N : List (List ℕ) := [[1, 3], [2, 11], [0, 19], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 2], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 36], [1, 37], [0, 38], [1, 39], [0, 1]]
    ∀ M : List (List ℕ), M.length = 40 →
      (∀ v : ℕ, v < 40 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 31 ∧ q 0 = 35 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31314_aux.verified M hM
