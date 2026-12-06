import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30941_aux
def base : List (List ℕ) := [[1, 3], [2, 4], [0, 12], [1, 2], [2, 5], [0, 6], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 2], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 1]]
def n : ℕ := 19
def s : ℕ := 1
def t : ℕ := 4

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
  [5, 11],
  [5, 13],
  [5, 15],
  [5, 17],
  [5, 19],
  [5, 21],
  [5, 23],
  [5, 31],
  [5, 33],
  [5, 35],
  [5, 37],
  [11, 25],
  [11, 27],
  [13, 17],
  [13, 23],
  [13, 25],
  [13, 27],
  [15, 17],
  [15, 23],
  [15, 25]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [15, 27],
  [17, 25],
  [17, 27],
  [17, 31],
  [17, 33],
  [17, 35],
  [17, 37],
  [19, 21],
  [19, 23],
  [19, 25],
  [19, 27],
  [19, 31],
  [19, 33],
  [19, 35],
  [19, 37],
  [21, 25],
  [21, 27],
  [21, 31],
  [21, 33],
  [21, 35]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [21, 37],
  [23, 25],
  [23, 27],
  [23, 31],
  [23, 33],
  [23, 35],
  [23, 37],
  [25, 31],
  [25, 33],
  [25, 35],
  [25, 37],
  [27, 31],
  [27, 33],
  [27, 35],
  [27, 37],
  [39, 45],
  [39, 49],
  [39, 51],
  [39, 53],
  [39, 55]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [39, 57],
  [39, 59],
  [39, 61],
  [39, 63],
  [39, 65],
  [39, 67],
  [39, 69],
  [39, 71],
  [39, 73],
  [39, 75],
  [45, 49],
  [45, 51],
  [45, 53],
  [45, 55],
  [45, 57],
  [45, 59],
  [45, 61],
  [45, 63],
  [45, 65],
  [45, 67]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [45, 69],
  [45, 73],
  [49, 63],
  [49, 65],
  [49, 67],
  [49, 69],
  [49, 71],
  [49, 73],
  [49, 75],
  [51, 63],
  [51, 65],
  [51, 67],
  [51, 69],
  [51, 71],
  [51, 73],
  [51, 75],
  [53, 63],
  [53, 65],
  [53, 67],
  [53, 69]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [53, 71],
  [53, 73],
  [53, 75],
  [55, 63],
  [55, 65],
  [55, 67],
  [55, 69],
  [55, 71],
  [55, 73],
  [55, 75],
  [57, 63],
  [57, 65],
  [57, 67],
  [57, 69],
  [57, 71],
  [57, 73],
  [57, 75],
  [59, 63],
  [59, 65],
  [59, 67]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [59, 69],
  [59, 71],
  [59, 73],
  [59, 75],
  [61, 63],
  [61, 65],
  [61, 67],
  [61, 69],
  [61, 71],
  [61, 73],
  [61, 75],
  [421, 427],
  [421, 443],
  [421, 445],
  [421, 447],
  [425, 427],
  [425, 443],
  [425, 445],
  [425, 447],
  [425, 449]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [425, 451],
  [427, 451],
  [443, 451],
  [445, 451],
  [447, 451],
  [689, 695],
  [689, 697],
  [689, 699],
  [689, 701],
  [689, 703],
  [689, 705],
  [689, 707],
  [691, 695],
  [691, 697],
  [691, 699],
  [691, 701],
  [691, 703],
  [691, 705],
  [691, 707],
  [695, 699]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [695, 701],
  [695, 703],
  [695, 705],
  [695, 707],
  [697, 703],
  [697, 705],
  [697, 707],
  [699, 703],
  [699, 705],
  [699, 707],
  [701, 707],
  [703, 707],
  [30, 32, 34, 36, 38, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66],
  [44, 50, 52, 54, 62, 64, 66, 68, 70, 72, 74, 694, 702, 704, 706],
  [38, 44, 62, 64, 66, 424, 426, 442, 444, 446],
  [420, 424, 688, 690],
  [4, 16, 18, 20, 22, 24, 26, 34],
  [4, 20, 22, 24, 26, 34, 36],
  [4, 16, 18, 20, 22, 24, 26],
  [58, 62, 64, 66, 68, 70, 72, 74, 690, 694, 696, 698, 700, 702, 706]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [58, 60, 62, 64, 66, 68, 70, 72, 74, 690, 694, 696, 698, 700, 702],
  [4, 24, 26, 34, 36],
  [44, 62, 64, 66, 68, 70, 72, 74, 694, 696, 698, 700, 702, 704, 706],
  [54, 56, 58, 62, 64, 66, 68, 70, 72, 74, 690, 694, 696, 698, 706],
  [10, 12, 14, 16, 18, 20, 22, 34, 36, 38, 62, 64, 66, 68, 70, 426, 442, 444, 446, 448, 450],
  [48, 50, 62, 64, 66, 68, 70, 72, 74, 690, 698, 700, 702, 704, 706],
  [38, 44, 48, 50, 52, 54, 56, 58, 60, 66, 68, 70],
  [38, 44, 48, 50, 52, 54, 56, 58, 60],
  [62, 64, 66, 68, 70, 72, 74, 694, 696, 698, 700, 702, 704, 706, 690],
  [63],
  [25, 12, 14, 18, 20, 34, 36, 38, 64, 66, 68, 70, 426, 442, 444, 446, 448, 450],
  [12, 4, 18, 20, 34, 36, 38, 64, 66, 68, 70, 426, 442, 444, 446, 448, 450, 14],
  [4, 14, 20, 34, 36, 38, 64, 66, 68, 70, 426, 442, 444, 446, 448, 450, 18],
  [14, 34, 20, 18, 36, 38, 64, 66, 68, 70, 426, 442, 444, 446, 448, 450],
  [34, 36, 20, 18, 38, 64, 66, 68, 70, 426, 442, 444, 446, 448, 450],
  [35],
  [45, 36, 30, 32],
  [451, 64, 66, 38, 44],
  [703, 420, 424],
  [690, 420, 68, 70, 74, 64, 72, 66, 424]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [447, 74, 66, 68, 70, 44, 64, 72],
  [691, 74, 66, 68, 70, 44, 64, 72],
  [424, 74, 66, 38, 64, 68, 70, 44, 72],
  [73],
  [44, 424, 66, 68, 70, 64, 38],
  [31],
  [36, 45],
  [37],
  [698, 700, 66, 68, 70, 60, 74, 64, 702, 58, 48, 50, 704],
  [699, 54, 52, 66, 68, 70, 50, 74, 64],
  [694, 706, 66, 68, 70, 56, 74, 54, 58, 64, 52, 50, 702],
  [695, 66, 68, 70, 60, 74, 64, 50, 58, 48],
  [702, 58, 66, 68, 70, 60, 74, 64, 694, 56, 54, 52, 50],
  [67],
  [703, 56, 68, 70, 64, 74, 54, 58, 698],
  [19],
  [21],
  [38, 446, 70, 64, 68],
  [74, 54, 70, 68, 64, 58],
  [54, 64, 70, 68, 58]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [64, 68, 70, 58],
  [68, 70, 58],
  [69],
  [58, 38],
  [38],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 5),
  (1, 0, 2, 6),
  (1, 0, 2, 7),
  (1, 0, 2, 8),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 15),
  (1, 0, 2, 16),
  (1, 0, 2, 17),
  (1, 0, 2, 18),
  (1, 0, 5, 12),
  (1, 0, 5, 13),
  (1, 0, 6, 8),
  (1, 0, 6, 11),
  (1, 0, 6, 12),
  (1, 0, 6, 13),
  (1, 0, 7, 8),
  (1, 0, 7, 11),
  (1, 0, 7, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 7, 13),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 8, 15),
  (1, 0, 8, 16),
  (1, 0, 8, 17),
  (1, 0, 8, 18),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 9, 15),
  (1, 0, 9, 16),
  (1, 0, 9, 17),
  (1, 0, 9, 18),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 10, 15),
  (1, 0, 10, 16),
  (1, 0, 10, 17)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 10, 18),
  (1, 0, 11, 12),
  (1, 0, 11, 13),
  (1, 0, 11, 15),
  (1, 0, 11, 16),
  (1, 0, 11, 17),
  (1, 0, 11, 18),
  (1, 0, 12, 15),
  (1, 0, 12, 16),
  (1, 0, 12, 17),
  (1, 0, 12, 18),
  (1, 0, 13, 15),
  (1, 0, 13, 16),
  (1, 0, 13, 17),
  (1, 0, 13, 18),
  (1, 1, 0, 3),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 0, 16),
  (1, 1, 0, 17),
  (1, 1, 0, 18),
  (1, 1, 3, 5),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 9),
  (1, 1, 3, 10),
  (1, 1, 3, 11),
  (1, 1, 3, 12),
  (1, 1, 3, 13),
  (1, 1, 3, 14)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 3, 15),
  (1, 1, 3, 17),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 5, 14),
  (1, 1, 5, 15),
  (1, 1, 5, 16),
  (1, 1, 5, 17),
  (1, 1, 5, 18),
  (1, 1, 6, 12),
  (1, 1, 6, 13),
  (1, 1, 6, 14),
  (1, 1, 6, 15),
  (1, 1, 6, 16),
  (1, 1, 6, 17),
  (1, 1, 6, 18),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 7, 15)
]

def keysAtPart5 : Array (Key) := #[
  (1, 1, 7, 16),
  (1, 1, 7, 17),
  (1, 1, 7, 18),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 8, 15),
  (1, 1, 8, 16),
  (1, 1, 8, 17),
  (1, 1, 8, 18),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 9, 14),
  (1, 1, 9, 15),
  (1, 1, 9, 16),
  (1, 1, 9, 17),
  (1, 1, 9, 18),
  (1, 1, 10, 12),
  (1, 1, 10, 13),
  (1, 1, 10, 14)
]

def keysAtPart6 : Array (Key) := #[
  (1, 1, 10, 15),
  (1, 1, 10, 16),
  (1, 1, 10, 17),
  (1, 1, 10, 18),
  (1, 1, 11, 12),
  (1, 1, 11, 13),
  (1, 1, 11, 14),
  (1, 1, 11, 15),
  (1, 1, 11, 16),
  (1, 1, 11, 17),
  (1, 1, 11, 18),
  (1, 11, 1, 4),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 1, 14),
  (1, 11, 3, 4),
  (1, 11, 3, 12),
  (1, 11, 3, 13),
  (1, 11, 3, 14),
  (1, 11, 3, 15)
]

def keysAtPart7 : Array (Key) := #[
  (1, 11, 3, 16),
  (1, 11, 4, 16),
  (1, 11, 12, 16),
  (1, 11, 13, 16),
  (1, 11, 14, 16),
  (1, 18, 2, 5),
  (1, 18, 2, 6),
  (1, 18, 2, 7),
  (1, 18, 2, 8),
  (1, 18, 2, 9),
  (1, 18, 2, 10),
  (1, 18, 2, 11),
  (1, 18, 3, 5),
  (1, 18, 3, 6),
  (1, 18, 3, 7),
  (1, 18, 3, 8),
  (1, 18, 3, 9),
  (1, 18, 3, 10),
  (1, 18, 3, 11),
  (1, 18, 5, 7)
]

def keysAtPart8 : Array (Key) := #[
  (1, 18, 5, 8),
  (1, 18, 5, 9),
  (1, 18, 5, 10),
  (1, 18, 5, 11),
  (1, 18, 6, 9),
  (1, 18, 6, 10),
  (1, 18, 6, 11),
  (1, 18, 7, 9),
  (1, 18, 7, 10),
  (1, 18, 7, 11),
  (1, 18, 8, 11),
  (1, 18, 9, 11),
  (2, 491530, 0, 0),
  (2, 3619, 0, 0),
  (2, 495586, 0, 0),
  (2, 15, 0, 0),
  (2, 147214, 0, 0),
  (2, 408590, 0, 0),
  (2, 16142, 0, 0),
  (2, 3051, 0, 0)
]

def keysAtPart9 : Array (Key) := #[
  (2, 1003, 0, 0),
  (2, 405518, 0, 0),
  (2, 4067, 0, 0),
  (2, 2283, 0, 0),
  (2, 397290, 0, 0),
  (2, 3979, 0, 0),
  (2, 405506, 0, 0),
  (2, 520194, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(182, 44), (179, 58), (75, 0)],
  [(63, 39), (77, 45), (82, 49), (89, 51), (96, 53), (103, 55), (110, 57), (117, 59), (124, 61), (187, 0)],
  [(189, 63), (11, 11), (21, 17), (41, 23), (184, 0)],
  [(189, 63), (190, 25), (181, 26), (12, 11), (22, 17), (42, 23), (184, 0)],
  [(191, 12), (13, 17), (14, 23), (15, 25), (16, 27), (176, 0)],
  [(189, 63), (192, 4), (0, 11), (1, 13), (3, 17), (6, 23), (184, 0)],
  [(193, 14), (2, 5), (17, 17), (18, 23), (19, 25), (20, 27), (176, 0)],
  [(9, 5), (25, 17), (33, 19), (39, 21), (45, 23), (49, 25), (53, 27), (178, 0)],
  [(189, 63), (195, 35), (55, 39), (70, 49), (71, 51), (72, 53), (73, 55), (74, 57), (75, 59), (76, 61), (78, 65), (79, 67), (172, 0)],
  [(189, 63), (140, 425), (141, 427), (142, 443), (143, 445), (144, 447), (174, 0)],
  [(149, 689), (156, 691), (175, 0)],
  [(189, 63), (175, 688), (198, 703), (145, 695), (146, 697), (147, 699), (148, 701), (150, 705), (151, 707), (188, 0)],
  [(189, 63), (134, 421), (138, 425), (198, 703), (199, 690), (152, 695), (153, 697), (154, 699), (155, 701), (157, 705), (158, 707), (182, 0)],
  [(189, 63), (152, 695), (153, 697), (154, 699), (155, 701), (156, 703), (157, 705), (158, 707), (182, 0)],
  [(189, 63), (200, 447), (201, 691), (199, 420), (131, 427), (132, 443), (133, 445), (174, 0)],
  [(68, 39), (81, 45), (87, 49), (94, 51), (101, 53), (108, 55), (115, 57), (122, 59), (129, 61), (187, 0)],
  [(203, 73), (202, 74), (88, 49), (95, 51), (102, 53), (109, 55), (116, 57), (123, 59), (130, 61), (186, 0)],
  [(195, 35), (7, 5), (23, 17), (31, 19), (37, 21), (43, 23), (47, 25), (51, 27), (176, 0)],
  [(195, 35), (205, 31), (196, 32), (8, 5), (24, 17), (32, 19), (38, 21), (44, 23), (48, 25), (52, 27), (176, 0)],
  [(195, 35), (10, 5), (26, 17), (34, 19), (40, 21), (46, 23), (50, 25), (54, 27), (176, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(189, 63), (203, 73), (207, 37), (206, 45), (201, 691), (185, 706), (163, 695), (166, 697), (180, 0)],
  [(189, 63), (203, 73), (207, 37), (159, 695), (167, 703), (168, 705), (169, 707), (206, 45), (173, 0)],
  [(189, 63), (203, 73), (207, 37), (209, 699), (206, 45), (173, 704), (201, 691), (165, 697), (183, 0)],
  [(159, 699), (160, 701), (161, 703), (162, 705), (208, 0)],
  [(189, 63), (203, 73), (209, 699), (210, 706), (158, 691), (166, 697), (170, 701), (180, 0)],
  [(65, 39), (79, 45), (84, 49), (91, 51), (98, 53), (105, 55), (112, 57), (119, 59), (126, 61), (187, 0)],
  [(189, 63), (203, 73), (213, 67), (156, 691), (161, 695), (164, 697), (171, 707), (183, 0)],
  [(195, 35), (207, 37), (4, 5), (27, 21), (28, 23), (29, 25), (30, 27), (177, 0)],
  [(195, 35), (207, 37), (5, 5), (35, 25), (36, 27), (181, 0)],
  [(195, 35), (207, 37), (213, 67), (215, 19), (216, 21), (206, 45), (197, 451), (204, 424), (135, 427), (136, 443), (137, 445), (139, 449), (194, 0)],
  [(203, 73), (207, 37), (213, 67), (206, 45), (200, 447), (217, 38), (56, 49), (57, 51), (58, 53), (60, 57), (62, 61), (209, 699), (211, 695), (214, 703), (212, 0)],
  [(207, 37), (213, 67), (218, 74), (206, 45), (69, 39), (88, 49), (95, 51), (102, 53), (116, 57), (130, 61), (186, 0)],
  [(203, 73), (207, 37), (213, 67), (219, 54), (206, 45), (59, 39), (109, 75), (217, 446), (200, 0)],
  [(207, 37), (213, 67), (220, 64), (206, 45), (64, 39), (83, 49), (90, 51), (97, 53), (104, 55), (111, 57), (125, 61), (186, 0)],
  [(66, 39), (80, 45), (85, 49), (92, 51), (99, 53), (106, 55), (113, 57), (120, 59), (127, 61), (187, 0)],
  [(207, 37), (222, 69), (206, 45), (221, 70), (86, 49), (93, 51), (100, 53), (107, 55), (114, 57), (128, 61), (187, 0)],
  [(203, 73), (207, 37), (213, 67), (222, 69), (223, 58), (206, 45), (118, 65), (121, 71), (123, 75), (217, 446), (200, 0)],
  [(222, 69), (224, 38), (61, 59), (67, 71), (221, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 208 then hintsAtPart0[i-188]?.getD [] else hintsAtPart1[i-208]?.getD [])

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (188+i)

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
theorem allSeedsChunk176 : (List.range' 176 12).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 188) : testSeed i = true := by
  have partition : List.range 188 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 12) := by decide +kernel
  have all : (List.range 188).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176]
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
theorem allRupChunk36 : (List.range' 36 2).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 38) : testRup i = true := by
  have partition : List.range 38 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 2) := by decide +kernel
  have all : (List.range 38).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 188 225 allSeeds
  · intro j lo hi
    have check := allRup (j-188) (by omega)
    have e : 188+(j-188) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30941_aux

theorem PEqualNP.Outside.L_lib_30941 :
    let N : List (List ℕ) := [[1, 3], [2, 4], [0, 12], [1, 2], [2, 5], [0, 6], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 2], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 1]]
    ∀ M : List (List ℕ), M.length = 19 →
      (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30941_aux.verified M hM
