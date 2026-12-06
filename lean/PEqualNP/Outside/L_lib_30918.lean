import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30918_aux
def base : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6], [0, 6], [0, 15], [0, 1]]
def n : ℕ := 16
def s : ℕ := 5
def t : ℕ := 11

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
  [33, 39],
  [33, 41],
  [33, 45],
  [33, 49],
  [33, 51],
  [33, 55],
  [33, 57],
  [33, 61],
  [33, 63],
  [39, 41],
  [39, 45],
  [39, 47],
  [39, 55],
  [39, 57],
  [39, 61],
  [39, 63],
  [41, 43],
  [41, 47],
  [41, 49],
  [41, 59]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [43, 45],
  [43, 55],
  [43, 57],
  [43, 61],
  [43, 63],
  [45, 47],
  [45, 49],
  [45, 59],
  [47, 51],
  [47, 55],
  [47, 57],
  [47, 61],
  [47, 63],
  [49, 55],
  [49, 57],
  [49, 61],
  [49, 63],
  [55, 59],
  [57, 59],
  [59, 61]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [59, 63],
  [195, 197],
  [195, 199],
  [195, 201],
  [195, 207],
  [195, 209],
  [195, 211],
  [195, 213],
  [195, 215],
  [195, 217],
  [197, 199],
  [197, 203],
  [197, 213],
  [197, 219],
  [197, 223],
  [199, 201],
  [199, 207],
  [199, 209],
  [199, 211],
  [199, 215]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [199, 217],
  [199, 223],
  [201, 203],
  [201, 209],
  [201, 211],
  [201, 213],
  [201, 219],
  [201, 223],
  [203, 207],
  [203, 209],
  [203, 211],
  [203, 215],
  [203, 217],
  [207, 211],
  [207, 213],
  [207, 219],
  [207, 223],
  [209, 211],
  [209, 213],
  [209, 215]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [209, 217],
  [209, 219],
  [209, 223],
  [211, 213],
  [211, 215],
  [211, 217],
  [211, 219],
  [211, 223],
  [213, 215],
  [213, 217],
  [213, 223],
  [215, 219],
  [215, 223],
  [217, 219],
  [217, 223],
  [321, 329],
  [321, 333],
  [321, 335],
  [321, 337],
  [321, 339]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [321, 343],
  [321, 345],
  [321, 349],
  [321, 351],
  [329, 331],
  [329, 335],
  [329, 337],
  [329, 339],
  [329, 347],
  [331, 333],
  [331, 335],
  [331, 337],
  [331, 339],
  [331, 343],
  [331, 345],
  [331, 349],
  [331, 351],
  [333, 335],
  [333, 337],
  [333, 347]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [335, 343],
  [335, 345],
  [335, 349],
  [335, 351],
  [337, 343],
  [337, 345],
  [337, 349],
  [337, 351],
  [343, 347],
  [345, 347],
  [347, 349],
  [347, 351],
  [385, 391],
  [385, 405],
  [387, 391],
  [387, 399],
  [387, 405],
  [387, 411],
  [387, 413],
  [387, 415]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [391, 399],
  [391, 401],
  [391, 403],
  [391, 405],
  [391, 411],
  [391, 413],
  [391, 415],
  [399, 405],
  [399, 411],
  [399, 413],
  [399, 415],
  [403, 405],
  [403, 415],
  [405, 411],
  [405, 413],
  [405, 415],
  [411, 413],
  [411, 415],
  [413, 415],
  [451, 453]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [451, 455],
  [451, 457],
  [451, 463],
  [451, 465],
  [451, 469],
  [451, 471],
  [451, 473],
  [451, 475],
  [453, 455],
  [453, 459],
  [453, 469],
  [453, 475],
  [455, 457],
  [455, 463],
  [455, 465],
  [455, 467],
  [455, 471],
  [455, 473],
  [455, 475],
  [457, 459]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [457, 469],
  [457, 475],
  [459, 463],
  [459, 465],
  [459, 471],
  [459, 473],
  [463, 469],
  [463, 475],
  [465, 469],
  [465, 475],
  [467, 469],
  [467, 475],
  [469, 471],
  [469, 473],
  [469, 475],
  [471, 475],
  [473, 475],
  [485, 491],
  [485, 507],
  [487, 491]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [487, 495],
  [487, 497],
  [487, 499],
  [487, 501],
  [487, 505],
  [487, 507],
  [489, 491],
  [489, 507],
  [491, 495],
  [491, 497],
  [491, 499],
  [491, 501],
  [491, 503],
  [491, 505],
  [495, 501],
  [495, 505],
  [495, 507],
  [497, 501],
  [497, 505],
  [497, 507]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [499, 501],
  [499, 505],
  [499, 507],
  [501, 505],
  [501, 507],
  [503, 507],
  [505, 507],
  [486, 490, 494, 496, 498, 500, 506],
  [386, 390, 404, 410, 412, 414],
  [450, 454, 458, 468, 474],
  [194, 198, 202, 206, 208, 210, 212, 218, 222],
  [194, 198, 202, 210, 212, 218, 222],
  [38, 40, 48, 50, 54, 56, 384, 386, 398, 410, 412, 414],
  [32, 38, 42, 46, 48, 58],
  [386, 390, 404, 412, 414],
  [320, 330, 334, 336, 338, 346],
  [32, 40, 46, 48, 54, 56, 386, 390, 402, 410, 412, 414],
  [194, 196, 200, 206, 208, 210, 214, 216, 222, 390, 404, 410],
  [194, 198, 202, 206, 212, 218, 222],
  [196, 200, 206, 208, 210, 214, 216, 386, 390, 404, 410, 414]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [390, 404, 412, 450, 452, 456, 462, 464, 466, 470, 472, 474],
  [410, 412, 414, 484, 486, 488, 494, 496, 498, 500, 502, 504],
  [328, 332, 334, 336, 338, 342, 344, 348, 350, 490, 500, 506],
  [328, 342, 344, 384, 386, 398, 400, 402, 404, 410, 412, 414],
  [328, 332, 342, 344, 348, 350, 490, 494, 496, 498, 500, 506],
  [320, 328, 330, 334, 336, 346],
  [40, 44, 54, 56, 60, 62, 486, 490, 494, 496, 498, 506],
  [486, 490, 500, 506],
  [386, 390, 402, 404, 412, 452, 456, 462, 464, 470, 472, 474],
  [386, 390, 404, 410, 412, 452, 456, 462, 464, 466, 470, 472],
  [329],
  [487, 336, 334, 342, 344, 348, 350, 332, 338],
  [197, 206, 208, 210, 212, 218, 222],
  [206, 208, 210, 212, 218, 222, 214, 216, 386, 390, 404, 410, 414],
  [207],
  [453],
  [463],
  [223, 404, 414, 390, 386, 410],
  [217],
  [199, 410, 404, 390]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [215],
  [213, 404, 410, 390],
  [201],
  [505],
  [507, 414, 412, 410],
  [500, 486, 412, 410, 414],
  [345],
  [343],
  [391],
  [399],
  [209],
  [218, 194, 386, 404, 410, 414],
  [219, 404, 414, 410, 386],
  [413],
  [33, 410, 414, 386, 384],
  [486, 44, 56, 54, 62, 60, 40, 410, 414],
  [321, 487],
  [351],
  [331, 487],
  [487, 336, 334]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [45, 54, 40, 56, 386, 410, 414],
  [48, 54, 56, 40, 386, 410, 414],
  [55],
  [41],
  [57],
  [337, 490, 500, 506, 498, 494, 496],
  [410, 414, 44, 62, 60],
  [414, 44, 62, 60],
  [469, 404, 402, 386],
  [473],
  [455, 404, 386, 402],
  [404, 410, 474, 468, 450, 386],
  [405],
  [451, 386],
  [386],
  [49],
  [61],
  [63],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 220 then (if i < 180 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD []) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])) else (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 6),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 3, 4),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 11),
  (1, 1, 3, 12),
  (1, 1, 3, 14),
  (1, 1, 3, 15),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 13)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 5, 6),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 14),
  (1, 1, 5, 15),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 13),
  (1, 1, 7, 9),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 14),
  (1, 1, 7, 15),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 14),
  (1, 1, 8, 15),
  (1, 1, 11, 13),
  (1, 1, 12, 13),
  (1, 1, 13, 14)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 13, 15),
  (1, 6, 1, 2),
  (1, 6, 1, 3),
  (1, 6, 1, 4),
  (1, 6, 1, 7),
  (1, 6, 1, 8),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 10),
  (1, 6, 2, 13),
  (1, 6, 2, 15),
  (1, 6, 3, 4),
  (1, 6, 3, 7),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 11)
]

def keysAtPart3 : Array (Key) := #[
  (1, 6, 3, 12),
  (1, 6, 3, 15),
  (1, 6, 4, 5),
  (1, 6, 4, 8),
  (1, 6, 4, 9),
  (1, 6, 4, 10),
  (1, 6, 4, 13),
  (1, 6, 4, 15),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 7, 9),
  (1, 6, 7, 10),
  (1, 6, 7, 13),
  (1, 6, 7, 15),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 11)
]

def keysAtPart4 : Array (Key) := #[
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 8, 15),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 9, 15),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 15),
  (1, 6, 11, 13),
  (1, 6, 11, 15),
  (1, 6, 12, 13),
  (1, 6, 12, 15),
  (1, 10, 0, 4),
  (1, 10, 0, 6),
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 0, 9)
]

def keysAtPart5 : Array (Key) := #[
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 0, 14),
  (1, 10, 0, 15),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 9),
  (1, 10, 4, 13),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 14),
  (1, 10, 5, 15),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 13)
]

def keysAtPart6 : Array (Key) := #[
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 14),
  (1, 10, 7, 15),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 14),
  (1, 10, 8, 15),
  (1, 10, 11, 13),
  (1, 10, 12, 13),
  (1, 10, 13, 14),
  (1, 10, 13, 15),
  (1, 12, 0, 3),
  (1, 12, 0, 10),
  (1, 12, 1, 3),
  (1, 12, 1, 7),
  (1, 12, 1, 10),
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 1, 15)
]

def keysAtPart7 : Array (Key) := #[
  (1, 12, 3, 7),
  (1, 12, 3, 8),
  (1, 12, 3, 9),
  (1, 12, 3, 10),
  (1, 12, 3, 13),
  (1, 12, 3, 14),
  (1, 12, 3, 15),
  (1, 12, 7, 10),
  (1, 12, 7, 13),
  (1, 12, 7, 14),
  (1, 12, 7, 15),
  (1, 12, 9, 10),
  (1, 12, 9, 15),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 15),
  (1, 12, 13, 14),
  (1, 12, 13, 15),
  (1, 12, 14, 15),
  (1, 14, 1, 2)
]

def keysAtPart8 : Array (Key) := #[
  (1, 14, 1, 3),
  (1, 14, 1, 4),
  (1, 14, 1, 7),
  (1, 14, 1, 8),
  (1, 14, 1, 10),
  (1, 14, 1, 11),
  (1, 14, 1, 12),
  (1, 14, 1, 13),
  (1, 14, 2, 3),
  (1, 14, 2, 5),
  (1, 14, 2, 10),
  (1, 14, 2, 13),
  (1, 14, 3, 4),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 3, 11),
  (1, 14, 3, 12),
  (1, 14, 3, 13),
  (1, 14, 4, 5)
]

def keysAtPart9 : Array (Key) := #[
  (1, 14, 4, 10),
  (1, 14, 4, 13),
  (1, 14, 5, 7),
  (1, 14, 5, 8),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 7, 10),
  (1, 14, 7, 13),
  (1, 14, 8, 10),
  (1, 14, 8, 13),
  (1, 14, 9, 10),
  (1, 14, 9, 13),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (1, 14, 11, 13),
  (1, 14, 12, 13),
  (1, 15, 2, 5),
  (1, 15, 2, 13),
  (1, 15, 3, 5)
]

def keysAtPart10 : Array (Key) := #[
  (1, 15, 3, 7),
  (1, 15, 3, 8),
  (1, 15, 3, 9),
  (1, 15, 3, 10),
  (1, 15, 3, 12),
  (1, 15, 3, 13),
  (1, 15, 4, 5),
  (1, 15, 4, 13),
  (1, 15, 5, 7),
  (1, 15, 5, 8),
  (1, 15, 5, 9),
  (1, 15, 5, 10),
  (1, 15, 5, 11),
  (1, 15, 5, 12),
  (1, 15, 7, 10),
  (1, 15, 7, 12),
  (1, 15, 7, 13),
  (1, 15, 8, 10),
  (1, 15, 8, 12),
  (1, 15, 8, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 15, 9, 10),
  (1, 15, 9, 12),
  (1, 15, 9, 13),
  (1, 15, 10, 12),
  (1, 15, 10, 13),
  (1, 15, 11, 13),
  (1, 15, 12, 13),
  (2, 10155, 0, 0),
  (2, 58474, 0, 0),
  (2, 42027, 0, 0),
  (2, 59307, 0, 0),
  (2, 58923, 0, 0),
  (2, 57571, 0, 0),
  (2, 9645, 0, 0),
  (2, 50282, 0, 0),
  (2, 9133, 0, 0),
  (2, 57962, 0, 0),
  (2, 9320, 0, 0),
  (2, 58539, 0, 0),
  (2, 42090, 0, 0)
]

def keysAtPart12 : Array (Key) := #[
  (2, 17512, 0, 0),
  (2, 57440, 0, 0),
  (2, 9251, 0, 0),
  (2, 59363, 0, 0),
  (2, 10147, 0, 0),
  (2, 8637, 0, 0),
  (2, 9131, 0, 0),
  (2, 9259, 0, 0),
  (2, 18026, 0, 0),
  (2, 25706, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(95, 321), (104, 331), (105, 335), (106, 337), (107, 339), (108, 347), (235, 0)],
  [(250, 329), (199, 491), (203, 501), (205, 507), (242, 0)],
  [(41, 195), (50, 199), (51, 203), (230, 0)],
  [(252, 197), (239, 200), (43, 195), (55, 199), (62, 203), (230, 0)],
  [(44, 195), (56, 199), (68, 203), (73, 211), (74, 213), (75, 219), (76, 223), (231, 0)],
  [(159, 451), (168, 455), (169, 459), (170, 469), (171, 475), (229, 0)],
  [(162, 451), (173, 455), (182, 459), (186, 469), (187, 475), (229, 0)],
  [(254, 207), (54, 197), (67, 201), (82, 209), (87, 211), (92, 215), (94, 217), (239, 0)],
  [(254, 207), (49, 195), (60, 199), (72, 203), (80, 209), (85, 211), (89, 213), (93, 219), (94, 223), (230, 0)],
  [(254, 207), (258, 217), (42, 195), (50, 197), (55, 201), (57, 209), (58, 211), (59, 215), (61, 223), (237, 0)],
  [(254, 207), (48, 195), (59, 199), (71, 203), (79, 209), (84, 211), (88, 213), (91, 219), (92, 223), (230, 0)],
  [(254, 207), (258, 217), (260, 215), (47, 195), (52, 197), (65, 201), (78, 209), (83, 211), (90, 223), (237, 0)],
  [(254, 207), (43, 195), (55, 199), (62, 203), (63, 209), (64, 211), (65, 213), (66, 219), (67, 223), (230, 0)],
  [(204, 487), (213, 491), (215, 495), (218, 497), (221, 499), (223, 501), (226, 507), (227, 0)],
  [(263, 505), (198, 485), (205, 487), (207, 489), (216, 495), (219, 497), (222, 499), (224, 501), (225, 503), (241, 0)],
  [(263, 505), (264, 507), (247, 490), (197, 485), (206, 489), (208, 495), (209, 497), (210, 499), (212, 503), (241, 0)],
  [(250, 329), (101, 321), (114, 331), (121, 335), (125, 337), (129, 347), (245, 0)],
  [(250, 329), (100, 321), (113, 331), (120, 335), (124, 337), (128, 347), (245, 0)],
  [(250, 329), (266, 345), (267, 343), (132, 385), (134, 387), (140, 399), (141, 401), (142, 403), (143, 405), (144, 411), (145, 413), (146, 415), (243, 0)],
  [(268, 391), (135, 387), (147, 405), (148, 411), (149, 413), (150, 415), (228, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(45, 195), (57, 199), (69, 203), (77, 211), (78, 213), (81, 219), (82, 223), (231, 0)],
  [(254, 207), (258, 217), (260, 215), (268, 391), (270, 209), (257, 223), (259, 199), (261, 213), (238, 202), (253, 210), (70, 0)],
  [(254, 207), (258, 217), (260, 215), (262, 201), (268, 391), (270, 209), (53, 197), (86, 211), (239, 0)],
  [(254, 207), (258, 217), (260, 215), (268, 391), (270, 209), (138, 387), (154, 405), (156, 411), (158, 415), (261, 213), (257, 223), (272, 219), (253, 210), (271, 194), (46, 0)],
  [(269, 399), (273, 413), (0, 39), (1, 41), (3, 49), (4, 51), (5, 55), (6, 57), (232, 0)],
  [(273, 413), (264, 507), (265, 500), (211, 491), (214, 495), (217, 497), (220, 499), (246, 0)],
  [(266, 345), (267, 343), (96, 333), (97, 335), (98, 337), (99, 339), (102, 349), (103, 351), (251, 0)],
  [(250, 329), (103, 321), (116, 331), (123, 335), (127, 337), (131, 347), (245, 0)],
  [(266, 345), (267, 343), (277, 351), (109, 333), (110, 335), (111, 337), (112, 339), (115, 349), (251, 0)],
  [(250, 329), (266, 345), (267, 343), (277, 351), (199, 491), (200, 495), (201, 497), (202, 499), (203, 501), (205, 507), (276, 321), (278, 331), (245, 346), (119, 333), (130, 349), (244, 0)],
  [(2, 33), (10, 39), (20, 43), (25, 47), (26, 49), (27, 59), (233, 0)],
  [(268, 391), (269, 399), (273, 413), (228, 404), (133, 385), (151, 403), (274, 33), (236, 46), (11, 39), (28, 51), (232, 0)],
  [(5, 33), (12, 39), (21, 43), (29, 47), (33, 49), (37, 59), (233, 0)],
  [(1, 33), (9, 39), (16, 43), (17, 47), (18, 49), (19, 59), (233, 0)],
  [(6, 33), (13, 39), (22, 43), (30, 47), (34, 49), (38, 59), (233, 0)],
  [(250, 329), (266, 345), (267, 343), (277, 351), (118, 333), (126, 349), (244, 0)],
  [(250, 329), (266, 345), (267, 343), (273, 413), (277, 351), (282, 55), (283, 41), (284, 57), (264, 507), (275, 486), (199, 491), (200, 495), (201, 497), (202, 499), (203, 501), (285, 337), (279, 334), (117, 333), (122, 349), (244, 0)],
  [(268, 391), (273, 413), (286, 410), (137, 387), (153, 405), (234, 0)],
  [(255, 453), (256, 463), (268, 391), (273, 413), (164, 451), (180, 457), (188, 465), (190, 467), (192, 471), (193, 473), (194, 475), (240, 0)],
  [(166, 451), (177, 455), (185, 459), (193, 469), (196, 475), (229, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(255, 453), (256, 463), (268, 391), (273, 413), (289, 473), (160, 451), (172, 457), (174, 465), (175, 467), (176, 471), (178, 475), (240, 0)],
  [(255, 453), (256, 463), (268, 391), (273, 413), (289, 473), (228, 414), (152, 403), (290, 455), (229, 458), (179, 457), (183, 465), (184, 471), (248, 0)],
  [(282, 55), (283, 41), (284, 57), (136, 387), (153, 411), (155, 415), (280, 45), (281, 48), (35, 61), (36, 63), (286, 0)],
  [(255, 453), (256, 463), (268, 391), (273, 413), (289, 473), (292, 405), (161, 457), (163, 465), (165, 471), (167, 475), (234, 414), (248, 402), (152, 0)],
  [(255, 453), (256, 463), (268, 391), (273, 413), (289, 473), (292, 405), (293, 451), (234, 414), (152, 403), (157, 411), (288, 469), (291, 474), (181, 457), (189, 465), (191, 467), (195, 471), (249, 0)],
  [(294, 386), (26, 45), (35, 61), (36, 63), (139, 415), (287, 0)],
  [(295, 49), (7, 33), (14, 39), (23, 43), (31, 47), (39, 59), (233, 0)],
  [(295, 49), (8, 33), (15, 39), (24, 43), (32, 47), (40, 59), (233, 0)],
  [(294, 386), (295, 49), (296, 61), (297, 63), (137, 411), (139, 415), (286, 44), (2, 33), (10, 39), (20, 43), (25, 47), (27, 59), (233, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 270 then hintsAtPart0[i-250]?.getD [] else (if i < 290 then hintsAtPart1[i-270]?.getD [] else hintsAtPart2[i-290]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (250+i)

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
theorem allSeedsChunk240 : (List.range' 240 10).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 250) : testSeed i = true := by
  have partition : List.range 250 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 10) := by decide +kernel
  have all : (List.range 250).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240]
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
theorem allRupChunk48 : (List.range' 48 1).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 49) : testRup i = true := by
  have partition : List.range 49 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 1) := by decide +kernel
  have all : (List.range 49).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 250 298 allSeeds
  · intro j lo hi
    have check := allRup (j-250) (by omega)
    have e : 250+(j-250) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30918_aux

theorem PEqualNP.Outside.L_lib_30918 :
    let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6], [0, 6], [0, 15], [0, 1]]
    ∀ M : List (List ℕ), M.length = 16 →
      (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 11 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30918_aux.verified M hM
