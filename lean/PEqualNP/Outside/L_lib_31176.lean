import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31176_aux
def base : List (List ℕ) := [[3, 4], [5, 6], [7, 8], [1, 2, 4], [1, 2], [0, 2, 6], [0, 2], [0, 1, 8, 9], [0, 1, 9, 10], [0, 1, 10, 11], [0, 1, 11, 12], [0, 1, 12, 13], [0, 1, 13, 14], [0, 1, 14, 15], [0, 1, 15, 16], [0, 1, 16, 17], [0, 1, 17, 18], [0, 1, 18, 19], [0, 1, 19, 20], [0, 1, 20, 21], [0, 1, 21, 22], [0, 1, 22, 23], [0, 1, 23, 24], [0, 1, 24, 25], [0, 1, 25, 26], [0, 1, 26, 27], [0, 1, 27, 28], [0, 1, 28, 29], [0, 1, 29, 30], [0, 1, 30], [0, 1]]
def n : ℕ := 31
def s : ℕ := 19
def t : ℕ := 22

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
  [255, 261],
  [255, 265],
  [255, 287],
  [255, 289],
  [255, 295],
  [255, 297],
  [255, 299],
  [255, 301],
  [255, 303],
  [259, 261],
  [259, 265],
  [259, 287],
  [259, 289],
  [259, 295],
  [259, 297],
  [259, 299],
  [259, 301],
  [259, 303],
  [261, 263],
  [261, 265]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [261, 267],
  [261, 269],
  [261, 271],
  [261, 273],
  [261, 275],
  [261, 277],
  [261, 279],
  [261, 281],
  [261, 283],
  [261, 285],
  [261, 291],
  [261, 293],
  [261, 305],
  [261, 307],
  [263, 265],
  [263, 287],
  [263, 289],
  [263, 295],
  [263, 297],
  [263, 299]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [263, 301],
  [263, 303],
  [265, 267],
  [265, 269],
  [265, 271],
  [265, 273],
  [265, 275],
  [265, 277],
  [265, 279],
  [265, 281],
  [265, 283],
  [265, 285],
  [265, 287],
  [265, 291],
  [265, 293],
  [265, 295],
  [265, 297],
  [265, 299],
  [265, 301],
  [265, 303]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [265, 305],
  [265, 307],
  [265, 309],
  [267, 287],
  [267, 289],
  [267, 295],
  [267, 297],
  [267, 299],
  [267, 301],
  [267, 303],
  [269, 287],
  [269, 289],
  [269, 295],
  [269, 297],
  [269, 299],
  [269, 301],
  [269, 303],
  [271, 287],
  [271, 289],
  [271, 295]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [271, 297],
  [271, 299],
  [271, 301],
  [271, 303],
  [273, 287],
  [273, 289],
  [273, 295],
  [273, 297],
  [273, 299],
  [273, 301],
  [273, 303],
  [275, 287],
  [275, 289],
  [275, 295],
  [275, 297],
  [275, 299],
  [275, 301],
  [275, 303],
  [277, 287],
  [277, 289]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [277, 295],
  [277, 297],
  [277, 299],
  [277, 301],
  [277, 303],
  [279, 287],
  [279, 289],
  [279, 295],
  [279, 297],
  [279, 299],
  [279, 301],
  [279, 303],
  [281, 287],
  [281, 289],
  [281, 295],
  [281, 297],
  [281, 299],
  [281, 301],
  [281, 303],
  [283, 287]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [283, 289],
  [283, 295],
  [283, 297],
  [283, 299],
  [283, 301],
  [283, 303],
  [285, 287],
  [285, 289],
  [285, 295],
  [285, 297],
  [285, 299],
  [285, 301],
  [285, 303],
  [287, 291],
  [287, 293],
  [287, 305],
  [287, 307],
  [289, 291],
  [289, 293],
  [289, 305]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [289, 307],
  [291, 295],
  [291, 297],
  [291, 299],
  [291, 301],
  [291, 303],
  [293, 295],
  [293, 297],
  [293, 299],
  [293, 301],
  [293, 303],
  [295, 305],
  [295, 307],
  [297, 305],
  [297, 307],
  [299, 305],
  [299, 307],
  [301, 305],
  [301, 307],
  [303, 305]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [303, 307],
  [260, 264, 286, 288, 294, 296, 298, 300, 302],
  [254, 258, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 290, 292, 304, 306],
  [260, 262, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 290, 292, 294, 296, 298, 300, 302, 304, 306, 308],
  [267, 286, 288, 294, 296, 298, 300, 302],
  [291],
  [265, 266, 260, 294, 296, 298, 300, 302],
  [266, 302, 286, 294, 296, 298, 300, 260],
  [302, 300, 294, 296, 298, 286, 260],
  [303],
  [287],
  [261],
  [295],
  [255],
  [301],
  [259],
  [299],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 4, 3, 6),
  (1, 4, 3, 8),
  (1, 4, 3, 19),
  (1, 4, 3, 20),
  (1, 4, 3, 23),
  (1, 4, 3, 24),
  (1, 4, 3, 25),
  (1, 4, 3, 26),
  (1, 4, 3, 27),
  (1, 4, 5, 6),
  (1, 4, 5, 8),
  (1, 4, 5, 19),
  (1, 4, 5, 20),
  (1, 4, 5, 23),
  (1, 4, 5, 24),
  (1, 4, 5, 25),
  (1, 4, 5, 26),
  (1, 4, 5, 27),
  (1, 4, 6, 7),
  (1, 4, 6, 8)
]

def keysAtPart1 : Array (Key) := #[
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
  (1, 4, 6, 21),
  (1, 4, 6, 22),
  (1, 4, 6, 28),
  (1, 4, 6, 29),
  (1, 4, 7, 8),
  (1, 4, 7, 19),
  (1, 4, 7, 20),
  (1, 4, 7, 23),
  (1, 4, 7, 24),
  (1, 4, 7, 25)
]

def keysAtPart2 : Array (Key) := #[
  (1, 4, 7, 26),
  (1, 4, 7, 27),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 8, 14),
  (1, 4, 8, 15),
  (1, 4, 8, 16),
  (1, 4, 8, 17),
  (1, 4, 8, 18),
  (1, 4, 8, 19),
  (1, 4, 8, 21),
  (1, 4, 8, 22),
  (1, 4, 8, 23),
  (1, 4, 8, 24),
  (1, 4, 8, 25),
  (1, 4, 8, 26),
  (1, 4, 8, 27)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 8, 28),
  (1, 4, 8, 29),
  (1, 4, 8, 30),
  (1, 4, 9, 19),
  (1, 4, 9, 20),
  (1, 4, 9, 23),
  (1, 4, 9, 24),
  (1, 4, 9, 25),
  (1, 4, 9, 26),
  (1, 4, 9, 27),
  (1, 4, 10, 19),
  (1, 4, 10, 20),
  (1, 4, 10, 23),
  (1, 4, 10, 24),
  (1, 4, 10, 25),
  (1, 4, 10, 26),
  (1, 4, 10, 27),
  (1, 4, 11, 19),
  (1, 4, 11, 20),
  (1, 4, 11, 23)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 11, 24),
  (1, 4, 11, 25),
  (1, 4, 11, 26),
  (1, 4, 11, 27),
  (1, 4, 12, 19),
  (1, 4, 12, 20),
  (1, 4, 12, 23),
  (1, 4, 12, 24),
  (1, 4, 12, 25),
  (1, 4, 12, 26),
  (1, 4, 12, 27),
  (1, 4, 13, 19),
  (1, 4, 13, 20),
  (1, 4, 13, 23),
  (1, 4, 13, 24),
  (1, 4, 13, 25),
  (1, 4, 13, 26),
  (1, 4, 13, 27),
  (1, 4, 14, 19),
  (1, 4, 14, 20)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 14, 23),
  (1, 4, 14, 24),
  (1, 4, 14, 25),
  (1, 4, 14, 26),
  (1, 4, 14, 27),
  (1, 4, 15, 19),
  (1, 4, 15, 20),
  (1, 4, 15, 23),
  (1, 4, 15, 24),
  (1, 4, 15, 25),
  (1, 4, 15, 26),
  (1, 4, 15, 27),
  (1, 4, 16, 19),
  (1, 4, 16, 20),
  (1, 4, 16, 23),
  (1, 4, 16, 24),
  (1, 4, 16, 25),
  (1, 4, 16, 26),
  (1, 4, 16, 27),
  (1, 4, 17, 19)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 17, 20),
  (1, 4, 17, 23),
  (1, 4, 17, 24),
  (1, 4, 17, 25),
  (1, 4, 17, 26),
  (1, 4, 17, 27),
  (1, 4, 18, 19),
  (1, 4, 18, 20),
  (1, 4, 18, 23),
  (1, 4, 18, 24),
  (1, 4, 18, 25),
  (1, 4, 18, 26),
  (1, 4, 18, 27),
  (1, 4, 19, 21),
  (1, 4, 19, 22),
  (1, 4, 19, 28),
  (1, 4, 19, 29),
  (1, 4, 20, 21),
  (1, 4, 20, 22),
  (1, 4, 20, 28)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 20, 29),
  (1, 4, 21, 23),
  (1, 4, 21, 24),
  (1, 4, 21, 25),
  (1, 4, 21, 26),
  (1, 4, 21, 27),
  (1, 4, 22, 23),
  (1, 4, 22, 24),
  (1, 4, 22, 25),
  (1, 4, 22, 26),
  (1, 4, 22, 27),
  (1, 4, 23, 28),
  (1, 4, 23, 29),
  (1, 4, 24, 28),
  (1, 4, 24, 29),
  (1, 4, 25, 28),
  (1, 4, 25, 29),
  (1, 4, 26, 28),
  (1, 4, 26, 29),
  (1, 4, 27, 28)
]

def keysAtPart8 : Array (Key) := #[
  (1, 4, 27, 29),
  (2, 261620038, 0, 0),
  (2, 1335361617, 0, 0),
  (2, 1573177, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(20, 261), (42, 265), (161, 0)],
  [(30, 261), (53, 265), (133, 287), (137, 289), (141, 295), (142, 297), (143, 299), (144, 301), (145, 303), (161, 0)],
  [(165, 291), (34, 263), (43, 269), (44, 271), (45, 273), (46, 275), (47, 277), (48, 279), (49, 281), (50, 283), (51, 285), (54, 293), (60, 305), (61, 307), (62, 309), (163, 0)],
  [(165, 291), (166, 265), (161, 288), (3, 255), (12, 259), (36, 263), (71, 269), (78, 271), (85, 273), (92, 275), (99, 277), (106, 279), (113, 281), (120, 283), (127, 285), (138, 293), (139, 305), (140, 307), (162, 0)],
  [(167, 266), (64, 289), (164, 0)],
  [(165, 291), (8, 255), (17, 259), (41, 263), (59, 265), (69, 267), (76, 269), (83, 271), (90, 273), (97, 275), (104, 277), (111, 279), (118, 281), (125, 283), (132, 285), (150, 293), (159, 305), (160, 307), (162, 0)],
  [(165, 291), (2, 255), (11, 259), (35, 263), (52, 265), (63, 267), (70, 269), (77, 271), (84, 273), (91, 275), (98, 277), (105, 279), (112, 281), (119, 283), (126, 285), (134, 293), (135, 305), (136, 307), (162, 0)],
  [(165, 291), (0, 255), (9, 259), (18, 263), (19, 265), (20, 267), (21, 269), (22, 271), (23, 273), (24, 275), (25, 277), (26, 279), (27, 281), (28, 283), (29, 285), (31, 293), (32, 305), (33, 307), (162, 0)],
  [(165, 291), (4, 255), (13, 259), (37, 263), (55, 265), (65, 267), (72, 269), (79, 271), (86, 273), (93, 275), (100, 277), (107, 279), (114, 281), (121, 283), (128, 285), (146, 293), (151, 305), (152, 307), (162, 0)],
  [(169, 303), (170, 287), (171, 261), (172, 295), (1, 265), (3, 289), (5, 297), (6, 299), (7, 301), (161, 0)],
  [(165, 291), (173, 255), (16, 259), (40, 263), (58, 265), (68, 267), (75, 269), (82, 271), (89, 273), (96, 275), (103, 277), (110, 279), (117, 281), (124, 283), (131, 285), (149, 293), (157, 305), (158, 307), (162, 0)],
  [(169, 303), (170, 287), (171, 261), (172, 295), (174, 301), (10, 265), (12, 289), (14, 297), (15, 299), (161, 0)],
  [(165, 291), (173, 255), (175, 259), (39, 263), (57, 265), (67, 267), (74, 269), (81, 271), (88, 273), (95, 275), (102, 277), (109, 279), (116, 281), (123, 283), (130, 285), (148, 293), (155, 305), (156, 307), (162, 0)],
  [(165, 291), (169, 303), (170, 287), (171, 261), (172, 295), (173, 255), (174, 301), (175, 259), (176, 299), (168, 296), (38, 263), (56, 265), (66, 267), (73, 269), (80, 271), (87, 273), (94, 275), (101, 277), (108, 279), (115, 281), (122, 283), (129, 285), (147, 293), (153, 305), (154, 307), (162, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  hintsAtPart0[i-164]?.getD []

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (164+i)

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
theorem allSeedsChunk160 : (List.range' 160 4).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 164) : testSeed i = true := by
  have partition : List.range 164 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 4) := by decide +kernel
  have all : (List.range 164).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 2).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 14) : testRup i = true := by
  have partition : List.range 14 = (List.range' 0 12) ++ (List.range' 12 2) := by decide +kernel
  have all : (List.range 14).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 164 177 allSeeds
  · intro j lo hi
    have check := allRup (j-164) (by omega)
    have e : 164+(j-164) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31176_aux

theorem PEqualNP.Outside.L_lib_31176 :
    let N : List (List ℕ) := [[3, 4], [5, 6], [7, 8], [1, 2, 4], [1, 2], [0, 2, 6], [0, 2], [0, 1, 8, 9], [0, 1, 9, 10], [0, 1, 10, 11], [0, 1, 11, 12], [0, 1, 12, 13], [0, 1, 13, 14], [0, 1, 14, 15], [0, 1, 15, 16], [0, 1, 16, 17], [0, 1, 17, 18], [0, 1, 18, 19], [0, 1, 19, 20], [0, 1, 20, 21], [0, 1, 21, 22], [0, 1, 22, 23], [0, 1, 23, 24], [0, 1, 24, 25], [0, 1, 25, 26], [0, 1, 26, 27], [0, 1, 27, 28], [0, 1, 28, 29], [0, 1, 29, 30], [0, 1, 30], [0, 1]]
    ∀ M : List (List ℕ), M.length = 31 →
      (∀ v : ℕ, v < 31 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 31 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 19 ∧ q 0 = 22 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31176_aux.verified M hM
