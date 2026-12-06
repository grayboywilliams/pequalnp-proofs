import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30911_aux
def base : List (List ℕ) := [[1, 11], [2, 12], [13, 14], [4, 5], [5, 6], [6, 7], [7, 15], [8, 9], [9, 10], [0, 10], [0, 16], [1, 2], [2, 3], [3, 4, 14], [3, 4], [7, 8], [0, 1]]
def n : ℕ := 17
def s : ℕ := 4
def t : ℕ := 12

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
  [5, 7],
  [5, 13],
  [5, 17],
  [5, 21],
  [5, 25],
  [5, 27],
  [5, 31],
  [5, 33],
  [7, 9],
  [7, 13],
  [7, 17],
  [7, 21],
  [7, 29],
  [7, 31],
  [7, 33],
  [9, 25],
  [9, 27],
  [13, 25],
  [13, 27],
  [17, 25]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [17, 27],
  [21, 25],
  [21, 27],
  [25, 29],
  [25, 31],
  [25, 33],
  [27, 29],
  [27, 31],
  [27, 33],
  [103, 107],
  [103, 115],
  [103, 119],
  [103, 123],
  [103, 125],
  [103, 129],
  [103, 131],
  [103, 133],
  [103, 135],
  [107, 115],
  [107, 117]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [107, 119],
  [107, 121],
  [107, 123],
  [107, 125],
  [107, 131],
  [107, 133],
  [107, 135],
  [115, 117],
  [115, 121],
  [115, 125],
  [115, 129],
  [117, 119],
  [117, 121],
  [117, 123],
  [117, 125],
  [117, 129],
  [117, 131],
  [117, 133],
  [117, 135],
  [119, 121]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [119, 125],
  [121, 123],
  [121, 125],
  [121, 129],
  [121, 131],
  [121, 133],
  [121, 135],
  [123, 125],
  [125, 129],
  [125, 131],
  [125, 133],
  [125, 135],
  [129, 131],
  [171, 175],
  [171, 179],
  [171, 187],
  [171, 189],
  [171, 191],
  [171, 193],
  [171, 197]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [171, 199],
  [171, 201],
  [173, 175],
  [173, 179],
  [173, 193],
  [173, 199],
  [175, 177],
  [175, 179],
  [175, 187],
  [175, 189],
  [175, 191],
  [175, 195],
  [175, 199],
  [175, 201],
  [175, 203],
  [177, 179],
  [177, 193],
  [177, 199],
  [179, 187],
  [179, 189]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [179, 191],
  [179, 193],
  [179, 195],
  [179, 197],
  [179, 201],
  [179, 203],
  [187, 193],
  [187, 199],
  [189, 191],
  [189, 193],
  [189, 197],
  [189, 199],
  [189, 201],
  [191, 193],
  [191, 199],
  [193, 195],
  [193, 199],
  [193, 201],
  [193, 203],
  [195, 199]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [197, 199],
  [199, 201],
  [199, 203],
  [239, 243],
  [239, 247],
  [239, 251],
  [239, 261],
  [239, 265],
  [239, 267],
  [239, 269],
  [241, 243],
  [241, 247],
  [241, 251],
  [241, 261],
  [241, 265],
  [241, 267],
  [241, 269],
  [243, 245],
  [243, 247],
  [243, 249]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [243, 251],
  [243, 259],
  [243, 263],
  [243, 269],
  [243, 271],
  [245, 247],
  [245, 251],
  [245, 261],
  [245, 269],
  [247, 249],
  [247, 259],
  [247, 261],
  [247, 263],
  [247, 265],
  [247, 271],
  [249, 251],
  [249, 261],
  [249, 265],
  [249, 267],
  [249, 269]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [251, 259],
  [251, 263],
  [251, 265],
  [251, 271],
  [259, 261],
  [259, 265],
  [259, 267],
  [259, 269],
  [261, 263],
  [261, 269],
  [261, 271],
  [263, 265],
  [263, 267],
  [263, 269],
  [265, 267],
  [265, 269],
  [265, 271],
  [267, 271],
  [269, 271],
  [309, 311]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [309, 315],
  [309, 319],
  [309, 323],
  [309, 329],
  [309, 333],
  [309, 335],
  [309, 337],
  [311, 313],
  [311, 317],
  [311, 321],
  [311, 331],
  [311, 339],
  [313, 315],
  [313, 319],
  [313, 323],
  [313, 329],
  [313, 333],
  [313, 335],
  [313, 337],
  [315, 317]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [315, 321],
  [315, 331],
  [315, 339],
  [317, 319],
  [317, 323],
  [317, 329],
  [317, 333],
  [317, 335],
  [317, 337],
  [319, 321],
  [319, 331],
  [319, 339],
  [321, 323],
  [321, 329],
  [321, 333],
  [321, 335],
  [321, 337],
  [323, 331],
  [323, 339],
  [329, 331]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [329, 339],
  [331, 333],
  [331, 335],
  [331, 337],
  [333, 339],
  [335, 339],
  [337, 339],
  [381, 383],
  [381, 387],
  [381, 391],
  [381, 395],
  [381, 403],
  [381, 405],
  [381, 407],
  [383, 399],
  [383, 401],
  [387, 399],
  [387, 401],
  [391, 399],
  [391, 401]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [395, 399],
  [395, 401],
  [399, 403],
  [399, 405],
  [399, 407],
  [401, 403],
  [401, 405],
  [401, 407],
  [310, 314, 318, 322, 328, 332, 334, 336, 338],
  [382, 386, 390, 394, 402, 404, 406],
  [310, 314, 318, 322, 328, 332, 334, 336],
  [242, 246, 250, 260, 264, 266, 268, 308, 312, 316, 320, 330, 338],
  [106, 116, 128, 130, 238, 240, 244, 250, 258, 260, 262, 268, 270],
  [174, 178, 186, 188, 192, 196, 198, 200, 308, 312, 316, 330, 338],
  [174, 178, 192, 196, 198, 200, 238, 240, 244, 248, 258, 262, 270],
  [238, 240, 242, 246, 250, 258, 260, 264, 268, 270],
  [106, 124, 128, 130, 170, 172, 176, 186, 188, 190, 194, 200, 202],
  [6, 12, 16, 20, 24, 30, 32, 102, 106, 116, 120, 128, 130],
  [4, 6, 24, 26, 102, 114, 116, 118, 120, 122, 130, 132, 134],
  [102, 106, 114, 116, 120, 124, 130, 132]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [4, 8, 12, 16, 20, 28, 30, 32],
  [102, 106, 114, 116, 120, 124, 130],
  [170, 174, 178, 188, 192, 198],
  [130, 170, 172, 174, 176, 186, 188, 190, 192, 194, 196, 200, 202],
  [178, 198, 238, 240, 242, 244, 248, 258, 260, 262, 264, 268, 270],
  [114, 116, 130, 132, 238, 240, 242, 244, 258, 260, 262, 264, 270],
  [238, 240, 242, 246, 250, 258, 260, 266, 268, 270],
  [102, 114, 116, 118, 120, 122, 124, 130, 132, 134, 380, 398, 400],
  [102, 106, 116, 120, 124, 128],
  [131],
  [247, 116, 114, 132],
  [313],
  [317],
  [115],
  [133],
  [269, 116],
  [321],
  [331],
  [259, 338, 308],
  [179]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [199],
  [251, 264, 258, 260, 242, 268, 270],
  [238, 240, 242, 258, 260, 264, 268, 270],
  [239, 264, 260, 268, 242, 250, 308, 338],
  [264, 242, 260, 268, 308, 338, 270],
  [242, 268, 260, 270, 308, 338],
  [117, 188, 172, 176, 186, 170, 190, 194, 200, 202],
  [381],
  [106, 116, 258, 268, 244, 240, 250, 260, 262, 238, 270],
  [401],
  [399],
  [339],
  [309],
  [191],
  [175, 117],
  [188, 170, 117],
  [171],
  [4, 16, 8, 6, 26, 102, 116, 118, 120, 122, 134],
  [27],
  [135]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [7],
  [123],
  [119],
  [4, 116, 102, 120],
  [116, 102, 120],
  [249],
  [261, 174, 192, 196, 200],
  [263],
  [243, 174, 196, 200, 192],
  [117, 260, 270],
  [260, 270],
  [121, 202, 188, 172, 176, 194, 200, 186],
  [193],
  [188, 200, 120],
  [200, 120],
  [201],
  [188],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 6),
  (1, 0, 2, 8),
  (1, 0, 2, 10),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 2, 15),
  (1, 0, 2, 16),
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 10),
  (1, 0, 3, 14),
  (1, 0, 3, 15),
  (1, 0, 3, 16),
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 6, 12),
  (1, 0, 6, 13),
  (1, 0, 8, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 8, 13),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 12, 14),
  (1, 0, 12, 15),
  (1, 0, 12, 16),
  (1, 0, 13, 14),
  (1, 0, 13, 15),
  (1, 0, 13, 16),
  (1, 3, 0, 2),
  (1, 3, 0, 6),
  (1, 3, 0, 8),
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 0, 13),
  (1, 3, 0, 14),
  (1, 3, 0, 15),
  (1, 3, 0, 16),
  (1, 3, 2, 6),
  (1, 3, 2, 7)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 14),
  (1, 3, 2, 15),
  (1, 3, 2, 16),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 6, 13),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 7, 15),
  (1, 3, 7, 16),
  (1, 3, 8, 9)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 8, 11),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 13),
  (1, 3, 9, 14),
  (1, 3, 9, 15),
  (1, 3, 9, 16),
  (1, 3, 10, 11),
  (1, 3, 11, 13),
  (1, 3, 11, 14),
  (1, 3, 11, 15),
  (1, 3, 11, 16),
  (1, 3, 13, 14),
  (1, 5, 0, 2),
  (1, 5, 0, 4),
  (1, 5, 0, 8),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 13)
]

def keysAtPart4 : Array (Key) := #[
  (1, 5, 0, 14),
  (1, 5, 0, 15),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 11),
  (1, 5, 1, 14),
  (1, 5, 2, 3),
  (1, 5, 2, 4),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 12),
  (1, 5, 2, 14),
  (1, 5, 2, 15),
  (1, 5, 2, 16),
  (1, 5, 3, 4),
  (1, 5, 3, 11),
  (1, 5, 3, 14),
  (1, 5, 4, 8),
  (1, 5, 4, 9)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 15),
  (1, 5, 4, 16),
  (1, 5, 8, 11),
  (1, 5, 8, 14),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 9, 15),
  (1, 5, 10, 11),
  (1, 5, 10, 14),
  (1, 5, 11, 12),
  (1, 5, 11, 14),
  (1, 5, 11, 15),
  (1, 5, 11, 16),
  (1, 5, 12, 14)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 13, 14),
  (1, 5, 14, 15),
  (1, 5, 14, 16),
  (1, 7, 0, 2),
  (1, 7, 0, 4),
  (1, 7, 0, 6),
  (1, 7, 0, 11),
  (1, 7, 0, 13),
  (1, 7, 0, 14),
  (1, 7, 0, 15),
  (1, 7, 1, 2),
  (1, 7, 1, 4),
  (1, 7, 1, 6),
  (1, 7, 1, 11),
  (1, 7, 1, 13),
  (1, 7, 1, 14),
  (1, 7, 1, 15),
  (1, 7, 2, 3),
  (1, 7, 2, 4),
  (1, 7, 2, 5)
]

def keysAtPart7 : Array (Key) := #[
  (1, 7, 2, 6),
  (1, 7, 2, 10),
  (1, 7, 2, 12),
  (1, 7, 2, 15),
  (1, 7, 2, 16),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 11),
  (1, 7, 3, 15),
  (1, 7, 4, 5),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 4, 16),
  (1, 7, 5, 6),
  (1, 7, 5, 11),
  (1, 7, 5, 13),
  (1, 7, 5, 14),
  (1, 7, 5, 15)
]

def keysAtPart8 : Array (Key) := #[
  (1, 7, 6, 10),
  (1, 7, 6, 12),
  (1, 7, 6, 13),
  (1, 7, 6, 16),
  (1, 7, 10, 11),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 10, 15),
  (1, 7, 11, 12),
  (1, 7, 11, 15),
  (1, 7, 11, 16),
  (1, 7, 12, 13),
  (1, 7, 12, 14),
  (1, 7, 12, 15),
  (1, 7, 13, 14),
  (1, 7, 13, 15),
  (1, 7, 13, 16),
  (1, 7, 14, 16),
  (1, 7, 15, 16),
  (1, 9, 1, 2)
]

def keysAtPart9 : Array (Key) := #[
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 11),
  (1, 9, 1, 13),
  (1, 9, 1, 14),
  (1, 9, 1, 15),
  (1, 9, 2, 3),
  (1, 9, 2, 5),
  (1, 9, 2, 7),
  (1, 9, 2, 12),
  (1, 9, 2, 16),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 11),
  (1, 9, 3, 13),
  (1, 9, 3, 14),
  (1, 9, 3, 15),
  (1, 9, 4, 5)
]

def keysAtPart10 : Array (Key) := #[
  (1, 9, 4, 7),
  (1, 9, 4, 12),
  (1, 9, 4, 16),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 11),
  (1, 9, 5, 13),
  (1, 9, 5, 14),
  (1, 9, 5, 15),
  (1, 9, 6, 7),
  (1, 9, 6, 12),
  (1, 9, 6, 16),
  (1, 9, 7, 8),
  (1, 9, 7, 11),
  (1, 9, 7, 13),
  (1, 9, 7, 14),
  (1, 9, 7, 15),
  (1, 9, 8, 12),
  (1, 9, 8, 16),
  (1, 9, 11, 12)
]

def keysAtPart11 : Array (Key) := #[
  (1, 9, 11, 16),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 9, 12, 15),
  (1, 9, 13, 16),
  (1, 9, 14, 16),
  (1, 9, 15, 16),
  (1, 11, 3, 4),
  (1, 11, 3, 6),
  (1, 11, 3, 8),
  (1, 11, 3, 10),
  (1, 11, 3, 14),
  (1, 11, 3, 15),
  (1, 11, 3, 16),
  (1, 11, 4, 12),
  (1, 11, 4, 13),
  (1, 11, 6, 12),
  (1, 11, 6, 13),
  (1, 11, 8, 12),
  (1, 11, 8, 13)
]

def keysAtPart12 : Array (Key) := #[
  (1, 11, 10, 12),
  (1, 11, 10, 13),
  (1, 11, 12, 14),
  (1, 11, 12, 15),
  (1, 11, 12, 16),
  (1, 11, 13, 14),
  (1, 11, 13, 15),
  (1, 11, 13, 16),
  (2, 126293, 0, 0),
  (2, 116054, 0, 0),
  (2, 60757, 0, 0),
  (2, 60244, 0, 0),
  (2, 24756, 0, 0),
  (2, 60372, 0, 0),
  (2, 59604, 0, 0),
  (2, 110423, 0, 0),
  (2, 26676, 0, 0),
  (2, 25269, 0, 0),
  (2, 116721, 0, 0),
  (2, 51957, 0, 0)
]

def keysAtPart13 : Array (Key) := #[
  (2, 118102, 0, 0),
  (2, 19189, 0, 0),
  (2, 19157, 0, 0),
  (2, 16432, 0, 0),
  (2, 16592, 0, 0),
  (2, 49392, 0, 0),
  (2, 118615, 0, 0),
  (2, 118769, 0, 0),
  (2, 10933, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 200 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))) else (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(35, 103), (44, 107), (56, 117), (64, 121), (69, 125), (72, 129), (268, 0)],
  [(269, 131), (124, 239), (131, 241), (138, 243), (145, 245), (150, 259), (151, 261), (152, 263), (153, 265), (154, 271), (265, 0)],
  [(187, 311), (192, 315), (193, 319), (194, 323), (195, 329), (196, 333), (197, 335), (198, 337), (250, 0)],
  [(188, 311), (199, 315), (203, 319), (204, 323), (205, 329), (206, 333), (207, 335), (208, 337), (250, 0)],
  [(30, 103), (38, 107), (47, 117), (48, 121), (49, 125), (50, 129), (268, 0)],
  [(269, 131), (273, 115), (36, 103), (45, 107), (57, 117), (65, 121), (70, 125), (261, 0)],
  [(269, 131), (273, 115), (274, 133), (129, 239), (136, 241), (143, 243), (148, 245), (167, 259), (169, 261), (173, 263), (175, 265), (178, 271), (265, 0)],
  [(189, 311), (200, 315), (209, 319), (212, 323), (213, 329), (214, 333), (215, 335), (216, 337), (250, 0)],
  [(190, 311), (201, 315), (210, 319), (217, 323), (219, 329), (221, 333), (222, 335), (223, 337), (250, 0)],
  [(271, 313), (272, 317), (276, 321), (277, 331), (141, 243), (150, 247), (160, 251), (164, 261), (165, 265), (166, 267), (167, 269), (251, 0)],
  [(269, 131), (74, 171), (83, 173), (87, 175), (95, 177), (98, 187), (99, 189), (100, 191), (101, 193), (102, 195), (103, 197), (104, 201), (105, 203), (263, 0)],
  [(269, 131), (80, 171), (85, 173), (92, 175), (97, 177), (107, 187), (111, 189), (114, 191), (116, 193), (119, 195), (120, 197), (121, 201), (122, 203), (263, 0)],
  [(279, 179), (280, 199), (125, 239), (132, 241), (146, 245), (155, 249), (161, 263), (264, 0)],
  [(279, 179), (280, 199), (281, 251), (255, 246), (145, 245), (149, 249), (152, 263), (264, 0)],
  [(271, 313), (272, 317), (276, 321), (277, 331), (124, 247), (128, 267), (251, 0)],
  [(271, 313), (272, 317), (276, 321), (277, 331), (278, 259), (281, 251), (283, 239), (282, 240), (131, 247), (135, 267), (251, 0)],
  [(278, 259), (284, 264), (127, 239), (134, 241), (153, 247), (162, 251), (174, 267), (266, 0)],
  [(269, 131), (39, 107), (54, 125), (55, 129), (256, 0)],
  [(227, 383), (228, 387), (229, 391), (230, 395), (231, 403), (232, 405), (233, 407), (249, 0)],
  [(269, 131), (273, 115), (274, 133), (252, 128), (34, 103), (63, 121), (68, 125), (259, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(235, 383), (237, 387), (239, 391), (241, 395), (245, 403), (246, 405), (247, 407), (249, 0)],
  [(234, 383), (236, 387), (238, 391), (240, 395), (242, 403), (243, 405), (244, 407), (249, 0)],
  [(191, 311), (202, 315), (211, 319), (218, 323), (220, 329), (224, 333), (225, 335), (226, 337), (250, 0)],
  [(291, 339), (179, 311), (180, 315), (181, 319), (182, 323), (183, 329), (184, 333), (185, 335), (186, 337), (248, 0)],
  [(279, 179), (280, 199), (77, 171), (90, 175), (108, 189), (113, 193), (262, 0)],
  [(293, 191), (73, 171), (82, 173), (86, 177), (88, 187), (89, 189), (91, 195), (93, 201), (94, 203), (286, 0)],
  [(269, 131), (279, 179), (280, 199), (293, 191), (39, 107), (54, 125), (55, 129), (294, 175), (262, 192), (84, 173), (96, 177), (106, 187), (115, 195), (117, 201), (118, 203), (256, 0)],
  [(271, 313), (272, 317), (277, 331), (279, 179), (280, 199), (291, 339), (292, 309), (73, 175), (75, 187), (76, 189), (78, 193), (79, 197), (81, 201), (253, 0)],
  [(269, 131), (273, 115), (274, 133), (258, 24), (17, 13), (21, 21), (23, 29), (24, 31), (25, 33), (260, 0)],
  [(5, 5), (16, 9), (18, 13), (20, 17), (22, 21), (26, 29), (27, 31), (28, 33), (260, 0)],
  [(269, 131), (273, 115), (274, 133), (37, 103), (46, 107), (58, 117), (66, 121), (71, 125), (259, 0)],
  [(0, 5), (8, 9), (9, 13), (10, 17), (11, 21), (12, 29), (13, 31), (14, 33), (260, 0)],
  [(269, 131), (273, 115), (274, 133), (32, 103), (42, 107), (53, 117), (61, 121), (67, 125), (259, 0)],
  [(269, 131), (273, 115), (274, 133), (31, 103), (40, 107), (51, 117), (59, 121), (60, 125), (259, 0)],
  [(269, 131), (273, 115), (274, 133), (298, 27), (299, 135), (300, 7), (301, 123), (302, 119), (258, 24), (15, 9), (19, 17), (297, 0)],
  [(269, 131), (273, 115), (274, 133), (287, 381), (289, 401), (290, 399), (299, 135), (300, 7), (301, 123), (302, 119), (303, 4), (267, 124), (1, 13), (2, 17), (3, 21), (4, 25), (6, 31), (7, 33), (43, 107), (68, 129), (257, 0)],
  [(271, 313), (272, 317), (276, 321), (277, 331), (291, 339), (292, 309), (139, 243), (149, 247), (155, 251), (156, 261), (157, 265), (158, 267), (159, 269), (251, 0)],
  [(279, 179), (280, 199), (305, 249), (126, 239), (133, 241), (147, 245), (164, 259), (168, 263), (170, 271), (254, 0)],
  [(271, 313), (272, 317), (276, 321), (277, 331), (291, 339), (292, 309), (142, 243), (152, 247), (161, 251), (168, 261), (171, 265), (172, 267), (173, 269), (251, 0)],
  [(279, 179), (280, 199), (305, 249), (307, 263), (123, 239), (130, 241), (137, 245), (141, 259), (144, 271), (254, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(279, 179), (280, 199), (291, 339), (292, 309), (296, 171), (305, 249), (307, 263), (294, 175), (278, 259), (295, 188), (109, 193), (110, 197), (112, 201), (308, 243), (285, 268), (129, 239), (136, 241), (148, 245), (254, 0)],
  [(291, 339), (292, 309), (307, 263), (309, 117), (278, 259), (275, 269), (285, 242), (123, 239), (130, 241), (137, 245), (140, 251), (288, 106), (29, 103), (41, 121), (304, 0)],
  [(269, 131), (293, 191), (296, 171), (41, 107), (62, 125), (63, 129), (256, 0)],
  [(269, 131), (293, 191), (296, 171), (84, 173), (96, 177), (106, 187), (109, 189), (115, 195), (117, 201), (118, 203), (295, 117), (311, 121), (304, 102), (29, 107), (33, 125), (34, 129), (256, 0)],
  [(269, 131), (279, 179), (280, 199), (293, 191), (296, 171), (312, 193), (295, 117), (262, 174), (304, 102), (82, 173), (86, 177), (88, 187), (91, 195), (94, 203), (29, 107), (33, 125), (34, 129), (256, 0)],
  [(271, 313), (272, 317), (276, 321), (277, 331), (291, 339), (292, 309), (312, 193), (313, 188), (89, 175), (110, 197), (306, 261), (308, 243), (310, 270), (154, 247), (163, 251), (176, 265), (177, 267), (178, 269), (251, 0)],
  [(279, 179), (280, 199), (296, 171), (312, 193), (93, 175), (112, 189), (262, 0)],
  [(279, 179), (280, 199), (296, 171), (312, 193), (315, 201), (262, 174), (313, 120), (82, 173), (86, 177), (88, 187), (91, 195), (94, 203), (311, 0)],
  [(271, 313), (272, 317), (273, 115), (274, 133), (276, 321), (277, 331), (291, 339), (292, 309), (312, 193), (315, 201), (316, 188), (314, 120), (89, 175), (110, 197), (52, 117), (306, 261), (308, 243), (270, 247), (275, 269), (310, 270), (163, 251), (176, 265), (177, 267), (251, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 289 then hintsAtPart0[i-269]?.getD [] else (if i < 309 then hintsAtPart1[i-289]?.getD [] else hintsAtPart2[i-309]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (269+i)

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
theorem allSeedsChunk256 : (List.range' 256 13).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 269) : testSeed i = true := by
  have partition : List.range 269 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 13) := by decide +kernel
  have all : (List.range 269).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256]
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
  apply replayChecked M hM rowsAt keysAt hintsAt 269 317 allSeeds
  · intro j lo hi
    have check := allRup (j-269) (by omega)
    have e : 269+(j-269) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30911_aux

theorem PEqualNP.Outside.L_lib_30911 :
    let N : List (List ℕ) := [[1, 11], [2, 12], [13, 14], [4, 5], [5, 6], [6, 7], [7, 15], [8, 9], [9, 10], [0, 10], [0, 16], [1, 2], [2, 3], [3, 4, 14], [3, 4], [7, 8], [0, 1]]
    ∀ M : List (List ℕ), M.length = 17 →
      (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 12 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30911_aux.verified M hM
