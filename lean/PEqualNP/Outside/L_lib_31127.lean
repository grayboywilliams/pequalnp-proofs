import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31127_aux
def base : List (List ℕ) := [[3, 4], [31, 32], [0, 33], [1, 2, 4, 5], [1, 2, 5, 6], [1, 2, 6, 7], [1, 2, 7, 8], [1, 2, 8, 9], [1, 2, 9, 10], [1, 2, 10, 11], [1, 2, 11, 12], [1, 2, 12, 13], [1, 2, 13, 14], [1, 2, 14, 15], [1, 2, 15, 16], [1, 2, 16, 17], [1, 2, 17, 18], [1, 2, 18, 19], [1, 2, 19, 20], [1, 2, 20, 21], [1, 2, 21, 22], [1, 2, 22, 23], [1, 2, 23, 24], [1, 2, 24, 25], [1, 2, 25, 26], [1, 2, 26, 27], [1, 2, 27, 28], [1, 2, 28, 29], [1, 2, 29, 30], [1, 2, 30], [1, 2], [0, 2, 32], [0, 2], [0, 1]]
def n : ℕ := 34
def s : ℕ := 20
def t : ℕ := 25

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
  [2251, 2253],
  [2251, 2255],
  [2251, 2259],
  [2251, 2263],
  [2251, 2267],
  [2251, 2269],
  [2251, 2271],
  [2251, 2275],
  [2251, 2279],
  [2251, 2283],
  [2251, 2285],
  [2251, 2287],
  [2251, 2289],
  [2251, 2291],
  [2251, 2293],
  [2251, 2295],
  [2251, 2297],
  [2251, 2301],
  [2251, 2305],
  [2251, 2309]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [2253, 2255],
  [2253, 2259],
  [2253, 2263],
  [2253, 2267],
  [2253, 2273],
  [2253, 2277],
  [2253, 2281],
  [2253, 2295],
  [2253, 2299],
  [2253, 2303],
  [2253, 2307],
  [2255, 2267],
  [2255, 2269],
  [2255, 2273],
  [2255, 2277],
  [2255, 2281],
  [2255, 2285],
  [2255, 2299],
  [2255, 2303],
  [2255, 2305]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [2255, 2307],
  [2255, 2309],
  [2257, 2259],
  [2257, 2263],
  [2257, 2289],
  [2257, 2295],
  [2259, 2261],
  [2259, 2265],
  [2259, 2269],
  [2259, 2273],
  [2259, 2277],
  [2259, 2281],
  [2259, 2285],
  [2259, 2299],
  [2259, 2303],
  [2259, 2305],
  [2259, 2307],
  [2259, 2309],
  [2261, 2263],
  [2261, 2289]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [2261, 2295],
  [2263, 2265],
  [2263, 2269],
  [2263, 2273],
  [2263, 2277],
  [2263, 2281],
  [2263, 2285],
  [2263, 2299],
  [2263, 2303],
  [2263, 2305],
  [2263, 2307],
  [2263, 2309],
  [2265, 2289],
  [2265, 2295],
  [2267, 2273],
  [2267, 2277],
  [2267, 2281],
  [2267, 2299],
  [2267, 2303],
  [2267, 2307]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [2269, 2289],
  [2269, 2295],
  [2271, 2273],
  [2271, 2277],
  [2271, 2281],
  [2271, 2299],
  [2271, 2303],
  [2271, 2307],
  [2273, 2275],
  [2273, 2279],
  [2273, 2283],
  [2273, 2287],
  [2273, 2289],
  [2273, 2291],
  [2273, 2293],
  [2273, 2295],
  [2273, 2297],
  [2273, 2301],
  [2273, 2305],
  [2273, 2307]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [2275, 2277],
  [2275, 2281],
  [2275, 2299],
  [2275, 2303],
  [2275, 2307],
  [2277, 2279],
  [2277, 2283],
  [2277, 2287],
  [2277, 2289],
  [2277, 2291],
  [2277, 2293],
  [2277, 2295],
  [2277, 2297],
  [2277, 2301],
  [2277, 2305],
  [2277, 2307],
  [2279, 2281],
  [2279, 2299],
  [2279, 2303],
  [2279, 2307]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [2281, 2283],
  [2281, 2287],
  [2281, 2289],
  [2281, 2291],
  [2281, 2293],
  [2281, 2295],
  [2281, 2297],
  [2281, 2301],
  [2281, 2305],
  [2283, 2299],
  [2283, 2303],
  [2283, 2307],
  [2285, 2289],
  [2285, 2295],
  [2287, 2299],
  [2287, 2303],
  [2287, 2307],
  [2289, 2299],
  [2289, 2303],
  [2289, 2307]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [2289, 2309],
  [2291, 2299],
  [2291, 2303],
  [2291, 2307],
  [2293, 2299],
  [2293, 2303],
  [2293, 2307],
  [2295, 2299],
  [2295, 2303],
  [2295, 2307],
  [2295, 2309],
  [2297, 2299],
  [2297, 2303],
  [2297, 2307],
  [2299, 2301],
  [2299, 2305],
  [2299, 2307],
  [2301, 2303],
  [2301, 2307],
  [2303, 2305]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [2303, 2307],
  [2305, 2307],
  [2307, 2309],
  [2252, 2254, 2258, 2262, 2266, 2270, 2274, 2278, 2282, 2286, 2288, 2290, 2292, 2294, 2296, 2300, 2304, 2306],
  [2252, 2254, 2258, 2262, 2266, 2270, 2274, 2278, 2282, 2286, 2288, 2290, 2292, 2294, 2296, 2300, 2304, 2308],
  [2250, 2254, 2258, 2262, 2266, 2272, 2276, 2280, 2288, 2294, 2298, 2302, 2306],
  [2250, 2258, 2262, 2266, 2272, 2276, 2280, 2288, 2294, 2298, 2302, 2306],
  [2250, 2254, 2258, 2262, 2272, 2276, 2280, 2288, 2294, 2298, 2302, 2306],
  [2250, 2256, 2260, 2264, 2268, 2272, 2276, 2280, 2284, 2298, 2302, 2306, 2308],
  [2259, 2264, 2268, 2272, 2276, 2280, 2284, 2298, 2302, 2306, 2308],
  [2269, 2272, 2276, 2280, 2288, 2294, 2298, 2302, 2306],
  [2289],
  [2305, 2294, 2272, 2276, 2280, 2298, 2302, 2306],
  [2263, 2250, 2284, 2268, 2272, 2276, 2280, 2298, 2302, 2306, 2308],
  [2258, 2250, 2272, 2276, 2280, 2262, 2294, 2298, 2302, 2306],
  [2259, 2268, 2272, 2276, 2280, 2284, 2298, 2302, 2306, 2308],
  [2250, 2294, 2276, 2280, 2272, 2298, 2302, 2306, 2284, 2308],
  [2294, 2284, 2276, 2272, 2280, 2298, 2302, 2306, 2308],
  [2284, 2272, 2280, 2276, 2298, 2302, 2306, 2308],
  [2272, 2276, 2280, 2298, 2302, 2306, 2308]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [2273],
  [2276, 2280, 2294, 2298, 2302, 2306],
  [2277],
  [2303],
  [2253],
  [2299],
  [2294, 2306],
  [2306],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 33, 3, 4),
  (1, 33, 3, 5),
  (1, 33, 3, 7),
  (1, 33, 3, 9),
  (1, 33, 3, 11),
  (1, 33, 3, 12),
  (1, 33, 3, 13),
  (1, 33, 3, 15),
  (1, 33, 3, 17),
  (1, 33, 3, 19),
  (1, 33, 3, 20),
  (1, 33, 3, 21),
  (1, 33, 3, 22),
  (1, 33, 3, 23),
  (1, 33, 3, 24),
  (1, 33, 3, 25),
  (1, 33, 3, 26),
  (1, 33, 3, 28),
  (1, 33, 3, 30),
  (1, 33, 3, 32)
]

def keysAtPart1 : Array (Key) := #[
  (1, 33, 4, 5),
  (1, 33, 4, 7),
  (1, 33, 4, 9),
  (1, 33, 4, 11),
  (1, 33, 4, 14),
  (1, 33, 4, 16),
  (1, 33, 4, 18),
  (1, 33, 4, 25),
  (1, 33, 4, 27),
  (1, 33, 4, 29),
  (1, 33, 4, 31),
  (1, 33, 5, 11),
  (1, 33, 5, 12),
  (1, 33, 5, 14),
  (1, 33, 5, 16),
  (1, 33, 5, 18),
  (1, 33, 5, 20),
  (1, 33, 5, 27),
  (1, 33, 5, 29),
  (1, 33, 5, 30)
]

def keysAtPart2 : Array (Key) := #[
  (1, 33, 5, 31),
  (1, 33, 5, 32),
  (1, 33, 6, 7),
  (1, 33, 6, 9),
  (1, 33, 6, 22),
  (1, 33, 6, 25),
  (1, 33, 7, 8),
  (1, 33, 7, 10),
  (1, 33, 7, 12),
  (1, 33, 7, 14),
  (1, 33, 7, 16),
  (1, 33, 7, 18),
  (1, 33, 7, 20),
  (1, 33, 7, 27),
  (1, 33, 7, 29),
  (1, 33, 7, 30),
  (1, 33, 7, 31),
  (1, 33, 7, 32),
  (1, 33, 8, 9),
  (1, 33, 8, 22)
]

def keysAtPart3 : Array (Key) := #[
  (1, 33, 8, 25),
  (1, 33, 9, 10),
  (1, 33, 9, 12),
  (1, 33, 9, 14),
  (1, 33, 9, 16),
  (1, 33, 9, 18),
  (1, 33, 9, 20),
  (1, 33, 9, 27),
  (1, 33, 9, 29),
  (1, 33, 9, 30),
  (1, 33, 9, 31),
  (1, 33, 9, 32),
  (1, 33, 10, 22),
  (1, 33, 10, 25),
  (1, 33, 11, 14),
  (1, 33, 11, 16),
  (1, 33, 11, 18),
  (1, 33, 11, 27),
  (1, 33, 11, 29),
  (1, 33, 11, 31)
]

def keysAtPart4 : Array (Key) := #[
  (1, 33, 12, 22),
  (1, 33, 12, 25),
  (1, 33, 13, 14),
  (1, 33, 13, 16),
  (1, 33, 13, 18),
  (1, 33, 13, 27),
  (1, 33, 13, 29),
  (1, 33, 13, 31),
  (1, 33, 14, 15),
  (1, 33, 14, 17),
  (1, 33, 14, 19),
  (1, 33, 14, 21),
  (1, 33, 14, 22),
  (1, 33, 14, 23),
  (1, 33, 14, 24),
  (1, 33, 14, 25),
  (1, 33, 14, 26),
  (1, 33, 14, 28),
  (1, 33, 14, 30),
  (1, 33, 14, 31)
]

def keysAtPart5 : Array (Key) := #[
  (1, 33, 15, 16),
  (1, 33, 15, 18),
  (1, 33, 15, 27),
  (1, 33, 15, 29),
  (1, 33, 15, 31),
  (1, 33, 16, 17),
  (1, 33, 16, 19),
  (1, 33, 16, 21),
  (1, 33, 16, 22),
  (1, 33, 16, 23),
  (1, 33, 16, 24),
  (1, 33, 16, 25),
  (1, 33, 16, 26),
  (1, 33, 16, 28),
  (1, 33, 16, 30),
  (1, 33, 16, 31),
  (1, 33, 17, 18),
  (1, 33, 17, 27),
  (1, 33, 17, 29),
  (1, 33, 17, 31)
]

def keysAtPart6 : Array (Key) := #[
  (1, 33, 18, 19),
  (1, 33, 18, 21),
  (1, 33, 18, 22),
  (1, 33, 18, 23),
  (1, 33, 18, 24),
  (1, 33, 18, 25),
  (1, 33, 18, 26),
  (1, 33, 18, 28),
  (1, 33, 18, 30),
  (1, 33, 19, 27),
  (1, 33, 19, 29),
  (1, 33, 19, 31),
  (1, 33, 20, 22),
  (1, 33, 20, 25),
  (1, 33, 21, 27),
  (1, 33, 21, 29),
  (1, 33, 21, 31),
  (1, 33, 22, 27),
  (1, 33, 22, 29),
  (1, 33, 22, 31)
]

def keysAtPart7 : Array (Key) := #[
  (1, 33, 22, 32),
  (1, 33, 23, 27),
  (1, 33, 23, 29),
  (1, 33, 23, 31),
  (1, 33, 24, 27),
  (1, 33, 24, 29),
  (1, 33, 24, 31),
  (1, 33, 25, 27),
  (1, 33, 25, 29),
  (1, 33, 25, 31),
  (1, 33, 25, 32),
  (1, 33, 26, 27),
  (1, 33, 26, 29),
  (1, 33, 26, 31),
  (1, 33, 27, 28),
  (1, 33, 27, 30),
  (1, 33, 27, 31),
  (1, 33, 28, 29),
  (1, 33, 28, 31),
  (1, 33, 29, 30)
]

def keysAtPart8 : Array (Key) := #[
  (1, 33, 29, 31),
  (1, 33, 30, 31),
  (1, 33, 31, 32),
  (2, 13557388620, 0, 0),
  (2, 11409904972, 0, 0),
  (2, 14323201364, 0, 0),
  (2, 14323201396, 0, 0),
  (2, 14323203412, 0, 0),
  (2, 7114937675, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(2, 2251), (42, 2257), (46, 2261), (168, 0)],
  [(5, 2251), (32, 2255), (48, 2259), (62, 2263), (167, 0)],
  [(12, 2251), (44, 2257), (59, 2261), (72, 2265), (80, 2269), (92, 2273), (108, 2277), (122, 2281), (132, 2285), (137, 2299), (138, 2303), (139, 2307), (140, 2309), (168, 0)],
  [(171, 2289), (18, 2251), (39, 2255), (55, 2259), (69, 2263), (167, 0)],
  [(43, 2257), (58, 2261), (61, 2265), (168, 0)],
  [(171, 2289), (166, 2266), (167, 2254), (31, 0)],
  [(47, 2265), (169, 0)],
  [(171, 2289), (170, 2269), (173, 2263), (175, 2259), (174, 0)],
  [(171, 2289), (172, 2305), (176, 2250), (0, 2253), (1, 2255), (2, 2259), (3, 2263), (4, 2267), (6, 2271), (7, 2275), (8, 2279), (9, 2283), (11, 2287), (13, 2291), (14, 2293), (16, 2297), (17, 2301), (163, 0)],
  [(177, 2294), (15, 2251), (45, 2257), (60, 2261), (73, 2265), (81, 2269), (168, 0)],
  [(171, 2289), (178, 2284), (10, 2251), (36, 2255), (52, 2259), (66, 2263), (133, 2295), (167, 0)],
  [(171, 2289), (24, 2253), (33, 2255), (49, 2259), (63, 2263), (74, 2267), (82, 2271), (88, 2275), (89, 2279), (90, 2283), (91, 2287), (93, 2291), (94, 2293), (95, 2295), (96, 2297), (97, 2301), (98, 2305), (99, 2307), (163, 0)],
  [(171, 2289), (180, 2273), (179, 2308), (19, 2251), (41, 2255), (57, 2259), (71, 2263), (167, 0)],
  [(171, 2289), (25, 2253), (34, 2255), (50, 2259), (64, 2263), (75, 2267), (83, 2271), (100, 2275), (105, 2279), (106, 2283), (107, 2287), (109, 2291), (110, 2293), (111, 2295), (112, 2297), (113, 2301), (114, 2305), (115, 2307), (163, 0)],
  [(171, 2289), (29, 2253), (38, 2255), (54, 2259), (68, 2263), (78, 2267), (86, 2271), (103, 2275), (118, 2279), (130, 2283), (135, 2287), (142, 2291), (145, 2293), (148, 2295), (152, 2297), (157, 2301), (159, 2305), (160, 2307), (163, 0)],
  [(171, 2289), (180, 2273), (182, 2277), (183, 2303), (0, 2251), (20, 2255), (21, 2259), (22, 2263), (23, 2267), (26, 2281), (27, 2295), (28, 2299), (30, 2307), (165, 0)],
  [(171, 2289), (184, 2253), (37, 2255), (53, 2259), (67, 2263), (77, 2267), (85, 2271), (102, 2275), (117, 2279), (129, 2283), (134, 2287), (141, 2291), (144, 2293), (147, 2295), (151, 2297), (154, 2301), (155, 2305), (156, 2307), (163, 0)],
  [(171, 2289), (182, 2277), (183, 2303), (184, 2253), (185, 2299), (181, 2280), (35, 2255), (51, 2259), (65, 2263), (76, 2267), (84, 2271), (101, 2275), (116, 2279), (120, 2283), (121, 2287), (123, 2291), (124, 2293), (126, 2297), (127, 2301), (128, 2305), (163, 0)],
  [(180, 2273), (182, 2277), (183, 2303), (185, 2299), (186, 2294), (125, 2281), (150, 2309), (179, 0)],
  [(171, 2289), (184, 2253), (187, 2306), (40, 2255), (56, 2259), (70, 2263), (79, 2267), (87, 2271), (104, 2275), (119, 2279), (131, 2283), (136, 2287), (143, 2291), (146, 2293), (149, 2295), (153, 2297), (158, 2301), (161, 2305), (162, 2309), (164, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  hintsAtPart0[i-169]?.getD []

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (169+i)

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
theorem allSeedsChunk160 : (List.range' 160 9).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 169) : testSeed i = true := by
  have partition : List.range 169 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 9) := by decide +kernel
  have all : (List.range 169).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 8).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 20) : testRup i = true := by
  have partition : List.range 20 = (List.range' 0 12) ++ (List.range' 12 8) := by decide +kernel
  have all : (List.range 20).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 169 188 allSeeds
  · intro j lo hi
    have check := allRup (j-169) (by omega)
    have e : 169+(j-169) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31127_aux

theorem PEqualNP.Outside.L_lib_31127 :
    let N : List (List ℕ) := [[3, 4], [31, 32], [0, 33], [1, 2, 4, 5], [1, 2, 5, 6], [1, 2, 6, 7], [1, 2, 7, 8], [1, 2, 8, 9], [1, 2, 9, 10], [1, 2, 10, 11], [1, 2, 11, 12], [1, 2, 12, 13], [1, 2, 13, 14], [1, 2, 14, 15], [1, 2, 15, 16], [1, 2, 16, 17], [1, 2, 17, 18], [1, 2, 18, 19], [1, 2, 19, 20], [1, 2, 20, 21], [1, 2, 21, 22], [1, 2, 22, 23], [1, 2, 23, 24], [1, 2, 24, 25], [1, 2, 25, 26], [1, 2, 26, 27], [1, 2, 27, 28], [1, 2, 28, 29], [1, 2, 29, 30], [1, 2, 30], [1, 2], [0, 2, 32], [0, 2], [0, 1]]
    ∀ M : List (List ℕ), M.length = 34 →
      (∀ v : ℕ, v < 34 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 20 ∧ q 0 = 25 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31127_aux.verified M hM
