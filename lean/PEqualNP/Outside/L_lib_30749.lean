import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30749_aux
def base : List (List ℕ) := [[3, 4], [27, 28], [29, 30], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 22, 23], [2, 23, 24], [1, 24, 25], [2, 25, 26], [1, 2, 26], [1, 2], [0, 2, 28], [0, 2], [0, 30, 31], [1, 31, 32], [0, 32, 33], [0, 1, 33], [0, 1]]
def n : ℕ := 34
def s : ℕ := 14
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
  [1769, 1775],
  [1769, 1779],
  [1769, 1783],
  [1775, 1777],
  [1775, 1781],
  [1775, 1787],
  [1775, 1791],
  [1775, 1793],
  [1775, 1795],
  [1775, 1801],
  [1775, 1805],
  [1775, 1809],
  [1775, 1813],
  [1775, 1819],
  [1775, 1823],
  [1775, 1825],
  [1775, 1827],
  [1775, 1829],
  [1775, 1831],
  [1775, 1833]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [1775, 1835],
  [1777, 1779],
  [1777, 1783],
  [1779, 1781],
  [1779, 1785],
  [1779, 1789],
  [1779, 1793],
  [1779, 1797],
  [1779, 1825],
  [1779, 1827],
  [1779, 1829],
  [1779, 1833],
  [1781, 1783],
  [1781, 1787],
  [1781, 1791],
  [1781, 1795],
  [1781, 1801],
  [1781, 1805],
  [1781, 1809],
  [1781, 1813]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [1781, 1819],
  [1781, 1823],
  [1783, 1789],
  [1783, 1793],
  [1783, 1825],
  [1783, 1827],
  [1783, 1829],
  [1783, 1833],
  [1783, 1835],
  [1785, 1787],
  [1785, 1791],
  [1785, 1795],
  [1785, 1801],
  [1785, 1805],
  [1785, 1809],
  [1785, 1813],
  [1785, 1819],
  [1785, 1823],
  [1785, 1831],
  [1787, 1789]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [1787, 1793],
  [1787, 1797],
  [1787, 1825],
  [1787, 1827],
  [1787, 1829],
  [1789, 1791],
  [1789, 1795],
  [1789, 1801],
  [1789, 1805],
  [1789, 1809],
  [1789, 1813],
  [1789, 1819],
  [1789, 1823],
  [1789, 1831],
  [1791, 1793],
  [1791, 1797],
  [1791, 1825],
  [1791, 1827],
  [1791, 1835],
  [1793, 1795]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [1793, 1801],
  [1793, 1805],
  [1793, 1809],
  [1793, 1813],
  [1793, 1819],
  [1793, 1823],
  [1793, 1829],
  [1795, 1797],
  [1795, 1825],
  [1795, 1827],
  [1797, 1801],
  [1797, 1805],
  [1797, 1809],
  [1797, 1813],
  [1797, 1819],
  [1797, 1823],
  [1797, 1831],
  [1801, 1825],
  [1801, 1827],
  [1801, 1829]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [1805, 1825],
  [1805, 1827],
  [1805, 1829],
  [1809, 1825],
  [1809, 1827],
  [1809, 1835],
  [1811, 1829],
  [1813, 1825],
  [1813, 1827],
  [1813, 1829],
  [1815, 1829],
  [1819, 1825],
  [1819, 1827],
  [1819, 1829],
  [1823, 1825],
  [1823, 1827],
  [1825, 1829],
  [1827, 1829],
  [1829, 1831],
  [1829, 1835]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [1768, 1776, 1780, 1786, 1790, 1794, 1800, 1804, 1808, 1812, 1818, 1822, 1824, 1826, 1828, 1830, 1832, 1834],
  [1774, 1778, 1782, 1786, 1790, 1794, 1800, 1804, 1808, 1812, 1818, 1822, 1828],
  [1774, 1778, 1782, 1786, 1792, 1800, 1804, 1810, 1814, 1818, 1824, 1826, 1830, 1834],
  [1774, 1780, 1784, 1788, 1792, 1796, 1824, 1826, 1828],
  [1801],
  [1783, 1832, 1780, 1790, 1794, 1804, 1808, 1812, 1818, 1822, 1824, 1826, 1828, 1830, 1786, 1834],
  [1832, 1822, 1780, 1790, 1794, 1804, 1808, 1812, 1818, 1786, 1824, 1826, 1828, 1830, 1834, 1774],
  [1822, 1812, 1786, 1774, 1794, 1804, 1808, 1790, 1818, 1828, 1780, 1824, 1826, 1830, 1834],
  [1779, 1792, 1780, 1774, 1824, 1826, 1828],
  [1813],
  [1795, 1780, 1774, 1792, 1824, 1826, 1828],
  [1789, 1834, 1822, 1794, 1786, 1804, 1818, 1828, 1780, 1824, 1826, 1830, 1774],
  [1809, 1788, 1780, 1792, 1774, 1824, 1826, 1828],
  [1834, 1830, 1818, 1824, 1826, 1804, 1774, 1822, 1786, 1828, 1780, 1792],
  [1835, 1804, 1774, 1822, 1786, 1794, 1818, 1778, 1828],
  [1804, 1786, 1822, 1774, 1818, 1778, 1828, 1824, 1826, 1780, 1792],
  [1805, 1780, 1774, 1792, 1824, 1826, 1828],
  [1819, 1780, 1774, 1792, 1824, 1826, 1828],
  [1780, 1822, 1792, 1824, 1826, 1828, 1774, 1778],
  [1822, 1792, 1826, 1828, 1824, 1774, 1778]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [1792, 1778, 1824, 1826, 1828, 1774],
  [1793],
  [1826, 1824, 1774, 1828],
  [1827],
  [1828, 1774],
  [1774],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])))

def keysAtPart0 : Array (Key) := #[
  (1, 26, 0, 3),
  (1, 26, 0, 5),
  (1, 26, 0, 7),
  (1, 26, 3, 4),
  (1, 26, 3, 6),
  (1, 26, 3, 9),
  (1, 26, 3, 11),
  (1, 26, 3, 12),
  (1, 26, 3, 13),
  (1, 26, 3, 16),
  (1, 26, 3, 18),
  (1, 26, 3, 20),
  (1, 26, 3, 22),
  (1, 26, 3, 25),
  (1, 26, 3, 27),
  (1, 26, 3, 28),
  (1, 26, 3, 29),
  (1, 26, 3, 30),
  (1, 26, 3, 31),
  (1, 26, 3, 32)
]

def keysAtPart1 : Array (Key) := #[
  (1, 26, 3, 33),
  (1, 26, 4, 5),
  (1, 26, 4, 7),
  (1, 26, 5, 6),
  (1, 26, 5, 8),
  (1, 26, 5, 10),
  (1, 26, 5, 12),
  (1, 26, 5, 14),
  (1, 26, 5, 28),
  (1, 26, 5, 29),
  (1, 26, 5, 30),
  (1, 26, 5, 32),
  (1, 26, 6, 7),
  (1, 26, 6, 9),
  (1, 26, 6, 11),
  (1, 26, 6, 13),
  (1, 26, 6, 16),
  (1, 26, 6, 18),
  (1, 26, 6, 20),
  (1, 26, 6, 22)
]

def keysAtPart2 : Array (Key) := #[
  (1, 26, 6, 25),
  (1, 26, 6, 27),
  (1, 26, 7, 10),
  (1, 26, 7, 12),
  (1, 26, 7, 28),
  (1, 26, 7, 29),
  (1, 26, 7, 30),
  (1, 26, 7, 32),
  (1, 26, 7, 33),
  (1, 26, 8, 9),
  (1, 26, 8, 11),
  (1, 26, 8, 13),
  (1, 26, 8, 16),
  (1, 26, 8, 18),
  (1, 26, 8, 20),
  (1, 26, 8, 22),
  (1, 26, 8, 25),
  (1, 26, 8, 27),
  (1, 26, 8, 31),
  (1, 26, 9, 10)
]

def keysAtPart3 : Array (Key) := #[
  (1, 26, 9, 12),
  (1, 26, 9, 14),
  (1, 26, 9, 28),
  (1, 26, 9, 29),
  (1, 26, 9, 30),
  (1, 26, 10, 11),
  (1, 26, 10, 13),
  (1, 26, 10, 16),
  (1, 26, 10, 18),
  (1, 26, 10, 20),
  (1, 26, 10, 22),
  (1, 26, 10, 25),
  (1, 26, 10, 27),
  (1, 26, 10, 31),
  (1, 26, 11, 12),
  (1, 26, 11, 14),
  (1, 26, 11, 28),
  (1, 26, 11, 29),
  (1, 26, 11, 33),
  (1, 26, 12, 13)
]

def keysAtPart4 : Array (Key) := #[
  (1, 26, 12, 16),
  (1, 26, 12, 18),
  (1, 26, 12, 20),
  (1, 26, 12, 22),
  (1, 26, 12, 25),
  (1, 26, 12, 27),
  (1, 26, 12, 30),
  (1, 26, 13, 14),
  (1, 26, 13, 28),
  (1, 26, 13, 29),
  (1, 26, 14, 16),
  (1, 26, 14, 18),
  (1, 26, 14, 20),
  (1, 26, 14, 22),
  (1, 26, 14, 25),
  (1, 26, 14, 27),
  (1, 26, 14, 31),
  (1, 26, 16, 28),
  (1, 26, 16, 29),
  (1, 26, 16, 30)
]

def keysAtPart5 : Array (Key) := #[
  (1, 26, 18, 28),
  (1, 26, 18, 29),
  (1, 26, 18, 30),
  (1, 26, 20, 28),
  (1, 26, 20, 29),
  (1, 26, 20, 33),
  (1, 26, 21, 30),
  (1, 26, 22, 28),
  (1, 26, 22, 29),
  (1, 26, 22, 30),
  (1, 26, 23, 30),
  (1, 26, 25, 28),
  (1, 26, 25, 29),
  (1, 26, 25, 30),
  (1, 26, 27, 28),
  (1, 26, 27, 29),
  (1, 26, 28, 30),
  (1, 26, 29, 30),
  (1, 26, 30, 31),
  (1, 26, 30, 33)
]

def keysAtPart6 : Array (Key) := #[
  (2, 95081896, 0, 0),
  (2, 15932773713, 0, 0),
  (2, 5592771921, 0, 0),
  (2, 1879070030, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(9, 1775), (36, 1781), (52, 1785), (67, 1789), (80, 1793), (90, 1797), (97, 1825), (98, 1827), (99, 1829), (123, 0)],
  [(124, 1801), (2, 1769), (22, 1777), (120, 0)],
  [(124, 1801), (125, 1783), (121, 1778), (1, 1769), (21, 1777), (120, 0)],
  [(124, 1801), (126, 1832), (31, 1779), (47, 1783), (121, 0)],
  [(24, 1785), (25, 1789), (27, 1797), (123, 0)],
  [(12, 1775), (39, 1781), (55, 1785), (70, 1789), (83, 1793), (93, 1797), (107, 1825), (108, 1827), (109, 1829), (123, 0)],
  [(51, 1785), (66, 1789), (87, 1797), (123, 0)],
  [(124, 1801), (129, 1813), (25, 1779), (42, 1783), (65, 1791), (69, 1809), (121, 0)],
  [(54, 1785), (92, 1797), (123, 0)],
  [(129, 1813), (130, 1795), (131, 1789), (132, 1809), (127, 1790), (50, 1785), (75, 1797), (123, 0)],
  [(124, 1801), (129, 1813), (48, 1783), (78, 1791), (105, 1809), (121, 0)],
  [(130, 1795), (134, 1835), (133, 1830), (58, 1785), (73, 1789), (96, 1797), (123, 0)],
  [(53, 1785), (68, 1789), (91, 1797), (123, 0)],
  [(56, 1785), (71, 1789), (94, 1797), (123, 0)],
  [(136, 1805), (137, 1819), (135, 1786), (49, 1785), (59, 1789), (61, 1797), (123, 0)],
  [(124, 1801), (129, 1813), (138, 1780), (32, 1783), (33, 1787), (34, 1791), (35, 1795), (37, 1805), (38, 1809), (40, 1819), (121, 0)],
  [(139, 1822), (41, 1781), (57, 1785), (72, 1789), (95, 1797), (123, 0)],
  [(124, 1801), (129, 1813), (7, 1775), (26, 1779), (43, 1783), (60, 1787), (74, 1791), (79, 1795), (81, 1805), (82, 1809), (84, 1819), (85, 1823), (86, 1829), (121, 0)],
  [(141, 1793), (140, 1778), (23, 1781), (128, 0)],
  [(124, 1801), (129, 1813), (16, 1775), (29, 1779), (45, 1783), (63, 1787), (77, 1791), (89, 1795), (101, 1805), (104, 1809), (112, 1819), (115, 1823), (117, 1829), (121, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(124, 1801), (129, 1813), (143, 1827), (142, 1824), (28, 1779), (44, 1783), (62, 1787), (76, 1791), (88, 1795), (100, 1805), (103, 1809), (111, 1819), (114, 1823), (121, 0)],
  [(124, 1801), (141, 1793), (143, 1827), (144, 1828), (30, 1779), (46, 1783), (64, 1787), (102, 1805), (106, 1811), (110, 1815), (113, 1819), (116, 1825), (118, 1831), (119, 1835), (122, 0)],
  [(124, 1801), (129, 1813), (143, 1827), (145, 1774), (0, 1769), (3, 1777), (4, 1781), (5, 1787), (6, 1791), (8, 1795), (10, 1805), (11, 1809), (13, 1819), (14, 1823), (15, 1825), (17, 1829), (18, 1831), (19, 1833), (20, 1835), (120, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 144 then hintsAtPart0[i-124]?.getD [] else hintsAtPart1[i-144]?.getD [])

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (124+i)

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
theorem allSeedsChunk112 : (List.range' 112 12).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 124) : testSeed i = true := by
  have partition : List.range 124 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 12) := by decide +kernel
  have all : (List.range 124).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 11).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 23) : testRup i = true := by
  have partition : List.range 23 = (List.range' 0 12) ++ (List.range' 12 11) := by decide +kernel
  have all : (List.range 23).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 124 146 allSeeds
  · intro j lo hi
    have check := allRup (j-124) (by omega)
    have e : 124+(j-124) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30749_aux

theorem PEqualNP.Outside.L_lib_30749 :
    let N : List (List ℕ) := [[3, 4], [27, 28], [29, 30], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 22, 23], [2, 23, 24], [1, 24, 25], [2, 25, 26], [1, 2, 26], [1, 2], [0, 2, 28], [0, 2], [0, 30, 31], [1, 31, 32], [0, 32, 33], [0, 1, 33], [0, 1]]
    ∀ M : List (List ℕ), M.length = 34 →
      (∀ v : ℕ, v < 34 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 25 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30749_aux.verified M hM
