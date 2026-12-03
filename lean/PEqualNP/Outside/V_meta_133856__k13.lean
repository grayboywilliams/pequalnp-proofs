import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133856__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | c :: rest => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb c then some hs else
      match rest with
      | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some ((bif Nat.blt h n0 then h else c) :: hs') else none
      | [] => none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons c rest =>
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb c
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbr
        cases rest with
        | nil => simp at hbr
        | cons h hs'' =>
          cases hi2 : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · simp [hi2] at hbr
          · exact hint_sound ht hn ho4 nk sub hi2
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  by_contra hlt2
  have hle1 : C.gates.countP isNot ≤ 1 := by omega
  let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
  have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
    intro p hp
    rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  · have h1 : C.gates.countP isNot = 1 := by omega
    obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
    have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
    have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
    have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
    let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
    let preW := fun p : Nat => pre.foldl stepW (x p)
    let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
    have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
      intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
    have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
    have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
    have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
    have l01 : (preW p0).length = (preW p1).length := by
      dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
    have l23 : (preW p2).length = (preW p3).length := by
      dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
    cases hv1 : gval p1
    · have hv2 : gval p2 = false := by
        by_contra hv2t
        have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
        have := not_eval_anti g hgop hpre12 h2t
        change gval p1 = true at this
        rw [hv1] at this; exact Bool.noConfusion this
      have hv3 : gval p3 = false := by
        by_contra hv3t
        have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
        have := not_eval_anti g hgop hpre23 h3t
        change gval p2 = true at this
        rw [hv2] at this; exact Bool.noConfusion this
      have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
      have hw : (C.wires (x p3)).getD C.output false = true := by
        rw [wsplit p3]
        apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
        rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
      have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
      have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
      have hw : (C.wires (x p1)).getD C.output false = true := by
        rw [wsplit p1]
        apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
        rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xcccccccccccccccc
def Jb : Nat := 0xf0f0f0f0f0f0f0f0
def Jc : Nat := 0xffffffff00000000
def Jd : Nat := 0xffff0000ffff0000
def Je : Nat := 0xaaaaaaaaaaaaaaaa
def Jf : Nat := 0xff00ff00ff00ff00
def Jg : Nat := 0xffffffffaaaaaaaa
def Jh : Nat := 0xf0f00000f0f00000
def Ji : Nat := 0xcc00cc00cc00cc00
def Jj : Nat := 4042322160
def Jk : Nat := 1347440720
def Jl : Nat := 4042260480
def Jm : Nat := 0x0f0fffff0a0aaaaa
def Jn : Nat := 0xff00ff00aa00aa00
def Jo : Nat := 4294901760
def Jp : Nat := 0x5050505050505050
def Jq : Nat := 0x4444444444444444
def Jr : Nat := 0x0f00ff000f00ff00
def Js : Nat := 0xf0f0f0f0a0a0a0a0
def Jt : Nat := 1145324612
def Ju : Nat := 0xfcf0cc00fcf0cc00
def Jv : Nat := 0xfffffffff0f00000
def Jw : Nat := 0xffff0000aaaa0000
def Jx : Nat := 0xc0c0c0c0c0c0c0c0
def Jy : Nat := 0xfafaaaaafafaaaaa
def Jz : Nat := 0x0f00ff000a00aa00
def JA : Nat := 0xf0f00000a0a00000
def JB : Nat := 0x0c0c0c0c0c0c0c0c
def JC : Nat := 0xcc00cc0088008800
def JD : Nat := 0xcccccccc88888888
def JE : Nat := 0xffffffff44444444
def JF : Nat := 0xf0f0f0f00000f0f0
def JG : Nat := 0x5555000055550000
def JH : Nat := 0xffff0000bbbb0000
def JI : Nat := 0x0000f0f00000f0f0
def JJ : Nat := 0xcccc0000cccc0000
def JK : Nat := 0xfffffffffafaaaaa
def JL : Nat := 3233857728
def JM : Nat := 0x00cc00cc00cc00cc
def JN : Nat := 0xffaaffaaffaaffaa
def JO : Nat := 0xff00ff00bb00bb00
def JP : Nat := 0x00cc00cc44cc44cc
def JQ : Nat := 3435973836
def JR : Nat := 0xf0f00000f0f05050
def JS : Nat := 0xff00ff00af00af00
def JT : Nat := 0x33ff33ff22aa22aa
def JU : Nat := 0xc0c00000c0c00000
def JV : Nat := 0xff00ff000f00ff00
def JW : Nat := 1431633920
def JX : Nat := 2863311530
def JY : Nat := 0x5050000050500000
def JZ : Nat := 0xfff0ff00faf0aa00
def J0 : Nat := 0xccccccccc8c88888
def J1 : Nat := 0xff00ff00fa00aa00
def J2 : Nat := 0xbbbb0000bbbb0000
def J3 : Nat := 0xffff00000f0f0000
def J4 : Nat := 2964369584
def J5 : Nat := 0xa0a0f0f0a0a0f0f0
def J6 : Nat := 0xf000f000f000f000
def J7 : Nat := 0xf0f00000f4f44444
def J8 : Nat := 0xffffffff55550000
def J9 : Nat := 0xaf00ff00af00ff00
def Ka : Nat := 0xccc0cc00c8c08800
def Kb : Nat := 0xf0ff00ffa0aa00aa
def Kc : Nat := 0xff00ff00aa00ff00
def Kd : Nat := 0x5500550055005500
def Ke : Nat := 0xa0a0a0a0a0a0a0a0
def Kf : Nat := 0xfcfcfcfcfcfcfcfc
def Kg : Nat := 4109648964
def Kh : Nat := 0x0a0a0a0a0a0a0a0a
def Ki : Nat := 0x30f030f030f030f0
def Kj : Nat := 0xffffffff0a0aaaaa
def Kk : Nat := 0x0c00cc000c00cc00
def Kl : Nat := 0x0c0ccccc0c0ccccc
def Km : Nat := 0x3f00ff003f00ff00
def Kn : Nat := 0xaaaaaaaafafafafa
def Ko : Nat := 0xc0cc00ccc0cc00cc
def Kp : Nat := 0xf0f0f0f040404040
def Kq : Nat := 0xf4f44444f4f44444
def Kr : Nat := 0xfcf0cc00a8a08800
def Ks : Nat := 0xfcf0cc00f8f08800
def Kt : Nat := 0xffffaaaabbbbaaaa
def Ku : Nat := 0xffffaaaaffffaaaa
def Kv : Nat := 0xfcf0cc00b8b08800
def Kw : Nat := 1347420160
def Kx : Nat := 3149594624
def Ky : Nat := 0x0c0ccccc4c4ccccc
def Kz : Nat := 0x0f00ff005f00ff00
def KA : Nat := 0x3f3f00003f3f0000
def KB : Nat := 0x4040404040404040
def KC : Nat := 0x4444000044440000
def KD : Nat := 0xeaeaeaeaeaeaeaea
def KE : Nat := 0xf0f0f0f04040f0f0
def KF : Nat := 0xf0f0f0f0a0a0f0f0
def KG : Nat := 0xf0f0f0f0b0b0b0b0
def KH : Nat := 0xfcf0fcf0fcf0fcf0
def KI : Nat := 0xffff00003f3f0000
def KJ : Nat := 0xffffffffc0c00000
def KK : Nat := 4210731690
def KL : Nat := 0x0000f0f05050f0f0
def KM : Nat := 0x0f0ffffffafaaaaa
def KN : Nat := 0x0f0ffffffafafafa
def KO : Nat := 0x33ff000033ff0000
def KP : Nat := 0xb0b00000b0b00000
def KQ : Nat := 0xfafafafafafafafa
def KR : Nat := 0xfff0fff0fff0fff0
def KS : Nat := 0xffff0000ffff4444
def KT : Nat := 0xffffffff0c0ccccc
def KU : Nat := 0xffffffff0f00ff00
def KV : Nat := 0xffffffff50500000
def KW : Nat := 0xffffffffcc00cc00
def KX : Nat := 2694902000
def KY : Nat := 0x0000f0f0b0b0f0f0
def KZ : Nat := 0x0000f0f0c0c0f0f0
def K0 : Nat := 0x00f000f050f050f0
def K1 : Nat := 0x0c00cc004c44cc44
def K2 : Nat := 0x0c0c0c0c4c4c4c4c
def K3 : Nat := 0x0ccc0ccc0ccc0ccc
def K4 : Nat := 0x0f00ff00faf0aa00
def K5 : Nat := 0x0f0a0f0a0f0a0f0a
def K6 : Nat := 0x3030303070707070
def K7 : Nat := 0x3322332233223322
def K8 : Nat := 0x33ff000077ff0000
def K9 : Nat := 0x3f33ff332a22aa22
def Qa : Nat := 0x3f3fffff2a2aaaaa
def Qb : Nat := 0x4040f0f04040f0f0
def Qc : Nat := 0x8888888888888888
def Qd : Nat := 0xaaaaaaaafafaaaaa
def Qe : Nat := 0xb0b0b0b0b0b0b0b0
def Qf : Nat := 0xcc00cc00c8c08800
def Qg : Nat := 0xf0f00000b0b00000
def Qh : Nat := 0xf0fc00ccf4fc44cc
def Qi : Nat := 0xf0fcf0fcf0fcf0fc
def Qj : Nat := 0xff00ff000a00aa00
def Qk : Nat := 0xff00ff00faf0aa00
def Ql : Nat := 0xffccffccffccffcc
def Qm : Nat := 0xffff000033330000
def Qn : Nat := 0xffff000044440000
def Qo : Nat := 0xffff0000afaf0000
def Qp : Nat := 0xffffffff40404040
def Qq : Nat := 0xffffffff44440000
def Qr : Nat := 0xffffffffbbbb0000
def Qs : Nat := 0x00ff000055ff0000
def Qt : Nat := 0x0f000f000f000f00
def Qu : Nat := 0x0f0f00005f5f0000
def Qv : Nat := 0x0f0fffffffffaaaa
def Qw : Nat := 0x5555555550500000
def Qx : Nat := 0xa0f0a0f0a0f0a0f0
def Qy : Nat := 0xa8a0a8a0a8a0a8a0
def Qz : Nat := 0xaeaeaeaeaeaeaeae
def QA : Nat := 0xbbff0000bbff0000
def QB : Nat := 0xcc88cc88cc88cc88
def QC : Nat := 0xf030f030f030f030
def QD : Nat := 0xf0a0f0a0f0a0f0a0
def QE : Nat := 0xf3ff33ffa2aa22aa
def QF : Nat := 0xf3ff33fff2fa22aa
def QG : Nat := 0xf500f500f500f500
def QH : Nat := 0xf5f0f5f0f5f0f5f0
def QI : Nat := 0xfcf8fcf8fcf8fcf8
def QJ : Nat := 0xff00ff00af00ff00
def QK : Nat := 1077952576
def QL : Nat := 1145307136
def QN : Nat := 3435921408
def QO : Nat := 0x0000cccc4444cccc
def QP : Nat := 0x0000f0f04040f0f0
def QQ : Nat := 0x0000f0f04444f4f4
def QR : Nat := 0x00aa00aa00aa00aa
def QS : Nat := 0x00fc00fc00fc00fc
def QT : Nat := 0x0c4c0c4c0c4c0c4c
def QU : Nat := 0x0f00ff005a50fa50
def QV : Nat := 0x0f00ff005f50ff50
def QW : Nat := 0x0f0fffff5a5afafa
def QX : Nat := 0x3333000077770000
def QY : Nat := 0x3f3f3f3f2a2a2a2a
def QZ : Nat := 0x4400440044004400
def Q0 : Nat := 0x4c0c4c0c4c0c4c0c
def Q1 : Nat := 0x4c4c4c4c4c4c4c4c
def Q2 : Nat := 0x5054505450545054
def Q3 : Nat := 0x5450440054504400
def Q4 : Nat := 0x5450545054505450
def Q5 : Nat := 0x5555555540404040
def Q6 : Nat := 0x8888cccc8888cccc
def Q7 : Nat := 0xaaaaaaaaeeeeeeee
def Q8 : Nat := 0xaaaaaaaaffffaaaa
def Q9 : Nat := 0xaaaafafaaaaafafa
def Va : Nat := 0xafaaafaaafaaafaa
def Vb : Nat := 0xbfbf0000bfbf0000
def Vc : Nat := 0xbfbfaaaabfbfaaaa
def Vd : Nat := 0xc000c000c000c000
def Ve : Nat := 0xc000f0f0c000f0f0
def Vf : Nat := 0xc0c0c0c080808080
def Vg : Nat := 0xc0ccc0ccc0ccc0cc
def Vh : Nat := 0xccc0ccc0ccc0ccc0
def Vi : Nat := 0xcccc8888cccc8888
def Vj : Nat := 0xce0ace0ace0ace0a
def Vk : Nat := 0xeeaaeeaaeeaaeeaa
def Vl : Nat := 0xf000f000a000a000
def Vm : Nat := 0xf0f0000030300000
def Vn : Nat := 0xf0f00000fcfccccc
def Vo : Nat := 0xf0f0f0f030303030
def Vp : Nat := 0xf0f0f0f050500000
def Vq : Nat := 0xf3a2f3a2f3a2f3a2
def Vr : Nat := 0xf3f30000b3b30000
def Vs : Nat := 0xf3ff33ffe2ea22aa
def Vt : Nat := 0xfafaaaaababaaaaa
def Vu : Nat := 0xfafafafaaaaafafa
def Vv : Nat := 0xff00aa00ff00aa00
def Vw : Nat := 0xffff00004f4f4444
def Vx : Nat := 0xffff0000bfbf0000
def Vy : Nat := 0xffff0000c0c00000
def Vz : Nat := 0xffffffff3f3f0000
def VA : Nat := 0xffffffff4040f0f0
def VB : Nat := 0xffffffff44004400
def VC : Nat := 0xffffffffa0a0f0f0
def VD : Nat := 0xffffffffc0c0c0c0
def VE : Nat := 0xffffffffeaeaeaea

def s0_T : Nat := 0xe8e8e8e8e8e8e8e8
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,32,64,128]
def s0_QM : List Nat := [1,2,4,16]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := [[Je,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 1 = s0_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 0xacacacacacacacac
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[Je,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x6666666666666666
def s2_R : List Nat := [0,1]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0xe8ace8ace8ace8ac
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (255,3,[0,1,2],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (17476,3,[2,3],true) := mkSlice (w := 2) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(65280,4,[0,1,2],false),(255,3,[0,1,2],false),(17476,3,[2,3],true)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,s3_s_1,s3_s_2,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7,11,13,14,15],[0,1,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128,2048,8192,16384,32768]
def s3_QM : List Nat := [1,2,16,64,256,512,1024,4096]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 3 3 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,1,3,11,4,5,7,8,9,10,6,12,13,14,15],[16,17,18,19,20,21]]
def s3_d_3 : List (List Nat) := [[JB,Ki,Je,Ji],[JB,Je,Ji,KH],[Q0,Kd,Je,Jb],[Q0,Je,Jb,Jf],[Jp,Kd,Qx,Ja],[Jp,Kd,Ja,QH],[Q4,Ji,Ja,Jb],[Q4,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [3]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 8 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[JB,Je,Jx,Jb,Jf],[JB,Je,Ji,Jb],[JB,Je,Ji,Jb,Jf],[K3,Je,Ja,Jb,Jf],[Ki,Je,Ji,Ja,Jb],[Ki,Je,Ja,Jb,Jf],[Jp,Kd,Ja,Jb],[Jp,Kd,Ja,Jb,Jf],[Jp,Ja,Jb,KQ,Jf],[Kd,Qx,Je,Ja,Jb],[Kd,Je,Ja,Jb,QH],[Qx,Je,Ja,Jb,Jf],[Je,Va,Ja,Jb,Jf],[Je,Vg,Ja,Jb,Jf],[Je,Ji,Ja,Jb,KH],[Je,Ja,Jb,QH,Jf],[Je,Ja,Jb,0xfaaafaaafaaafaaa,Jf],[Je,Ja,Jb,KH,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 8) (nx := s3_x_3) (decHints s3_P 43 [0x8021231201235024,0x10b0208176020127,0x00001a0120519010]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 18 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[JM,Je,Ja,Jb],[JB,Je,Ja,Jb,Jf],[Qt,Je,Ja,Jb,Jf],[Jp,Je,Ja,Jb,Jf],[Kd,Je,Ja,Jb],[Kd,Je,Ja,Jb,Jf],[Je,Jx,Ja,Jb,Jf],[Je,Ji,Ja,Jb],[Je,Ji,Ja,Jb,Jf],[Je,Ja,J6,Jb,Jf],[Je,Ja,Jb,KQ,Jf],[Je,Ja,Jb,JN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 18) (nx := s3_x_4) (decHints s3_P 100 [0xb5630121302020ab,0x0421212125b01014,0x901b2b1029a40121,0x3012102a03b7b101,0x9b125076b1230121,0x0b012108b1212608,0x0202012144012121]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 12 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[Je,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 12) (nx := s3_x_5) (decHints s3_P 19 [0x4509783b20b2b04b,1645937450]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_x_6 := toC16 s3_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_6 : 1 = s3_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 0x8e8e8e8e8e8e8e8e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,128]
def s4_QM : List Nat := [1,16,32,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[Je,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0x28ac28ac28ac28ac
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (52428,4,[2,3,0],true) := mkSlice (w := 2) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (255,3,[0,1,2],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (43520,3,[1,2],false) := mkSlice (w := 9) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(52428,4,[2,3,0],true),(255,3,[0,1,2],false),(43520,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,s5_s_1,s5_s_2,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7,11,13],[0,1,4,6,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128,2048,8192]
def s5_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 3 3 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,4,5,11,3,7,6,8,9,10,12,13,21,14],[15,22,23,24,16,17,18,19,20,25,26,27,28,29,30,31],[32]]
def s5_d_2 : List (List Nat) := [[JB,Qy,Ji],[JB,Je,Vj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[0x08cc08cc08cc08cc,Je,Ja,Jb],[Kh,JB,Je,Ji],[JB,Ki,Je,Ji],[JB,Ki,Je,Jf],[JB,Qc,Ke,Jf],[JB,Ke,Je,Ji],[JB,Je,Ji,KH],[Q1,Je,Ji,Jb],[Ke,Ja,Jb,QG],[Qy,Ji,Ja,Jb],[Qy,Ja,Jb,Jf],[Je,Ja,Vj,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 5 [222772]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 12 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[0x0808080808080808,Je,Ja,Jb,Jf],[Kh,JB,Je,Ja,Jf],[Kh,Ke,Ja,Jb,Jf],[Kh,Je,Jx,Ja,Jf],[Kh,Je,Ji,Ja,Jb],[Kh,Je,Ja,Jb,QG],[JB,Qc,Je,Jb,Jf],[JB,Ke,Je,Ja,Jf],[JB,Je,Jx,Jb,Jf],[JB,Je,Ji,Jb],[JB,Je,Ji,Jb,Jf],[K3,Je,Ja,Jb,Jf],[0x22aa22aa22aa22aa,Je,Ji,Ja,Jb],[0x2a2a2a2a2a2a2a2a,Je,Ja,Jb,Jf],[Ki,Je,Ji,Ja,Jb],[Ki,Je,Ja,Jb,Jf],[Q1,Je,Ja,Jb,Jf],[0x7070707070707070,Je,Ja,Jb,Jf],[0x8080808080808080,Je,Ja,Jb,Jf],[Qc,Ke,Ja,Jb,Jf],[Ke,Je,Jx,Ja,Jf],[Ke,Je,Ji,Ja,Jb],[0xa2a2a2a2a2a2a2a2,Je,Ja,Jb,Jf],[Je,Vg,Ja,Jb,Jf],[Je,0xc4c4c4c4c4c4c4c4,Ja,Jb,Jf],[Je,Ji,Ja,Jb,KH],[Je,Ja,Jb,QG],[Je,Ja,Jb,0xf8f8f8f8f8f8f8f8,Jf],[Je,Ja,Jb,KH,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 12) (nx := s5_x_3) (decHints s5_P 52 [0x97705324b530205b,0xb81401202804a391,0xa21b0290b1071200,138161825025]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 29 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[JM,Je,Ja,Jb],[Kh,Je,Ja,Jb,Jf],[JB,Je,Ja,Jb,Jf],[Qt,Je,Ja,Jb,Jf],[Qc,Je,Ja,Jb,Jf],[Ke,Je,Ja,Jb,Jf],[Je,Jx,Ja,Jb,Jf],[Je,Ji,Ja,Jb],[Je,Ji,Ja,Jb,Jf],[Je,Ja,J6,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 29) (nx := s5_x_4) (decHints s5_P 106 [0x2c900c160410105c,0x0b1a20215eb67384,0x02020fb1201b2b53,0x16b01db63c3b0102,0x0b7b46b0cb13b40a,0x512021587b9b3b8b,0xb1ab1c2708b15b02,0x2020202b1bb4c201,538977457]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 10 = s5_d_5.length := rfl
def s5_d_6 : List (List Nat) := [[Je,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 10) (nx := s5_x_5) (decHints s5_P 17 [0x1600b541a390172b,32795]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_x_6 := toC16 s5_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_6 : 1 = s5_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 0x038e038e038e038e
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (255,4,[0,1,2],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (1285,3,[1,3],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(255,4,[0,1,2],false),(43690,3,[3,2,1],true),(1285,3,[1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,s6_s_2,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,7,8,9],[0,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,128,256,512]
def s6_QM : List Nat := [1,16,32,64,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,4,12,3,6,5,7,9,8,10,13,11,15,26],[14,27,28,31,16,17,18,19,20,21,22,23,24,25,29,30],[32]]
def s6_d_2 : List (List Nat) := [[JM,Jb,Vq],[JM,QI,JN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[0x00ae00ae00ae00ae,Ja,Jb,Jf],[JM,JB,Jb,JN],[JM,K7,Je,Jb],[JM,K7,Jb,JN],[JM,Je,Kf,KR],[JM,QB,Jb,JN],[JM,Jb,Kf,JN],[QS,Ja,Jb,JN],[Je,Ja,QI,Jf],[Qz,Ja,Kf,Jf],[Ja,Jb,Vq,Jf],[Ja,QI,Jf,JN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 5 [217943]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 12 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[0x000c000c000c000c,Je,Ja,Jb,Jf],[JM,JB,Je,Jb,Jf],[JM,Je,Ja,Jb,JN],[JM,Je,Ja,Jb,Ql],[JM,Je,Ja,Jb,KR],[JM,Je,Jb,Kf,Jf],[JM,Ja,Jb,JN],[0x00ee00ee00ee00ee,Je,Ja,Jb,Jf],[QS,Je,Ja,Jb,Jf],[JB,Je,Ja,Kf,Jf],[JB,Je,Jb,Jf,Ql],[JB,Qz,Ja,Jb,Jf],[JB,Ja,Jb,Jf,JN],[K5,Ja,Jb,Jf,JN],[0x0f0c0f0c0f0c0f0c,Je,Ja,Jb,Jf],[K7,Je,Ja,Jb,Jf],[K7,Ja,Jb,Jf,JN],[0x3330333033303330,Je,Ja,Jb,Jf],[Je,QB,Ja,Jb,Jf],[Je,Vh,Ja,Jb,Jf],[Je,Ja,Jb,Qi,Jf],[Je,Ja,Jb,Jf,0xff0cff0cff0cff0c],[Je,Ja,Jb,Jf,0xff44ff44ff44ff44],[Je,Ja,Jb,Jf,0xfffcfffcfffcfffc],[Je,Ja,Kf,Jf,KR],[Je,Jb,Kf,Jf,Ql],[Qz,Ja,Jb,Jf],[QB,Ja,Jb,Jf,JN],[Ja,Jb,Kf,Jf,JN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 12) (nx := s6_x_3) (decHints s6_P 54 [0x26a390189873023b,0x170102031b24040b,0x52180202102b2026,0x00000b192a015b04]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 29 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[QR,Ja,Jb,Jf],[JM,Je,Ja,Jb,Jf],[JB,Je,Ja,Jb,Jf],[Jq,Je,Ja,Jb,Jf],[Je,Ja,0xeeeeeeeeeeeeeeee,Jb,Jf],[Je,Ja,Jb,Kf,Jf],[Je,Ja,Jb,Jf,JN],[Je,Ja,Jb,Jf,Ql],[Je,Ja,Jb,Jf,KR],[Ja,Jb,Jf,JN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 29) (nx := s6_x_4) (decHints s6_P 106 [0x1650c0102010105c,0x51c143c5b0863a97,0x20212c20231b43b0,0xa7b48b00b2102020,0xb71020202b4b16b4,0x611b7b202010bb2e,0x4bfb816b061ab4b0,0xb24c913b8b010db5,10166300]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 10 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[Je,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 10) (nx := s6_x_5) (decHints s6_P 17 [0x30b17a015496801b,4139]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_6 : 1 = s6_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 0xace8ace8ace8ace8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (255,4,[0,1,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (17476,3,[2,3],false) := mkSlice (w := 2) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(255,4,[0,1,2],false),(65280,3,[0,1,2],false),(17476,3,[2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,s7_s_2,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,5,6,7,10,11,13,15],[0,1,2,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64,128,1024,2048,8192,32768]
def s7_QM : List Nat := [1,2,4,16,256,512,4096,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,0,2,3,7,10,4,8,9,11,5,6,12,13,14,15],[16,17,18,19,20,21]]
def s7_d_3 : List (List Nat) := [[JM,JB,Je,QC],[JM,JB,Je,Qi],[JM,Q2,Ja,Jb],[QT,Je,Jb,Jf],[QT,Je,Jb,JN],[K5,Jp,Ja,JN],[Jp,Ja,QD,JN],[Q2,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [19]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 8 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[JM,JB,Je,Jb],[JM,JB,Je,Jb,Jf],[JM,Je,Ja,QC,Jb],[JM,Je,Ja,Jb,Qi],[JB,Je,Jx,Jb,Jf],[K5,Je,Ja,Jb,Jf],[K5,Je,Ja,Jb,JN],[Jp,Ja,Jb,KQ,Jf],[Jp,Ja,Jb,Jf,JN],[Jp,Ja,Jb,JN],[0x5550555055505550,Je,Ja,Jb,Jf],[Je,0xaafaaafaaafaaafa,Ja,Jb,Jf],[Je,0xcc0ccc0ccc0ccc0c,Ja,Jb,Jf],[Je,Vh,Ja,Jb,Jf],[Je,Ja,QC,Jb,Jf],[Je,Ja,QD,Jb,Jf],[Je,Ja,QD,Jb,JN],[Je,Ja,Jb,Qi,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 8) (nx := s7_x_3) (decHints s7_P 45 [0x206a123012036109,0x0212127810102710,0x0025124180120b12]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 18 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[JM,Je,Ja,Jb],[JM,Je,Ja,Jb,Jf],[0x00f000f000f000f0,Je,Ja,Jb,Jf],[JB,Je,Ja,Jb,Jf],[Jp,Je,Ja,Jb,Jf],[Kd,Je,Ja,Jb],[Je,Jx,Ja,Jb,Jf],[Je,Ji,Ja,Jb],[Je,Ja,Jb,KQ,Jf],[Je,Ja,Jb,Jf,JN],[Je,Ja,Jb,Jf,KR],[Je,Ja,Jb,JN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 18) (nx := s7_x_4) (decHints s7_P 95 [0x6b9b2031a0b201ab,0x04b1213b20202061,0x2053641020410202,0x41020410101b9510,0x0201091020551010,0x2015b202b210727b,0x00000828b101b120]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 12 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[Je,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 12) (nx := s7_x_5) (decHints s7_P 19 [0x00b18703b1b4914b,2729457173]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 1 = s7_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 0xaccce8d8accce8d8
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (65535,7,[1,2,0,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (1431655765,7,[1,2,4,3],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (4042322160,7,[4,3,1,0],true) := mkSlice (w := 4) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (4278255360,7,[0,1,2,4],false) := mkSlice (w := 8) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(65535,7,[1,2,0,3],false),(1431655765,7,[1,2,4,3],false),(4042322160,7,[4,3,1,0],true),(4278255360,7,[0,1,2,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,s8_s_2,s8_s_3,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(3,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,6,7,11,13,14,15,18,19,22,23,26,27,29,31],[0,1,2,5,8,9,10,12,16,17,20,21,24,25,28,30])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,64,128,2048,8192,16384,32768,262144,524288,4194304,8388608,67108864,134217728,536870912,2147483648]
def s8_QM : List Nat := [1,2,4,32,256,512,1024,4096,65536,131072,1048576,2097152,16777216,33554432,268435456,1073741824]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,1,3,4]]
def s8_d_8 : List (List Nat) := [[Je,Ja,Jb,Jf,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 7 [16855076]) s8_cfg (LevelN_nil true s8_T 7) rfl rfl (by decide +kernel)
def s8_x_8 := toC16 s8_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_8 : 1 = s8_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 0x0888a0f00888a0f0
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,0,4),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3435973836,7,[0,2,4,3],false) := mkSlice (w := 2) s9_B s5_B s5_L (by decide +kernel)
def s9_Z : List SliceD := [(3435973836,7,[0,2,4,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,5,6,7,13,15,19,23,27],[0,1,2,3,8,9,10,11,12,14,16,17,18,20,21,22,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,32,64,128,8192,32768,524288,8388608,134217728]
def s9_QM : List Nat := [1,2,4,8,256,512,1024,2048,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1]]
def s9_d_7 : List (List Nat) := [[Je,Ja,Jb,Jf,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [1]) s9_cfg (LevelN_nil true s9_T 6) rfl rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_7 : 1 = s9_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 0xe8a8ca0ae8a8ca0a
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,1,5),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (4278255360,7,[1,0,2,4],false) := mkSlice (w := 8) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(4278255360,7,[1,0,2,4],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,9,11,14,15,19,21,23,27,29,30,31],[0,2,4,5,6,7,8,10,12,13,16,17,18,20,22,24,25,26,28])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,512,2048,16384,32768,524288,2097152,8388608,134217728,536870912,1073741824,2147483648]
def s10_QM : List Nat := [1,4,16,32,64,128,256,1024,4096,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1]]
def s10_d_7 : List (List Nat) := [[Je,Ja,Jb,Jf,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1]) s10_cfg (LevelN_nil true s10_T 6) rfl rfl (by decide +kernel)
def s10_x_7 := toC16 s10_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_7 : 1 = s10_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 0xacf8acf8acf8acf8
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (17476,3,[2,3],false) := mkSlice (w := 2) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(65280,3,[0,1,2],false),(17476,3,[2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,s11_s_1,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,5,6,7,10,11,13,15],[0,1,2,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,32,64,128,1024,2048,8192,32768]
def s11_QM : List Nat := [1,2,4,256,512,4096,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 2 2 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,3,4,1,5]]
def s11_d_3 : List (List Nat) := [[K3,Je,Jb,Jf],[Va,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[JB,Je,Jb,Jf],[Qt,Je,Ja,Jb,Jf],[Je,Ja,J6,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 4 [4611]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[Je,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 6 [2371845]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 1 = s11_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 0x2e2e2e2e2e2e2e2e
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32]
def s12_QM : List Nat := [1,16,64,128]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_2 : List (List Nat) := [[Je,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_2 : 1 = s12_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)

def s13_T : Nat := 0x038a038a038a038a
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(3855,3,[0,3,1],false),(43690,3,[3,2,1],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_s_0,s13_s_1,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,128,256,512]
def s13_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3,4]]
def s13_d_3 : List (List Nat) := [[QR,Ja,Jb,Jf],[Je,Ja,Kf,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 2 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[Je,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 2) (nx := s13_x_3) (decHints s13_P 5 [12820]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 1 = s13_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 0xacccf8d8acccf8d8
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (4042322160,5,[4,3,1,0],true) := mkSlice (w := 4) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (255,3,[1,2,0],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (5570645,3,[1,2,4],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (808464432,3,[4,0,3],true) := mkSlice (w := 4) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (4042260480,3,[0,1,3],false) := mkSlice (w := 20) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (1140868096,3,[2,4],false) := mkSlice (w := 10) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(4278255360,6,[0,1,2,4],false),(4042322160,5,[4,3,1,0],true),(255,3,[1,2,0],false),(5570645,3,[1,2,4],false),(808464432,3,[4,0,3],true),(4042260480,3,[0,1,3],false),(1140868096,3,[2,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_s_0,s14_s_1,s14_s_2,s14_s_3,s14_s_4,s14_s_5,s14_s_6,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(5,[]),(2,[]),(1,[]),(3,[]),(4,[]),(0,[]),(1,[(2,0,3)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,4,6,7,11,12,13,14,15,18,19,22,23,26,27,29,31],[0,1,2,5,8,9,10,16,17,20,21,24,25,28,30])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,16,64,128,2048,4096,8192,16384,32768,262144,524288,4194304,8388608,67108864,134217728,536870912,2147483648]
def s14_QM : List Nat := [1,2,4,32,256,512,1024,65536,131072,1048576,2097152,16777216,33554432,268435456,1073741824]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 8 8 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,5,4,8,3,9,15,6,10,11,12,14,7,13],[16,17,18,19,20,21,22,23,24,25]]
def s14_d_4 : List (List Nat) := [[Jp,Ja,J6,Ku],[Je,Q9,Ja,J6,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 3 [325]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 2 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[JI,JG,Je,Ja,Jb,Jf],[JI,Je,Ja,J6,Jd],[K3,Je,J6,Jb,Jd],[Jp,Je,Ja,J6,Jd],[Jp,Ja,Jb,Jf,Ku],[JG,J5,Je,Ja,Jb,Jf],[JG,Je,Ja,J6,Jb],[JG,Ja,Jb,Jf,Ku],[J5,Je,Ja,Jb,Jf,Jd],[Je,Q9,Ja,Jb,Jf,Jd],[Je,Vi,Jb,Jf,Jd],[Je,Vi,Jb,Jf,Ku],[Je,Ja,J6,Jb,Ku],[Je,Ja,Jb,0xff003300ff003300,Jd],[Je,Ja,Jb,Vv,Jd],[Je,Ja,Jb,Vv,Ku],[Je,J6,Jb,0xfcccfcccfcccfccc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 2) (nx := s14_x_4) (decHints s14_P 67 [0x101204323210172a,0x0420215410145140,0x1010103721210121,0x1412103014142514,560]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 17 = s14_d_5.length := rfl
def s14_d_6 : List (List Nat) := [[0x0000cccc0000cccc,Je,Ja,Jb,Jf,Jd],[JI,Je,Ja,Jb,Jf,Jd],[Jp,Je,Ja,Jb,Jf,Jd],[JG,Je,Ja,Jb,Jf],[JG,Je,Ja,Jb,Jf,Jd],[Je,Jx,Ja,Jb,Jf,Jd],[Je,JJ,Ja,Jb,Jf,Jd],[Je,Ja,J6,Jb,Jd],[Je,Ja,Jh,Jb,Jf,Jd],[Je,Ja,Jb,Jf,Jd,Ku],[Je,Ja,Jb,Jf,Ku]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 17) (nx := s14_x_5) (decHints s14_P 117 [0x0106b13ab01030eb,0x0212017213512013,0x4b3b280b0601b101,0x20208105b12022b0,0x403030321293053b,0x0a3db02b29b100b6,0x1212121210762013,0x1b0bb10107b10820,54494083256]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 11 = s14_d_6.length := rfl
def s14_d_7 : List (List Nat) := [[Je,Ja,Jb,Jf,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 11) (nx := s14_x_6) (decHints s14_P 20 [0x4b0b1b7b6b0a608b,0x00009765b8952b06]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_x_7 := toC16 s14_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_7 : 1 = s14_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 0x003faf2a003faf2a
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3435973836,7,[0,3,2,4],false) := mkSlice (w := 2) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(3435973836,7,[0,3,2,4],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_s_0,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,5,8,9,10,11,13,15,16,17,18,19,20,21],[0,2,4,6,7,12,14,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32,256,512,1024,2048,8192,32768,65536,131072,262144,524288,1048576,2097152]
def s15_QM : List Nat := [1,4,16,64,128,4096,16384,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1]]
def s15_d_7 : List (List Nat) := [[Je,Ja,Jb,Jf,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1]) s15_cfg (LevelN_nil true s15_T 6) rfl rfl (by decide +kernel)
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 1 = s15_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T : Nat := 0xaac0ee80aac0ee80
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (4042322160,7,[0,1,3,4],false) := mkSlice (w := 4) s16_B s7_B s7_L (by decide +kernel)
def s16_Z : List SliceD := [(4042322160,7,[0,1,3,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_s_0,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[7,9,10,11,13,14,15,22,23,25,27,29,31],[0,1,2,3,4,5,6,8,12,16,17,18,19,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [128,512,1024,2048,8192,16384,32768,4194304,8388608,33554432,134217728,536870912,2147483648]
def s16_QM : List Nat := [1,2,4,8,16,32,64,256,4096,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456,1073741824]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1]]
def s16_d_7 : List (List Nat) := [[Je,Ja,Jb,Jf,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [1]) s16_cfg (LevelN_nil true s16_T 6) rfl rfl (by decide +kernel)
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 1 = s16_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 0x025a025a025a025a
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (51,3,[0,2],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (204,3,[0,2],false) := mkSlice (w := 2) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(51,3,[0,2],false),(204,3,[0,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_s_0,s17_s_1,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,64,512]
def s17_QM : List Nat := [1,4,32,128,256,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[1,0,3,2,4,5,6]]
def s17_d_3 : List (List Nat) := [[0x00fa00fa00fa00fa,Je,Ja,Jb],[Kh,Jp,Ja,Jf],[Je,Ja,Jb,0xffa0ffa0ffa0ffa0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_3 : 3 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[Kh,Je,Ja,Jb,Jf],[Jp,Je,Ja,Jb,Jf],[Ke,Je,Ja,Jb,Jf],[Je,Ja,Jb,KQ,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 3) (nx := s17_x_3) (decHints s17_P 11 [0x0000031401202105]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 4 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[Je,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 4) (nx := s17_x_4) (decHints s17_P 8 [37044486]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 1 = s17_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def stop_T : Nat := 0xfcf0cc004840d850
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,3,11),(4,4,20),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18374966859414961920,9,[5,1,2,4,0],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,8,[1,3,2,4,0],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (6148914691236517205,8,[2,1,5,3,4],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (14757395258967641292,8,[5,3,2,4,0],false) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,8,[0,3,1,4,5],true) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446462603027742720,8,[5,1,3,2,0],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4278255360,7,[1,2,0,4],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6124988953138320640,7,[1,2,5,4],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (17294086455919964160,7,[0,4,1,5],true) := mkSlice (w := 12) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (18374686483949813760,7,[5,1,2,0],false) := mkSlice (w := 24) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (5787213827046133840,6,[5,3,4,1],true) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (14757170082422194176,6,[5,3,2,0],false) := mkSlice (w := 18) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (13889313184910721216,5,[0,4,3,5],true) := mkSlice (w := 6) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (4026593280,4,[0,4,1],true) := mkSlice (w := 12) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (6124895494649937920,4,[1,2,5],false) := mkSlice (w := 24) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (52428,3,[3,2,0],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (65280,3,[1,2,0],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (75058848482372,3,[3,2,5],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (93458488382720,3,[1,2,5],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (9259542123273814144,3,[5,3,4],false) := mkSlice (w := 7) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (9838113388281462784,3,[5,3,2],false) := mkSlice (w := 19) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (11529390970613309440,3,[5,1,4],false) := mkSlice (w := 13) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (12249790989299875840,3,[5,1,2],false) := mkSlice (w := 25) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (3422552064,3,[0,2],false) := mkSlice (w := 26) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (4503668347895824,3,[4,5],true) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (1152939097061330944,3,[4,5],true) := mkSlice (w := 12) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(18374966859414961920,9,[5,1,2,4,0],false),(4294967295,8,[1,3,2,4,0],false),(6148914691236517205,8,[2,1,5,3,4],false),(14757395258967641292,8,[5,3,2,4,0],false),(17361641481138401520,8,[0,3,1,4,5],true),(18446462603027742720,8,[5,1,3,2,0],false),(4278255360,7,[1,2,0,4],false),(6124988953138320640,7,[1,2,5,4],false),(17294086455919964160,7,[0,4,1,5],true),(18374686483949813760,7,[5,1,2,0],false),(5787213827046133840,6,[5,3,4,1],true),(14757170082422194176,6,[5,3,2,0],false),(13889313184910721216,5,[0,4,3,5],true),(4026593280,4,[0,4,1],true),(6124895494649937920,4,[1,2,5],false),(52428,3,[3,2,0],false),(65280,3,[1,2,0],false),(75058848482372,3,[3,2,5],false),(93458488382720,3,[1,2,5],false),(9259542123273814144,3,[5,3,4],false),(9838113388281462784,3,[5,3,2],false),(11529390970613309440,3,[5,1,4],false),(12249790989299875840,3,[5,1,2],false),(3422552064,3,[0,2],false),(4503668347895824,3,[4,5],true),(1152939097061330944,3,[4,5],true)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,stop_s_24,stop_s_25,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(24,[]),(23,[]),(19,[]),(15,[]),(13,[]),(22,[]),(6,[(0,1,3)]),(17,[]),(10,[]),(11,[]),(8,[(1,0,3)]),(9,[(1,0,3)]),(6,[]),(14,[]),(8,[]),(6,[(0,1,3),(3,4,2)]),(16,[]),(20,[]),(7,[]),(21,[]),(4,[(2,3,4),(1,0,4)]),(12,[]),(6,[(0,1,3),(1,4,2)]),(8,[(1,0,3),(2,4,1)]),(3,[(1,0,4)]),(8,[(1,0,3),(0,4,1)]),(9,[]),(5,[(3,0,3),(1,0,4)]),(4,[(2,3,4),(1,0,4),(0,6,1)]),(1,[(2,2,4),(0,2,3)]),(3,[(1,0,4),(0,5,1)]),(7,[(1,0,2)]),(25,[]),(10,[(2,0,2)]),(4,[(2,3,4)]),(6,[(2,1,2),(0,1,3),(3,5,2)]),(1,[(2,3,4)]),(4,[(1,3,4)]),(1,[(0,0,1),(2,0,4)]),(3,[(1,0,4),(0,5,3)]),(1,[(2,0,4)]),(5,[(3,0,3),(1,0,4),(0,6,2)]),(4,[(2,3,4),(1,0,4),(2,6,3)]),(3,[(0,2,3),(3,5,1)]),(3,[(3,0,2),(0,2,3),(1,0,4)]),(6,[(2,1,2),(0,1,3),(1,5,2)]),(3,[(0,2,3)]),(3,[]),(2,[(0,0,4),(1,5,2)]),(5,[(3,0,3)]),(4,[(2,3,4),(1,0,4),(0,6,3)]),(1,[(2,2,4)]),(1,[(0,3,4)]),(5,[(1,0,4),(0,5,3)]),(7,[(0,1,3)]),(1,[(2,2,4),(0,2,3),(0,1,4)]),(2,[(3,2,4)]),(3,[(3,0,2),(0,2,3)]),(3,[(0,2,3),(1,0,4)]),(1,[(0,2,3),(2,0,4)]),(1,[(0,0,1),(0,2,3),(2,0,4)]),(1,[(0,0,2),(0,0,1)]),(4,[(0,1,2),(1,5,3)]),(7,[(3,0,3)]),(5,[(3,0,3),(2,2,3),(1,0,4)]),(1,[(0,0,2)]),(3,[(3,0,2),(1,0,4)]),(5,[(1,0,4),(2,5,3)]),(3,[(2,2,4),(0,2,3)]),(1,[(0,2,4)]),(2,[(3,2,4),(0,2,3)]),(1,[(0,2,4),(0,1,4)]),(10,[(3,0,2)]),(10,[(0,0,2)]),(1,[(0,0,1),(0,0,2),(2,6,4)]),(1,[(0,0,2),(2,5,4)]),(1,[(0,1,4),(0,5,0)]),(5,[(1,0,4),(2,5,3),(0,6,2)]),(2,[(2,0,2),(0,0,4),(1,6,2)]),(5,[(3,0,3),(1,0,4),(2,6,3)]),(4,[(2,3,4),(0,1,2),(1,0,4)]),(5,[(3,0,4)]),(5,[(1,0,3)]),(0,[(0,2,3),(1,0,4),(3,6,2),(2,5,0)]),(1,[(2,2,4),(0,2,3),(3,6,1)]),(1,[(2,0,4),(0,2,3),(1,5,6)]),(0,[(1,0,4),(3,5,1)]),(1,[(2,0,4),(3,5,3)]),(1,[(0,0,1),(2,0,4),(3,6,3)]),(4,[(0,1,2),(1,3,4)]),(4,[(2,3,4),(0,1,2)]),(1,[(0,1,4),(0,3,4)]),(0,[(3,0,3),(1,0,4),(0,6,2)]),(5,[(3,0,3),(1,0,4),(0,6,3)]),(3,[(3,0,2)]),(2,[(0,2,4)]),(5,[(1,3,4)]),(4,[(3,0,3),(1,5,4)]),(1,[(2,0,4),(0,2,4)]),(1,[(2,0,4),(0,0,1),(0,2,4)]),(1,[(0,0,1),(2,0,4),(3,6,2)]),(1,[(2,0,4),(3,5,2)]),(12,[(2,0,3)]),(5,[(3,0,3),(1,0,3)]),(5,[(3,0,3),(2,2,3)]),(4,[(2,1,3),(1,3,4)]),(1,[(0,1,4),(3,5,0)]),(5,[(3,0,3),(3,5,2),(1,0,4)]),(1,[(0,0,1),(0,2,4)]),(5,[(2,3,4)]),(3,[(0,2,3),(1,5,1)]),(0,[(1,0,4),(0,5,1)]),(3,[(0,2,3),(3,0,4)]),(1,[(0,2,3),(2,0,4),(2,2,4)]),(1,[(0,0,1),(0,2,3),(2,0,4),(2,2,4)]),(3,[(3,0,4)]),(5,[(3,0,3),(3,5,2)]),(5,[(1,0,4),(0,5,3),(0,5,2)]),(1,[(0,2,3),(0,1,4),(1,5,6),(0,0,7)]),(1,[(0,2,3),(1,5,4),(0,0,6)]),(4,[(2,1,3),(2,3,4),(1,0,4)]),(1,[(0,0,4)]),(4,[(1,0,4),(0,1,2),(1,6,3)]),(3,[(2,2,4)]),(0,[(1,0,4),(3,5,1),(3,6,3)]),(1,[(2,0,4),(3,5,1)]),(1,[(2,2,4),(0,0,1),(2,0,4)]),(1,[(2,0,4),(2,2,4)]),(18,[]),(4,[(1,3,4),(0,1,2),(1,6,3)]),(5,[(3,0,3),(1,0,4),(0,6,3),(0,6,2)]),(1,[(0,2,3),(0,1,4),(3,6,0)]),(1,[(0,2,3),(2,0,4),(3,6,1)]),(1,[(0,0,4),(0,2,3)]),(2,[(0,1,3),(3,5,2)]),(1,[(0,2,3),(0,0,1),(0,6,4)]),(0,[(3,0,3),(2,2,4)]),(0,[(2,2,4),(0,2,3),(1,6,0)]),(1,[(2,2,4),(0,1,4)]),(1,[(2,2,4),(0,0,1),(0,2,3)]),(1,[(2,2,4),(3,5,1)]),(1,[(2,3,4),(3,5,2)]),(1,[(2,2,4),(2,0,4),(0,2,3),(1,6,7)]),(4,[(2,3,4),(1,3,4)]),(4,[(2,1,3),(2,3,4)]),(5,[(2,2,3),(3,5,1)]),(5,[(2,1,3),(0,5,2)]),(3,[(0,1,2)]),(3,[(2,1,4)]),(5,[(0,1,3),(3,5,2)]),(5,[(3,0,4),(2,2,3)]),(1,[(0,2,4),(0,1,4),(3,6,0)]),(1,[(0,1,4),(3,5,0),(0,2,3),(1,6,7)]),(4,[(2,3,4),(3,5,1),(1,0,4)]),(1,[(0,2,4),(2,0,4),(3,6,1)]),(1,[(0,2,4),(0,0,4)]),(4,[(2,3,4),(1,0,4),(0,1,2),(1,7,3)]),(1,[(0,2,4),(0,0,1),(0,6,4)]),(1,[(0,1,4),(2,3,4)]),(1,[(2,3,4),(3,5,1)]),(1,[(2,2,4),(0,0,1)]),(1,[(0,3,4),(3,5,2)]),(5,[(2,3,4),(3,5,2)]),(1,[(2,2,3)]),(1,[(0,1,4),(2,0,4)]),(1,[(0,0,4),(2,0,4)]),(1,[(2,0,4),(0,0,1),(0,6,4)]),(0,[]),(3,[(3,0,4),(1,0,4)]),(9,[(2,1,3)]),(4,[(2,3,4),(3,5,1)]),(4,[(2,3,4),(0,1,2),(1,5,6)]),(4,[(1,2,4),(0,1,2),(1,6,3)]),(4,[(2,3,4),(0,1,2),(1,6,3)]),(8,[(2,1,2)]),(3,[(2,1,4),(3,5,3)]),(0,[(0,1,2),(1,5,0)]),(0,[(3,0,4),(2,2,3)]),(1,[(0,1,4),(3,5,3)]),(1,[(0,1,4),(0,5,2)]),(2,[(0,2,3),(0,2,4)]),(1,[(0,2,3),(0,1,4),(3,6,2)]),(1,[(2,2,4),(0,2,3),(0,1,4),(1,6,7),(0,0,8)]),(1,[(2,2,4),(0,1,4),(3,6,0),(0,2,3),(1,7,8)]),(1,[(0,2,3),(2,2,4),(0,1,4),(3,7,0)]),(1,[(0,2,3),(2,2,4),(1,5,4),(0,0,7)]),(1,[(2,2,4),(0,2,3),(2,0,4),(3,7,1)]),(1,[(0,0,4),(0,2,3),(2,2,4)]),(1,[(0,2,3),(0,0,4),(3,6,2)]),(1,[(0,0,1),(0,2,4),(3,6,0)]),(1,[(2,2,4),(0,2,3),(0,0,1),(0,7,4)]),(1,[(0,0,1),(0,5,4),(3,6,0)]),(1,[(0,0,2),(0,1,4)]),(1,[(0,0,2),(0,0,4)]),(1,[(0,0,2),(0,0,1),(0,6,4)]),(1,[(0,0,2),(3,5,4)]),(0,[(3,0,2),(2,3,4)]),(5,[(2,2,3),(2,3,4)]),(1,[(0,2,3),(2,2,4),(3,6,1)]),(1,[(0,0,2),(1,5,4)]),(1,[(0,0,1),(0,0,2),(1,6,4)]),(1,[(2,0,4),(3,5,3),(3,6,2)]),(1,[(0,0,1),(2,0,4),(3,6,3),(3,7,2)]),(1,[(0,2,4),(3,5,0)]),(1,[(0,0,2),(0,5,4)]),(5,[(2,1,4),(3,5,3)]),(5,[(0,1,2),(2,1,4),(3,6,3)]),(0,[(0,2,3),(1,5,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,6,11,12,14,15,22,27,30,42,43,46,47,52,53,54,55,58,59,60,61,62,63],[0,1,2,3,5,7,8,9,10,13,16,17,18,19,20,21,23,24,25,26,28,29,31,32,33,34,35,36,37,38,39,40,41,44,45,48,49,50,51,56,57])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,64,2048,4096,16384,32768,4194304,134217728,1073741824,4398046511104,8796093022208,70368744177664,140737488355328,4503599627370496,9007199254740992,18014398509481984,36028797018963968,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,32,128,256,512,1024,8192,65536,131072,262144,524288,1048576,2097152,8388608,16777216,33554432,67108864,268435456,536870912,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,17592186044416,35184372088832,281474976710656,562949953421312,1125899906842624,2251799813685248,72057594037927936,144115188075855872]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 208 208 2199023255551 23 41 2199023255552 (ofL [2199023255553,4194304,17592186044424,33554432,140737488355392,268435456,1125899906843136,2147483648,9007199254745088,17179869184,72057594037960704,137438953472,576460752303685632,1099511627776,2097152,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,8796093022207]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,3,5,7,4,6,8,16,17,10,9,11,19,13],[32,15,12,14,18,22,21,27,25,20,24,54,128,26,23,72],[30,29,33,28,208,41,31,53,34,209,289,35,212,218,39,44],[217,43,58,210,215,220,229,240,261,292,45,46,49,213,214,221],[272,38,42,48,56,73,211,216,219,222,228,291,40,60,226,227],[241,242,250,254,269,286,287,36,61,63,230,243,245,249,259,267],[277,285,288,50,51,55,59,65,69,169,235,244,252,258,274,283],[290,37,57,66,223,233,239,248,257,260,275,278,293,294,295,302],[307,313,322,335,345,474,47,225,232,234,251,253,255,256,266,270],[273,276,280,282,296,321,323,326,342,374,376,381,397,452,52,64],[67,82,86,95,96,224,231,237,246,262,264,279,284,297,303,304],[306,311,314,317,328,336,340,362,363,365,366,368,372,375,392,396],[407,411,459,493,496,524,525,62,70,71,74,75,76,109,121,236],[268,281,298,299,320,325,327,333,337,341,343,344,351,352,356,361],[364,367,384,391,393,394,395,398,408,413,428,444,446,462,463,467],[468,475,500,503,512,529,537,78,79,80,81,84,94,141,238,247],[263,265,271,300,308,309,310,312,324,332,334]]
def stop_d_2 : List (List Nat) := [[Jk,Jl,Kv],[Jj,Jm,Kv]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [156]) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_2 : 2 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[Jt,Jk,Jl,Ju],[Jt,Jj,Jm,Ju],[Jk,Jl,Qf,Jh],[Jk,Jl,Ka,Jh],[Jk,Jl,Ja,Kr],[Jk,Jl,Ja,Ks],[Jk,Jh,Kv,Jc],[Jl,Jb,Kv,Jg],[Jj,Jh,Vs,Jg],[Jj,Jh,Kv,Jg],[K4,Je,Ja,JR],[K4,Ja,JR,Jg],[Jm,Jb,Kv,Jc],[Qf,Jh,JF,Jg],[Ka,Jh,JF,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 2) (nx := stop_x_2) (decHints stop_P 11 [0x01ec9c09cec19c8d,236]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 15 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[Jt,Jk,Jl,Ji,Jh],[Jt,Jk,Jh,Ju,Jc],[Jt,Jl,Jm,Ji,Jb],[Jt,Jl,Jb,Ju,Jg],[Jt,Jj,Jm,Ji,Jh],[Jt,Jj,Jh,Ju,Jg],[Jt,Jo,Jm,Ji,Jb],[Jt,Jm,Jb,Ju,Jc],[Jk,Jl,JP,Ja,Jh],[Jk,Jl,Jz,Ja,Jh],[Jk,Jl,JC,Ja,Jh],[Jk,Jl,J0,Jh,Jf],[Jk,Jl,Ja,JA,Jn],[Jk,Jl,Ja,Jh,Qj],[Jk,Jl,Ja,Jh,JO],[Jk,Jl,Ja,Jh,J1],[Jk,Jl,Ja,Jh,Qk],[Jk,Jl,Ja,Jh,JZ],[Jk,Jl,Ja,JR,Jn],[Jk,Jl,Ja,Ju,Jg],[Jk,Kg,Ja,Jh,Jf],[Jk,Kg,Ja,J7,Jf],[Jk,Jo,Jz,Ja,Jh],[Jk,0x0c00cc004c40cc40,Jh,Jc,Jg],[Jk,K1,Jh,Jc,Jg],[Jk,Jm,Ja,Ju,Jc],[Jk,K9,Ja,Jh,Jc],[Jk,Jq,Jh,Ju,Jc],[Jk,Ka,Jh,Jc],[Jk,Ja,Jh,Qh,Jc],[Jk,Ja,Jh,Kr,Jc],[Jk,Ja,Jh,Ks,Jc],[J4,Jj,Ji,Jh,Jg],[JL,Jj,JT,Jh,Jg],[JL,Jj,Je,Ju,Jv],[JL,Jj,Jh,Ju,Jg],[Jl,Jz,Je,Ja,JR],[Jl,Jz,Ja,JR,Jg],[Jl,Qf,Jh,Jb,Jg],[Jl,Qf,Jb,Jd,Jg],[Jl,Ka,Jh,Jb,Jg],[Jl,Ka,Jb,Jd,Jg],[Jl,Ja,JR,JS,Jg],[Jl,Ja,Jb,Kr,Jg],[Jl,Ja,Jb,Ks,Jg],[Jj,K1,Jh,Jg],[Jj,Jm,Jq,Ji,Jh],[Jj,Jm,Ja,Ju,Jg],[Jj,JT,JU,Jh,Jg],[Jj,K9,Ja,Jh,Jg],[Jj,Jq,Je,Ju,Jv],[Jj,Jq,Jh,Ju,Jg],[Jj,Je,Ja,Jh,Kr],[Jj,Ji,Qg,Jg],[Jj,Ka,Jh,Jd,Jg],[Jj,Ka,Jh,Jg],[Jj,Ja,Jh,Qh,Jg],[Jj,Ja,Jh,QE,Jg],[Jj,Ja,Jh,QF,Jg],[Jj,Ja,Jh,Kr,Jg],[Jj,Ja,Jh,Ks,Jg],[Jj,Ja,Ks,Jd,Jg],[Jo,Ka,Jh,Jb,Jg],[Jo,Ja,Jb,Ks,Jg],[KY,Ji,Jb,Jd,Jg],[Jz,KM,Ja,Jb,Jg],[Jz,KN,Ja,Jh,Jg],[Jz,KN,Ja,Jd,Jg],[Jz,Qv,Ja,Jb,Jg],[Jz,Ja,Jh,JF,Jg],[QU,Jm,Ja,Jh,Jc],[QU,Jm,Ja,Jd,Jc],[K4,Jm,Je,Ja,Jb],[K4,Jm,Ja,Jb,Jg],[Jm,Jq,Jb,Ju,Jc],[Jm,Jp,Ja,Ju,Jc],[KM,Je,Ja,JR,Jf],[KM,Ja,JR,Jf,Jg],[Jq,Jp,Ju,Jc,Jv],[Jp,Ja,Jh,Kr,Jc],[Ji,KE,Jb,JH,Jg],[Ji,KE,Jb,Jd,Jg],[Ji,Jb,Vw,Jd,Jg],[J0,Jh,JF,Jf,Jg],[Ja,Jh,JF,Qj,Jg],[Ja,Jh,JF,J1,Jg],[Ja,Jh,JF,Qk,Jg],[Ja,Jh,JF,JZ,Jg],[Jh,Jb,Vs,Jc,Jg],[Jh,Jb,Kv,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 15) (nx := stop_x_3) (decHints stop_P 72 [0x9d3139c30f9c193f,0x5ad1ec5d3ec039c0,0xb0f5b8d20ffdec01,0xdfb0f6b0df411d9c,0x0fd0f2d20f01d7b0,0x0920f1db0fe0f8d4,0x0194e0f0323c0fec,0xfe0f40f3051d0f2d,0x0000030f5dad9dc0]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 90 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[Jt,Jk,Jl,Ja,Jh,Jf],[Jt,Jk,Ji,Jh,Jc],[Jt,Jl,Jm,Ja,Jb,Jf],[Jt,Jl,Ji,Jh,Jb,Jg],[Jt,Jl,Ji,Jb,Jd,Jg],[Jt,Jj,Jm,Ja,Jh,Jf],[Jt,Jj,Ji,Jh,Jd,Jg],[Jt,Jj,Ji,Jh,Jg],[Jt,Jj,Ji,Js,Jd],[Jt,Jo,Jm,Ja,Jb,Jf],[Jt,Jo,Ji,Jh,Jb,Jg],[Jt,Jo,Ji,Js,Jb,Jd],[Jt,Jm,Ji,Jh,Jb,Jc],[Jt,Jm,Ji,Jb,Jd,Jc],[Jt,Ji,Jb,J3,Jd,Jg],[Jt,Jh,Jb,Ju,Jc,Jg],[Jk,Jl,Jr,Ja,Jh,Jg],[Jk,Jl,Jm,Ja,Jh,Jf],[Jk,Jl,Jm,Ja,Jf,Jg],[Jk,Jl,Je,Ja,Jh,Jn],[Jk,Jl,Ji,Ja,Jh,Jg],[Jk,Jl,JD,Ja,Jh,Jf],[Jk,Jl,Ja,JA,Jf,Jg],[Jk,Jl,Ja,Jh,JV,Jg],[Jk,Jl,Ja,Jh,Jn],[Jk,Jl,Ja,Jh,Jn,Jd],[Jk,Jl,Ja,Jh,Jn,Jg],[Jk,Jl,Ja,Jh,JS,Jg],[Jk,Jl,Ja,Jh,Jf,Kj],[Jk,Jl,Ja,Jh,Jf,JK],[Jk,Jl,Ja,JR,Jf,Jg],[Jk,Jj,Jq,Ji,Jh,Jc],[Jk,Jo,Jr,Ja,Jh,Jg],[Jk,Jo,Jm,Ja,Jh,Jf],[Jk,Jo,Ja,Jh,Jn],[Jk,JP,Ja,Jh,Jc],[Jk,Kk,Ja,Jh,Jc,Jg],[Jk,Ky,Jh,Jf,Jc,Jg],[Jk,Jz,Jm,Ja,Jh,Jc],[Jk,Jz,Jm,Ja,Jd,Jc],[Jk,Jz,Ja,Jh,Jd,Jc],[Jk,Jz,Ja,Jh,Jc],[Jk,Jz,Ja,Jh,Jc,Jg],[Jk,0x0f00ff000f00af00,Ja,Jh,Jc,Jg],[Jk,Jr,Jm,Ja,Jh,Jc],[Jk,Jr,Jm,Ja,Jd,Jc],[Jk,Jr,Ja,Jh,Jy,Jc],[Jk,Jr,Ja,Jh,Jc,JK],[Jk,Jr,Ja,Jh,KU,Jg],[Jk,Kz,Ja,Jh,Jc,Jg],[Jk,QV,Je,Ja,Jh,Jc],[Jk,QV,Ja,Jh,Jc,Jg],[Jk,Jm,Ji,Ja,Jh,Jc],[Jk,Jm,Ja,Jh,Jn,Jc],[Jk,Jm,Ja,Jh,JS,Jc],[Jk,Jm,Ja,Jh,Jf,Kj],[Jk,Jm,Ja,Jf,Jd,Kj],[Jk,Km,Ja,Jh,Jc,Jg],[Jk,Qa,Ja,Jh,Jf,Jc],[Jk,Jq,Ji,Jh,Jc],[Jk,Je,Ja,Jh,Kb,Jc],[Jk,Je,Ja,Jh,Ju,Jc],[Jk,JU,Ji,Jh,Jc,Jg],[Jk,Ko,Ja,Jh,Jc,Jg],[Jk,JC,Ja,Jh,Jc],[Jk,J0,Jh,Jf,Jc],[Jk,Ja,JA,Jh,Jn,Jc],[Jk,Ja,Jh,JR,Jn,Jc],[Jk,Ja,Jh,J7,Jf,Jc],[Jk,Ja,Jh,Kb,Jc,Jg],[Jk,Ja,Jh,Kq,Jf,Jc],[Jk,Ja,Jh,Ju,Jc,Jg],[Jk,Ja,Jh,JO,Jc],[Jk,Ja,Jh,J1,Jc],[Jk,Ja,Jh,Jf,KT,Jg],[Jk,Ja,Jh,JZ,Jc],[Jk,Ja,J7,Jf,Jc],[KX,Jj,Ja,Jh,Jf,Jg],[J4,Jj,Je,Ji,Jh,Jc],[J4,Jj,Ji,Jb,Jd,Jg],[J4,Jj,Ja,Jh,Jf,Jg],[J4,Ji,Jb,Jd,Jg],[Kx,Ji,Jb,JH,Jg],[Kx,Ji,Jb,Jd,Jg],[JL,Jl,Ji,Jb,Jd,Jg],[JL,Jj,JT,Jb,Jd,Jg],[JL,Jj,Je,Ji,Jh,Jv],[JL,Jj,Je,Jh,Ju,Jc],[JL,Jj,Ji,Jh,Jd,Jg],[JL,Jj,Ji,Jh,Jg],[JL,Jj,Ji,Js,Jd,Jg],[JQ,Jj,Je,Jh,Ju],[Jl,Jj,Ja,Js,Jn,Jd],[Jl,JP,Ja,Jh,Jb,Jg],[Jl,JP,Ja,Jb,Jd,Jg],[Jl,K0,Ja,Jh,Jn,Jg],[Jl,Jz,Jm,Je,Ja,Jb],[Jl,Jz,Jm,Ja,Jb,Jg],[Jl,Jz,Ja,Jh,Jb,Jg],[Jl,Jz,Ja,Jb,Jd,Jg],[Jl,Jr,Jm,Ja,Jb,Jg],[Jl,Jm,Jp,Ja,Jf,Jg],[Jl,Jm,Je,Ja,JR,Jf],[Jl,Jm,Je,Ja,Jb,Jn],[Jl,Jm,Ji,Ja,Jb,Jg],[Jl,Jm,JD,Ja,Jb,Jf],[Jl,Jm,Ja,JR,Jf,Jg],[Jl,Jm,Ja,JF,Jf,Jg],[Jl,Jm,Ja,Jb,JV,Jg],[Jl,Jm,Ja,Jb,Jn,Jg],[Jl,K6,Ja,Jh,Jf,Jg],[Jl,JT,Ja,Jh,Jb,Jg],[Jl,Jp,Ja,Jh,Jn,Jg],[Jl,JC,Ja,Jh,Jb,Jg],[Jl,JC,Ja,Jb,Jd,Jg],[Jl,J0,Jh,Jb,Jf,Jg],[Jl,J0,Jb,Jf,Jd,Jg],[Jl,Ja,JA,Jb,Jn,Jg],[Jl,Ja,Jh,JF,Jn,Jg],[Jl,Ja,Jh,Jb,Qj,Jg],[Jl,Ja,Jh,Jb,JO,Jg],[Jl,Ja,Jh,Jb,J1,Jg],[Jl,Ja,Jh,Jb,Qk,Jg],[Jl,Ja,Jh,Jb,JZ,Jg],[Jl,Ja,J7,Jb,Jf,Jg],[Jl,Ja,Jb,Ju,Jg],[Jl,Ja,Jb,Qj,Jd,Jg],[Jl,Ja,Jb,Jn,Jw,Jg],[Jl,Ja,Jb,JO,Jd,Jg],[Jl,Ja,Jb,J1,Jd,Jg],[Jl,Ja,Jb,Qk,Jd,Jg],[Jl,Ja,Jb,JZ,Jd,Jg],[4042281040,Jm,Ja,Jh,Jf,Jg],[Jj,Kg,Je,Ja,Jh,Jf],[Jj,JP,Ja,Jh,Jd,Jg],[Jj,JP,Ja,Jh,Jg],[Jj,JP,Ja,Js,Jd],[Jj,Kk,Ja,Jh,Jg],[Jj,Ky,Jh,Jf,Jg],[Jj,Ky,Js,Jf,Jd,Jg],[Jj,Jz,Jm,Je,Ja,Jh],[Jj,Jz,Jm,Ja,Jh,Jg],[Jj,Jz,Jm,Ja,Jd,Jg],[Jj,Jz,Ja,Jh,Jd,Jg],[Jj,Jz,Ja,Jh,Jg],[Jj,Jr,Jm,Je,Ja,Jh],[Jj,Jr,Jm,Ja,Jh,Jg],[Jj,Jr,Jm,Ja,Jd,Jg],[Jj,Jr,Je,Ja,Jh,JK],[Jj,Jr,Ja,Jh,Jy,Jg],[Jj,Jr,Ja,Jh,Jg,JK],[Jj,Kz,Ja,Jh,Jg],[Jj,Kz,Ja,Js,Jd,Jg],[Jj,Jm,Jq,Ja,Jh,Jf],[Jj,Jm,Je,Ji,Ja,Jh],[Jj,Jm,Je,Ja,Jh,Jn],[Jj,Jm,Ji,Ja,Jh,Jg],[Jj,Jm,Ji,Ja,Jd,Jg],[Jj,Jm,JD,Ja,Jh,Jf],[Jj,Jm,Ja,Jh,Jn,Jg],[Jj,Jm,Ja,Jn,Jd,Jg],[Jj,JT,Ja,Jh,Jg],[Jj,Km,Ja,Jh,Jg],[Jj,Qa,Ja,Jh,Jf,Jg],[Jj,Jq,Je,Ji,Jh,Jv],[Jj,Jq,Je,Jh,Ju,Jc],[Jj,Jq,Ji,Jh,Jy,Jc],[Jj,Jq,Ji,Jh,Jd,Jg],[Jj,Jq,Ji,Jh,Jg],[Jj,Je,Ji,Jh,KJ],[Jj,Je,Ji,Jb,Jd,Qr],[Jj,Je,J0,Jh,Jf,Jv],[Jj,Je,Ja,JA,Jh,Jn],[Jj,Je,Ja,JA,Jn,Jd],[Jj,Je,Ja,Jh,Kb,Jg],[Jj,Je,Ja,Jh,Ju,Jg],[Jj,Je,Ja,Jh,Jn,Jw],[Jj,Je,Ja,Jh,JS,Jv],[Jj,Je,Ja,Jh,J1,Jv],[Jj,Je,Ja,Jh,JZ],[Jj,Je,Ja,Jh,JZ,Jd],[Jj,Je,Ja,Ju,Jv],[Jj,J9,Ja,Jh,Jg],[Jj,J2,Ji,Jb,Jd,Jg],[Jj,JU,Ji,Jh,Jg],[Jj,Ko,Ja,Jh,Jg],[Jj,JC,Ja,Jh,Jd,Jg],[Jj,JC,Ja,Jh,Jg],[Jj,JC,Ja,Js,Jd],[Jj,Ji,JJ,Jh,Jg],[Jj,Ji,JJ,Js,Jd,Jg],[Jj,Ji,KG,Jd,Jg],[Jj,Ji,Jb,KI,Jd,Jg],[Jj,Ji,Jb,JH,Jd,Jg],[Jj,Ji,Jb,JH,Jg],[Jj,J0,Jh,Jf,Jd,Jg],[Jj,J0,Jh,Jf,Jg],[Jj,Ja,JA,Jh,Jn,Jg],[Jj,Ja,JA,Js,Jn,Jd],[Jj,Ja,JA,Jn,Jd,Jg],[Jj,Ja,Qg,Jf,Jg],[Jj,Ja,Jh,J7,Jf,Jg],[Jj,Ja,Jh,Kb,Jg],[Jj,Ja,Jh,Kq,Jf,Jg],[Jj,Ja,Jh,Ju,Jg],[Jj,Ja,Jh,Jn,Jw,Jg],[Jj,Ja,Jh,Kc,Jg],[Jj,Ja,Jh,QJ,Jg],[Jj,Ja,Jh,JO,Jd,Jg],[Jj,Ja,Jh,JO,Jg],[Jj,Ja,Jh,J1,Jd,Jg],[Jj,Ja,Jh,J1,Jg],[Jj,Ja,Jh,JZ,Jd,Jg],[Jj,Ja,Jh,JZ,Jg],[Jj,Ja,J7,Jf,Jd,Jg],[Jj,Ja,J7,Jf,Jg],[Jj,Ja,Js,JV,Jd,Jg],[Jj,Ja,Js,Jn,Jw,Jd],[Jj,Ja,Js,JO,Jd],[Kg,Jp,Ja,Jh,Jf,Jc],[Kg,Ja,Jh,Jb,Jf,Jg],[Kg,Ja,J7,Jb,Jf,Jg],[Kg,Ja,Jb,Jf,Jd,Jg],[Jo,JP,Ja,Jh,Jb,Jg],[Jo,JP,Ja,Js,Jb,Jd],[Jo,K2,Ji,Jb,Jd,Jg],[Jo,Jz,Jm,Je,Ja,Jb],[Jo,Jz,Jm,Ja,Jb,Jg],[Jo,Jz,Ja,Jh,Jb,Jg],[Jo,Jr,Jm,Ja,Jb,Jg],[Jo,Jm,Je,Ja,Jb,Jn],[Jo,Jm,Ji,Ja,Jb,Jg],[Jo,Jm,JD,Ja,Jb,Jf],[Jo,Jm,Ja,Jb,Jn,Jg],[Jo,K8,JC,Ja,Jb,Jg],[Jo,K8,Ja,Jb,Jn,Jg],[Jo,Jx,JC,Jb,Jd,Jg],[Jo,Jx,Ji,Jb,Jw,Jg],[Jo,JC,Ja,Jh,Jb,Jg],[Jo,JC,Ja,Js,Jb,Jd],[Jo,Ji,KG,Jb,Jd,Jg],[Jo,Ji,Jb,JH,Jg],[Jo,J0,Jh,Jb,Jf,Jg],[Jo,Ja,JA,Js,Jb,Jn],[Jo,Ja,JA,Jb,Jn,Jg],[Jo,Ja,Jh,Jb,JO,Jg],[Jo,Ja,Jh,Jb,J1,Jg],[Jo,Ja,Jh,Jb,JZ,Jg],[Jo,Ja,J7,Jb,Jf,Jg],[Jo,Ja,Js,Jb,Jn,Jw],[Jo,Ja,Js,Jb,JO,Jd],[JI,Ji,Jb,JE,Jg],[QP,Ji,Jb,Jc,Jg],[QQ,Ji,Jb,Jc,Jg],[KY,Je,Ji,Jb,Jd,Jc],[KY,Ja,Jb,Jf,Jd,Jg],[KZ,Je,Ji,Jh,Jc],[JP,Ja,Jb,J3,Jd,Jg],[K1,Jh,Jb,Jc,Jg],[K1,Jb,Jd,Jc,Jg],[Jz,Jm,Jp,Ja,Jh,Jc],[Jz,Jm,Jp,Ja,Jd,Jc],[Jz,Je,Ja,Jh,JR,Jc],[Jz,Ja,Jh,JR,Jc,Jg],[Jr,Jm,Jp,Ja,Jh,Jc],[Jr,Jm,Jp,Ja,Jd,Jc],[Jr,Jp,Ja,Jh,Jc,JK],[Jr,Ja,Jh,JF,Jg],[Jm,QW,Ja,Jh,Jf,Jc],[Jm,QW,Ja,Jf,Jd,Jc],[Jm,KM,Je,Ja,Jb,Jf],[Jm,KM,Ja,Jb,Jf,Jg],[Jm,KN,Je,Ja,Jh,Jf],[Jm,KN,Ja,Jh,Jf,Jg],[Jm,KN,Ja,Jf,Jd,Jg],[Jm,Qv,Je,Ja,Jb,Jf],[Jm,Qv,Ja,Jb,Jf,Jg],[Jm,K6,Ja,Jh,Jf,Jc],[Jm,Jq,Ji,Jh,Jb,Jc],[Jm,Jq,Ji,Jb,Jd,Jc],[Jm,Jp,Ji,Ja,Jh,Jc],[Jm,Jp,Ja,Jh,Jn,Jc],[Jm,Je,Ja,Jb,Ju,Jc],[Jm,Ja,Jh,JF,Jf,Jg],[Jm,Ja,Jb,Ju,Jc,Jg],[JT,Je,Jb,JH,Jc],[JT,JU,Jh,Jb,Jc,Jg],[JT,Jb,JH,Jc,Jg],[JT,Jb,Jd,JE,Jg],[0x3c30cc003c30cc00,Je,Jh,Jb,Ju,Jc],[K9,Ja,Jh,Jb,Jc,Jg],[K9,Ja,Jb,Jd,Jc,Jg],[Qb,Je,Ji,Jh,Jc],[Jq,Jp,Ji,Jh,Jc,Jv],[Jq,Jp,Jh,Ju,Jc],[Jq,Je,Jb,Ju,Jc,Jv],[Jq,Jh,Jb,Ju,Jc,Jg],[Jp,Q3,Ja,Jh,Ju,Jc],[Jp,Je,Ja,Ju,Jc,Jv],[Jp,Ji,Jh,Jc,JE],[Jp,J0,Jh,Jf,Jc,Jv],[Jp,Ja,JA,Jh,Jn,Jc],[Jp,Ja,Jh,Kb,Jc,Jg],[Jp,Ja,Jh,Ju,Jc,Jg],[Jp,Ja,Jh,J1,Jc,Jv],[Jp,Ja,Jh,JZ,Jc],[Je,Kn,Ja,Jh,Ju,Jc],[Je,KP,Jb,Ju,Jc],[Je,J2,Jb,Ju,Jc],[Je,Ji,KE,Jb,Jd,Jc],[Je,Ji,Jb,Jd,Jc,VA],[Je,Ja,Jh,JR,JS,Jc],[Je,Ja,Jh,JF,Jn,Jg],[Je,Ja,Jh,Jb,QF,Jc],[Je,Ja,Jh,Jb,Kr,Jc],[JC,Ja,Jb,J3,Jd,Jg],[JC,Jb,JH,Jc,Jg],[JC,Jb,Jd,JE,Jg],[Ji,Qg,Jb,Jc,Jg],[Ji,Jh,Jb,Vt,Jc],[Ji,Jh,Jb,Kt,Jc],[Ji,Jh,Jb,JE,Jg],[Ji,Kp,Jb,Jd,JE,Jg],[Ji,Kp,Jb,Jd,Jg],[Ji,Jb,Vr,Jc,Jg],[Ji,Jb,Qn,Jd,Jg],[Ji,Jb,JH,Kt,Jc],[Ji,Jb,JH,JE,Jg],[Ji,Jb,Vx,Jc,Jg],[Ji,Jb,Jd,Qp,Jg],[Ji,Jb,Jd,Qq,Jg],[Ji,Jb,KS,JE,Jg],[Ka,Jh,Jb,Jd,Jc,Jg],[Ka,Jh,Jb,Jc,Jg],[Ka,Jb,Jd,Jc,Jg],[Ja,Jh,JR,JS,Jc,Jg],[Ja,Jh,JR,Jf,Kj,Jg],[Ja,Jh,JF,JV,Jg],[Ja,Jh,JF,Jn,Jg],[Ja,Jh,JF,Jf,Kj,Jg],[Ja,Jh,JF,Jf,Jg,JK],[Ja,Jh,Jb,Qh,Jc,Jg],[Ja,Jh,Jb,QE,Jc,Jg],[Ja,Jh,Jb,QF,Jc,Jg],[Ja,Jh,Jb,Kr,Jc,Jg],[Ja,Jh,Jb,Ks,Jc,Jg],[Ja,JF,Jb,Jn,Jw,Jg],[Ja,KE,Jb,Jf,JH,Jg],[Ja,KE,Jb,Jf,Jd,Jg],[Ja,Jb,Qh,Jd,Jc,Jg],[Ja,Jb,QE,Jd,Jc,Jg],[Ja,Jb,Ks,Jd,Jc,Jg],[Ja,Jb,JO,J3,Jd,Jg],[Ja,Jb,Jf,Vw,Jd,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 90) (nx := stop_x_4) (decHints stop_P 844 [0x0df09c1e0ff0f79f,0x139c270dfec01227,0x31099c8db0f0198d,0xf0dd306cd2191d20,0x30f1930f1301d220,0x01531d8d9d015314,0x9db0f527f53f930f,0x5dfd5d0646fec20f,0x19c2d41f010ac82f,0x31f40f0b60dfad2d,0x4fc0f2d40fa6f6ad,0x5b8c71fad06ac5dc,0x1f71f193fd0f40f0,0xf4aa2f4f1ff1f103,0xc0f8b0df02c6f0f1,0x1f0d007f0d0404f0,0x0fd0db5d0d040dbf,0x0a0f404602a3fb6f,0x2f270df2120a0f5b,0x02e4f04010f2f10f,0x5b22deb0df2b3f04,0xd400d02d0f9b0df0,0xf0e80df0400d31fa,0x1fec601f0f4d4ff0,0xfab0df05b3cfa3f4,0x404093ffd0405be0,0x0df05b4c4ffd049f,0x05cdcdf8fcd0bde8,0x341fc3434172f323,0x2fca0df61f51f134,0x251f02f0231361f0,0xf75f8cc0f103b010,0x2fab12f955f69f03,0xac03f117f46f95d5,0xabdbf1312f62f8d1,0x18c01610ac9b60df,0x24fadd0f01f2d13f,0x93f14fe0f40feded,0x3f6b34fa6fd6f24f,0xf1c90df01319c4fc,0xcf1f4f41fc90dfb0,0xf6f0f0f10622f4b4,0x903036cf01930202,0x0f3f93b033f6b3b0,0x0306b9096906093b,0x063b6b81f0181f09,0x3b0620211d215f01,0x05b25f2135f6151f,0xf32f03f2f23f3b09,0xf232f03cd0132123,0x2f103b05b2313081,0x61f03b03b02e3f03,0x02063131360323f1,0x2091f30d3f925f03,0x020202020159f020,0x203130dd32010101,0x023b6b0205b12dd3,0xf9090103b3dd023c,0x20f1619102f3b005,0x105b623142f15f30,0xcf3b03b0e6f6b3b0,0xf0ff0f0205b3b6b5,0xdf965fd40df341bd,0xf30f191f1f52fd40,0xf4101f4341413a7c,0x4024304045f34f14,0x909090150f550f01,0x0d400d41cd4f005f,0x0f52f93012f4003f,0x633f0655f62f17fa,0xf85f5301065f1f3f,0xf0140243f0534b81,0xf9d01352f1643f85,0x225f195f021a3f15,0xa1f153e4fd3f4204,0xfa1f5a1ff2f01050,0x1f0f2f32f85f5323,0xf50405b25270df1a,0x303035040fdb1f43,0x42040e3fb1f134fc,0x25123252dd303423,0x50f3403230525251,0xdf10404230421231,0xf670dfe6f422f670,0x0df0c3f670df4045,0x1f104049f3b5cf67,0x2f34f19ed1070f07,0x90df14f01f1ed4b5,0xf35f16cf0c6ff6f8,0xf59f13f03cf42ff4,0x1f0890dffc372fb3,88046841]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 354 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[QK,Ji,Jb,Jd,Jc,Jg],[QL,Ji,Jb,Jd,Jc,Jg],[Jt,Jk,Ji,Jb,Jd,Jc],[Jt,Jk,Ja,Jh,Jf,Jc],[Jt,Jl,Ja,Jh,Jb,Jf,Jg],[Jt,Jl,Ja,Jb,Jf,Jd,Jg],[Jt,Jj,Ji,Jb,Jd,Jg],[Jt,Jj,Ja,Jh,Jf,Jd,Jg],[Jt,Jj,Ja,Jh,Jf,Jg],[Jt,Jj,Ja,Js,Jf,Jd],[Jt,Jo,Ji,Jb,Jd,Jg],[Jt,Jo,Ja,Jh,Jb,Jf,Jg],[Jt,Jo,Ja,Js,Jb,Jf,Jd],[Jt,JI,Ji,Jb,Jc,Jg],[Jt,Jm,Ja,Jh,Jb,Jf,Jc],[Jt,Jm,Ja,Jb,Jf,Jd,Jc],[Jt,JT,Je,Jb,Jd,Jc],[Jt,JT,Jb,Jd,Jc,Jg],[Jt,JC,Jb,Jd,Jc,Jg],[Jt,Ji,Jh,Jb,Jd,Jc,Jg],[Jt,Ji,Jh,Jb,Jc,Jg],[Jt,Ji,Js,Jb,Jd,Jc],[Jt,Ji,Jb,JH,Jc,Jg],[Jt,Ji,Jb,Jd,JE,Jg],[Jt,Ji,Jb,KS,Jc,Jg],[Jt,Ja,Jb,Jf,J3,Jd,Jg],[Kw,Jj,Ja,Jh,Jf,Jg],[Jk,Jl,Je,Ja,Jh,Jf,Jg],[Jk,Jl,Ja,Jh,Jf,Jd,Jg],[Jk,Jl,Ja,Jh,Jf,Jg],[Jk,Jj,Jr,Je,Ja,Jh,Jc],[Jk,Jj,Jq,Ji,Jb,Jd,Jc],[Jk,Jj,Jq,Ja,Jh,Jf,Jc],[Jk,Jj,Je,Ji,Ja,Jh,Jc],[Jk,Jj,Je,Ja,Jh,JS,Jc],[Jk,Jj,Je,Ja,Jh,Jf,Jv],[Jk,Jj,Ja,Jh,Jy,Jf,Jc],[Jk,Jo,Ja,Jh,Jf,Jg],[Jk,Jo,Ja,Jb,Jn,Jd],[Jk,JP,Ja,Jb,Jd,Jc],[Jk,Kl,Ja,Jh,Jf,Jc,Jg],[Jk,Jr,Je,Ja,Jh,Jd,Jc],[Jk,Jr,Je,Ja,Jh,Jc],[Jk,Jr,Je,Ja,Jh,Jc,Jg],[Jk,Jr,Ja,Jh,Jd,Jc,Jg],[Jk,Jr,Ja,Jh,Jc,Jg],[Jk,Jm,Je,Ja,Jh,Jf,Jc],[Jk,Jm,Ja,Jh,Jf,Jd,Jc],[Jk,Jm,Ja,Jh,Jf,Jc],[Jk,Jm,Ja,Jh,Jf,Jc,Jg],[Jk,Jm,Ja,Jf,Jd,Jc],[Jk,Jq,Ji,Jb,Jd,Jc],[Jk,Jq,Ja,Jh,Jf,Jc],[Jk,Je,Ji,Ja,Jh,Jc],[Jk,Je,Ja,JA,Jh,Jf,Jc],[Jk,Je,Ja,Jh,JR,Jf,Jc],[Jk,Je,Ja,Jh,Jn,Jc],[Jk,Je,Ja,Jh,JS,Jc],[Jk,JU,Ja,Jh,Jf,Jc,Jg],[Jk,JC,Ja,Jb,Jd,Jc],[Jk,Ji,Ja,Jh,Jc,Jg],[Jk,JD,Ja,Jh,Jf,Jc],[Jk,Ja,JA,Jh,Jf,Jc,Jg],[Jk,Ja,Jh,JR,Jf,Jc,Jg],[Jk,Ja,Jh,Jy,Jf,Jc],[Jk,Ja,Jh,Jn,Jd,Jc],[Jk,Ja,Jh,Jn,Jc],[Jk,Ja,Jh,Jn,Jc,Jg],[Jk,Ja,Jh,JS,Jc,Jg],[Jk,Ja,Jh,Jf,Jc,JK],[Jk,Ja,Js,Jn,Jd,Jc],[Jk,Ja,Jb,JO,Jd,Jc],[JW,Jj,Ja,Jh,Jf,Jg],[KX,Jj,Je,Ja,Jh,Jf,Jc],[KX,Jj,Ja,Jb,Jf,Jd,Jg],[JX,KA,Ji,Jb,Jd,Jc],[JX,Ja,Jh,Jb,Ju,Jc],[J4,Jj,Je,Ji,Jb,Jd,Jc],[J4,Jj,Je,Ja,Jh,Jf,Jc],[J4,Jj,Ja,Jb,Jf,Jd,Jg],[J4,Je,Ji,Jb,Jd,Jc],[J4,Ja,Jb,Jf,Jd,Jg],[Kx,Je,Ji,Jb,Jd,Jc],[Kx,Ja,Jb,Jf,JH,Jg],[Kx,Ja,Jb,Jf,Jd,Jg],[JL,Jl,Je,Ji,Jb,Jd,Jc],[JL,Jl,Ja,Jb,Jf,Jd,Jg],[JL,Jj,Je,Ji,Jh,Jd,Jc],[JL,Jj,Je,Ji,Jh,Jc],[JL,Jj,Je,Ja,Jh,Jf,Jv],[JL,Jj,Ji,Jb,Jd,Jg],[JL,Jj,Ja,Jh,Jf,Jd,Jg],[JL,Jj,Ja,Jh,Jf,Jg],[JL,Jj,Ja,Js,Jf,Jd,Jg],[JQ,Jl,Jj,Je,Ji,Jb,Jd],[JQ,Jj,Je,Ji,Jh],[JQ,Jj,Je,Ji,Jh,Jd],[JQ,Je,Jh,Jb,Ju,Jc],[Jl,Jj,Je,Ja,Jb,Jn,Jd],[Jl,Jj,Ji,Ja,Jb,Jd,Jg],[Jl,Jj,Ja,Js,Jf,Jd,Jg],[Jl,Jj,Ja,Jb,JV,Jd,Jg],[Jl,Jj,Ja,Jb,Jn,Jd,Jg],[Jl,Jj,Ja,Jb,Jf,Jw,Jg],[Jl,Jo,Ja,Jb,Jn,Jd,Jg],[Jl,Jr,Ja,Jh,Jb,Jg],[Jl,Jr,Ja,Jb,Jd,Jg],[Jl,Jm,Je,Ja,Jb,Jf],[Jl,Jm,Je,Ja,Jb,Jf,Jg],[Jl,Jm,Ja,Jh,Jb,Jf,Jg],[Jl,Jm,Ja,Jb,Jf,Jd,Jg],[Jl,Jm,Ja,Jb,Jf,Jg],[Jl,Jp,Ja,Jh,Jf,Jg],[Jl,Je,Ja,Jh,Jb,Jn,Jg],[Jl,Je,Ja,Jb,Ju,Jc],[Jl,Je,Ja,Jb,Jn,Jd,Jg],[Jl,Je,Ja,Jb,JS,Jd,Jc],[Jl,Ji,Ja,Jh,Jb,Jg],[Jl,Ji,Ja,Jb,Jd,Jg],[Jl,JD,Ja,Jh,Jb,Jf,Jg],[Jl,JD,Ja,Jb,Jf,Jd,Jg],[Jl,Ja,JA,Jb,Jf,Jg],[Jl,Ja,Jh,JF,Jf,Jg],[Jl,Ja,Jh,Jb,JV,Jg],[Jl,Ja,Jh,Jb,Jn,Jd,Jg],[Jl,Ja,Jh,Jb,Jn,Jg],[Jl,Ja,Jh,Jb,Jf,Kj,Jg],[Jl,Ja,Jh,Jb,Jf,Jg,JK],[Jl,Ja,Jb,JV,Jd,Jg],[Jl,Ja,Jb,Jn,Jd,Jg],[Jl,Ja,Jb,Jf,Jw,Jg],[Jl,Ja,Jb,Jf,Jd,Kj,Jg],[Jl,Ja,Jb,Jf,Jd,Jg,JK],[Jj,JP,Ja,Jb,Jd,Jg],[Jj,Kk,Je,Ja,Jh,Jc],[Jj,Kl,Ja,Jh,Jf,Jg],[Jj,Jr,Je,Ja,Jh,Jy,Jc],[Jj,Jr,Je,Ja,Jh,Jd,Jg],[Jj,Jr,Je,Ja,Jh,Jg],[Jj,Jr,Je,Ja,Jh,Jv],[Jj,Jr,Ja,Jh,Jd,Jg],[Jj,Jr,Ja,Jh,Jg],[Jj,Qu,Ja,Jf,Jd,Jg],[Jj,Jm,Je,Ja,Jh,Jf],[Jj,Jm,Je,Ja,Jh,Jf,Jd],[Jj,Jm,Je,Ja,Jh,Jf,Jg],[Jj,Jm,Je,Ja,Jf,Jd,Jg],[Jj,Jm,Ja,Jh,Jf,Jd,Jg],[Jj,Jm,Ja,Jh,Jf,Jg],[Jj,Jm,Ja,Jf,Jd,Jg],[Jj,JT,Ja,Jb,Jd,Jg],[Jj,Km,Je,Ja,Jh,Jc],[Jj,Jq,Je,Ji,Jh,Jd,Jc],[Jj,Jq,Je,Ji,Jh,Jc],[Jj,Jq,Je,Ja,Jh,Jf,Jv],[Jj,Jq,Ji,Jb,Jd,Jg],[Jj,Jq,Ja,Jh,Jy,Jf,Jc],[Jj,Jq,Ja,Jh,Jf,Jd,Jg],[Jj,Jq,Ja,Jh,Jf,Jg],[Jj,JY,Ja,Jh,Jf,Jg],[Jj,JG,Ja,Jh,Jf,Jg],[Jj,Qw,Je,Ja,Jh,Jf],[Jj,Je,J9,Ja,Jh,Jc],[Jj,Je,J2,Ji,Jb,Jd,Jc],[Jj,Je,JU,Ji,Jh,Jc],[Jj,Je,Ko,Ja,Jh,Jc],[Jj,Je,Ji,JJ,Jh,Jc],[Jj,Je,Ji,Ja,Jh,Jy,Jc],[Jj,Je,Ji,Ja,Jh,Jd,Jg],[Jj,Je,Ji,Ja,Jh,Jg],[Jj,Je,Ji,Ja,Jh,Jv],[Jj,Je,Ji,Jb,KI,Jd,Jc],[Jj,Je,Ja,JA,Jh,Jf,Jg],[Jj,Je,Ja,JA,Jf,Jd,Jg],[Jj,Je,Ja,Jh,Vn,Jf],[Jj,Je,Ja,Jh,Kq,Jf,Jc],[Jj,Je,Ja,Jh,Jy,Jf,Jv],[Jj,Je,Ja,Jh,Ju,Jc],[Jj,Je,Ja,Jh,Jn],[Jj,Je,Ja,Jh,Jn,Jd],[Jj,Je,Ja,Jh,Jn,Jd,Jg],[Jj,Je,Ja,Jh,Jn,Jg],[Jj,Je,Ja,Jh,JS,Jd,Jc],[Jj,Je,Ja,Jh,JS,Jc],[Jj,Je,Ja,Jh,Jf,Jw,Jg],[Jj,Je,Ja,Jh,Jf,Jd,JK],[Jj,Je,Ja,Jh,Jf,KV],[Jj,Je,Ja,Jh,Jf,KJ],[Jj,Je,Ja,Jh,Jf,Jv,JK],[Jj,Je,Ja,Jh,Jf,JK],[Jj,Je,Ja,Js,Jn,Jd],[Jj,Je,Ja,Js,JS,Jd,Jc],[Jj,Je,Ja,Jb,JV,Jd,Jv],[Jj,Je,Ja,Jb,Jn,Jw,Jd],[Jj,Je,Ja,Jb,Jf,Jd,Qr],[Jj,J2,Ja,Jb,Jf,Jd,Jg],[Jj,JU,Ja,Jh,Jf,Jg],[Jj,JC,Ja,Jb,Jd,Jg],[Jj,Ji,JJ,Jb,Jd,Jg],[Jj,Ji,Ja,Jh,Jd,Jg],[Jj,Ji,Ja,Jh,Jg],[Jj,Ji,Ja,Js,Jd,Jg],[Jj,Ji,Ja,Jb,Jw,Jd,Jg],[Jj,JJ,Ja,Jh,Jf,Jg],[Jj,JJ,Ja,Js,Jf,Jd,Jg],[Jj,JD,Ja,Jh,Jf,Jd,Jg],[Jj,JD,Ja,Jh,Jf,Jg],[Jj,JD,Ja,Js,Jf,Jd],[Jj,Ja,JA,Jh,Jf,Jg],[Jj,Ja,JA,Js,Jf,Jd,Jg],[Jj,Ja,JA,Jf,Jd,Jg],[Jj,Ja,Jh,Jy,Jf,Jd,Jg],[Jj,Ja,Jh,Jy,Jf,Jg],[Jj,Ja,Jh,Jn,Jd,Jg],[Jj,Ja,Jh,Jn,Jg],[Jj,Ja,Jh,Jf,Jw,Jg],[Jj,Ja,Jh,Jf,Jd,Jg,JK],[Jj,Ja,Jh,Jf,Jg,JK],[Jj,Ja,Js,Jn,Jd],[Jj,Ja,Js,Jn,Jd,Jg],[Jj,Ja,Js,Jf,Jw,Jd,Jg],[Jj,Ja,KF,Jf,Jd,Jg],[Jj,Ja,KG,Jf,Jd,Jg],[Jj,Ja,Jb,JV,Jd,Jg],[Jj,Ja,Jb,Jn,Jw,Jd,Jg],[Jj,Ja,Jb,Kc,Jd,Jg],[Jj,Ja,Jb,JO,Jd,Jg],[Jj,Ja,Jb,Jf,KI,Jd,Jg],[Jj,Ja,Jb,Jf,JH,Jd,Jg],[Jj,Ja,Jb,Jf,JH,Jg],[Kg,Je,Ja,Jh,Jb,Jf,Jc],[Kg,Je,Ja,Jb,Jf,Jd,Jc],[KK,Jp,Ja,Jh,Jf,Jc],[KK,Ja,Jh,Jb,Jf,Jg],[KK,Ja,Jb,Jf,Jd,Jg],[Jo,KL,Ja,Jb,Jf,Jg],[Jo,JP,Ja,Jb,Jd,Jg],[Jo,K2,Ja,Jb,Jf,Jd,Jg],[Jo,Jr,Ja,Jh,Jb,Jg],[Jo,Jm,Je,Ja,Jb,Jf],[Jo,Jm,Je,Ja,Jb,Jf,Jg],[Jo,Jm,Ja,Jh,Jb,Jf,Jg],[Jo,Jm,Ja,Jb,Jf,Jg],[Jo,QY,Ja,Jb,Jf,Jd,Jg],[Jo,KB,Je,Ji,Jb,Jd,Jc],[Jo,Jq,Jp,Ji,Jb,Jd,Jc],[Jo,Jq,Ji,Jb,Jd,Jg],[Jo,Jp,Ja,Jh,Jf,Jg],[Jo,Je,Jx,Ji,Jb,Jd,Jg],[Jo,Je,Ji,KD,Jb,Jd,Jc],[Jo,Je,Ja,Jh,Jb,Jn,Jg],[Jo,Je,Ja,Js,Jb,Jn,Jd],[Jo,Vf,Ja,Jb,Jf,Jd,Jg],[Jo,Jx,Ji,Jb,Jd,Jg],[Jo,Jx,JD,Jb,Jf,Jd,Jg],[Jo,Jx,Ja,Jb,Jn,Jd,Jg],[Jo,Jx,Ja,Jb,Jf,Jw,Jg],[Jo,JC,Ja,Jb,Jn,Jd,Jg],[Jo,JC,Ja,Jb,Jd,Jg],[Jo,Ji,Ja,Jh,Jb,Jg],[Jo,Ji,Ja,Js,Jb,Jd,Jg],[Jo,Ji,Ja,Jb,Jw,Jg],[Jo,JD,Ja,Jh,Jb,Jf,Jg],[Jo,JD,Ja,Js,Jb,Jf,Jd],[Jo,Ja,Vl,Jb,Jn,Jd,Jg],[Jo,Ja,JA,Js,Jb,Jf,Jg],[Jo,Ja,JA,Jb,Jf,Jg],[Jo,Ja,Jh,Jb,Jn,Jg],[Jo,Ja,Jh,Jb,Jf,Jg,JK],[Jo,Ja,Js,Jb,Jn,Jd],[Jo,Ja,Js,Jb,Jn,Jd,Jg],[Jo,Ja,Js,Jb,Jf,Jw,Jg],[Jo,Ja,KG,Jb,Jf,Jd,Jg],[Jo,Ja,Jb,JV,Jd,Jg],[Jo,Ja,Jb,Jn,Jw,Jg],[Jo,Ja,Jb,JS,Jd,Jg],[Jo,Ja,Jb,JO,Jd,Jg],[Jo,Ja,Jb,Jf,Qo,Jg],[Jo,Ja,Jb,Jf,JH,Jg],[QO,Ji,Jb,Jd,Jc,Jg],[JI,JP,Ja,Jb,Jc,Jg],[JI,Jq,Ji,Jb,Jc,Jg],[JI,Je,Ji,Jb,Jc,JE],[JI,JC,Ja,Jb,Jc,Jg],[JI,Ja,Jb,JO,Jc,Jg],[JI,Ja,Jb,Jf,JE,Jg],[QP,Ja,Jb,Jf,Jc,Jg],[QQ,Ja,Jb,Jf,Jc,Jg],[KL,Je,Ja,Jh,Jf,Jc],[KL,Ja,Jh,Jf,Jc,Jg],[KY,Je,Ja,Jb,Jf,Jd,Jc],[KZ,Je,Ji,Jb,Jd,Jc],[KZ,Je,Ja,Jh,Jf,Jc],[0x00cc00cc40cc40cc,Ja,Jb,Jd,Jc,Jg],[0x00cc00cc44cc00cc,Ja,Jb,Jd,Jc,Jg],[JP,JC,Jb,Jd,Jc,Jg],[JP,JD,Jb,Jd,Jc,Jg],[JP,Ja,Jh,Jb,Jd,Jc,Jg],[JP,Ja,Jh,Jb,Jc,Jg],[JP,Ja,Js,Jb,Jd,Jc],[K0,Ja,Jh,Jn,Jc,Jg],[K0,Ja,Js,Jn,Jd,Jc],[Qs,JC,Ja,Jb,Jd,Jc,Jg],[Kk,Ja,Jh,Jb,Jc,Jg],[Kk,Ja,Jb,Jd,Jc,Jg],[K2,Ji,Jb,Jd,Jc,Jg],[Ky,Jh,Jb,Jf,Jc,Jg],[Ky,Js,Jb,Jf,Jd,Jc,Jg],[Ky,Jb,Jf,Jd,Jc,Jg],[Jz,Jm,Je,Ja,Jh,Jb,Jc],[Jz,Jm,Je,Ja,Jb,Jd,Jc],[Jz,Jm,Ja,Jh,Jb,Jc,Jg],[Jz,Jm,Ja,Jb,Jd,Jc,Jg],[Jz,Ja,Jh,Jb,Jd,Jc,Jg],[Jz,Ja,Jh,Jb,Jc,Jg],[Jz,Ja,Jb,Jd,Jc,Jg],[Jr,Jm,Je,Ja,Jh,Jb,Jc],[Jr,Jm,Je,Ja,Jb,Jd,Jc],[Jr,Jm,Ja,Jh,Jb,Jc,Jg],[Jr,Jm,Ja,Jb,Jd,Jc,Jg],[Jr,Jp,Je,Ja,Jh,Jc,Jv],[Jr,Jp,Ja,Jh,Jy,Jc],[Jr,Jp,Ja,Jh,Jd,Jc,Jg],[Jr,Jp,Ja,Jh,Jc,Jg],[Jr,J5,Je,Ja,Jh,Jc],[Jr,Je,Kn,Ja,Jh,Jd,Jc],[Jr,Je,Kn,Ja,Jh,Jc],[Jr,Je,Ja,Jh,JF,Jc],[Jr,Je,Ja,Jh,Jb,Jc,JK],[Jr,Je,Ja,Jb,Jd,Jc,JK],[Jr,Ja,Jh,Jb,Jy,Jc,Jg],[Jr,Ja,Jh,Jb,Jc,Jg,JK],[Jr,Ja,Jh,Jb,KU,Jg],[Jr,Ja,Jb,Jy,Jd,Jc,Jg],[Jr,Ja,Jb,Jd,Jc,Jg,JK],[Jr,Ja,Jb,Jd,KU,Jg],[Kz,Ja,Jh,Jb,Jc,Jg],[Kz,Ja,Js,Jb,Jd,Jc,Jg],[Kz,Ja,Jb,Jd,Jc,Jg],[Jm,Jq,Ja,Jh,Jb,Jf,Jc],[Jm,Jq,Ja,Jb,Jf,Jd,Jc],[Jm,Jp,Ja,Jh,Jf,Jd,Jc],[Jm,Jp,Ja,Jh,Jf,Jc],[Jm,Jp,Ja,Jh,Jf,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 354) (nx := stop_x_5) (decHints stop_P 2621 [0x8f812df4012232df,0x12df33d01042bbff,0xc401212e70df042a,0x0df75f17f65f040e,0x0df0ec5b205b1217,0x0197fecf9faf9c17,0x7f13ea1df9c8db0f,0xdf06fcb1f211d03a,0x1d1291df191dff81,0xdf1c0f9d30f20e0f,0x0130f310a1df96a1,0x37a1df991df072f6,0xd0201a1df3b62daf,0xaa1df02620f203b9,0xdf0c1df401f14c0f,0x4d0f2d141011d1c1,0xd2d5c1df18c1df31,0x1df10d0f1ac1df45,0x20153014078f10dc,0x5d40f015320f8dad,0x25c1210188f405c1,0x40121298f1fe1df4,0x90401b8f6a0dfa8f,0x21f30f40f41d1015,0x21f0e02df306212d,0xb0f21f12093f1abf,0xf221fec29d21fad2,0xfc0f360df040360d,0x50df4a8f0c70dfd0,0x8f0bc04201712df8,0x4201712dfb12df4b,0x0b12df103d10160f,0x31132df032df6042,0x91df3b634b62fe0f,0x3f86141f0cb6023f,0x50dff1fcb3cf0cba,0x6f8b6f350df6f2f3,0x9cbd350dff0f49fc,0xf31fc4fc6ff1fa6f,0x60df100b609d4fe4,0x020101b3f01b3f03,0x1df9760df25bb3f2,0x4a6c414142012018,0xca68c48c61f51fcd,0x03f04002f4061f48,0x0602b6023f1085f6,0xc3f0159f060cf81f,0x2bf4f32fcd05f0cf,0xf00cf25f67cf03f0,0x5fa6f0cf52f22f71,0xf7c25b02a0f013f1,0x1dfdb51f05f0d8c3,0xcd6f207ce6f3c2cd,0x0de3f20d85cf22f3,0x68671f7cdbc4f13f,0xdd1df47c3cdd231f,0x0da0df6f3c24cf0d,0xb142f40e70df4212,0x42f5b2170df04f05,0x0291f020242f0120,0xb2702df1205b20d1,0x420a2f402062b205,0x25b702df241fa2f0,0x5f35f6cf40104020,0x01a050fa020a0204,0xf45f50f2003f07f6,0x2f0fb80dfec2b80d,0xbb0df212b80dfe3f,0xbb0df05b20250f02,0xc0d3f612f2a0f1bd,0x7cf12df133f2f1f3,0x82f3f3c8f4f623cf,0xf0c3f4a0481ffd02,0x61fa2f4a2f4a3fa2,0x50f02020633ff3f2,0xf22f043f40a2f02f,0x2f71f42062bd4fa2,0xf12df0dd433fe4fa,0x2f2f6c0dff4f4204,0x5f2fd26c0df0be6f,0xd69f43cc6f15ffd5,0x4075f405b42a03bf,0x1df3b636262f4b62,0x3031062f362f23e9,0x2fa1fb1f0f8f1310,0x05072fb1f09fa1f7,0xfc03050fc460df03,0x31301f14502df312,0xdf34353f430b22df,0xed10134301f4ac22,0x0bb1095f1bb3ed13,0xf624f034f27f6016,0x091df024f121760d,0xf27f95f14f0ed602,0x8201cb095f310179,0x8216064d27f04d06,0x789f01703101079f,0x9f10131010101061,0x3b13ed10178c03b8,0x03b1318cf388a1df,0x16d8f43018cf78c6,0x57f9306bf870df36,0x1a6f870df9cf346f,0xf546f346f54f9306,0xcf70f36b570fed1d,0x70fcb570f56b47fb,0x6be1dfab6b67facf,0xf39cf6bdbf657fcb,0xfab3dbf354f1abc4,0xdf6b70fb31dffd1d,0x31dfcb77f70f3c31,0x0f8d64f6bccf36b1,0xb14c54c6b87f31f7,0x802df01c99facf5e,0x3131541f67f99f8c,0xc1ac01da0dfc9f15,0x1dfa5fc9f3160138,0xbfccf31b0f3ebff3,0x3ebf74f10613f0fe,0xfa5fe31df601311d,0x2f382f3174f0bd64,0x139a9ff1f82f6b38,0x322df422df122df9,0xf9c5fcbb31df3eb1,0x60df306122df990d,0xfb6f990dfc31df3b,0xfac54f351df619b9,0x1df222df8cc5f6a3,0xacd21dfa5f0b9fa4,0x8c87fa9f57fb41df,0x322df6bd4fe4f37f,0xbb9f49fcb636b4c0,0xc6f70f3b5f422df6,0xf306990df9941df1,0xdf1b60df9fcfb60d,0x8c44f74f06fcf251,0x1984f82f31ac84f1,0x9f1dcf031fcf904b,0xd5f201d1df44f13d,0x094f3010300aff9f,0x05b320694f030303,0xaf561df16ab81f5b,0xdf0600b60346f033,0x1df3af03561dfe71,0xf9346f703af93616,0x946f346f361df31a,0xf94f00b0346f7030,0x3a91df9092af069a,0x31261df661df3030,0x2036b3c7c0e1df62,0x7f34af7c6b0c51df,0xb02a0f30161df6bc,0xf3c21af1626bd7f3,0xb7f81e1df603361d,0xdf20103c7cdbf6b6,0xf6b5af232af6bd51,0xaf2323261df20ff7,0xbf6bdbf2e1df66b6,0xbe7f33c26be51dfd,0x114f3bdbf6b08f26,0x71df1212161680df,0x034271df305b3021,0x1b42fb3fa1f028f1,0xff5f21fe5f021f30,0xf18f221f18f0571d,0xf2183f8af051fcb1,0x028f31e5f21f5f28,0xbf5f020368f072f6,0xb634b62f264af203,0x362f4b6236681df3,0x81df30303920233b,0x03a71df8af134396,0x30971df3638f3031,0x10103039af903030,0x8f32010e5f23016f,0xf04d04d020201212,0x04d02f71df0202f5,0x16218f36324fc7f2,0x1df1319030581df3,0x71df26b05b26b309,0x550df04f05b606fc,0x2df1cbfe9f35b68f,0x0571df1034f91f20,0x9f161c91df3f71df,0xac700b01581df308,0xdf06ac70b381df06,0x20ac7af06f2ac481,0x3bc71df03b03b020,0xdf0100ba600b4d7f,0x323207af3cb06181,0xb3b71df9971df090,0x2cbf202cbf281df6,0x2620203b6b3af3b0,0xf06f2306f2280df0,0x31638af13a71df7a,0x4d371df3b271df06,0x2df74f125b0338f0,0x048fbafaaf2010b0,0x5fcaf016f3010101,0xd16f3aaf13131319,0xf4d61012e7f330f4,0xf0c91df100b01727,0x4d171df12baf0194,0x01679f5af239d38f,0x201323c0fcaf48f2,0xcaf10116f0120313,0x0202014d0219aaf0,0x205b4d026baf0302,0x860203b48f020f7f,0x6a51df34d3d50df3,0x591df9236b761df9,0xdf2861df3cb51df2,0x8f6b3d50df3cb691,0x1df3b6b262cb8295,0x0d5faaf0b06ac756,0x8f58f1af4a1df2ac,0x020ac2eaf13bac00,0xf020200b03b06ac7,0xf05a1df3b02f9fba,0x386066af2591df2a,0xdf6b3391df3ceaf9,0xf262cb2cbf1232a1,0xb23661df3b4d491d,0x00b020263a1df3b6,0x48f026280df8cf0b,0x691df0b2280df0af,0x8f3b280df02280df,0xdf9a1df3b58f20be,0x01232309a1df3280,0xf07092daf32f81df,0xeaf58f84f65b8a1d,0xf12e91df3039a1df,0x1df0a1df0032dfa7,0xdf091df3aa1df21a,0xdaf32291df031191,0xe9ffafba1df03b12,0x254215fd5ea1df01,0xdfa4144fa382f123,0xb1df91310b1dffa1,0xb1df9306bf870df1,0x5cd870df5b1df314,0xf56f436b70f3e1df,0xb1df4570f56b2b1d,0xdfcbbe1df70f16b6,0xf151f35b1df6b4b1,0xb1df56f4370f4e1d,0x8b1df6b7b1df36b3,0x1436b9b1df470f5d,0x54c45415410101f5,0x802df0404104544c,0x4101ebf1406b1df4,0xbf61db1dfebf0bf1,0x4bb1dfdb1df0bf10,0xa0bfab1df14074f1,0x1bf31313fb1df1bf,0x0a7b1df32d1ebf31,0x2bd0f1b1df3fb1df,0x11bfa1a3db1dfa13,0x0f46fb1df1a8b1df,0x6b34382f13c1df47,0xf0222df8c17926f4,0x1df7c1df4fa1df1b,0x61f48c9b1df26f4b,0x46b32c1df0422df6,0xffb1df68c016c1df,0x4570df3c1df40b1d,0x70df9c1df426f08c,0x30c1df139c1df435,0xd8f990df131b60df,0xdf26faa22df84f19,0xa1a7f48ca68c19c1,0x34382fac1df5c1df,0xc03d04341c1df131,0xf104010a4041041b,0x1078f101014b2078,0x78f1502401012010,0xdf3ba0cc1df3ba32,0xfa0f434a0f341dc1,0xdf1010101232bf3b,0x204240d1df9340d1,0x04204012fb0df404,0x444fa60df01d22df,0xdf0fa1df380dfd5f,0x21df380df1202522,0x4002f2f9f380df0d,0x2b0b1df0af790df0,0x0637f5b0df0400b0,0x3622df01943b040a,0xdf03f094f3051030,0xbc0412df30101e22,0x3033b1b1dfdb0df2,0x1df0912f0a51df30,0xbf6d1df06b3b09b5,0xd40df6bc51df47f5,0xf093b2b1df5d1df0,0xd51df131df6b7d1d,0x51df6b0d40df9d6f,0xf54f6b43b1df4cfe,0xb1df6bc3f1afd40d,0x7f6bd40df903b5b4,0x0922f71f02af6b05,0xf8d1df52b60d40df,0xb0909d1df510161d,0x913f261df9cf6b02,0x5b1df05f361df101,0xa4ffd81f05ba4f10,0x1df05b9d1df50105,0xdfa4f500b0cf01ef,0x5104b605b134b8d1,0x103af30a4f6b6bf3,0x81f561df101c106b,0x15f661dfab306b95,0x95925f0309060510,0x1030901050ab106b,0xfd3f0761df305090,0xe1df253015db861d,0x407e1df534b4af56,0x05bf200d7c59d1df,0xd8e1df23c7c57c3c,0xc65b0200d58d1df0,0x003c9e1df2acf3c7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[Jm,Jp,Ja,Jf,Jd,Jc],[Jm,Je,Ji,Ja,Jh,Jb,Jc],[Jm,Je,Ji,Ja,Jb,Jd,Jc],[Jm,Je,Ja,Jh,JR,Jf,Jc],[Jm,Je,Ja,Jh,Jb,Jn,Jc],[Jm,Je,Ja,Jb,Jn,Jd,Jc],[Jm,Ji,Ja,Jh,Jb,Jc,Jg],[Jm,Ji,Ja,Jb,Jd,Jc,Jg],[Jm,JD,Ja,Jh,Jb,Jf,Jc],[Jm,JD,Ja,Jb,Jf,Jd,Jc],[Jm,Ja,Jh,JR,Jf,Jc,Jg],[Jm,Ja,Jh,Jb,Jn,Jc,Jg],[Jm,Ja,Jh,Jb,Jf,Kj,Jg],[Jm,Ja,Jb,Jn,Jd,Jc,Jg],[Jm,Ja,Jb,Jf,Jd,Kj,Jg],[0x0f0fffff0c00cc00,Je,Ji,Ja,Jh,Jb,Jc],[K6,Ja,Jh,Jf,Jc,Jg],[K8,JC,Ja,Jb,Jd,Jc,Jg],[K8,Ja,Jb,Jn,Jd,Jc,Jg],[JT,Jq,Jb,Jd,Jc,Jg],[JT,Je,Jx,Jb,Jd,Jc],[JT,Je,Ja,Jh,Jb,Jc],[JT,Jx,Jb,Jd,Jc,Jg],[JT,Ja,Jh,Jb,Jc,Jg],[Km,Ja,Jh,Jb,Jc,Jg],[Km,Ja,Jb,Jd,Jc,Jg],[KA,Ji,Jb,Jd,Jc,Jg],[Qa,Ja,Jh,Jb,Jf,Jc,Jg],[Qa,Ja,Jb,Jf,Jd,Jc,Jg],[0x3fff3fff2aaa2aaa,Ji,Ja,Jb,Jd,Jc,Jg],[KB,Ji,Jb,Jd,Jc,Jg],[Qb,Je,Ji,Jb,Jd,Jc],[Qb,Je,Ja,Jh,Jf,Jc],[KC,Ji,Jb,Jd,Jc,Jg],[Jq,Jp,Ji,Jh,Jd,Jc],[Jq,Jp,Ji,Jh,Jc],[Jq,Jp,Ja,Jh,Jf,Jc,Jv],[Jq,Je,Ji,Jh,Jb,Jc,Jv],[Jq,Je,Ji,Jb,Jd,Jc,Jv],[Jq,Je,Jh,Jb,Ju,Jc],[Jq,Je,Jb,Ju,Jd,Jc],[Jq,JC,Jb,Jd,Jc,Jg],[Jq,Ji,Jh,Jb,Jy,Jc],[Jq,Ji,Jh,Jb,Jd,Jc,Jg],[Jq,Ji,Jh,Jb,Jc,Jg],[Jq,Ji,Js,Jb,Jd,Jc],[Jq,Ji,Jb,Jy,Jd,Jc],[Jq,Ji,Jb,Jd,JE,Jg],[Jp,Je,Ji,Ja,Jh,Jc,Jv],[Jp,Je,Ja,Jh,Ju,Jc],[Jp,Qd,Ja,Jh,Jf,Jc],[Jp,Ji,Ja,Jh,Jy,Jc],[Jp,Ji,Ja,Jh,Jc,Jg],[Jp,Ji,Jb,Jd,Jc,JE],[Jp,Ja,JA,Jh,Jf,Jc,Jg],[Jp,Ja,Jh,Kq,Jf,Jc],[Jp,Ja,Jh,Jy,Jf,Jc,Jv],[Jp,Ja,Jh,Jn,Jd,Jc],[Jp,Ja,Jh,Jn,Jc],[Jp,Ja,Jh,Jn,Jc,Jg],[Jp,Ja,Jh,Jf,Jc,JE],[Jp,Ja,Jh,Jf,Jc,Jv,JK],[Jp,Ja,Jh,Jf,Jc,JK],[Jp,Ja,Js,Jn,Jd,Jc],[Q3,Je,Ja,Jh,Jb,Ju,Jc],[Q5,Je,Ji,Jb,Jd,Jc],[J5,Je,J9,Ja,Jh,Jc],[J5,Je,Ji,Ja,Jh,Jc],[J5,Ja,Jh,Jy,Jf,Jc],[J5,Ja,Jh,Jf,Jc,Jg],[Je,Kn,Ji,Ja,Jh,Jc],[Je,KP,Ji,Jh,Jb,Jc],[Je,KP,Ji,Jb,Jd,Jc],[Je,J2,Ji,Jh,Jb,Jc],[Je,Vb,Ji,Jb,Jd,Jc],[Je,Vc,Ji,Jb,Jd,Jc],[Je,Ve,Ji,Ja,Jh,Jc],[Je,JU,Jh,Jb,Ju,Jc],[Je,JU,Jb,Ju,Jd,Jc],[Je,Jx,Ji,Jb,Jw,Jd,Jc],[Je,Jx,Ji,Jb,Jd,Jc,J8],[Je,Ji,Vm,Jh,Jb,Jc],[Je,Ji,Jh,Jb,Qm,Jc],[Je,Ji,Jh,Jb,Jc,JE],[Je,Ji,Jh,Jb,Jc,KJ],[Je,Ji,Kp,Jb,Jd,Jc],[Je,Ji,Kp,Jb,Jd,Jc,JE],[Je,Ji,Jb,KI,Jd,Jc],[Je,Ji,Jb,Qn,Jd,Jc],[Je,Ji,Jb,JH,Jd,Jc],[Je,Ji,Jb,JH,Jc],[Je,Ji,Jb,JH,Jc,Jg],[Je,Ji,Jb,Vy,Jd,Jc],[Je,Ji,Jb,Jd,Kt,Jc],[Je,Ji,Jb,Jd,Jc,Vz],[Je,Ji,Jb,Jd,Jc,Qp],[Je,Ji,Jb,Jd,Jc,Qq],[Je,Ji,Jb,Jd,Jc,Qr],[Je,Ji,Jb,Jd,Jc,KJ],[Je,0xcc00cc00fcf0cc00,Ja,Jh,Jb,Jc],[Je,JJ,Jh,Jb,Ju,Jc],[Je,J0,Jh,Jb,Jf,Jc,Jv],[Je,J0,Jb,Jf,Jd,Jc,Jv],[Je,Ja,0xdc50cc00dc50cc00,Jh,Jb,Jc],[Je,Ja,JA,Jh,Jb,Jn,Jc],[Je,Ja,JA,Jb,Jn,Jd,Jc],[Je,Ja,Jh,JF,JV,Jc],[Je,Ja,Jh,JF,Jf,Jg],[Je,Ja,Jh,JF,Jf,Jv],[Je,Ja,Jh,KF,Jf,Jc],[Je,Ja,Jh,Jb,Kb,Jc],[Je,Ja,Jh,Jb,Kb,Jc,Jg],[Je,Ja,Jh,Jb,Ju,Jc,Jg],[Je,Ja,Jh,Jb,Jn,Jw,Jc],[Je,Ja,Jh,Jb,J1,Jc,Jv],[Je,Ja,Jh,Jb,JZ,Jd,Jc],[Je,Ja,Jh,Jb,JZ,Jc],[Je,Ja,Jh,Vu,Jf,Jc],[Je,Ja,Jh,Jf,Jc,VC],[Je,Ja,JF,Jb,Jn,Jd,Jg],[Je,Ja,JF,Jb,Jf,Jw,Jg],[Je,Ja,KE,Jb,Jf,Jd,Jc],[Je,Ja,Jb,Kb,Jd,Jc],[Je,Ja,Jb,Kb,Jd,Jc,Jg],[Je,Ja,Jb,Ju,Jc,Jv],[Je,Ja,Jb,Jn,J3,Jd,Jg],[Je,Ja,Jb,J1,Jd,Jc,Jv],[Je,Ja,Jb,Jf,Jd,Jc,VA],[Je,Ja,Jb,JZ,Jd,Jc],[J9,Ja,Jh,Jb,Jc,Jg],[J9,Ja,Jb,Jd,Jc,Jg],[Qe,Ji,Jb,Jd,Jc,Jg],[J2,Ji,Jb,Jd,Jc,Jg],[QA,Ji,Ja,Jb,Jc,Jg],[JU,Ji,Jh,Jb,Jc,Jg],[JU,Ji,Jb,Jd,Jc,Jg],[Jx,JC,Jb,Jd,Jc,Jg],[Jx,Ji,Jb,Jw,Jd,Jc,Jg],[Ko,Ja,Jh,Jb,Jc,Jg],[Ko,Ja,Jb,Jd,Jc,Jg],[JC,JJ,Jb,Jd,Jc,Jg],[JC,Ja,Jh,Jb,Jd,Jc,Jg],[JC,Ja,Jh,Jb,Jc,Jg],[JC,Ja,Js,Jb,Jd,Jc],[0xcc00cc008800cc00,Ja,Jb,Jd,Jc,Jg],[0xcc00cc008c008c00,Ja,Jb,Jd,Jc,Jg],[Ji,JJ,Jh,Jb,Jc,Jg],[Ji,JJ,Js,Jb,Jd,Jc,Jg],[Ji,Ja,Jb,J3,Jd,Jg],[Ji,Ja,Jb,0xffff0000bbff0000,Jc,Jg],[Ji,Ja,Jb,Jd,VB,Jg],[Ji,Ja,Jb,Jd,J8,Jg],[Ji,KD,Jb,Jd,Jc,Jg],[Ji,KG,Jb,Jd,Jc,Jg],[Ji,Jb,JH,Jd,Jc,Jg],[Ji,Jb,JH,Jc,Jg],[Ji,Jb,Jd,Kt,Jc],[Ji,Jb,Jd,Jc,Jg,VE],[Ji,Jb,Jd,JE,Jg],[0xcc00ff008800ff00,Ja,Jb,Jd,Jc,Jg],[JD,Ja,Jb,Jf,J3,Jd,Jg],[JD,Jb,Jf,JH,Jc,Jg],[JD,Jb,Jf,Jd,JE,Jg],[J0,Jh,Jb,Jf,Jd,Jc,Jg],[J0,Jh,Jb,Jf,Jc,Jg],[J0,Jb,Jf,Jd,Jc,Jg],[Ja,0xcf00cf008f008f00,Jb,Jd,Jc,Jg],[Ja,JA,Jh,Jb,Jn,Jc,Jg],[Ja,JA,Js,Jb,Jn,Jd,Jc],[Ja,JA,Jb,Jn,Jd,Jc,Jg],[Ja,Qg,Jb,Jf,Jc,Jg],[Ja,Jh,J7,Jb,Jf,Jc,Jg],[Ja,Jh,JF,Jf,Jg],[Ja,Jh,KF,Jf,Jc,Jg],[Ja,Jh,Jb,Kb,Jc,Jg],[Ja,Jh,Jb,Kq,Jf,Jc,Jg],[Ja,Jh,Jb,Vt,Jf,Jc],[Ja,Jh,Jb,Ju,Jc,Jg],[Ja,Jh,Jb,Jn,Jw,Jc,Jg],[Ja,Jh,Jb,Kc,Jc,Jg],[Ja,Jh,Jb,QJ,Jc,Jg],[Ja,Jh,Jb,JO,Jd,Jc,Jg],[Ja,Jh,Jb,JO,Jc,Jg],[Ja,Jh,Jb,J1,Jd,Jc,Jg],[Ja,Jh,Jb,J1,Jc,Jg],[Ja,Jh,Jb,Jf,Kt,Jc],[Ja,Jh,Jb,Jf,KT,Jg],[Ja,Jh,Jb,Jf,JE,Jg],[Ja,Jh,Jb,Jf,KV,Jg],[Ja,Jh,Jb,Jf,J8,Jg],[Ja,Jh,Jb,JZ,Jd,Jc,Jg],[Ja,Jh,Jb,JZ,Jc,Jg],[Ja,J7,Jb,Jf,Jd,Jc,Jg],[Ja,J7,Jb,Jf,Jc,Jg],[Ja,JF,Jb,Jn,Jd,Jg],[Ja,JF,Jb,Jf,Jw,Jg],[Ja,Kp,Jb,Jf,Jd,JE,Jg],[Ja,Kp,Jb,Jf,Jd,Jg],[Ja,Vp,Jb,Jf,Jd,Jg],[Ja,Js,Jb,Jn,Jw,Jd,Jc],[Ja,Js,Jb,JO,Jd,Jc],[Ja,Jb,Kb,Jd,Jc,Jg],[Ja,Jb,Vr,Jf,Jc,Jg],[Ja,Jb,Kq,Jf,Jd,Jc,Jg],[Ja,Jb,Jn,J3,Jd,Jg],[Ja,Jb,Jn,JH,Jc,Jg],[Ja,Jb,Jn,Jd,JE,Jg],[Ja,Jb,Jn,Jd,J8,Jg],[Ja,Jb,Kc,Jd,J8,Jg],[Ja,Jb,QJ,Jd,Jc,Jg],[Ja,Jb,JO,JH,Jc,Jg],[Ja,Jb,JO,Jd,JE,Jg],[Ja,Jb,JO,KS,Jc,Jg],[Ja,Jb,0xff00ff00bb00ff00,Jd,Jc,Jg],[Ja,Jb,0xff00ff00bf00bf00,Jd,Jc,Jg],[Ja,Jb,0xff00ff00ea00ea00,Jd,Jc,Jg],[Ja,Jb,J1,Jd,Jc,Jg],[Ja,Jb,Jf,Qn,Jd,Jg],[Ja,Jb,Jf,Jw,J8,Jg],[Ja,Jb,Jf,JH,Kt,Jc],[Ja,Jb,Jf,JH,JE,Jg],[Ja,Jb,Jf,Vx,Jc,Jg],[Ja,Jb,Jf,Jd,KT,Jg],[Ja,Jb,Jf,Jd,Qp,Jg],[Ja,Jb,Jf,Jd,Qq,Jg],[Ja,Jb,Jf,Jd,KV,Jg],[Ja,Jb,Jf,KS,JE,Jg],[Ja,Jb,JZ,Jd,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 354) (nx := stop_x_5) (decHints stop_P 1470 [0x57c5d1df47c232df,0x6e1df0101010da7c,0x1c7f52ae1df8e1df,0xf2152a7e1df01010,0x2b27cbcf0d4b6d1d,0xd7f67f3b9e1df06b,0x1010106b1df406b1,0x3f5afccfad2ce1df,0xfae7f40f2101010e,0xf64f25e1df017b1d,0x7d1df8b1df2a01f7,0x2b3cb7f77f022df1,0xf0dd6af87f3b606b,0x15cfb7f6b35b022d,0x04b9b1df408f106b,0x210370ff6fdbf35b,0xf2e31dfcb0df05b8,0xdf1ab1df5b105e1d,0x010104298f142bb1,0x121012021902df01,0x1ee1df21722df610,0xb2171df12f31df12,0x6cf0271df3050905,0x71df10102123155b,0xbbff8f4015b035f3,0xf7bf40602df43042,0x12df307bf434ac0d,0xdf5454540140542a,0xdf42f01bf1df0270,0x25270df5f1df56f1,0xf025f1df355f1df1,0x0302df5235118f8b,0x58f1df16f1df0505,0x02df5571df058bf0,0x8f6a0df401510104,0x5405051b2304012b,0x1df4501535e5f212,0x1abf21f031528f7e,0xf6e1df25128f1df0,0x0df221f42f2f5f21,0x520512360df04036,0xf1df05f1df205250,0xf056f1df91f0102a,0xdf0501cff1df9f1d,0xc2502052544c5af1,0xff1df02012520201,0xf108e1df25040202,0x0f20bf1df501e70d,0xbdf1df253c505b2a,0xa1df50e80df004f5,0x2df00b0a2f04a02b,0x0400ba2f02ba2f10,0xe1df2df1df99fa2f,0xf1df050170df10c9,0xfd59bf0dcf1df05b,0xa02fd043c5a4f402,0xf8f3029f1df01040,0x2314b30302534b32,0x1b302202df04b623,0xf3037bf03fc0df35,0xf30340301530302d,0xdf3037bf034b35e2,0x0520203030430402,0x031f1df6d1305101,0xf532024136d10303,0x3010d1df0101f02d,0x0d1df1031b0012df,0x515abf21fbf1df05,0x971df3051303021f,0x312dff8f0660df31,0x12df0660dff8f050,0xbf3512df14103052,0xd612df0104131512,0xb15488f201040303,0xbbff8f213410121b,0x12df1010340660df,0x3d34a71df343150a,0x31301ba0df301503,0x30240b71dfcf1df1,0xf3b6b40df1df2102,0x2df3506f05bac71d,0x1c313802df1c1512,0x1df0ef1dfdb90909,0x70df08f1df159fe7,0xfae1df5010ff1dfa,0x241a02df91f0f71d,0x4040281df9bf7af4,0x43b0102df3b481df,0x31525381dfab3b6b,0xfc22df802df14b31,0xf180df8bf109502d,0x0df31180df01af1d,0x602df403581df118,0x81df3054233b03b3,0x2fc460df03042326,0x850df43401f14345,0x3106012130a138af,0x38f3051ee1df0302,0x40201010210145f0,0xf012020bf2c0df20,0x3050302f1df9db1d,0x01013f1df7cf09af,0x9f201f22df0a0101,0x1bf780dfaafa74f1,0x80df120201922df0,0x0f2baf780df0a5f7,0x8fd90df0a0203b05,0x20a2450124fb1df4,0x16f1050317d1010a,0xf36b02df1caf010a,0xbc121503214b36e0,0x320420421324b210,0xdf2fc460df0e02df,0xdf460df2f81df460,0x191df313434100c1,0x21c1df3850df101f,0x3fe1df12a8f01401,0x50df0cc1df4e02df,0xd53f850df2291df8,0x612df12012df1013,0xf12b8f01bc104212,0x212df578f1abf598,0x1f512df52fc312df,0x0b02df1c28a0df40,0x70df042b8f042a8f,0xf770df391df4dcf7,0x5f770df03b402c1d,0x55f2491df770df0b,0x6b4020a2770df45b,0x0233f591dfa9f3b0,0x3c1df691dfa063c4,0xdf3b326f458f06b0,0xdf05b2daf3034e02,0x91dffaf101ecf550,0x1df422df36bf65f9,0x09524b23222df1be,0x91df9db9db2d1df9,0x4f68f3b01c52fdba,0x0df35f02df1faf90,0x1dfc9f3093f161a7,0x0dfc91df1a70dfce,0x84f40822df107fa7,0x02e91df303106eaf,0x0df0402f91df3034,0x480df0a1df4a7fd7,0xf480df03b105c1df,0x5f21a1df480df097,0xb2a1df4d9fab0407,0x1dfab03b406c1dfa,0x9069f23a1dfab094,0x385f5b3035012df1,0x3234251abf3b55b0,0xb0c12df24b23124b,0xdfab4a1df4351dfa,0xfab04d12df3b07c1,0xf3b5a1dfab3bb41d,0x6a1dfea1df101043,0xdf05b8c1df550df4,0xdf550df0da1df550,0xf18c0171017f27a1,0x2f13a22df18c222d,0xdf05212df1a22df8,0x69a1df424b252312,0x1dfa90df049c1df0,0xcdb4bf909ac1dfaa,0x6523412df3b31c01,0x71d1dfb02dfea1df,0xb8f3b5b42a8f04b6,0xf042a8f0404203ba,0x04045b45b45b42b8,0x1343bf3512df4304,0x2712df012612df12,0xbf010104812df3ba,0xf3ba25a12df3ba2b,0x004e12df3b01b12d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 572 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[QK,Ja,Jb,Jf,Jd,Jc,Jg],[1140868096,Ji,Ja,Jb,Jd,Jc,Jg],[QL,Ja,Jb,Jf,Jd,Jc,Jg],[Jt,Jk,Ja,Jb,Jf,Jd,Jc],[Jt,Jj,Ja,Jb,Jf,Jd,Jg],[Jt,Jo,Ja,Jb,Jf,Jd,Jg],[Jt,JI,Ja,Jb,Jf,Jc,Jg],[Jt,Je,Ji,Jb,Jd,Jc],[Jt,Je,Ji,Jb,Jd,Jc,Jg],[Jt,Ji,Jb,Jd,Jc,Jg],[Jt,JD,Jb,Jf,Jd,Jc,Jg],[Jt,Ja,Jh,Jb,Jf,Jd,Jc,Jg],[Jt,Ja,Jh,Jb,Jf,Jc,Jg],[Jt,Ja,Js,Jb,Jf,Jd,Jc],[Jt,Ja,Jb,Jn,Jd,Jc,Jg],[Jt,Ja,Jb,JO,Jd,Jc,Jg],[Jt,Ja,Jb,Jf,JH,Jc,Jg],[Jt,Ja,Jb,Jf,Jd,JE,Jg],[Jt,Ja,Jb,Jf,KS,Jc,Jg],[Kw,Jj,Je,Ja,Jb,Jf,Jd,Jc],[Kw,Je,Ja,Jh,Jb,Jf,Jc],[Kw,Je,Ja,Jb,Jf,Jd,Jc],[Kw,Ja,Jh,Jb,Jf,Jc,Jg],[Kw,Ja,Jb,Jf,Jd,Jc,Jg],[Jk,Jl,Je,Ja,Jb,Jf,Jd,Jc],[Jk,Jj,Jq,Ja,Jb,Jf,Jd,Jc],[Jk,Jj,Je,Ji,Ja,Jb,Jd,Jc],[Jk,Jj,Je,Ja,Jh,Jf,Jd,Jc],[Jk,Jj,Je,Ja,Jh,Jf,Jc],[Jk,Jj,Je,Ja,Js,Jf,Jd,Jc],[Jk,Jj,Je,Ja,Jb,JS,Jd,Jc],[Jk,Jo,Ja,Jb,Jf,Jd,Jg],[Jk,Jq,Ja,Jb,Jf,Jd,Jc],[Jk,Je,Ji,Ja,Jb,Jd,Jc],[Jk,Je,Ja,Jh,Jf,Jd,Jc],[Jk,Je,Ja,Jh,Jf,Jc],[Jk,Je,Ja,Jh,Jf,Jc,Jg],[Jk,Je,Ja,Js,Jf,Jd,Jc],[Jk,Je,Ja,Jb,Jn,Jd,Jc],[Jk,Je,Ja,Jb,JS,Jd,Jc],[Jk,Ji,Ja,Jb,Jd,Jc,Jg],[Jk,JD,Ja,Jb,Jf,Jd,Jc],[Jk,Ja,Jh,Jf,Jd,Jc,Jg],[Jk,Ja,Jh,Jf,Jc,Jg],[Jk,Ja,Js,Jf,Jd,Jc,Jg],[Jk,Ja,Jb,Jn,Jd,Jc],[Jk,Ja,Jb,Jn,Jd,Jc,Jg],[Jk,Ja,Jb,JS,Jd,Jc,Jg],[JW,Jj,Ja,Jb,Jf,Jd,Jg],[JW,Je,Ji,Ja,Jb,Jd,Jc],[JW,Je,Ja,Jh,Jb,Jf,Jc],[JW,Je,Ja,Jb,Jn,Jd,Jc],[JW,Je,Ja,Jb,Kc,Jd,Jc],[JW,Je,Ja,Jb,Jf,Jw,Jc],[JW,Ji,Ja,Jb,Jd,Jc,Jg],[JW,Ja,Jh,Jb,Jf,Jc,Jg],[JW,Ja,Jb,Jn,Jd,Jc,Jg],[JW,Ja,Jb,Kc,Jd,Jc,Jg],[JW,Ja,Jb,Jf,Jw,Jc,Jg],[JW,Ja,Jb,Jf,Jd,J8,Jg],[KX,Jj,Je,Ja,Jb,Jf,Jd,Jc],[JX,JI,Ji,Ja,Jb,Jc],[JX,Jr,Ja,Jh,Jb,Jd,Jc],[JX,Jr,Ja,Jh,Jb,Jc],[JX,Jr,Ja,Jb,Jd,Jc],[JX,KA,Ja,Jb,Jf,Jd,Jc],[JX,Jx,Ji,Jb,Jd,Jc],[JX,Ji,JJ,Jb,Jd,Jc],[JX,Ji,Ja,Jh,Jb,Jd,Jc],[JX,Ji,Ja,Jh,Jb,Jc],[J4,Jj,Je,Ja,Jb,Jf,Jd,Jc],[J4,Je,Ja,Jb,Jf,Jd,Jc],[Kx,Je,Ja,Jb,Jf,Jd,Jc],[JL,Jl,Je,Ja,Jb,Jf,Jd,Jc],[JL,Jj,Je,Ji,Jb,Jd,Jc],[JL,Jj,Je,Ja,Jh,Jf,Jd,Jc],[JL,Jj,Je,Ja,Jh,Jf,Jc],[JL,Jj,Ja,Jb,Jf,Jd,Jg],[JL,Je,Ji,Jb,Jd,Jc],[QN,Je,Ji,Jb,Jd,Jc],[JQ,Jl,Jj,Je,Ja,Jb,Jf,Jd],[JQ,Jj,Je,Ji,Jb,Jd],[JQ,Jj,Je,Ja,Jh,Jf],[JQ,Jj,Je,Ja,Jh,Jf,Jd],[JQ,JI,Je,Ji,Jb,Jc],[JQ,JG,Je,Ji,Jb,Jd,Jc],[JQ,Je,Ji,Jh,Jb,Jd,Jc],[JQ,Je,Ji,Jh,Jb,Jc],[JQ,Je,Ji,Jb,Jd,KW],[Jl,Jj,Je,Ji,Ja,Jb,Jd,Jc],[Jl,Jj,Je,Ja,Jb,JV,Jd,Jc],[Jl,Jj,Je,Ja,Jb,Jf,Jd,Jg],[Jl,Jj,Je,Ja,Jb,Jf,Jd,Jv],[Jl,Jj,Ja,Jb,Jf,Jd,Jg],[Jl,Jo,Ja,Jb,Jf,Jd,Jg],[Jl,Jr,Je,Ja,Jh,Jb,Jc],[Jl,Jr,Je,Ja,Jb,Jd,Jc],[Jl,Jp,Je,Ja,Jh,Jf,Jc],[Jl,Je,Ji,Ja,Jh,Jb,Jc],[Jl,Je,Ji,Ja,Jb,Jd,Jc],[Jl,Je,Ja,Jh,JF,Jf,Jc],[Jl,Je,Ja,Jh,Jb,JV,Jc],[Jl,Je,Ja,Jh,Jb,Jf,Jg],[Jl,Je,Ja,Jh,Jb,Jf,Jv],[Jl,Je,Ja,Jb,JV,Jd,Jc],[Jl,Je,Ja,Jb,Jf,Jd,Jg],[Jl,Je,Ja,Jb,Jf,Jd,Jv],[Jl,Ja,Jh,Jb,Jf,Jd,Jg],[Jl,Ja,Jh,Jb,Jf,Jg],[Jl,Ja,Jb,Jf,Jd,Jg],[Jj,Kl,Je,Ja,Jh,Jf,Jc],[Jj,Jr,Je,Ja,Jh,Jd,Jc],[Jj,Jr,Je,Ja,Jh,Jc],[Jj,Jq,Je,Ji,Jb,Jd,Jc],[Jj,Jq,Je,Ja,Jh,Jf,Jd,Jc],[Jj,Jq,Je,Ja,Jh,Jf,Jc],[Jj,Jq,Ja,Jb,Jf,Jd,Jg],[Jj,JY,Je,Ja,Jh,Jf,Jc],[Jj,JG,Je,Ji,Ja,Jb,Jd,Jc],[Jj,JG,Je,Ja,Jh,Jf,Jc],[Jj,JG,Ja,Jb,Jf,Jd,Jg],[Jj,Je,Qd,Ja,Jb,Jf,Jd,Jc],[Jj,Je,J2,Ja,Jb,Jf,Jd,Jc],[Jj,Je,JU,Ja,Jh,Jf,Jc],[Jj,Je,Ji,JJ,Jb,Jd,Jc],[Jj,Je,Ji,Ja,Jh,Jd,Jc],[Jj,Je,Ji,Ja,Jh,Jc],[Jj,Je,Ji,Ja,Jb,Jd,Jg],[Jj,Je,JJ,Ja,Jh,Jf,Jc],[Jj,Je,Ja,Jh,Jy,Jf,Jd,Jc],[Jj,Je,Ja,Jh,Jy,Jf,Jc],[Jj,Je,Ja,Jh,Jf,Jd,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 572) (nx := stop_x_6) (decHints stop_P 1752 [0xf41ef2df012c03df,0xc3b2703df09f503d,0xdfa10f60df05c049,0x1210120eb2df1db2,0xc803df103ddf2df0,0x12f70df07f01212e,0xcb1f06040b0f48d0,0xb2b1df06ea1df26f,0x20f15b1df4b1df0c,0x15dc0f9d230f0a3f,0xdf1a10e1df6aed14,0xd10120f6e1df44e1,0x2fe1df101add0fa2,0x40f1088f1ce1df01,0xbc282df182df0702,0x82df4076f10fb010,0xf04a6f2010401bc3,0x4ec1c2df9c31f076,0x3c2df2c2dff1fd4f,0xf01016c2dfb6f60f,0x0ff0f41fc4f10131,0x60f8dbd230f60f04,0xf9c2df401012142d,0x4231f42ac2df5a0d,0x1531dd2df98e2df0,0x9d93f420f1041f5b,0x2df3d2df01d0fb2f,0xed2df0622d2df39e,0xb12f0f023e2dfb2f,0x0fb2fe0f21db2f03,0x0df0f2df3b0b0f2c,0xad5d260df04bd026,0x4a0df5f2df42b012,0xf4104231f426f2df,0xdfd70dfaf2dfcf2d,0x9c2df04231f42bf2,0x0df01af2df0c70df,0xf1fc70df2403df75,0xbf2df4bcac2df042,0x48a0df403dfa03df,0x03dcf2df41042b6f,0x12cf042d4fa03df1,0x6592df2532160df0,0x2db2902123234302,0xe2dfcd2df965d2df,0xdf91232e4f323424,0xf14b4c42903df9f2,0x0df106ceb05b23dc,0x0df101cdb3f06026,0xf9151f0b3f2020c6,0x600b646c6031681d,0x08af61f6310f3010,0x0b03fcd8646c0206,0x81df02f3cf6051f6,0x61f26f81df5b260f,0x13e1df41aeba4c14,0x12f4eba6eb5e1df4,0xf0f70df0126d6f46,0x32f0a21401e3fa32,0x848484141dda0202,0x21b5cf266c22f0ba,0x50fe3f86cf0be6f1,0x0b6cdd0b20206c0b,0x848282022b66c71f,0x1f4e6ff2f6cf4f42,0x0ba83b82600bf6f8,0xa0f6f420a80df404,0x2df0216cfa02040b,0xa42f2060a219c29b,0xdfa259fa8d20a0df,0x1fa020242f0120a0,0x6c13f0ba84141a09,0x46c55f23f15f449f,0xf122b7cf28412f6c,0xbc3f235f865f0b45,0xf0bb0f91f26c59f0,0x3f52f245fc6f6c05,0xa82833ff3f0b25fd,0x2f0404f0ba804f42,0xf55f0ba80dfa4cf4,0x20462d6fa80df433,0x0462040b04f2f3f4,0x0df4a80df3b65f42,0xa1df26285f4b62c8,0x5f323cb1b1df3b6d,0x121432104021cb27,0x1343026592df2302,0x912d8f4d8f4b4123,0xbec28b2df0214312,0x6213212fb2df1a2f,0xdfbd2df965d2df23,0x4123275f323125e2,0x90df427f2dfe90df,0xf3123428f2df312e,0x8f2df94b2342203d,0xf85f234b426203df,0xdf31013010101069,0x07690df060703690,0x43f00b43f0910107,0x1090102b0d1f0d1f,0x00b03103070df010,0x209f7170070df17f,0x0df0505a1f62fb1f,0x1a2df23172f0fc56,0xf010131353fed149,0xbbb71df010114f24,0x4f079fd1f0614f10,0xf89f1bb3101695f3,0x1673f0bb6110f034,0x7f095f5b73f8cf60,0xf8203b1df1016062,0x9f083f79f024f683,0xf72df5bd21df8cf8,0x0101b0d1f0d1f0bb,0x644f10344f010101,0x06e71df0837f47f0,0x0101037f5b73f017,0x0101b047f1313136,0xf10101303010101b,0x047f10103010a72d,0x1b131df0707972df,0x50df10107037f703,0x1df144f54f3114f9,0x61020acf3470df09,0xdf6157f76eb64c20,0x1dfacf6101013091,0xfeb5616124f820fa,0x6cb67fbcf9cf6754,0x16390f4361e1df91,0x0df5613ccf13cb36,0xdf64f71c3712df09,0xdf77f31c31513860,0x8a52df51214c3860,0x1c56c14c6c5050b5,0x03b82df156599f6c,0xf31a9f753101b309,0x153a50df3a50df74,0xa50dfc5f15310903,0x492df292df916513,0xaa0df53dca41df15,0xdfb41df3536292df,0x505392dfeb503470,0x31df5eb5799f4ceb,0x1ca5ff2febb31dfc,0x0df503492dff80df,0x470dfa7f35315376,0xfeb511ceb5051503,0xff80df5031cb1cb5,0xf77f97138631760d,0xf949febcbe31dfb7,0xa41dfeb63cb3cbec,0x84f4cb41df74d2df,0x3b9fa9f7eb38fcf3,0x4f941df364f7cb1d,0xf7c6febf31df87f8,0xf3b7f4c6a7f713c9,0xf97f1c5f7eb8351d,0x3251dfcbd9f7eb20,0xf3010306d5f01030,0xf3722f512df030f9,0x4f3860df9303860d,0xf612df6090c51df9,0x03860df703071f3c,0x30af0307571dfd5f,0xf7073d51dfa51df7,0x2fb3f72f62f0b51d,0x1060f371df051513,0x4af861df0d7f60f0,0x861dfe7f10310401,0xdf01be3fcd0a1f60,0x2f5af010b2f03f71,0xc7f04af5b73ff7fb,0xcb051fcb1f060b2f,0x7fe7fd7f3b2391df,0x8303214b69f6363f,0xf3836aaf271df963,0xb6302101024b206a,0x08f32931032369f4,0xf320123285f4b620,0x1343ab24b4c25208,0x71df291df391df13,0x6491df30311b6033,0x318f936baf761df9,0xe5f1010691df1010,0x861df30313134fa0,0xfe5f313158ff5f31,0x51fe62df6047f373,0x3f01795f73f610dd,0xf971df7328f04af7,0x071d5f0181df10da,0xa71df37f718f73f1,0x21d7f083f0512020,0x2971dff5f083f020,0x349e5f0168f30310,0x0f03f819af83a1df,0x864b196f610f96f5,0x10104a1dfab235af,0xb27af0afab0ab28f,0xf186cb780b6816fa,0xcb2cb8733a1df8e7,0x4f0b02cb0f5f708f,0xf261df2af9af06f9,0x0cb238f381df481d]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Jj,Je,Ja,Jh,Jf,Jd,Jv],[Jj,Je,Ja,Jh,Jf,Jg],[Jj,Je,Ja,Jh,Jf,Jv],[Jj,Je,Ja,Js,Jf,Jd,Jg],[Jj,Je,Ja,Jb,JV,Jd,Jc],[Jj,Je,Ja,Jb,Jn,Jd],[Jj,Je,Ja,Jb,Jn,Jd,Jg],[Jj,Je,Ja,Jb,JS,Jd,Jc],[Jj,Je,Ja,Jb,Jf,KI,Jd,Jc],[Jj,Je,Ja,Jb,Jf,Jw,Jd,Jg],[Jj,Je,Ja,Jb,Jf,Qo,Jd,Jc],[Jj,Ji,Ja,Jb,Jd,Jg],[Jj,JJ,Ja,Jb,Jf,Jd,Jg],[Jj,JD,Ja,Jb,Jf,Jd,Jg],[Jj,Ja,Jh,Jf,Jd,Jg],[Jj,Ja,Jh,Jf,Jg],[Jj,Ja,Js,Jf,Jd,Jg],[Jj,Ja,Jb,Jn,Jd,Jg],[Jj,Ja,Jb,Jf,Jw,Jd,Jg],[KK,Je,Ja,Jh,Jb,Jf,Jc],[KK,Je,Ja,Jb,Jf,Jd,Jc],[Jo,Jr,Je,Ja,Jh,Jb,Jc],[Jo,KB,Je,Ja,Jb,Jf,Jd,Jc],[Jo,Jq,Jp,Ja,Jb,Jf,Jd,Jc],[Jo,Jq,Je,Ji,Jb,Jd,Jc],[Jo,Jq,Ja,Jb,Jf,Jd,Jg],[Jo,Jp,Je,Ji,Ja,Jb,Jd,Jc],[Jo,Jp,Je,Ja,Jh,Jf,Jc],[Jo,Jp,Ja,Jb,Jf,Jd,Jg],[Jo,Je,Jx,Ji,Jb,Jd,Jc],[Jo,Je,Jx,Ja,Jb,Jf,Jd,Jg],[Jo,Je,Ji,Ja,Jh,Jb,Jc],[Jo,Je,Ji,Ja,Jb,Jd,Jg],[Jo,Je,Ja,KD,Jb,Jf,Jd,Jc],[Jo,Je,Ja,Jh,Jb,Jf,Jg],[Jo,Je,Ja,Jh,Jb,Jf,Jv],[Jo,Je,Ja,Js,Jb,Jf,Jd,Jg],[Jo,Je,Ja,KF,Jb,Jf,Jd,Jc],[Jo,Je,Ja,Jb,JV,Jd,Jc],[Jo,Je,Ja,Jb,Jn,Jd,Jg],[Jo,Je,Ja,Jb,Kc,Jd,Jc],[Jo,Je,Ja,Jb,Jf,Jw,Jg],[Jo,Jx,Ja,Jb,Jf,Jd,Jg],[Jo,Ji,Ja,Jb,Jd,Jg],[Jo,JD,Ja,Jb,Jf,Jd,Jg],[Jo,Ja,Jh,Jb,Jf,Jg],[Jo,Ja,Js,Jb,Jf,Jd,Jg],[Jo,Ja,Jb,Jn,Jd,Jg],[Jo,Ja,Jb,Jf,Jw,Jg],[QO,Ja,Jb,Jf,Jd,Jc,Jg],[JI,Jq,Je,Ji,Jb,Jc],[JI,Jq,Ja,Jb,Jf,Jc,Jg],[JI,Je,Ji,Ja,Jb,Jc,Jg],[JI,Je,Ja,Jb,Jn,Jc],[JI,Je,Ja,Jb,Jn,Jc,Jg],[JI,Je,Ja,Jb,Jf,Jc,JE],[JI,Ji,Ja,Jb,Jc,Jg],[JI,JD,Ja,Jb,Jf,Jc,Jg],[JI,Ja,Jb,Jn,Jc,Jg],[KL,Je,Ja,Jb,Jf,Jd,Jc],[KL,Ja,Jb,Jf,Jd,Jc,Jg],[KZ,Je,Ja,Jb,Jf,Jd,Jc],[JP,Je,Ja,Jb,Jd,Jc],[JP,Je,Ja,Jb,Jd,Jc,Jg],[JP,Ja,Jb,Jn,Jd,Jc,Jg],[JP,Ja,Jb,Jd,Jc,Jg],[K0,Ja,Jb,Jn,Jd,Jc,Jg],[Qs,Je,Ja,Jb,Jn,Jd,Jc],[Qs,Ja,Jb,Jn,Jd,Jc,Jg],[Kk,Je,Ja,Jh,Jb,Jd,Jc],[Kk,Je,Ja,Jh,Jb,Jc],[Kk,Je,Ja,Jb,Jd,Jc],[K2,Ja,Jb,Jf,Jd,Jc,Jg],[Kl,Ja,Jh,Jb,Jf,Jc,Jg],[Kl,Ja,Jb,Jf,Jd,Jc,Jg],[Jr,JY,Je,Ja,Jh,Jb,Jc],[Jr,JY,Je,Ja,Jb,Jd,Jc],[Jr,Jp,Je,Ja,Jh,Jd,Jc],[Jr,Jp,Je,Ja,Jh,Jc],[Jr,JG,Je,Ja,Jh,Jb,Jc],[Jr,Je,Ja,Jh,Jb,Jy,Jc],[Jr,Je,Ja,Jh,Jb,Jd,Jc,Jg],[Jr,Je,Ja,Jh,Jb,Jc,KU],[Jr,Je,Ja,Jh,Jb,Jc,Jg],[Jr,Je,Ja,Jh,Jb,Jc,Jv],[Jr,Je,Ja,Jb,Jy,Jd,Jc],[Jr,Je,Ja,Jb,Jd,Jc,KU],[Jr,Je,Ja,Jb,Jd,Jc,Jg],[Jr,Je,Ja,Jb,Jd,Jc,Jv],[Jr,Ja,Jh,Jb,Jd,Jc,Jg],[Jr,Ja,Jh,Jb,Jc,Jg],[Jr,Ja,Jb,Jd,Jc,Jg],[Qu,Je,Ja,Jb,Jf,Jd,Jc],[Qu,Ja,Jb,Jf,Jd,Jc,Jg],[Jm,Je,Ja,Jh,Jb,Jf,Jd,Jc],[Jm,Je,Ja,Jh,Jb,Jf,Jc],[Jm,Je,Ja,Jh,Jb,Jf,Jc,Jg],[Jm,Je,Ja,Jb,Jf,Jd,Jc],[Jm,Je,Ja,Jb,Jf,Jd,Jc,Jg],[Jm,Ja,Jh,Jb,Jf,Jd,Jc,Jg],[Jm,Ja,Jh,Jb,Jf,Jc,Jg],[Jm,Ja,Jb,Jf,Jd,Jc,Jg],[K6,Ja,Jb,Jf,Jd,Jc,Jg],[0x30f0000030f00000,Je,Ji,Ja,Jh,Jb,Jc],[Ki,Je,Jx,Ji,Jd,Jc],[QX,Je,Ja,Jb,Jf,Jd,Jc],[QX,Ja,Jb,Jf,Jd,Jc,Jg],[0x33330000f3f30000,Je,Ja,Jb,Jf,Jd,Jc],[KO,Jq,Je,Ji,Jb,Jd,Jc],[KO,Je,Jx,Ji,Jb,Jd,Jc],[KO,Je,Ji,JJ,Jb,Jc],[KO,Je,Ji,Ja,Jh,Jb,Jc],[JT,Je,Ja,Jb,Jd,Jc],[JT,Je,Ja,Jb,Jd,Jc,Jg],[JT,Ja,Jb,Jd,Jc,Jg],[Km,Je,Ja,Jh,Jb,Jd,Jc],[Km,Je,Ja,Jh,Jb,Jc],[Km,Je,Ja,Jb,Jd,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 572) (nx := stop_x_6) (decHints stop_P 1610 [0x0df36760df7c03df,0x702060b6899af376,0xf4a1dff7f84d86cb,0x4d0971df7202076a,0x6f2c71dfa51df720,0xf581df71af161df1,0x6327f02f6cbf281d,0xfc7f3cbf63f763f7,0x16f48fcbf73cbf7a,0x0303a71df7171df3,0xdf80b2628b51df73,0xdf10caf3b06f2d50,0x0b0670fa1df60470,0xf381df06ac57f070,0x05a2dfb5f702281d,0xcaf581df481df2ac,0x4dcf060ac191df3b,0x80df8af681df00b6,0x3b71df3b1df1310c,0xc191df38f06f2cb5,0x179f83f6103db437,0x10b0cb2df6c5f54f,0xf0b661df12591df0,0xf58f0b30f691df83,0x1012a91df991dfda,0x3010691df1201010,0xf12025bc91df068f,0x106591df08c2df97,0xf91dfe91dfeaf202,0x730b86cb7cb689f1,0xb9deaf4d68fcb58f,0xa1df2a1df3c51df0,0xa1df7561df361df8,0x4d8cf75f7a1dfcb5,0xf4d491df0b86cb76,0xc0f4de91dfdaf7f9,0x9a1df0a1dfd51df7,0xd21df6a1df3afe4f,0x2f6d50df9cf0b862,0xc91df991df0b20bd,0xf0b5df91df2d50df,0xf2d50df2a1df1a1d,0xaa1dfba1df0be51d,0x0b07020d50df2faf,0xb04f2df6acd9fbcf,0xf0b2ace9f591df00,0xdfba1df6a1df5a1d,0xc20b1df63bac0aa1,0xcb67f86f686a0f1a,0x010a91dfdb5251df,0xa1df3db2a1df3db2,0xb12120b1dffafdb7,0x8b1df4c52ab1505a,0x4c5ab54c59b1dfab,0xc5ab1dfab54c521c,0x2df090df103731c4,0xf43132b1bf71c371,0x2153f5055c1df126,0x15c1df51526f1051,0x490f41ed5156c1df,0xf2010a546c1df156,0xc512105a5c1df126,0x7c1df6c1c56c1641,0xdf4eba45a6eb14c5,0xa50df1bb101207c1,0xdf8c1df26f9c1df1,0xf4545101a50dfdc1,0xf1510371b0158c1d,0x51015031a50df34b,0x8c1dfa1aebf6c1df,0x4c54c9c1df4020a5,0xc1df4ceb52b392df,0x4fb1df0c1df51577,0x92dff80df1cac1df,0x34c78f154eb03154,0x1df359aa0df513cc,0x2dfb5fd8f4d8f11e,0xdfa48cd8fa2b07f9,0x2b1c1052b478fac1,0xb145482f0a2df513,0x3c1dfacc1df1601e,0x13bfeb2bfdc1df16,0xf2d1df10c5f0d1df,0xebfa5bf4bf2ddc1d,0xc1df41097f5d1df1,0x1dfa2bf2d1df1a6c,0xfeb1eb6717d1df6d,0xf4bf7eb32b094d2d,0xa4f31bf7d0f16d1d,0xb2c1df1c1dfcd1df,0xeb81314c6bf712fe,0x5bfdb1df1cc1df86,0x0df4ad7d1dfc50df,0x64eba4fcc9d1dfc5,0xfdd1dfed1dfc50df,0x18cd9fccf1ccfd1d,0x2bd8f72bd8fae2df,0x2d1df1d1df18c3bf,0xf2b8c48d1dfa0bf4,0xd6f4dd1dfed1df6b,0xf251df32e1df2b8c,0xdf2b32b3be2df182,0xba5d1df2b382f0d1,0xd1df3bb1df4a4f32,0x03d02e1df2b82f4f,0x1b545b47e1df01bc,0x19e1dfae1df0e2f0,0x01829e1df88f1010,0x2b5b101029e1df01,0x1014b2040400b010,0xdf1710ae1df88f10,0x210100b40f10bbe1,0x2b72b5b010be1df1,0x00b218e1dfbe1df0,0x0f41a0dfdb2dba01,0x43a1a0df98f4dbaa,0xf1df3dba1a0df041,0xf2bb1df1a0df4db1,0xf103f1df101030a0,0x04270a60df05c07b,0xf04a60df40405c01,0xc8bf04a60df43b8b,0x1df5c76fa60df405,0x1df1af1df9f1df8f,0xf1df2e9fa60df08e,0x04040bfa60df4cfb,0xdf1df40cf1df400b,0x03b01403b2b0df40,0x0104ef1df3b2b0df,0x3290df3106d06d03,0x06d06dff1df0c8f0,0x06d9bfd5f03290df,0x0dfbc02f2df30101,0x0df202102df03bbc,0x6ff1df020db1dfbc,0x03103032062e2df3,0x7d19bf5bc3f0f9f3,0x5b1010320603df10,0xb55b30303412df05,0xb05c0df8b0303034,0xdf0cf212df522f02,0x1f02b00b00cf55c0,0xf012df5312dfabf7,0x0303412df030300c,0x0a12df5abf0305b9,0x812df50af02b50ab,0x2df0b3d12df01c06,0xf2bb8fbbf532b021,0x70902b32b522f094,0x92df0609090c12df,0xf00b3a12df692df7,0x8f812df52b03312d,0x371ff4f0a51df70a,0x2df07012df960df9,0xf7960df3960df381,0x2df1c032b32bb51d,0x2df71c0abbbf50d1,0x2a2df3a2df01c0f1,0xf30bbf9302b0102b,0xb3902df91303960d,0xf02dfe12df77f370,0x713f0bc51df30b2b,0xfff1df02b32b1bf3,0x2df0c12df72b2b2d,0x3030b36d2df909a0,0xdfb12df364f72b30,0x05f0bd51df70be02,0x0f12df73b2df9bf0,0x10b1f2df909b02df,0x3cc349202b0b1010,0x52e51df32124b33b,0x522df3016010ab52,0x36b52af56f5b8f3c,0x2df1bb22df3c2010,0x3322df7c57c3c050,0xb922df26b622df7c,0x31df6b5a8f6b56f6,0x255b02b01af6b3cb,0xf2c31df7c722df3c,0x6bc22df81f7c161d,0x6b0602df56f40103,0x822df422df7c57c2,0x6b56b3c2a22df6b3,0xf7c2455b04bfb1df,0xc1df6bd22df4261d,0xdf6b810902df1620,0x61df56f3e31dff02,0x201031c1df6b15f3,0x6b702df2b232df3c,0xf236b8432dfa02df,0x6fe0f032df6be22d,0xf31df87fe02df6b5,0xd3f3c3af6b3c2323,0x6f40107c332df25f,0x3c2b02df6b802df5,0xbf22df36b8632df1,0xdf6b3c93f132df26,0x3c532df23f43c561,0x7c256f2c1df6b56f,0x2dfa208aec2df012,0x3ea0df0c8f30a083,0x1ea0df0101472df0,0xc2df912905b10b10,0xe2fe1f06105ba217,0xdf015105e1f01050,0x010101ea0df1bea0,0xdf0102c01b010301,0xf171ea0df0101472,0x32dfc32df121680d,0x680dfab32df2107d,0xdf15c1710aa6f212,0x661dff32dfc4fe32,0x0df31305b680df12,0x590df042df05b359,0x0001142df761df03]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[KA,Je,Ji,Jb,Jd,Jc],[KA,Ja,Jb,Jf,Jd,Jc,Jg],[QY,Ja,Jb,Jf,Jd,Jc,Jg],[0x3fff00003fff0000,Je,Ji,Ja,Jb,Jd,Jc],[KB,Je,Ji,Jb,Jd,Jc],[KB,Ja,Jb,Jf,Jd,Jc,Jg],[Qb,Je,Ja,Jb,Jf,Jd,Jc],[QZ,Ji,Ja,Jb,Jd,Jc,Jg],[KC,JG,Je,Ji,Jb,Jd,Jc],[KC,Je,Ji,Jb,Jd,Jc],[KC,Ja,Jb,Jf,Jd,Jc,Jg],[Jq,Jp,Ji,Jb,Jd,Jc],[Jq,Jp,Ja,Jh,Jf,Jd,Jc],[Jq,Jp,Ja,Jh,Jf,Jc],[Jq,Je,J2,Ji,Jb,Jd,Jc],[Jq,Je,Ji,Jh,Jb,Jd,Jc],[Jq,Je,Ji,Jh,Jb,Jc],[Jq,Je,Ji,Jb,Jd,Jc,JE],[Jq,Je,Ji,Jb,Jd,Jc,KW],[Jq,Je,Ja,Jh,Jb,Jf,Jc,Jv],[Jq,Je,Ja,Jb,Jf,Jd,Jc,Jv],[Jq,Ji,Vk,Jb,Jd,Jc],[Jq,Ji,Jb,Jd,Jc,Jg],[Jq,JD,Jb,Jf,Jd,Jc,Jg],[Jq,Ja,Jh,Jb,Jy,Jf,Jc],[Jq,Ja,Jh,Jb,Jf,Jd,Jc,Jg],[Jq,Ja,Jh,Jb,Jf,Jc,Jg],[Jq,Ja,Js,Jb,Jf,Jd,Jc],[Jq,Ja,Jb,Jy,Jf,Jd,Jc],[Jq,Ja,Jb,Jn,Jd,Jc,Jg],[Jq,Ja,Jb,Jf,Jd,JE,Jg],[JY,J5,Je,Ja,Jh,Jf,Jc],[JY,Je,J9,Ja,Jh,Jb,Jc],[JY,Je,J9,Ja,Jb,Jd,Jc],[JY,Je,Ji,Ja,Jh,Jb,Jc],[JY,Je,Ji,Ja,Jb,Jd,Jc],[JY,Ja,Jh,Jb,Jy,Jf,Jc],[JY,Ja,Jh,Jb,Jf,Jc,Jg],[JY,Ja,Jb,Jy,Jf,Jd,Jc],[JY,Ja,Jb,Jf,Jd,Jc,Jg],[Jp,Je,Ji,Ja,Jh,Jd,Jc],[Jp,Je,Ji,Ja,Jh,Jc],[Jp,Je,Ja,Jh,Jf,Jd,Jc,Jv],[Jp,Je,Ja,Jh,Jf,Jc,Jv],[Jp,Ji,Ja,Jb,Jd,Jc,Jg],[Jp,Ja,Jh,Jy,Jf,Jd,Jc],[Jp,Ja,Jh,Jy,Jf,Jc],[Jp,Ja,Jh,Jf,Jd,Jc,Jg],[Jp,Ja,Jh,Jf,Jc,Jg],[Jp,Ja,Js,Jf,Jd,Jc,Jg],[Jp,Ja,Jb,Jn,Jd,Jc],[Jp,Ja,Jb,Jn,Jd,Jc,Jg],[Jp,Ja,Jb,Jf,Jd,Jc,JE],[JG,Je,J9,Ja,Jb,Jd,Jc],[JG,Je,Jx,Ji,Jb,Jd,Jc],[JG,Je,Ji,Ja,Jh,Jb,Jc],[JG,Je,Ja,Jb,Kc,Jd,Jc],[JG,Ji,Ja,Jb,Jd,Jc,Jg],[JG,Ja,Jh,Jb,Jy,Jf,Jc],[JG,Ja,Jh,Jb,Jf,Jc,Jg],[JG,Ja,Jb,Jn,Jd,Jc,Jg],[JG,Ja,Jb,Jf,Jw,Jc,Jg],[Q5,Je,Ja,Jb,Jf,Jd,Jc],[0x5555555544004400,Je,Ji,Ja,Jb,Jd,Jc],[Qw,Je,Ja,Jh,Jb,Jf,Jc],[Qw,Je,Ja,Jb,Jf,Jd,Jc],[Q6,Ja,Jb,Jf,Jd,Jc,Jg],[0xa0a0a0a0f0f0a0a0,Je,Ja,Jb,Jf,Jd,Jc],[J5,Je,Ji,Ja,Jb,Jd,Jc],[J5,Je,Ja,Jh,Jf,Jc],[J5,Ja,Jb,Jf,Jd,Jc,Jg],[0xaaaa0000fafa0000,Je,Ja,Jb,Jf,Jd,Jc],[Je,Q7,Ji,Jb,Jd,Jc],[Je,Qd,Ja,Jh,Jb,Jf,Jc],[Je,Qd,Ja,Jb,Jf,Jd,Jc],[Je,Kn,Ji,Ja,Jb,Jd,Jc],[Je,Kn,Ja,Jh,Jf,Jd,Jc],[Je,Kn,Ja,Jh,Jf,Jc],[Je,Q8,Ja,Jh,Jb,Jf,Jc],[Je,J9,Ja,Jh,Jb,Jd,Jc],[Je,J9,Ja,Jh,Jb,Jc],[Je,J9,Ja,Jb,Jd,Jc],[Je,KP,Ja,Jh,Jb,Jf,Jc],[Je,KP,Ja,Jb,Jf,Jd,Jc],[Je,Qe,Ji,Jb,Jd,Jc],[Je,J2,Ji,Jb,Jd,Jc],[Je,J2,Ja,Jh,Jb,Jf,Jc],[Je,QA,Ji,Ja,Jb,Jd,Jc],[Je,QA,Ji,Ja,Jb,Jc],[Je,0xbbffaaaabbffaaaa,Ji,Ja,Jb,Jd,Jc],[Je,Vb,Ja,Jb,Jf,Jd,Jc],[Je,Vc,Ja,Jb,Jf,Jd,Jc],[Je,Ve,Ji,Ja,Jb,Jd,Jc],[Je,JU,Ji,Jh,Jb,Jd,Jc],[Je,JU,Ji,Jh,Jb,Jc],[Je,JU,Ji,Jb,Jd,Jc],[Je,Jx,Ji,Jb,Jd,Jc,Jg],[Je,Jx,Ji,Jb,Jd,Jc,KW],[Je,Jx,Ja,Jb,Jf,Jw,Jd,Jc],[Je,Jx,Ja,Jb,Jf,Jd,Jc,J8],[Je,Ko,Ja,Jh,Jb,Jd,Jc],[Je,Ko,Ja,Jh,Jb,Jc],[Je,Ko,Ja,Jb,Jd,Jc],[Je,JC,Ja,Jb,Jd,Jc],[Je,JC,Ja,Jb,Jd,Jc,Jg],[Je,Ji,JJ,Jh,Jb,Jc],[Je,Ji,JJ,Jb,Jd,Jc,Jg],[Je,Ji,Ja,Jh,Jb,Jy,Jc],[Je,Ji,Ja,Jh,Jb,Ju,Jc],[Je,Ji,Ja,Jh,Jb,Jd,Jc,Jg],[Je,Ji,Ja,Jh,Jb,Jc,Jg],[Je,Ji,Ja,Jh,Jb,Jc,KW],[Je,Ji,Ja,Jh,Jb,Jc,Jv],[Je,Ji,Ja,Js,Jb,Jd,Jc],[Je,Ji,Ja,0xf0f0f0f0c000c000,Jb,Jd,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 572) (nx := stop_x_6) (decHints stop_P 1335 [0xdf2b372dfbbc03df,0xdf250682dfbb0ea0,0x231bb1bb143f0242,0xf312012132242df9,0x03c1df3c0df23c0d,0x2df272df01303031,0x4826faf8f642df78,0x642df012703df09f,0xdf0417a2df404042,0x9b9c0df842df4742,0x20eb2df1da2dfa10,0x43013e1f01b9ba01,0x942df01882df01b0,0x42942df803df1421,0xa42df32f01d52df0,0x5c1df4e70dfb42df,0x0a42df5ba01405a5,0xdff52df0170df545,0xf5b440dfe3f81462,0x170dfc42df50b42d,0x1041b0fb5054010c,0x072df30850df0154,0xf0652df50172df50,0x2df5352df01ba42d,0xdf01b1e42df51005,0xf62df021f51b5861,0xfb42df252dfb72df,0x42df51bf42df452d,0xf50505014af021fd,0x10bc10501752df60,0xc42df30505101215,0x305051c7fd42df02,0xf09b10101e42df02,0xf4942dfba2df642d,0xc2df752df60fca2d,0xdf101152df010fb6,0x1df452df352dfb32,0xf552df2d7f60f09e,0xdf12146c1df60f32,0xac2df5a0df401680,0x051b23042152df42,0x55af21254252df05,0x2df5b153133f2df0,0x015e7f422df45035,0xd3e2dfb2f037d2df,0xdf2503b12452df07,0x3b8e3f2f7fb2f322,0x0df04552df0260df,0x4252652df0251226,0x2df45c6f2df4a0df,0x05752df3b2504215,0x32a62df94bc62df2,0x34303a62df030c30,0x1b9f82df0290320c,0x3a0230253b62df03,0x62df202023214012,0xdf96d62df235230c,0xf32323624e2df9a2,0xaa2df9125298526a,0xf0a01a04212903df,0x40df01c050a5a42d,0xfdd010b80df5a504,0xdfc52dfb52dfb42d,0xf852df50440df952,0x026c66f64541b80d,0xdfc42df80f01266f,0x2df80f6c980df062,0x80df852df662df56,0xc012df980df20209,0x1642df05980df656,0xa040a2020a0df0a0,0x41c45489ba2c52df,0xdf0c2020550f8fd5,0x2df5abf0c2020b52,0xdf5662df250cfd06,0x12df0ba8148fd8b1,0x2df822df522df452,0x81847c1df6c46c16,0xcc52df0b20200b6c,0x9f6c312df0b20206,0x22df662df2e52df9,0x2df362df0c622df7,0x0b0762df42a80b26,0xa80df262df162df0,0x62df400ba80df042,0xf70df1040762df23,0x40462df5d52df016,0x872df20bb3010432,0x2df201b030202021,0x90df0310230253b6,0xf1a2fb942df2104f,0x3c62df85a212fb2d,0xe2df3d62df3b8352,0xf423208f323122b5,0x0df422b7f2dfe90d,0x4bb542203df312e9,0x2102101962df009f,0x71df32323494b303,0x15213b4b01252921,0x02024b2104b014b0,0xfe92df4b0b62df4b,0x62df4b3d62dfc62d,0xcf83b29412df4b3b,0xa024b2d62df324b2,0x52df251010106326,0x0545ab525ab1405a,0x2dfa020a01602ab4,0x8512df6a6164b8e6,0xe62df6202064b686,0x04b30151052612df,0x069a2df032a0df34,0xa2df271df032a0df,0xf5b38351b52a0dfa,0x535bf62df930842d,0x3072df0905b30901,0xf572f072dfba2df0,0xe1fe2f460df5ec0d,0x2df3e2fca2dfe1f1,0x982df30742df4007,0x72df1b1e1f1b053f,0xe2f850df371df011,0xdfe2f3842df03095,0x0fa0df03010a9172,0x0df030e1fda2df01,0x2101e1f12e2f10fa,0x10203272df090421,0x1010101372df0152,0x03bb10730472df10,0x2df031b310672df3,0x72dfc72df01b07ea,0xb07fa2df18f031b5,0xdf0c2df01a82df01,0x0bb2d1f206021642,0xdf8c1dfd1fc32df2,0x101210b101012772,0xdf24b020772df240,0x0df3106d06d90872,0xdf06d072b2df0319,0x13b2df571df03190,0xdf25c119f05c05c0,0x05c19f201410a152,0xb00fc82dfab2df0a,0x942df01e5f031b01,0x52df02b01010302b,0x21b205250b52df22,0x10152128f0120ca0,0xd1e60df0101c8f10,0x210a020352df1016,0x22dfa507d0101010,0x452df07d0125f5fa,0x2df01c52df00b302,0x5107d720d32df289,0xdda0971df7922df2,0xf131707010101010,0x950dfd42df30732d,0xa2df3162023852df,0x311b303950df3014,0xdf031a71df7950df,0x20201202c60df552,0x0101010c60df0213,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[Je,Ji,Ja,Jb,Jy,Jd,Jc],[Je,Ji,Ja,Jb,J3,Jd,Jc],[Je,Ji,Ja,Jb,Jw,Jd,Jc],[Je,Ji,Ja,Jb,Jd,Jc,VB],[Je,Ji,Ja,Jb,Jd,Jc,J8],[Je,Ji,Ja,Jb,Jd,Jc,0xffffffffc000c000],[Je,Ji,Ja,Jb,Jd,Jc,Jv],[Je,Ji,KD,Jb,Jd,Jc],[Je,Ji,Vo,Jb,Jd,Jc],[Je,Ji,Jb,Qm,Jd,Jc],[Je,Ji,Jb,Jd,Jc,JE],[Je,Ji,Jb,Jd,Jc,VD],[Je,Ja,Vm,Jh,Jb,Jf,Jc],[Je,Ja,JA,Jh,Jb,Jf,Jc],[Je,Ja,JA,Jh,Jb,Jf,Jc,Jg],[Je,Ja,JA,Js,Jb,Jf,Jd,Jc],[Je,Ja,JA,Jb,Jf,Jd,Jc],[Je,Ja,JA,Jb,Jf,Jd,Jc,Jg],[Je,Ja,Jh,Vn,Jb,Jf,Jc],[Je,Ja,Jh,JF,Jf,Jc],[Je,Ja,Jh,Jb,Kq,Jf,Jc],[Je,Ja,Jh,Jb,Jy,Jf,Jc,Jv],[Je,Ja,Jh,Jb,Ju,Jd,Jc],[Je,Ja,Jh,Jb,Ju,Jc],[Je,Ja,Jh,Jb,JV,Jd,Jc],[Je,Ja,Jh,Jb,JV,Jc],[Je,Ja,Jh,Jb,Jn,Jd,Jc],[Je,Ja,Jh,Jb,Jn,Jd,Jc,Jg],[Je,Ja,Jh,Jb,Jn,Jc],[Je,Ja,Jh,Jb,Jn,Jc,Jg],[Je,Ja,Jh,Jb,Jf,Qm,Jc],[Je,Ja,Jh,Jb,Jf,Jw,Jc],[Je,Ja,Jh,Jb,Jf,Jw,Jc,Jg],[Je,Ja,Jh,Jb,Jf,Jd,Jc,JK],[Je,Ja,Jh,Jb,Jf,Jc,KT],[Je,Ja,Jh,Jb,Jf,Jc,JE],[Je,Ja,Jh,Jb,Jf,Jc,KV],[Je,Ja,Jh,Jb,Jf,Jc,J8],[Je,Ja,Jh,Jb,Jf,Jc,KJ],[Je,Ja,Jh,Jb,Jf,Jc,Jv,JK],[Je,Ja,Jh,Jb,Jf,Jc,JK],[Je,Ja,JF,Jb,Jf,Jd,Jg],[Je,Ja,Kp,Jb,Jf,Jd,Jc],[Je,Ja,Kp,Jb,Jf,Jd,Jc,JE],[Je,Ja,Vp,Jb,Jf,Jd,Jc],[Je,Ja,Js,Jb,Jn,Jd,Jc],[Je,Ja,Js,Jb,Jf,Jw,Jd,Jc],[Je,Ja,KF,Jb,Jf,Jd,Jc],[Je,Ja,Jb,Kq,Jf,Jd,Jc],[Je,Ja,Jb,Jy,Jf,Jd,Jc,Jv],[Je,Ja,Jb,Vu,Jf,Jd,Jc],[Je,Ja,Jb,Ju,Jd,Jc],[Je,Ja,Jb,JV,Jd,Jc],[Je,Ja,Jb,Jn,Jw,Jd,Jc],[Je,Ja,Jb,Kc,Jd,Jc],[Je,Ja,Jb,Kc,Jd,Jc,Jg],[Je,Ja,Jb,JS,Jd,Jc],[Je,Ja,Jb,JS,Jd,Jc,Jg],[Je,Ja,Jb,JO,Jd,Jc],[Je,Ja,Jb,JO,Jd,Jc,Jg],[Je,Ja,Jb,Jf,J3,Jd,Jg],[Je,Ja,Jb,Jf,KI,Jd,Jc],[Je,Ja,Jb,Jf,Qn,Jd,Jc],[Je,Ja,Jb,Jf,Qo,Jd,Jc],[Je,Ja,Jb,Jf,JH,Jd,Jc],[Je,Ja,Jb,Jf,JH,Jc],[Je,Ja,Jb,Jf,JH,Jc,Jg],[Je,Ja,Jb,Jf,Vy,Jd,Jc],[Je,Ja,Jb,Jf,Jd,0xffffaaaaafafaaaa,Jc],[Je,Ja,Jb,Jf,Jd,Kt,Jc],[Je,Ja,Jb,Jf,Jd,Jc,KT],[Je,Ja,Jb,Jf,Jd,Jc,Vz],[Je,Ja,Jb,Jf,Jd,Jc,Qp],[Je,Ja,Jb,Jf,Jd,Jc,Qq],[Je,Ja,Jb,Jf,Jd,Jc,KV],[Je,Ja,Jb,Jf,Jd,Jc,0xffffffff8888cccc],[Je,Ja,Jb,Jf,Jd,Jc,VC],[Je,Ja,Jb,Jf,Jd,Jc,Qr],[Je,Ja,Jb,Jf,Jd,Jc,KJ],[Je,Ja,Jb,Jf,Jd,Jc,Jv,JK],[Je,Ja,Jb,Jf,Jd,Jc,JK],[Qe,Ja,Jb,Jf,Jd,Jc,Jg],[J2,Ja,Jb,Jf,Jd,Jc,Jg],[Vd,Ji,Ja,Jb,Jd,Jc,Jg],[JU,Ja,Jh,Jb,Jf,Jc,Jg],[JU,Ja,Jb,Jf,Jd,Jc,Jg],[Vf,Ja,Jb,Jf,Jd,Jc,Jg],[Jx,Ji,Jb,Jd,Jc,Jg],[Jx,JD,Jb,Jf,Jd,Jc,Jg],[Jx,Ja,Jb,Jn,Jd,Jc,Jg],[Jx,Ja,Jb,Jf,Jw,Jd,Jc,Jg],[JC,Ji,Ja,Jb,Jd,Jc,Jg],[JC,JD,Ja,Jb,Jd,Jc,Jg],[JC,Ja,Jb,Jn,Jd,Jc,Jg],[JC,Ja,Jb,Jd,Jc,Jg],[Ji,JJ,Jb,Jd,Jc,Jg],[Ji,Ja,Jh,Jb,Jd,Jc,Jg],[Ji,Ja,Jh,Jb,Jc,Jg],[Ji,Ja,Js,Jb,Jd,Jc,Jg],[Ji,Ja,Jb,Jw,Jd,Jc,Jg],[0xcccc000088880000,Ja,Jb,Jf,Jd,Jc,Jg],[JJ,JD,Jb,Jf,Jd,Jc,Jg],[JJ,Ja,Jh,Jb,Jf,Jc,Jg],[JJ,Ja,Js,Jb,Jf,Jd,Jc,Jg],[JJ,Ja,Jb,Jn,Jd,Jc,Jg],[JD,Ja,Jh,Jb,Jf,Jd,Jc,Jg],[JD,Ja,Jh,Jb,Jf,Jc,Jg],[JD,Ja,Js,Jb,Jf,Jd,Jc],[JD,Ja,Jb,Jn,Jd,Jc,Jg],[0xcccccccc8888cccc,Ja,Jb,Jf,Jd,Jc,Jg],[0xcccccccc8c8c8c8c,Ja,Jb,Jf,Jd,Jc,Jg],[Ja,KD,Jb,Jf,Jd,Jc,Jg],[Ja,Vl,Jb,Jn,Jd,Jc,Jg],[Ja,JA,Jh,Jb,Jf,Jc,Jg],[Ja,JA,Js,Jb,Jf,Jd,Jc,Jg],[Ja,JA,Jb,Jf,Jd,Jc,Jg],[Ja,Jh,Jb,Jy,Jf,Jd,Jc,Jg],[Ja,Jh,Jb,Jy,Jf,Jc,Jg],[Ja,Jh,Jb,Jn,Jd,Jc,Jg],[Ja,Jh,Jb,Jn,Jc,Jg],[Ja,Jh,Jb,Jf,Jw,Jc,Jg],[Ja,Jh,Jb,Jf,Jd,Jc,Jg,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 572) (nx := stop_x_6) (decHints stop_P 1513 [0x5120a652df5c03df,0x0316cb2df1525210,0xd103772df1214165,0x010eb2df10313a33,0x72dffb2df14b0101,0x10101034b3131038,0x0df1202e42df3010,0xdf0303950df10395,0xc1df48c0df0bb0c2,0x582df10101d1f109,0x72df3f1df104c2df,0x60fbc1d52dfbc15a,0x51bc10370df6c2df,0xf60f0ae1df1b72df,0x51072f5d72dfe72d,0xbbd1f21053f082df,0xdfbb1bb1bb1962df,0xf096108d2df10482,0x6510107bf5b1972d,0xc30398fdb3031b35,0x4025e52dfdb26b3c,0x6fdbc71df256b506,0xc406402302092dfe,0xcc303db30313515c,0x06f6b505b15246b3,0x101013021c192df4,0xdfd92df15e71df30,0xf712df104d2df392,0x57d2dff52df0492d,0x51f71df0550df05b,0x7af162062df6b1df,0xf1672df35280f540,0x0dfc82df1fc0dfc8,0x42dfe60df10101e6,0xf10952dfc8f3050f,0xf09d2df892df862d,0xc8f572dfe60df117,0x1131dfe60dffc0df,0x1dfc8f74f4a2df30,0x70df37b60df30118,0xdf0707470df07094,0x2dfb92df0100b162,0x070381df702b478a,0xdfb5f704022b0402,0xf7481dfd22df4192,0x2df02b2992dfac1d,0x707c92df02b00b26,0x62df00b2020281df,0xb092dfa5f703b423,0x6f20581df7c22df3,0x72df0981e2df50cf,0x03132b57bf10101a,0x45a0f12b498f9db3,0x3480f11c992df38f,0x1c09af46b5bbf410,0x55b03052e2df3012,0xdf3e2dfb2f462df0,0x30b2f51b72df0070,0xf380f324e2df380f,0xdfaaf3160df3160d,0xf5e2df34b94b3160,0x2df0903094b313fb,0x62df010baf3031c7,0x164248f6bd82df35,0x62df280f256a92df,0x812df3b41b202ab6,0x03b120216fab26b5,0xf14c671eb14c12ab,0xdf0a2dff92df392d,0x2df0de2df09f0660,0x660df09f051305d7,0xb3205e72dfce2df0,0x8f234b34bee2df34,0x8f2570df762df06e,0xfe8f021192df020e,0x3b24c242cc178fca,0x2cf592dfcc22cfcc,0xdf07b1df513f2df0,0x92df421280f53550,0xc8f101c8f052df1d,0x10701e60df1fc0df,0xdfab50df4744b0df,0xfb50df4992df0192,0x0102b0b50df4191d,0x2c80df00b02b202b,0xf2042105c040ba04,0xdf6515a0f6504176,0x41f72df0904b75a2,0x1df03082df103df1,0xf041313db353132f,0xdf03d303df01182d,0x3d382df010423282,0xca9bb482df1545b0,0x1010582df1064261,0x2df930235b0603df,0xdf703df09f09bb68,0x0143134782df0660,0xf3210882df803df1,0x9160df380f32903d,0x3be92df322cf4b0a,0x1df343982df14b23,0x2df3a82df0309429,0xab32513ab6a2dfe8,0x1305404ab03b1202,0x2df3b2fc560df010,0x4ca2df1ed34035ba,0x413750df4391df13,0x1010b10542df2016,0x42df3b042df96310,0xdf30303ea2df07d3,0x142df915b35f0491,0x0101fa2df0442df2,0xb2cc1dfcc0df2831,0xf242df21fa2df010,0xdf010b9c5c2df2d1,0xfd1f0be32df120b2,0x02060121b2dfdc1d,0x2bf1c0df20b2df04,0x0b2df020c0df2101,0x2df2403bf0c0df12,0x101076f0d1df011b,0x218f1df010101012,0xdf10a20a205ca31f,0x05c8bf05c019ba32,0x19f119fef1dfa05c,0x2dfa05c8bf01d1df,0x2df0b2df5c119f93,0xf5b2df31f5c19f4b,0xdf19f0be1df16b2d,0xf19f42f7b2df2591,0xa2df4b2df10a2d1d,0x2df691dfab2dfecf,0x2df19bf3102b0abb,0xb2df10b1fa2df95b,0xfac5f37b341f17da,0xbf37a58f10b1f22d,0xdf09d2df100c2b24,0xf126b2df010b1ff1,0x7d70bea2df7df32d,0xe22df23a9f72bf0f,0x1206059f0bdaf70b,0xdf102df217b2df20,0x0b313bd2c60dfbb2,0x0df2991dfc60df20,0x3fb1b2dfa105bfc6,0x1df13a3413d7e1df,0x105a5d1df10512a9,0x5ba4b2df01015a5b,0x1ab2df012012310a,0xb2df125b0a68f103,0xa4b2df0a1c91df0b,0x02195b2dfa0202b0,0xf132dfa97f101201,0x02016d1df580dfea,0x8066b2df832df062,0xf580df05b13b0201,0x1df580df032df2b9,0x287b2df06091f2e9,0xff91dfb90df0a020,0x0105caf60df27d1d,0xb2df0a05c028f1df,0x0a19b2df0a5b1218,0xdf420c2df0a20a28,0xf3b10427c0df07c0,0xd1df3b0df3b63b0d,0xdfdb202df37d33b8,0xc6b3036022df91f1,0xa1df3db32941df3c,0x2df25fc2df45fdb0,0x3cc43c0122df6430,0x9d1df0d2df1a1df5,0x222df9db402df313,0xf42a1df3db6b3031,0x2df4a0f2a4f91d2d,0xf0c42583a1df45d1,0xa1dfab212625a12d,0x29b1dfab2650f3b4,0xb09f1df5b2df1010,0xfb03df46e2df0122,0x9fecf7b02df0902d,0x0b2b532df41d2dfd,0xb2b055f40b5a1df7,0x2b2ad2df6bf72b73,0x7af1df6b2df02020,0x02df07e2df3b02b2,0x332df2fc2dfc9f7a,0xf0b6a1df7cf1df0b,0x51df363130c33ff3,0xdf3db1f1df4db322,0x51a0fad2df2b47a1,0xb7fe12dfab1bc2df,0xabfd2df8a1df46b3,21780812255]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[Ja,Jh,Jb,Jf,Jc,Jg,JK],[Ja,JF,Jb,Jf,Jd,Jg],[Ja,Js,Jb,Jn,Jd,Jc],[Ja,Js,Jb,Jn,Jd,Jc,Jg],[Ja,Js,Jb,Jf,Jw,Jd,Jc,Jg],[Ja,KF,Jb,Jf,Jd,Jc,Jg],[Ja,KG,Jb,Jf,Jd,Jc,Jg],[Ja,Jb,Jy,Jf,Jd,Jc,Jg],[Ja,Jb,0xff000000aa000000,Jn,Jd,Jc,Jg],[Ja,Jb,Jn,Jw,Jd,Jc,Jg],[Ja,Jb,Kc,Jd,Jc,Jg],[Ja,Jb,JS,Jd,Jc,Jg],[Ja,Jb,JO,Jd,Jc,Jg],[Ja,Jb,Jf,J3,Jd,Jg],[Ja,Jb,Jf,Qo,Jd,Jc,Jg],[Ja,Jb,Jf,JH,Jd,Jc,Jg],[Ja,Jb,Jf,JH,Jc,Jg],[Ja,Jb,Jf,Jd,Kt,Jc],[Ja,Jb,Jf,Jd,Jc,Jg,VE],[Ja,Jb,Jf,Jd,Jc,Jg,JK],[Ja,Jb,Jf,Jd,JE,Jg],[Ja,Jb,Jf,Jd,J8,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 572) (nx := stop_x_6) (decHints stop_P 327 [0xab47dcc2df2c03df,0xfab26b2384fb12df,0x2df3b12652f29a1d,0x1719b1df2ab2ab0e,0xe2df1eb4d2df1eb0,0x1df7b2df02be2dfa,0x04f0be8f2570dfbf,0x0b00b2570df0d2df,0xdf0aa1dfe8fdf1df,0x0b2dd1dfe8f3b570,0xfe8f3b00b211d2df,0xd1dfe8f04f3bba1d,0x2cc0570df2fe2dfe,0x1df86fe2dffaf451,0xf324b22cfcc3b2fd,0xcc2da1df2cf25d2d,0x2df31c2df3b22cf2,0xf2fc560df010102d,0xf560df2ea1df560d,0xb1dfab2120c20e1d,0x01d2dfa04102b04a,0x0b1dfb50df4ad2df,0xdf44b0df2b4fe2df,0xf04b0df42e1dfb50,0xdf2b0216f1df8b2d,0xb921b1dff90dfbd2,0x0dfa5f1df9b2df02,0x0df0bc80df40b2c8,0xd2df05c043e1dfc8,0x0df0ce1df1ed2dfd,0x07f0f2df22b1dfd7,0xd70df76f5cd70df4,0xdf1cb2df6044e1df,0x4b674f2df6a3f8c2,0x5e1df340414dbacb,0xdf3134342c2df152,0xf3750dfed14644b1,0xdfc70df3d4126e1d,0xd2df309c2df3d3c2,0x1df750df0ee1df42,0x0df5f2dfc70df25b,0xf4c2df1013d01f75,0x2df42303df121e2d,0xf2041ff2df42625c,0x4641003df3b1dc2d,0x8a0dfab1df4ab80f,0xc2df8a0df6c2dfbc,0x2df588f13e2df50a,0xf2dfbc2fcde2dfce,0x28a0df4ed103df56,0xf5e2df4b2fb2df4b,0x03df7f2df4b2ee2d,19298]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 509 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[Jt,Je,Ja,Jb,Jf,Jd,Jc],[Jt,Je,Ja,Jb,Jf,Jd,Jc,Jg],[Jt,Ja,Jb,Jf,Jd,Jc,Jg],[Jk,Jj,Je,Ja,Jb,Jf,Jd,Jc],[Jk,Je,Ja,Jb,Jf,Jd,Jc],[Jk,Je,Ja,Jb,Jf,Jd,Jc,Jg],[Jk,Ja,Jb,Jf,Jd,Jc,Jg],[JW,Jo,Je,Ja,Jb,Jf,Jd,Jc],[JW,JG,Je,Ja,Jb,Jf,Jd,Jc],[JW,Je,Ja,Jb,Jf,Jd,Jc],[JW,Je,Ja,Jb,Jf,Jd,Jc,Jg],[JW,Ja,Jb,Jf,Jd,Jc,Jg],[JX,JI,Ja,Jb,Jf,Jc],[JX,Jx,Ja,Jb,Jf,Jd,Jc],[JX,Ji,Ja,Jb,Jd,Jc],[JX,JJ,Ja,Jb,Jf,Jd,Jc],[JX,Ja,Jh,Jb,Jf,Jd,Jc],[JX,Ja,Jh,Jb,Jf,Jc],[JL,Jj,Je,Ja,Jb,Jf,Jd,Jc],[JL,Je,Ja,Jb,Jf,Jd,Jc],[3422604288,Je,Ji,Ja,Jb,Jd,Jc],[QN,Je,Ja,Jb,Jf,Jd,Jc],[JQ,Jj,Je,Ja,Jb,Jf,Jd],[JQ,JI,Je,Ja,Jb,Jf,Jc],[JQ,JG,Je,Ja,Jb,Jf,Jd,Jc],[JQ,Je,Ji,Jb,Jd,Jc],[JQ,Je,Ja,Jh,Jb,Jf,Jd,Jc],[JQ,Je,Ja,Jh,Jb,Jf,Jc],[Jl,Jj,Je,Ja,Jb,Jf,Jd,Jc],[Jl,Jo,Je,Ja,Jb,Jf,Jd,Jc],[Jl,Je,Ja,Jh,Jb,Jf,Jd,Jc],[Jl,Je,Ja,Jh,Jb,Jf,Jc],[Jl,Je,Ja,Jb,Jf,Jd,Jc],[Jj,Jq,Je,Ja,Jb,Jf,Jd,Jc],[Jj,JG,Je,Ja,Jb,Jf,Jd,Jc],[Jj,Je,Ji,Ja,Jb,Jd,Jc],[Jj,Je,JJ,Ja,Jb,Jf,Jd,Jc],[Jj,Je,Ja,Jh,Jf,Jd,Jc],[Jj,Je,Ja,Jh,Jf,Jc],[Jj,Je,Ja,Jb,Jf,Jd,Jg],[Jj,Ja,Jb,Jf,Jd,Jg],[Jo,Jq,Je,Ja,Jb,Jf,Jd,Jc],[Jo,Jp,Je,Ja,Jb,Jf,Jd,Jc],[Jo,Je,Jx,Ja,Jb,Jf,Jd,Jc],[Jo,Je,Ji,Ja,Jb,Jd,Jc],[Jo,Je,Ja,Jh,Jb,Jf,Jc],[Jo,Je,Ja,Jb,Jf,Jd,Jg],[Jo,Ja,Jb,Jf,Jd,Jg],[JI,Jq,Je,Ja,Jb,Jf,Jc],[JI,Je,Ji,Ja,Jb,Jc],[JI,Je,Ja,Jb,Jf,Jc,Jg],[JI,Ja,Jb,Jf,Jc,Jg],[Kl,Je,Ja,Jh,Jb,Jf,Jd,Jc],[Kl,Je,Ja,Jh,Jb,Jf,Jc],[Kl,Je,Ja,Jb,Jf,Jd,Jc],[Jr,Je,Ja,Jh,Jb,Jd,Jc],[Jr,Je,Ja,Jh,Jb,Jc],[Jr,Je,Ja,Jb,Jd,Jc],[Ki,Je,Ji,Ja,Jb,Jd,Jc],[KO,Je,Ji,Ja,Jb,Jd,Jc],[KA,Je,Ja,Jb,Jf,Jd,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 509) (nx := stop_x_7) (decHints stop_P 1335 [0x01b772df070dc2df,0xb010bce72dfd72df,0x42b872df07219d0f,0xc0f010421bcf72df,0x069c0fb2d045b0fb,0x2df93f76fdb2df06,0xfa6f412b31f8d43c,0xfc4f11f7c2df6c2d,0xf2dfb5d76ffbbc2d,0xd11f030f1add0f76,0x1fe0f76fb0f40f21,0xc6f01060121420f1,0x141fb51df3cf6d2f,0x864d4f62060e51df,0x9ff2f60e4f60ba3f,0xf4cf12f0b0121204,0xc72df4121bd4572d,0xfa51f0b92f40bcd8,0x72692f02f61f0b92,0x203f428420672df4,0x292f40bd6f20b12f,0x13f0bba2dfa1219c,0x4121b6f42c2df15f,0x292fac3f0b85c2df,0x3ff4f71f0bb0f22f,0xb84b3f92f05f81f1,0xfc71df91971df654,0xb2b2132b12314b36,0x34b421386f202df3,0xdf24cbd30210212b,0xbdd372dfe3f2bc62,0xb1d3f2b2c1f190f4,0x472df4721c1f23f2,0x22b32f4290f2b24b,0xa2df218d4c1f2bdd,0xf2bcb2df2626b6fa,0x42fc1f35f1c2df6c,0x2b21e6f2b21cc2df,0xff6f2b225fc1f5cf,0xdf817fbf0b890f35,0x0df100b06191f1b0,0xb9b133f0c2f55f66,0x7bf3f33f370df107,0x2b07b091f152f65f,0xf7810107810f3f10,0x45f71070dffbf065,0x0df07870fbf7050f,0xfbf52f78070df007,0xbbc51df101017cf7,0x062f606169f61cf0,0xdf01b0117f43f85f,0xc2fa1f0c2f0bba72,0xf10107b010101070,0x172f7b0601cf10b1,0xf0101b53f01ffc06,0x03014b10ed103a0d,0x07b9d212df014f13,0x42df1b1f542dfa1f,0x95f107b14f1b01b6,0xfc7b0ed134f24f7b,0x010b52df11b01010,0x42df001f1010124f,0x34f000f707942dff,0x41df0153f7030716,0xcf0af79f610141f9,0x616169fd4f6563f8,0x6772f27fd21df89f,0xc566f56a71df911c,0xdf9715144f35161d,0x1c71b31df3536552,0x2df50910f77f747f,0x031b31b3030f0f31,0xfacf7052df9cfdc6,0x7131dfdc567f652d,0xf57f7dc3c31dfbcf,0x12df54c67f37f710,0xdfccf71031030bd4,0x4f71cdc577f76172,0x607dc154f7dc87f6,0x01cda3f07f004f60,0x01011fa41df10515,0xf74fa5f0dcf11f01,0x59f4b6bd241f01b5,0x10f4c0df10108626,0x0c1f04c0df801010,0x0dfc5f97fc1f210f,0xdf6081b9f10f804c,0xf85f01051fe4f512,0x2df654f27f11cfa1,0x7bc5f10a5f1cf0e3,0xf8b107b18b1af84f,0xcfc9f8bfc7becf1c,0xf102af101010101f,0xf612df680a7f10ec,0x0f710f6143f61ff2,0x0f873d9f874f1861,0x3261df351df7b9f1,0x1f773fa7f10fc9f7,0x2df68b7f78f31df0,0x7673f17f02f49f71,0x51df8b5f73f8610f,0x1df361dfe9f7a9f2,0x3ffcf7e31df73fb4,0xb02060b68d5f99f5,0x8972df6cb64f89f7,0x97f2cb80bdcf083f,0x83f083fcb084f0b6,0xff9fe9f351df0b20,0xfcb2d51df94fa51d,0x87fd21df7b683f62,0xaf1af0b84c2df6cb,0xf0b1d161df83fcb2,0x61df3af361df261d,0xf510125fcb661df5,0x5c7f4c10590f1075,0xc3155afe7f1d7f51,0xdfdc02090f121bd4,0x80df4c1c7f646880,0x80dfd7f4c92f29f8,0x880dff7f08f92f48,0x012029f66af29fdc,0xc7f571df51dc1bb1,0xf1616e71df1271df,0xbb1fd3f101dc171d,0xa50df55af1054f1f,0x71dff71df18f1f7f,0x3f812df54c371df1,0xfdc1dc67011b0102,0xe5f76afdc52c052d,0x1371df2cdc3181df,0x90f2b190f28f4af7,0xf4b7662df1eb64f5,0xb08faebe7f90f190,0xa18f7b5eb271df72,0x1df2beb4f5fe5f2b,0xf1eb87f44f106fb7,0xbe71df2b90f78b2d,0x20f7af17bf71df1e,0x3feb281df181df2b,0x81b481df381df2bb,0x81df8af01baf0e2f,0xf0681df1b018b1b6,0x1b8b18b191f48f38,0xb8af4182b72b8bed,0xf0b1010138f0b180,0x48f0b2b72b09afaa,0xbb08caf0b30f16f1,0xb030300f07991df0,0x31b31b305b300f01,0xf52df07a91df0bb0,0xb1b000f000feaf06,0x0f0768fe31df0305,0x1be91df01382df00,0x98be22df991df010,0x8b0a1df309a1df50,0xdf03a1df2c01a1df,0x06d0745fda1df5a1,0xfaf3702b36d2c06d,0x2c7f31df8b2c747f,0x07f22dfa91df04af,0x91df4a1df076a1df,0xdf7a1df02a1df8bf,0x6d06d06d077cfea1,0xf8b37f8a1df72c70,0xdf08b032df68f099,0x1dfba1df02c07aa1,0xb706d02c8b750ffa,0x010bf010108b02c8,0x2df10b12c0322df1,0xdf1c1df100c1df62,0x8522dfbb3c1df2c1,0xf2501482dfbb01bb,0xdfea0df1b155f078,1817281]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[KB,Je,Ja,Jb,Jf,Jd,Jc],[QZ,Je,Ji,Ja,Jb,Jd,Jc],[KC,JG,Je,Ja,Jb,Jf,Jd,Jc],[KC,Je,Ja,Jb,Jf,Jd,Jc],[Jq,Jp,Ja,Jb,Jf,Jd,Jc],[Jq,Je,J2,Ja,Jb,Jf,Jd,Jc],[Jq,Je,Ji,Jb,Jd,Jc],[Jq,Je,Ja,Jh,Jb,Jf,Jd,Jc],[Jq,Je,Ja,Jh,Jb,Jf,Jc],[Jq,Je,Ja,Jb,Jf,Jd,Jc,JE],[Jq,Ja,Jb,Jf,Jd,Jc,Jg],[JY,JG,Je,Ja,Jb,Jf,Jd,Jc],[JY,Je,Ja,Jh,Jb,Jf,Jd,Jc],[JY,Je,Ja,Jh,Jb,Jf,Jc],[JY,Je,Ja,Jb,Jf,Jd,Jc],[Jp,Je,Ji,Ja,Jb,Jd,Jc],[Jp,Je,Ja,Jh,Jf,Jd,Jc],[Jp,Je,Ja,Jh,Jf,Jc],[Jp,Ja,Jb,Jf,Jd,Jc,Jg],[JG,Je,Jx,Ja,Jb,Jf,Jd,Jc],[JG,Je,Ji,Ja,Jb,Jd,Jc],[JG,Je,Ja,Jh,Jb,Jf,Jc],[JG,Ja,Jb,Jf,Jd,Jc,Jg],[Q6,Je,Ja,Jb,Jf,Jd,Jc],[J5,Je,Ja,Jb,Jf,Jd,Jc],[Je,Q7,Ja,Jb,Jf,Jd,Jc],[Je,Kn,Ja,Jb,Jf,Jd,Jc],[Je,Q8,Ja,Jb,Jf,Jd,Jc],[Je,Qe,Ja,Jb,Jf,Jd,Jc],[Je,J2,Ja,Jb,Jf,Jd,Jc],[Je,Vd,Ji,Ja,Jb,Jd,Jc],[Je,JU,Ja,Jh,Jb,Jf,Jd,Jc],[Je,JU,Ja,Jh,Jb,Jf,Jc],[Je,JU,Ja,Jb,Jf,Jd,Jc],[Je,Jx,Ji,Jb,Jd,Jc],[Je,Jx,Ja,Jb,Jf,Jd,Jc,Jg],[Je,0xcc000000cc000000,Ji,Ja,Jb,Jd,Jc],[Je,Ji,JJ,Jb,Jd,Jc],[Je,Ji,Ja,Vk,Jb,Jd,Jc],[Je,Ji,Ja,Jh,Jb,Jd,Jc],[Je,Ji,Ja,Jh,Jb,Jc],[Je,Ji,Ja,Jb,Jd,Jc,Jg],[Je,Ji,Ja,Jb,Jd,Jc,KW],[Je,JJ,Ja,Jh,Jb,Jf,Jc],[Je,JJ,Ja,Jb,Jf,Jd,Jc,Jg],[Je,0xcccccccc0000cccc,Ja,Jb,Jf,Jd,Jc],[Je,0xcccccccc0c0c0c0c,Ja,Jb,Jf,Jd,Jc],[Je,JD,Ja,Jb,Jf,Jd,Jc],[Je,JD,Ja,Jb,Jf,Jd,Jc,Jg],[Je,Ja,KD,Jb,Jf,Jd,Jc],[Je,Ja,Jh,Jb,Jy,Jf,Jd,Jc],[Je,Ja,Jh,Jb,Jy,Jf,Jc],[Je,Ja,Jh,Jb,Jf,Jd,Jc,Jg],[Je,Ja,Jh,Jb,Jf,Jd,Jc,Jv],[Je,Ja,Jh,Jb,Jf,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 509) (nx := stop_x_7) (decHints stop_P 1260 [0x2df422df010dc2df,0x7f409f2bf3bf0158,0x2df122df01b09b1c,0xdf1d1df01042df22,0x04301b3e1f010490,0x101682df01b2d1df,0xdf0b70df14bf5bf0,0xd1df5d1dfcd01ef1,0x1d7f4f70df7d1df6,0x541041b0fb505010,0x2bf09b1b58d1df01,0xf8d1df1b4bfe12df,0xf9d742df6bf0f12d,0x1b5d1dffd1df9b60,0x00c1df1b00e1df9b,0xa4f9d1df60fcd1df,0xfa5f060f0681df1b,0x0d62df505afe2f60,0x0022df51b0d12df3,0x1b6d1df06e1df505,0x2f9d1df0fb3e1df5,0x574f01b1ed1df50e,0x12df152df0b2f51b,0x1df2e1df06062dfc,0x1ba4f000f4e1df7d,0xb5f0b2fdd1df505b,0x18e1df11f5010501,0x2df083bf48456bf0,0xff82df415bf09be8,0x9bfbbc2df8e1df11,0xdf9b1e1dffb0e1df,0x11f08af14e1df3e1,0x1df9bcd5e1df2dcf,0x6f301214e7f11f7e,0x4b853ff1df022b29,0x3bbf030c4b528430,0xf0a1df90c43898f5,0x1b21b20ee1df8929,0xdf0cf02df9e1df80,0x162df362a12dfae1,0x3fe1dfee1df86f0f,0xdf0c29f3ce1df0c2,0x12098f0ca9f83f91,0x12dfbe1df0c4b012,0xdf81bd782df3120b,0xb2bf098388f0c1f1,0xd1df51f010188f01,0xf1df0b70df6f1df5,0x8f7fa0a0df3f1df2,0x8bf6d1df61f81b81,0x02f1df8b59f1df0c,0xdf8ba050440df29f,0x29f6c8b6c7bf51a1,0xf7d1df02f81b86af,0x40df0af1df0c8f1d,0xf03f1df8b440df04,0x6c2a1df8b6c0440d,0x3bf88b131df5f1df,0x2f81811f1df80b81,0x202092fa6f1df0b9,0xf1dfaf1df9f1df0b,0x8f92fcf1dfdf1dfb,0x2df20bb34b201040,0xbf090201b02021d2,0x31b4bf2d1df01019,0x2df310e02df2088f,0x302df9b19b1d3f14,0x1102df14f9bf1b10,0xdf84b801b01bc5f0,0x23f262df3622cf02,0x2c23502df402df86,0xf833a1df2c3102df,0x1f1dfa8f315bf9b9,0xfc1f4b19b012df28,0x21302df9b22bcc2d,0x2b297fc1f502df2b,0xdf4b08702df602df,0xb14b01ba8f4b1882,0x982df4b1b4b84b04,0x20e02df4b012df81,0x0104b8f02df4b820,0x6160686810212df1,0x12df6a512df61abf,0x0b8f12190f712df6,0x12dfe82df0812df1,0xdf5e12df07f0101d,0x1e1fe2f560df5dc0,0xd12df31bf82dfe1f,0x2df310e1f0d1dfa0,0xf12dfe1f1b175fa8,0x1df5b1022dfe2f1b,0x2df01b750dfe1fa4,0x2dfdc1df01b00b09,0x7313010390df0724,0x22df01b9bb7c1df0,0xb192df091b305b37,0xf6362df8c1df0701,0xf0305b1b822df000,0x9c1df07292dfb41d,0x1922df01b82df01b,0xf09bf1b2bf442df0,0xbd1f33f492dfa22d,0x1dfbb1b922df01b8,0xbba1f0842dfbb0ac,0xdf01c1df1b00bf8b,0x1df1bd1f8bd1fb22,0x13bf09bca2df0817,0xb20bb20c2f210102,0xfc2f0b0fba22df0b,0x02b1012c22df271d,0x01b04bf1b0101b01,0x2c1f3fc92df432df,0x922df1b12c1df1b0,0x01becf01332dfb1f,0xb01010109b1fd1df,0xf30d32df509d1df1,0x02df1b02f1df8b88,0x765fd92df732df01,0x1df0072df352df10,0xb13c1df1b0168f99,0xf1b8b922df722df1,0xdf310124f00f332d,0xb7c9f8b1b754f342,0xf0ca4f00f0371df1,0x3f1df8bce1df532d,0x0752fe92df832df0,0xfa91df452df632df,0x2df00f7932dfbb1d,0x2df71b34f00f8b82,0xdf019bfcf8b57fa3,0x9b0e1dffb9bfb1d1,0x02df9b16f1df9b0b,0x1132df232df01073,0x22dffb26f5c1df10,0xf9dc0ffb7b432dfa,0x7b038f1832df732d,0xb051fa0b32df284f,0x1d3f21f32dfa18f7,0x02df1010cd1df19b,0x32df17b95fb22df9,0xb83a2df010c32df9,0x332df01b01b01b0b,0x2b5bf018a7f0302c,0x010432df10101030,0xf61b060101b0102b,0xf0fb01039f60fb1d,0x39fdb1df2107132d,0x1e1df0fb139f0fb0,0x9fa232dff60df20a,0xdf0a5b0fb39f2013,0xbb1bb1bb442dfca2,0x85571df47c0df010,0x402df5838bf898f3,0xf9a1df1c0c41b2df,0x9f896f696fabe62d,0x96f1c1e52df500cd,0xdfee1df2e1df8ab5,0x2052b2dfee1df8f1,0x020532df0c1b201b,0x52df54a1df0c96f2,0x0c251df896f0cab2,0xab761df5562df2ab,0x2df1b2df83e1df18,0x9f1df80b1f1df3eb,0x01018502df322b0c,0xb101022b07732df1,0x4f757ba1df5a1df0,0x52dfd42dfe42df36,0x2b1dfbd43d82df2e,0xdf782b5b1df6b1df,0xf852df7661f48351,0xd52df2be5f75752d,0xdf80f2b23f2c52df,0xf366f37bf63f3e62,0x7f37faf97130e52d,0x766fb7f363f66f17,0xe1df0c7d83628f75,0xdf80bfe1df2b2df4,0x832df7202060caf1,0xcf7a1df72b7d07d0,0x62df2a42dfb42dfb,0x783b1df4b1dff0f5,0xa52df02f03f0be9f,611039]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[Je,Ja,Jh,Jb,Jf,Jc,Jv],[Je,Ja,JF,Jb,Jf,Jd,Jc],[Je,Ja,Vo,Jb,Jf,Jd,Jc],[Je,Ja,Js,Jb,Jf,Jd,Jc],[Je,Ja,Js,Jb,Jf,Jd,Jc,Jg],[Je,Ja,Jb,Jy,Jf,Jd,Jc],[Je,Ja,Jb,Jn,Jd,Jc],[Je,Ja,Jb,Jn,Jd,Jc,Jg],[Je,Ja,Jb,Jf,J3,Jd,Jc],[Je,Ja,Jb,Jf,Qm,Jd,Jc],[Je,Ja,Jb,Jf,Jw,Jd,Jc],[Je,Ja,Jb,Jf,Jw,Jd,Jc,Jg],[Je,Ja,Jb,Jf,Jd,Jc,JE],[Je,Ja,Jb,Jf,Jd,Jc,J8],[Je,Ja,Jb,Jf,Jd,Jc,VD],[Je,Ja,Jb,Jf,Jd,Jc,Jv],[Jx,Ja,Jb,Jf,Jd,Jc,Jg],[Ji,Ja,Jb,Jd,Jc,Jg],[JJ,Ja,Jb,Jf,Jd,Jc,Jg],[JD,Ja,Jb,Jf,Jd,Jc,Jg],[Ja,Jh,Jb,Jf,Jd,Jc,Jg],[Ja,Jh,Jb,Jf,Jc,Jg],[Ja,Js,Jb,Jf,Jd,Jc,Jg],[Ja,Jb,Jn,Jd,Jc,Jg],[Ja,Jb,Jf,Jw,Jd,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 509) (nx := stop_x_7) (decHints stop_P 706 [0xdfdd1df380fdc2df,0x75f1df63f380f252,0xdf3562df462df80f,0xb303a32df763fa02,0xf8a1df766f1b3031,0x67f766fd5f763f67,0x662df1dc10f62df1,0xf1dc3a0df178b2df,0x01c2f542df10052d,0x2f80b8d2f5e1df81,0xc0b32df0b120120d,0xfc42df12f0bd2f2c,0xd2f80b1df2ccd42d,0xdf3b0b6d2f2d2f0b,0xe42df0b282cc8bf1,0xf12f3b8f9fd2f821,0x62dff5fd2f0ba62d,0x96f98f6e1df8cc2b,0xf0c120120eb2df0c,0x2ab00c8a0205d32d,0xf0cab861df5d82df,0x07b9b7bcf1df9b96,0x7b5c2b291df132df,0x9af2b952df752df0,0x9b7b58f2b094f7b0,0xf1df20b7e1df9b5c,0x07602df9b2b9b7bd,0x5c07ba391df232df,0xf4a52df852df05c0,0xa62df2a51df7b0aa,0x4b71df7b40bd6f40,0x6502b32f22b272df,0x972df610f60182df,0x761031e32df4c2df,0x8108c2df282df106,0xf191df10642df101,0x6f186f36f86fb52d,0xdf2b3dbc22df36f8,0xb13d2b3d03103f32,0xbf81df4dbd42df32,0xfdd2b36fc52df2bd,0x42b136f4db86fa36,0xf0e42dfa86f702df,0x2dfd51df36f4d52d,0x6f22b272df4db4b6,0x15dd42b06f36f2b8,0x2df11fbc1ef1dfbc,0xdf742dfbc370dfbc,0xf0baf1062df50370,0x7f50762df862df11,0x5f51b72df51bc5b0,0xfbfcc2dfc1f4b017,0x2df4b3160dfd22df,0x1f262df4b14b0314,0x04b2b4b0962df4bc,0x0df802dfbb0c2f21,0xb10b0dfbb842df0b,0xd1df180f01082dfb,0x82df80f766f763fe,0x763fb02df3d82dfc,0xf763f103103342df,0xdf00b1677f763f66,0x92df2c2f78f21292,0xb0bcc1df9c9c2df3,0xb592dffb492df0bf,0xdfe71dfc2f692df0,0xdf1092df0b012792,0xb6c1dfecb92df892,0xdfb7bc92df492dff,0xb48f1e92dfd92df5,0xc3f0bf92df1af7b0,0xe6f10a2dff71df7b,0xd1a2df16292df19b,0x3a2df2a2dfc92df8,0x2df2b5ba4a2df2af,0x606392df0fb2d05a,0x992dff60dfab1df2,0x1bf211a2df0b92df,0xf2a2df592dffb39f,0x6a2dff60df2dfb39,0x1df39f016f17a2df,0xf60df22f8a2df216,0x0121a7af39f9a2df,0x0b1e91df31292df9,0xf17d3a2df2bd92df,0xdfda1df0bd0f6a2d,0x2df387fb31df7fa1,0xfb6fac2df6b2df0b,0xdf70b2b9b1df7b1d,0x2b73b2df71f0b261,0x5cf5b2df2b181df7,0x2df0beaf7d192df8,0xf72bad7d7a2df7e9,0xdfea2dfc31dfea1d,0xdf70b8b1dff1f7b2,0xf284b2dff4f0b361,0xdf0b1c91df21392d,0xf2d2f2cc4a2dff92,0xa2df0b13f40f8a2d,0x0b1b1df2cc0b2dff,0xdf13f0b3afd2f0b8,0x281dfd2f9b2dfab2,0x0b692df8cc2bb2df,0x91dfb92dfa92df5c,0xb5c2b5a2df591df4,0xda2dfe0f5c9a2df7,0xb2df3b2df691df0b,0xf561df7b0bcaf2b4,0x5f81f0b9b2dfab2d,0x1df7bdaf2bfb2df0,0xdf9bf6f2b0c2df38,0xdf90a2df2b3db792,0x3d2bfb581df311a2,0x1df4db0b2df32ba1,0xdf36f5b2df2bdb09,0x2df2bdb4bb2df661,0x1df36f2b86f35f0c,579608718152]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 141 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[JX,Ja,Jb,Jf,Jd,Jc],[JQ,Je,Ja,Jb,Jf,Jd,Jc],[Jj,Je,Ja,Jb,Jf,Jd,Jc],[Jo,Je,Ja,Jb,Jf,Jd,Jc],[JI,Je,Ja,Jb,Jf,Jc],[Jq,Je,Ja,Jb,Jf,Jd,Jc],[Jp,Je,Ja,Jb,Jf,Jd,Jc],[JG,Je,Ja,Jb,Jf,Jd,Jc],[Je,Jx,Ja,Jb,Jf,Jd,Jc],[Je,Ji,Ja,Jb,Jd,Jc],[Je,JJ,Ja,Jb,Jf,Jd,Jc],[Je,Ja,Jh,Jb,Jf,Jd,Jc],[Je,Ja,Jh,Jb,Jf,Jc],[Je,Ja,Jb,Jf,Jd,Jc,Jg],[Ja,Jb,Jf,Jd,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 141) (nx := stop_x_8) (decHints stop_P 516 [0x0df840f7b9bd51df,0x0dffbf93fe0f7b37,0x8adfbfc4fa6f7b37,0x41f0789c24f0807b,0xf11bbd07bc5f0808,0xbb4f7bd4f1b01bc9,0x2fe4f7b1b71ba3f7,0x34f68f1f7b0b6f1f,0x61cf41f31f81db0f,0x610fcd49f7bb31df,0x10f88b51f1cf8ecf,0x02f8bc3f4cf7b61f,0x8bf1f7b1cf10f03f,0x5f190f7b87d6f12f,0xf77f11bbd185d9d9,0x0f1b7ba9f1dccdc6,0xb2c71fdc90f22f19,0x7b1bdcf4f15f81f7,0xc8b2c7b05f2c113f,0x32f23f88b25f1b82,0xa0dfd3f8b3a0dfad,0x891f081b8bb6f1b3,0xf33f1b50f09b27f0,0x1f9c0a7f04f11f79,0x07f9b1b55f9b1b81,0x65f9bb4ff3f9bb4f,0x51f811f025f1b52f,0x1b91f822f1b11f9b,0x5f1d8781b43f88b8,0xf29f017f8bb1f9b5,0x8b92f0b70df0b70d,0xf71f29f92fa1f62f,0x3f75fed4b1b50f7c,0x9f4bc1f9b14f4b84,0x01f9b1b9b75dc0fd,0xf1bc1ffc2c1b872f,0x2c61f8c1f53f2cd4,0x2f1b91f08e31df08,0xb8c2f40fb7f47f07,0x2f59fbb1b44f08b1,0xbc2f41f0251dfbbc,0x2f8bb4f37f8bb4f8,0x4f45f54f9bf4f1bc,0xc1b9b17f8b9bf3fb,0x9f7be0fe9fbcf9bf,0x42f1b131df35f8b8,0x7f37fb4ff0f67f7b,0xbd3f1bacf9cfa3f5,0x813f1b7b02f8b7b8,0xfd5f64f01b050f1b,0x71b2c1b844f1b193,0xccf2c1b57f2cbd1b,0xf0c65f1b8103f5b1,0xb43f69f941dff31d,0xafa5f853f2c862f8,0xe3f1b44f8cf7a6f0,0x00fccf2c9cf8be6f,0xf76cf5cf8be4f1b7,0x8b2ccd3cf351df74,0x52f00f805f2c712f,0x5f8a1f8b85f99f0c,0x00fd21df7c4f94fb,0x2cf2f00f7acf8bdd,0x6f8bb3fdcf7f6f8b,0x1f9b0b07f9bfb9bd,0xbfb847f701f9b2bb,0x87f7bfb2b64fbcf7,0xa5f7b9cecfbc31df,0x7f4cf7b823f2bb5f,0x41df7b1d20f8b9f9,0xbfcf84f81fa41dfb,0xf7bfb0bb7f85d2d2,0xfbf9f7bfb2bd5fe9,0xb32f2b94f0af7b8d,0x30f0ba51dfc3f7b0,0xbc51df15fb51df7b,10211570]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 15 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Je,Ja,Jb,Jf,Jd,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 15) (nx := stop_x_9) (decHints stop_P 39 [0xf8b9b20fb4f9b93f,0xe0f40f9b9d2c9b30,0xa0dfb4f8bc0f7b9c,0xcb4f7bb4f2c2d5d7,0xb1d2cadd0f7a0dfe,0xb0f2c7b2c8d8b7b8]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18226291993552672848
def wit : Circuit := ⟨[⟨.or, [0,2]⟩,⟨.or, [0,5]⟩,⟨.and, [1,3]⟩,⟨.not, [7]⟩,⟨.or, [8,9]⟩,⟨.and, [2,4]⟩,⟨.or, [10,11]⟩,⟨.and, [1,9]⟩,⟨.not, [11]⟩,⟨.or, [13,14]⟩,⟨.and, [15,6]⟩,⟨.or, [16,5]⟩,⟨.and, [12,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 5) (p2 := 15) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133856__k13

theorem PEqualNP.Outside.V_meta_133856__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226291993552672848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226291993552672848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133856__k13.upper, PEqualNP.Outside.V_meta_133856__k13.lower⟩
