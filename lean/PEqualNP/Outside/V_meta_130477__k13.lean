import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130477__k13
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
def Ja : Nat := 0xff00ff00ff00ff00
def Jb : Nat := 0xffff0000ffff0000
def Jc : Nat := 0xcccccccccccccccc
def Jd : Nat := 0xaaaaaaaaaaaaaaaa
def Je : Nat := 0xf0f0f0f0f0f0f0f0
def Jf : Nat := 0xffffffff00000000
def Jg : Nat := 0xffff000000000000
def Jh : Nat := 0xaa00aa00aa00aa00
def Ji : Nat := 4294901760
def Jj : Nat := 0xaaaa0000aaaa0000
def Jk : Nat := 0xc0c0c0c0c0c0c0c0
def Jl : Nat := 0xff000000ff000000
def Jm : Nat := 0x0c0c0c0c0c0c0c0c
def Jn : Nat := 0x00aa00aa00aa00aa
def Jo : Nat := 0xff00ff0000000000
def Jp : Nat := 0xaa00aa00aaaaaaaa
def Jq : Nat := 2863311530
def Jr : Nat := 0x00ff00ff00000000
def Js : Nat := 4278255360
def Jt : Nat := 0x5500ff005500ff00
def Ju : Nat := 0x00ff000000ff0000
def Jv : Nat := 0xaa000000aa000000
def Jw : Nat := 0x00ff0000ffff0000
def Jx : Nat := 0xffffffffff00ff00
def Jy : Nat := 0x0000ff00ff00ff00
def Jz : Nat := 0x8888888888888888
def JA : Nat := 0xffffff00ff00ff00
def JB : Nat := 0x0000aaaaaaaaaaaa
def JC : Nat := 0x2a2a2a2a2a2a2a2a
def JD : Nat := 0x00aaaaaa00aaaaaa
def JE : Nat := 0xff00ff000000ff00
def JF : Nat := 0x0a0a0a0a0a0a0a0a
def JG : Nat := 0x0000cccc0000cccc
def JH : Nat := 0xa0a0a0a0a0a0a0a0
def JI : Nat := 0xffff0000ff000000
def JJ : Nat := 0xcccc0000cccc0000
def JK : Nat := 4278190080
def JL : Nat := 2863267840
def JM : Nat := 0x2222222222222222
def JN : Nat := 0xff00ff005500ff00
def JO : Nat := 0xff00ff0055005500
def JP : Nat := 0xffffffffff000000
def JQ : Nat := 0xff003300ff003300
def JR : Nat := 0xaaaaaaaa00000000
def JS : Nat := 0xcc00cc00cc00cc00
def JT : Nat := 0xffff000000ff0000
def JU : Nat := 0xff000000ffff0000
def JV : Nat := 0xff00ff00ffffff00
def JW : Nat := 0xaa00aa00aaaaaa00
def JX : Nat := 0xff550000ff550000
def JY : Nat := 0x0000ff000000ff00
def JZ : Nat := 0xffff000055550000
def J0 : Nat := 0x00ff0000aaff0000
def J1 : Nat := 0xffaaff00ffaaff00
def J2 : Nat := 0x00aa00aaaaaaaaaa
def J3 : Nat := 0x00ffffff00000000
def J4 : Nat := 0x0f0f00000f0f0000
def J5 : Nat := 0xc0c0ccccc0c0cccc
def J6 : Nat := 0xfffff0f0fffff0f0
def J7 : Nat := 0xff00ff00ffaaffaa
def J8 : Nat := 0xaaaa2222aaaa2222
def J9 : Nat := 0xff00000000000000
def Ka : Nat := 0x00aa000000aa0000
def Kb : Nat := 0xffffff005500ff00
def Kc : Nat := 0xff00f000ff00f000
def Kd : Nat := 0xffffc0c0c0c0c0c0
def Ke : Nat := 0x0000aaaa0000aaaa
def Kf : Nat := 0xaa00aaaaaa00aaaa
def Kg : Nat := 0xaaaaaaaa0000aaaa
def Kh : Nat := 0x0000cccccccccccc
def Ki : Nat := 0x00ff00ffff00ff00
def Kj : Nat := 0x0f000f000f000f00
def Kk : Nat := 0xffffffffaaaa0000
def Kl : Nat := 0xffffffff5500ff00
def Km : Nat := 0x2a2a22222a2a2222
def Kn : Nat := 0xaa000000aaaa0000
def Ko : Nat := 0xff00550055005500
def Kp : Nat := 0x0000aa00aa00aa00
def Kq : Nat := 0xff00ff00ffaaff00
def Kr : Nat := 0xffffff00ffffff00
def Ks : Nat := 4294963440
def Kt : Nat := 0x0000f0f0f0f0f0f0
def Ku : Nat := 0x00aa0000aaaa0000
def Kv : Nat := 0x22aa22aa22aa22aa
def Kw : Nat := 0xaa002200aa002200
def Kx : Nat := 0xffff222222222222
def Ky : Nat := 0xfffff0f0f0f0f0f0
def Kz : Nat := 0xffffffff0000cccc
def KA : Nat := 3435973836
def KB : Nat := 0x00ffffffff000000
def KC : Nat := 0x0808080808080808
def KD : Nat := 0x5500dd005500dd00
def KE : Nat := 0xaaaa000000000000
def KF : Nat := 0xc0ffc0ffc0c0c0c0
def KG : Nat := 0xff000000ffaa0000
def KH : Nat := 0x00002a2a2a2a2a2a
def KI : Nat := 0x8800880088888888
def KJ : Nat := 0xaaaa00aaaaaa00aa
def KK : Nat := 0xaaaaa0a0aaaaa0a0
def KL : Nat := 0xaaaaaa00aaaaaa00
def KM : Nat := 0xaaff00ff00000000
def KN : Nat := 0xff005500ff005500
def KO : Nat := 0xffff00aa00aa00aa
def KP : Nat := 0xffffffff0000aaaa
def KQ : Nat := 0xffffffff00aa00aa
def KR : Nat := 2852170240
def KS : Nat := 0x0000aaaa00aaaaaa
def KT : Nat := 0x00aa88aa00aa88aa
def KU : Nat := 0xaaaaaa00aa00aa00
def KV : Nat := 0xff00000055000000
def KW : Nat := 0xffffaa00aa00aa00
def KX : Nat := 0xffffffff0000ff00
def KY : Nat := 16711680
def KZ : Nat := 0x00aa00aaaaaa00aa
def K0 : Nat := 0x00cc00cc00cc00cc
def K1 : Nat := 0x00ff0000ff000000
def K2 : Nat := 0x00ffccff0000cccc
def K3 : Nat := 0xaa00aa0000000000
def K4 : Nat := 0xaa00aa000000aa00
def K5 : Nat := 0xaaaa00aa00aa00aa
def K6 : Nat := 0xaaaaaaaa00aaaaaa
def K7 : Nat := 0xff55ff5500000000
def K8 : Nat := 0xffffcccccccccccc
def K9 : Nat := 0xffffffff00ff0000
def Qa : Nat := 0x00000a0a0a0a0a0a
def Qb : Nat := 0x0000ffff00000000
def Qc : Nat := 0x00aaccee00aaccee
def Qd : Nat := 0x00ffff0000ffff00
def Qe : Nat := 0x0f0f0f000f0f0f00
def Qf : Nat := 0x2a002a002a2a2a2a
def Qg : Nat := 0x55ff000055ff0000
def Qh : Nat := 0xaaaa0000aa000000
def Qi : Nat := 0xaaaa222222222222
def Qj : Nat := 0xccc0ccc0ccc0ccc0
def Qk : Nat := 0xcccccc00cccccc00
def Ql : Nat := 0xfff0fff0fff0fff0
def Qm : Nat := 0xffff3333ff003300
def Qn : Nat := 0x0000222222222222
def Qo : Nat := 0x0000ff00aa00ff00
def Qp : Nat := 0x4c4c4c4c4c4c4c4c
def Qq : Nat := 0x5050505050505050
def Qr : Nat := 0x55005f0055005f00
def Qs : Nat := 0x8800880088008800
def Qt : Nat := 0xaa00a000aa00a000
def Qu : Nat := 0xaaaaaaaa00aa00aa
def Qv : Nat := 0xaaaaaaaaaa00aa00
def Qw : Nat := 0xc4c4c4c4c4c4c4c4
def Qx : Nat := 0xff000000ffaaaaaa
def Qy : Nat := 0xff00ff00ff000000
def Qz : Nat := 2852126720
def QA : Nat := 0x0000888888888888
def QB : Nat := 0x00aa00aa00aaaaaa
def QC : Nat := 0x00aa00aaffff00aa
def QD : Nat := 0x00aa0aaa00aa0aaa
def QE : Nat := 0x00ff0000aaffaaaa
def QF : Nat := 0x0a000a000a0a0a0a
def QG : Nat := 0x0f000f000f0f0f00
def QH : Nat := 0x22ff22ff22222222
def QI : Nat := 0x2a2a00002a2a0000
def QJ : Nat := 0x5555ffff00000000
def QK : Nat := 0x8080808080808080
def QL : Nat := 0xaa002200aaaa2222
def QN : Nat := 0xaa00aa00aa000000
def QO : Nat := 0xd500dd00d500dd00
def QP : Nat := 0xff00000000ff0000
def QQ : Nat := 0xff00ff0033003300
def QR : Nat := 0xff00ff00aa000000
def QS : Nat := 0xff00ff00f000f000
def QT : Nat := 0xff00ffff00000000
def QU : Nat := 0xff55000055550000
def QV : Nat := 0xffff0000aa000000
def QW : Nat := 0xffff2a2a2a2a2a2a
def QX : Nat := 0xffffc0c0d5d5c0c0
def QY : Nat := 0xfffff0f0f5f5f0f0
def QZ : Nat := 0xfffff2f2f2f2f2f2
def Q0 : Nat := 0xffffffff00aaaaaa
def Q1 : Nat := 0xffffffff0a0a0a0a
def Q2 : Nat := 0xffffffffaa000000
def Q3 : Nat := 0xfffffffff0f0f0f0
def Q4 : Nat := 0xffffffffffff0000
def Q5 : Nat := 11184810
def Q6 : Nat := 4278203136
def Q7 : Nat := 4294967040
def Q8 : Nat := 730155581610
def Q9 : Nat := 0x0000a0a0a0a0a0a0
def Va : Nat := 0x0000aa000000aa00
def Vb : Nat := 0x0000cccc8888cccc
def Vc : Nat := 0x00aa00aa0aaa0aaa
def Vd : Nat := 0x00aa00aa88aa88aa
def Ve : Nat := 0x00aaaaaaaaaaaaaa
def Vf : Nat := 0x00ff00ffff000000
def Vg : Nat := 0x00ffccff00000000
def Vh : Nat := 0x00ffffff0000ff00
def Vi : Nat := 0x0f0f0f0f00000000
def Vj : Nat := 0x3300330033333300
def Vk : Nat := 0x5500550055005500
def Vl : Nat := 0x5500550055555500
def Vm : Nat := 0x55005500ff00ff00
def Vn : Nat := 0x5500ff00ff00ff00
def Vo : Nat := 0x5555000055550000
def Vp : Nat := 0x55550000ffff0000
def Vq : Nat := 0x55ff0000ffff0000
def Vr : Nat := 0xa0aaa0aaa0aaa0aa
def Vs : Nat := 0xa0ffa0ffa0a0a0a0
def Vt : Nat := 0xaa000000aaaaaaaa
def Vu : Nat := 0xaaaa808080808080
def Vv : Nat := 0xcc00cc00cccccc00
def Vw : Nat := 0xcc44cc44cc44cc44
def Vx : Nat := 0xcccccccc00000000
def Vy : Nat := 0xf0f00000f0f00000
def Vz : Nat := 0xff00330000000000
def VA : Nat := 0xff00f000fffff0f0
def VB : Nat := 0xff00ff0000ffff00
def VC : Nat := 0xff00ffaaffaaffaa
def VD : Nat := 0xff55f050ff55f050
def VE : Nat := 0xff55ff55ff550000
def VF : Nat := 0xffff00ff00000000
def VG : Nat := 0xffff00ffff000000
def VH : Nat := 0xffff0a0a0a0a0a0a
def VI : Nat := 0xffff333300000000
def VJ : Nat := 0xfffff0f000000000
def VK : Nat := 0xfffff0f0ff00f000
def VL : Nat := 0xffffffffff003300
def VM : Nat := 11141290
def VN : Nat := 1061093376
def VO : Nat := 4278211840
def VP : Nat := 4278251520
def VQ : Nat := 4283760640
def VR : Nat := 0x0000aa00aaaaaaaa
def VS : Nat := 0x0000aaaaaa00aaaa
def VT : Nat := 0x0000dd00dd00dd00
def VU : Nat := 0x0000ffffff00ff00
def VV : Nat := 0x002a002a002a002a
def VW : Nat := 0x004c004c004c004c
def VX : Nat := 0x0088008888888888
def VY : Nat := 0x00aa0000ffff0000
def VZ : Nat := 0x00aa002200aa0022
def V0 : Nat := 0x00aa00aacceeccee
def V1 : Nat := 0x00aaaaaa00000000
def V2 : Nat := 0x00aaffff00000000
def V3 : Nat := 0x00cc00cc88cc88cc
def V4 : Nat := 0x00ff00f0fffff0f0
def V5 : Nat := 0x00ff0fff00000000
def V6 : Nat := 0x00ffaaff00000000
def V7 : Nat := 0x0800080008080808
def V8 : Nat := 0x0a000a000a000a00
def V9 : Nat := 0x0a0aaaaa0a0aaaaa
def Xa : Nat := 0x2200220022222222
def Xb : Nat := 0x22222222aaaaaaaa
def Xc : Nat := 0x222a222a222a222a
def Xd : Nat := 0x22aa22aa00000000
def Xe : Nat := 0x2a002a002a002a00
def Xf : Nat := 0x3030303030303030
def Xg : Nat := 0x3f003f003f2a3f2a
def Xh : Nat := 0x3f003f003f3f3f00
def Xi : Nat := 0x5500dd00dd00dd00
def Xj : Nat := 0x55aaff0055aaff00
def Xk : Nat := 0x55ffffff00000000
def Xl : Nat := 0x8800880088888800
def Xm : Nat := 0xa000a000a0a0a0a0
def Xn : Nat := 0xa0a0a0a0aaaaaaaa
def Xo : Nat := 0xa0f0a0f0a0f0a0f0
def Xp : Nat := 0xaa00000000000000
def Xq : Nat := 0xaa00a000aaaaa0a0
def Xr : Nat := 0xaa00aa0022002200
def Xs : Nat := 0xaa00aa00a000a000
def Xt : Nat := 0xaa22aa22aa22aa22
def Xu : Nat := 0xaaa0aaa0aaa0aaa0
def Xv : Nat := 0xaaaa000000aa0000
def Xw : Nat := 0xaaaa0000aaaaaaaa
def Xx : Nat := 0xaaaa222200000000
def Xy : Nat := 0xaaaaa0a0a0a0a0a0
def Xz : Nat := 0xaaaaaaaa22222222
def XA : Nat := 0xaaaaaaaaaa000000
def XB : Nat := 0xaaaaaaaaaaaa0000
def XC : Nat := 0xaf00af00af00af00
def XD : Nat := 0xd500ff00d500ff00
def XE : Nat := 0xdd55dd5500000000
def XF : Nat := 0xeeeeeeeeeeeeeeee
def XG : Nat := 0xf000f000f0f0f000
def XH : Nat := 0xf0f000f0f0f000f0
def XI : Nat := 0xf0fff0fff0f0f0f0
def XJ : Nat := 0xf500f500f500f500
def XK : Nat := 0xfafafafafafafafa
def XL : Nat := 0xfcfcfcfcfcfcfcfc
def XM : Nat := 0xff003300ffaa3322
def XN : Nat := 0xff00550000000000
def XO : Nat := 0xff00f00000000000
def XP : Nat := 0xff00ff0000000f00
def XQ : Nat := 0xff00ff000000aa00
def XR : Nat := 0xff00ff000000cc00
def XS : Nat := 0xff00ff000a000a00
def XT : Nat := 0xff00ffcc0000cccc
def XU : Nat := 0xff00ffffaa000000
def XV : Nat := 0xff0aff0aff0aff0a
def XW : Nat := 0xff2aff22ff2aff22
def XX : Nat := 0xff55000000000000
def XY : Nat := 0xff55555500000000
def XZ : Nat := 0xff55ff55f050f050
def X0 : Nat := 0xffa0ffa0ffa0ffa0
def X1 : Nat := 0xffaaff00aaaa0000
def X2 : Nat := 0xffd5ffd500000000
def X3 : Nat := 0xffff0000ff550000
def X4 : Nat := 0xffff00aaffff00aa
def X5 : Nat := 0xffff555500000000
def X6 : Nat := 0xffffa0a0a0a0a0a0
def X7 : Nat := 0xffffccccddddcccc
def X8 : Nat := 0xffffff0000000000
def X9 : Nat := 0xffffffff0f000f00
def Ya : Nat := 0xffffffffaa00aa00
def Yb : Nat := 0xffffffffcc00cc00
def Yc : Nat := 0xffffffffff005500
def Yd : Nat := 0xffffffffff00f000
def Ye : Nat := 0xffffffffff550000

def s0_T : Nat := 0xacacacacacacacac
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32,128]
def s0_QM : List Nat := [1,2,16,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[Jd,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x6666666666666666
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[Jd,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x078a078a078a078a
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (3084,3,[0,3],false) := mkSlice (w := 2) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(43690,3,[3,2,1],true),(3084,3,[0,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_s_0,s2_s_1,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,128,256,512,1024]
def s2_QM : List Nat := [1,4,16,32,64,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 2 2 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,1,3,4,5]]
def s2_d_3 : List (List Nat) := [[Jn,Jz,Je,Ja],[Jz,Jd,0xf8f8f8f8f8f8f8f8,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 2 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[Jn,Jd,Jc,Je,Ja],[Jz,Jd,Je,Ja],[Jh,Jd,Jc,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 2) (nx := s2_x_3) (decHints s2_P 6 [1191956]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 3 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[Jd,Jc,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 3) (nx := s2_x_4) (decHints s2_P 7 [1196805]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 1 = s2_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 0x2e2e2e2e2e2e2e2e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[Jd,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 0x024e024e024e024e
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (255,3,[1,0,2],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(255,3,[1,0,2],false),(3855,3,[0,1,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,s4_s_1,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,64,512]
def s4_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4]]
def s4_d_3 : List (List Nat) := [[K0,Jd,Jc,Je],[JF,Jd,Jc,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[Jd,Jc,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 5 [131860]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 1 = s4_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 0x024ea2aa024ea2aa
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,11,15),(3,3,11),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (252641280,3,[0,1,3],false) := mkSlice (w := 16) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (2290649224,3,[4,3,2],true) := mkSlice (w := 3) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (2852170240,3,[4,1,2],true) := mkSlice (w := 9) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_5 : SliceProp true s5_R s5_T (12583104,3,[0,4],false) := mkSlice (w := 6) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(3435973836,6,[0,2,3,4],false),(4294901760,5,[0,1,2,3],false),(252641280,3,[0,1,3],false),(2290649224,3,[4,3,2],true),(2852170240,3,[4,1,2],true),(12583104,3,[0,4],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,s5_s_1,s5_s_2,s5_s_3,s5_s_4,s5_s_5,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(4,[]),(2,[]),(1,[]),(0,[(0,0,1)]),(0,[(0,0,3)]),(0,[]),(3,[]),(0,[(0,0,1),(1,4,2)]),(1,[(2,0,2)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,5,7,9,13,15,17,18,19,22,25],[0,2,4,6,8,10,11,12,14,16,20,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,32,128,512,8192,32768,131072,262144,524288,4194304,33554432]
def s5_QM : List Nat := [1,4,16,64,256,1024,2048,4096,16384,65536,1048576,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 10 10 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4,10,12,14,7,11,13,16,5,6,8,15],[17,18,19,20,9,21,22,23,24]]
def s5_d_4 : List (List Nat) := [[VW,Qp,JH,Jd,Jb],[VW,Qp,Jd,Je,Jb],[V9,Vo,Jc,Je,Ja],[0x4c004c004c004c00,Qp,JH,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 3 [15109]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 4 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[JF,Jj,Jd,Jc,Ja,Jb],[V9,Jd,Jc,Je,Ja,Jb],[Qp,JH,Jd,Ja,Jb],[Qp,Jd,Je,Ja,Jb],[Vo,Jd,Jc,Vy,Je,Ja],[0x5f005f005f005f00,JH,Jd,Jc,Jb],[JH,Jj,Jd,Jc,Ja,Jb],[JH,Jd,Jc,X0,Jb],[0xa0a0f0f0a0a0f0f0,Jd,Jc,Ja,Jb],[Jd,Vw,Je,Ja,Jb],[Jd,Jc,0xf0a0f0a0f0a0f0a0,Ja,Jb],[Jd,Jc,Je,Ja,JX,Jb],[Jd,Jc,Je,Ja,0xffaa0000ffaa0000,Jb],[Jd,Jc,Je,X0,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 4) (nx := s5_x_4) (decHints s5_P 36 [0x6020290425a06207,0x101018203b020201,66050]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 14 = s5_d_5.length := rfl
def s5_d_6 : List (List Nat) := [[Jn,Jd,Jc,Je,Ja,Jb],[Ju,Jd,Jc,Je,Ja,Jb],[JF,Jd,Jc,Ja,Jb],[Qq,Jd,Jc,Je,Ja,Jb],[Vo,Jd,Jc,Je,Ja,Jb],[JH,Jd,Jc,Je,Ja,Jb],[JH,Jd,Jc,Ja,Jb],[Jj,Jd,Jc,Je,Ja,Jb],[Jd,Jc,Vy,Je,Ja,Jb],[Jd,Jc,Je,Ja,0xffaaffaaffaaffaa,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 14) (nx := s5_x_5) (decHints s5_P 107 [0x20101ab217b010db,0x2041019b50402010,0x2037821316b21080,0x1064020102cb02a0,0x1204120b1424b05b,0xb1250b10102021b2,0x0103030730291211,5027989681]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_x_6 := toC16 s5_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_6 : 10 = s5_d_6.length := rfl
def s5_d_7 : List (List Nat) := [[Jd,Jc,Je,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_7 : LevelN true s5_T 7 s5_d_7 := levelStep_fast (nl := 10) (nx := s5_x_6) (decHints s5_P 19 [0x5b57ba600b4b2b8b,0x0000093036b02b73]) s5_cfg s5_l_6 s5_n_6 rfl (by decide +kernel)
def s5_x_7 := toC16 s5_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_7 : 1 = s5_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 8 := lowSearch s5_B s5_l_7 (by decide +kernel)

def s6_T : Nat := 0x7e7e7e7e7e7e7e7e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,64]
def s6_QM : List Nat := [1,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 6 2 4 (ofL [1365]) (ofL [4095]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,3,6,1,2,4,5,7,8,9,10,11,12,13,14,15]]
def s6_d_2 : List (List Nat) := [[Jz,XF,Je],[0x8a8a8a8a8a8a8a8a,Jc,Je],[0x8c8c8c8c8c8c8c8c,Jd,Je],[JH,Jc,XK],[0xa2a2a2a2a2a2a2a2,Jc,Je],[Jd,0xb0b0b0b0b0b0b0b0,Jc],[Jd,Jk,XL],[Jd,Qw,Je],[Jd,Jc,0xd0d0d0d0d0d0d0d0],[Jd,Jc,0xf2f2f2f2f2f2f2f2],[Jd,Jc,0xf4f4f4f4f4f4f4f4],[Jd,0xcececececececece,Je],[Jd,0xdcdcdcdcdcdcdcdc,Je],[0xaeaeaeaeaeaeaeae,Jc,Je],[0xbabababababababa,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_2 : 15 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[JF,Jd,Jc,Je],[Jm,Jd,Jc,Je],[JM,Jd,Jc,Je],[Xf,Jd,Jc,Je],[0x4444444444444444,Jd,Jc,Je],[Qq,Jd,Jc,Je],[Jz,Jd,Jc,Je],[JH,Jd,Jc,Je],[Jd,Jk,Jc,Je],[Jd,Jc,XF,Je],[Jd,Jc,Je,XK],[Jd,Jc,Je,XL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 15) (nx := s6_x_2) (decHints s6_P 19 [0xb6a33b8952b70b4b,553783361]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 12 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[Jd,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 12) (nx := s6_x_3) (decHints s6_P 13 [0x0130b860a754921b]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 1 = s6_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 0x6eea6eea6eea6eea
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (52428,5,[0,2,3],false) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (61440,3,[0,1],false) := mkSlice (w := 12) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(52428,5,[0,2,3],false),(61440,3,[0,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(3,0,2)]),(0,[(0,0,2)]),(0,[(3,0,1)]),(0,[(0,0,1)]),(0,[(3,0,2),(3,3,1)]),(0,[(3,0,1),(3,3,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384]
def s7_QM : List Nat := [1,4,16,256,4096,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 8 8 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,8,11,1,2,3,4,5,9,10,12,6,7,13,14]]
def s7_d_4 : List (List Nat) := [[Qq,JH,Jd,Jc,Ja],[Qq,Jd,XC,Jc,Je],[Vk,Xo,Jd,Jc,Ja],[Vk,Jh,Jd,Jc,Je],[Xo,Jd,Jc,Ja],[Jd,XC,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 4 [1772289]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 6 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[Qq,Jd,Jc,Je,Ja],[Vk,Jd,Jc,Je,Ja],[JH,Jd,Jc,Je,Ja],[Jh,Jd,Jc,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 6) (nx := s7_x_4) (decHints s7_P 30 [0xa9040612b801603b,0x0522050710170422]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 4 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[Jd,Jc,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 4) (nx := s7_x_5) (decHints s7_P 9 [941689146]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 1 = s7_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 0x078aff88078aff88
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (252645135,7,[3,0,1,4],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(252645135,7,[3,0,1,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,7,8,9,10,11,12,13,14,15,17,19,23,24,25,26],[0,1,2,4,5,6,16,18,20,21,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,8388608,16777216,33554432,67108864]
def s8_QM : List Nat := [1,2,4,16,32,64,65536,262144,1048576,2097152,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1]]
def s8_d_7 : List (List Nat) := [[Jd,Jc,Je,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [1]) s8_cfg (LevelN_nil true s8_T 6) rfl rfl (by decide +kernel)
def s8_x_7 := toC16 s8_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_7 : 1 = s8_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 8 := lowSearch s8_B s8_l_7 (by decide +kernel)

def s9_T : Nat := 0x0acaeaca0acaeaca
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13),(4,13,29)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (255,3,[1,0,2],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (3435921408,3,[0,2,3],false) := mkSlice (w := 18) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(255,3,[1,0,2],false),(2694881440,3,[1,3,4],false),(3422604288,3,[0,2,4],false),(3435921408,3,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,s9_s_1,s9_s_2,s9_s_3,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,6,7,9,11,13,14,15,17,19,22,23,25,27],[0,2,4,5,8,10,12,16,18,20,21,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768,131072,524288,4194304,8388608,33554432,134217728]
def s9_QM : List Nat := [1,4,16,32,256,1024,4096,65536,262144,1048576,2097152,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,2,0,3,4,5,8,6,7,9,10,11,12,13,14]]
def s9_d_3 : List (List Nat) := [[Jd,Jk,XH,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 1 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[JY,Jd,Jk,Je,Ja],[0x00f0f0f000f0f0f0,Jd,Jc,Je,Ja],[JC,Jk,Je,Ja,Jb],[JC,Jc,Je,Ja,Jb],[Jd,Jk,Je,Jl,Ja],[Jd,Jc,XH,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 1) (nx := s9_x_3) (decHints s9_P 4 [16453]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 6 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[0x0000f0f00000f0f0,Jd,Jc,Je,Ja],[JY,Jd,Jc,Je,Ja],[0x00f000f000f000f0,Jd,Jc,Je,Jb],[Xf,Jd,Je,Ja,Jb],[Jz,Jd,Jc,Je,Ja,Jb],[Jd,Jk,Jc,Je,Ja,Jb],[Jd,Jk,Je,Ja,Jb],[Jd,Jc,0xf000f000f000f000,Je,Jb],[Jd,Jc,Vy,Je,Ja],[Jd,Jc,Je,Jl,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 6) (nx := s9_x_4) (decHints s9_P 41 [0x212121210419320a,0x2032020146217218,352388624]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 10 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[Jd,Jc,Je,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 10) (nx := s9_x_5) (decHints s9_P 25 [0x0381a9230102163b,0x00052b0431b0710b]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_6 : 1 = s9_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 0x1bfa1bfa1bfa1bfa
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(13107,5,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,8,9,11,12],[0,2,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,64,128,256,512,2048,4096]
def s10_QM : List Nat := [1,4,1024,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1]]
def s10_d_5 : List (List Nat) := [[Jd,Jc,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 1 = s10_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def stop_T : Nat := 0x55ff5d007f2a5d00
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,11,15),(3,0,8),(4,1,17),(5,16,48)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,8,[4,1,5,2,3],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,8,[4,5,2,3,0],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (4294967295,7,[3,4,0,1,2],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (868082074056920076,7,[3,4,0,5],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (9838263505978427528,6,[4,5,2,3],false) := mkSlice (w := 3) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (14757170082422194176,6,[5,2,3,0],false) := mkSlice (w := 18) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (17361376567555522560,6,[5,1,3,0],false) := mkSlice (w := 20) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (12249977906276641280,5,[1,4,2,5],false) := mkSlice (w := 9) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (217017207094444032,5,[0,3,5],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (868068828377776128,5,[0,3,5],false) := mkSlice (w := 18) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3472275313511104512,5,[0,3,5],false) := mkSlice (w := 20) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (50529027,3,[4,3,0],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (808464432,3,[4,3,0],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (2852170240,3,[4,1,2],false) := mkSlice (w := 9) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (3435921408,3,[3,0,2],false) := mkSlice (w := 18) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4042260480,3,[3,0,1],false) := mkSlice (w := 20) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (720586935663331840,3,[1,4,5],false) := mkSlice (w := 9) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (9838113388281462784,3,[3,2,5],true) := mkSlice (w := 19) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (11574251045037015040,3,[3,1,5],true) := mkSlice (w := 21) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (13889101254044418048,3,[5,3,0],false) := mkSlice (w := 22) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (13889313181676863488,3,[4,3,0],false) := mkSlice (w := 38) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (578721382569869312,3,[3,4],false) := mkSlice (w := 35) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,8,[4,1,5,2,3],false),(14757395258967641292,8,[4,5,2,3,0],false),(4294967295,7,[3,4,0,1,2],false),(868082074056920076,7,[3,4,0,5],false),(9838263505978427528,6,[4,5,2,3],false),(14757170082422194176,6,[5,2,3,0],false),(17361376567555522560,6,[5,1,3,0],false),(12249977906276641280,5,[1,4,2,5],false),(217017207094444032,5,[0,3,5],false),(868068828377776128,5,[0,3,5],false),(3472275313511104512,5,[0,3,5],false),(50529027,3,[4,3,0],false),(808464432,3,[4,3,0],false),(2852170240,3,[4,1,2],false),(3435921408,3,[3,0,2],false),(4042260480,3,[3,0,1],false),(720586935663331840,3,[1,4,5],false),(9838113388281462784,3,[3,2,5],true),(11574251045037015040,3,[3,1,5],true),(13889101254044418048,3,[5,3,0],false),(13889313181676863488,3,[4,3,0],false),(578721382569869312,3,[3,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(21,[]),(10,[]),(13,[]),(7,[]),(14,[]),(9,[]),(8,[(0,0,1)]),(12,[]),(17,[]),(2,[]),(8,[(2,0,1)]),(7,[(2,1,3)]),(16,[]),(0,[(0,0,2)]),(10,[(2,0,2)]),(8,[(2,1,2)]),(8,[(1,1,2)]),(4,[]),(2,[(0,0,1)]),(8,[(0,1,2)]),(0,[(0,0,4)]),(4,[(0,0,1)]),(7,[(2,0,2)]),(2,[(0,1,2)]),(15,[]),(4,[(0,0,3)]),(3,[]),(6,[(0,2,3)]),(8,[(2,0,2),(3,3,1)]),(2,[(0,3,4)]),(0,[]),(2,[(2,3,4)]),(6,[(3,2,3)]),(2,[(0,1,2),(3,5,0)]),(8,[(3,1,2)]),(3,[(3,0,3),(3,4,2)]),(3,[(0,0,3)]),(20,[]),(0,[(0,2,4)]),(3,[(3,0,3)]),(0,[(2,0,2)]),(18,[]),(0,[(0,2,4),(3,5,0)]),(8,[(2,0,2),(1,3,1)]),(8,[(3,1,2),(3,3,0)]),(0,[(0,0,4),(0,0,2)]),(19,[]),(2,[(0,2,4)]),(5,[(3,0,2)]),(2,[(2,2,3)]),(0,[(3,0,4)]),(2,[(2,2,4)]),(6,[(3,0,2)]),(2,[(0,2,3)]),(8,[(3,0,1)]),(5,[(3,2,3)]),(2,[(0,3,4),(3,5,2)]),(2,[(0,1,2),(0,3,4)]),(0,[(0,0,2),(1,5,3)]),(0,[(0,0,2),(3,5,1)]),(3,[(3,0,2)]),(5,[(1,0,2)]),(2,[(3,1,2)]),(0,[(2,0,2),(0,0,4)]),(3,[(0,0,2)]),(8,[(2,0,2)]),(6,[(1,0,2)]),(2,[(2,3,4),(0,1,2)]),(8,[(2,0,1),(1,3,2)]),(0,[(2,0,3),(3,5,1)]),(0,[(1,0,3)]),(0,[(3,0,4),(0,2,4)]),(0,[(0,0,2),(3,5,3)]),(11,[]),(0,[(1,0,3),(0,5,4)]),(5,[(0,2,3)]),(8,[]),(0,[(0,0,2),(0,1,3),(1,5,6)]),(0,[(3,0,4),(0,2,4),(3,6,0)]),(0,[(2,0,3)]),(0,[(0,0,2),(3,5,1),(3,3,6)]),(6,[(3,0,3),(3,4,2)]),(0,[(3,3,4)]),(5,[(3,0,3)]),(0,[(3,0,2)]),(3,[(0,1,3),(3,4,0)]),(8,[(0,0,2)]),(8,[(3,0,1),(1,3,2)]),(3,[(0,1,3),(1,4,0)]),(3,[(0,0,3),(3,4,1)]),(6,[(3,0,3),(1,4,2)]),(8,[(1,0,1)]),(0,[(3,0,4),(3,5,2)]),(6,[(3,1,3),(0,2,3)]),(3,[(0,1,3),(3,4,0),(3,5,2)]),(3,[(3,0,3),(3,4,2),(0,5,1)]),(8,[(1,0,2)]),(0,[(1,0,3),(0,5,2)]),(8,[(0,1,2),(1,1,2)]),(3,[(0,1,3),(3,4,2)]),(1,[(0,0,1),(1,5,2),(0,4,6)]),(3,[(0,1,2),(0,1,3),(3,5,0)]),(3,[(0,1,2),(0,1,3),(1,5,0)]),(3,[(0,1,2),(0,1,3),(3,5,2)]),(3,[(3,0,3),(0,1,2)]),(3,[(0,1,2),(0,0,3),(3,5,1)]),(3,[(0,1,2),(0,0,3)]),(5,[(3,0,3),(3,4,2)]),(5,[(3,0,3),(1,4,2)]),(3,[(0,1,2),(0,4,3)]),(3,[(0,1,2),(0,1,3),(2,4,0)]),(3,[(0,1,2),(2,4,0)]),(3,[(0,1,2),(0,1,3),(0,4,0)]),(3,[(0,1,2),(0,4,0)]),(3,[(3,0,2),(0,1,3),(1,4,5)]),(3,[(3,0,2),(0,1,3)]),(3,[(0,0,2),(0,1,3)]),(3,[(0,0,2),(0,1,2),(0,1,3)]),(3,[(3,0,2),(0,0,2)]),(3,[(3,0,3),(3,4,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[8,10,11,12,14,17,19,21,24,25,26,27,28,29,30,40,42,43,44,46,48,49,50,51,52,53,54,55,56,58,60,62],[0,1,2,3,4,5,6,7,9,13,15,16,18,20,22,23,31,32,33,34,35,36,37,38,39,41,45,47,57,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [256,1024,2048,4096,16384,131072,524288,2097152,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,1099511627776,4398046511104,8796093022208,17592186044416,70368744177664,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,512,8192,32768,65536,262144,1048576,4194304,8388608,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,2199023255552,35184372088832,140737488355328,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 120 120 4294967295 32 32 4294967296 (ofL [4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,15]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,2,1,3,4,5,6,9,11,7,8,10,15,14,12,16],[19,24,13,34,18,17,23,22,27,21,37,32,29,31,25,33],[44,28,20,41,35,39,26,86,36,48,40,52,46,61,76,47],[51,49,53,55,66,75,43,54,64,65,83,42,60,38,50,30],[73,56,136,45,125,62,57,135,120,141,157,91,129,134,156,174],[249,278,58,89,121,124,128,133,139,145,149,161,197,244,254,265],[63,67,122,153,215,255,59,127,130,131,132,138,140,142,144,150],[165,196,204,223,228,264,274,431,123,137,143,148,166,168,175,185],[191,192,198,199,202,203,209,214,218,219,251,297,311,401,81,87],[119,151,152,158,164,172,176,177,182,187,205,212,238,245,256,258],[259,271,276,280,316,338,343,385,72,84,154,155,160,162,167,171],[173,178,179,180,183,184,188,193,194,195,201,206,208,210,216,217],[222,231,247,257,263,268,272,277,279,287,291,310,319,337,344,381],[390,398,419,428,429,433,435,465,483,69,70,74,79,85,88,146],[147,159,169,170,189,200,211,230,232,239,242,261,262,275,284,307],[308,312,323,324,331,346,360,384,389,400,404,416,417,422,432,444],[445,451,503,504,515,604,605,710,68,77,126]]
def stop_d_4 : List (List Nat) := [[KH,Jh,Jc,Jb,JA],[Kh,Jh,Jj,Je,Kb],[Kt,Jh,Jj,Jc,Kb],[Jy,Jh,Jc,Jb,QW],[Jw,KD,Jd,Jk,Jf],[Jw,Jd,Jk,Ja,Qm],[JC,Jh,QO,Jb,Jf],[KD,Jp,Jk,Jb,Jf],[K4,Jj,Jc,Je,Kb],[Jh,Jj,Jc,Kd,JA],[Jd,Jc,0xff00c000d5d5c0c0,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 11 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[VN,Jd,Jc,Ja,Kd,JA],[JL,Jt,Jh,Jc,Je,Jg],[Jq,K2,Jd,Jk,Ja,Jb],[Js,K2,Jd,Jk,Ja,Jb],[Js,Jd,Ja,Jb,Kx,QZ],[Ji,Jw,Jt,Jd,Jc,Je],[Ji,0x2a002a002a2a2a00,JW,Jc,Ja,Jb],[Ji,Qf,Jp,Jc,Ja,Jb],[Ji,Jt,JW,Jc,Je,Jb],[Ji,Jt,Jp,Jc,Je,Jb],[KH,JB,Jj,Jc,Ja,Jg],[KH,Jh,Jc,Ja,Jg,Jb],[KH,Jh,Jc,Ja,Jb,Jf],[KH,Jd,Jc,Ja,Jb,JA],[Kp,Jm,Jj,Jc,Ja,Jg],[Kp,Jj,Jk,Jc,Ja,Jg],[KS,Jj,Jc,Je,Ja,Jg],[JB,Jm,Jh,Jc,Jb,JA],[JB,Jm,Jj,Jc,Ja,JA],[JB,Jv,Jj,Jc,Je,JA],[JB,Jv,Jc,Je,Jb,JA],[JB,Jh,Jk,Jc,Jb,JA],[JB,Jj,Jk,Jc,Ja,JA],[JB,Jj,Jc,Je,Jl,JA],[JB,Jj,Jc,Je,Ja,QV],[JB,Jj,Jc,Je,Ja,JI],[JB,Jj,Jc,Je,Ja,Kb],[JG,J0,Jd,Jk,Ja,Jf],[JG,Jw,JC,Jd,Ja,Jf],[JG,Jw,Jd,Jk,Ja,Jx],[JG,Ki,Jd,Jk,Ja,Jb],[JG,Qf,Jp,Ja,Jb,Jf],[JG,JC,Jp,Ja,Jb,Jf],[Kh,Jt,Jh,Jj,Je,Jg],[Kh,Jj,Jd,Je,Ja,Kb],[Kt,Jt,Jh,Jj,Jc,Jg],[Kt,Jj,Jd,Jc,Ja,Kb],[Jy,JD,Jj,Jc,Je,Jg],[Jy,Jm,Jh,Jj,Jc,Jg],[Jy,JC,Jh,Jc,Jg,Jb],[Jy,JC,Jh,Jc,Jb,Jf],[Jy,Jh,Jj,Jk,Jc,Jg],[Jy,Jd,Jc,Ja,Jb,QW],[Jy,Jd,Ja,Jb,Kx,QZ],[Jn,Jd,Jc,Jb,Kd,JA],[KT,Kw,Jk,Ja,Jb,Jf],[KT,Jh,Jk,Ja,Jb,Jf],[JD,Jj,Jc,Je,Jg,JA],[Qc,Jh,Jk,Ja,Jb,Jf],[0x00aaffffff550000,Jd,Jc,Je,Ja,Jb],[J0,Jm,Jd,JJ,Ja,Jf],[J0,Jm,Jd,Jc,Ja,Jg],[J0,Jt,Jd,Jc,Je,Kl],[J0,Jd,Jk,Jc,Ja,Jg],[J0,Jd,J5,Je,Ja,Jf],[J0,Jd,Jc,Je,JN,Jg],[K1,Jm,Jd,Jc,Ja,Jb],[K1,Jd,Jk,Jc,Ja,Jb],[Jw,Jm,Jt,Jd,Jc,Jf],[Jw,Jm,Jd,JJ,Ja,Jx],[Jw,Jm,Jd,Jc,Ja,JI],[Jw,Km,Jd,Je,Ja,Jf],[Jw,Qr,Jd,Jc,Je,Jf],[Jw,KD,Jd,Jc,Je,Jf],[Jw,Jt,Jd,Jk,Jc,Jf],[Jw,Jt,Jd,Jc,Je,Kl],[Jw,J8,Jd,Jk,Ja,Jf],[Jw,Jd,Jk,Jc,Ja,JI],[Jw,Jd,Jk,JQ,Ja,Jf],[Jw,Jd,J5,Je,Ja,Jx],[Jw,Jd,Jc,Je,Ja,Qm],[Jw,Jd,Jc,Je,Ja,VK],[0x00ff0033ff003300,Jd,Jc,Je,Ja,Jb],[0x00ff00f0ff00f000,Jd,Jc,Je,Ja,Jb],[Jr,KD,Jd,Jk,Jb,Jf],[Jr,Jd,Jc,Ja,Jb,QX],[Ki,Jm,Jd,JJ,Ja,Jb],[Ki,Jd,J5,Je,Ja,Jb],[0x00ff0fffff00f000,Jd,Jc,Je,Ja,Jb],[0x00ffaaffff005500,Jd,Jc,Je,Ja,Jb],[K2,JC,Jd,Ja,Jb,Jf],[0x00ffccffff003300,Jd,Jc,Je,Ja,Jb],[J3,Jz,K6,Je,Ja,Jb],[J3,JH,K6,Jc,Ja,Jb],[0x00ffffffaa000000,Jd,Jc,Je,Ja,Jb],[KB,JF,Jd,Jc,Ja,Jb],[KB,Jm,Jd,Jc,Ja,Jb],[KB,JM,Jd,Je,Ja,Jb],[KB,Jz,Jd,Je,Ja,Jb],[KB,JH,Jd,Jc,Ja,Jb],[KB,Jd,Jk,Jc,Ja,Jb],[Jm,Jt,Jp,Jc,Jb,Jf],[Jm,Jh,Jj,Jc,Jg,JA],[Jm,Jj,KU,Jc,Ja,Jg],[Jm,Jj,Jc,Ko,Ja,Jg],[Jm,Jj,Jc,Ja,Jg,KW],[Jm,Jd,Jc,QP,Ja,Jb],[Jm,Jd,Jc,KG,Ja,Jg],[Jm,Jd,Jc,JU,Ja,JT],[Jm,Jd,Jc,JU,Ja,JZ],[Kv,Jd,0xe2eae2eac0c0c0c0,Ja,Jb,Jf],[0x2a0022002a2a2222,Jp,Je,Ja,Jb,Jf],[Qf,KI,Ja,Jb,Jf],[Qf,Jz,Ja,Jb,Jf],[QI,JC,Jh,Jc,Ja,Jg],[Km,JC,Jh,Ja,Jb,Jf],[Km,0x2aff22ff00000000,Jd,Je,Ja,Jb],[Km,Jh,QO,Je,Jb,Jf],[Km,Jh,Je,XW,Jb,Jf],[Km,Jp,Je,Ja,Jb,Jf],[JC,Jz,Ja,X2,Jb],[JC,Kw,Jh,Ja,Jb,Jf],[JC,Jh,Jc,XD,Jb,Jf],[JC,Jh,Jc,Jg,Jb,JA],[JC,Jh,JQ,Ja,Jb,Jf],[JC,KU,Jc,Ja,Jg,Jb],[JC,Jd,QO,Ja,Jb,Jf],[0x2aff22ff2a2a2222,Jd,Je,Ja,Jb,Jf],[Xg,Jd,JS,Jb,Jf],[Qr,Jp,Jc,Je,Jb,Jf],[KD,Jp,Jc,Je,Jb,Jf],[KD,Jd,Jk,Jo,Jb,Jf],[Jt,Jp,Jk,Jc,Jb,Jf],[Jt,Jp,Jc,Je,Jb,Kl],[Jt,Jj,Jc,Je,Ko,Jg],[0x55ffffffaa000000,Jd,Jc,Je,Ja,Jb],[QL,Jp,Jk,Ja,Jb,Jf],[QL,Jd,Jk,Ja,Jb,Jf],[K4,Jj,Jc,Je,JN,Jg],[Jh,Jj,Jk,Jc,Jg,JA],[Jh,Jj,Jc,Je,JN,Jg],[Jh,Jj,Jc,Je,Jg,Kb],[Jh,Jj,Jc,Je,Kb],[Jh,Jj,Jc,Je,Kb,Jf],[Jh,Jj,Jc,Ja,Jg,Kd],[Jh,Jd,Jc,Jb,Kd,JA],[Jh,Jc,Ja,Jg,Jb,QW],[Jh,Jc,Ja,Jb,QX,Jf],[Jp,J8,Jk,Ja,Jb,Jf],[Jp,Jk,JQ,Ja,Jb,Jf],[Jj,0xaaaaaa000000aa00,Jc,Je,Ja,Kb],[Jj,KU,Jk,Jc,Ja,Jg],[Jj,Jd,Jc,Je,JN,Kb],[Jj,Jd,Jc,Ja,Kd,JA],[Jj,Jk,Jc,Ko,Ja,Jg],[Jj,Jk,Jc,Ja,Jg,KW],[Qi,Jd,0xaaff000022ff0000,Je,Ja,Jg],[Qi,Jd,Je,Ja,Jb,0xffffdd00dd00dd00],[J8,Jd,KF,Ja,Jb,Jf],[J8,Jd,0xeaeae2e2c0c0c0c0,Ja,Jb,Jf],[Vu,Jd,Jc,Ja,Jb,JA],[Jd,Jk,Jc,QP,Ja,Jb],[Jd,Jk,Jc,KG,Ja,Jg],[Jd,Jk,Jc,JU,Ja,JT],[Jd,Jk,Jc,JU,Ja,JZ],[Jd,Jk,XM,Ja,Jb,Jf],[Jd,Jk,Jo,Ja,Jb,Qm],[Jd,KF,JQ,Ja,Jb,Jf],[Jd,Jc,Je,Jl,VB,Jb],[Jd,Jc,Je,JU,JN,Jb],[Jd,Jc,Je,JN,Jb,Kb],[Jd,Jc,Je,Ja,0xff55555500aaaaaa,Jb],[Jd,Jc,Ja,Jb,KW,Kd],[Jd,Je,Ja,Jg,0xffff000022ff0000,Kx],[Jd,JQ,Ja,0xffc0f3c0c0c0c0c0,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 11) (nx := stop_x_4) (decHints stop_P 72 [0xfd0f2b015c14be2f,0xf91f90f0d0f4c0d0,0x5bd3fd3f72f72f91,0x0d2fc2f90fa1fa1f,0xf0fcf2065c05c05c,0xdfcf50fd0fa1d050,0xfb1f19c2fa1fc2fb,0xa8b1f72f8c91fa11,0xc2fd3fd0f11f11f6,0x90f906c11fb1fb1f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 165 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[Q5,Jd,Jc,Je,Ja,XY,Jb],[KY,Jd,Jc,Je,Jl,JE,Jb],[16776960,Qd,Jd,Jc,Je,Ja,Jf],[VN,Jd,Jc,Ja,Jg,Kd],[Qz,J3,Jd,Jc,Je,Ja,Jb],[Qz,Xk,Jd,Jc,Je,Ja,Jb],[JL,Ji,Kf,Jc,Je,Ja,Jb],[JL,Qa,Jd,Jc,Ja,Jg],[JL,QA,Jd,Je,Ja,Jg],[JL,Ju,Jt,Jd,Jc,Je,Jf],[JL,Jr,Jt,Jd,Jc,Je,Jb],[JL,Jt,Jh,Jc,Je,Jb,Jf],[JL,Jt,Jd,Jc,Je,Ja,Jg],[JL,Jv,Jd,Jc,Je,Ja,Jg],[JL,Jh,Jj,Jc,Je,Ja,Jg],[JL,Jh,Jc,Je,Ja,Jg],[JL,Jh,Jc,Je,Ja,Jg,Jb],[JL,Jh,Jc,Je,J1,Jb,Jf],[JL,Kf,Jc,Je,Ja,Jb,Jf],[JL,Jd,Jc,Je,Jl,Ja,Jg],[JL,Jd,Jc,Je,Jl,JV,Jb],[JL,Jd,Jc,Je,JU,Ja,Jb],[Jq,Ji,Kf,Jc,Je,Ja,Jb],[Jq,JG,Jr,Jd,Jk,Ja,Jb],[Jq,JG,Jh,Jk,Ja,Jb,Jf],[Jq,Jr,Jm,Jd,JJ,Ja,Jb],[Jq,Jr,Jd,J5,Je,Ja,Jb],[Jq,K2,Jd,Jc,Je,Ja,Jb],[Jq,Jm,Jh,JJ,Ja,Jb,Jf],[Jq,Jm,Jh,Jc,Ja,Jg,Jb],[Jq,Jm,Kf,Jc,Ja,Jb,Jf],[Jq,Jm,Jd,Jc,JU,Ja,Jb],[Jq,Qs,Jh,Jk,Ja,Jb,Jf],[Jq,Jh,Jk,JS,Ja,Jb,Jf],[Jq,Jh,Jk,Jc,Ja,Jg,Jb],[Jq,Jh,J5,Je,Ja,Jb,Jf],[Jq,Kf,Jk,Jc,Ja,Jb,Jf],[Jq,Jd,Jk,Jc,JU,Ja,Jb],[Jq,Jd,Jk,JQ,Ja,Jb,Jf],[Jq,Jd,Jc,Je,VA,Ja,Jb],[2868838400,J0,Jd,Jc,Je,Ja,Jb],[KA,Jn,Jm,Jh,Ja,Jb,Jf],[KA,Jn,Jm,Jd,Ja,K7,Jb],[JK,Qd,Jd,Jc,Je,Ja,Jf],[JK,J3,JF,Jd,Jc,Ja,Jb],[JK,J3,Jm,Jd,Jc,Ja,Jb],[JK,J3,JM,Jd,Je,Ja,Jb],[JK,J3,Jz,Jd,Je,Ja,Jb],[JK,J3,JH,Jd,Jc,Ja,Jb],[JK,J3,Jd,Jk,Jc,Ja,Jb],[JK,Vh,Jd,Jc,Je,Ja,Jb],[JK,KB,Jd,Jc,Je,Ja,Jb],[JK,Jd,Jc,Je,Jl,JV,Jb],[JK,Jd,Jc,Je,Jl,Jb,JA],[JK,Jd,Jc,Je,JU,Ja,Jb],[JK,Jd,Jc,Je,Ja,Jb,VG],[Q6,Vg,Jd,Jc,Je,Ja,Jb],[Q6,Jd,Jk,JQ,Ja,Jb,Jf],[VO,V6,Jd,Jc,Je,Ja,Jb],[VP,V5,Jd,Jc,Je,Ja,Jb],[Js,JG,Jr,Jd,Jk,Ja,Jb],[Js,K1,Jd,Jc,Je,Ja,Jb],[Js,Jr,Jm,Jd,JJ,Ja,Jb],[Js,Jr,Jd,J5,Je,Ja,Jb],[Js,K2,Jd,Jc,Je,Ja,Jb],[Js,Jm,Jd,Jc,JU,Ja,Jb],[Js,Jd,Jk,Jc,JU,Ja,Jb],[Js,Jd,Jk,JQ,Ja,Jb,Jf],[Js,Jd,Jc,Je,VA,Ja,Jb],[Js,Jd,Je,Ja,Jb,Kx],[VQ,V2,Jd,Jc,Je,Ja,Jb],[Ji,Kp,Jd,Jc,Je,Ja,Jb],[Ji,JB,Jh,Jc,Je,Ja,Jb],[Ji,Vb,Jd,Je,Ja,JZ],[Ji,Qo,Jd,Jc,Je,Ja,Jb],[Ji,Jy,Jn,Jd,Jc,Je,Jb],[Ji,Jy,Jh,Jd,Jc,Je,Jb],[Ji,Ku,Jd,Jc,Je,Ja,Jb],[Ji,Jn,Jm,Jh,Jc,Ja,Jb],[Ji,Jn,Jh,Jk,Jc,Ja,Jb],[Ji,KZ,Jh,Jc,Je,Ja,Jb],[Ji,J2,Jh,Jc,Je,Ja,Jb],[Ji,JD,Jv,Jc,Je,Ja,Jb],[Ji,JD,Jh,Jc,Je,Ja,Jb],[Ji,JD,Jd,Jc,Je,Ja,Jg],[Ji,Ju,Jt,Jd,Jc,Je],[Ji,Ju,Jt,Jd,Jc,Je,Jf],[Ji,Ju,Jj,Kg,Jc,Je,Ja],[Ji,Ju,Jj,Jd,Jc,Je,JE],[Ji,Ju,Jd,Jc,Je,Jl,JE],[Ji,Ju,Jd,Jc,Je,JN,Jb],[Ji,J0,Jd,Jc,Je,JN,Jb],[Ji,J0,Jd,Jc,Je,Ja,Jb],[Ji,QE,Jd,Jc,Je,Ja,Jb],[Ji,Jw,Jj,Jd,Jc,Je,Ja],[Ji,Jw,Jd,Jc,Je,Jl,Ja],[Ji,Jr,Jt,Jd,Jc,Je,Jb],[Ji,0x0a000a000a0a0a00,JW,Jc,Ja,Jb],[Ji,QF,Jp,Jc,Ja,Jb],[Ji,JF,JW,Jc,Ja,Jb],[Ji,JF,Jp,Jc,Ja,Jb],[Ji,Jm,JW,Jc,Ja,Jb],[Ji,Jm,Jp,Jc,Ja,Jb],[Ji,0x0f000f000f0a0f00,Jd,Jc,Kq,Jb],[Ji,QG,Vj,Jd,Ja,Jb],[Ji,QG,Vl,Jc,Ja,Jb],[Ji,QG,JW,Jc,Ja,Jb],[Ji,0x2200220022222200,JW,Je,Ja,Jb],[Ji,Xa,Jp,Je,Ja,Jb],[Ji,JM,JW,Je,Ja,Jb],[Ji,JM,Jp,Je,Ja,Jb],[Ji,QH,Jd,Je,Ja,Jb],[Ji,JC,Jh,Jc,Ja,Jb],[Ji,Vj,JW,Je,Ja,Jb],[Ji,Xh,Jd,Jc,Ja,Jb],[Ji,Vl,Vv,Je,Ja,Jb],[Ji,Jt,Jd,Jc,Je,Jo,Jb],[Ji,Jt,Jd,Jc,Je,JE,Jb],[Ji,Jt,Jd,Jc,Je,Ja,Jg],[Ji,Jt,Jd,Jc,Je,JV,Jb],[Ji,0x5f005f005f5f5f00,Jd,Jc,Ja,Jb],[Ji,Xl,JW,Je,Ja,Jb],[Ji,Xl,JW,Je,Ja,Jb,Jf],[Ji,KI,Jp,Je,Ja,Jb],[Ji,Jz,JW,Je,Ja,Jb],[Ji,Jz,Jp,Je,Ja,Jb],[Ji,0xa000a000a0a0a000,JW,Jc,Ja,Jb],[Ji,Xm,Jp,Jc,Ja,Jb],[Ji,JH,JW,Jc,Ja,Jb],[Ji,JH,Jp,Jc,Ja,Jb],[Ji,Vs,Jd,Jc,Ja,Jb],[Ji,Jv,Jd,Jc,Je,Ja,Jg],[Ji,Kn,JW,Jc,Je,Ja,Jb],[Ji,Kn,Jp,Jc,Je,Ja,Jb],[Ji,Kn,Jd,Jc,Je,Ja,Jb],[Ji,Jh,Jj,Jc,Je,Ja,Jg],[Ji,Jh,Jc,Je,Ja,JX,Jb],[Ji,Jh,Jc,Je,Ja,JZ],[Ji,Jh,Jc,Je,Ja,JZ,Jb],[Ji,JW,Jj,Jc,Je,Ja,Jb],[Ji,JW,Jk,Jc,Ja,Jb],[Ji,JW,Vv,Je,Ja,Jb],[Ji,JW,Jc,XG,Ja,Jb],[Ji,JW,Jc,Je,Jl,Ja,Jb],[Ji,JW,Jc,Je,Ja,Jg],[Ji,JW,Jc,Je,Ja,Jb],[Ji,JW,Jc,Je,Kq,Jb],[Ji,Jp,Jj,Jc,Je,Ja,Jb],[Ji,Jp,Jk,Jc,Ja,Jb],[Ji,Jp,Jc,Je,Jl,Ja,Jb],[Ji,K5,Jd,Jc,Je,Ja,Jb],[Ji,Jd,KF,Jc,Ja,Jb],[Ji,Jd,0xcc00cc00cc88cc00,Je,Kq,Jb],[Ji,Jd,Jc,Je,KV,JN,Jb],[Ji,Jd,Jc,Je,KV,Ja,Jb],[Ji,Jd,Jc,Je,Jl,JN,Jb],[Ji,Jd,Jc,Je,Jl,Ja,JT],[Ji,Jd,Jc,Je,Jl,Ja,JZ],[Ji,Jd,Jc,Je,Jl,Ja,JI],[Ji,Jd,Jc,Je,Jl,Kq,Jb],[Ji,Jd,Jc,Je,KG,Ja,Jb],[Ji,Jd,Jc,Je,KG,Kq,Jb],[Ji,Jd,Jc,Je,Qx,Ja,Jb],[Ji,Jd,Jc,Je,Ko,Ja,Jb],[Ji,Jd,Jc,Je,Jo,J1,Jb],[Ji,Jd,Jc,Je,JE,J1,Jb],[Ji,Jd,Jc,Je,Ja,QU,Jb],[Ji,Jd,Jc,Je,Ja,JX,Jg],[Ji,Jd,Jc,Je,Ja,Jb,KO],[Ji,Jd,Jc,Ja,JZ,QY],[Ji,Jd,0xdd00dd00dddddd00,Je,Ja,Jb],[Ks,Jn,Jh,Jc,Je,Ja,Jb],[Ks,0xaa00aa00aaaaaaa0,Jc,Je,Ja,Jb],[Ks,Jp,Jc,Je,Ja,Jb],[Q8,Jm,Jd,Jc,Ja,Jg,Jb],[Q8,Jd,Jk,Jc,Ja,Jg,Jb],[1095216725760,Ki,Jd,Jc,Je,Ja,Jb],[Qa,Qn,Jd,Ja,Jg,Jb],[Qa,Qn,Jd,Ja,Jb,Jf],[Qa,JB,Jj,Jc,Ja,Jg],[Qn,JB,Jj,Je,Ja,Jg],[KH,JB,Jd,Jc,Ja,Jg,Jb],[KH,JB,Jd,Jc,Ja,Jb,Jf],[KH,Jd,Jc,Ja,Jg,Jb],[KH,Jd,Jc,Ja,Jb,Jf],[QA,JB,Jj,Je,Ja,Jg],[Q9,JB,Jj,Jc,Ja,Jg],[Kp,Jm,Jd,Jc,Ja,Jg,Jb],[Kp,Jm,Jd,Jc,Ja,Jb,Jf],[Kp,Jj,Jc,Je,Ja,Jg],[Kp,Jj,Jc,Je,Ja,Jg,Jb],[Kp,Jj,Jc,Je,Ja,Jb,Jf],[Kp,Jd,Jk,Jc,Ja,Jg,Jb],[Kp,Jd,Jk,Jc,Ja,Jb,Jf],[VR,Jt,KM,Jc,Je,Ja,Jb],[VR,Jt,Jc,Je,Ja,Jb,Jf],[KS,Qh,Jc,Je,Ja,Jb,Jf],[KS,Jj,Jc,Je,Ja,JI,Jf],[KS,Jj,Jc,Je,Ja,Jb,Jf],[KS,Jd,Jc,Je,Ja,Jg,Jb],[KS,Jd,Jc,Je,Ja,Jb,X5],[VS,Jj,Jc,Je,Ja,Jb,Jf],[JB,Jm,Jh,Jc,Ja,Jg,Jb],[JB,Jm,Jh,Jc,Ja,Jb,Jf],[JB,Jm,Jj,Jc,Ja,Jg],[JB,Jm,Jd,Jc,Ja,Jb,JA],[JB,Jt,Jj,Jc,Je,Ja,Jg],[JB,Jt,Jc,Je,Ja,Jg,Jb],[JB,Jt,Jc,Je,Ja,Jb,Jf],[JB,Jv,Jj,Jc,Je,Ja,Jg],[JB,Jv,Jc,Je,Ja,Jg,Jb],[JB,Jv,Jc,Je,Ja,Jb,Jf],[JB,Jh,Jk,Jc,Ja,Jg,Jb],[JB,Jh,Jk,Jc,Ja,Jb,Jf],[JB,Jh,Jc,Je,Jb,JA],[JB,Jj,Jk,Jc,Ja,Jg],[JB,Jj,Jc,Je,Jl,Ja,Jg],[JB,Jj,Jc,Je,Ja,Jb,JA],[JB,Jj,Jc,Je,Ja,Jb,Jx],[JB,Jj,Jc,Je,Ja,JA],[JB,Jd,Jk,Jc,Ja,Jb,JA],[JB,Jd,Jc,Je,Jl,Jb,JA],[JB,Jd,Jc,Je,JN,Jg,Jb],[JB,Jd,Jc,Je,Ja,JI,Jb],[JG,Jn,Jh,Jk,Ja,Jb,Jf],[JG,J2,Jd,Jk,Ja,Jb,Jf],[JG,J0,Jd,Jc,Je,Ja,Jf],[JG,Jw,Jd,Jk,Ja,Jf],[JG,Jw,Jd,Jc,Je,Ja,Jx],[JG,Jr,JC,Jd,Ja,Jb,Jf],[JG,Ki,Jd,Jc,Je,Ja,Jb],[JG,JC,Jh,Ja,Jb,Jf],[JG,JC,Jd,Jo,Ja,Jb,Jf],[JG,Jp,Jd,Jk,Ja,Jb,Jf],[JG,Jp,Jk,Ja,Jb,Jf],[JG,Jd,Jk,Jo,Ja,Jb,Jx],[JG,Jd,Jk,JO,Ja,Jb,Jf],[JG,Jd,Jk,Ja,J7,Jb,Jf],[JG,Jd,KF,Ja,Jb,Jf],[Kh,Jt,Jj,Jd,Je,Ja,Jg],[Kh,Jv,Jj,Jd,Je,Ja,Jg],[Kh,Jh,Jj,Je,Ja,Jg],[Kh,Jd,Je,Ja,Jb,KO],[Kh,Jd,Je,Ja,Jb,KQ],[VT,Jd,Je,Ja,Jg,Jb,Kx],[VT,Jd,Je,Ja,Jb,Kx,Jf],[Kt,Jt,Jj,Jd,Jc,Ja,Jg],[Kt,Jv,Jj,Jd,Jc,Ja,Jg],[Kt,Jh,Jj,Jc,Ja,Jg],[Kt,Jd,Jc,Ja,Jb,KO],[JY,J0,Jd,Jc,Je,JO,Jf],[JY,J0,Jd,Jc,Je,Ja,Jf],[Qo,Jm,Jd,Jc,Ja,Jb,Jf],[Qo,Jd,Jk,Jc,Ja,Jb,Jf],[Qo,Jd,Jc,Je,Jl,Jb,Jf],[Jy,Jn,Jm,Jd,Jc,Jg,Jb],[Jy,Jn,Jm,Jd,Jc,Jb,Jf],[Jy,Jn,Jd,Jk,Jc,Jg,Jb],[Jy,Jn,Jd,Jk,Jc,Jb,Jf],[Jy,JD,Jd,Jc,Je,Jg,Jb],[Jy,JD,Jd,Jc,Je,Jb,Jf],[Jy,Jm,Jh,Jd,Jc,Jg,Jb],[Jy,Jm,Jh,Jd,Jc,Jb,Jf],[Jy,Jm,Jj,Jd,Jc,Ja,Jg],[Jy,Jm,Jd,Jc,Ja,Jb,JA],[Jy,Jm,Jd,Jc,Ja,Jb,Jx],[Jy,JC,Jd,Jc,Ja,Jg,Jb],[Jy,JC,Jd,Jc,Ja,Jb,Jf],[Jy,Jv,Jj,Jd,Jc,Je,Jg],[Jy,Jv,Jd,Jc,Je,Jg,Jb],[Jy,Jv,Jd,Jc,Je,Jb,Jf],[Jy,Jh,Jj,Jc,Je,Jg],[Jy,Jh,Jj,Jc,Je,Jg,Jb],[Jy,Jh,Jj,Jc,Je,Jb,Jf],[Jy,Jh,Jd,Jk,Jc,Jg,Jb],[Jy,Jh,Jd,Jk,Jc,Jb,Jf],[Jy,Jj,Jd,Jk,Jc,Ja,Jg],[Jy,Jj,Jd,Jc,Je,Jl,Jg],[Jy,Jd,Jk,Jc,Ja,Jb,JA],[Jy,Jd,Jk,Jc,Ja,Jb,Jx],[Jy,Jd,Jc,Je,Jl,JI,Jb],[Jy,Jd,Jc,Je,Jl,Jb,JA],[Jy,Jd,Jc,Je,Jl,Jb,JP],[Jy,Jd,Jc,Je,Jl,Jb,Jx],[Jy,Jd,Jc,Je,Ja,JI,Jb],[Jy,Jd,Jc,Je,Ja,Jb,JP],[Jy,Jd,Jc,Je,JX,Jg,Jb],[Jy,Jd,Jc,Je,JX,Jb,Jf],[Jy,Jd,Jc,Ja,Jb,VH],[Jy,Jd,Je,Ja,Jb,Kx],[VU,Jd,Jc,Je,Ja,JI,Jb],[0x000f000f0f000f00,Ki,Jd,Jc,Je,Ja,Jb],[VV,JC,Jz,Ja,Jb,Jf],[VX,J2,Jm,Jd,Ja,Jb,Jf],[Ka,Jm,Jj,Jd,Jc,Ja,Jg],[Ka,Jj,Jd,Jk,Jc,Ja,Jg],[Ka,Jd,Jc,Je,JN,Jb,Jf],[Ku,Jm,Jd,Jc,Ja,Jb,Jf],[Ku,Jt,Jd,Jc,Je,Jb,Jf],[Ku,Jh,Jc,Je,Ja,Jb,Jf],[Ku,Jd,Jk,Jc,Ja,Jb,Jf],[Ku,Jd,Jc,Je,JN,Jb,Jf],[Ku,Jd,Jc,Je,J1,Jb,Jf],[VY,Jd,Jc,Je,Ja,JX,Jf],[VZ,J8,Jd,Jk,Ja,Jb,Jf],[0x00aa0022aaaa2222,Jd,Jc,Je,Ja,Jb,Jf],[0x00aa00a0aaaaa0a0,Jd,Jc,Je,Ja,Jb,Jf],[Jn,Qc,Jd,Jk,Ja,Jb,Jf],[Jn,Jm,Jh,JJ,Ja,Jb,Jf],[Jn,Jm,Jh,Jc,Ja,Jg,Jb],[Jn,Jm,Jd,Jc,Jg,Jb,JA],[Jn,Jh,Jk,Jc,Ja,Jg,Jb],[Jn,Jh,J5,Je,Ja,Jb,Jf],[Jn,Jh,Jc,Je,Ja,Jb,Kz],[Jn,Jd,Jk,Jc,Jg,Jb,JA],[Jn,Jd,Jk,JQ,Ja,Jb,Jf],[Jn,Jd,Jc,Ja,Jg,Jb,Kd],[Jn,Jd,Jc,Ja,Jb,Kd,Jf],[QB,QN,Jc,Je,Ja,Jb,Jf],[QB,Jh,Jc,Je,Ja,Jb,Jf],[Vc,Jh,Jc,Je,Ja,Jb,Jf],[Vd,Jh,Jc,Je,Ja,Jb,Jf],[KZ,Jh,Jc,Je,Ja,Jb,Jf],[KZ,Jd,Jc,Je,Ja,Jg,Jb],[J2,Jm,Jh,Jc,Ja,Jb,Jf],[J2,Jm,Jd,JJ,Ja,Jb,Jf],[J2,Jh,Jk,Jc,Ja,Jb,Jf],[J2,Jd,Jk,JS,Ja,Jb,Jf],[J2,Jd,J5,Je,Ja,Jb,Jf],[QD,Qt,Jc,Je,Ja,Jb,Jf],[QD,Jh,Jc,Je,Ja,Jb,Jf],[KT,Kw,Jc,Je,Ja,Jb,Jf],[KT,Jh,Jc,Je,Ja,Jb,Jf],[KT,Jd,Jk,JQ,Ja,Jb,Jf],[KT,Jd,Jk,Ja,Jb,Jf],[V1,Jd,Jc,Je,Ja,Jb,Q0],[JD,Jw,Jd,Jc,Je,Ja,Jf],[JD,Jm,Jv,Jc,Ja,Jb,Jf],[JD,Jm,Jh,Jc,Ja,Jb,Jf],[JD,Jt,Jv,Jc,Je,Jb,Jf],[JD,Jt,Jh,Jc,Je,Jb,Jf],[JD,Jt,Jc,Je,Jl,Jb,Jf],[JD,Jt,Jc,Je,Ja,Jb,Jf],[JD,Jv,Jj,Jc,Je,Ja,Jg],[JD,Jv,Jk,Jc,Ja,Jb,Jf],[JD,Jv,Jc,Je,Ja,Jg,Jb],[JD,Jv,Jc,Je,J1,Jb,Jf],[JD,Vt,Jc,Je,Ja,Jb,Jf],[JD,Jh,Jk,Jc,Ja,Jb,Jf],[JD,Jh,Jc,Je,Ja,Jg,Jb],[JD,Jj,Jc,Je,Jl,Ja,Jg],[JD,Jj,Jc,Je,Ja,Jg],[JD,Jj,Jc,Je,Ja,Jg,Jf],[JD,XA,Jc,Je,Ja,Jb,Jf],[JD,Jd,Jc,Je,Jg,Jb,JA],[Ve,Jv,Jc,Je,Ja,Jb,Jf],[Ve,Jd,Jc,Je,Ja,Jb,JP],[Qc,Jh,Jc,Je,Ja,Jb,Jf],[Qc,Jd,Jk,Ja,Jb,Jf],[V3,Jm,Jd,JO,Ja,Jb,Jf],[0x00cc00cccc00cc00,Ki,Jd,Jc,Je,Ja,Jb],[Ju,Jj,Kg,Jc,Je,Ja,Jf],[Ju,Jj,Jd,Jc,Je,JN,Jf],[Ju,Jd,Jc,Je,Jl,JE,Jf],[Ju,Jd,Jc,Je,JN,Jb,Jf],[J0,Jm,Jd,Jc,Ja,Jb,Jf],[J0,J4,Jd,Jc,Je,Ja,Jf],[J0,Jj,Jd,Jc,Je,JN,Jf],[J0,Jd,Jk,Jc,Ja,Jb,Jf],[J0,Jd,JJ,Jc,Je,Ja,Jf],[J0,Jd,Jc,Je,Jl,Ja,Jf],[J0,Jd,Jc,Je,JN,Jb,Jf],[J0,Jd,Jc,Je,Ja,Jg],[J0,Jd,Jc,Je,Ja,Jg,Jb],[J0,Jd,Jc,Je,Ja,J6,Jf],[QE,Jm,Jd,Jc,Ja,Jb,Jf],[QE,Jd,Jk,Jc,Ja,Jb,Jf],[K1,Jw,Jd,Jc,Je,Ja,Jb],[K1,Ki,Jd,Jc,Je,Ja,Jb],[K1,Jd,Jc,Je,Ja,JI,Jb],[K1,Jd,Jc,Je,Ja,Jb],[Jw,JF,Jd,Jc,Jl,Ja,Jf],[Jw,Jm,Jj,Jd,Jc,Ja,Jf],[Jw,Jm,Jd,JJ,Ja,Jf],[Jw,Jm,Jd,Jc,Jl,Ja,Jf],[Jw,Jm,Jd,Jc,Ja,Jb,Jx],[Jw,J4,Jd,Jc,Je,Ja,Jx],[Jw,JM,Jd,Je,Jl,Ja,Jf],[Jw,JC,Jd,Jc,Ja,Jb,Jf],[Jw,Jt,Jj,Jd,Jc,Je,Jf],[Jw,Jt,Jd,Jc,Je,Ja,Jf],[Jw,Jt,Jd,Jc,Je,Jb,Jf],[Jw,Jt,Jd,Jc,Je,Jf],[Jw,Jz,Jd,Je,Jl,Ja,Jf],[Jw,JH,Jd,Jc,Jl,Ja,Jf],[Jw,Jv,Jd,Jc,Je,Ja,Jf],[Jw,Jh,Jj,Jc,Je,Ja,Jf],[Jw,Jj,Jd,Jk,Jc,Ja,Jf],[Jw,Jj,Jd,Jc,Je,J1,Jf],[Jw,KJ,Jd,Jc,Je,Ja,Jf],[Jw,J8,Jd,Jc,Je,Ja,Jf],[Jw,KK,Jd,Jc,Je,Ja,Jf],[Jw,Jd,Jk,Jc,Jl,Ja,Jf],[Jw,Jd,Jk,Jc,Ja,Jb,Jx],[Jw,Jd,J5,Je,Ja,Jf],[Jw,Jd,JJ,Jc,Je,Ja,Jx],[Jw,Jd,Jc,Je,Jl,Ja,JP],[Jw,Jd,Jc,Je,JQ,Ja,Jf],[Jw,Jd,Jc,Je,KN,Ja,Jf],[Jw,Jd,Jc,Je,Kc,Ja,Jf],[Jw,Jd,Jc,Je,JN,Jb,Jf],[Jw,Jd,Jc,Je,Ja,JX,Jf],[Jw,Jd,Jc,Je,Ja,JI],[Jw,Jd,Jc,Je,Ja,JI,Jb],[Jw,Jd,Jc,Je,Ja,Jb,JP],[Jw,Jd,Jc,Je,Ja,J6,Jx],[Jw,Jd,Jc,Je,J1,Jb,Jf],[0x00ff00f0aaffa0f0,Jd,Jc,Je,Ja,Jb,Jf],[V4,Jd,Jc,Je,Ja,Jb,Jx],[Jr,Jm,Jt,Jd,Jc,Jb,Jf],[Jr,Jm,Jd,Jc,Ja,JT,Jb],[Jr,Jm,Jd,Jc,Ja,JZ,Jb],[Jr,Km,Jd,Je,Ja,Jb,Jf],[Jr,JC,Jz,Ja,Jb,Jf],[Jr,Qr,Jd,Jc,Je,Jb,Jf],[Jr,KD,Jd,Jc,Je,Jb,Jf],[Jr,Jt,Jd,Jk,Jc,Jb,Jf],[Jr,Jt,Jd,Jc,Je,Jb,Kl],[Jr,Jj,Jd,Jc,Je,JN,Jb],[Jr,J8,Jd,Jk,Ja,Jb,Jf],[Jr,Jd,Jk,Jc,Ja,JT,Jb],[Jr,Jd,Jk,Jc,Ja,JZ,Jb],[Jr,Jd,Jk,JQ,Ja,Jb,Jf],[Jr,Jd,Jc,Je,JN,Jb],[Vf,Jd,Jc,Je,Jl,Ja,Jb],[Vf,Jd,Jc,Je,JE,Ja,Jb],[Vf,Jd,Jc,Je,Ja,Jb],[Ki,Jm,Jd,Jc,Ja,Jb],[Ki,J4,Jd,Jc,Je,Ja,Jb],[Ki,Jd,Jk,Jc,Ja,Jb],[Ki,Jd,JJ,Jc,Je,Ja,Jb],[Ki,Jd,Jc,Je,Ja,Jb,J6],[Vg,Jd,Jk,JQ,Ja,Jb,Jf],[K2,Jd,Jk,Ja,Jb,Jf],[Qd,Jd,Jc,Je,Ja,Jf,0xffffffff00ffff00],[Qd,Jd,Jc,Je,Ja,Jf,JP],[J3,K6,Jd,Jc,Je,Ja,Jb],[J3,Jd,Jc,Je,Ja,Jb,Q0],[KB,Jd,Jc,Je,Jl,Ja,Jb],[KB,Jd,Jc,Je,Ja,Jb],[KB,Jd,Jc,Je,Ja,Jb,JP],[0x00ffffffff00ff00,Jd,Jc,Je,Jl,Ja,Jb],[V7,KI,Jp,Ja,Jb,Jf],[V7,Jp,Jc,Ja,Jb,Jf],[KC,JC,Jh,Ja,Jb,Jf],[KC,Jz,Jp,Ja,Jb,Jf],[KC,Jp,Jc,Ja,Jb,Jf],[QF,Vs,Jc,Ja,Jb,Jf],[JF,Jd,Jc,J9,Ja,Jb,JP],[0x0c000c000c0c0c0c,Jd,KF,Ja,Jb,Jf],[Jm,Jt,Jd,Jc,Jo,Jb,Jf],[Jm,KI,Jp,Ja,Jb,Jf],[Jm,Jz,Jp,Ja,Jb,Jf],[Jm,Jv,Jj,Jd,Jc,Ja,Jg],[Jm,Kn,Jp,Jc,Ja,Jb,Jf],[Jm,Kn,Jd,Jc,Ja,Jb,Jf],[Jm,Jh,Jj,Jc,Ja,Jg],[Jm,Jh,Jj,Jc,Ja,Jg,Jf],[Jm,Jh,Jd,Jc,Jg,Jb,JA],[Jm,Jh,Jc,Ja,JX,Jb,Jf],[Jm,Jh,Jc,Ja,JZ,Jb,Jf],[Jm,JW,Jc,Ja,Jb,Jf],[Jm,Jp,Jj,Jc,Ja,Jb,Jf],[Jm,Jp,Jd,JJ,Ja,Jb,Jf],[Jm,Jp,JJ,Ja,Jb,Jf],[Jm,Jp,Jc,Jl,Ja,Jb,Jf],[Jm,Jj,Jd,Jc,Ja,Jg,JA],[Jm,K5,Jd,Jc,Ja,Jg,Jb],[Jm,K5,Jd,Jc,Ja,Jb,Jf],[Jm,KU,Jd,Jc,Ja,Jg,Jb],[Jm,Jd,JJ,Jo,Ja,Jb,Jx],[Jm,Jd,JJ,JO,Ja,Jb,Jf],[Jm,Jd,JJ,Ja,J7,Jb,Jf],[Jm,Jd,Jc,J9,Ja,Jb,JP],[Jm,Jd,Jc,KV,Ja,Jb,Jf],[Jm,Jd,Jc,Jl,Ja,JT,Jf],[Jm,Jd,Jc,KG,Ja,Jb,Jf],[Jm,Jd,Jc,Qx,Ja,Jb,Jf],[Jm,Jd,Jc,Ko,Ja,Jg,Jb],[Jm,Jd,Jc,Ko,Ja,Jb,Jf],[Jm,Jd,Jc,Jo,Ja,JI,Jb],[Jm,Jd,Jc,Jo,J1,Jb,Jf],[Jm,Jd,Jc,JO,Ja,Jg,Jb],[Jm,Jd,Jc,Ja,J7,Jg,Jb],[Jm,Jd,Jc,Ja,VC,Jg,Jb],[Jm,Jd,Jc,Ja,QU,Jb,Jf],[Jm,Jd,Jc,Ja,Jg,Jb,KO],[Jm,Jd,Jc,Ja,Jg,Jb,KW],[Jm,Jd,Jc,Ja,Jb,KO,Jf],[Qe,Jd,Jc,JO,Jb,Jf],[JM,Jd,Je,J9,Ja,Jb,JP],[Xc,JC,Jd,Ja,Jb,Jf],[Xd,Kv,Jd,Jk,Ja,Jb,Jf],[Kv,Jh,Jk,Ja,Jb,Jf],[Kv,Jd,Jk,XE,Ja,Jb,Jf],[Kv,Jd,Jk,Jo,Ja,Jb,Jf],[QH,KI,Je,Ja,Jb,Jf],[QH,Jd,0xf2fff2fff2f2f2f2,Ja,Jb,Jf],[Xe,JC,Jz,Ja,Jb,Jf],[Qf,Jp,Jc,Ja,Jb,Jf],[Qf,Jd,Jc,Ja,Jb,Jf],[QI,JC,Jh,Jc,Ja,Jb,Jf],[QI,JC,Jd,Jc,Ja,Jg],[Km,JC,Jd,Ja,Jb,Jf],[Km,Jh,Je,Ja,Jb,Jf],[Km,Jd,QO,Je,Ja,Jb,Jf],[Km,Jd,Je,Jo,Ja,Jb,Jf],[Km,Jd,Je,Ja,XW,Jb,Jf],[JC,Qs,Jh,Ja,Jb,Jf],[JC,Jz,Jo,Ja,Jb,Jf],[JC,Jv,Jh,Jc,Ja,Jb,Jf],[JC,K3,Jh,Jc,Ja,Jb,Jf],[JC,Jh,JS,Ja,Jb,Jf],[JC,Jh,Jc,Jl,Ja,Jb,Jf],[JC,Jh,Jc,Jo,Ja,Jb,Jf],[JC,Jh,Jc,Ja,Jg,Jb],[JC,Jh,Jc,Ja,Jg,Jb,Jf],[JC,Jp,Jc,Ja,Jb,Jf],[JC,Kf,Jc,Ja,Jb,Jf],[JC,Jd,JS,Jo,Ja,Jb,Jf],[JC,Jd,Jc,XD,Ja,Jb,Jf],[JC,Jd,Jc,JU,Ja,Jb,Jf],[JC,Jd,Jc,Ja,X2,Jb],[JC,Jd,Jc,Ja,Jg,Jb,JA],[JC,Jd,JQ,Ja,Jb,Jf],[Xg,Jd,Jc,Ja,Jb,Jf],[Xh,Jd,Jc,Ja,Jb,Jf],[0x3f2a3f003f2a3f00,Jd,Jc,Ja,Jb,Jf],[0x4400cc00cccccccc,Jt,Jd,KM,Je,Ja,Jb],[0x5000f000f0f0f0f0,Jt,Jd,KM,Jc,Ja,Jb],[Qr,Jd,Jc,Je,Jo,Jb,Jf],[KD,Jd,Jk,Ja,Jb,Jf],[KD,Jd,Jc,Je,Jo,Jb,Jf],[Xi,Qi,Jd,Je,Ja,Jg,Jb],[Xi,Qi,Jd,Je,Ja,Jb,Jf],[Jt,0x55ffffff5500ff00,Jd,Jc,Je,Jb,Jf],[Jt,Kn,Jp,Jc,Je,Jb,Jf],[Jt,Kn,Jd,Jc,Je,Jb,Jf],[Jt,Jh,Jj,Jc,Je,Ja,Jg],[Jt,Jh,Jj,Jc,Je,Jg],[Jt,Jh,Jj,Jc,Je,Jg,Jf],[Jt,Jp,Jj,Jc,Je,Jb,Jf],[Jt,Jp,Jc,Je,Jb,Jf],[Jt,Jd,Jk,Jc,Jo,Jb,Jf],[Jt,Jd,Jc,Je,JU,Jb,Jf],[Jt,Jd,Jc,Je,Jo,Jb,Kl],[Jt,Jd,Jc,Je,JE,Jb,Jf],[Jt,Jd,Jc,Je,JN,Jb,Jf],[Jt,Jd,Jc,Je,JN,Jb,Kl],[Vn,Jv,Jd,Jc,Je,Jb,Jf],[Vn,Jh,Jj,Jc,Je,Jb,Jf],[0x5500ff00ffffff00,Jd,Jc,Je,Ja,Jb],[0x5555ffffaaaa0000,Jd,Jc,Je,Ja,Jb],[Xj,Jv,Jd,Jc,Je,Jb,Jf],[Xj,Jd,Jc,Je,Jb,Jf],[Vq,Jv,Jd,Jc,Je,Ja,Jf],[Vq,Jh,Jj,Jc,Je,Ja,Jf],[0x8000800080808080,KI,Jp,Ja,Jb,Jf],[QK,Jz,Jp,Ja,Jb,Jf],[0x80aa80aa80808080,Jd,Jc,Ja,Jb,Jf],[0x80ff80ff80808080,Jz,Jd,Ja,Jb,Jf],[KI,Jp,Jk,Ja,Jb,Jf],[Jz,Jp,Jk,Ja,Jb,Jf],[Jz,K6,Je,Jl,Ja,Jb,Jf],[Jz,Jd,KF,Ja,Jb,Jf],[Jz,Jd,Je,J9,Ja,Jb,JP],[JH,K6,Jc,Jl,Ja,Jb,Jf],[JH,Jd,Jc,J9,Ja,Jb,JP],[Xp,Jd,Jc,Je,Ja,Jb,Q2],[Jv,Jh,Jj,Jc,Je,Ja,Jg],[Jv,Jj,Jd,Jk,Jc,Ja,Jg],[Jv,Jj,Jd,Jc,Je,Jg,JA],[Jv,Jj,Jd,Jc,Ja,Jg,Ky],[Jv,Jj,Jd,Je,Ja,Jg,K8],[Jv,K6,Jc,Je,Ja,Jb,Jf],[Jv,Jd,KM,Jc,Je,Ja,Jb],[Jv,Jd,Jc,Je,JN,Jb,Jf],[Jv,Jd,Jc,Je,Ja,Jb,Kl],[Jv,Jd,Jc,Je,Jg,Jb,JA],[Kn,Jp,Jk,Jc,Ja,Jb,Jf],[Kn,Jd,Jk,Jc,Ja,Jb,Jf],[Vt,Jc,Je,KN,Ja,Jb,Jf],[Kw,Jh,Jd,Jk,Ja,Jb,Jf],[Kw,J8,Jd,Jk,Ja,Jb,Jf],[Kw,Jd,Jk,JQ,Ja,Jb,Jf],[Kw,Jd,Jk,Ja,Jb,Jf],[QL,Jp,Jc,Je,Ja,Jb,Jf],[QL,Jd,Jc,Je,Ja,Jb,Jf],[Xq,Jp,Jc,Je,Ja,Jb,Jf],[Xq,Jd,Jc,Je,Ja,Jb,Jf],[K4,Jj,Jc,Je,JN,Jb,Jf],[Jh,Jj,KM,Jc,Je,Ja,Jb],[Jh,Jj,Jk,Jc,Ja,Jg],[Jh,Jj,Jk,Jc,Ja,Jg,Jf],[Jh,Jj,Jc,Je,Jl,Ja,Jg],[Jh,Jj,Jc,Je,JN,Jb,Jf],[Jh,Jj,Jc,Je,Ja,Jg,Kk],[Jh,Jj,Jc,Je,Ja,Jb,Kl],[Jh,Jj,Jc,Je,J1,Jg],[Jh,Jj,Jc,Je,Jg,Jb,JA],[Jh,Jj,Jc,Je,Jg,JA],[Jh,Jj,Jc,Ja,Jg,Ky],[Jh,Jj,Je,Ja,Jg,K8],[Jh,J8,Jk,Ja,Jb,Jf],[Jh,Jd,Jk,Jc,Jg,Jb,JA],[Jh,Jd,Jk,JQ,Ja,Jb,Jf],[Jh,Jd,Jc,Ja,Jg,Jb,Kd],[Jh,Jd,Jc,Ja,Jb,Kd,Jf],[Jh,Jk,Jc,Ja,JX,Jb,Jf],[Jh,Jk,Jc,Ja,JZ,Jb,Jf],[Jh,Jc,Je,Ja,JX,Jg,Jb],[Jh,Jc,Je,Ja,VD,Jb,Jf],[Jh,Jc,Je,Ja,VE,Jb,Jf],[Jh,Jc,Je,Ja,X1,Jb,Jf],[Jh,Jc,Je,Ja,Jg,Jb,Kk],[JW,Jk,Jc,Ja,Jb,Jf],[JW,Jc,Je,Ja,Jg,Jb],[JW,Jc,Je,Ja,Jb,KP],[0xaa00aa00aaaaaa22,Jc,Je,Ja,Jb,Kz],[Jp,Jj,Jk,Jc,Ja,Jb,Jf],[Jp,J8,Jc,Je,Ja,Jb,Jf],[Jp,KK,Jc,Je,Ja,Jb,Jf],[Jp,Jd,J5,Je,Ja,Jb,Jf],[Jp,Jk,JS,Ja,Jb,Jf],[Jp,Jk,Jc,Jl,Ja,Jb,Jf],[Jp,J5,Je,Ja,Jb,Jf],[Jp,Qw,Jc,Ja,Jb,Jf],[Jp,0xc4ccc4ccc4c4c4c4,Jc,Ja,Jb,Jf],[Jp,Jc,Je,JQ,Ja,Jb,Jf],[Jp,Jc,Je,Kc,Ja,Jb,Jf],[Jp,Jc,Je,Ja,Jb,KP],[Jp,Jc,Je,Ja,Jb,Kz],[Jp,Jc,Je,Ja,Jb,KX],[Kf,Jj,Jc,Je,Ja,Jg],[Kf,Jc,Je,Ja,Jb,Jf,Kk],[0xaa00ffffaa000000,Jj,Jd,Jc,Je,Ja,Jf],[KE,Jj,Jd,Jc,Je,Ja,JI],[Qh,Jj,Jd,Jc,Je,Ja,Jg],[Qh,Jd,Jc,Je,Ja,Jg,Jb],[Jj,KU,Jc,Je,Ja,Jg],[Jj,KU,Jc,Je,Ja,Jg,Jb],[Jj,Kg,Jc,Je,Ja,Jg],[Jj,Qv,Jc,Je,Ja,Jg],[Jj,Qv,Jc,Je,Ja,Jg,Jb],[Jj,Jd,Jk,Jc,Ja,Jg,JA],[Jj,Jd,KF,Jc,Ja,Jb,Jf],[Jj,Jd,Jc,0xeaeac0c0c0c0c0c0,Ja,Jb,Jf],[Jj,Jd,Jc,Je,Jl,Jg,JA],[Jj,Jd,Jc,Je,JE,Ja,Jg],[Jj,Jd,Jc,Je,JN,Ja,Jg],[Jj,Jd,Jc,Je,JN,Jg],[Jj,Jd,Jc,Je,JN,Jg,Jb],[Jj,Jd,Jc,Je,JN,Kr,Jf],[Jj,Jd,Jc,Je,QR,Ja,Jg],[Jj,Jd,Jc,Je,Ja,XU,Jf],[Jj,Jd,Jc,Je,Ja,Jg,QV],[Jj,Jd,Jc,Je,Ja,Jg,JI],[Jj,Jd,Jc,Je,Ja,Jg,Kb],[Jj,Jd,Jc,Je,Ja,Kb],[Jj,Jd,Jc,Je,Ja,Kb,Jf],[Jj,Jd,Jc,Je,Ja,0xffffff005555ff00,Jf],[Jj,Jd,Jc,Je,Kq,Jg],[Jj,Jd,Jc,Je,Kq,Jg,Jb],[Jj,Jd,Jc,Ja,Jg,Kd],[Jj,Jc,Je,Ko,Ja,Jg],[Jj,Jc,Je,Ko,Ja,Jg,Jb],[Jj,Jc,Je,Ko,Ja,Jb,Jf],[Jj,Jc,Je,Ja,Jg,Jb,KW],[Jj,Jc,Je,Ja,Jg,KW],[K5,Jd,Jk,Jc,Ja,Jg,Jb],[K5,Jd,Jk,Jc,Ja,Jb,Jf],[KJ,Jd,Jc,Je,JN,Jb,Jf],[Xx,J8,Jd,Jk,Ja,Jb,Jf],[J8,Jd,Jk,Jo,Ja,Jb,Jf],[Vu,Jd,Jc,Ja,Jg,Jb],[Vu,Jd,Jc,Ja,Jb,Jf],[KU,Jd,Jk,Jc,Ja,Jg,Jb],[0xaaaaaa00aaaa0000,Jc,Je,JO,Ja,Jb,Jf],[KL,Jc,Je,JO,Jb,Jf],[JR,Jd,Jk,JQ,Ja,Jb,Jf],[Kg,Jd,Jc,Je,Jl,Ja,Jg],[Jd,KM,Jc,Je,Ja,Jb,Kl],[Jd,Jk,JS,JO,Ja,Jb,Jf],[Jd,Jk,JS,JO,Jb,Jf],[Jd,Jk,JS,J7,Jb,Jf],[Jd,Jk,Jc,J9,Ja,Jb,JP],[Jd,Jk,Jc,KV,Ja,Jb,Jf],[Jd,Jk,Jc,Jl,Ja,JT,Jf],[Jd,Jk,Jc,KG,Ja,Jb,Jf],[Jd,Jk,Jc,Qx,Ja,Jb,Jf],[Jd,Jk,Jc,Ko,Ja,Jg,Jb],[Jd,Jk,Jc,Ko,Ja,Jb,Jf],[Jd,Jk,Jc,Jo,Ja,JI,Jb],[Jd,Jk,Jc,Jo,J1,Jb,Jf],[Jd,Jk,Jc,JO,Ja,Jg,Jb],[Jd,Jk,Jc,Ja,J7,Jg,Jb],[Jd,Jk,Jc,Ja,VC,Jg,Jb],[Jd,Jk,Jc,Ja,QU,Jb,Jf],[Jd,Jk,Jc,Ja,Jg,Jb,KO],[Jd,Jk,Jc,Ja,Jg,Jb,KW],[Jd,Jk,Jc,Ja,Jb,KO,Jf],[Jd,Jk,Vz,JQ,Ja,Jb,Jf],[Jd,Jk,JQ,Jo,Ja,Jb,Jf],[Jd,Jk,JQ,Ja,Jb,Jf,VL],[Jd,Jk,JQ,Ja,Jb,Jf,Jx],[Jd,Jk,Ja,Jb,Qm,Jf],[Jd,J5,Je,Jo,Ja,Jb,Jx],[Jd,J5,Je,JO,Ja,Jb,Jf],[Jd,J5,Je,Ja,J7,Jb,Jf],[Jd,KF,JS,Ja,Jb,Jf],[Jd,KF,Jc,Jl,Ja,Jb,Jf],[Jd,0xc0ffccffc0c0cccc,Je,Ja,Jb,Jf],[Jd,0xc4ffc4ffc4c4c4c4,Jc,Ja,Jb,Jf],[Jd,Qj,Je,JO,Jb,Jf],[Jd,Qk,Je,JO,Jb,Jf],[Jd,Jc,Je,J9,Ja,Jb,Q2],[Jd,Jc,Je,QP,JU,Ja,Jb],[Jd,Jc,Je,QP,Ja,Jb],[Jd,Jc,Je,KV,JN,Jb,Jf],[Jd,Jc,Je,KV,Ja,Jb,JP],[Jd,Jc,Je,0xff00000055550000,JU,Ja,Jb],[Jd,Jc,Je,Jl,JE,JT,Jf],[Jd,Jc,Je,Jl,JE,Jb,JP],[Jd,Jc,Je,Jl,JE,Jb,Jx],[Jd,Jc,Je,Jl,JN,Jb,Jf],[Jd,Jc,Je,Jl,Ja,JT,JP],[Jd,Jc,Je,Jl,Ja,Jb,Kl],[Jd,Jc,Je,Jl,Ja,0xffffff0000ffff00,Jf],[Jd,Jc,Je,KG,Ja,Jg],[Jd,Jc,Je,KG,Ja,Jg,Jb],[Jd,Jc,Je,JU,Ja,JT],[Jd,Jc,Je,JU,Ja,JT,Jb],[Jd,Jc,Je,JU,Ja,JZ],[Jd,Jc,Je,JU,Ja,JZ,Jb],[Jd,Jc,Je,Vz,Ja,Jb,VL],[Jd,Jc,Je,XM,Ja,Jb,Jf],[Jd,Jc,Je,XN,Ja,Jb,Yc],[Jd,Jc,Je,XO,Ja,Jb,Yd],[Jd,Jc,Je,0xff00f000ffaaf0a0,Ja,Jb,Jf],[Jd,Jc,Je,Jo,Ja,Jb,Qm],[Jd,Jc,Je,Jo,Ja,Jb,VK],[Jd,Jc,Je,JE,VB,Ja,Jb],[Jd,Jc,Je,JE,Ja,JI,Jb],[Jd,Jc,Je,JE,J1,Jb,Jf],[Jd,Jc,Je,VB,Ja,Jb],[Jd,Jc,Je,JO,Ja,0xff00ff00ffff5500,Jb],[Jd,Jc,Je,JN,Ja,Jg,Jb],[Jd,Jc,Je,JN,JV,Jb],[Jd,Jc,Je,JN,J1,Jb,Jf],[Jd,Jc,Je,JN,Jg,Jb],[Jd,Jc,Je,QR,Ja,Jg,Jb],[Jd,Jc,Je,Ja,XT,Jb,Jx],[Jd,Jc,Je,Ja,0xff00ffcc5500ddcc,Jb,Jf],[Jd,Jc,Je,Ja,XU,Jb,Jf],[Jd,Jc,Je,Ja,XX,Jb,Ye],[Jd,Jc,Je,Ja,0xff55ffffaa000000,Jb,Jf],[Jd,Jc,Je,Ja,0xffaaff005500ff00,Jb,Jf],[Jd,Jc,Je,Ja,Jg,QV,Jb],[Jd,Jc,Je,Ja,Jg,X3,Jb],[Jd,Jc,Je,Ja,Jg,Jb,Kb],[Jd,Jc,Je,Ja,JT,JI],[Jd,Jc,Je,Ja,JT,JI,Jb],[Jd,Jc,Je,Ja,0xffff000055000000,JI,Jb],[Jd,Jc,Je,Ja,JZ,JI,Jb],[Jd,Jc,Je,Ja,Jb,Kb],[Jd,Jc,Je,Ja,Jb,Kb,Jf],[Jd,Jc,Je,Kq,Jg,Jb],[Jd,Jc,Je,JX,Jg,Jb,JA],[Jd,Jc,Jl,Ja,0xff0a0a0a0a0a0a0a,Jb,Jf],[Jd,Jc,Jl,Ja,0xffa0a0a0a0a0a0a0,Jb,Jf],[Jd,Jc,Jl,Ja,0xffc0c0c0c0c0c0c0,Jb,Jf],[Jd,Jc,Ja,Jg,Jb,QW],[Jd,Jc,Ja,JZ,Jb,QX,Jf],[Jd,Jc,Ja,Jb,Kd,JA],[Jd,Jc,Ja,Jb,Kd,Jx],[Jd,Jc,Ja,Jb,QX,Jf],[Jd,Je,Jl,Ja,0xff22222222222222,Jb,Jf],[Jd,Ja,Jg,Jb,Kx,QZ],[Jd,Ja,Jb,Kx,QZ,Jf],[Jd,Ja,Jb,X7,QY,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 165) (nx := stop_x_5) (decHints stop_P 1938 [0x05061f911dfd11df,0xc73f0fb9d0f20202,0x2b10102b101426f4,0x91f3818e40df12b1,0xfaf0df14104c91f1,0x4d8f1018107b0891,0x4fcb0472f04072f1,0x5f018b3f93b0909e,0xf94f18ffc0df08ff,0x7f1261f128fa4fb4,0xf1d3f43f74f84f4f,0x6fd4f38fd3f12f63,0x17afa1f0ec111df6,0xa81890f101012b04,0x0f86c134f808044c,0x6b85c186b5c111f9,0xc06b05c06b805d80,0x8485c6b010180145,0x0484848484848484,0x048481606060eb04,0xf90f048181d8b06b,0x18b06b1b1f818190,0x07d808185c0185c0,0x85c05c85c05c6b18,0x010108c05c85c05c,0x8108140111f01b1f,0x84845c0fcf5c0b1f,0x8180814841401410,0x8b045c4c2f5c011f,0xfb6c010d8f8bd814,0x01010101d8f02010,0x1016b10102010201,0x206b090909484040,0xb1010fb11d9011d8,0xeb2b18c12d6f2b12,0x2b091a1760df5b2f,0x1d91d2b9d2f1d01d,0xb1d2be2fecffb60f,0xf2f0fb0fb60fc1f2,0x2eb2b12b60f01d2b,0xdfed71fed2b1b2f1,0xc0f1221f1d6f1760,0x14c142c0f021221f,0x3f0470f170f70f4c,0x21feb2b760df2b4e,0xf62feb2b760dfc4f,0xf22f103fe3f45f03,0x3f70f4c04c14ca4a,0xf0e2f13f4d1f80f3,0xfe0f13f181f2f4e0,0xba3fc0febd2f2be3,0x3fb0feb2bb0f2ba2,0x3f13faf3fe1f70f2,0x1d1f7b1e1fae1f1f,0xfe0f0c1f103f23fa,0xc035f06cf3f13f23,0x0df45af124fe1f04,0xf4f1f04f5bb7f9ab,0xf01d02aaff1feb0d,0xdfd50df43f64f175,0x04f60ae0df68f1e0,0xdf75f5c1d46f978f,0xff1f76f65f56f6f0,0x1d92bfbd05af6c43,0x2ff6f121d9c8fa8f,0x01dcf82f12eb60b8,0x42afb11df2d01dcf,0x60b07f31f042af10,0x2101270df07f12db,0xf560df21f85ff0fa,0xf1b06af1b27f0285,0x085f02f1af0f7b17,0x2f52c0f17f02f6af,0xf1ec190d10d1f0f0,0x0b03b04ec2af3a0d,0xf640b3bcaffb00b0,0xc162f028d2ade60d,0xc0ba614cb0f6c014,0x095f0b4a95f024f6,0xf53f14f53f0424c2,0x11df0b14f3c1d653,0x0c0b8da70f028c39,0xc24f37f3f0f37f0b,0x0280400b24f3c1d3,0x0e40df841f47f8af,0x34f088af57f5af02,0x81021047f57f34f1,0x67f9960df0b5fc5f,0x77fb5f77f4981f5b,0xc60f04f5b09af87f,0xf90f4ce40df190f4,0x7f967fa7fe40df44,0xd5fab0df5b97f4ca,0x5b50fe5ff1fc5f94,0x77f9af95b6b5b0df,0x4f87fe5f84c08b7f,0xfd4f38fbafc7f015,0x5e0df8cfbde0dfe4,0x3b98b08b83f0908b,0xfafd7f0f0dfeaf09,0xa8f46f78fa83f0df,0x3f0111df66fd7f8b,0x084bc8f56f3ce7fb,0xf38fb5f0180d8f4c,0x3f03b66fc5f12f63,0xaf9278f91c7f63f4,0x18a4f94f4d3f72fa,0x8ff5fb4ffc0df18f,0xcb3b05c95c9c08f2,0x096060d50df0dd6b,0x5f8c6bcb05c090cb,0xc967f06b3b4ac3bf,0x70df095c9c5c05c9,0x62fbaf09f50df0b0,0x6570df62f02f50df,0xeb0ebaeb621f92f0,0xe3fcb6eb085f06f6,0xfcb090405ccb006f,0xc949429c90262fba,0xdf03f06f660df499,0x7f5d0dfe50df05d0,0xf529c8af45f463f7,0xf1d0248f045ffb08,0x7fb5f09fb47f02c4,0x9048f1d9047f45f8,0xfdcf270df2fb48f0,0xb52fc0df6c3fb192,0x9406ab6cd0df2b23,0x0fb0603b4cb40243,0x9c3b58f93b93b63b,0xb83f03bc2f60f65f,0xdf206daf3b6021d3,0xdf02fb0fb20fb0e0,0xfb2ce0dffb2020e0,0xf6d50df201e0df20,0xdf60d50df3e0df93,0xe0df023e0dfcdd50,0x093f5b0df01f50f2,0x5b090690960603b2,0x606ab3b906a6093b,0x0e0dfe2f36f0eb69,0x06af9e0df6eb6eb6,0xb93b017f3b602f2f,0xb23b060f75f03b23,0x08b60f0dafcd0963,0xbc1f1d3bcaf060f2,0xfb520be0df9e0df4,0x3b03b23b2ae0df3c,0x3b8c8b3b23b1d16f,0xa6acdd5f010145fa,0x7f1f0df0d7f1f0df,0x10a01dfcd1b01df9,0x4fa18a4c04c04ccd,0x8c82f91fa1cf0dff,0xf34c191fdf0df07f,0xf4cbaffaf34c3f0d,0xc04c44f04ca7f011,0x4ca1a5f4c0e40df4,0x83f3b5c3b958f3b9,0x3f09090903b5c3b5,0x58f3b4090908b3b8,0x94f0983f3b43b05c,0xfa4f18f083f9043b,0xf4c37f28d1a26fb4,0xaf09013f4c8d0cd1,0xf14fa1b0fbd0b0ff,0x653f53f3ca6a0b68,0xf0df5c0f0df063ca,0x94094eaf078f5c06,0x0f42feb618f0df6c,0xb32f60eba6570dfc,0xf6c123b002f51f6e,0xfa18181a1a1aaf0d,0x1261618c12106f51,0x9e0df6a60ad1eb1a,0x4fae0dfa2f51fe0f,0x2f6e2f32fa11df41,0x45c3b1088ff2f40a,0xfaf3b94090948141,0x5c246f0f0df46b0f,0x6b9c5e0df90fbeaf,0x9c9dd0df5c05c03b,0xc3bcb3b5c3b03b6b,0x61a12489094856f5,0x0df0bf1270fe1f01,0x1fa10128404a045d,0xb0f90298f0bf23f5,0x12041f3f37fecf90,0xdf04c16c8af0df04,0x4c06c1bf4c04c8f0,0xf0a70fe1f70f33f0,0xc31f8cf6fa44aff4,0xbfa401dfcf0df8a4,0x1c60df24cdf0df81,0x2fecffbecf25bd10,0x8f2b0f252ecfb0f3,0x4fa3f22f101fb0f9,0xa16ca17b135f16cc,0x01df2b020192f42f,0x91dab0df21f0df9d,0xc460df9ecf9460df,0x090909fb09e01dfc,0x36c10bfbe0dfacc9,0x3b4c45ffb45f016c,0xbd016f3b6c3b06c0,0xa3fb8fbd02028ffb,0xf06c0fb57f06c01d,0xbd1d957fa6ce5fc5,0xf0b8f1dbd1d0b8f4,0xf1b0a11df42f20dc,0xb076f204b7fb7f3b,0x9041f35f12f9af04,0x8bfb908b043b20fb,0xc1016c11d906b8b9,0x838f66f1873f6c36,0xf14c873f4c0fb6c0,0x111df1bd1bd48fb8,0xf2bff7fe4fb3fd4f,0x64feb0df76f74f84,0x8161f81018c7f54f,0x1fb06cd8f8108081,0xaf64f034f186f4c0,0xfa04c45f8c45fa87,0x9fb1fb101a4ca886,0x0df0060df36f04fb,0x02b02b027f60f006,0x4b98f95fa2f3af4b,0xb1c4b3afc1fe01df,0x04b0d0f4b94b3af4,0x01d2b88f04b4fb4b,0x3a0df4050df1de7f,0x00fb15a1f4050df5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 790 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[VM,Jd,Jc,Je,Ja,Jg,Jb],[Q5,JD,Jd,Jc,Je,Ja,Jb,Jf],[Q5,Jd,Jc,Je,Jl,Ja,Jb,Jf],[KY,Ji,Jd,Jc,Je,Jl,Ja,Jb],[KY,Jd,Jc,Je,JE,Ja,Jb],[KY,Jd,Jc,Je,Ja,Jg,Jb],[KY,Jd,Jc,Je,Ja,JT,Jb],[Qz,Jv,Jd,Jc,Je,Ja,Jb,Jf],[Qz,Jd,Jc,Je,Jl,Ja,Jb,Jf],[KR,Va,Jd,Jc,Je,Ja,Jb,Jf],[KR,JY,Jd,Jc,Je,Ja,Jb,Jf],[KR,Jv,Jd,Jc,Je,Ja,Jb,Jf],[KR,Jh,Jj,Jc,Je,Ja,Jb,Jf],[KR,Jd,Jc,Je,Jl,Ja,Jb,Jf],[KR,Jd,Jc,Je,Ja,Jg,Jb],[JL,Ji,Ju,Jd,Jc,Je,Ja,Jb],[JL,Ji,Jh,Jc,Je,Ja,Jb],[JL,Ji,Jd,Jc,Je,Jl,Ja,Jb],[JL,JB,Jd,Jc,Je,Ja,Jg],[JL,JB,Jd,Jc,Je,Ja,Jg,Jb],[JL,Ka,Jd,Jc,Je,Ja,Jb,Jf],[JL,Ju,Jj,Jd,Jc,Je,Ja,Jf],[JL,Ju,Jd,Jc,Je,Ja,Jb,Jf],[JL,Jr,Jj,Jd,Jc,Je,Ja,Jb],[JL,Jr,Jd,Jc,Je,Ja,Jb],[JL,Jt,Jd,Jc,Je,Ja,Jb,Jf],[JL,QJ,Jd,Jc,Je,Ja,Jb],[JL,Jv,Jd,Jc,Je,Ja,Jb,Jf],[JL,Jh,Jj,Jc,Je,Ja,Jb,Jf],[JL,Jh,Jc,Je,Ja,Jb,Jf],[JL,Jj,Jd,Jc,Je,Ja,Jg],[JL,Jj,Jd,Jc,Je,Ja,Jg,Jb],[JL,Jj,Jd,Jc,Je,Ja,Kr,Jf],[JL,Jd,Jc,Je,Jl,Ja,Jb,Jf],[JL,Jd,Jc,Je,Ja,JV,Jb],[JL,Jd,Jc,Je,Ja,J1,Jb,Jf],[JL,Jd,Jc,Je,Ja,Jg],[JL,Jd,Jc,Je,Ja,Jg,Jb],[2863268010,KJ,Jd,Jc,Je,Ja,Jb,Jf],[2863311360,KL,Jc,Je,Ja,Jb,Jf],[Jq,Ji,Ju,Jd,Jc,Je,Ja,Jb],[Jq,Ji,Jh,Jc,Je,Ja,Jb],[Jq,Ji,Jd,Jc,Je,Jl,Ja,Jb],[Jq,Va,Jh,Jc,Je,Ja,Jb,Jf],[Jq,JG,Jr,Jd,Jc,Je,Ja,Jb],[Jq,JG,Jh,Jc,Je,Ja,Jb,Jf],[Jq,JG,Jd,Jk,Ja,Jb,Jf],[Jq,Vb,Jd,Je,Ja,Jb,Jf],[Jq,JY,Jh,Jc,Je,Ja,Jb,Jf],[Jq,JY,Jd,Jc,Je,JO,Jb,Jf],[Jq,JY,Jd,Jc,Je,J7,Jb,Jf],[Jq,Ju,Jm,Jd,Jc,Ja,Jb,Jf],[Jq,Ju,Jd,Jk,Jc,Ja,Jb,Jf],[Jq,J0,Jd,Jc,Je,Ja,Jb,Jf],[Jq,Jr,Jm,Jd,Jc,Ja,Jb],[Jq,Jr,J4,Jd,Jc,Je,Ja,Jb],[Jq,Jr,Jd,Jk,Jc,Ja,Jb],[Jq,Jr,Jd,JJ,Jc,Je,Ja,Jb],[Jq,Jr,Jd,Jc,Je,Ja,Jb,J6],[Jq,J3,Jd,Jc,Je,Jl,Ja,Jb],[Jq,V8,Jh,Jc,Je,Ja,Jb,Jf],[Jq,Jm,Jh,Jc,Ja,Jb,Jf],[Jq,Jm,Jd,JJ,Ja,Jb,Jf],[Jq,Jm,Jd,Jc,Jl,Ja,Jb,Jf],[Jq,Jm,Jd,Jc,Ja,Jg,Jb],[Jq,Kj,Jh,Jc,Je,Ja,Jb,Jf],[Jq,0x0f000f000f0a0f0a,Jd,Jc,Ja,Jb,Jf],[Jq,J4,Jh,Jc,Je,Ja,Jb,Jf],[Jq,Qe,Jd,Jc,Ja,Jb,Jf],[Jq,Qs,Jh,Jc,Je,Ja,Jb,Jf],[Jq,Jv,Jh,Jc,Je,Ja,Jb,Jf],[Jq,Jh,Jk,Jc,Ja,Jb,Jf],[Jq,Jh,JS,Jc,Je,Ja,Jb,Jf],[Jq,Jh,JJ,Jc,Je,Ja,Jb,Jf],[Jq,Jh,Jc,Je,Jl,Ja,Jb,Jf],[Jq,Jh,Jc,Je,JO,Jb,Jf],[Jq,Jh,Jc,Je,Ja,Jg,Jb],[Jq,Jh,Jc,Je,Ja,Jb,J6,Jf],[Jq,Jh,Jc,Je,J7,Jb,Jf],[Jq,Kf,Jc,Je,Ja,Jb,Jf],[Jq,Xt,Jc,Je,Ja,Jb,Jf],[Jq,Xu,Jc,Je,Ja,Jb,Jf],[Jq,KL,Jc,Je,Ja,Jb,Jf],[Jq,Jd,Jk,JS,Ja,Jb,Jf],[Jq,Jd,Jk,Jc,Jl,Ja,Jb,Jf],[Jq,Jd,Jk,Jc,Ja,Jg,Jb],[Jq,Jd,J5,Je,Ja,Jb,Jf],[Jq,Jd,0xcc00cc00cc88cc88,Je,Ja,Jb,Jf],[Jq,Jd,Qj,Je,Ja,Jb,Jf],[Jq,Jd,Qk,Je,Ja,Jb,Jf],[Jq,Jd,Jc,Je,Jl,Ja,Jg,Jb],[Jq,Jd,Jc,Je,Jl,Ja,Jb,JP],[Jq,Jd,Jc,Je,KG,Ja,Jb,Jf],[Jq,Jd,Jc,Je,JU,Ja,Jb],[Jq,Jd,Jc,Je,JQ,Ja,Jb,Jf],[Jq,Jd,Jc,Je,Kc,Ja,Jb,Jf],[Jq,Jd,Jc,Je,Ja,JI,Jb],[Jq,Jd,Jc,Ja,Jb,QY,Jf],[KA,Jn,Jm,Jd,Ja,Jb,Jf],[KA,Jn,Jh,Jc,Je,Ja,Jb,Jf],[KA,Jn,Jd,Jc,Je,Ja,K7,Jb],[KA,Jm,Jh,Jd,Ja,Jb,Jf],[JK,Ji,Ju,Jd,Jc,Je,Ja,Jb],[JK,Ji,Jd,Jc,Je,Jl,Ja,Jb],[JK,Jy,Jd,Jc,Je,Ja,Jg,Jb],[JK,Jy,Jd,Jc,Je,Ja,Jb,Jf],[JK,JD,Jd,Jc,Je,Ja,Jb,Jf],[JK,Ju,Jd,Jc,Je,Jl,Ja,Jf],[JK,Ju,Jd,Jc,Je,Ja,Jb,Jf],[JK,Jw,Jd,Jc,Je,Ja,Jb,Jf],[JK,Jr,Jd,Jc,Je,Jl,Ja,Jb],[JK,Jr,Jd,Jc,Je,Ja,Jb],[JK,J3,Jd,Jc,Je,Jl,Ja,Jb],[JK,J3,Jd,Jc,Je,Ja,Jb],[JK,JF,Jd,Jc,Jl,Ja,Jb,Jf],[JK,Jm,Jd,Jc,Jl,Ja,Jb,Jf],[JK,JM,Jd,Je,Jl,Ja,Jb,Jf],[JK,Jz,Jd,Je,Jl,Ja,Jb,Jf],[JK,JH,Jd,Jc,Jl,Ja,Jb,Jf],[JK,Jv,Jd,Jc,Je,Ja,Jb,Jf],[JK,Jd,Jk,Jc,Jl,Ja,Jb,Jf],[JK,Jd,Jc,Je,Jl,JE,Jb,Jf],[JK,Jd,Jc,Je,Jl,Ja,Jg,Jb],[JK,Jd,Jc,Je,Jl,Ja,JT,Jf],[JK,Jd,Jc,Je,Jl,Ja,Jb,Jf],[JK,Jd,Jc,Je,Jl,Ja,Jb,JP],[JK,Jd,Jc,Je,Jl,Ja,Jb,Jx],[JK,Jd,Jc,Je,Jl,Ja,Kr,Jf],[JK,Jd,Jc,Je,Ja,JV,Jb],[JK,Jd,Jc,Je,Ja,Jg,Jb],[JK,Jd,Jc,Je,Ja,JI,Jb],[Q6,Jd,Jc,Je,JQ,Ja,Jb,Jf],[VO,Jd,Jc,Je,KN,Ja,Jb,Jf],[VP,Jd,Jc,Je,Kc,Ja,Jb,Jf],[Js,Ji,Ju,Jd,Jc,Je,Ja,Jb],[Js,Ji,Jd,Jc,Je,Jl,Ja,Jb],[Js,Ke,Jd,Jc,Je,Ja,Jg],[Js,JG,Jr,Jd,Jc,Je,Ja,Jb],[Js,JG,Jd,Jk,Ja,Jb,Jf],[Js,JY,Jn,Jd,Jc,Je,Jb,Jf],[Js,JY,Jh,Jd,Jc,Je,Jb,Jf],[Js,JD,Jd,Jc,Je,Ja,Jb,Jf],[Js,Ju,Jm,Jd,Jc,Ja,Jb,Jf],[Js,Ju,Jd,Jk,Jc,Ja,Jb,Jf],[Js,Jr,Jm,Jd,Jc,Ja,Jb],[Js,Jr,J4,Jd,Jc,Je,Ja,Jb],[Js,Jr,Jd,Jk,Jc,Ja,Jb],[Js,Jr,Jd,JJ,Jc,Je,Ja,Jb],[Js,Jr,Jd,Jc,Je,Ja,Jb,J6],[Js,Ki,Jd,Jc,Je,Ja,Jb],[Js,J3,Jd,Jc,Je,Jl,Ja,Jb],[Js,JF,Jd,Jc,Jl,Ja,Jb,Jf],[Js,JF,Jd,Jc,Ja,Jg,Jb],[Js,Jm,Jd,JJ,Ja,Jb,Jf],[Js,Jm,Jd,Jc,Jl,Ja,Jb,Jf],[Js,Jm,Jd,Jc,Ja,Jg,Jb],[Js,Qe,Jd,Jc,Ja,Jb,Jf],[Js,JM,Jd,Je,Jl,Ja,Jb,Jf],[Js,JM,Jd,Je,Ja,Jg,Jb],[Js,Jt,Jd,Jc,Je,Ja,Jb,Jf],[Js,Jz,Jd,Je,Jl,Ja,Jb,Jf],[Js,Jz,Jd,Je,Ja,Jg,Jb],[Js,JH,Jd,Jc,Jl,Ja,Jb,Jf],[Js,JH,Jd,Jc,Ja,Jg,Jb],[Js,Jv,Jd,Jc,Je,Ja,Jb,Jf],[Js,Jh,Jj,Jc,Je,Ja,Jb,Jf],[Js,Jj,Jd,Jc,Je,Ja,Jg],[Js,Jj,Jd,Jc,Je,Ja,Jg,Jb],[Js,KJ,Jd,Jc,Je,Ja,Jb,Jf],[Js,KL,Jc,Je,Ja,Jb,Jf],[Js,Jd,Jk,JS,Ja,Jb,Jf],[Js,Jd,Jk,Jc,Jl,Ja,Jb,Jf],[Js,Jd,Jk,Jc,Ja,Jg,Jb],[Js,Jd,J5,Je,Ja,Jb,Jf],[Js,Jd,Qj,Je,Ja,Jb,Jf],[Js,Jd,Qk,Je,Ja,Jb,Jf],[Js,Jd,Jc,Je,Jl,Ja,Jg,Jb],[Js,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Js,Jd,Jc,Je,Jl,Ja,Jb,JP],[Js,Jd,Jc,Je,JU,Ja,Jb],[Js,Jd,Jc,Je,JQ,Ja,Jb,Jf],[Js,Jd,Jc,Je,KN,Ja,Jb,Jf],[Js,Jd,Jc,Je,Kc,Ja,Jb,Jf],[Js,Jd,Jc,Je,Ja,JX,Jb,Jf],[Js,Jd,Jc,Je,Ja,JI,Jb],[Js,Jd,Jc,Je,Ja,0xffff0000ff00ff00,Jb],[VQ,Jd,Jc,Je,Ja,JX,Jb,Jf],[Ji,JB,Jd,Jc,Je,Ja,Jb],[Ji,Jy,Jd,Jc,Je,Ja,Jb],[Ji,Ka,Jj,Jd,Jc,Je,Ja,Jb],[Ji,Ka,Jd,Jc,Je,Ja,Jb],[Ji,Ka,Jd,Jc,Je,Ja,Jb,Jf],[Ji,0x00aa00aa000000aa,Jd,Jc,Je,Ja,Jb],[Ji,Jn,QC,Jd,Jc,Je,Ja,Jb],[Ji,Jn,Jm,Jd,Jc,Ja,Jb],[Ji,Jn,Jh,Jc,Je,Ja,Jb],[Ji,Jn,Jh,Jc,Je,Ja,Jb,Jf],[Ji,Jn,Jd,Jk,Jc,Ja,Jb],[Ji,Jn,Jd,Jc,Je,Jl,Ja,Jb],[Ji,Jn,Jd,Jc,Je,Jo,Ja,Jb],[Ji,Jn,Jd,Jc,Je,JE,Ja,Jb],[Ji,Jn,Jd,Jc,Je,Ja,JX,Jb],[Ji,Jn,Jd,Jc,Je,Ja,K7,Jb],[Ji,Jn,Jd,Jc,Je,Ja,Jg],[Ji,Jn,Jd,Jc,Je,Ja,Jg,Jb],[Ji,KZ,Jd,Jc,Je,JE,Ja,Jb],[Ji,KZ,Jd,Jc,Je,Ja,Jb],[Ji,J2,Jd,Jc,Je,Ja,Jb],[Ji,QC,Jd,Jc,Je,Ja,Jb],[Ji,JD,Jd,Jc,Je,Jl,Ja,Jb],[Ji,JD,Jd,Jc,Je,Ja,Jb],[Ji,JD,Jd,Jc,Je,Ja,Jb,Jf],[Ji,Ju,Jw,Jd,Jc,Je,Ja,Jb],[Ji,Ju,Jj,Jd,Jc,Je,Ja],[Ji,Ju,Jj,Jd,Jc,Je,Ja,Jf],[Ji,Ju,JR,Jd,Jc,Je,Ja,Jb],[Ji,Ju,Kg,Jd,Jc,Je,Ja,Jb],[Ji,Ju,Jd,Jc,Je,Jl,Ja],[Ji,Ju,Jd,Jc,Je,Jl,Ja,Jf],[Ji,Ju,Jd,Jc,Je,Jo,Ja,Jb],[Ji,Ju,Jd,Jc,Je,JE,Ja,Jb],[Ji,Ju,Jd,Jc,Je,JE,Jb],[Ji,Ju,Jd,Jc,Je,Ja,QT,Jb],[Ji,Ju,Jd,Jc,Je,Ja,Jg],[Ji,Ju,Jd,Jc,Je,Ja,Jb,K9],[Ji,Ju,Jd,Jc,Je,JV,Jb],[Ji,Jw,Jd,Jc,Je,Ja,Jb],[Ji,Jr,JF,Jd,Jc,Ja,Jb],[Ji,Jr,Jm,Jd,Jc,Ja,Jb],[Ji,Jr,JM,Jd,Je,Ja,Jb],[Ji,Jr,Jz,Jd,Je,Ja,Jb],[Ji,Jr,JH,Jd,Jc,Ja,Jb],[Ji,Jr,Jj,Jd,Jc,Je,Ja,Jb],[Ji,Jr,Jd,Jk,Jc,Ja,Jb],[Ji,Jr,Jd,Jc,Je,Jl,Ja,Jb],[Ji,0x00ff00ffffff0000,Jd,Jc,Je,Ja,Jb],[Ji,J3,Jd,Jc,Je,Jl,Ja,Jb],[Ji,JF,Jd,Jc,Jo,Ja,Jb],[Ji,JF,Jd,Jc,JE,Ja,Jb],[Ji,JF,Jd,Jc,Ja,JV,Jb],[Ji,JF,Jd,Jc,Ja,Jg],[Ji,Jm,Jh,Jd,Jc,Ja,Jb],[Ji,Jm,Jd,Jc,Jo,Ja,Jb],[Ji,Jm,Jd,Jc,JE,Ja,Jb],[Ji,Jm,Jd,Jc,Ja,JV,Jb],[Ji,Jm,Jd,Jc,Ja,Jg],[Ji,QG,Jd,Jc,Ja,JV,Jb],[Ji,JM,Jd,Je,Jo,Ja,Jb],[Ji,JM,Jd,Je,JE,Ja,Jb],[Ji,JM,Jd,Je,Ja,JV,Jb],[Ji,JM,Jd,Je,Ja,Jg],[Ji,JC,Jd,Jc,Ja,Jb],[Ji,Vj,Jd,Je,Ja,JV,Jb],[Ji,Vl,Jc,Je,Ja,JV,Jb],[Ji,Jt,Jd,Jc,Je,Ja,Jb],[Ji,Jt,Jd,Jc,Je,Ja,Jb,Jf],[Ji,Qg,Jd,Jc,Je,Ja,Jb],[Ji,Qg,Jd,Jc,Je,Ja,Jb,Jf],[Ji,Jz,Jd,Je,Jo,Ja,Jb],[Ji,Jz,Jd,Je,JE,Ja,Jb],[Ji,Jz,Jd,Je,Ja,JV,Jb],[Ji,Jz,Jd,Je,Ja,Jg],[Ji,JH,Jd,Jc,Jo,Ja,Jb],[Ji,JH,Jd,Jc,JE,Ja,Jb],[Ji,JH,Jd,Jc,Ja,JV,Jb],[Ji,JH,Jd,Jc,Ja,Jg],[Ji,Jv,Jh,Jd,Jc,Je,Ja,Jb],[Ji,Jv,Jj,Jd,Jc,Je,Ja,Jb],[Ji,Jv,Jd,Jc,Je,Jl,Ja,Jb],[Ji,Jv,Jd,Jc,Je,Ja,Jb],[Ji,Jv,Jd,Jc,Je,Ja,Jb,Jf],[Ji,K3,Jh,Jd,Jc,Je,Ja,Jb],[Ji,K4,Jh,Jd,Jc,Je,Ja,Jb],[Ji,K4,Jd,Jc,Je,Ja,Jb],[Ji,Jh,Jj,Jc,Je,Ja,Jb],[Ji,Jh,Jj,Jc,Je,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 790) (nx := stop_x_6) (decHints stop_P 1927 [0x101873df210e83df,0x61f41d0f09d1df10,0xa63df763df891f10,0x09b1091f810863df,0x73dfb73df021814b,0xf02c2df0c2df101a,0x6c01a1f0653df190,0x101601016c010101,0x101201010120120f,0x8fcf018128f806f0,0x080888f46f08042f,0xfd8fb3f86fc0f70f,0x7bd1f13fe0fc8f2b,0xf2b1b1f017b0a0f0,0x02ba651df14101c2,0x03f0cf10bb0bb02b,0x1df1e1df100f1bb0,0xe1df1000f11f802e,0x8a1422df41803f04,0xf801922df8080d2f,0xe2fbb05a2df310e0,0xaa2dfa0f2fd2f11f,0xbb02c2df31bb0810,0x3f2b15d2df343c1f,0x0801010321f0e2fe,0x1303df01c0f070f8,0xc03dfb03df0713df,0xb21f0f2f1c1f0fda,0xd03df813df48bb0b,0x613dfe03df142b01,0xfbb0653df3130bb0,0x0808180d63df80d1,0x73dfe63dfe0f13f8,0xb0182b02b02be3f6,0x83df10bb0bbc0f07,0xf01af63dfc63df00,0xf34012bd1f802b70,0xb823df132b1a123d,0x0185d0df02b32b12,0x0188f46f0807823f,0x3c8fb3fa11df0201,0xf3f015af0107c301,0x561df02b33f10401,0x3f085ffd02b461df,0x1012b12b102bf3f3,0xfe1df06c03031030,0x0f1df02c43f052cb,0x0410101c2b31f03b,0xcd12df0cb0cb0101,0xf0e1fcb3b65fcb02,0x0f3b722df03b1c4a,0xaf101e1ff3f03b0f,0xb02ccb0103b0a1f6,0xfcb04f0cbe42df0c,0x952dfa52df0fd0f1,0x2df052be1f04f02b,0x62df0eb202cacff5,0x1f02c0fd0a462df5,0x102b102b3b0cb2bf,0x2df132b12b07f090,0xf103012b1fb12bb6,0xb01c3b01030f3075,0x82f03b75f3e2df03,0x82f10130f6f3b33f,0x17101010101304f4,0x4013f1ff6fc0f70f,0xf31f03f130101010,0x392b301039723f43,0x823df12b12b32b10,0xdf3b02b92b32b12b,0x2bd23dfc23df0e23,0x333df02b3b2b82f0,0x933df01c02b033df,0xb1cf6f0fd0a833df,0xdf643dffb03b2b02,0xaf0fbed07f02b543,0x2b012b12b12b12b4,0xb1012b12bb43df13,0x2b32b12bc43df132,0xb3153df03d1f1010,0x253df1e0f410101b,0x3e53dff53df1e0f3,0x085f10105265ff0f,0x73df039b01010251,0xb12b103d73df07bc,0x0b02f00b02b12b12,0x02f00b02f02c27f0,0x02f0602f0627f094,0xf041f76f41814606,0xb0591df418fbf4a5,0x0612df184d9f9b11,0x8034f14a22df9b08,0x32df041f814c22df,0x1f932df9b47f0148,0xf37f41f814632dfa,0x6b53f7af95f24f14,0x01453f0bcf495f01,0x37f015b5b2df314f,0x19b24f015b8b2df3,0x3df5b59b010c2df3,0xf353df27af01b013,0x3df57f180140453d,0xf9b01410753df235,0xb1553df753df453d,0x483a0df953df8af5,0x1fa5f8081a63df80,0x3df0189b014b0404,0x8a73dfb73df04b86,0x467f015bb5f0c5f4,0xb376f5b1b15b77f0,0xa7fe51df0101b101,0xe5fec01b401b87f1,0x1031740df11b87f0,0xdfcb01c1b04cb410,0x044fcbc12df04d22,0x2df3b97fe22dfd5f,0xab0df3b622df04f2,0xfd5f032df87f03b0,0xdf101010b7f1132d,0x012019bb32df05b0,0x5f01b41b0100d101,0x4b0402c0bcf5b1bd,0x11b1fbcb1b02c0ec,0x0ec10101ec1fb11b,0x011b1014c0109af1,0x1b101011b101b101,0x11b101a010101010,0x11b1a01b1201a010,0x1b01b9501b11b11b,0x1b0133df5b1b03b9,0x01b1c0ec4b0401c0,0x0fb1b01b91b03b1b,0x01fb11b11b11b97f,0x1b311b11b11b11b1,0x141f3753df9b0101,0xf141f4f43dfe43df,0xfab0df3c53dfd53d,0xb1011b10e5f11b44,0xdf04b03010b9b011,0x01301021a73dfb73,0xf2b02b4107beb0df,0x102b64f0b11df854,0x01df054f1414101b,0x0d1bec1b011b41be,0x52f611b11be7f63f,0x00b80c80b814040a,0x0242842f04140404,0x74f08d74f0eb0404,0x074f84f36f80100b,0x4f08d00b084f0b01,0x108236f00ba8d0b8,0xd14021df81041010,0x040e7f800c0be8f8,0x1df212f04bb1df08,0x1df212f041aaf0e1,0x94f0404804f7f0e1,0xb94f0b73f404852f,0x80ba4f52f852f0bd,0x1492f01873f40401,0x8018ffc0df818c4f,0xe1df100f2f5f8a82,0x404181404108f801,0xfb4f8192ffc0df81,0x11b19bd9f19b2852,0xb0480b4f5b11b184,0xb18f6b5b45bb4f41,0x18141219b1410145,0x4808484141251012,0x1b5b6b012f786b48,0x92f5bc4f6b5b45b4,0x8cd0df06b0280180,0x8f0408b040406b02,0xf868f06d840408b5,0x26f808b0180402ca,0x4daf0df04d808b02,0x2fabb408b08b51f0,0x040438f802b01df3,0xb0408b66f04a8f04,0x4b25d01df52f4048,0x6b016b8049b04048,0xf6b02806b06b06b8,0x5d05d2506b0280e4,0xb4674f0db74f0eb0,0x40405b040405b04c,0xb408b0dd0df408b0,0x848082c02c0eb044,0x4241e0df2e0df88b,0x0404840149d0e0df,0x2405e0df221df804,0x0eb06d06d07b042d,0xf408b06b052daf02,0x86b040e0df809e0d,0x1e0df80be0df442f,0xeafa0a09a2dfa404,0xd8a0a68c16fde0df,0x40404a2df301f5fc,0x4016f38fce0df08f,0x0404868db860b140,0x05b08085b017d014,0x022f808b4180805b,0x4d07d07d2508b028,0x0805b05b08085b01,0xfc8f0df0f0df8018,0x4fa4d04d0608b08b,0x94f52f8a80b80f8a,0xa60c94f6f4f40408,0xf0f4f404308652f8,0xf04040484aaf04f7,0x4860a8a860867ba2,170852880]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Ji,Jh,Jd,Jk,Jc,Ja,Jb],[Ji,Jh,Jd,Jc,Je,Jl,Ja,Jb],[Ji,Jh,Jd,Jc,Je,Jo,Ja,Jb],[Ji,Jh,Jd,Jc,Je,JE,Ja,Jb],[Ji,Jh,Jd,Jc,Je,Ja,Jg],[Ji,Jh,Jd,Jc,Je,Ja,Jg,Jb],[Ji,JW,Jd,Jc,Je,Ja,Jb],[Ji,JW,Jc,Je,Ja,JV,Jb],[Ji,JW,Jc,Je,Ja,Jb],[Ji,JW,Jc,Je,Ja,Jb,Jf],[Ji,Jp,Jd,Jc,Je,Ja,Jb],[Ji,Jp,Jc,Je,Ja,Jb],[Ji,0xaa00aa00ffffaa00,Jd,Jc,Je,Ja,Jb],[Ji,Kf,Jd,Jc,Je,Ja,Jb],[Ji,Kf,Jd,Jc,Je,Ja,Jb,Jf],[Ji,KE,Jj,Jd,Jc,Je,Ja,Jb],[Ji,Jj,Kg,Jc,Je,Ja,Jb],[Ji,Jj,Jd,Jc,Je,Jo,Ja,Jb],[Ji,Jj,Jd,Jc,Je,JE,Ja,Jb],[Ji,Jj,Jd,Jc,Je,Ja,JV,Jb],[Ji,Jj,Jd,Jc,Je,Ja,Jg],[Ji,JR,Jd,Jc,Je,Jl,Ja,Jb],[Ji,Kg,Jd,Jc,Je,Jl,Ja,Jb],[Ji,Jd,Jk,Jc,Jo,Ja,Jb],[Ji,Jd,Jk,Jc,JE,Ja,Jb],[Ji,Jd,Jk,Jc,Ja,JV,Jb],[Ji,Jd,Jk,Jc,Ja,Jg],[Ji,Jd,Vv,Je,Ja,JV,Jb],[Ji,Jd,Jc,XG,Ja,JV,Jb],[Ji,Jd,Jc,Je,J9,Jl,Ja,Jb],[Ji,Jd,Jc,Je,Jl,JU,Ja,Jb],[Ji,Jd,Jc,Je,Jl,Jo,Ja,Jb],[Ji,Jd,Jc,Je,Jl,JE,Ja,Jb],[Ji,Jd,Jc,Je,Jl,JE,Jb],[Ji,Jd,Jc,Je,Jl,Ja,JV,Jb],[Ji,Jd,Jc,Je,Jl,Ja,Jg],[Ji,Jd,Jc,Je,Jl,Ja,Jb,JP],[Ji,Jd,Jc,Je,Jl,Ja,Jb,Jx],[Ji,Jd,Jc,Je,Jl,JV,Jb],[Ji,Jd,Jc,Je,JU,Ja,Jb],[Ji,Jd,Jc,Je,JE,Ja,Jg],[Ji,Jd,Jc,Je,JE,Ja,Jb],[Ji,Jd,Jc,Je,JO,Ja,Jb],[Ji,Jd,Jc,Je,JN,Ja,Jb],[Ji,Jd,Jc,Je,JN,Jb],[Ji,Jd,Jc,Je,Ja,Kq,Jb],[Ji,Jd,Jc,Je,Ja,J7,Jb],[Ji,Jd,Jc,Je,Ja,0xff00ff00ffff0000,Jb],[Ji,Jd,Jc,Je,Ja,JV,Jg],[Ji,Jd,Jc,Je,Ja,JV,Jb],[Ji,Jd,Jc,Je,Ja,JX,Jb],[Ji,Jd,Jc,Je,Ja,JX,Jb,Jf],[Ji,Jd,Jc,Je,Ja,J1,Jb],[Ji,Jd,Jc,Je,Ja,J1,Jb,Jf],[Ji,Jd,Jc,Je,Ja,JT],[Ji,Jd,Jc,Je,Ja,JT,Jb],[Ji,Jd,Jc,Je,Ja,JZ],[Ji,Jd,Jc,Je,Ja,JZ,Jb],[Ji,Jd,Jc,Je,Ja,JI],[Ji,Jd,Jc,Je,Ja,JI,Jb],[Ji,Jd,Jc,Je,Ja,Jb,JA],[Ji,Jd,Jc,Je,Kq,Jb],[4294901930,Jn,Jd,Jc,Je,Ja,Jb],[Ks,Jn,Jd,Jc,Je,Ja,Jb],[Ks,Jr,Jd,Jc,Je,Ja,Jb],[Ks,Jh,Jd,Jc,Je,Ja,Jb],[Ks,Jd,Jc,Je,Jo,Ja,Jb],[Ks,Jd,Jc,Je,XP,Ja,Jb],[Ks,Jd,Jc,Je,Ja,0xff00ff00fffffff0,Jb],[Q7,Jd,Jc,Je,Jo,Ja,Jb],[730144484010,J2,Jd,Jc,Je,Ja,Jb,Jf],[Q8,Jd,Jc,Je,Ja,Jg,Jb],[Qa,JB,Jd,Jc,Ja,Jg,Jb],[Qa,JB,Jd,Jc,Ja,Jb,Jf],[Qn,JB,Jd,Je,Ja,Jg,Jb],[Qn,JB,Jd,Je,Ja,Jb,Jf],[QA,JB,Jd,Je,Ja,Jg,Jb],[QA,JB,Jd,Je,Ja,Jb,Jf],[Q9,JB,Jd,Jc,Ja,Jg,Jb],[Q9,JB,Jd,Jc,Ja,Jb,Jf],[0x0000aa000000aaaa,Jp,Jc,Je,Ja,Jb,Jf],[Kp,Jd,Jc,Je,Ja,Jg,Jb],[Kp,Jd,Jc,Je,Ja,Jb,Jf],[Ke,Jy,Jd,Jc,Je,Ja,Jg],[Ke,Jw,Jd,Jc,Je,Ja,Jf],[Ke,Jp,Jc,Je,Ja,Jb,Jf],[Ke,Jd,Jc,Je,Ja,Jg,JA],[Ke,Jd,Jc,Je,Ja,Jg,Jx],[Ke,Jd,Jc,Je,Ja,JT,Jf],[Ke,Jd,Jc,Je,Ja,JI,Jf],[KS,Jd,Jc,Je,Ja,JI,Jb,Jf],[KS,Jd,Jc,Je,Ja,Jb,Jf],[VS,Jd,Jc,Je,Ja,Jb,Jf],[JB,Jm,Jd,Jc,Ja,Jg,Jb],[JB,Jm,Jd,Jc,Ja,Jb,Jf],[JB,Jh,Jc,Je,Ja,Jg,Jb],[JB,Jh,Jc,Je,Ja,Jb,Jf],[JB,Jj,Jc,Je,Ja,Jg],[JB,Jj,Jc,Je,Ja,Jg,Jb],[JB,Jj,Jc,Je,Ja,Jb,Jf],[JB,Jd,Jk,Jc,Ja,Jg,Jb],[JB,Jd,Jk,Jc,Ja,Jb,Jf],[JB,Jd,Jc,Je,Jl,Ja,Jg,Jb],[JB,Jd,Jc,Je,Jl,Ja,Jb,Jf],[JB,Jd,Jc,Je,Ja,Jb,JA],[JB,Jd,Jc,Je,Ja,Jb,Jx],[0x0000aaaaff00ffaa,Jd,Jc,Je,Ja,Jb,Jf],[JG,Jn,Jh,Jc,Je,Ja,Jb,Jf],[JG,Jn,Jd,Jk,Ja,Jb,Jf],[JG,J2,Jd,Jc,Je,Ja,Jb,Jf],[JG,Jw,Jd,Jc,Je,Ja,Jf],[JG,Jr,Jd,Jk,Ja,Jb,Jf],[JG,JC,Jd,Ja,Jb,Jf],[JG,Jh,Jd,Jk,Ja,Jb,Jf],[JG,Jp,Jd,Jc,Je,Ja,Jb,Jf],[JG,Jp,Jc,Je,Ja,Jb,Jf],[JG,JR,Jd,Jk,Ja,Jb,Jf],[JG,Jd,Jk,Jo,Ja,Jb,Jf],[JG,Jd,Jk,Ja,Jb,Jf,Jx],[JG,Jd,Jc,Je,Jo,Ja,Jb,Jx],[JG,Jd,Jc,Je,JO,Ja,Jb,Jf],[JG,Jd,Jc,Je,Ja,J7,Jb,Jf],[Vb,Jd,Je,Ja,JZ,Jb,Jf],[0x0000ccccaaaaeeee,Jd,Jc,Je,Ja,Jb,Jf],[Kh,Jn,Jd,Je,Ja,Jg,Jb],[Kh,Jn,Jd,Je,Ja,Jb,Jf],[Kh,Jh,Jd,Je,Ja,Jg,Jb],[Kh,Jh,Jd,Je,Ja,Jb,Jf],[Kh,Jj,Jd,Je,Ja,Jg],[0x0000ccccff00ffcc,Jd,Jc,Je,Ja,Jb,Jf],[0x0000f0f0a0a0f0f0,Jd,Jc,Ja,JZ,Jb,Jf],[Kt,Jn,Jd,Jc,Ja,Jg,Jb],[Kt,Jh,Jd,Jc,Ja,Jg,Jb],[Kt,Jj,Jd,Jc,Ja,Jg],[JY,J2,Jd,Jc,Je,Ja,Jb,Jf],[JY,Jw,Jd,Jc,Je,Ja,Jf],[JY,Vm,Jd,Jc,Je,Ja,Jb,Jf],[JY,Jp,Jc,Je,Ja,Jb,Jf],[JY,Qu,Jd,Jc,Je,Ja,Jb,Jf],[JY,Jd,Jc,Je,JO,Ja,Jb,Jf],[JY,Jd,Jc,Je,JO,Jb,Jf],[JY,Jd,Jc,Je,Ja,JT,Jf],[JY,Jd,Jc,Je,Ja,Jb,Jf,KQ],[JY,Jd,Jc,Je,J7,Jb,Jf],[Qo,Jd,Jc,Je,Ja,Jb,Jf],[0x0000ff00aaaaffaa,Jd,Jc,Je,Ja,Jb,Jf],[Jy,Jn,Jd,Jc,Je,Jg,Jb],[Jy,Jn,Jd,Jc,Je,Jb,Jf],[Jy,Ju,Jd,Jc,Je,Jg,Jb],[Jy,Ju,Jd,Jc,Je,Jb,Jf],[Jy,JF,Jd,Jc,Ja,Jg,Jb],[Jy,JF,Jd,Jc,Ja,Jb,Jf],[Jy,Jm,Jd,Jc,Ja,Jg,Jb],[Jy,Jm,Jd,Jc,Ja,Jb,Jf],[Jy,JM,Jd,Je,Ja,Jg,Jb],[Jy,JM,Jd,Je,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 790) (nx := stop_x_6) (decHints stop_P 1741 [0xad068d84f60e83df,0xf0a4f8ad684fdaf0,0x010101c0faaf04f7,0x12f4f54f84170f41,0x063f80db6a2f64f0,0x22f08232f0280281,0xf08e4f8f0df5e0df,0xdf0bf40848080456,0x0402e0df1bf6b9e0,0x5cae2dfa3f4806b8,0x0df5c3e0df01f0df,0xdf0a01df848f6b6f,0xd0df401df5c84cf0,0x06b10898f6b8048d,0x06b40406b0faf6b1,0x232f02802810a3f4,0xcd0df51fcaf26f08,0xc74806b804b01df8,0xb78f5c93f03f0df5,0x8f5c84df0df8d4f6,0x8d01df6b804858fa,0x6b040240242f8184,0x06852f6818fcf480,0xd7b123f804103f41,0x4fc303df404fc02f,0x3bf12fabbfc0df40,0xf84a03dfc4fce0df,0xf80de0dfd11df412,0x0a32feaf81418fc4,0x303df01bb820256f,0xf016f1f4f2a03df1,0x404040438bb2bba2,0x5b043b1c040a23df,0x404045b05b040404,0x8bae0df40401df40,0xc021c0eb044b4024,0x54be0df0bf848081,0x8b01bf84044b248b,0xf192f1b254140240,0x92f1b409b489b441,0xfb4f492f1b91f404,0xb4f45b06b5b45b91,0x9d5252f98f1a5f40,0x241419ba23dfd1f8,0x61f152573f0f4f25,0x1f453df9b09b89b0,0x13f61f42553df106,0x844b406b8b48ba5f,0xf6b8b48b741fe0f4,0x06b0414084b8b032,0xf0103b63df040484,0x0d63df80806f6cb3,0x2bf06f6cb3fc63df,0xdff63dfd63df028f,0x42f80810baf6c111,0x86f8bdd8f0280280,0xfbd0280280781082,0x210a3f1404040886,0x8bfc42f840121010,0x2f0ce8f404049d40,0x8e8f4043080b36f5,0xeca2a2814a0d11df,0x410963df1a0ca01f,0x01010140483bf202,0xf88f0176f1b7011b,0xf017b0101121dfc7,0xbc8fd7f8b3f02b46,0x863df084b861f012,0x018484b61f44b09b,0x04b08044b84b82d8,0x83fb8fa01df083df,0x080c08108bd911df,0x40404f8f00c0f8f1,0x8f1040248b521df0,0x40401046f8f0db0f,0x408b0421df404040,0x1026010bb404149d,0x21df721df1873df2,0x121d6f2b4d2bed86,0xdf2b1c2f2b105f1d,0x1212b4d2b02b1b21,0x12b171f2b1a21df0,0x2b151b2feb7dfd2b,0x1c21dffd1fd0105f,0x1df2b15107dfd2b0,0x6d2bfd1fd16d01a2,0xd1b1f2b12b61eb2b,0x2b6d2b02b1131dfe,0x2b12b1b2f2b12b61,0x360df6171fed5ded,0x2b01231dfed1ed01,0x1ed14d0106105ded,0x14378f2df435c340,0xf1201260214a0f14,0x54f4bf6bf531df09,0x1df15f1212012602,0xb11bbb1b54f5bf93,0x7012df5bbb411b11,0xdf435c3438400f41,0xb4b4a0f1414378f2,0x14b9d4b2d12d14bb,0x101b109d4b02d04b,0xb302d034b0210ec0,0x19fd31df096f4b04,0x31df32041df0396f,0xdf0210101019f10e,0xd2b4360df2b01141,0xdf621df662df4bff,0x41dfeb2c2beb0062,0x541df2b8bffdeb42,0xdfcb5bf02b402b2c,0x02b02b7bf02c0162,0x41dfc0f70f17102c,0xe41df241dfc41dfa,0xfd41df9bf101764f,0x131df2b7bbb64f7b,0x2b231dfedc21dfeb,0xa13df531df1b21df,0x41dfed2bedeb2b7b,0x1df2bbb7b641df19,0xb2b1edbbeb18bff4,0xf2bedfd2b4351dfb,0x41df7bbbab13df09,0xb29fed2bfd741dfa,0x2b12bbb12b051dfb,0x7bc13df15f2bedfd,0xa6f12b1a841df9bf,0x21dfd21df2b42bbb,0x721dfa33df6bffdf,0xeb4c41dfeb0433df,0xf2beb2b1cf41df2b,0xfe21df2b401c451d,0x33df3b931df0031d,0xd2b02bd41dfeb2b5,0xd1f19f10252b1c0f,0xfb6f051df1a41df2,0x109bf2130252551d,0x1df29fe41df17b18,0x51df541df451df35,0x6f70a6f17b18b6f5,0xf1dd1df010ec010b,0xd1dfba1df39f0ba9,0xb01d639fb9f0babe,0xa1df10b39fab4040,0xb802df951df42109,0x1df981f947f02df5,0xdf8b332dfc51dfb5,0x61df9ab4822df522,0x98b02661df261df1,0x2df2487ff3fd51df,0x01d01de82df2ab97,0x0061df2f51dfab02,0xc2df8c2df62d51df,0x9ffd2df6dd2dfabb,0x1df6ab404601d0b3,0xf1633fab639fabf5,0xc9021ee2df04dc2d,0xf19cc2df1161df99,0xf99c979f2df46f2d,0x40923dfccab4261d,0xdf5b323df40cc040,0xb951dfa4061df043,0x0361dfb51df45b05,0x1df343df0243df4b,0x63df1173df04b436,0xe51dfc51df361df5,0x461df106c12273df,0x0163df1bdabf45f0,0xb1eb2b120561df91,0x02c7f12beb2b1ed2,0x0b10b012b1fd012b,0x10b10b7a61df10b1,0xb17b61df10b0210b,0x1961df6161616160,0x2b2f261616061616,0x2fbb761df1bbf2eb,0xc010bb3dbb961dfb,0x1ed1ed01ed2b010e,0x7171df10b10b10b0,0x1df616161616010b,0x61df5bb5d6f50107,0x71dfd6fbbe61df1f,0x5b16c1010bb3dbb0,0x5b45b875b9b702df,0x5c3101084e40df6b,0x01041437af2df49b,0x40df3371df210101,0xc740df35f06c06c7,0xb16c3740df271df6,0x101011b101b11b11,0x0df3a50df0bd3bd3,0x12120126021bd3c6,0xf671df471df571df,0x50df2b12bedfd2d7,0x1df691df12b12b1c,0xf791dfe7f771df97,0x9b12e7f871dfa71d,0xd1b11b141b11bec1,0x91df10d1b0d10210,0x1b210d10210d10d8,0x52df04bf0d10d10d,0xc1b2af1bcbf2c1b5,0x1bf71df771df49fe,0xf05bf1b2c1bcbf2c,0x1b4bc6f1b41b652d,0x71dfe71dfec1b2af,0xc12af1ecc6f2c1b8,0x1ec1ec991df1ec1e,0x1ec1ec1ec1ec12af,236]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Jy,Jz,Jd,Je,Ja,Jg,Jb],[Jy,Jz,Jd,Je,Ja,Jb,Jf],[Jy,JH,Jd,Jc,Ja,Jg,Jb],[Jy,JH,Jd,Jc,Ja,Jb,Jf],[Jy,Jh,Jd,Jc,Je,Jg,Jb],[Jy,Jh,Jd,Jc,Je,Jb,Jf],[Jy,Jj,Jd,Jc,Je,Ja,Jg],[Jy,Jj,Jd,Jc,Je,Ja,Jg,Jb],[Jy,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Jy,Jd,Jk,Jc,Ja,Jg,Jb],[Jy,Jd,Jk,Jc,Ja,Jb,Jf],[Jy,Jd,Jc,Je,Jl,Ja,Jg,Jb],[Jy,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Jy,Jd,Jc,Je,Jl,Jg,Jb],[Jy,Jd,Jc,Je,Jl,Jb,Jf],[Jy,Jd,Jc,Je,Ja,Jb,JA],[Jy,Jd,Jc,Je,Ja,Jb,Jx],[Qb,Jv,Jj,Jd,Jc,Je,Ja,Jf],[Qb,Jh,Jj,Jc,Je,Ja,Jf],[VU,Jd,Jc,Je,Ja,Jb,Jx],[0x000a000a0a0a0a0a,J2,Jd,Jc,Je,Ja,Jb,Jf],[VV,JC,Jd,Jc,Ja,Jb,Jf],[VX,J2,Jd,Jc,Je,Ja,Jb,Jf],[Ka,Jm,Jj,Jd,Jc,Ja,Jb,Jf],[Ka,Jm,Jd,Jc,Ja,Jb,Jf],[Ka,Jt,Jd,Jc,Je,Jb,Jf],[Ka,Jj,Jd,Jk,Jc,Ja,Jb,Jf],[Ka,Jj,Jd,Jc,Je,Ja,Jg],[Ka,Jj,Jd,Jc,Je,Ja,Jg,Jb],[Ka,Jd,Jk,Jc,Ja,Jb,Jf],[Ka,Jd,Jc,Je,Ja,Jg,Jb],[Ka,Jd,Jc,Je,Ja,Jb,Jf,Kk],[Ku,J2,Jd,Jc,Je,Ja,Jb,Jf],[Ku,Jw,Jd,Jc,Je,Ja,Jb,Jf],[Ku,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Ku,Jd,Jc,Je,Ja,Jb,Jf],[VY,Jn,Jd,Jc,Je,Ja,Jb,Jf],[VZ,J8,Jd,Jc,Je,Ja,Jb,Jf],[0x00aa00a000aa00a0,KK,Jd,Jc,Je,Ja,Jb,Jf],[Jn,V0,Jd,Jc,Je,Ja,Jb,Jf],[Jn,QC,Jd,Jc,Je,Ja,Jb,Jf],[Jn,Qc,Jd,Jc,Je,Ja,Jb,Jf],[Jn,Jw,Jd,Jc,Je,Ja,Jb,Jf],[Jn,Jm,Jh,Jc,Ja,Jb,Jf],[Jn,Jm,Jd,JJ,Ja,Jb,Jf],[Jn,Jm,Jd,Jc,Jl,Ja,Jb,Jf],[Jn,Jm,Jd,Jc,Jo,Ja,Jb,Jf],[Jn,Jm,Jd,Jc,Ja,JX,Jb,Jf],[Jn,Jm,Jd,Jc,Ja,K7,Jb,Jf],[Jn,Jm,Jd,Jc,Ja,Jg,Jb],[Jn,Jm,Jd,Jc,Ja,Jg,Jb,Jf],[Jn,J4,Jh,Jc,Je,Ja,Jb,Jf],[Jn,Jh,Jk,Jc,Ja,Jb,Jf],[Jn,Jh,JJ,Jc,Je,Ja,Jb,Jf],[Jn,Jh,Jc,Je,Ja,Jg,Jb],[Jn,Jh,Jc,Je,Ja,Jb,J6,Jf],[Jn,Jh,Jc,Je,Ja,Jb,Jf,Q3],[Jn,Jh,Jc,Je,Ja,Jb,Jf,Q4],[Jn,Jd,Jk,JS,Ja,Jb,Jf],[Jn,Jd,Jk,Vw,Ja,Jb,Jf],[Jn,Jd,Jk,Jc,Jl,Ja,Jb,Jf],[Jn,Jd,Jk,Jc,Jo,Ja,Jb,Jf],[Jn,Jd,Jk,Jc,Ja,JX,Jb,Jf],[Jn,Jd,Jk,Jc,Ja,K7,Jb,Jf],[Jn,Jd,Jk,Jc,Ja,Jg,Jb],[Jn,Jd,Jk,Jc,Ja,Jg,Jb,Jf],[Jn,Jd,J5,Je,Ja,Jb,Jf],[Jn,Jd,Jc,Je,Jl,Ja,Jg,Jb],[Jn,Jd,Jc,Je,JQ,Ja,Jb,Jf],[Jn,Jd,Jc,Je,Kc,Ja,Jb,Jf],[Jn,Jd,Jc,Je,JE,Ja,Jb,Jf],[Jn,Jd,Jc,Je,QQ,Ja,Jb,Jf],[Jn,Jd,Jc,Je,QS,Ja,Jb,Jf],[Jn,Jd,Jc,Je,Qy,Ja,Jb,Jf],[Jn,Jd,Jc,Je,Ja,JX,Jg,Jb],[Jn,Jd,Jc,Je,Ja,VD,Jb,Jf],[Jn,Jd,Jc,Je,Ja,XZ,Jb,Jf],[Jn,Jd,Jc,Je,Ja,VE,Jb,Jf],[Jn,Jd,Jc,Je,Ja,Jb,0xffff00aa00000000],[Jn,Jd,Jc,Je,Ja,Jb,VF],[Jn,Jd,Jc,Je,Ja,Jb,VI],[Jn,Jd,Jc,Je,Ja,Jb,VJ],[Jn,Jd,Jc,Je,Ja,Jb,Kz],[Jn,Jd,Jc,Je,Ja,Jb,KX],[Jn,Jd,Jc,Je,Jg,Jb,JA],[Jn,Jd,Jc,Ja,Jg,Jb,Ky],[Jn,Jd,Jc,Ja,Jb,Ky,Jf],[Jn,Jd,Je,Ja,Jg,Jb,K8],[QB,Jd,Jc,Je,Qy,Ja,Jb,Jf],[QB,Jd,Jc,Je,Ja,Jb,Jf],[Vc,Jd,Jc,Je,QS,Ja,Jb,Jf],[Vc,Jd,Jc,Je,Ja,Jb,Jf],[Vd,Jd,Jc,Je,QQ,Ja,Jb,Jf],[Vd,Jd,Jc,Je,Ja,Jb,Jf],[KZ,Jd,Jc,Je,JE,Ja,Jb,Jf],[KZ,Jd,Jc,Je,Ja,Jb,Jf],[J2,Jm,Jd,Jc,Ja,Jb,Jf],[J2,Kj,Jd,Jc,Je,Ja,Jb,Jf],[J2,J4,Jd,Jc,Je,Ja,Jb,Jf],[J2,Jh,Jc,Je,Ja,Jb,Jf],[J2,Jd,Jk,Jc,Ja,Jb,Jf],[J2,Jd,JS,Jc,Je,Ja,Jb,Jf],[J2,Jd,JJ,Jc,Je,Ja,Jb,Jf],[J2,Jd,Jc,Je,Jl,Ja,Jb,Jf],[J2,Jd,Jc,Je,Ja,Jb,J6,Jf],[V0,Jd,Jc,Je,Ja,Jb,Jf],[QC,Jd,Jc,Je,Ja,Jb,Jf],[QD,Jd,Jc,Je,Kc,Ja,Jb,Jf],[QD,Jd,Jc,Je,Ja,Jb,Jf],[KT,Jd,Jc,Je,JQ,Ja,Jb,Jf],[KT,Jd,Jc,Je,Ja,Jb,Jf],[V1,JD,Jd,Jc,Je,Ja,Jb,Jf],[0x00aaaaaa0000aaaa,Jd,Jc,Je,Ja,Jb,Jf],[0x00aaaaaa00aa00aa,Jd,Jc,Je,Ja,Jb,Jf],[JD,J3,Jd,Jc,Je,Ja,Jb,Jf],[JD,Jm,Jd,Jc,Jl,Ja,Jb,Jf],[JD,Jm,Jd,Jc,Ja,Jb,Jf],[JD,Jv,Jh,Jc,Je,Ja,Jb,Jf],[JD,Jv,Jj,Jc,Je,Ja,Jb,Jf],[JD,Jv,Jc,Je,Jl,Ja,Jb,Jf],[JD,Jv,Jc,Je,Ja,Jb,Jf],[JD,Jh,Jc,Je,Jl,Ja,Jb,Jf],[JD,Jh,Jc,Je,Ja,Jb,Jf],[JD,Jj,Jc,Je,Jl,Ja,Jb,Jf],[JD,Jj,Jc,Je,Ja,Jb,Jf],[JD,Jd,Jk,Jc,Jl,Ja,Jb,Jf],[JD,Jd,Jk,Jc,Ja,Jb,Jf],[JD,Jd,Jc,Je,J9,Ja,Jb,Jf],[JD,Jd,Jc,Je,Jl,Ja,Jg,Jb],[JD,Jd,Jc,Je,Jo,Ja,Jb,Jf],[JD,Jd,Jc,Je,Ja,XY,Jb,Jf],[JD,Jd,Jc,Je,Ja,Jg,Jb],[JD,Jd,Jc,Je,Ja,Jg,Jb,Jf],[JD,Jd,Jc,Je,Ja,Jb,Jf,Q0],[JD,Jd,Jc,Je,Ja,Jb,Jf,JP],[Ve,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Qc,Jd,Jc,Je,Ja,Jb,Jf],[V2,Jd,Jc,Je,Ja,JX,Jb,Jf],[0x00aaffff00aa00aa,Jd,Jc,Je,Ja,Jb,Jf],[K0,Jd,Jc,Je,JO,Jb,Jf],[V3,Jd,Jc,Je,JO,Ja,Jb,Jf],[0x00cc00ccaaeeaaee,Jd,Jc,Je,Ja,Jb,Jf],[Ju,Jw,Jd,Jc,Je,Ja,Jb,Jf],[Ju,Jm,Jj,Jd,Jc,Ja,Jf],[Ju,Jm,JR,Jd,Jc,Ja,Jb,Jf],[Ju,Jm,Jd,Jc,Jl,Ja,Jf],[Ju,Jm,Jd,Jc,Jo,Ja,Jb,Jf],[Ju,Jm,Jd,Jc,Ja,QT,Jb,Jf],[Ju,Jm,Jd,Jc,Ja,Jb,Jf,K9],[Ju,JC,Jd,Jc,Ja,Jb,Jf],[Ju,Jt,Jj,Jd,Jc,Je,Jf],[Ju,Jt,Jd,Jc,Je,Jb,Jf],[Ju,Vp,Jd,Jc,Je,Ja,Jb,Jf],[Ju,Jj,Jd,Jk,Jc,Ja,Jf],[Ju,Jj,Jd,Jc,Je,Ja,Jg],[Ju,Jj,Jd,Jc,Je,Ja,Jf,Kk],[Ju,JR,Jd,Jk,Jc,Ja,Jb,Jf],[Ju,Kg,Jd,Jc,Je,Ja,Jb,Jf],[Ju,Jd,Jk,Jc,Jl,Ja,Jf],[Ju,Jd,Jk,Jc,Jo,Ja,Jb,Jf],[Ju,Jd,Jk,Jc,Ja,QT,Jb,Jf],[Ju,Jd,Jk,Jc,Ja,Jb,Jf,K9],[Ju,Jd,Jc,Je,Jl,Ja,Jg],[Ju,Jd,Jc,Je,Jl,Ja,Jf,JP],[Ju,Jd,Jc,Je,JE,Ja,Jb,Jf],[Ju,Jd,Jc,Je,JE,Jb,Jf],[Ju,Jd,Jc,Je,Ja,Jb,Jf,Kk],[Ju,Jd,Jc,Je,Ja,Jb,Jf,JP],[Ju,Jd,Jc,Je,Jg,Jb,JA],[J0,Jd,Jc,Je,JO,Ja,Jb,Jf],[J0,Jd,Jc,Je,Ja,Jb,Jf],[QE,Jd,Jc,Je,Ja,Jb,Jf],[Jw,JF,Jd,Jc,Ja,Jb,Jf],[Jw,Jm,Jd,Jc,Ja,Jb,Jf],[Jw,J4,Jd,Jc,Je,Ja,Jf],[Jw,JM,Jd,Je,Ja,Jb,Jf],[Jw,Jz,Jd,Je,Ja,Jb,Jf],[Jw,JH,Jd,Jc,Ja,Jb,Jf],[Jw,Jh,Jd,Jc,Je,Ja,Jb,Jf],[Jw,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Jw,Jj,Jd,Jc,Je,Ja,Jf],[Jw,Jd,Jk,Jc,Ja,Jb,Jf],[Jw,Jd,JJ,Jc,Je,Ja,Jf],[Jw,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Jw,Jd,Jc,Je,Jl,Ja,Jf],[Jw,Jd,Jc,Je,Ja,Jb,Jx],[Jw,Jd,Jc,Je,Ja,J6,Jf],[0x00ff0000ffffff00,Jd,Jc,Je,Ja,Jb,Jf],[V4,Jd,Jc,Je,Ja,Jb,Jf],[Jr,KC,Jz,Jd,Ja,Jb,Jf],[Jr,KC,Jd,Jc,Ja,Jb,Jf],[Jr,Jm,Jz,Jd,Ja,Jb,Jf],[Jr,Jm,Jj,Jd,Jc,Ja,Jb,Jf],[Jr,Jm,Jd,JJ,Ja,Jb,Jf],[Jr,Jm,Jd,Jc,Jl,Ja,Jb,Jf],[Jr,JC,Jd,Jc,Ja,Jb,Jf],[Jr,Jt,Jj,Jd,Jc,Je,Jb,Jf],[Jr,Jt,Jd,Jc,Je,Jb,Jf],[Jr,QK,Jz,Jd,Ja,Jb,Jf],[Jr,Jz,Jd,Jk,Ja,Jb,Jf],[Jr,Jj,Jd,Jk,Jc,Ja,Jb,Jf],[Jr,J8,Jd,Jc,Je,Ja,Jb,Jf],[Jr,KK,Jd,Jc,Je,Ja,Jb,Jf],[Jr,Kg,Jd,Jc,Je,Ja,Jb],[Jr,Jd,Jk,JS,Ja,Jb,Jf],[Jr,Jd,Jk,Jc,Jl,Ja,Jb,Jf],[Jr,Jd,J5,Je,Ja,Jb,Jf],[Jr,Jd,Qw,Jc,Ja,Jb,Jf],[Jr,Jd,Jc,Je,JQ,Ja,Jb,Jf],[Jr,Jd,Jc,Je,Kc,Ja,Jb,Jf],[Jr,Jd,Jc,Je,JE,Ja,Jb],[Jr,Jd,Jc,Je,Ja,JT,Jb],[Jr,Jd,Jc,Je,Ja,JZ,Jb],[Jr,Jd,Jc,Je,Ja,Jb,KP],[Jr,Jd,Jc,Je,Ja,Jb,Kz],[Jr,Jd,Jc,Je,Ja,Jb,KX],[0x00ff00ff000000aa,Jd,Jc,Je,Ja,Jb,KP],[0x00ff00ff000000cc,Jd,Jc,Je,Ja,Jb,Kz],[Ki,Jd,Jc,Je,Ja,Jb],[V5,Jd,Jc,Je,Kc,Ja,Jb,Jf],[V6,Jd,Jc,Je,KN,Ja,Jb,Jf],[0x00ffaaff0000aaaa,Jd,Jc,Je,Ja,Jb,Jf],[Vg,Jd,Jc,Je,JQ,Ja,Jb,Jf],[K2,Jd,Jc,Je,Ja,Jb,Jf],[Qd,Jd,Jc,Je,Jl,Ja,Jf],[Qd,Jd,Jc,Je,Ja,Jf],[J3,JF,Jd,Jc,Jl,Ja,Jb,Jf],[J3,Jm,Jd,Jc,Jl,Ja,Jb,Jf],[J3,JM,Jd,Je,Jl,Ja,Jb,Jf],[J3,Jz,Jd,Je,Jl,Ja,Jb,Jf],[J3,JH,Jd,Jc,Jl,Ja,Jb,Jf],[J3,Jv,Jd,Jc,Je,Ja,Jb,Jf],[J3,Jd,Jk,Jc,Jl,Ja,Jb,Jf],[Vh,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Vh,Jd,Jc,Je,Ja,Jb,Jf],[KC,JC,Jd,Ja,Jb,Jf],[KC,Jz,Jd,Jo,Ja,Jb,Jf],[KC,Jd,Jc,Jo,Ja,Jb,Jf],[QF,Jp,Jc,Je,Ja,Jb,Jf],[QF,Jp,Jc,Ja,Jb,Jf],[0x0a000a00ff00ff00,JF,Jd,Jc,Ja,Jb,Jf],[JF,Jp,Jc,Je,Ja,Jb,Jf],[JF,Jp,Jc,Ja,Jb,Jf],[JF,Jd,Jc,J9,Jl,Ja,Jb,Jf],[JF,Jd,Jc,Jl,Jo,Ja,Jb,Jf],[JF,Jd,Jc,Jl,Ja,Jb,Jf,JP],[JF,Jd,Jc,JU,Ja,Jb,Jf],[JF,Jd,Jc,Jo,Ja,Jb,Q1],[JF,Jd,Jc,JE,Ja,Jb,Jf],[JF,Jd,Jc,XS,Ja,Jb,Jf],[JF,Jd,Jc,Ja,Jg,Jb,JA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 790) (nx := stop_x_6) (decHints stop_P 2017 [0x1b11b11b11be83df,0x11b11b11b11b11b1,0xb11b11b11b11b11b,0x1b11b11b11b11b11,0xdbf1711b11b12af1,0xfa81df781df881df,0xf981df59f1763f49,0xf1a063fe71dfb81d,0xdf1b1260217b531d,0xdfc81df781df1481,0xdbf120a09f1a0f71,0x0301d81df1b881df,0xbf981df159f2115f,0x69f1cec1bf13dfa6,0xfa81df2af281df1b,0xc1b1c1bc81df971d,0xdf1b1c1b69f1c1be,0x1b4ec1b023dfa931,0xec381df1b3bf81df,0x1cec1ba71dfb81df,0x9b25ffbf11bf81df,0x391df1591df211b1,0xbec1b11b4b25f49b,0xd81dfb71dfdbf0d1,0xf1211b9b1ebf9b1b,0xf59f0d1bec1b391d,0x1b9b291df11bc71d,0xbf25fcbf69f12181,0x91dfc6ff81df170f,0x030b80fdf2dffbf3,0xa91df1070160a7b1,0x01d023b0ddfb104d,0x91df0b3bc82df03b,0xf3cd91df6041d3bc,0x0be91dfa8d0bf60d,0xb3bcb4040bcb0bcb,0x4ca3ca2dfa30b8dc,0xf91dfa0b8d3c2ada,0xd10260bf2df180f1,0xf6e91dff91df1a18,0x040b3b0b03b0ba80,0x8d10c10b18d0b3b4,0x14573dfcf2df810b,0xfbb4212df812df10,0x4bb2a1df2cf10412,0x105a1df12cf02602,0x1cf4a1df79f00fbb,0x7a1df40b0112fbb8,0x0b68a1df0ba8d618,0xdfdd1df0b800c8da,0x0df10312df404ba1,0x9fab3b0d42dfcb67,0xb89f0b74f99f02f8,0x9fab0ab4040b00ba,0xcbd42df0b0a0b8d8,0xdf4eb99f27f0b040,0xc370df0b621df862,0x1dfea1df0b99feb0,0x0b0404a62dfcb077,0xb0871dfcb0beb0b0,0xab3b02e2df3b3cfa,0x89f84fc3f39fab3b,0x0899fc3f4e2df17b,0x6e2df80f8f5e2df1,0x03b0b03b9090b03b,0x0b001f50b3b9090b,0xb03b0b3c2e2df090,0x370dfebc3f3b0900,0x8d721dfc33df400b,0x0beb4b1df0bc3feb,0xdf3b20971df2b1df,0x3b0b05b1df404e33,0xb0c0bdb3cf0a71df,0xc0b3cfe9f9090b00,0xf124e2df0b9fa1a0,0x0ba0b16e2df25e2d,0x010b10ba0b1010b1,0xb00b1010b10b00b1,0x1a9f00ba9f010b10,0x17183df10b800b08,0xc12418ea1df2b1df,0x10c02010b0c10b10,0xeb18d1370df10c0b,0xb6b1df6b1df00b01,0x0c050f00b7b1df00,0xdf00b0400c8b1df0,0x30fbb0480400b9b1,0xf40bb1df8ab1df01,0x0762df21cf02d91d,0x2523bfb02c5cf4cf,0xfeb1df79f10c1df0,0x3df24a1df04f7f4c,0x1dffb1dfeb1df0b3,0x242fb1df10201c95,0xaa1df201010105cf,0x1df0af4040400b01,0xf1010ba0b1c1df1c,0xf3c0b0c0b2c1df0a,0x10ba0b6cf5c1df6c,0x6c1df0b4c1df3c10,0x47c1df3d1df00b3c,0x4a0f1434fc436b43,0xdf1fb310b10ba0b1,0xb9c1df3d1df3c732,0x4040ba3c9c1df0bc,0xb0b8dac1df3c0c3c,0x2d1df3acc1df30bc,0xfdc1dffc1dfbc1df,0xdf0d1dfec1dfbc1d,0x037c37c94fc9f9c1,0x1dfac1df4d1df37c,0x1df3dc1df7ca4f5d,0x0b3ec1dfa7c47c6d,0xf3c7d1df8d1df0b3,0xb3c0d1df3b0b0d1d,0x4d1df3c4040ba3c0,0xb0c0b3c00b3b8d0b,0xf80f18c1dfc71df0,0xc1df0b1016d1dfc9,0x9f0b0c0b3cd0f108,0x0f119f0180f0bdbc,0xc0b7d1df8d5d1df8,0x3f1b71dfad1df0b0,0xb3c8d1df101010b7,0xdf73fc71df30b0c0,0x9d1df309b03107c1,0xd1dfbd1df13fb252,0x1df3c1010ba0b3cc,0xf100b3ced1df0bdd,0x6c010b10ba0beb0d,0x302b06c1fd1df010,0x62fcb0cb15b89b2b,0x040425cbacb525cb,0xcb1b5cb1b25cb525,0x0882df3b03b4cb25,0x3b23b260f03b23b2,0x3a311fa4c3a323b2,0xc409b0f5f08fa4ca,0xba3b25b0f3b03b1c,0xdf17b180f17b1523,0x3df10121a1212bf2,0xf800f03bcc404a01,0x905253b3c3b11e1d,0x143b1b03b0943b1b,0x01d9f81b0121219b,0x46b5b45b08d9f41b,0xb01373df01cf2df0,0x1814b2d12d9b14b9,0x271df800f101014b,0xe1df26c0260200f1,0xe1df00f117f0810b,0xdfabf9e1df5e1df8,0xf6cae1df6e1dfee1,0xce1df1de1df8371d,0xdf31000f1260206f,0x5d0df16cfe1df0f1,0x5b106b0d20200f6b,0x5d86b5f1df900f6b,0xb41b81f26b01cf6b,0xf7cf6f1df45b81f5,0xf5b6b5b2c9f1df8c,0x95b6b81f95b9c02d,0x04ec81f00f4af1df,0x4bf1df81f00f45b1,0x7d01b5b00f5b46d8,0x8102df5b00f5b45b,0x5b4d01b5b00f5b7d,0x8202df5b00f81f6b,0xf849cf79f0105b4d,0x812df5b400f1402d,0x8400f1c4fbbff1df,0xdf602df9cf941c4f,0x00f002dfef1dfdf1,0x86f1df502df402df,0xb41b6b81f404a1df,0x5b502df81fcf1df5,0xb02dfa02dfb51df4,0xcf94981f9494741c,0x4612df5b0d02df47,0x2df92f8424292f9b,0xf1df202dfbf1df10,0xcfa02df8c1df9cf5,0x1df18e02df9b5b98,0x1dfb02df4f1df81f,0x12dfc51dfd02df9f,0x412df512dfaf1df7,0x12df902df981f96b,0x435b05b147712df1,0xf5b41b90aa1df5b3,0x8b08b0a12df46b81,0x98bac98bf32dfcb0,0x8b042df0908b09cb,0x08b08b09cb6b06b0,0xb98bac98b642dfcb,0x052df942dfa4209c,0x12dfcb09860dfcb2,0xf6bab48bac62f04b,0xc6b08b5252df152d,0x2df3c25d5fe1f49a,0xf672df060f044b35,0xdf23b23b782df060,0xdf03bf12df03bb82,0xfb92df3060f3bd51,0x3992dfd2f4c0f92d,0x2df34c2a2df0a2df,0xb12df222df34c032,0xb08b02b2df938f4c,0xf12df03b8b0b2df3,0x2df3b08b093b8b3b,0x43b03b8b06b2df4b,0xdfccfa409f12df3b,0x3b903b20703dfde2,0xdc2dfab0f04222df,0x0f0122df152ee2df,0xe2dffc2dfa522df5,0x8480940022df152f,0x3df1f2df3bab9401,0xc8b03b43b98b0274,0x904b5843df2f2df3,0x3f2df0f2df9e9f90,0xf8b6b08b292943df,0x97f6b8b4af6be12d,0x8b0a43df4f2df3b0,0x3c093b6b3b03b8b0,0xf01822df4b26f2df,0x408014b257f2df0a,0xfd53dff43df14048,0x10c12df622dfc53d,0xfe53dff53df17b10,0xf2df040d12df722d,0x2df04098040248b8,0xf040104040248b9f,0x40104840248baf2d,0x048040248bbe2df0,0x04040248bce2df04,0xb91df10100e1df34,0xf821df4f1df2f1df,0xd22dff22df03f43d,0xdf3be51df0032df3,0x77f14b23e22df132,0x8b34067f407c2df3,0xb54a0f3438b348b3,0xdc2df0b5f4232df4,0x5af955f98b4b955f,0x2df1236a7f4332df,0xf432df1233a0df53,0x3f44b595f1012372,0x24f1037f1014f105,0x414b7af940a1f4c0,0x5434348b4b8b38af,0xc202e32df023b202,0x5b05b09cb5b05b0d,0x19c99c96b39c6bcb,0x35f2dfd32df99c6b,0x0d4f5d399c6b936b,0x109096b39c30d00d,0xf2df042df09c5d6b,0xd0df5d306b936b34,0x5f1df0d252283dfc,0x5f1df2100d1242df,0x56b236b8b10242df,0x6b093b6b5d3906b0,0xb06b86b06b0906b0,0x1819d101219d14b6,157]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[JF,Jd,Jc,Ja,Jg,Jb,Jx],[JF,Jd,Jc,Ja,JT,Jb,Jf],[JF,Jd,Jc,Ja,JI,Jb,Jf],[JF,Jd,Ja,Jg,Jb,K8],[0x0aff0aff0a0a0a0a,Jd,Jc,Ja,Jb,Jf],[Jm,Jt,Jd,Jc,Ja,Jb,Jf],[Jm,Qg,Jd,Jc,Ja,Jb,Jf],[Jm,Jz,Jd,Jo,Ja,Jb,Jf],[Jm,Jv,Jh,Jd,Jc,Ja,Jb,Jf],[Jm,Jv,Jj,Jd,Jc,Ja,Jb,Jf],[Jm,Jv,Jd,Jc,Jl,Ja,Jb,Jf],[Jm,Jv,Jd,Jc,Ja,Jb,Jf],[Jm,K3,Jh,Jd,Jc,Ja,Jb,Jf],[Jm,Jh,Jj,Jc,Ja,Jb,Jf],[Jm,Jh,Jd,JJ,Ja,Jb,Jf],[Jm,Jh,Jd,Jc,Jl,Ja,Jb,Jf],[Jm,Jh,Jd,Jc,Jo,Ja,Jb,Jf],[Jm,Jh,Jd,Jc,Ja,Jg,Jb],[Jm,Jh,Jd,Jc,Ja,Jg,Jb,Jf],[Jm,Jp,Jd,Jc,Ja,Jb,Jf],[Jm,Jp,Jc,Ja,Jb,Jf],[Jm,Kf,Jd,Jc,Ja,Jb,Jf],[Jm,KE,Jj,Jd,Jc,Ja,Jb,Jf],[Jm,Jj,Jd,Jc,Jo,Ja,Jb,Jf],[Jm,Jj,Jd,Jc,Ja,Jg],[Jm,Jj,Jd,Jc,Ja,Jg,Jf],[Jm,JR,Jd,JJ,Ja,Jb,Jf],[Jm,JR,Jd,Jc,Jl,Ja,Jb,Jf],[Jm,Xz,Jd,Ja,Jb,Jf],[Jm,Jd,JJ,Jo,Ja,Jb,Jf],[Jm,Jd,JJ,Ja,Jb,Jf,Jx],[Jm,Jd,Jc,J9,Jl,Ja,Jb,Jf],[Jm,Jd,Jc,Jl,Jo,Ja,Jb,Jf],[Jm,Jd,Jc,Jl,Ja,Jb,Jf,JP],[Jm,Jd,Jc,Jl,Ja,Jb,Jf,Jx],[Jm,Jd,Jc,JU,Ja,Jb,Jf],[Jm,Jd,Jc,Jo,Ja,Jb,Jx],[Jm,Jd,Jc,JE,Ja,Jb,Jf],[Jm,Jd,Jc,JO,Ja,Jb,Jf],[Jm,Jd,Jc,Ja,J7,Jb,Jf],[Jm,Jd,Jc,Ja,JV,Jb,Jf],[Jm,Jd,Jc,Ja,JX,Jb,Jf],[Jm,Jd,Jc,Ja,J1,Jb,Jf],[Jm,Jd,Jc,Ja,Jg,Jb,JA],[Jm,Jd,Jc,Ja,Jg,Jb,Jx],[Jm,Jd,Jc,Ja,JT,Jb,Jf],[Jm,Jd,Jc,Ja,JZ,Jb,Jf],[Jm,Jd,Jc,Ja,JI,Jb,Jf],[Jm,Jd,Jc,Ja,Jb,JA,Jf],[Kj,Jp,Jc,Je,Ja,Jb,Jf],[Kj,Jd,Jc,Je,JO,Ja,Jb,Jf],[Kj,Jd,Jc,Je,JO,Jb,Jf],[Kj,Jd,Jc,Je,J7,Jb,Jf],[0x0f000f00afaaafaa,Jd,Jc,Je,Ja,Jb,Jf],[J4,Jp,Jd,Jc,Je,Ja,Jb,Jf],[J4,Jp,Jc,Je,Ja,Jb,Jf],[J4,Jd,Jc,Je,Jo,Ja,Jb,Jx],[J4,Jd,Jc,Je,JO,Ja,Jb,Jf],[J4,Jd,Jc,Je,Ja,J7,Jb,Jf],[Qe,JR,Jd,Jc,Ja,Jb,Jf],[Qe,Jd,Jc,Jo,Ja,Jb,Jf],[Xa,Jp,Je,Ja,Jb,Jf],[JM,Jp,Je,Ja,Jb,Jf],[JM,Jd,Je,J9,Jl,Ja,Jb,Jf],[JM,Jd,Je,Jl,Jo,Ja,Jb,Jf],[JM,Jd,Je,Jl,Ja,Jb,Jf,JP],[JM,Jd,Je,JU,Ja,Jb,Jf],[JM,Jd,Je,JE,Ja,Jb,Jf],[JM,Jd,Je,Ja,Jg,Jb,JA],[JM,Jd,Je,Ja,Jg,Jb,Jx],[JM,Jd,Je,Ja,JT,Jb,Jf],[JM,Jd,Je,Ja,JI,Jb,Jf],[JM,Jd,XI,Ja,Jb,Jf],[JM,Jd,Ja,Jg,Jb,Ky],[JM,Jd,Ja,Jb,Ky,Jf],[Xb,Jh,Jc,Je,Ja,Jb,Jf],[Xc,Jd,Je,Ja,Jb,Jf],[Xd,Kv,Jd,Jc,Je,Ja,Jb,Jf],[0x22aa22aa22222222,Jd,Je,Ja,Jb,Jf],[Kv,Jh,Jc,Je,Ja,Jb,Jf],[Kv,Jd,Jk,Ja,Jb,Jf],[Kv,Jd,Jc,XE,Je,Ja,Jb,Jf],[Kv,Jd,Jc,Je,Jo,Ja,Jb,Jf],[QH,Jd,Je,Ja,Jb,Jf],[Xe,JC,Jd,Jc,Ja,Jb,Jf],[QI,JC,Jd,Jc,Ja,Jb,Jf],[Km,Jd,Je,Ja,Jb,Jf],[JC,Jz,Ja,Jb,Jf],[JC,Jh,Jc,Ja,Jb,Jf],[JC,Jd,JS,Ja,Jb,Jf],[JC,Jd,Jc,Jl,Ja,Jb,Jf],[JC,Jd,Jc,Jo,Ja,Jb,Jf],[JC,Jd,Jc,Ja,Jg,Jb],[JC,Jd,Jc,Ja,Jg,Jb,Jf],[0x55000000ff000000,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Vm,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Qr,Jd,Jc,Je,Ja,Jb,Jf],[KD,Jd,Jc,Je,Ja,Jb,Jf],[0x5500ff0055005500,Jd,Jc,Je,Ja,Jb,Jf],[Jt,Jv,Jh,Jd,Jc,Je,Jb,Jf],[Jt,Jv,Jd,Jc,Je,Jl,Jb,Jf],[Jt,Jv,Jd,Jc,Je,Ja,Jb,Jf],[Jt,Jv,Jd,Jc,Je,Jb,Jf],[Jt,Jh,Jj,Jc,Je,Ja,Jb,Jf],[Jt,Jh,Jj,Jc,Je,Jb,Jf],[Jt,KE,Jd,Jc,Je,Ja,Jb,Jf],[Jt,Jj,Jd,Jc,Je,Jo,Jb,Jf],[Jt,Jj,Jd,Jc,Je,Ja,Jg],[Jt,Jj,Jd,Jc,Je,Ja,Jg,Jf],[Jt,Jd,KM,Jc,Je,Ja,Jb],[Jt,Jd,KM,Jc,Je,Ja,Jb,Jf],[Jt,Jd,Jk,Jc,Ja,Jb,Jf],[Jt,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Jt,Jd,Jc,Je,Jl,Jb,Jf],[Jt,Jd,Jc,Je,Jo,Ja,Jb,Jf],[Jt,Jd,Jc,Je,Jo,Jb,Jf],[Jt,Jd,Jc,Je,Ja,Jg,Jb],[Jt,Jd,Jc,Je,Ja,Jg,Jb,Jf],[Jt,Jd,Jc,Je,Ja,Jb,Jf,Kl],[Jt,Jd,Jc,Je,Ja,Jb,Kl],[Vn,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Vp,Jd,Jc,Je,Jl,Ja,Jb,Jf],[QJ,Jv,Jd,Jc,Je,Ja,Jb,Jf],[QJ,Jh,Jj,Jc,Je,Ja,Jb,Jf],[0x5555ffff5500ff00,Jd,Jc,Je,Ja,Jb,Jf],[Qg,Jd,Jk,Jc,Ja,Jb,Jf],[Qg,Jd,Jc,Je,Ja,Jg,Jb],[Vq,Jh,Jd,Jc,Je,Ja,Jb,Jf],[Xk,Jv,Jd,Jc,Je,Ja,Jb,Jf],[0x5f005f0055005500,Jd,Jc,Je,Ja,Jb,Jf],[QK,Jz,Jd,Jo,Ja,Jb,Jf],[Qs,Jh,Jd,Jk,Ja,Jb,Jf],[KI,Jp,Jc,Je,Ja,Jb,Jf],[KI,Jp,Je,Ja,Jb,Jf],[Jz,Jp,Jc,Je,Ja,Jb,Jf],[Jz,Jp,Je,Ja,Jb,Jf],[Jz,Jd,Jk,Jo,Ja,Jb,Jf],[Jz,Jd,Je,J9,Jl,Ja,Jb,Jf],[Jz,Jd,Je,Jl,Jo,Ja,Jb,Jf],[Jz,Jd,Je,Jl,Ja,Jb,Jf,JP],[Jz,Jd,Je,JU,Ja,Jb,Jf],[Jz,Jd,Je,JE,Ja,Jb,Jf],[Jz,Jd,Je,Ja,Jg,Jb,JA],[Jz,Jd,Je,Ja,Jg,Jb,Jx],[Jz,Jd,Je,Ja,JT,Jb,Jf],[Jz,Jd,Je,Ja,JI,Jb,Jf],[Xm,Jp,Jc,Ja,Jb,Jf],[JH,Jp,Jc,Ja,Jb,Jf],[JH,Jd,Jc,J9,Jl,Ja,Jb,Jf],[JH,Jd,Jc,Jl,Jo,Ja,Jb,Jf],[JH,Jd,Jc,Jl,Ja,Jb,Jf,JP],[JH,Jd,Jc,JU,Ja,Jb,Jf],[JH,Jd,Jc,JE,Ja,Jb,Jf],[JH,Jd,Jc,Ja,Jg,Jb,JA],[JH,Jd,Jc,Ja,Jg,Jb,Jx],[JH,Jd,Jc,Ja,JT,Jb,Jf],[JH,Jd,Jc,Ja,JI,Jb,Jf],[Xn,Jh,Jc,Je,Ja,Jb,Jf],[0xa0aaa0aaa0a0a0a0,Jd,Jc,Ja,Jb,Jf],[Vr,Jh,Jc,Je,Ja,Jb,Jf],[Vr,Jd,Jc,Je,Jo,Ja,Jb,Jf],[Vs,Jd,Jc,Ja,Jb,Jf],[Xp,Jv,Jd,Jc,Je,Ja,Jb,Jf],[Jv,K3,Jd,Jc,Je,Ja,Jb,Jf],[Jv,Jh,Jj,Jc,Je,Ja,Jb,Jf],[Jv,Jh,Jd,Jk,Jc,Ja,Jb,Jf],[Jv,Jh,Jd,Jc,Je,Ja,Jg,Jb],[Jv,KE,Jd,Jc,Je,Ja,Jb,Jf],[Jv,Jj,Jd,Jk,Jc,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 790) (nx := stop_x_6) (decHints stop_P 1625 [0x09d101019d0e83df,0x5d2509d09d3010d1,0x8c05d3025d51eb2b,0xcda2ca0a0a6acd0a,0xcb6b12df442dfacb,0xdcb4046cb6f60df6,0xcb5b05b0dc96cb6a,0xb170dfcbac1dfa09,0x3ccb742dfa3c6cb0,0x1df170df6cb9c1df,0xcb6ad6404cba3c9c,0x6cb60cb64064cf06,0x2df6cb6ad0acbaab,0x06ab89fdda42dfb4,0xd04fab689fab4046,0x64cf040ac1dfcb6a,0x62df4eb99f6470df,0x241df99febdb4bf9,0x49fc42df6a42dfad,0x7bfeb4045bfcb460,0xdfcb6eb6f1fb42df,0xb9c042df02cb0e71,0x42df0cb2942df02c,0x52df04052dfcb9c6,0x542dfd32df9c02c1,0xdf9c2ccb4842dfcb,0xf2ccb4352df2c252,0x6cb04606cb6cb658,0xdd60df206ad43fcb,0xa49a60df62f0902f,0xdf2442df362df1cf,0xa742df525262f6f1,0xfa42dfeb0ebe91df,0xf71df452df62f28b,0xfb42df0a0eb025eb,0x2f062fcb2562f062,0x2540cc0404056b06,0x49dc920202090404,0xf7cf45b05b545cf0,0x4b40852df4b0852d,0x54b52df8cf1b5250,0x0b52df8cf2401b5b,0x942df48b55f6b02c,0x2c4b8b455f265f40,0x2df2c0444f2ccb8b,0x22dfcb9f1df2c085,0x04045b05b0262dfd,0x2acf952df02fd1df,0x2dfcb06ccb05e1df,0x02cb02ccb02cb046,0xcb2e52df0bda52df,0x0f42df408b562df0,0xb3c8b4cb8b08b08b,0x04cb0b8dd42df3c0,0x0a2a2cb0a01fa0b4,0x4acb362dfa0b01fa,0xc42df2d4b3af4ba0,0x52df541df2cea1df,0x2d621df0752df4b4,0xf1b4b2c4bcbf2c4b,0x0c6f2c4b02c02dcb,0x0bcf1b900d04b01b,0xdf02b01b01bc12df,0x471dfcbacf02be42,0xb4b2d02bebd12df0,0xf4b04b04b0262dfc,0xcb4bcb2c4b2dcb3a,0x02106b1936b0931b,0xf3fb0fb0fb6c0103,0xa50df0303fb3b035,0x012b02b021a50df0,0x020f2df05c09512b,0x13f2df99c5c199c9,0x43df06b9c6b9c95c,0xe22dfaf1df260df4,0xdf35f6c252543df0,0xb5c12bd643df06e1,0xb6b1cc3ccfbcc90f,0x9c39c39c485b3435,0xd39c39c39c93f6d3,0xdfec525a83dfcaf6,0xdf210ec1c62dfbf1,0x55f34340c62dfbf1,0xb48404046d36d043,0x1812d13af12d12d4,0xc102d101012d102d,0x23ac2b02d02d301e,0x5256d2171f56d523,0x233d26061651271f,0xdf90202b2310f3fb,0xb1ab2323433d2e62,0x6f62df670df3206a,0x2df0e62df2ab26ab,0x0172df2f62dfab07,0x90072df20901023b,0xfac272df320172df,0xb68f6d3ac343372d,0xdf0fb01d023b10ff,0x2df3bfb251d3b472,0x72df02fb0fb2fba8,0x1d52872df023b527,0xe9f5fbb72dfd72df,0x2df0c72df25a72df,0x02c91df472df05e1,0x2f12df0f72df2ab2,0xf03b0e32dfdd3bdd,0xfab2e72df606772d,0xb3b0182df3b6082d,0x382dff51df282dfa,0x682df3b0482df3b6,0xd62df26daf0582df,0x2df2282dfab2023b,0x3c20fb0fb523b098,0x60f060f3b52382df,0xf482dff72df023b2,0x1df260f061df982d,0x01d01d52060f3bcf,0x0f21df1d583df01d,0x252582dfeb872df2,0xf02281dfd82df60f,0x2682df020031df60,0x060f381df3b60f20,0x03109b031420260f,0xd8ca7a0a0a6acda1,0xcd08c022df492dfc,0x592df8ca7a0a0a6a,0x8ca122df692dfcda,0xdfcc1df3a7a0a0a6,0xf3c2df3bc1dfadc1,0x3bc1dfaec1df1c2d,0xdf1d2df7d2df3a4c,0xdfe92dfe2fa3ac92,0xa841df10673dfd92,0xa1df4c014ccd8ccd,0x0f8ca7ba2adf1df2,0x1a7b413df313dfa8,0xdfd92dfc92dff2fa,0xce61df8c761df641,0xdff2fa10513df124,0xf8ca0b23dfa4ce92,0xfaa31dfc50df1c2d,0xa1a4c392df8c292d,0x31dfb23dfac50df0,0x8ccd01f4ccd8ccdb,0x3bacda1ca0a0a6a0,0x53df3222df1a2dfa,0x3dc1dfaec1df39b8,0xdf3ef1dfa1040a4c,0xa2df740df14c05a2,0x2df1a2df740df4c3,0xdf002dfff1df4c44,0x3df973dfa68cace0,0x8ccd741dfa7ba7e7,0x1f73df16fa1a4ccd,0x4ccd8ccd841dfa10,0xa2df4cb23dfa016f,0xdf8ca5a2df322df3,0x8ab23dfc50df03c2,0x5f030322df6a2dfa,0x9b8a2df17a2dfa11,0x03010573df9b0240,0xb40463b603ba010a,0xad1db160b63bad63,0x84da2df79f010616,0xc01090f4c01ea2df,0x5b09f72df0108c08,0x0f62df3b6093b5b0,0x3b6e72df3b0963b6,0xc3d32df99c10675f,0x42df3b2df9c39c95,0xf9fa2df9c5c95c35,0xf7d395c395c3c32d,0x5c3042df09c03f0d,0xc3642df4b2df0309,0x2df00b2df9c7d095,0x26f7d305c395c3f3,0x093b5bf72df04094,0x17b2df102df1b23c,0x07b2df102df2101b,0xd38b7d4b8b38b38b,0xb2d5b805b85b08b7,0x04b1814b14b14b14,0x3011b104b101014b,0xd39c39c39c04b04b,0xf4d39c39c39c78f4,0xf202df1b5383df51,0xf202df2101b19b2d,0x4b8b355f38b09b2d,0x05b85b08b4d38b4d,0xb14b13af14b9d5b8,0x4b1014b0104b1814,0x1db04b04b3011b10,0xb023234d232db0db,0x3bdb1670df3b0db3,0xc1ac142df30290db,0xf0af0df4d3ac34d8,0xf7a2df6db63cbd1d,0x104c0ab2df4cda2d,0xbb2dfad1a1da2df6,0x82df3b3c6a64d1df,0x010bb2df15d1dfa0,0x7a2df36db63c9bf1,0x00cb2dfa63c3b28d]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[Jv,Jj,Jd,Jc,Je,Ja,Jg],[Jv,Jj,Jd,Jc,Je,Ja,Jg,Jb],[Jv,Jj,Jd,Jc,Je,Ja,Jg,Jf],[Jv,KJ,Jd,Jc,Je,Ja,Jb,Jf],[Jv,Jd,Jk,Jc,Jl,Ja,Jb,Jf],[Jv,Jd,Jk,Jc,Ja,Jb,Jf],[Jv,Jd,Jc,Je,J9,Ja,Jb,Jf],[Jv,Jd,Jc,Je,Jl,Ja,Jg,Jb],[Jv,Jd,Jc,Je,Jo,Ja,Jb,Jf],[Jv,Jd,Jc,Je,Ja,Jg,Jb],[Jv,Jd,Jc,Je,Ja,Jg,Jb,Jf],[Jv,Jd,Jc,Je,Ja,Jb,Jf,Q2],[Jv,Jd,Jc,Je,Ja,Jb,Jf,Kk],[Jv,Jd,Jc,Je,Ja,Jb,Jf,JP],[Jv,Jd,Jc,Je,J1,Jb,Jf],[0xaa000000aa00aa00,Jd,Jc,Je,Ja,Jb,Jf],[Kn,Jp,Jc,Je,Ja,Jb,Jf],[Kn,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Kn,Jd,Jc,Je,JU,Ja,Jb,Jf],[Kn,Jd,Jc,Je,Ja,Jb,Jf],[Vt,Jd,Jc,Je,Jl,Ja,Jb,Jf],[0xaa000000ff00ff00,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Kw,Jh,Jd,Jc,Je,Ja,Jb,Jf],[Kw,J8,Jd,Jc,Je,Ja,Jb,Jf],[Kw,Jd,Jc,Je,JQ,Ja,Jb,Jf],[Kw,Jd,Jc,Je,Ja,Jb,Jf],[Qt,Jh,Jd,Jc,Je,Ja,Jb,Jf],[Qt,KK,Jd,Jc,Je,Ja,Jb,Jf],[Qt,Jd,Jc,Je,Kc,Ja,Jb,Jf],[Qt,Jd,Jc,Je,Ja,Jb,Jf],[K3,Jh,Jj,Jc,Je,Ja,Jb,Jf],[K3,Jh,Jd,Jk,Jc,Ja,Jb,Jf],[K4,Jh,Jd,Jc,Je,Ja,Jb,Jf],[K4,Jd,Jc,Je,Ja,Jb,Jf],[Xr,Jh,Jd,Jc,Je,Ja,Jb,Jf],[Xr,Jd,Jc,Je,Ja,Jb,Jf],[Xs,Jh,Jd,Jc,Je,Ja,Jb,Jf],[Xs,Jd,Jc,Je,Ja,Jb,Jf],[QN,Jh,Jd,Jc,Je,Ja,Jb,Jf],[QN,Jd,Jc,Je,Qy,Ja,Jb,Jf],[QN,Jd,Jc,Je,Ja,Jb,Jf],[Jh,KE,Jj,Jc,Je,Ja,Jb,Jf],[Jh,Jj,Jk,Jc,Ja,Jb,Jf],[Jh,Jj,Jc,Je,Jl,Ja,Jb,Jf],[Jh,Jj,Jc,Je,Jo,Ja,Jb,Jf],[Jh,Jj,Jc,Je,Ja,Jg],[Jh,Jj,Jc,Je,Ja,Jg,Jb],[Jh,Jj,Jc,Je,Ja,Jg,Jb,Jf],[Jh,Jj,Jc,Je,Ja,Jg,Jf],[Jh,Jj,Jc,Je,Ja,Jb,Jf,Kk],[Jh,Jj,Jc,Je,J1,Jb,Jf],[Jh,Xw,Jc,Je,Ja,Jb,Jf],[Jh,KJ,Jc,Je,Ja,Jb,Jf],[Jh,J8,Jc,Je,Ja,Jb,Jf],[Jh,KK,Jc,Je,Ja,Jb,Jf],[Jh,Qu,Jc,Je,Ja,Jb,Jf],[Jh,XB,Jc,Je,Ja,Jb,Jf],[Jh,Jd,Jk,JS,Ja,Jb,Jf],[Jh,Jd,Jk,Jc,Jl,Ja,Jb,Jf],[Jh,Jd,Jk,Jc,Jo,Ja,Jb,Jf],[Jh,Jd,Jk,Jc,Ja,Jg,Jb],[Jh,Jd,Jk,Jc,Ja,Jg,Jb,Jf],[Jh,Jd,J5,Je,Ja,Jb,Jf],[Jh,Jd,Jc,Je,Jl,Ja,Jg,Jb],[Jh,Jd,Jc,Je,JQ,Ja,Jb,Jf],[Jh,Jd,Jc,Je,Kc,Ja,Jb,Jf],[Jh,Jd,Jc,Je,JE,Ja,Jb,Jf],[Jh,Jd,Jc,Je,QQ,Ja,Jb,Jf],[Jh,Jd,Jc,Je,QS,Ja,Jb,Jf],[Jh,Jd,Jc,Je,Qy,Ja,Jb,Jf],[Jh,Jd,Jc,Je,Ja,Jb,VF],[Jh,Jd,Jc,Je,Ja,Jb,VI],[Jh,Jd,Jc,Je,Ja,Jb,0xffff55ff00000000],[Jh,Jd,Jc,Je,Ja,Jb,VJ],[Jh,Jd,Jc,Je,Ja,Jb,0xffffffff0000aa00],[Jh,Jd,Jc,Je,Ja,Jb,Kz],[Jh,Jd,Jc,Je,Ja,Jb,KX],[Jh,Jd,Jc,Je,Jg,Jb,JA],[Jh,Jd,Jc,Ja,Jg,Jb,Ky],[Jh,Jd,Jc,Ja,Jb,Ky,Jf],[Jh,Jd,Je,Ja,Jg,Jb,K8],[Jh,Jc,Je,Ja,JX,Jb,Jf],[Jh,Jc,Je,Ja,JZ,Jb,Jf],[Jh,Jc,Je,Ja,Jb,Jf,KQ],[Jh,Jc,Je,Ja,Jb,Jf,Kk],[JW,Jc,Je,Ja,Jb,Jf],[Jp,Jj,Jc,Je,Ja,Jb,Jf],[Jp,Jd,Jk,Jc,Ja,Jb,Jf],[Jp,Jd,JJ,Jc,Je,Ja,Jb,Jf],[Jp,Jd,Jc,Je,Ja,Jb,J6,Jf],[Jp,Jk,Jc,Ja,Jb,Jf],[Jp,JS,Jc,Je,Ja,Jb,Jf],[Jp,JJ,Jc,Je,Ja,Jb,Jf],[Jp,Jc,Je,Jl,Ja,Jb,Jf],[Jp,Jc,Je,Ja,Jb,J6,Jf],[0xaa00aaaa0000aaaa,Jd,Jc,Je,Ja,Jb,Jf],[Kf,Jj,Jc,Je,Ja,Jb,Jf],[Kf,Jd,Jk,Jc,Ja,Jb,Jf],[Kf,Jd,Jc,Je,Ja,Jg,Jb],[0xaa00ff000000ff00,Jd,Jc,Je,Ja,Jb,Jf],[KE,Jj,Jd,Jk,Jc,Ja,Jb,Jf],[KE,Jj,Jd,Jc,Je,Ja,Jb,Jx],[KE,Jd,Jc,Je,Ja,Jb,Kk],[Xv,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Xv,Jd,Jc,Je,Ja,Jb,Jf],[Qh,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Qh,Jd,Jc,Je,Ja,JI,Jb,Jf],[Qh,Jd,Jc,Je,Ja,Jb,Jf],[Jj,Kg,Jc,Je,Ja,Jb,Jf],[Jj,Qv,Jc,Je,Ja,Jb,Jf],[Jj,Jd,KM,Jc,Je,Ja,Jb],[Jj,Jd,Jk,Jc,Jo,Ja,Jb,Jf],[Jj,Jd,Jk,Jc,Ja,Jg],[Jj,Jd,Jk,Jc,Ja,Jg,Jf],[Jj,Jd,Jc,Je,Jl,Ja,Jg],[Jj,Jd,Jc,Je,Jl,Ja,Jg,Jf],[Jj,Jd,Jc,Je,JU,Ja,Jb,Jf],[Jj,Jd,Jc,Je,Jo,J1,Jb,Jf],[Jj,Jd,Jc,Je,JE,Ja,Jb,Jf],[Jj,Jd,Jc,Je,JN,Ja,Jb,Jf],[Jj,Jd,Jc,Je,JN,Jb,Jf],[Jj,Jd,Jc,Je,QR,Ja,Jb,Jf],[Jj,Jd,Jc,Je,Ja,J1,Jg],[Jj,Jd,Jc,Je,Ja,Jg,Jb,JA],[Jj,Jd,Jc,Je,Ja,Jg,Jb,Jx],[Jj,Jd,Jc,Je,Ja,Jg,JA],[Jj,Jd,Jc,Je,Ja,Jg,Kk],[Jj,Jd,Jc,Je,Ja,Jg,Jx],[Jj,Jd,Jc,Je,Ja,JT,Jb,Jf],[Jj,Jd,Jc,Je,Ja,JT,Jf],[Jj,Jd,Jc,Je,Ja,JI,Jb,Jf],[Jj,Jd,Jc,Je,Ja,JI,Jf],[Jj,Jd,Jc,Je,Ja,Jb,Kl],[Jj,Jd,Jc,Je,Ja,X8],[Jj,Jd,Jc,Je,Kq,Jb,Jf],[Jj,Jd,Jc,Ja,Jg,Ky],[Jj,Jd,Je,Ja,Jg,K8],[0xaaaa0000ffaaff00,Jd,Jc,Je,Ja,Jb,Jf],[0xaaaa00aa00000000,KJ,Jd,Jc,Je,Ja,Jb,Jf],[K5,Jd,Jc,Je,Ja,Jg,Jb],[K5,Jd,Jc,Je,Ja,Jb,Jf],[KJ,Jd,Jc,Je,Jo,Ja,Jb,Jf],[0xaaaa0a0a0a0a0a0a,Jd,Jc,Ja,Jg,Jb],[Xx,J8,Jd,Jc,Je,Ja,Jb,Jf],[Qi,Jd,Je,Ja,Jg,Jb],[Qi,Jd,Je,Ja,Jb,Jf],[J8,Jd,Jk,Ja,Jb,Jf],[J8,Jd,Jc,Je,Jo,Ja,Jb,Jf],[0xaaaa888888888888,Jd,Je,Ja,Jg,Jb],[0xaaaaa0a000000000,KK,Jd,Jc,Je,Ja,Jb,Jf],[Xy,Jd,Jc,Ja,Jg,Jb],[Xy,Jd,Jc,Ja,Jb,Jf],[KK,Jd,Jc,Je,Jo,Ja,Jb,Jf],[0xaaaaaa0000000000,KL,Jc,Je,Ja,Jb,Jf],[KU,Jd,Jc,Je,Ja,Jg,Jb],[KL,JR,Jc,Je,Ja,Jb,Jf],[KL,Jc,Je,Jo,Ja,Jb,Jf],[JR,Jd,Jk,JS,Ja,Jb,Jf],[JR,Jd,Jk,Jc,Jl,Ja,Jb,Jf],[JR,Jd,J5,Je,Ja,Jb,Jf],[JR,Jd,Qj,Je,Ja,Jb,Jf],[JR,Jd,Qk,Je,Ja,Jb,Jf],[JR,Jd,Jc,Je,Jl,Ja,Jb,JP],[JR,Jd,Jc,Je,JQ,Ja,Jb,Jf],[JR,Jd,Jc,Je,Kc,Ja,Jb,Jf],[JR,Jd,Jc,Je,Ja,JI,Jb],[Kg,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Kg,Jd,Jc,Je,Ja,JV,Jb],[Kg,Jd,Jc,Je,Ja,Jg],[Kg,Jd,Jc,Je,Ja,Jg,Jb],[Qu,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Qu,Jd,Jc,Je,Ja,Jg,Jb],[K6,Jd,Jc,Je,Jl,Ja,Jb,Jf],[XA,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Qv,Jd,Jc,Je,Ja,Jg,Jb],[Jd,0xaaff000000ff0000,Jc,Je,Ja,Jb,Jf],[Jd,0xaaff00ffaaaa0000,Jc,Je,Ja,Jb,Jf],[Jd,Jk,JS,Jo,Ja,Jb,Jf],[Jd,Jk,JS,Ja,Jb,Jf,Jx],[Jd,Jk,Jc,J9,Jl,Ja,Jb,Jf],[Jd,Jk,Jc,Jl,Jo,Ja,Jb,Jf],[Jd,Jk,Jc,Jl,Ja,Jb,Jf,JP],[Jd,Jk,Jc,Jl,Ja,Jb,Jf,Jx],[Jd,Jk,Jc,JU,Ja,Jb,Jf],[Jd,Jk,Jc,Jo,Ja,Jb,Jx],[Jd,Jk,Jc,JE,Ja,Jb,Jf],[Jd,Jk,Jc,JO,Ja,Jb,Jf],[Jd,Jk,Jc,Ja,J7,Jb,Jf],[Jd,Jk,Jc,Ja,JV,Jb,Jf],[Jd,Jk,Jc,Ja,JX,Jb,Jf],[Jd,Jk,Jc,Ja,J1,Jb,Jf],[Jd,Jk,Jc,Ja,Jg,Jb,JA],[Jd,Jk,Jc,Ja,Jg,Jb,Jx],[Jd,Jk,Jc,Ja,JT,Jb,Jf],[Jd,Jk,Jc,Ja,JZ,Jb,Jf],[Jd,Jk,Jc,Ja,JI,Jb,Jf],[Jd,Jk,Jc,Ja,Jb,JA,Jf],[Jd,Jk,JQ,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 790) (nx := stop_x_6) (decHints stop_P 1939 [0xdf80ffc1df1e83df,0x0113df1a026027d1,0xbb2dfc1f80fa1a61,0xf742dfcb2df941df,0x61dfeb2dfbbffb2d,0x6a10b481dfdb2dff,0x10bc1f310108d1df,0x3b60d1df3c3bcd5a,0x3ba6170df3c0d1df,0xcfb3163bad63c404,0xdb6bd1df3cd43df4,0x1c9f80f1a9cf59f6,0xa60cc9f9cf6104c0,0xa41df80f10773df1,0xf1dbf4c2df6db6ad,0xdb69bf3c101016f4,0x310ab2dff4f59f36,0xfba2dfa2d1df109b,0xc05c616161a1ca2d,0xbb0a2dfa92df3095,0xfbb842df5c2df143,0x3bbb92df3434df0d,0x2432fbbe0f42a2df,0xcf43bbb92df30260,0xfb1332fbb1942dfc,0xc1dfa1a1033d1df1,0x2df6a3c60b8c2df4,0x6cfac2df6cf3ca9c,0xcbc2df63c1013ca6,0xadadb60ba2c1df63,0x1c1df1c1df0afadb,0x0df0af101170dfa6,0x1ea2df6079f6db17,0xf0182df409eb1df0,0xf0406b040404ab1d,0xf8b1df0406049b1d,0xf7b1df050f0db050,0x15f36066b1df6b1d,0x108a2df36db6ab01,0x3ba6ab63b6ab63b6,0x2df3d2df63bad60a,0x79f7e2df4d2df32d,0x6162bb2df1402df6,0xdfe13df17b6db6eb,0x1bb2df6db6eb6531,0xbd92dfc92df8d2df,0x2df2d2df6c0f21f7,0xdf6cd2dfeb1eb1a4,0xdfdb1db1570df961,0xfad2df1071df6bd2,0xf09fd13dfa12781d,0xad70f7ba1a16bb2d,0xdf881df9d2df6db6,0xffc215f36a2f14d2,0xdf36db6ab70f8e2d,0x7be92df12a2f6981,0xd2dfc0f21f6d2df1,0x1316db16ebb42df3,0xfa3ba3e6f6d2df0a,0x3631216a8d2df1e3,0xaab6021616030f12,0x0616abdd2df603a1,0x10136db603a1adb6,0x96ab3b0603010a10,0x3bf62df6282df3b0,0x82df3bad6082f3b6,0x482df409604d1df3,0xdf4eb6c3feb1dfeb,0xf470dfebad6bfd33,0xf6c41dfc3feb582d,0xd2df6eb0e2df2d2d,0x931df3b420a81dfe,0xfd41dfeb682df404,0x3b601e2dff6f3d2d,0x60db60c3cf0b81df,0xfe9fa72df6e9f909,0x1df1db607fe9f63c,0x4c1df0af64d2df5d,0xdf042c1df02fd2df,0x1df8b1df9b1dfab1,0x606101616161617b,0x0161616161016161,0x0680608161616061,0x608106a9f06a9f01,0xe41df4c2df160680,0xfed2dfad2df9d2df,0xdfdb1db14218c42d,0x1db10216db161bd2,0x1ad1470df1db61db,0xdf3601eb1cd2dfad,0x6f4e2df0d42df2e2,0x6f10e42df3e2df13,0xe2df3010101088f4,0xdf9e2df5c3030308,0xfae2df436b341f42,0xdf3095c091232342,0xfde2dfbb0a2dff92,0xb23bb01dfbb1052d,0x1c3b2ccf02672df3,0x4b2df9c782df3b9c,0x61df03b04de2df3b,0xdf99c949024201c1,0xf99c91fc2df20152,0x2df572df9c01fe2d,0x9c1c3b45c2df3b3b,0x42f2df261df1f2df,0xf9c05c9c3a8f1c3b,0x4199c945c9c91f2d,0x2df2f2df34252df9,0xb141016b09090935,0x1ec2df99c9d01df9,0x1df475c17f2df45c,0x00f4fc4026b4bb52,0xf2df1a32364a0f84,0x3b6bf2df161603fc,0xb6882df3b0460ad2,0xfad1db161ad631f3,0xd48404040616bf2d,0x6f8eba9020803dff,0xbb0bb8cbbef2dfaa,0x1141df0bb1aa2df0,0xf2dfe31df0101010,0x396f003df96f09bf,0xdf404afc0003df10,0x230120303df401e1,0xbba403df0503df30,0xdf8cbba11c2df8ca,0xf4a1dfa901abb1d2,0x0f502df1a2df733d,0xebf91dfacb2df25b,0xdf2f41df2d2dfeb0,0x1df603dfb0f25913,0xf3d2df0a0eb025c8,0xf0b0f3b202b0f0b0,0xd1f80fa1a180f2b0,0xf4d2df7d1df6d1df,0xf10213df1525051d,0x1dfd1f3d81df903d,0x1e0f42a2df31018d,0xb1602df4c2cf1bb0,0xbb204a2df963df4b,0xf2c2df3bb1a03df0,0xdf045a2df0cfe63d,0x1dfe03df000f25d2,0x035fb03df422df2e,0xa2df5a1dfe63df4c,0xfe03df06c0d2df05,0xdfd03df422df7e1d,0xa1af03df1a3a3c03,0x15a2a17b128d2df1,0x3df84c2df128c58c,0xdf4b29f9d2dfa100,0x213df81903dfa203,0xdf4ba6fa003df021,0x2df4b0213df7b503,0xd2df1aff2df181db,0x3df7b103df351dfa,0x121010121452df60,0x0bb6d2df0bb060df,0xb0bb1f03df08c0bb,0x7b403df1aff2df04,0x11b141df0bb01010,0x1df09b0210101ec0,0xdf014b0213df4be3,0x213df30d31df3ef2,0x2df0a83c2df08c02,0xb3207b0a08045f7d,0x0bd3030a50df123b,0x2df2713df0813df3,0xd2df71f8cbb8c1eb,0x2df5212bb271fbbb,0xbbbcd2dfebbba1fb,0xfda01a102515bb5e,0x13df102102601a52,0x10260e01df552dff,0x1df652df023df102,0x5d019702df54c0e0,0x0513d5d6f5dd6f6b,0x43d2223df50f02fd,0x2f6db2f46d792df1,0x2df143d26d213d2b,0xdf9c2df212b2f489,0xbc592df8a1dfabc2,0x6dd2dfab2a223df0,0x12522df0323df2ab,0xdf5b692df19a1dfa,0xdeb2eb802df20323,0x9402fd05157d5eb7,0x4d71f8c4d8c150f2,0x150f24d2124d271f,0xa1dfa121271f4d8c,0x902df5294492df1a,0x1260214343cc3cc1,0x03df203df12003df,0xc1cc8752df623df1,0xb90485b15b14343c,0x90404cc3bcc0cc03,0x950fe9fcc0909040,0xcc36b393cc3cc090,0x10125109b4343cc3,0x39b0101521923df0,0xdfa0f0203109b09b,0xf020404810840a23,0xcc0140a0f0a0f0a0,0xf8041303df404024,0x102101010414a23d,0x8b2df5b2df034010,0xdf09b3632df0c2df,0x503df12003df19d1,0xb0107101010403df,0xabb1a0abb38ca34b,0xb1df0172df982df9,0xb05b93b5b05b0dcf,0x483df04b903bac04,0xf23dfa02df1b9425,0xf4ba02df2d401b94,0xf8b01c54b040f23d,0x55ff0f40ccf4b82d,0xc3b8b1c4b8b55f8b,0x361df03b04ab0df1,0xdff22df3bb02df1c,0x4045b045b05b0633,0x461dfd23dfc23df0,0x6c3b08e1df2033df,0x3b01c3b0833df3b0,0x3b0e23df3b0f82df,0x2233df0bd561df02,0xb09e2df4933df03b,0x43b8b0408b092df3,0xb0b3c0b2e2df3c8b,0xf3b01fa23b0b4043,0x3dfa0ba0a01f192d,0xdd82df4ba04a3b73,0x1df1c2b1dfed2df2,0xf0623df4b603df45,0xd4b783df1c4b721d,0x4b1c4b69f1c2d4b2,0xb883df1c02d69f1b,0x1b0f81df1c2d4b04,0xf1b91b01b01b04b0,0x01b01b622df0133d,0xb983df683df3e2df,0x571df3b033df2b02,0x4b04b02beb722df0,0x3b04b04b0633df3b,0x3b4b3b1c2d4b3bcb,0xc2dfac2dfe82df20,0x2df6c1df5c1df3cb,0x85f3c923df2b9ffd,0xdfc5f143dff33df2,0xe5f243df043df232,533215]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[Jd,J5,Je,Jo,Ja,Jb,Jf],[Jd,J5,Je,Ja,Jb,Jf,Jx],[Jd,KF,Jc,Ja,Jb,Jf],[Jd,Qw,Jc,Jo,Ja,Jb,Jf],[Jd,JS,Jc,Je,JO,Ja,Jb,Jf],[Jd,JS,Jc,Je,JO,Jb,Jf],[Jd,JS,Jc,Je,J7,Jb,Jf],[Jd,0xcc00cc00eeaaeeaa,Jc,Je,Ja,Jb,Jf],[Jd,Qj,Je,Jo,Ja,Jb,Jf],[Jd,JJ,Jc,Je,Jo,Ja,Jb,Jx],[Jd,JJ,Jc,Je,JO,Ja,Jb,Jf],[Jd,JJ,Jc,Je,Ja,J7,Jb,Jf],[Jd,Qk,Je,Jo,Ja,Jb,Jf],[Jd,Jc,0xdd00dd0055005500,Je,Ja,Jb,Jf],[Jd,Jc,Je,J9,Jl,Ja,Jb,JP],[Jd,Jc,Je,J9,Jl,Ja,Jb,Jx],[Jd,Jc,Je,J9,Ja,Jb,JP],[Jd,Jc,Je,KV,Jl,Ja,Jb,Jf],[Jd,Jc,Je,KV,Ja,Jb,Jf],[Jd,Jc,Je,Jl,Qx,Ja,Jb,Jf],[Jd,Jc,Je,Jl,JU,Ja,Jb,Jf],[Jd,Jc,Je,Jl,Jo,Ja,Jb,JP],[Jd,Jc,Je,Jl,JE,Ja,Jb,Jf],[Jd,Jc,Je,Jl,JE,Jb,Jf],[Jd,Jc,Je,Jl,JO,Ja,Jb,Jf],[Jd,Jc,Je,Jl,Ja,0xffaa00aaffaa00aa,Jb,Jf],[Jd,Jc,Je,Jl,Ja,0xffaaaaaaff000000,Jb,Jf],[Jd,Jc,Je,Jl,Ja,Jg,JI,Jb],[Jd,Jc,Je,Jl,Ja,Jg,Jb,JA],[Jd,Jc,Je,Jl,Ja,Jg,Jb,JP],[Jd,Jc,Je,Jl,Ja,Jg,Jb,Jx],[Jd,Jc,Je,Jl,Ja,JT,Jb,Jf],[Jd,Jc,Je,Jl,Ja,JT,Jf],[Jd,Jc,Je,Jl,Ja,JZ,Jb,Jf],[Jd,Jc,Je,Jl,Ja,JI,Jb,Jf],[Jd,Jc,Je,Jl,Ja,Jb,VG,Jf],[Jd,Jc,Je,Jl,Ja,Jb,Jf,KQ],[Jd,Jc,Je,Jl,Ja,Jb,Jf,Q0],[Jd,Jc,Je,Jl,Ja,Jb,Jf,K9],[Jd,Jc,Je,Jl,Ja,Jb,Jf,Q2],[Jd,Jc,Je,Jl,Ja,Jb,Jf,Kk],[Jd,Jc,Je,Jl,Ja,Jb,Jf,JP],[Jd,Jc,Je,Jl,Ja,Kr,Jf,JP],[Jd,Jc,Je,Jl,JV,Jb,Jf],[Jd,Jc,Je,Jl,J1,Jb,Jf],[Jd,Jc,Je,Jl,Jg,Jb,JA],[Jd,Jc,Je,Jl,Jb,JA,Jf],[Jd,Jc,Je,KG,Ja,Jb,Jf],[Jd,Jc,Je,Qx,Ja,Jb,Jf],[Jd,Jc,Je,Vz,JQ,Ja,Jb,Jf],[Jd,Jc,Je,JQ,Jo,Ja,Jb,Jf],[Jd,Jc,Je,JQ,Ja,Jb,Jf,VL],[Jd,Jc,Je,JQ,Ja,Jb,Jf,Jx],[Jd,Jc,Je,XN,KN,Ja,Jb,Jf],[Jd,Jc,Je,Ko,Ja,Jg,Jb],[Jd,Jc,Je,Ko,Ja,Jb,Jf],[Jd,Jc,Je,KN,Jo,Ja,Jb,Jf],[Jd,Jc,Je,KN,Ja,Jb,Jf,Yc],[Jd,Jc,Je,XO,Kc,Ja,Jb,Jf],[Jd,Jc,Je,Kc,Jo,Ja,Jb,Jf],[Jd,Jc,Je,Kc,Ja,Jb,Jf,Yd],[Jd,Jc,Je,Kc,Ja,Jb,Jf,Jx],[Jd,Jc,Je,VA,Ja,Jb,Jf],[Jd,Jc,Je,Jo,Ja,JX,Jb,Jf],[Jd,Jc,Je,Jo,Ja,JI,Jb],[Jd,Jc,Je,Jo,Ja,Jb,J6,Jx],[Jd,Jc,Je,Jo,Ja,Jb,KP],[Jd,Jc,Je,Jo,Ja,Jb,Kz],[Jd,Jc,Je,Jo,Ja,Jb,KX],[Jd,Jc,Je,Jo,Ja,Jb,Q1],[Jd,Jc,Je,Jo,Ja,Jb,X9],[Jd,Jc,Je,Jo,Ja,Jb,Yb],[Jd,Jc,Je,Jo,Ja,Jb,JP],[Jd,Jc,Je,Jo,J1,Jb,Jf],[Jd,Jc,Je,XP,Ja,Jb,Jf],[Jd,Jc,Je,XQ,Ja,Jb,Jf],[Jd,Jc,Je,XQ,Ja,Jb,KP],[Jd,Jc,Je,XR,Ja,Jb,Jf],[Jd,Jc,Je,XR,Ja,Jb,Kz],[Jd,Jc,Je,JE,Ja,JV,Jb],[Jd,Jc,Je,JE,Ja,Jg,Jb],[Jd,Jc,Je,JE,Ja,Jb,Jf],[Jd,Jc,Je,JE,Ja,Jb,KX],[Jd,Jc,Je,JE,Ja,Jb,Jx],[Jd,Jc,Je,XS,Ja,Jb,Jf],[Jd,Jc,Je,JO,Ja,0xfff0fff0f5f0f5f0,Jb,Jf],[Jd,Jc,Je,JO,Ja,Jg,Jb],[Jd,Jc,Je,JO,Ja,Jb,J6,Jf],[Jd,Jc,Je,JO,Ja,Jb,0xffffff00ffff5500,Jf],[Jd,Jc,Je,JO,Ql,Jb,Jf],[Jd,Jc,Je,JO,Jb,Kr,Jf],[Jd,Jc,Je,JN,Ja,Jb,Jf],[Jd,Jc,Je,JN,Jb,Jf],[Jd,Jc,Je,QR,Ja,Jb,Jf],[Jd,Jc,Je,Ja,J7,Jg,Jb],[Jd,Jc,Je,Ja,J7,Jb,J6,Jf],[Jd,Jc,Je,Ja,JV,Jg,Jb],[Jd,Jc,Je,Ja,0xff00ffaa0000aaaa,Jb,Jf],[Jd,Jc,Je,Ja,VC,Jg,Jb],[Jd,Jc,Je,Ja,XT,Jb,Jf],[Jd,Jc,Je,Ja,XX,JX,Jb,Jf],[Jd,Jc,Je,Ja,QU,Jb,Jf],[Jd,Jc,Je,Ja,JX,K7,Jb,Jf],[Jd,Jc,Je,Ja,JX,Jg,Jb],[Jd,Jc,Je,Ja,JX,Jg,Jb,Jf],[Jd,Jc,Je,Ja,JX,Jb,Jf,KQ],[Jd,Jc,Je,Ja,JX,Jb,Jf,Ye],[Jd,Jc,Je,Ja,VD,Jb,Jf],[Jd,Jc,Je,Ja,XZ,Jb,Jf],[Jd,Jc,Je,Ja,VE,Jb,Jf],[Jd,Jc,Je,Ja,0xffaa0000ff000000,Jb,Jf],[Jd,Jc,Je,Ja,X1,Jb,Jf],[Jd,Jc,Je,Ja,J1,Jg,Jb],[Jd,Jc,Je,Ja,0xfff0fff055505550,Jb,Jf],[Jd,Jc,Je,Ja,Jg,JT,Jb],[Jd,Jc,Je,Ja,Jg,JI,Jb],[Jd,Jc,Je,Ja,Jg,JI,Jb,JA],[Jd,Jc,Je,Ja,Jg,JI,Jb,Jx],[Jd,Jc,Je,Ja,Jg,Jb,KO],[Jd,Jc,Je,Ja,Jg,Jb,KW],[Jd,Jc,Je,Ja,Jg,Jb,KQ],[Jd,Jc,Je,Ja,Jg,Jb,K9],[Jd,Jc,Je,Ja,Jg,Jb,Ya],[Jd,Jc,Je,Ja,Jg,Jb,Kk],[Jd,Jc,Je,Ja,Jg,Jb,JP],[Jd,Jc,Je,Ja,Jg,0xffffaaaa0000aaaa],[Jd,Jc,Je,Ja,Jg,KP],[Jd,Jc,Je,Ja,0xffff000000aa0000,Jb,Jf],[Jd,Jc,Je,Ja,JT,Jb,Jf],[Jd,Jc,Je,Ja,JT,Jb,Jx],[Jd,Jc,Je,Ja,JZ,Jb,Jx],[Jd,Jc,Je,Ja,0xffff000055ff0000,Jb,Jf],[Jd,Jc,Je,Ja,QV,Jb,Jf],[Jd,Jc,Je,Ja,JI,Jb,Jf],[Jd,Jc,Je,Ja,X3,Jb,Jf],[Jd,Jc,Je,Ja,Jb,KO,Jf],[Jd,Jc,Je,Ja,Jb,X4,Jf,KQ],[Jd,Jc,Je,Ja,Jb,VG,Jf],[Jd,Jc,Je,Ja,Jb,Qm,Jf],[Jd,Jc,Je,Ja,Jb,0xffff5555ff005500,Jf],[Jd,Jc,Je,Ja,Jb,0xfffff0f000ff00f0,Jf],[Jd,Jc,Je,Ja,Jb,0xfffff0f055555050,Jf],[Jd,Jc,Je,Ja,Jb,VK,Jf],[Jd,Jc,Je,Ja,Jb,0xffffff0000ff0000,Jf],[Jd,Jc,Je,Ja,Jb,0xffffff0055555500,Jf],[Jd,Jc,Je,Ja,Jb,Kl],[Jd,Jc,Je,Kq,Jb,Jf],[Jd,Jc,Ja,Jg,Jb,VH],[Jd,Jc,Ja,Jg,Jb,X6],[Jd,Jc,Ja,Jg,Jb,Kd],[Jd,Jc,Ja,JZ,Jb,QY,Jf],[Jd,Jc,Ja,Jb,VH,Jf],[Jd,Jc,Ja,Jb,X6,Jf],[Jd,Jc,Ja,Jb,Kd,Jf],[Jd,Je,Ja,Jg,Jb,Kx],[Jd,Je,Ja,Jg,Jb,0xffff888888888888],[Jd,Je,Ja,JZ,Jb,X7,Jf],[Jd,Je,Ja,Jb,Kx,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 790) (nx := stop_x_6) (decHints stop_P 1313 [0xdf09c72df5be83df,0x02df6b5b06b5b0c1,0xf9d4bfb4b0443dfc,0x1b2df3b04b90443d,0xdf3b6b2dfac672df,0x1d3b342dfac04703,0xdf661df743dfac1c,0x5b09066f1c3b4843,0x320c23df1093b5b0,0xc0d23df6c035f010,0x3e23df0bd036c306,0x02b02b021bd30bd0,0xf852df5b15b1912b,0xb60df24032dfd02d,0xdf409e1df6c952df,0x120bda52df412c60,0xdf010cd010485b39,0xf81832dfe02df291,0xf7b2df4b32df391d,0x9b242df9b2dfc62d,0xfb52dff23dfcd1df,0xdfa32df612df591d,0x1df671df05251932,0x033df1153df6c3ae,0x0102120212010acf,0xbd0b3f16c10100f1,0xe02df9b09b241f41,0xd9f429b2402a22df,0x45b06b5b45b553df,0xf2106c01453dfd9f,0xf4bebf109b23ae1d,0x09b18125f9b48161,0x1b1391df40291df1,0xbcf133df76f11b10,0x10101525753df1ec,0x4b09b1c8f2671df3,0xf01010234f9b161f,0x3df101021304732d,0xf109b310314b30d4,0x0baa5f434b43532d,0x4c2df9d4b2d4ba1a,0x03df551df9bad1df,0x1b4b9b4157f9b4b9,0xb57f9b414b32125f,0x0202e52df233df34,0x53df1bd101bd3902,0xdf333df86fa53dfb,0xf1bd103191012f52,0x2df1b25f33dfa11d,0x5b5043df1063dff0,0xf143dff02df2101b,0xb2540243df10063d,0x13df263df1012df1,0x062df433dfa13dfb,0x51021216c0212510,0xdfde1df1217b135f,0xc13dfb11df16cce1,0x212010162df533df,0xf10135f0102126c0,0x01bb11df16c10100,0x251263df0012df21,0x5b21363df112df1b,0x0363df112df2101b,0xf6b0fc2df955f901,0x00bb7f4040248b6a,0x2df633df3312df0b,0xf4f1df3f1df9b026,0xf712df1412df512d,0x40663df132dfa12d,0x906b090101401401,0xdf9b09095b0906b0,0x33df19bc22df0612,0xb03bf812df362df7,0xb0485b0485b09045,0x5b40404840409045,0xa03dfbb1df06b5b4,0xb05b148745b06b5b,0xb22df81048404845,0x0863df553dfc22df,0x62df833df10fb06b,0x213135f0216c0204,0x5206cce1dfde1df1,0xf01912dffb1ee1df,0xffb016ca00f1723d,0xc823df1016c1b43d,0x106c1b62dfc43df6,0x1df6c653df8000f2,0xfc63df922df0804e,0x22df0be1df6c053d,0x1073df0823f63df9,0x21bd562df933df17,0x121510a50df15101,0x2a53dfb53df1bd12,0xdf101463dffb0901,0x1218b1518b17bae2,0x0f5b805b00f47124,0xd662dfa33df1714a,0x510a50df1510121b,0x3dfb53df1bd12121,0x9a1df0981f9812a5,0xc0b3c40173df405b,0xf7a1df0791df30b0,0x0762dfb33df1473d,0x00f1010212021201,0xa1df0c1020e11df1,0xb0c0b8d4e2df80f7,0x73df691df183df10,0xf30b0c0b8de8f108,0x1010e8f10101791d,0xd5e2df0af10473df,0xf0c00b101030b0c8,0xb300b00b6e2df050,0xbba1a08c7e2dfa09,0x12101fa5101f121a,0xec1012b30a1a7b1a,0x9d4b2d4b011b0d1b,0xdf19f0003dfb6f9b,0xfbf9b4b9d4b2d213,0x1df04bfbf814b012,0xcf862dfc33df12a9,0xdf1dcf120a61df1d,0xdf102021df102171,0x2dfd33dfe13dfd13,0x73df181210101296,0x101010b61df10127,0x0101b10100d1b020,0x8e2dfa773df10101,0xb01073df08c060df,0x1df9b09d4b01bb02,0x7b010202d01b0459,0xb101210101201020,0x3dfb73df12101011,0x01d73df07b1010a7,0x73df02773df30121,0x873df30309b04b37,0x2dfe33df1873df02,0x21dcf202dcf020a6,0x4b3201012021df10,0x2d343df01b34f4b3,0x304b04b0563df14b,0x9d02b12b011b104b,0x1b104bfb663df14b,0x3df012b32b1011b3,0x0303030307b08a85,0xdf5d25d2d6f083df,0x3d571f25d1092891,0x2df53d4d18c50f51,0x3df21c4b1dfecf0e,0xff21df1d423df991,0x2783df1c21c252ec,0x3df101d3f21c91d9,0x21df02b71f012bd8,0x71f205d3b2d6f2b1,0x01e2df53d18c50f5,0xdffb523df925b1df,0x3df1c9fb92520031,0xdb83df56d5b2f288,0x6dc61df145991df6,0x0127deb2123d2eb5,0xf01fd2b010d83df1,0xdd61df14c83df5b2,367350]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1208 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[VM,Jd,Jc,Je,Ja,Jb,Jf],[KY,Ji,Jd,Jc,Je,Ja,Jb],[KY,Jd,Jc,Je,Ja,Jb,Jf],[KR,Jh,Jd,Jc,Je,Ja,Jb,Jf],[KR,Jd,Jc,Je,Ja,Jb,Jf],[JL,Ji,Jd,Jc,Je,Ja,Jb],[JL,Jj,Jd,Jc,Je,Ja,Jb,Jf],[JL,Jd,Jc,Je,Ja,Jb,Jf],[Jq,Ji,Jd,Jc,Je,Ja,Jb],[Jq,JG,Jd,Jc,Je,Ja,Jb,Jf],[Jq,JY,Jd,Jc,Je,Ja,Jb,Jf],[Jq,K0,Jd,Jc,Je,Ja,Jb,Jf],[Jq,Ju,Jd,Jc,Je,Ja,Jb,Jf],[Jq,Jr,Jd,Jc,Je,Ja,Jb],[Jq,Jm,Jd,Jc,Ja,Jb,Jf],[Jq,Kj,Jd,Jc,Je,Ja,Jb,Jf],[Jq,J4,Jd,Jc,Je,Ja,Jb,Jf],[Jq,Jh,Jc,Je,Ja,Jb,Jf],[Jq,Jd,Jk,Jc,Ja,Jb,Jf],[Jq,Jd,JS,Jc,Je,Ja,Jb,Jf],[Jq,Jd,JJ,Jc,Je,Ja,Jb,Jf],[Jq,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Jq,Jd,Jc,Je,JO,Ja,Jb,Jf],[Jq,Jd,Jc,Je,Ja,J7,Jb,Jf],[Jq,Jd,Jc,Je,Ja,Ql,Jb,Jf],[Jq,Jd,Jc,Je,Ja,Jg,Jb],[Jq,Jd,Jc,Je,Ja,JZ,Jb,Jf],[Jq,Jd,Jc,Je,Ja,Jb,0xffff0000ffffaaaa,Jf],[Jq,Jd,Jc,Je,Ja,Jb,J6,Jf],[Jq,Jd,Jc,Je,Ja,Jb,Kr,Jf],[Jq,Jd,Jc,Je,Ja,Jb,Jx],[KA,Jn,Jd,Jc,Je,Ja,Jb,Jf],[KA,Jm,Jd,Ja,Jb,Jf],[KA,Jh,Jd,Jc,Je,Ja,Jb,Jf],[JK,Ji,Jd,Jc,Je,Ja,Jb],[JK,Jd,Jc,Je,Jl,Ja,Jb,Jf],[JK,Jd,Jc,Je,Ja,Jb,Jf],[Js,Ji,Jd,Jc,Je,Ja,Jb],[Js,Ke,Jd,Jc,Je,Ja,Jb,Jf],[Js,JG,Jd,Jc,Je,Ja,Jb,Jf],[Js,JY,Jd,Jc,Je,Ja,Jb,Jf],[Js,Jn,Jd,Jc,Je,Ja,Jb,Jf],[Js,K0,Jd,Jc,Je,Ja,Jb,Jf],[Js,Ju,Jd,Jc,Je,Ja,Jb,Jf],[Js,Jr,Jd,Jc,Je,Ja,Jb],[Js,JF,Jd,Jc,Ja,Jb,Jf],[Js,Jm,Jd,Jc,Ja,Jb,Jf],[Js,Kj,Jd,Jc,Je,Ja,Jb,Jf],[Js,J4,Jd,Jc,Je,Ja,Jb,Jf],[Js,JM,Jd,Je,Ja,Jb,Jf],[Js,Jz,Jd,Je,Ja,Jb,Jf],[Js,JH,Jd,Jc,Ja,Jb,Jf],[Js,Jh,Jd,Jc,Je,Ja,Jb,Jf],[Js,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Js,Jd,Jk,Jc,Ja,Jb,Jf],[Js,Jd,JS,Jc,Je,Ja,Jb,Jf],[Js,Jd,JJ,Jc,Je,Ja,Jb,Jf],[Js,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Js,Jd,Jc,Je,Ja,Ql,Jb,Jf],[Js,Jd,Jc,Je,Ja,Jg,Jb],[Js,Jd,Jc,Je,Ja,JT,Jb,Jf],[Js,Jd,Jc,Je,Ja,Jb,0xffff0000ffffff00,Jf],[Js,Jd,Jc,Je,Ja,Jb,J6,Jf],[Js,Jd,Jc,Je,Ja,Jb,Kr,Jf],[Js,Jd,Jc,Je,Ja,Jb,Jf],[Js,Jd,Jc,Je,Ja,Jb,Jx]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1208) (nx := stop_x_7) (decHints stop_P 1370 [0x03815df0230035df,0x1df7c1df5cfd0f03,0x3084bd3f90fa1f6c,0xf020f90f030715df,0xf1e2f016020f304d,0xf02020f010f2f311,0x1f030d2f3c1f515d,0x7b1df9c1df9b1df2,0xf4c1df5c1df8b1df,0x2be3f70f31ff0ff6,0x54df3834df0bbc0f,0xd07b444df344df02,0x0ae1f13f07f5af0f,0xfe0f75f02b04f4af,0xf0425df343f65ff3,0xff1f07bee4dfde4d,0x1ff0f33f023f2b82,0xf026b1dfab1df023,0x02f07034c1df5c1d,0x702df2b017f2b27f,0x02df502df0ab2020,0xf072b0c4f12b02b4,0x2b12b95f02b14f53,0x2f2b42b02b0d12df,0x2df7afb12df38afd,0x7c2b30f2b812df71,0x30f424f30f72b02b,0x205b2df12b32b12b,0x0aaf102b3b2df130,0x03d2df132b32b12b,0x4f101223f1265213,0x5f10137c102bed08,0x30720f17f12b47fa,0x37b7cf2df10133f0,0xc5f341fb5f05d0df,0xb20334f67f3b95f0,0xdf02943dfa43df0a,0x2b97fd5f5b0df153,0x53df3ba7f41f047f,0xf0753df302b50208,0x2b0102b653df553d,0xd2b3fb0144f073b0,0x2bc53dfd53df02be,0x0fbe5f0ed108f2b0,0x4f3071373712b34f,0x14df101f1f0e7f17,0x0df087f1019afabe,0x4f0730373a0df1eb,0x3fc7f0164f5b0df5,0x1d7fe5f12f044f15,0x0102f063f130324f,0x84df02684df784df,0xf2b73f14fa4f54fe,0x994df2bf5fb5f0a5,0x4df0894df30ab2b0,0xb0164f02b794df69,0x02b302ba4f072b02,0xbc94dfd94df02bfd,0x2bd5f0fd12bc7f02,0x0526529b2bc5f0fd,0xf02c4df5a4df1b1f,0xc1f4a4df3a4df172,0xc3b4df282faa4df3,0x2b97f73f7c9bd7f7,0x7f0baf12b02b02b0,0x303027f28f32b177,0x7f2b10e7f1071010,0x1020f10107af1305,0xf30fc0df10774f10,0x3032b06f18afab0d,0x5dffb30be4df1301,0x12b018f10f7f1230,0xed2bedeb2b72b02b,0xe4dfd0f0f4df21f1,0x202b31ff0f07e6f8,0x701a7ff5f2b63f7b,0x2b28f7312b72b1ed,0x37f101eb02b02101,0xb101017b01048f10,0xf02b5072b02b1017,0xfb2b02b9e4df1f4d,0xb192ffb12f0f15df,0x4df132b1072b67ff,0x94f225df13012bce,0x1b7f2b010b4f2b10,0x5df0302b0372b12b,0xf42df038f3037b41,0x00bf62df103192df,0xb7cd0df00b00be4f,0x20b00b0d4f0be4fa,0xf0dd0dfbc25f33df,0xdf03022c02c202d4,0x06f04df1fe3dfee3,0xd0df06e4f0606e4f,0xf6cf5b1df060606d,0xb83f51f8f0df2c1d,0x652874df3b1f58f1,0xdf8a4df1f0df9b52,0x4df1b4df3f0df9a4,0xfde0dfbb4df26f2b,0x0eafae0df16fce0d,0xbbe0df0f0df2e0df,0xf3e0df0d0fb01b01,0x0df9bdaf026f9b93,0xf0df3e0df1b78f9e,0x3e4df083ffafcaf6,0x8f093f1b22f215df,0x1df6cf02070251f6,0xb032f1ba2f07032c,0xf1b01b40206f1df1,0xd21df31b01b04e1d,0xf01b034101b071b0,0x01b4020d02df1b36,0x46f071b0c21df11b,0x01b071b11b88f00d,0x1b41b612df3d2f1b,0x21df01b3912df1b1,0x1bec1b71b005f1b0,0x41b11b56f401df0d,0x1010b01020f01b43,0xdc056f101f21df1b,0xdf1011b11b011b10,0x1b01293f126523e2,0x1bf98f10105f30fb,0x03df3d01df32f11b,0x3bf2df10168f0702,0xf3a3fa01df0b21df,0x42fa8f3b88f0b01d,0x66f423df02020f03,0xf0202cb8f035d30d,0xbf1bb3f111df053d,0x951202052bfa3f01,0xfb01073b00d0100d,0xffb01b900d1b0d03,0x1b42f0fb01b1521d,0xecc8f963df020dc0,0xdf02020f61f036d3,0x1df037d31b86f3b3,0x11dfeb3df020dc91,0x713b11df034d31ba,0xb3bf01601304df03,0x401df10d11df3031,0x4df334df0554dfa0,0x44dfc44df020bb43,0x11df0d8f33bf0ecd,0x11dfe8f03bb101bd,0x221dfd84df0201ce,0x01df098f1bf8f46f,0x1b91b51205421dfa,0xb221df071b01b010,0xb01b41bec01b0301,0xf0ec1b111df0ec11,0x2674df3c1f1bb01d,0x2f9b1b2122f05265,0xf32b4df1b4df1212,0x3bf66fa11dfc8f86,0xb01b01bb3ff8f0bf,0xe01df0a21df10d0f,0xf821df9b39b11b17,0x0621df100ddc10a2,0x07b07b21f010d1fb,0xf71b0d1bec2774df,0x405df11b51f0131d,0x8fb11df61f911df0,0x136f1be11dfe8f1b,0x11b7012bf421df1b,0x11b821df7311b70d,0x7101315df01b0210,0x01b10215df104010,0x15dffb1b01b4071b,0xba8ffb1e21dffb0e,0xf125df11b11b1071,0xb010721df1b0121d,0x7030371b11b176f1,0x7031b05f215df020,0x031df302315df030]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[4293984240,Jd,Jc,Je,Ja,Jb,Jf],[Ji,Jn,Jd,Jc,Je,Ja,Jb],[Ji,Jn,Jd,Jc,Je,Ja,Jb,Jf],[Ji,Ju,Jd,Jc,Je,Ja,Jb],[Ji,Ju,Jd,Jc,Je,Ja,Jb,Jf],[Ji,Jr,Jd,Jc,Je,Ja,Jb],[Ji,JF,Jd,Jc,Ja,Jb],[Ji,JF,Jd,Jc,Ja,Jb,Jf],[Ji,Jm,Jd,Jc,Ja,Jb],[Ji,Jm,Jd,Jc,Ja,Jb,Jf],[Ji,JM,Jd,Je,Ja,Jb],[Ji,JM,Jd,Je,Ja,Jb,Jf],[Ji,Jz,Jd,Je,Ja,Jb],[Ji,Jz,Jd,Je,Ja,Jb,Jf],[Ji,JH,Jd,Jc,Ja,Jb],[Ji,JH,Jd,Jc,Ja,Jb,Jf],[Ji,Jh,Jd,Jc,Je,Ja,Jb],[Ji,Jh,Jd,Jc,Je,Ja,Jb,Jf],[Ji,Jj,Jd,Jc,Je,Ja,Jb],[Ji,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Ji,JR,Jd,Jc,Je,Ja,Jb],[Ji,Kg,Jd,Jc,Je,Ja,Jb],[Ji,Jd,Jk,Jc,Ja,Jb],[Ji,Jd,Jk,Jc,Ja,Jb,Jf],[Ji,Jd,Jc,Je,Jl,Ja,Jb],[Ji,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Ji,Jd,Jc,Je,Jo,Ja,Jb],[Ji,Jd,Jc,Je,JE,Ja,Jb],[Ji,Jd,Jc,Je,JE,Ja,Jb,Jf],[Ji,Jd,Jc,Je,Ja,JV,Jb],[Ji,Jd,Jc,Je,Ja,JV,Jb,Jf],[Ji,Jd,Jc,Je,Ja,Jg],[Ji,Jd,Jc,Je,Ja,Jg,Jb],[Ji,Jd,Jc,Je,Ja,Jb],[Ji,Jd,Jc,Je,Ja,Jb,Jf],[Ji,Jd,Jc,Je,Ja,Jb,Jx],[Ks,Jd,Jc,Je,Ja,Jb],[Ks,Jd,Jc,Je,Ja,Jb,Jf],[Q7,Jd,Jc,Je,Ja,Jb],[Q7,Jd,Jc,Je,Ja,Jb,Jf],[Va,Jh,Jd,Jc,Je,Ja,Jb,Jf],[Ke,Ju,Jd,Jc,Je,Ja,Jf],[Ke,Jr,Jd,Jc,Je,Ja,Jb,Jf],[Ke,Jd,Jc,Je,Jo,Ja,Jb,Jf],[Ke,Jd,Jc,Je,Ja,Jg],[Ke,Jd,Jc,Je,Ja,Jg,Jf],[Ke,Jd,Jc,Je,Ja,Jb,Jf,Jx],[JB,Jd,Jc,Je,Ja,Jg,Jb],[JB,Jd,Jc,Je,Ja,Jb,Jf],[JG,Jn,Jd,Jc,Je,Ja,Jb,Jf],[JG,Jr,Jd,Jc,Je,Ja,Jb,Jf],[JG,Jh,Jd,Jc,Je,Ja,Jb,Jf],[JG,JR,Jd,Jc,Je,Ja,Jb,Jf],[JG,Jd,Jk,Ja,Jb,Jf],[JG,Jd,Jc,Je,Jo,Ja,Jb,Jf],[JG,Jd,Jc,Je,Ja,Jb,Jf,Jx],[Kh,Jd,Je,Ja,Jg,Jb],[Kh,Jd,Je,Ja,Jb,Jf],[Kt,Jd,Jc,Ja,Jg,Jb],[JY,Jn,Jd,Jc,Je,Ja,Jb,Jf],[JY,Ju,Jd,Jc,Je,Ja,Jf],[JY,Jr,Jd,Jc,Je,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1208) (nx := stop_x_7) (decHints stop_P 1445 [0x02302027050035df,0x806bf8841df931df,0xffc7b7bf8bf041df,0x09f800c0b00bb31d,0xdffceb1df141df0c,0x8a31dfd31df0bb31,0x2df08e31df0c808d,0x0e62df103292df05,0xf078fb1df215f96f,0x8bf819f96f07241d,0xbfc41df0800b7bf1,0x2051df8c0f7858fa,0xdf451df951df858f,0xf808009f8b6f2551,0x41df282529f2991d,0x93f06b2df73029fd,0x3493f25c2df23f34,0x15f21dc2dfcc2df4,0x039f78a6f2a91df0,0xe41df2527651df08,0x1dfa6f217f8f41df,0x1df72b6f1232f835,0x4868f3f2df33f036,0xdf691df7fc7af2df,0xf48b705727275791,0x1dfd51dfe51df0b9,0xb84061df8b51dff5,0xb8048c51df161df8,0x1df761df08261df6,0xdf0302fc25bbf266,0x1df561df0207b023,0x1df05205bbf5d2b5,0x525d61df2b61dfc6,0x05202a31df0961df,0x02502c843dfb43df,0x1df2c2c51dfa61df,0xf5071df171df06d6,0x63df0305fc52271d,0xd51dff61df0507b6,0xfc71df02271df6d5,0x302fc2fc49f2b71d,0xa71df0207b0b3df0,0xcbf0549f7d2e51df,0x05fc5fcc6f5f71df,0x71df0507bbb3df03,0xf802c6f4d5f51dfe,0xf981df881df0891d,0xbf25ff81df80fc70,0x0db606b31dffc7be,0xc871df86dbf281df,0x81df6a81dfb31dff,0x1dfdb80ad8961dfc,0xde3dfce3df0308d8,0xf96f0e04df103f1f,0x807781df971df259,0xf02f0b81df96ffc7,0xdffc16ebf125f869,0x91df0c91dffc7b91,0x1df27b0cf2e91dff,0x531df0c1dfadbf38,0x6a81dffc671df09f,0xf0fcbbfcd41df2fc,0x59f2bb244df3834d,0xffc771df15f1c1df,0xc2b81df07a07b91d,0x1df0d91dfe41df2f,0x707b03060cfbb206,0x41dfcc1cf0cc7070,0x74df574df374df0f,0x1df0cc76bf981df4,0x250051df42a1dfc9,0xf2cf24a1df5a1df0,0xd31df0c81df5371d,0x84df884df02ab052,0x2161df79f05201c5,0xa1df52fe3f22cf1c,0x3fb9faa1df083f22,0xfea1df83f79a1dfd,0x3f299f89fd3f2b1d,0xdf52fdbf481df25c,0x1dfd81dfa41df941,0x4df382f29f29f2e3,0xb306a4df722f0227,0xa4df4db4df3422f9,0x2f59f2529b9a4df8,0xdfa6f227f1cf9bf5,0x461df83f03cf79a1,0xa2fa9fba1dfa6f27,0x1df702c3f9b261df,0xfa71df07430340bb,0x07561dfe71dff61d,0x1df19f069f741df7,0xb05ba61df79f04d9,0x06b0702745b05b05,0xfba1dfabf45b706b,0x401e4df5cf40351d,0xf4b1df4a1f01e4df,0xf071dfb71df02e4d,0x0981df4661dff71d,0xff81df641df541df,0x4a1df04e91df041d,0x5b05b05b05bb61df,0x406b06b024026b04,0x1df99f89fabf45b7,0x404040340551df45,0xf6f04b1df4047407,0x1e4df48f0df374df,0x4df4cf1e4df5b1df,0xcbf171dfc71df02f,0xf291df80808761df,0xdffc6bf80fbf391d,0xa1df8b84f91df571,0xb07a1df248c61df5,0xdf56b88b471df548,0x6be61df26b0248a1,0x1df842b1dfea1df0,0xe4df40748bb9f495,0x40240240591df403,0xdf31f04cf4780740,0x49f054b1df4cf474,0xbfebfbbfc6f271df,0x07020d61df2cf277,0xf6b7b07bf0f07202,0x02f4df451f02574d,0x025f2522e4df490f,0x2500cf24bf7078bf,0x6fc3f25bf8c1df75,0x302fc75b1df5cf0b,0xf067072fc53e4df0,0x0784ba9f02075e4d,0xd1df026c1df7c1df,0xf0dc1df252fc1df0,0x205cd4df0302bc1d,0x9f302cc1dfec1df0,0x9f0205703023252c,0x7c6004df367c623c,0x63414df16614df06,0x63a0df3611f34363,0x323a0f3236323261,0xf8b38b3432503df4,0x51e1df37bdf2dfa0,0xf3434348b38b238b,0xb3f4dfa0f5bbb4a0,0x74d4df4ac4df3475,0x0e1df45b05b0420f,0x7bf05df57b24a0f3,0xfd1df2e1dfa0f525,0x57b5015df02027b2,0x04b36fd9fa0f3152,0xd15df04b04b74b03,0xf04bd9f14b34304b,0x28d1df2b704b5e1d,0x5ad1dfed56d1dfeb,0xdd1df1ed24d1df2b,0xb8c4df3d1df4f4df,0x1df31ff0f03fd1f7,0xde1dfee1df7b9bbe,0x7eb19e1df0f1df2b,0xdf4f1df72b72b1ed,0xd1df2b4bf712b2f1,0xbd1dfed57d1df029,0xed1df1025d1df2b5,0x7b2b7b09c4df1313,0x2b7b9bfe1dfce1df,0xb10fd1ae1df1f1df,0x75f1df12b3f1df02,0x30b2df152df0b4bf,0x2df00bc62df10bab,0xbdb7cf872df10ba7,0xcf0c7cfab4040b00,0x438b703df430bab8,0xdf48f2df191f2df0,0xdfef1df6bab47ef2,0xac98b08b248b5ff1,0x63688f4bf1df95f9,0xdfab635e3df2e3df,0x14df06c04df16104,0x6060c7cf314df167,0xdb53fab67cfab404,0x1907cc076abdf1df,0x404cc507cc0f64df,0xdf2406b002df0cc0,0x1dfcf1df194dfe54,0xfab002df28cfabdf,0x46f202df102df214,0xf45bf54df04bf1df,0xf44c4df1475b5f4d,0xc9f1df09dc975d4d,0x1df45b095b102dfd,0xb06c4df14b09cfaf,0x2dfc15df04b34b74,0x4df204b49cf09d20,0xdfb2fa02df23d5c5,0xd7273dc02df27802,0xfb2fb02df2d54df3,0x2a54df3d7272902d,0xf02dfd6f012df53d,0xc0b57573d112df57,0x0bb72df00b7c0b37,0x2df30ba0b3772df1,0xdf320b56f30b34a1,0x13df38b123232903,0x30f47ff2df49b8b2,0x3438b238b5512df3,1076]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[JY,Jh,Jd,Jc,Je,Ja,Jb,Jf],[JY,JR,Jd,Jc,Je,Ja,Jb,Jf],[JY,Jd,Jc,Je,Jo,Ja,Jb,Jf],[JY,Jd,Jc,Je,Ja,Jb,Jf,Jx],[Jy,Jd,Jc,Je,Ja,Jg,Jb],[Jy,Jd,Jc,Je,Ja,Jb,Jf],[Qb,Jn,Jd,Jc,Je,Ja,Jb,Jf],[Qb,Jh,Jd,Jc,Je,Ja,Jb,Jf],[Qb,Jj,Jd,Jc,Je,Ja,Jf],[0x0000ffff0000ff00,Jd,Jc,Je,Ja,Jb,Jf,Jx],[Ka,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Ka,Jd,Jc,Je,Ja,Jb,Jf],[Jn,Jm,Jd,Jc,Ja,Jb,Jf],[Jn,Kj,Jd,Jc,Je,Ja,Jb,Jf],[Jn,J4,Jd,Jc,Je,Ja,Jb,Jf],[Jn,Vi,Jd,Jc,Je,Ja,Jb,Jf],[Jn,Jh,Jc,Je,Ja,Jb,Jf],[Jn,Jd,Jk,Jc,Ja,Jb,Jf],[Jn,Jd,JS,Jc,Je,Ja,Jb,Jf],[Jn,Jd,Vw,Jc,Je,Ja,Jb,Jf],[Jn,Jd,JJ,Jc,Je,Ja,Jb,Jf],[Jn,Jd,Vx,Jc,Je,Ja,Jb,Jf],[Jn,Jd,Jc,Je,0xf0faf0faf0faf0fa,Ja,Jb,Jf],[Jn,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Jn,Jd,Jc,Je,Jo,Ja,Jb,Jf],[Jn,Jd,Jc,Je,Ja,JX,Jb,Jf],[Jn,Jd,Jc,Je,Ja,K7,Jb,Jf],[Jn,Jd,Jc,Je,Ja,Jg,Jb],[Jn,Jd,Jc,Je,Ja,Jg,Jb,Jf],[Jn,Jd,Jc,Je,Ja,Jb,X4,Jf],[Jn,Jd,Jc,Je,Ja,Jb,J6,Jf],[Jn,Jd,Jc,Je,Ja,Jb,Jf,KQ],[Jn,Jd,Jc,Je,Ja,Jb,Jf,Q3],[Jn,Jd,Jc,Je,Ja,Jb,Jf,Q4],[J2,Jd,Jc,Je,Ja,Jb,Jf],[JD,Jd,Jc,Je,Jl,Ja,Jb,Jf],[JD,Jd,Jc,Je,Ja,Jb,Jf],[K0,JR,Jd,Jc,Je,Ja,Jb,Jf],[K0,Jd,Jc,Je,Jo,Ja,Jb,Jf],[Ju,JF,Jd,Jc,Ja,Jb,Jf],[Ju,Jm,Jd,Jc,Ja,Jb,Jf],[Ju,JM,Jd,Je,Ja,Jb,Jf],[Ju,Jz,Jd,Je,Ja,Jb,Jf],[Ju,JH,Jd,Jc,Ja,Jb,Jf],[Ju,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Ju,Jj,Jd,Jc,Je,Ja,Jf],[Ju,JR,Jd,Jc,Je,Ja,Jb,Jf],[Ju,Jd,Jk,Jc,Ja,Jb,Jf],[Ju,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Ju,Jd,Jc,Je,Jl,Ja,Jf],[Ju,Jd,Jc,Je,Jo,Ja,Jb,Jf],[Ju,Jd,Jc,Je,Ja,QT,Jb,Jf],[Ju,Jd,Jc,Je,Ja,Jg,Jb],[Ju,Jd,Jc,Je,Ja,Jg,Jb,Jf],[Ju,Jd,Jc,Je,Ja,Jb,Jf],[Ju,Jd,Jc,Je,Ja,Jb,Jf,K9],[Jw,Jd,Jc,Je,Ja,Jb,Jf],[0x00ff00f000ff00f0,Jd,Jc,Je,Ja,Jb,Jf],[Jr,JF,Jd,Jc,Je,Ja,Jb,Jf],[Jr,JF,Jd,Jc,Ja,Jb,Jf],[Jr,Jm,Jd,Jc,Ja,Jb,Jf],[Jr,Kj,Jd,Jc,Je,Ja,Jb,Jf],[Jr,J4,Jd,Jc,Je,Ja,Jb,Jf],[Jr,JM,Jd,Je,Ja,Jb,Jf],[Jr,Jz,Jd,Jc,Je,Ja,Jb,Jf],[Jr,Jz,Jd,Je,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1208) (nx := stop_x_7) (decHints stop_P 1733 [0xdf3637c630f035df,0xf16814df067c6004,0x36d2f3436363214d,0xcc0cc6401df3624f,0xf47cc0cc9bcc30f7,0x30fcc412df34cc30,0xdf45b954df043414,0x76d4df49b475b3e4,0x12df740df6b5b45b,0x41312df45b1b45b2,0xf34b74b04b34b343,0xf131b4b3434bb15d,0xb754df17b17bdd1d,0xf732df71b0d1bec1,0xb405df11b51f0e0d,0xf1b622dfec822df1,0x22df1222df0da22d,0xe22dff22dfe12dfc,0xf132df1b1fd1df1b,0x1b70d11b7ec1422d,0x532df332df732df7,0x1df15bf7022df11b,0xbec1b854df1010ed,0xf11b01e0df71b0d1,0x22df1b832df7215d,0xdb22df1b722dfec9,0x12dfd22df1322df0,0x232df1b11b032dff,0xf70d11b7ec1522df,0x22df11b632df432d,0xb2df135bf832df71,0xb17b0b10be6f30b2,0xd3df163600b10b00,0x0617b616ff3df13b,0x32e6f061a32df616,0xe6fbba1932df27b2,0x04b74b03012a32df,0xc304b04b343715df,0x037c30260c24df37,0xf3a30b0c0b8d0bbb,0x0b313f742df1142d,0x442dff32df242df1,0xc0b8d3531df342df,0xf60df373037c30b0,0xb8d0b3042df542df,0x42df1310b0c0b310,0xdfab10f09f15f8d6,0x52df0b042dfcb352,0x852df02ccbc43df7,0xdf352dfab10fab2c,0xfcb0b552dfd4f452,0x52dfa52dfcb0652d,0x0310f300ba31df09,0x3b00c3b10f39030c,0x2df0c0b0c3b0c10c,0x9090b00b0c0bdbb5,0x10ca62df0b10f1af,0xc0bb52df1af1010b,0x0c010c100c010c00,0x0dff14dfd14df37b,0xabbcf3352dfacf67,0xf52df3be4fab17cf,0x2df131062dfb52df,0xbb31df96f162dfe5,0x3b02362df10facfa,0x84df662df0b542df,0xfab1c762df01c3b9,0x2df8cf262df10fac,0xdf3b0562df3b0b46,0x0bd31df0862df962,0x10f39030b010f303,0xab0b262df10f100b,0xf39030b010f3030b,0xb362df10f100b010,0xb0b8d0b6bcf0bab0,0x0bbcfab4040b00ba,0x18d452df0b1018d1,0xb0b1017100b00b02,0xf39030c0310f30ba,0x6530c010c3b0c110,0xf37c23ba4df30f52,0x52df462df39b6b4d,0xb1010c00c00b00b5,0x95b0e31dfb62df10,0xf562df11d4df5b10,0xdf0b100c00b0652d,0xb3cd14df319f1252,0x4df30b30b7c0b0c0,0x52df662df8f4dfbf,0x10130c00c00b00b7,0x0950f0141df272df,0xf762df3038f4df41,0x0ccd0df10b01852d,0xdf1c42df0b13b0c0,0x0beb0b7be52df241,0xdf805df1717b0b0c,0x72df0c642df173d1,0xf0be52df7b9f4df2,0xfeb1eb1952df862d,0xc10b1802df0bf72d,0xf02df0bd72df0c10,0x2dfe12dfc72df10c,0x601fc7bf8bf10bb6,0xf21713915df13152,0x7d0fa05df171af4d,0xbab10a52df962df1,0xf10c10beb902df10,0x310b0c110f10e72d,0x7bf8bf10b0f12df1,0x15df37c0b30b30b3,0x0b672df10b30b34a,0x0bdbf52df1ac1df0,0xdf372df0b30b10b0,0x8df52dff9f404df4,0x2df10b1d62df0b0c,0xf14df1bc1df00b97,0x0171bf4dfa15df30,0xc00c062df00b0101,0xef4df472df030100,0x0c1072df00c062df,0x2df030100b162df0,0x72df162dfff4df57,0x32df7fc0e6f00b11,0x0f0c32df2102102e,0x1df21b42df842df2,0x2df20f9b7f4df12d,0xdf882dfc82df07b8,0x19f1dfe82df01d82,0xa82df092df0982df,0x1df73212df1f82df,0x23526527cf92df74,0xc72f7b4df9b7c37c,0x1a2df0a2dff92df7,0xbb92df5a2df3a2df,0x30c0b0c0b3c0b3c0,0xf2e0dfea2df7a2df,0x41df8a2df30ba92d,0x0c0b3c0b0a2df7c9,0x2df7792df7c37c0b,0xdf7c7aa2df91f0da,0xf6a2df0b4a2df2a2,0xb3c0b3c0b3c3c92d,0xb37c0c0b0c0b0c30,0xfca2df0bf9a2df30,0x07a41df9bf0bba2d,0xc10193cc30cc0173,0x325b15b0dc915b0d,0x232323255d303232,0x3dfcb0cb0042dfcb,0xb2df2ccb9b2df283,0x52522cbb2df0cb0c,0xfcb8b2df7b2df2cb,0xcbab2df9b2df2547,0x3526d303535351bf,0x57d3032323253235,0xd30353533d323232,0x37c37b3532353524,0x2bb03232c24df37b,0x3fec2df1fb2df3a3,0xdf22c2df12321232,0x52bb37b3d41dfe41,0x3c2df1eb2df3523d,0x37b2df1c2df53e0f,0xf0173032523b1252,0x1526510139b10950,0xb2df4c2df10c2df2,0x0542df3bf41df148,0xbccf25d24df3b03b,0xc2df03b09c2df1c3,0x2df23b5db2df21c8,0xcf52a5f3b4c2df1c,0xf323298f3b7c2dfc,0x3ffc2df1239b8b4d,0x329fa6f2ac2df129,0x35259b2dfccf237c,0x2df12523b2525252,0x5df1095b03e0dfbc,0x2df7c2df13039b12,0x416b2df2152125ab,0x10150f95b4351df1,0x2bb2df8c2df3139b,0xf16b2df214152125,0xf17b17b642df651d,0x90f405df1712e24d,0x2c2df5125ac2df27,0xdf2022df0d2df152,0x215df13121b6fac2,0x90fb05df17121710,0x212122df13152517,0x232373032323b6f1,0x18b4df30fb1b0123,0x2125cb2df9c2df17,0x2df193f239f11b15,0xb24df400fb42df94,0x0df0426b245b81f2,0x73e4df46b2df245e,0x2df48d2df5b72abf,0x4d2df6b9d2df5b7d,0x2df252dfad2df00f,0x00f0e1df4cd2dfbd,0x5b45d2dfdd2df5b7,0xb6b5baf1dfed2df4,0x2df6d2df2e2df6b5,0xb2df312df0e2dffd,0x730323abf1e2df76,0x913df09023032323,0xac96b3ac6b032323,0x23723df036b36b10,0x2323aba13df37b5d,0xf6e2df0ace13df5d,0xf5d306b936b37f2d,0xf2cab2c22cacb51d,0x2c022c5733df633d,0xf6e2dfac643df2c2,0x2ccb48e2dfcb7e2d,0xe2df2c9e2dfac41f,0x90c51dfa3f2ccb4a,0x23235453df3250df,0x93bac36b0936b0ac,0xdf6b1af9298b26b3,0x08b298b5a53df953,0x8b16f2df9ac8b06b,0x342f6b8b34f6bac9,0x63df37b6d673dfac,0x63df6d23b63dfac1,0x51df6d3ac3ac3ac5,0x38b09a3df308b02d,0xb36e2df0ac398b02,0x37e2dffe2df0ac98,0x37b7d23ab38b098b,0x3df7d23bc32aa3df,0x35e2df0ee2dfacfa,0x0e51df7d308b398b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[Jr,JH,Jd,Jc,Ja,Jb,Jf],[Jr,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Jr,Jd,Jk,Jc,Ja,Jb,Jf],[Jr,Jd,JS,Jc,Je,Ja,Jb,Jf],[Jr,Jd,JJ,Jc,Je,Ja,Jb,Jf],[Jr,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Jr,Jd,Jc,Je,Ja,Jb,J6,Jf],[0x00ff00ff00f000f0,Jd,Jc,Je,Ja,Jb,Jf],[0x00ff00ff00ff0000,Jd,Jc,Je,Ja,Jb,Jf],[J3,Jd,Jc,Je,Jl,Ja,Jb,Jf],[KC,Jz,Jd,Ja,Jb,Jf],[KC,Jd,Jc,Ja,Jb,Jf],[V8,Jh,Jd,Jc,Je,Ja,Jb,Jf],[JF,Jd,Jc,Je,Jo,Ja,Jb,Jf],[JF,Jd,Jc,XJ,Ja,Jb,Jf],[JF,Jd,Jc,0xf5f5f5f500000000,Ja,Jb,Jf],[JF,Jd,Jc,Jl,Ja,Jb,Jf],[JF,Jd,Jc,Jo,Ja,Jb,Jf],[JF,Jd,Jc,Ja,XV,Jb,Jf],[JF,Jd,Jc,Ja,Jg,Jb],[JF,Jd,Jc,Ja,Jg,Jb,Jf],[JF,Jd,Jc,Ja,Jb,Jf,Q1],[JF,Jd,Jc,Ja,Jb,Jf,Jx],[Jm,Jz,Jd,Ja,Jb,Jf],[Jm,Jh,Jd,Jc,Ja,Jb,Jf],[Jm,Jj,Jd,Jc,Ja,Jb,Jf],[Jm,JR,Jd,Jc,Ja,Jb,Jf],[Jm,Jd,JJ,Ja,Jb,Jf],[Jm,Jd,Jc,Jl,Ja,Jb,Jf],[Jm,Jd,Jc,Jo,Ja,Jb,Jf],[Jm,Jd,Jc,Ja,Jg,Jb],[Jm,Jd,Jc,Ja,Jg,Jb,Jf],[Jm,Jd,Jc,Ja,Jb,Jf,Jx],[Kj,Jh,Jd,Jc,Je,Ja,Jb,Jf],[Kj,JR,Jd,Jc,Je,Ja,Jb,Jf],[Kj,Jd,Jc,Je,Jo,Ja,Jb,Jf],[Kj,Jd,Jc,Je,Ja,Jb,Jf,Jx],[J4,Jh,Jd,Jc,Je,Ja,Jb,Jf],[J4,JR,Jd,Jc,Je,Ja,Jb,Jf],[J4,Jd,Jc,Je,Jo,Ja,Jb,Jf],[J4,Jd,Jc,Je,Ja,Jb,Jf,Jx],[Qe,Jd,Jc,Ja,Jb,Jf],[Vi,Jh,Jd,Jc,Je,Ja,Jb,Jf],[JM,Jd,Je,Jl,Ja,Jb,Jf],[JM,Jd,Je,Jo,Ja,Jb,Jf],[JM,Jd,Je,Ja,Jg,Jb],[JM,Jd,Je,Ja,Jg,Jb,Jf],[JM,Jd,Je,Ja,Jb,Jf,Jx],[Xb,Jd,Jc,Je,Ja,Jb,Jf],[Kv,Jd,Jc,Je,Ja,Jb,Jf],[JC,Jd,Jc,Ja,Jb,Jf],[0x33003300ff00ff00,Jd,Jc,Je,Ja,Jb,Jf],[Vm,Jd,Jc,Je,Ja,Jb,Jf],[Jt,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Jt,Jd,Jc,Je,Ja,Jb,Jf],[Vp,Jd,Jc,Je,Ja,Jb,Jf],[QJ,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Qg,Jd,Jc,Je,Ja,Jb,Jf],[QK,Jz,Jd,Ja,Jb,Jf],[Qs,Jh,Jd,Jc,Je,Ja,Jb,Jf],[Jz,Jd,Jk,Ja,Jb,Jf],[Jz,Jd,Jc,Je,Jo,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1208) (nx := stop_x_7) (decHints stop_P 1308 [0xb4d4c3dfac3035df,0xf4d233d356b3df37,0xf4d3ac3ac3acab3d,0x3dfbbc74dfa3f51d,0x5224df37bfd3dfdd,0xb044dfbb23532323,0xe2dfce2df3098b08,0xf2df34333ff3fbbd,0xb1c061dfbb8e2df0,0xfac624df324df1ca,0x4df1c21c021c494d,0x3bfe2dfbe2dfac38,0xfacb5f1c3b40f2df,0xb45f2dfbf1df4f2d,0xab9161dfa01df1c3,0x08b238bac0724df3,0x4f2dfac08bac398b,0x424df4ab48b0398b,0x8bac8b34542824df,0xc5f9ac9498b08b24,0x9bb01df49e2df941,0x35323235924df37c,0x6a4df2b15df5b4df,0x909ae2df5f2df39b,0x4168fcaf9b16b090,0xdf6bf9f4261df9b3,0x08b248b5a24df524,0x2df9ac0d4df98b34,0x419f2df6b67f402f,0xac2323cc1df47a8f,0x032323050f2ac371,0x0e3df39b23012371,0x2320bb4df9b52652,0xdfd03df9b6a4df23,0x3dfa03dfe03dfc03,0x3df77f9ba92df1f0,0x8b98b4949b03df01,0x1419e0dfdaf9b16b,0xc2bc461dfe01df9b,0xdf0413df2ab2ab2b,0x13df2ab2ab2525e2,0x2c3df3b026e2df05,0x09db3dd3b0db01dd,0xdb3bdb1dd87f3db3,0x7d4df6b019029070,0xb06b105d0290dc97,0x02ab020202020936,0x7c25205d2813df03,0xf0d13df5db13df32,0x3df325da03dfae0d,0xdf513df9dc266fc1,0x3df6b01902902594,0x01902905d20f5df1,0xdf4d2df5d25d06b9,0x020561df5d36bc13,0xdf27b525df252023,0x2222df223df5d623,0x27b2925df5d25bbf,0x2322df5d35d2ab5d,0xbbf5d2b8f323df5d,0x23dff13df0202020,0xdf323df035d30231,0xf2ab2ab2bc202523,0xdabdd27e2df0a23d,0x3dfb23df352dfabd,0xcf23df923dfcb6e2,0x3df352dfab2ccb02,0xd0df133df5b0df03,0xb0333dfcb6233dfd,0x61df0433df533dfc,0x23dfc23df5252ad9,0x42dff32dfd43dfae,0xa02c933df0823df0,0x2df2506033dfab2c,0xdf28e2df0a33df7b,0x02c22c50b33dfc33,0x3dfd33df0cc2c02c,0xbc202c08b2dfcce3,0xf2452dfab133df52,0x043df25d5fabd33d,0x59e2df111df143df,0xdf3ce23dfd23df52,0x2df233dfc92dfb92,0xf2597f3ce33df255,0x443df2c243df9b2d,0xdf22cb03dfbe0df0,0xb3f543df343df9b2,0x23df513dfdcae2df,0x333df882df2c02ca,0xcdc04a33df652df0,0xc22c02c043dfdc22,0xb2df4343df5d2df2,0x252a61df743df2ca,0xb2c952dfeb433df5,0xf2c2b33df59e1dfe,0x5d61df2422dfe43d,0x02ca52df0533df52,0xb2cc33df2ae1df2c,0x53df2c2525a7f2ce,0xbff43df2c2522df3,0xf143df0d61df2c22,0xac743df0cb4b543d,0x0dd02253dff43df0,0xb0db3bdd2c3df3b3,0xf3bdb309db3dbdd3,0x73b07db3bdb1db44,0x039502073b06b010,0x93c3df06b090106b,0x09dc978d4df6b0dc,0x6b09dc1dc29982df,0xb3b0acfb9d3b06b3,0xaf636db09d393b3f,0x10161dba04df6dd1,0xf90960db60cb52df,0xb6e5f1af6b52df1a,0x0cc1b64df90cc07d,0xdc5b06b090cc0909,0xb195b295b2294df9,0x06b5ba82df09dc95,0xb0b53df6d2df6b5b,0x04b02fb4b1394dff,0x04b90b53df9d4bfb,0x2b7f3e53df2353d2,0x3030db576f3f53df,0xdb1db01db10c3df0,0x6d263df357c52db0,0xc03dfce0df0463df,0xfdc5c8f363df356d,0xf6d26d0dc20fdc20,0x1df6d34363df7d2d,0x63df57bc25df52f6,0xdf5622df763df6dc,0x57b5f25df6d52271,0x2df6d36d5d63df6d,0x6d561f863df6d572,0x863df0ac030271df,0xf94df030502a63df,0xb10f202e63df0272,0x27473df07073df2a,0x2373df10f273dfab,0x313df230573df2ab,0x3dfd32df0773dfab,0xb73dfa73dfab0287,0x2d73dfcf1dfc73df,0xbe2df0e73dfdb2df,0x2371dff73df083df,0x7b74df0207072020,0x3070412df3283df0,0x0a30f37c8ca30fcd,0x8caa34dfbba054df,0x142df3983df883df,0xdfa83dfe1fac83df,0xfd83dfeb2dfa3b83,0x0fe83dff83dfce2d,0xcd2a28ccd0a0acd3,0x30f37c983df883df,0x5df0a93df993df7a,0xf7093df193df0a32,0xa3823df293dfcd30,0xd8ccd8c3cdacdacd,0x3a3493df393df8cc,0xf693df593dffb2df,0x93df893dfde2dfd8,0xf030671df771dfa7,0xfccc93df0fc7f24d,0x1e3df38ca0700c2d,0xa1d93df8cabbe6f0,0xabb1e93dfa4af0a7,0x6373037c36db6ad3,0x16ad63923df0a3df,0xfdb1a3df1316db63,0x73dfab2871df971d,0x05a3df2ab5ab2bca,0xdd273df3602ee2df,0x9af3630960631060,0x5ab256ab66a3dfdd,0xba3df2aba73df2ab,0x13df5bdc02fe2df0,0xdf0dc95b01905b05,0x1905b07da23dfba3,2472215984]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[Jz,Jd,Je,Jl,Ja,Jb,Jf],[Jz,Jd,Je,Jo,Ja,Jb,Jf],[Jz,Jd,Je,Ja,Jg,Jb],[Jz,Jd,Je,Ja,Jg,Jb,Jf],[Jz,Jd,Je,Ja,Jb,Jf,Jx],[JH,Jd,Jc,Jl,Ja,Jb,Jf],[JH,Jd,Jc,Jo,Ja,Jb,Jf],[JH,Jd,Jc,Ja,Jg,Jb],[JH,Jd,Jc,Ja,Jg,Jb,Jf],[JH,Jd,Jc,Ja,Jb,Jf,Jx],[Xn,Jd,Jc,Je,Ja,Jb,Jf],[Vr,Jd,Jc,Je,Ja,Jb,Jf],[Jv,Jh,Jd,Jc,Je,Ja,Jb,Jf],[Jv,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Jv,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Jv,Jd,Jc,Je,Ja,Jb,Jf],[K3,Jh,Jd,Jc,Je,Ja,Jb,Jf],[Jh,Jj,Jc,Je,Ja,Jb,Jf],[Jh,Jd,Jk,Jc,Ja,Jb,Jf],[Jh,Jd,JS,Jc,Je,Ja,Jb,Jf],[Jh,Jd,JJ,Jc,Je,Ja,Jb,Jf],[Jh,Jd,Vx,Jc,Je,Ja,Jb,Jf],[Jh,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Jh,Jd,Jc,Je,Jo,Ja,Jb,Jf],[Jh,Jd,Jc,Je,Ja,Jg,Jb],[Jh,Jd,Jc,Je,Ja,Jg,Jb,Jf],[Jh,Jd,Jc,Je,Ja,Jb,J6,Jf],[Jh,Jd,Jc,Je,Ja,Jb,Jf,Q3],[Jh,Jd,Jc,Je,Ja,Jb,Jf,Q4],[Jp,Jd,Jc,Je,Ja,Jb,Jf],[Jp,Jc,Je,Ja,Jb,Jf],[Kf,Jd,Jc,Je,Ja,Jb,Jf],[Xt,Jd,Jc,Je,Ja,Jb,Jf],[Xu,Jd,Jc,Je,Ja,Jb,Jf],[KE,Jj,Jd,Jc,Je,Ja,Jb,Jf],[Jj,Jd,Jk,Jc,Ja,Jb,Jf],[Jj,Jd,Jc,Je,Jl,Ja,Jb,Jf],[Jj,Jd,Jc,Je,Jo,Ja,Jb,Jf],[Jj,Jd,Jc,Je,Ja,J1,Jb,Jf],[Jj,Jd,Jc,Je,Ja,Jg],[Jj,Jd,Jc,Je,Ja,Jg,Jb],[Jj,Jd,Jc,Je,Ja,Jg,Jb,Jf],[Jj,Jd,Jc,Je,Ja,Jg,Jf],[Jj,Jd,Jc,Je,Ja,Jb,Jf,Kk],[Jj,Jd,Jc,Je,Ja,Jb,Jf,Jx],[Jj,Jd,Jc,Je,Ja,Kr,Jf],[Xw,Jd,Jc,Je,Ja,Jb,Jf],[KJ,Jd,Jc,Je,Ja,Jb,Jf],[J8,Jd,Jc,Je,Ja,Jb,Jf],[KK,Jd,Jc,Je,Ja,Jb,Jf],[KL,Jd,Jc,Je,Ja,Jb,Jf],[KL,Jc,Je,Ja,Jb,Jf],[JR,Jd,Jk,Jc,Ja,Jb,Jf],[JR,Jd,JS,Jc,Je,Ja,Jb,Jf],[JR,Jd,JJ,Jc,Je,Ja,Jb,Jf],[JR,Jd,Jc,Je,Jl,Ja,Jb,Jf],[JR,Jd,Jc,Je,Ja,Ql,Jb,Jf],[JR,Jd,Jc,Je,Ja,Jb,J6,Jf],[JR,Jd,Jc,Je,Ja,Jb,Kr,Jf],[JR,Jd,Jc,Je,Ja,Jb,Jx]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1208) (nx := stop_x_7) (decHints stop_P 1577 [0xca3df327c25035df,0x3dfde0df0ea3df7d,0xc286fda3df327dd0,0x5b0413df5b5a3dfd,0x7d027d20f95b0190,0x8d2df7d27d05b910,0x5a71df7d35bda3df,0x3df7d3d27bd25df2,0x7d27b49f2822df1b,0x2df7d37d3d27b2ab,0x2911df2b3df7d292,0x2b3df037d3049f7d,0x3df357c52024b3df,0x3df16f09b3df4d7b,0xa11df8b3df354de0,0x4d0dc20fdc20fdc5,0x35b8b3df9d2df4d2,0x7b625df52e71df4d,0x5a22dfcb3df4d3d5,0x7b5a25df4d57bc6f,0x4d5b22df4d34d3d5,0xc6f4d5b11dfdb3df,0xfb3dfdb3df0ac030,0xf02024a3df030502,0x0f02250df2020c3d,0xf2250df78c073b21,0x0f2310f2c3df250d,0xd92df62303c3df21,0x83df0db6062a2df3,0x63db63c6310130f6,0xdf7c3dfe2f6c3df3,0x3dfb23df8c3dfeb0,0xdf7ce92df281df9c,0x6bb0bb3a026024a2,0xdfaad3df3a6db63c,0xfac3df7c983df883,0xc3dfd93df5af8d3d,0x3dfc23dfbc3df367,0x81dfcc3dfec3dfdc,0x6527cf92df932df3,0x3df393df783df352,0xdf7cb1f9b4df9b49,0x3df0d3df0a2dff92,0xdb6db170df63c6d2,0xdfeaf9d3df2d3df3,0xc481df3d3df36f03,0x3df6db63c60a2df7,0x5c3df330f983df88,0x73a3dfc2f07d3df7,0x3c3e23df1d3df67c,0x6db6db3170df63c6,0xf3bf4d3df3637cdb,0xdbf59f65d3df6d3d,0xdf610db60b82df10,0x6c3df0950f0912a3,0xfbe3dfae3df17134,0x237c3df781dff23d,0x7c3df7b6db6ab636,0xb6ab6f2fae3df363,0x3dfef3df37c3df6d,0xf3df5f3dfb83dfa8,0x93dff1f04f024dfd,0x6ab3033df6f3df6e,0xfdb6db6db36ab6ab,0x11df8f3df3637f3d,0xcf3dfaf3dfbf3dfd,0xa81dfb81df69f3df,0xa3dfddacfaba32df,0xb61d3df8c3dfab26,0x3b01cbe3df0a3df3,0xacfabb73dfddab1c,0xf504dfdd54f6f3df,0x04df3b6604dfdf1d,0xf0804df904df3b07,0xf6309606ab36c81d,0xd106dd64f363273d,0x60bbcf6ab6504dfd,0x6bcfab40460dd6ad,0x3df6101ad16c7fab,0x3df130606021ad13,0xc5265236ab6106e6,0x2dfc1f39b3217c67,0xfd7f7f3df2a2df1a,0x0db0606233df604d,0x81dfb04df16101db,0x4d3df020f095b09d,0x8f3dfb82df130314,0x0db060333df704df,0xe52df69f1ad2df61,0xdf1717b6db6eb67b,0xdf9c3df7dd1df905,0x52df7b1a3df165d3,0x9f3dfaf3dfbe1dfe,0xb1eb1433df804df6,0xb161a02df6c14dfe,0xb012df6a14dfdb1d,0x04dfc22df914df1d,0x26021fcebf25f16b,0x6d3df3ed1df13171,0x131721fc05df1712,0xbcf3dfbf3dfce1df,0x0533df904df63f17,0xdb16ebb02df16ab1,0x316db1dd10b14df1,0xfebf25f160d22df1,0xdf6e3df6060cf52d,0x52dff9f4043619e3,0x2ff9f204df6f9f6f,0xdf161d04df6dbad1,0x062df1dc1df06514,0xf3df0f3df0db0db0,0x0db0db062df03011,0x06162df0db1014df,0xdf03014f3df2f3df,0x14df03404df06162,0x535323fc0e6f0611,0xa3df3732fd3df323,0x9c3163df9caa3df9,0xa13df913df36b3df,0x24df071e1df224df,0x1df0424df3633df3,0x73953df524df03ef,0xc8a3df7a3df691df,0xf35b3df9c3063df9,0xdfcd3df713df613d,0x733df624df9c7cd1,0x1df824df9c3724df,0x4df9c453df39c7ff,0xdf3924df7a53dfa2,0xdb6ad23791df7512,0x4fc24df3037367c3,0xad63833dfd24df68,0xbe24df1316db6316,0x20dd3991dfa91dfd,0xd2aaf3232dd23071,0x32323071232dd23d,0x1df7bbb0232ddf7f,0xbb5bb2bb2bb5bbfe,0x0950f0cca0b93df3,0xdfbbac83df1ac3df,0x4df7b45f3df7b234,0xfbb134df1933df03,0x1d3dfbc3df25b91d,0x542df242dfa84dfa,0xca01c034df0293df,0xc2df52066f3dfab1,0x4df20f2df0b34df1,0xdf3a7c37cc34dfd3,0xb3493df393dfaeb4,0x3a2df7c82fab4df9,0xbb32327f3df4a2df,0xe34dff34df232bb0,0x05dfbbabb095b05b,0x4d3dfb42dfa42df1,0xd83dfbd4df3144df,0xf20fbb693df593df,0xa33dfb34df048f3d,0x2dfbb2bb02020202,0xad91dfbb3cd2dfbd,0x7fa130faad3df38c,0x35a2a7b32ef3df30,0xb32a144df3a328c5,0x523d52a644df1a0b,0xf342df644dfcc3df,0xf3df31f43f7be83d,0x33dfc34df2de1df9,0x02df2454df52525b,0x2df5354df252525c,0xf2e22df944dfbb11,0xf205dfa5d3dfdc3d,0x7b793df642df442d,0xee1dfaf3dff0f65f,0x2df744dfbb5257b2,0x0cf2c2dfe34df2f2,0x7b07b893df16d3df,0x7bf0f65fd05dfbba,0x57b2fe1dfbbbf3df,0x2f34df032df3bb52,0x0cf02e8f844dfbb1,0x83df1ec3df023d02,0x31f43fa44dfbb7bf,0x34df27bbbcf3df7b,0xb21525bb01c33dfd,0x1dfb44dfbb3bb52b,0x0742df8d3df8cae1,0xf8cdf3dfabb234df,0x4dfbba3544df3c2d,0x34df302d02a7baa4,0xf3a734df534df071,0x307b934df04bf93d,0xdfb44df0844df3bb,0x0f320202f44dfe44,0xbb3217b375f8c123,0x1313bd3df12154df,0xff3dfe6f9b2583df,0x230f7cfc3df21272,0x30f7a85f0a7654df,0x954df3230f6004df,0xe3df3e3df52021df,0xf2483dfad42df3a5,0x04dfab527a07b54d,0x0f54df2e54df5061,0xe3df7e3df251f2df,0xf2383dfae42df3a9,0xdff9f2527a07164d,0xf0464df52f9f6204,0x5230371232522f2d,0x523294f764df3232,0x4df26af3564df232,0x01c01c02121df386,0xf002df964df0cc1c,0x201c04c2dfcca64d,0xc010cc039cc50790,0x20909964df07cc0c,0xf9419abcc0404050,0x526527c9b404d33d,0x0183df9b0ca4df9b,0xc93df29b283df39b,0x09e33dfa64df9b7c,0x19b0e64df16b0909,0x106b037101cf9b34,0x04cc206b090c64df,0x401074df90cc7404,0x64df1013743cc107,0xdf6b010d64df4a07,0x07304037cc141e53,1527283]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[Kg,Jd,Jc,Je,Ja,Jb,Jf],[Qu,Jd,Jc,Je,Ja,Jb,Jf],[Xz,Jd,Jc,Je,Ja,Jb,Jf],[0xaaaaaaaaa0a0a0a0,Jd,Jc,Je,Ja,Jb,Jf],[Qv,Jd,Jc,Je,Ja,Jb,Jf],[XB,Jd,Jc,Je,Ja,Jb,Jf],[Jd,Jk,JS,Ja,Jb,Jf],[Jd,Jk,Jc,Jl,Ja,Jb,Jf],[Jd,Jk,Jc,Jo,Ja,Jb,Jf],[Jd,Jk,Jc,Ja,Jg,Jb],[Jd,Jk,Jc,Ja,Jg,Jb,Jf],[Jd,Jk,Jc,Ja,Jb,Jf,Jx],[Jd,J5,Je,Ja,Jb,Jf],[Jd,Qw,Jc,Ja,Jb,Jf],[Jd,JS,Jc,Je,Jo,Ja,Jb,Jf],[Jd,JS,Jc,Je,Ja,Jb,Jf,Jx],[Jd,0xcc00cc00cccccccc,Je,Ja,Jb,Jf],[Jd,Qj,Je,Ja,Jb,Jf],[Jd,JJ,Jc,Je,Jo,Ja,Jb,Jf],[Jd,JJ,Jc,Je,Ja,Jb,Jf,Jx],[Jd,Qk,Je,Ja,Jb,Jf],[Jd,Jc,0xf000f000ff00ff00,Je,Ja,Jb,Jf],[Jd,Jc,Je,XJ,Ja,Jb,Jf],[Jd,Jc,Je,J9,Jl,Ja,Jb,Jf],[Jd,Jc,Je,Jl,Jo,Ja,Jb,Jf],[Jd,Jc,Je,Jl,Ja,Jg,Jb],[Jd,Jc,Je,Jl,Ja,Jg,Jb,Jf],[Jd,Jc,Je,Jl,Ja,Jb,Jf],[Jd,Jc,Je,Jl,Ja,Jb,Jf,JP],[Jd,Jc,Je,Jl,Ja,Jb,Jf,Jx],[Jd,Jc,Je,Jl,Ja,Kr,Jf],[Jd,Jc,Je,0xff000000ff00ff00,Ja,Jb,Jf],[Jd,Jc,Je,JU,Ja,Jb,Jf],[Jd,Jc,Je,JQ,Ja,Jb,Jf],[Jd,Jc,Je,KN,Ja,Jb,Jf],[Jd,Jc,Je,Kc,Ja,Jb,Jf],[Jd,Jc,Je,Jo,Ja,Ql,Jb,Jf],[Jd,Jc,Je,Jo,Ja,Jb,J6,Jf],[Jd,Jc,Je,Jo,Ja,Jb,Kr,Jf],[Jd,Jc,Je,Jo,Ja,Jb,Jx],[Jd,Jc,Je,JE,Ja,Jb,Jf],[Jd,Jc,Je,QQ,Ja,Jb,Jf],[Jd,Jc,Je,JO,Ja,Jb,Jf],[Jd,Jc,Je,QS,Ja,Jb,Jf],[Jd,Jc,Je,Qy,Ja,Jb,Jf],[Jd,Jc,Je,Ja,J7,Jb,Jf],[Jd,Jc,Je,Ja,0xff00ff00ffccffcc,Jb,Jf],[Jd,Jc,Je,Ja,JV,Jb,Jf],[Jd,Jc,Je,Ja,0xff00ffaaff00ffaa,Jb,Jf],[Jd,Jc,Je,Ja,0xff00ffccff00ffcc,Jb,Jf],[Jd,Jc,Je,Ja,0xff00ffffff00ff00,Jb,Jf],[Jd,Jc,Je,Ja,XV,Jb,Jf],[Jd,Jc,Je,Ja,0xff0fff0fff00ff00,Jb,Jf],[Jd,Jc,Je,Ja,JX,Jb,Jf],[Jd,Jc,Je,Ja,J1,Jb,Jf],[Jd,Jc,Je,Ja,0xffaaffaaff00ff00,Jb,Jf],[Jd,Jc,Je,Ja,0xffccffccff00ff00,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1208) (nx := stop_x_7) (decHints stop_P 1309 [0xfc703de3df0035df,0x2dfcc274df834df0,0x4df574df3f2df05c,0x04df02434df03747,0xf030612df3674df3,0x20203fe3df05774d,0x03d02ab202f33df0,0x4d20202031f3df05,0x4df302734df30202,0x34f3dfa74df03093,0x2bb20206404df020,0xb504df373dfc73df,0x4fab964df2262dfa,0xdfe74dfd74df2bca,0xdf5d73df4f2df221,0xf5a2df3c1d3df0d3,0xf2462df604df6a2d,0xfccf52573f3ca64d,0xf0df0184df1cf74d,0x84dfccf21c013df0,0xdc5f2dff8f284df0,0xf1c01cba3dfe73df,0xf562df0704dfc82d,0x2dfd74dfdc04b34d,0x4dfdd2df1c21c010,0xf484df1c7c2df408,0xeb804df5f73df279,0xf20f1dfeb1c862df,0x4df1c25725dfc34d,0x083df2cf2132dfb8,0xc01c962df0904df5,0xeb1cd34df21f1df1,0x252b25df1c2f5f1c,0xf1c2232df094df1c,0x02cf1c2421dfc84d,0x4df502202dfe74df,0xf0ac484df03b4b28,0x73df502f84dfc84d,0x2a62dfe9fa04df29,0x4df2508fe9fb64df,0xf2df521df394df29,0x2df0594df2ab2ab6,0xf09dc9573df0927f,0x9d4df95b0dc1d82d,0x095bdc5bd74dfdc7,0xac04b04b035b935b,0x4b3930304be74df0,0x3d727232173df3d0,0x8f3c64df232f63df,0x2621df3a94df23d1,0x545be82df09dc949,0x5bdc043df941975b,0xb0b94dfed2df45b0,0x43df4b2d04b02d14,0x04b4b94df02d4b01,0xf2b4f3d64df23252,0x720205721df3e94d,0xa3df2020202307b0,0xb13df7b3df263dfc,0xdf12d3dffa2df39b,0xb52243dff74df7a2,0x29b254949529b259,0x22f9b95b95b259b5,0x2df632df432df9b0,0x9b0a4df140e2dffd,0xf9b1a4df1412a4df,0xdf363dfda3df9a1d,0xdf04d3dfc13df8b3,0x084dff82df39b9a2,0x09052520909343df,0x5b022f29b29b5259,0x05fad4df7a4df9b3,0x3410e2dffd2df9b2,0xf3d3df252ba1df9b,0xa2df8a2df80f5d3d,0x80f9bb62dfb04dfb,0xf9b52e34df52f1df,0x251ffaf505dfda4d,0xb4dfea4df9bac2df,0xc2df2532df332dff,0xa2df06d3df25c3fa,0xb2f34df3f1df39bc,0xb4df9b52528f80f9,0xf9b19b022f715df4,0x351ffafe05dffa4d,0x32df432df0c4df9b,0x2821df0b4df9b126,0xbb4df9b327cc3f9b,0xf205f39b329b22f0,0xdf9b3df463dfea3d,0xdfea2df09d3dfd13,0xf72f3974dfbafe64,0x204b04b443df184d,0xdf9d525fb0fb0525,0xf9b0a4dffc2dfbc2,0xbcb4df9b026f2a4d,0xa21df7a4dfbc2df4,0xb4df3cffa4df3232,0x284df326f22f2324,0xb053204b04b543df,0x071a4df39d35fb0f,0x13df3113df16f0df,0xfa9f0b4df39b34b2,0xf803df2305f24b4d,0x52378fcb4df1903d,0x10992df10bd3df12,0xf4fa3df8b2727212,0x3df6bab3df8b563d,0xdf4fd3dfed3df3e1,0xd0df734044df3892,0x55f643df384df8b5,0xb8b248b438b55f8b,0x8b326a4df6b38b26,0xf73436a4df72b9f7,0xf4e3df252b9fb21d,0x692df592df3c5e3d,0xf64df2c62dfc04df,0xc4df2194df5c4f3c,0x603dff4f05c4df73,0x21df6c4df4c4df57,0x4df327c27c8f2dfc,0xdfcf0df0bc4df77c,0xd21dfac4df327403,0x0af9e3df8e3df252,0xfd04df492df392df,0x92f0af074df2d62d,0xdf0ec4df7cc4df52,0xfdc4df27303dfdf0,0x919f2dfe21dffc4d,0xc96b36b09dca94df,0x904464df092dfa9d,0x5b72e2df45b045b2,0xd4df1dc4df4e2df4,0xf864df1ec1df4743,0x6bdc5bdce94df420,0x143e2df15b3f53df,0xdf484df03c9f175b,0x379cf0b94df37743,0xe2df7b53df3d4df0,0x3df02d4df203df31,0x23dfbb3df663df0b,0x2df682df0de3df40,0x44dfe62dfe04df78,0x05b843df584df042,0x24026b045b05b05b,0x474745b7406b06b0,0xdf3af2df4024e4df,0xdfcc2df49a4df8a4,0xfaf2df45e4df0dc2,0xdf42dc25b1df2e4d,0xdf582df482df0fe3,0x234dc202f62dff04,0x3df684df020f2404,0x94df024b2df02194,0x4df03b2df1794df6,0x21027e4df402dfc9,0x53df553dfbe4df10,0x4df1c53df9e4df06,0xf1d2df212ae4df4a,0x4dfaa4df320f2d2d,0x320f812df712dfce,0x216b1df08e4df130,0x82df01f3df50f2dc,0x072df014df382df2,0x50f0dc2350fdc202,0xdf04f3df3f3df252,0x2df114df182df082,0x9b09b29b09b20217,0x3a43df784df03732,0x94df5303232894df,0x530753df3502df0d,0x3d53df1f4df02323,0x07321c4df30b12df,0xc31ab1df00f4df13,0x32ac7121042ac23a,0xdf884df037b124df,0x5303453032323b43,0xb730db4df36b2323,0x35cf2f4df4323738,0x3712123530371212,0x0212320572723530,0x0bd14df7c0727232,0xc0b3c3c43df984df,0x30b3c0b3c0b3c0b3,0x0b0c0b0c0b0c0b0c,0xd4df30b37c0b7c0c,0xf4df76f4dff21df1,0x4df71b2df231df0c,0xdffb1df0b9f4dfaf,0xdfa84df01f323eb1,0xfa01f53032323d43,0x8c01f23235303101,0xbbd4dfeb4df38c3b,0xa205df13037301f7,0x5df0300c1df1c1df,491539345920]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[Jd,Jc,Je,Ja,Jg,Jb],[Jd,Jc,Je,Ja,Jg,Jb,JA],[Jd,Jc,Je,Ja,Jg,Jb,Jx],[Jd,Jc,Je,Ja,JT,Jb,Jf],[Jd,Jc,Je,Ja,JZ,Jb,Jf],[Jd,Jc,Je,Ja,JI,Jb,Jf],[Jd,Jc,Je,Ja,JI,Jb,Jf,Jx],[Jd,Jc,Je,Ja,Jb,VF],[Jd,Jc,Je,Ja,Jb,VI],[Jd,Jc,Je,Ja,Jb,X5],[Jd,Jc,Je,Ja,Jb,VJ],[Jd,Jc,Je,Ja,Jb,J6,Jf,Jx],[Jd,Jc,Je,Ja,Jb,X8],[Jd,Jc,Je,Ja,Jb,JA,Jf],[Jd,Jc,Je,Ja,Jb,Jf,KP],[Jd,Jc,Je,Ja,Jb,Jf,Kz],[Jd,Jc,Je,Ja,Jb,Jf,KX],[Jd,Jc,Je,Ja,Jb,Jf,KQ],[Jd,Jc,Je,Ja,Jb,Jf,0xffffffff00cc00cc],[Jd,Jc,Je,Ja,Jb,Jf,K9],[Jd,Jc,Je,Ja,Jb,Jf,Q1],[Jd,Jc,Je,Ja,Jb,Jf,X9],[Jd,Jc,Je,Ja,Jb,Jf,Ya],[Jd,Jc,Je,Ja,Jb,Jf,Kk],[Jd,Jc,Je,Ja,Jb,Jf,Yb],[Jd,Jc,Je,Ja,Jb,Jf,JP],[Jd,Jc,Je,Ja,Jb,Jf,Jx],[Jd,Jc,Je,Ja,Jb,KP],[Jd,Jc,Je,Ja,Jb,Kz],[Jd,Jc,Je,Ja,Jb,KX],[Jd,Jc,XI,Ja,Jb,Jf],[Jd,Jc,Ja,Jg,Jb,Ky],[Jd,Jc,Ja,Jb,Ky,Jf],[Jd,Je,Ja,Jg,Jb,K8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1208) (nx := stop_x_7) (decHints stop_P 605 [0x4b27275257b035df,0xdf4b763df2d1b3df,0x914df1223df9dcb3,0x744df4f1df7c72df,0x4df12e1df4b944df,0xdf4b7b3d1df17b66,0x2d4b72d1e43dfb84,0xd4b9d4b79d13af4b,0xb4dfea4df732df79,0xf8c1df70d2df14bf,0x4b505df605df732d,0x63df2b3df02d90f1,0x1df71323dfdb3df8,0x9f4bb44df844df5f,0xb7bd0f07ba74df0d,0x4b701f43dfc84df4,0xb9d4b79d102d4b2d,0x4b0b4df832df79d4,0xf705dfb32df709b1,0x3df04b90f04b505d,0x23dfeb3df963df3b,0xf38e1df10434df14,0x4e1df1bd44dfc44d,0xb01053dfd84df1b1,0x0d00d100d0ec1b01,0xb4df21711b7100d0,0xdf1912df1b2b4df1,0x2405df10bf2df315,0x6cf0405df11bfcf0,0xf2be14df7b12c1df,0xdf02b01153dfe84d,0x10fd2602df2b5e25,0x02df02825df2b02b,0x2df134a4df102b5e,0x415df12b3b4df3c1,0x1df07b2b7b0cf2df,0xdf4b3df014c1df5c,0xdf3523dffb3dfa63,0x1df6e1df734df634,0xdf4bf44dfe44df7e,0x84df38f174df05e1,0xd4b04b034b253dff,0xb4df09d09d09d302,0x9b34b4b4df34b324,0xdf9b3031df02d4df,0x05df9baf0df02505,0x304b6c1df7c1df05,0x05df4b07705df39b,0x4df252031df04b07,0x2572772dfc50df21,0x72dfeb314df25275,0x5275257b57525728,0x972df160df514df2,0x1fc4dffb02752572,0xdf04b074b403d4df,0x154df2325204b025,0x3df094df3af32727,0xf37234b37034b335,0xdf72715df39b0c4d,0xdf4d4df02fc738c1,0x015df023dd4dfdf2,0xdf5d4df020fca0f6,0x4df02053fd4dfef2,0xf0233e4dfff2df6d,0x0a12df36b4dff14d,0x115dfa05df030703,0x4df0230703020202,0x05df020703031b8b,0xd4df020202215dfb,0x8d4df020236e4df7,0x15dfc05df0302305,0xdfaab4df024df026,0xd05df03fe4df0ec2,0x59d4df020207b07b,0xfc2df4bbb4df0230,0xfe05df0302ad4df0,0x2715df070302715d,0x2003df0ed4df2fc0,0x2df0714df25015df,0x103df00e4df202a7,0x02b72df0814df252,0x3df2ff2df04e4df2,0x3df2727231c3dfb6,0x7d72df71fa14dfc6,0x72727264df354df2,0x71fb14dfd63df272,0x52727364df2e72df,0x72dfebc14df623df,0x757064df454df57f,357749]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 407 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[Jq,Jd,Jc,Je,Ja,Jb,Jf],[KA,Jd,Jc,Je,Ja,Jb,Jf],[Js,Jd,Jc,Je,Ja,Jb,Jf],[Ji,Jd,Jc,Je,Ja,Jb],[Ji,Jd,Jc,Je,Ja,Jb,Jf],[Ke,Jd,Jc,Je,Ja,Jb,Jf],[JG,Jd,Jc,Je,Ja,Jb,Jf],[JY,Jd,Jc,Je,Ja,Jb,Jf],[Qb,Jd,Jc,Je,Ja,Jb,Jf],[Jn,Jd,Jc,Je,Ja,Jb,Jf],[K0,Jd,Jc,Je,Ja,Jb,Jf],[Ju,Jd,Jc,Je,Ja,Jb,Jf],[Jr,Jd,Jc,Je,Ja,Jb,Jf],[JF,Jd,Jc,Je,Ja,Jb,Jf],[JF,Jd,Jc,Ja,Jb,Jf],[Jm,Jd,Jc,Ja,Jb,Jf],[Kj,Jd,Jc,Je,Ja,Jb,Jf],[J4,Jd,Jc,Je,Ja,Jb,Jf],[Vi,Jd,Jc,Je,Ja,Jb,Jf],[JM,Jd,Je,Ja,Jb,Jf],[Jz,Jd,Jc,Je,Ja,Jb,Jf],[Jz,Jd,Je,Ja,Jb,Jf],[JH,Jd,Jc,Ja,Jb,Jf],[Jh,Jd,Jc,Je,Ja,Jb,Jf],[Jj,Jd,Jc,Je,Ja,Jb,Jf],[JR,Jd,Jc,Je,Ja,Jb,Jf],[Jd,Jk,Jc,Ja,Jb,Jf],[Jd,JS,Jc,Je,Ja,Jb,Jf],[Jd,JJ,Jc,Je,Ja,Jb,Jf],[Jd,Vx,Jc,Je,Ja,Jb,Jf],[Jd,Jc,Je,Jl,Ja,Jb,Jf],[Jd,Jc,Je,Jo,Ja,Jb,Jf],[Jd,Jc,Je,Ja,Ql,Jb,Jf],[Jd,Jc,Je,Ja,Jg,Jb],[Jd,Jc,Je,Ja,Jg,Jb,Jf],[Jd,Jc,Je,Ja,Jb,J6,Jf],[Jd,Jc,Je,Ja,Jb,Kr,Jf],[Jd,Jc,Je,Ja,Jb,Jf,Q3],[Jd,Jc,Je,Ja,Jb,Jf,Jx],[Jd,Jc,Je,Ja,Jb,Jf,Q4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 407) (nx := stop_x_8) (decHints stop_P 1449 [0x205020ab207f02df,0x1e1dff3fa1f05020,0xafc2fed1df23fd0f,0xf40f1f1df4af2025,0xd1f21f03f040f7e3,0xfc0f33f11f13fe2f,0x2fd2ff1fe0f70f04,0x1f0e1fc1f743f07f,0x2e1df6b1df27b27b,0x5f082f2bc25dd1df,0x2707272bc75f2026,0x25b1df07b07ba1f0,0x0750202050205050,0xdf87f2025b0df31f,0xf8af702df44f00f1,0x7f02fa5f53f47f7a,0x27f34f14f41f85f5,0xfd5f37f67f6afb5f,0x3a0df17f97fc5f24,0xf0f077f95f744f07,0x23d52fc0dffc90f7,0x5d0df91f92ff6f3d,0xf574fde1df48fd4f,0x94ffc64f2aaf3d63,0xd7f18f2fc273fe5f,0xc2f09af28f252525,0xf0523d524b1df0fc,0xdfc4f72fd9f38f31,0xff7f12f84f057cd1,0x08f02f5fb7fa4fc7,0x0e7fb4f2fcb1f0fc,0xbaf2525202525202,0xfdd0df006f7eb0df,0xf27248fd4f54f7f0,0x1df6d1df4e1df240,0x40f6f1df7802dfbf,0xf5e0df3e0df240f2,0x7bcaf68f93f85fda,0x5d1df5e1df8a1df2,0x5f1df7902dfcf1df,0x2be0dfabde0df252,0x0df2eaf511fab16f,0xbce0df6af1f0df0f,0xf1dffc1df7a1df27,0xf2524f1df7a02dfd,0x0f51f226f30f8f0d,0xfaf0df6f0df2d2f3,0xdf2cf27b78f17ff4,0x52de1df73d1df6e1,0x2736f232fe6fa2f2,0x1dfab23a3f40f727,0x0f232e01df10f2b0,0x1df232c8f56f37b1,0xf1dfd8f739e1df11,0xfa3f40f7b3fd0f3e,0x3a01df401df42f10,0xd01dfbe0dfa8f10f,0x1bf61f10f0bf365f,0xb8f26f366f98f86f,0x7f911df2bf76f02f,0x891df27b232fe5fb,0xdf232bc27ff1df25,0xe11df2bc2e2f3d11,0xf37b37b56f3227f3,0xf821df523d52791d,0xdff21df73fc1df05,0xdf27b21df72f3002,0xf2f8f3d121df5221,0xdf2521df421df3e8,0x1df2f2f621df33e0,0x523525253021df72,0x6f0df05f821df252,0xd21df3a0df3a21df,0xf79afeb0df2c21df,0x7bc691df591df740,0xbc7b02df274c1df2,0x6bf4d1df72702df7,0x1dfac315fac931df,0xb31df4bf231df3a3,0xf5bf96facc1f793f,0xe0dfe31dfac3d31d,0x41dfac531df3ac7c,0x95f778f319f709f0,0xfac1df7e1df2554f,0xbc2bc40fbc27102d,0x1df0741df2bc2bc2,0x1c1df541df2bc223,0xff41df841dfc41df,0xab2ab2ab240f941d,0xf9bfe8f2a41dfab2,0xfe41df4bf53f051d,0xc541df64fc7fd41d,0xdf401dfaba6f29fb,0xbc21f451dfab2351,0xdf2651df75f551df,0xf5bf14fabfb6f021,0x27bd7fe7f39f951d,0xbc27202df25381df,0xf20bf250dfb51df2,0x2bc2c0f250dfc51d,0x37fe51dfd51df2bc,0xc1df2bc51af531df,0xf51df253d2575250,0xf1af061df21bf1af,0x4f261df161df2570,0xe1df281df27b09f2,0x461df2bc259c1df8,0x40fbc272727298f0,0x1df5561dfbc40fbc,0xf7af961df661df12,0x63f12f761dfbbf15,0x2ab2ab541df2bc7b,0xf671df240fbc72ab,0xdf2ab2ab2ab2ab29,0x2471dfbc26bf0771,0x0fab2ab2ab2ab8bf,0x1df2bc2bc2bc2bc4,0x71df971df221df87,0xdfb71df931df8afc,0xbc40fbc74f84fa71,0x71dff8f549fbc40f,0xfcbfa31df47fc6fe,0xa3f40faaff7ff71d,0xdf23dd23ab2571df,0x81df481df7bdd641,0xdf371df32e0df237,0xf7a1fd3f9cf37881,0xfdde3f981dfa3f40,0xfdd3b81dfa6fa81d,0x2fd81dfde0dfc81d,0xdf291dfddb51df38,0x69f461df391dff51,0x5fa5ff81df8f0df3,0xa2f94fa4ffbfebf2,0xdf781dfdbf523d52,0xdf56f46fae1dfe91,0x7a91df7b071dff61,0xdfc2ffcf402df79f,0x240f2981df40f271,0x52ab25351dfb91df,0xdfc91df252525252,0x1df521df421df5a1,0xfb31df57f4a1dfd9,0xff91df2a1df0cf1c,0x0ab740f736f73ff5,0xe61dfbe1df757272,0xf89f0740f171df72,0xa1dfd11df99f451d,0xfa9fc51df3cf16fe,0xf51f2b1dfc3f061d,0x1dfbc08fb9f7621d,0x2faba81df671dfc6,0xc03f89fab2b91df4,0xf2bb1dfeafab1dfb,0xf41ffb1df4cf721d,0x18fb4f5cfeb1df96,0xb81df2bcb61df27b,0xd1fab99f2a01dfab,0xab1dfbc7502df252,0xf34f6cf2c1df2bc2,0xfabc81df2525d31d,0x25213fabea1df2a8,0xdf2bc551df272575,0xe31dfb5f7c1df6c1,0xd81df2bca61df27b,0xdfce1df202d01df0,0xdf5871df272bcd61,0x7ca41df249f3d561,0x3bfb11df781df59f,0x3f7c2c91df66f69f,0x5651dfbb1df2e0fc,0x5252525252525252,0x1df05f821df25252,0x2df0d1df7bc1dfe2,0xd1df27bf31f07f60,0x9fcc1df05f821df2,0xc1dfec1df19fc5fc,0x71df771df28fbafd,0x1dfdc20f661dfdc9,0x7b79bf741df20fe7,0x8f20ff81dfa11df7,0xcfdc75e0dfd91dfb,0xf2c1dfdc2757b6f4,0x270f0df6c1dfe11d,0xfd51df8d1dfdc7dc,0xf72a7f7161df9d1d,0xdfad1dfcc1df031d,0x06fbd1dfa21dfaf0,0xcf27b2991df32bc2,0x252bc5c1df233f33,0xb0df27267f38d1df,0xdf3d761df5a71dfa,0xbfebf7bd41df2f71,0x91df0cf9e0df7b72,0x2539f5cf27bcaf2f,0x2525faf2e02df525,0x1df7222f5c02df25,0x1df2dc1dfcf0dfee,0xb71dfe4f48fd4fc2,0xbe41df2cbf3dbbf5,0xae0df77b776f25f7,0xb77b68f22a1df1cf,0x951dfeb1df2e1f77,0x23f0df72bc752525,0x75d02df725252525,0xf0dfaf1df75257bc,0x1df7d21df2ec1dfd,0xfd4f72cd0df77ffe,0x61ff9f291df25248,0x204fa9ff9f9a1df2,0x9d1df131df7d1df5,0x27cf7041dfd5f8cf,0xf5a1df232558f83f,0xf40f27bba1dfaa1d,0xbc8c1df2f1f32b1d,0xdf2d1df361df2bc2,0xdf7297f3ad1dfe21,0xbc0e0df1e0df29f1,0xb1df0286f0391df2,0x1df2707272bc7b27,0xdfc71df05141dffd,0xa1df3051dfc6f961,0x8b1df43fb9f0daf4,0xbffb1df07bd0f07b,0x1f0df7c1df036cfa,0xf0e51df305020502,0x9f2050205261df8c,0x744f0bd1df7f4f3c,0xf1df7dd0df0fe1df,0x288f72f0202f1df3,0xdf0fbf25244fa7f0,0x0727b29b1df02911,0xdf27241df0e1df27,15006928]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 40 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Jd,Jc,Je,Ja,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 40) (nx := stop_x_9) (decHints stop_P 46 [0x0fd1fbce0f13f17f,0xf21fc1f40f23fbc4,0x0fe1f90f33f11ff3,0xfd2f5afc0f4afbcd,0x0f75f91ff1ffcf04,0x43f03ff0fe3f07f7,0xf85f65fe2fc2f31f,0x1f6af82ff6ff2f72,186635258]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 6196773868999957760
def wit : Circuit := ⟨[⟨.and, [0,3]⟩,⟨.and, [0,4]⟩,⟨.and, [1,2]⟩,⟨.and, [1,3]⟩,⟨.or, [7,9]⟩,⟨.and, [4,5]⟩,⟨.or, [8,11]⟩,⟨.or, [3,11]⟩,⟨.not, [6]⟩,⟨.and, [14,13]⟩,⟨.not, [12]⟩,⟨.and, [10,16]⟩,⟨.or, [17,15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 9) (p2 := 11) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130477__k13

theorem PEqualNP.Outside.V_meta_130477__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196773868999957760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196773868999957760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130477__k13.upper, PEqualNP.Outside.V_meta_130477__k13.lower⟩
