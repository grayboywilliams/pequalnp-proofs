import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133814__k13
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
def Jb : Nat := 0xcccccccccccccccc
def Jc : Nat := 0xffff0000ffff0000
def Jd : Nat := 0xf0f0f0f0f0f0f0f0
def Je : Nat := 0xaaaaaaaaaaaaaaaa
def Jf : Nat := 0xffffffff00000000
def Jg : Nat := 0xaa00aa00aa00aa00
def Jh : Nat := 0x0000f0f00000f0f0
def Ji : Nat := 0xff00ff0000000000
def Jj : Nat := 0x3333000033330000
def Jk : Nat := 0x0000ffff00000000
def Jl : Nat := 4278255360
def Jm : Nat := 0xaaaaaaaa00000000
def Jn : Nat := 0x55005500ff00ff00
def Jo : Nat := 0xf0f00000f0f00000
def Jp : Nat := 0x00f000f0f0f0f0f0
def Jq : Nat := 0x55ff55ff00000000
def Jr : Nat := 0x5500550055005500
def Js : Nat := 0xcccc0000cccc0000
def Jt : Nat := 0xffffff00ffff0000
def Ju : Nat := 2863311530
def Jv : Nat := 0xffffffffffff0000
def Jw : Nat := 0x3300330033003300
def Jx : Nat := 0xaa00aa0000000000
def Jy : Nat := 0x4444444444444444
def Jz : Nat := 0xcc00cc00cc00cc00
def JA : Nat := 0xff00ff0055005500
def JB : Nat := 0xffffffffaa00aa00
def JC : Nat := 0xfcf0fcf0fcf0fcf0
def JD : Nat := 0xff000000ff000000
def JE : Nat := 0x0000ff000000ff00
def JF : Nat := 2852170240
def JG : Nat := 0xf000f000f000f000
def JH : Nat := 1030792212720
def JI : Nat := 0x00cc00cc00cc00cc
def JJ : Nat := 0x00ff000000ff0000
def JK : Nat := 0x22aa22aa22aa22aa
def JL : Nat := 0xf0f0f0f0a000a000
def JM : Nat := 0xffffaa00ffffaa00
def JN : Nat := 0x00ff00ff00000000
def JO : Nat := 0xffccffccffccffcc
def JP : Nat := 0x00f000f0a0f0a0f0
def JQ : Nat := 0xffff0000ffffff00
def JR : Nat := 0xffffffffff00ff00
def JS : Nat := 0x0000ff0000000000
def JT : Nat := 0x00ff00ffff00ff00
def JU : Nat := 0xfcfcccccfcfccccc
def JV : Nat := 0x33330000ff33ff00
def JW : Nat := 0xff000000ff00ff00
def JX : Nat := 0x0000aaaa0000aaaa
def JY : Nat := 0x0000f0f000000000
def JZ : Nat := 0x3300ff003300ff00
def J0 : Nat := 0xaaaaaaaa00aa00aa
def J1 : Nat := 0xc0c0c0c0c0c0c0c0
def J2 : Nat := 0xf0000000f0000000
def J3 : Nat := 0x0000cccc0000cccc
def J4 : Nat := 0x00aa00aaaaaaaaaa
def J5 : Nat := 0x00cccccc00cccccc
def J6 : Nat := 0xaa00aa00aaaaaaaa
def J7 : Nat := 61680
def J8 : Nat := 0x0000ffff0000aa00
def J9 : Nat := 0xffffff00ffff5500
def Ka : Nat := 0xffffff00ffffff00
def Kb : Nat := 0x00f0f0f000f0f0f0
def Kc : Nat := 0xf0f000f0f0f0f0f0
def Kd : Nat := 0xff00ff00ff000000
def Ke : Nat := 0x0f00ff000f00ff00
def Kf : Nat := 0x3030303030303030
def Kg : Nat := 0xaaaaaaaaaa00aa00
def Kh : Nat := 0xcc000000cc000000
def Ki : Nat := 0xcc00cccccc00cccc
def Kj : Nat := 0xff00fff0ff00fff0
def Kk : Nat := 0xffccff00ffccff00
def Kl : Nat := 65280
def Km : Nat := 0x50f050f0f0f0f0f0
def Kn : Nat := 0xff000f00ff000f00
def Ko : Nat := 0x0000a0a00000a0a0
def Kp : Nat := 0x00aa00aa00aa00aa
def Kq : Nat := 0x00f000f000f0f0f0
def Kr : Nat := 0x22aa222222aa2222
def Ks : Nat := 0x55ff55ff55ff0000
def Kt : Nat := 0xf0f0f0f0f000f000
def Ku : Nat := 0xffff00f0fffff0f0
def Kv : Nat := 0xffffaa00ffff0000
def Kw : Nat := 4294945280
def Kx : Nat := 0x00f000f000f000f0
def Ky : Nat := 0x33cc33cc33cc33cc
def Kz : Nat := 0x77335500ff33ff00
def KA : Nat := 0xaa00ffffaa00aa00
def KB : Nat := 0xaa88aa00aa88aa00
def KC : Nat := 0xc0f0c0f0c0f0c0f0
def KD : Nat := 0xf000f0f0f000f0f0
def KE : Nat := 0xfcf0f0f0fcf0f0f0
def KF : Nat := 0xfff0ff00fff0ff00
def KG : Nat := 0xffff5500ffffff00
def KH : Nat := 0xffffaa0000000000
def KI : Nat := 0x0000aaaa00000000
def KJ : Nat := 0x020a020a020a020a
def KK : Nat := 0x0ccc0ccc0ccc0ccc
def KL : Nat := 0xaaaa0000aaaaaaaa
def KM : Nat := 0xaaaaaa00aaaaaa00
def KN : Nat := 0xccff0000ccff0000
def KO : Nat := 0xff00fff00000f0f0
def KP : Nat := 0xff00ffffff00ff00
def KQ : Nat := 0xff55ff5500000000
def KR : Nat := 0xffff0000ffffaaaa
def KS : Nat := 0xffffaaaaffff0000
def KT : Nat := 0x000050f00000f0f0
def KU : Nat := 0x000050f0f0f0f0f0
def KV : Nat := 0x000055ff00000000
def KW : Nat := 0x0000a0000000a000
def KX : Nat := 0x0000aa000000aa00
def KY : Nat := 0x0000f0f00000a000
def KZ : Nat := 0x00cc000000cc0000
def K0 : Nat := 0x0fff00000fff0000
def K1 : Nat := 0x22aaaaaa22aaaaaa
def K2 : Nat := 0x33330000bb33aa00
def K3 : Nat := 0x33ff000033ff0000
def K4 : Nat := 0x55ff55ffaa00aa00
def K5 : Nat := 0xaa88aa88aa88aa88
def K6 : Nat := 0xaaaaaa0aaaaaaa0a
def K7 : Nat := 0xccccccccffccffcc
def K8 : Nat := 0xccfcccccccfccccc
def K9 : Nat := 0xcfccffcccfccffcc
def Qa : Nat := 0xeecceecceecceecc
def Qb : Nat := 0xf3f03300f3f03300
def Qc : Nat := 0xfcccfcccfcccfccc
def Qd : Nat := 0xff005500ff005500
def Qe : Nat := 0xff00fff000000000
def Qf : Nat := 0xffaaffaaff00ff00
def Qg : Nat := 0xffccccccffcccccc
def Qh : Nat := 0xffff0000ffffaa00
def Qi : Nat := 0xffffffff00aa00aa
def Qj : Nat := 0x000050f0000050f0
def Qk : Nat := 0x00f0000000f00000
def Ql : Nat := 0x00f0a0f000f0a0f0
def Qm : Nat := 0x0f000f000f000f00
def Qn : Nat := 0x0f0c0f0c0f0c0f0c
def Qo : Nat := 0x2222222222222222
def Qp : Nat := 0x2a2a2a2a2a2a2a2a
def Qq : Nat := 0x3000300030003000
def Qr : Nat := 0x3030000030300000
def Qs : Nat := 0x50f050f050f050f0
def Qt : Nat := 0xa000f0f0a000a000
def Qu : Nat := 0xccffccccccffcccc
def Qv : Nat := 0xff000f00ff00ff00
def Qw : Nat := 0xff005500ff00ff00
def Qx : Nat := 0xff00ff00ffaaffaa
def Qy : Nat := 0xff0f0000ff0f0000
def Qz : Nat := 0xff330000ff330000
def QA : Nat := 0xffcc0000ffcc0000
def QB : Nat := 0xfffff0f0ffffa000
def QC : Nat := 4278255600
def QD : Nat := 1030792192240
def QE : Nat := 1034834473200
def QF : Nat := 1095216660480
def QG : Nat := 0x0000aa0000000000
def QH : Nat := 0x0000ffff0000ff00
def QI : Nat := 0x000c000c000c000c
def QJ : Nat := 0x00f000f0f000f000
def QK : Nat := 0x00ff00ff00ff0000
def QL : Nat := 0x020a0a0a020a0a0a
def QN : Nat := 0x0f0cffcc0f0cffcc
def QO : Nat := 0x2aaa2aaa2aaa2aaa
def QP : Nat := 0x30f030f030f030f0
def QQ : Nat := 0x3330330033303300
def QR : Nat := 0x3f003f003f003f00
def QS : Nat := 0x550055f0550055f0
def QT : Nat := 0x555555f500000000
def QU : Nat := 0x555555ff00000000
def QV : Nat := 0x8888888888888888
def QW : Nat := 0xa0a0a0a0a0a0a0a0
def QX : Nat := 0xa888a888a888a888
def QY : Nat := 0xaa000000aa00aa00
def QZ : Nat := 0xaa00aaaaaa00aa00
def Q0 : Nat := 0xaa0aaa0a0a0a0a0a
def Q1 : Nat := 0xaaaa0a0aaaaa0a0a
def Q2 : Nat := 0xaaaaaa00aaaa0000
def Q3 : Nat := 0xaaaaaaaa0000a0a0
def Q4 : Nat := 0xaaaaaaaaaaaa0000
def Q5 : Nat := 0xaafaaafaaafaaafa
def Q6 : Nat := 0xbbaabbaabbaabbaa
def Q7 : Nat := 0xc000c000c000c000
def Q8 : Nat := 0xddccddccffccffcc
def Q9 : Nat := 0xecececececececec
def Va : Nat := 0xf000f0f0f000f000
def Vb : Nat := 0xf0c0f0c0f0c0f0c0
def Vc : Nat := 0xf0f0f000f0f0f000
def Vd : Nat := 0xf0f0f0f00000a0a0
def Ve : Nat := 0xfcccccccfccccccc
def Vf : Nat := 0xff0000ffff00ff00
def Vg : Nat := 0xff00ff00ff000f00
def Vh : Nat := 0xff00fff05500f5f0
def Vi : Nat := 0xff00fff0ff000f00
def Vj : Nat := 0xfff0fff0fff0fff0
def Vk : Nat := 0xffff00ffffff0000
def Vl : Nat := 0xffff0f0f00000000
def Vm : Nat := 0xffff50f0fffff0f0
def Vn : Nat := 0xffff555500000000
def Vo : Nat := 0xffff55ff00000000
def Vp : Nat := 0xffff55ffffff0000
def Vq : Nat := 0xffffaa00ffffaaaa
def Vr : Nat := 0xffffaaaaffffaa00
def Vs : Nat := 0xffffaf0f00000000
def Vt : Nat := 0xffffff0000000000
def Vu : Nat := 0xffffffff000050f0
def Vv : Nat := 0xffffffff0000a000
def Vw : Nat := 0xffffffff0000aaaa
def Vx : Nat := 0xffffffff0000f0f0

def s0_T : Nat := 0x2e2e2e2e2e2e2e2e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[Je,Jb,Jd]]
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
def s1_d_2 : List (List Nat) := [[Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x28c828c828c828c8
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (41120,3,[1,3],false) := mkSlice (w := 5) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (43520,3,[1,2],false) := mkSlice (w := 9) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(52428,3,[0,2,3],false),(41120,3,[1,3],false),(43520,3,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_s_0,s2_s_1,s2_s_2,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,6,7,11,13],[0,1,2,4,5,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,64,128,2048,8192]
def s2_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 3 3 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3,12,4,10,13,5,7,9,6,8,11,14,16],[15,17,18,19]]
def s2_d_2 : List (List Nat) := [[QX,J1,JG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[KK,Qq,Je,Jd],[KK,Jw,Je,Jd],[KK,Je,J1,JG],[0x2a0a2a0a2a0a2a0a,Jb,Jd,Ja],[Qp,J1,Jb,JG],[QO,Jb,JG,Jd],[QO,Jb,Jd,Ja],[QP,Je,Jb,JG],[QX,Jb,JG,Jd],[Je,J1,JG,Qc],[Je,KC,Jb,JG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 1) (nx := s2_x_2) (decHints s2_P 4 [13061]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 11 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[KK,Je,Jb,JG,Jd],[KK,Je,Jb,Jd,Ja],[Qp,J1,Jb,Jd,Ja],[Qp,Jb,Jd,Ja],[Qq,Je,Jb,JG,Jd],[QP,Je,Jb,Jd,Ja],[Jw,Je,Jb,JG,Jd],[QR,Je,Jb,Jd,Ja],[Je,Q7,Jb,JG,Jd],[Je,Q7,Jb,Jd,Ja],[Je,J1,Jb,JG],[Je,J1,Jb,JG,Ja],[Je,KC,Jb,Jd,Ja],[Je,Jz,Jb,JG,Jd],[Je,Jb,0xcf00cf00cf00cf00,Jd,Ja],[Je,Jb,JG,Jd,Qc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 11) (nx := s2_x_3) (decHints s2_P 28 [0x61b576379583013b,0x0142b670b028419a]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 16 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[Kx,Je,Jb,Jd],[Qo,Je,Jb,Jd,Ja],[Kf,Je,Jb,Jd,Ja],[Jw,Je,Jb,Jd,Ja],[QV,Je,Jb,Jd,Ja],[Je,J1,Jb,Jd,Ja],[Je,Jz,Jb,Jd,Ja],[Je,Jb,JG,Jd],[Je,Jb,JG,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 16) (nx := s2_x_4) (decHints s2_P 74 [0xb12020102102018b,0x02a12125b0210206,0x2061420b80101021,0x014b2121b04173b0,0x4b03b52417937b2b,4257]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 9 = s2_d_5.length := rfl
def s2_d_6 : List (List Nat) := [[Je,Jb,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 9) (nx := s2_x_5) (decHints s2_P 15 [0x62b0b1a801b15094,3]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_x_6 := toC16 s2_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_6 : 1 = s2_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)

def s3_T : Nat := 0xacacacacacacacac
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[Je,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 0x1ab81ab81ab81ab8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (255,3,[0,2,1],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (8738,3,[2,3],false) := mkSlice (w := 1) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (13056,3,[0,2],false) := mkSlice (w := 8) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(255,3,[0,2,1],false),(61680,3,[3,1,0],true),(8738,3,[2,3],false),(13056,3,[0,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,s4_s_1,s4_s_2,s4_s_3,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,16,32,128,512,2048,4096]
def s4_QM : List Nat := [1,2,4,64,256,1024,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 4 4 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,1,3,4,5,6,7,8,9,10,11,12,13,14]]
def s4_d_3 : List (List Nat) := [[Qs,Je,Qa,Jd],[Jg,K5,Qa,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [4]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[0x0aaa0aaa0aaa0aaa,Je,Jb,Jd,Ja],[Qs,Jg,Je,Jb,Jd],[Qs,Je,Jb,Jd,Ja],[QW,Je,Q9,Jd,Ja],[0xa0aaa0aaa0aaa0aa,Je,Jb,Jd,Ja],[Jg,Je,Jb,Jd,0xfaf0faf0faf0faf0],[Jg,Je,Qa,Jd],[Je,0xcfcccfcccfcccfcc,Jd,Ja],[Je,Q9,Jd,Ja],[Je,Qa,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 19 [0x2032105410104106,528]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 10 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[Kp,Je,Jb,Jd],[0x0a0a0a0a0a0a0a0a,Je,Jb,Jd,Ja],[Qm,Je,Jb,Jd,Ja],[Kf,Je,Jb,Jd,Ja],[QW,Je,Jb,Jd,Ja],[Jg,Je,Jb,Jd],[Jg,Je,Jb,Jd,Ja],[Je,Jb,JG,Jd,Ja],[Je,Jb,Jd,0xfcfcfcfcfcfcfcfc,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 10) (nx := s4_x_4) (decHints s4_P 69 [0x801031210302023b,0x0323023021210b21,0x0591a020301211b7,0x401210216312b012,9398391585]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 9 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[Je,Jb,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 9) (nx := s4_x_5) (decHints s4_P 14 [0x0b271b0429a5802b,6]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
def s4_x_6 := toC16 s4_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_6 : 1 = s4_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 0x02c802c802c802c8
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (2570,3,[1,3],false) := mkSlice (w := 1) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(2570,3,[1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,64,128,512]
def s5_QM : List Nat := [1,2,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 4095 4 12 4096 (ofL [68736258049]) (ofL [281474976710655]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[1,0,2,3,4,5,6]]
def s5_d_3 : List (List Nat) := [[JI,Jw,Je,Jd],[Qn,Je,Jb,Ja],[JK,Jb,Jd,Ja],[K5,Jb,Jd,Ja],[Je,Jb,JC,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 5 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[JI,Je,Jb,Jd,Ja],[Jw,Je,Jb,Jd,Ja],[Je,Jz,Jb,Jd,Ja],[Je,Jb,Jd,Ja,JO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 5) (nx := s5_x_3) (decHints s5_P 8 [609423366]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 4 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[Je,Jb,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 4) (nx := s5_x_4) (decHints s5_P 6 [2114325]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 1 = s5_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 0x02c8cec002c8cec0
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (252645135,7,[0,3,1,4],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (43690,3,[1,3,2],false) := mkSlice (w := 1) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (251662080,3,[0,1,4],false) := mkSlice (w := 8) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (1145324612,3,[2,3,4],false) := mkSlice (w := 2) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_6 : SliceProp true s6_R s6_T (2852170240,3,[4,2,1],true) := mkSlice (w := 9) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_7 : SliceProp true s6_R s6_T (134744072,3,[3,4],false) := mkSlice (w := 3) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_8 : SliceProp true s6_R s6_T (168427520,3,[1,3],false) := mkSlice (w := 17) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(252645135,7,[0,3,1,4],false),(2863311530,7,[1,2,3,4],false),(4294901760,6,[0,1,2,3],false),(43690,3,[1,3,2],false),(251662080,3,[0,1,4],false),(1145324612,3,[2,3,4],false),(2852170240,3,[4,2,1],true),(134744072,3,[3,4],false),(168427520,3,[1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,s6_s_2,s6_s_3,s6_s_4,s6_s_5,s6_s_6,s6_s_7,s6_s_8,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(3,[]),(2,[]),(4,[]),(5,[]),(2,[(0,1,3)]),(0,[(0,1,3)]),(2,[(2,1,3)]),(1,[(0,0,2)]),(0,[(0,1,2),(3,4,0)]),(0,[(0,2,3),(3,4,1)]),(2,[(0,1,3),(1,4,2)]),(0,[(0,2,3)]),(0,[(0,1,2)]),(2,[(3,1,3)]),(1,[(0,0,2),(1,4,1)]),(2,[(0,1,3),(3,4,0)]),(0,[(0,2,3),(0,4,1)]),(1,[(2,0,2)]),(0,[(3,1,3)]),(1,[(0,0,3)]),(0,[(0,1,3),(3,4,2)]),(2,[(1,1,3)]),(0,[]),(0,[(0,2,3),(1,4,1)]),(1,[(0,2,3)]),(0,[(3,1,3),(3,4,2)]),(0,[(3,1,2)]),(0,[(0,2,3),(0,1,3)]),(1,[(3,2,3)]),(0,[(0,1,2),(3,4,3)]),(1,[]),(0,[(0,2,3),(3,1,3)]),(0,[(0,2,3),(0,1,3),(3,5,2)]),(0,[(3,1,2),(3,4,3)]),(0,[(0,2,3),(2,4,1)]),(0,[(2,2,3)]),(1,[(0,2,3),(3,4,0)]),(1,[(0,0,3),(3,4,2)]),(0,[(0,2,3),(3,1,3),(3,5,2)]),(2,[(2,1,3),(3,1,3)]),(2,[(1,1,3),(0,4,0)]),(8,[]),(6,[]),(1,[(2,0,3)]),(0,[(3,1,3),(3,4,2),(2,0,5)]),(1,[(3,2,3),(3,4,0)]),(1,[(0,0,3),(1,4,2)]),(0,[(0,2,3),(1,4,1),(0,0,5)]),(2,[(1,1,3),(2,4,2)]),(0,[(0,2,3),(0,4,1),(2,0,5)]),(0,[(0,1,2),(0,2,3)]),(0,[(0,2,3),(0,1,2),(3,5,0)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[6,7,9,10,11,14,15,19,22,23,25],[0,1,2,3,4,5,8,12,13,16,17,18,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [64,128,512,1024,2048,16384,32768,524288,4194304,8388608,33554432]
def s6_QM : List Nat := [1,2,4,8,16,32,256,4096,8192,65536,131072,262144,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 53 53 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,5,7,4,53,14,22,10,11,54,59,71,16],[56,58,9,12,17,60,61,69,57,62,65,8,13,55,66,67],[68,72,73,75,6,24,35,42,43,63,70,74,76,77,84,98],[100,18,19,20,21,30,38,64,85,86,87,89,92,15,23,26],[27,28,29,32,37,41,78,81,88,90,93,97,99,102,103,117],[118,119,25,31,33,34,36,39,40,50,79,80,82,83,91,94],[95,96,101,104,105,108,110,111,112,113,114,116,121,122,125,44],[45,46,47,48,49,51,52,106,107,109,115,120,123,124,126]]
def s6_d_3 : List (List Nat) := [[J5,Kr,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[J3,JI,JK,Jd,Ja],[J3,JI,Je,JC,Ja],[J3,KJ,Jb,JC,Ja],[J3,JK,Jb,JC,Ja],[QI,KJ,Jb,Ja,Jc],[J5,JK,Jd,Ja,Jc],[J5,Je,Ki,Jd,Ja],[J5,Je,JC,Ja,Jc],[KJ,Js,Jb,JC,Ja],[QL,Js,Jb,KE,Ja],[QL,Jb,KE,Ja,Jc],[0x020aaaaa020aaaaa,Jb,JC,Ja,Jc],[0x030c030c030c030c,Ky,Je,Ja,Jc],[0x2288228822882288,Ky,Jd,Ja,Jc],[Kr,Kh,Jb,Jd,Ja],[Kr,Ki,Js,Jd,Ja],[Kr,Jb,Jd,JD,Ja],[JK,Ky,Jd,Ja,Jc],[JK,Js,Jb,JC,Ja],[JK,Jb,KE,Ja,Jc],[K1,Jb,JC,Ja,Jc],[JZ,KB,Jb,Jd,Ja],[Ky,Je,JC,Ja,Jc],[0x33ccff0033ccff00,Je,Jb,Jd,Ja],[KB,Kh,Jb,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 1) (nx := s6_x_3) (decHints s6_P 6 [31955613467]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 25 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[J3,JI,Je,Jz,Jd,Ja],[J3,JK,Jz,Jb,Jd,Ja],[J3,JK,Jb,Jd,Ja],[J3,Je,Jz,Jb,JC,Ja],[J3,Je,Jb,JC,Ja],[QI,Je,Jb,JC,Ja,Jc],[KZ,J5,Je,Jb,Jd,Ja],[KZ,JZ,Je,Jb,Jd,Ja],[JI,JK,Jz,Jd,Ja,Jc],[JI,JK,Jb,Jd,Ja,Jc],[JI,JZ,Je,Js,Jb,Jd],[JI,JZ,Je,Jb,Jd,Jc],[JI,Je,Jz,Js,Jd,Ja],[JI,Je,Jz,JC,Ja,Jc],[JI,Je,Js,Jb,Jd,Kk],[JI,Je,Jb,JC,Ja,Jc],[J5,JJ,Je,Jb,Jd,Ja],[J5,Jw,Je,Jd,Ja,Jc],[J5,Je,Jz,Jd,Ja,Jc],[J5,Je,Js,Jb,Jd,Ja],[J5,Je,Js,Jd,Ja],[JJ,Kr,Jb,Jd,Ja,Jc],[JJ,JK,Jb,Jd,Ja,Jc],[JJ,JZ,Je,Jb,Jd,Ja],[JJ,Je,Jb,JC,Ja,Jc],[KJ,Jz,Jb,JC,Ja,Jc],[KJ,Jb,JC,Ja,Jc],[0x030f0000030f0000,Je,Jb,JC,Ja,Jc],[Qn,Je,Jb,JD,Ja,Jc],[Kr,Ki,Jb,Jd,Ja,Jc],[Kr,Jb,Jd,Ja,Jc],[JK,K3,Jb,Jd,Ja,Jc],[JK,Kh,Jb,Jd,Ja,Jc],[JK,Jz,Js,Jb,Jd,Ja],[JK,Jz,Jb,JC,Ja,Jc],[JK,Jz,Jd,Ja,JO,Jc],[JK,Js,Jb,Jd,Ja],[JK,Js,Jb,Jd,Ja,Jc],[JK,Jb,0xdd550000dd550000,Jd,Ja,Jc],[JK,Jb,Jd,JD,Ja,Jc],[JK,Jb,JC,Ja,Jc],[K1,Jz,Jb,Jd,Ja,Jc],[K1,Js,Jb,Jd,Ja],[K1,Jb,Jd,Ja,Jc],[JZ,Je,Jz,Js,Jb,Jd],[JZ,Je,Jz,Jb,Jd,Jc],[JZ,Je,Jb,KN,Jd,Ja],[JZ,Je,Jb,Jd,Ja,Kk],[Ky,Je,Jz,Jd,Ja,Jc],[Ky,Je,Jd,Ja,Jc],[K3,Je,Jb,JC,Ja,Jc],[KB,Js,Jb,Jd,Ja],[KB,Js,Jb,Jd,Ja,Kk],[KB,Js,Jb,Jd,Ja,Jc],[KB,Jb,Jd,Ja,Jc],[K5,Jb,Jd,JD,Ja,Jc],[Je,Kh,Ki,Jb,Jd,Ja],[Je,Kh,Jb,Jd,Ja,Kk],[Je,Kh,Jb,JC,Ja,Jc],[Je,Jz,Js,Jb,Jd,Kk],[Je,Jz,Js,Jb,JC,Ja],[Je,Jz,Jb,Jd,Kk,Jc],[Je,Jz,Jb,KE,Ja,Jc],[Je,Jz,JC,Ja,JO,Jc],[Je,Ki,Js,Jb,Jd,Ja],[Je,Ki,Js,Jd,Ja],[Je,Ki,Jb,Jd,JD,Ja],[Je,Js,Jb,KE,Ja],[Je,Js,Jb,JC,Ja],[Je,Js,Jb,JC,Ja,Jc],[Je,Jb,0xfcf00000fcf00000,JC,Ja,Jc],[Je,Jb,KE,Ja,Jc],[Je,Jb,JC,JD,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 25) (nx := s6_x_4) (decHints s6_P 125 [0x5b704b5b71b70b0f,0x2bdb1b2c00b00b1b,0xb6b12b1b60d1f71d,0xb04cb91f191f10ba,0x5c64c02cbbdb7b07,0xb06c6bcc4bcb653f,0xc5b3b20f6b64bfc3,0xfc0d04be1f4be1f7,0x0d2da0f83ffb3c8c,0x2b04c36dca0f0d06,0x163b06ccab7c1d2d,0xc1f1c1f5c168c06c,0xf0bbb00beb12b0cb,0x0ab00bec1cd00ba3]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 73 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[J3,JI,Je,Jb,Jd,Ja],[J3,Je,Jz,Jb,Jd,Ja],[KZ,Je,Js,Jb,Jd,Ja],[KZ,Je,Jb,Jd,Ja,Jc],[JI,Jw,Je,Jd,Ja,Jc],[JI,Je,Jz,Jb,Jd,Ja,Jc],[JI,Je,Jz,Jd,Ja,Jc],[JI,Je,Js,Jb,Jd,Ja],[JI,Je,Js,Jb,Jd,Ja,Jc],[JI,Je,Jb,Jd,JD,Ja,Jc],[JI,Je,Jb,Jd,Ja,Qz,Jc],[J5,Je,Jb,Jd,JD,Ja,Jc],[J5,Je,Jb,Jd,Ja,Jc],[JJ,Jw,Je,Jb,Jd,Ja,Jc],[JJ,Je,Jz,Jb,Jd,Ja,Jc],[JJ,Je,Ki,Jb,Jd,Ja,Jc],[JJ,Je,Js,Jb,Jd,Ja],[JJ,Je,Jb,Qu,Jd,Ja,Jc],[JJ,Je,Jb,Jd,JD,Ja],[Qn,Je,Jb,Ja,Jc],[JK,Jz,Jb,Jd,Ja,Jc],[JK,Jb,Jd,Ja,Jc],[Jw,Je,Jb,Jd,JD,Ja,Jc],[JZ,Je,Js,Jb,Jd,Ja],[JZ,Je,Js,Jb,Jd,Ja,Jc],[JZ,Je,Jb,Jd,Ja,Jc],[K3,Je,Jz,Jb,Jd,Ja,Jc],[K3,Je,Jb,Jd,Ja,Jc],[K5,Jb,Jd,Ja,Jc],[Je,Kh,Jz,Jb,Jd,Ja,Jc],[Je,Kh,Js,Jb,Jd,Ja],[Je,Kh,Jb,Jd,Ja,Jc],[Je,Jz,Js,Jb,Jd,Ja],[Je,Jz,Js,Jb,Jd,Ja,Jc],[Je,Jz,Jb,Jd,JD,Ja,Jc],[Je,Jz,Jb,JC,Ja,Jc],[Je,Jz,Jd,Ja,JO,Jc],[Je,Ki,Jb,Jd,Ja,Jc],[Je,0xcc00ff00cc00ff00,Jb,Jd,Ja,Jc],[Je,Js,Jb,Jd,JD,Ja],[Je,Js,Jb,Jd,Ja,Kk],[Je,Js,Jb,Jd,Ja,Kk,Jc],[Je,Jb,KN,Jd,Ja],[Je,Jb,KN,Jd,Ja,Jc],[Je,Jb,Jd,JD,Ja,Qg,Jc],[Je,Jb,Jd,JD,Ja,JO,Jc],[Je,Jb,Jd,Ja,Qz,Jc],[Je,Jb,Jd,Ja,0xff33ff00ff33ff00,Jc],[Je,Jb,Jd,Ja,QA],[Je,Jb,Jd,Ja,QA,Jc],[Je,Jb,Jd,Ja,Kk,Jc],[Je,Jb,JC,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 73) (nx := s6_x_5) (decHints s6_P 476 [0xc1b040477050534f,0xbc51f41f17db5b72,0xc5341bcab15bcac1,0xceb0d1f0321f035b,0x3033cdc3bbdc7fb5,0x50fbec4c50fb1210,0xb121032195cd3121,0x9d90f2b599d190fc,0x9d7c56cfc3b9d90f,0xf1812d8ccc814cb5,0x51f41f1010120d61,0x4180f1d1280f280f,0x023cb139c361f121,0xbebbb67b0393fc0f,0x0f03d4bdd0f0ffd7,0x60c67b67b1bedbbd,0x00fe0feb07b32f4b,0x408c4b10f7b62c4b,0xd1a202ac5dbdfc01,0x03ec01fab5d1a8ab,0xa011f81a89bd1812,0x1f3d11d8a8cd4dbd,0x41ad108ad4141ad3,0x42f03a0fa2f041ad,0xbc2f4d0f3f3b2dd1,0xb7c6c19b52f10149,0x19bb2f19b4a104f9,0x124f9b1519b62f10,0x12100fed0149b41a,0x01fd2f413fe2f0fb,0xf12123fbc4e0ffb0,0x18133f10fcc44df2,0x3cb0ff0ffd20f3b0,0xc03f031f0bc2f05c,0xf03fd0f01c5be2f3,0xf22f12f63f321f72,0x41f34e3f0440f140,0xf1040461f40f51f4,0x6c101310160f2160,0x2f92f73fac260f7c,0x4cd2f5da5db2f198,0x10219ac3f1ac6202,0xcc151810a4011f18,0x5151a1f215c0fa2f,0x1903931050dc5a1f,0xac093f2f0d3fdc39,0x6b1cf1f20f903139,0x1c0db0b13f23f5c0,0x002d33f02f0b14f0]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_6 : 52 = s6_d_6.length := rfl
def s6_d_7 : List (List Nat) := [[J3,Je,Jb,Jd,Ja],[JI,Je,Jb,Jd,Ja,Jc],[JJ,Je,Jb,Jd,Ja,Jc],[Jw,Je,Jb,Jd,Ja,Jc],[Jj,Je,Jb,Jd,Ja,Jc],[Je,Jz,Jb,Jd,Ja,Jc],[Je,Js,Jb,Jd,Ja],[Je,Js,Jb,Jd,Ja,Jc],[Je,Jb,Jd,JD,Ja,Jc],[Je,Jb,Jd,Ja,JO,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 52) (nx := s6_x_6) (decHints s6_P 185 [0xb043fb1f028b292f,0x50f0c2b6b6db1f71,0x6d50f011fec55b30,0x0f075abbbdb2b6b0,0x010fc5b170f35eb5,0xf7d70f3b27de0f5c,0xb27dcb23c34c7d70,0xcdb52f62f0200c03,0x20208b32f5d03c88,0x6d2b6b0c1c0d7c0c,0xf43d12f082fd0f1c,0xded2b6b00f002ff1,0x8b8d4c4fd1c01b4d,0xd1d2cf0f22f8b28d,0x18b28d8b8d8bab0d,0x0b0f2d5b31f42f3d,0x1fcb10f28b02bbed,0xd001f3d19c71f9c7,0x0f28ceb4dfd01fbc,0xf00cc0f03b3b29c1,0xf0394d06d6c09c00,2567969]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
def s6_x_7 := toC16 s6_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_7 : 10 = s6_d_7.length := rfl
def s6_d_8 : List (List Nat) := [[Je,Jb,Jd,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_8 : LevelN true s6_T 8 s6_d_8 := levelStep_fast (nl := 10) (nx := s6_x_7) (decHints s6_P 18 [0x6b30f81f30f81fec,0x0fdb722bab5b1beb,2894771]) s6_cfg s6_l_7 s6_n_7 rfl (by decide +kernel)
def s6_x_8 := toC16 s6_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_8 : 1 = s6_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 9 := lowSearch s6_B s6_l_8 (by decide +kernel)

def s7_T : Nat := 0x8ffa8ffa8ffa8ffa
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (4369,3,[2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (17476,3,[2,3],false) := mkSlice (w := 2) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(4369,3,[2,3],false),(17476,3,[2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,15],[0,2,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,32768]
def s7_QM : List Nat := [1,4,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s7_d_3 : List (List Nat) := [[Je,Jb,JG,Vj],[Q5,Jb,Jd,Ja],[0xafaaafaaafaaafaa,Jb,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 3 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[Kx,Je,Jb,Jd,Ja],[Qm,Je,Jb,Jd,Ja],[Je,Jb,JG,Jd,Ja],[Je,Jb,Jd,Ja,Vj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 3) (nx := s7_x_3) (decHints s7_P 12 [0x0000201201041035]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 4 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[Je,Jb,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 4) (nx := s7_x_4) (decHints s7_P 9 [13509857302]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 0x8bf88bf88bf88bf8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (8738,3,[2,3],false) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(3855,3,[0,3,1],false),(65280,3,[2,1,0],true),(8738,3,[2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,s8_s_2,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,5,6,7,8,9,11,15],[0,1,2,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,32,64,128,256,512,2048,32768]
def s8_QM : List Nat := [1,2,4,1024,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,3,0,2,4]]
def s8_d_4 : List (List Nat) := [[Qm,Je,Jb,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [1]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 1 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[Je,Jb,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 1) (nx := s8_x_4) (decHints s8_P 5 [66340]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 1 = s8_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 0x08b808b808b808b8
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (255,3,[0,2,1],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(255,3,[0,2,1],false),(43690,3,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,s9_s_1,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,128,2048]
def s9_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,4]]
def s9_d_3 : List (List Nat) := [[Kx,Je,Jb,Jd],[QV,Jb,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[Je,Jb,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 5 [131380]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 1 = s9_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 0xeac8eac8eac8eac8
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s10_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[Je,Jb,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0x8bf8fbc88bf8fbc8
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1431655765,7,[2,1,3,4],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (4042322160,6,[1,0,3,4],false) := mkSlice (w := 4) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (4278255360,5,[4,2,1,0],true) := mkSlice (w := 8) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (16711935,4,[1,2,4,0],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (21845,3,[2,3,1],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_7 : SliceProp true s11_R s11_T (252641280,3,[0,3,1],false) := mkSlice (w := 16) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_8 : SliceProp true s11_R s11_T (4278190080,3,[2,1,0],true) := mkSlice (w := 24) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_9 : SliceProp true s11_R s11_T (269488144,3,[3,4],false) := mkSlice (w := 4) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_10 : SliceProp true s11_R s11_T (286326784,3,[2,3],false) := mkSlice (w := 16) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_11 : SliceProp true s11_R s11_T (538976288,3,[3,4],false) := mkSlice (w := 5) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_12 : SliceProp true s11_R s11_T (572653568,3,[2,3],false) := mkSlice (w := 17) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(1431655765,7,[2,1,3,4],false),(4042322160,6,[1,0,3,4],false),(4294901760,6,[0,1,2,3],false),(4278255360,5,[4,2,1,0],true),(16711935,4,[1,2,4,0],false),(3855,3,[0,3,1],false),(21845,3,[2,3,1],false),(252641280,3,[0,3,1],false),(4278190080,3,[2,1,0],true),(269488144,3,[3,4],false),(286326784,3,[2,3],false),(538976288,3,[3,4],false),(572653568,3,[2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,s11_s_1,s11_s_2,s11_s_3,s11_s_4,s11_s_5,s11_s_6,s11_s_7,s11_s_8,s11_s_9,s11_s_10,s11_s_11,s11_s_12,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(11,[]),(10,[]),(5,[]),(3,[]),(4,[]),(3,[(0,0,1)]),(0,[(0,0,3)]),(2,[]),(6,[]),(3,[(2,2,3)]),(8,[]),(1,[]),(9,[]),(1,[(2,2,3)]),(12,[]),(0,[]),(2,[(3,2,3)]),(0,[(3,1,2)]),(0,[(0,0,3),(1,4,2)]),(0,[(0,0,3),(3,4,2)]),(1,[(0,2,3)]),(7,[]),(1,[(3,2,3),(1,4,0)]),(1,[(3,2,3)]),(0,[(0,0,3),(1,4,1)]),(0,[(0,0,2),(1,4,1)]),(0,[(1,1,2)]),(0,[(3,2,3),(3,4,0)]),(0,[(3,2,3),(1,4,1)]),(0,[(3,2,3)]),(1,[(2,2,3),(1,4,0)]),(1,[(1,2,3)]),(1,[(0,2,3),(1,2,3)]),(0,[(0,0,3),(1,4,1),(0,0,5)]),(0,[(0,0,3),(3,4,2),(1,4,1)]),(0,[(2,0,2)]),(0,[(0,2,3),(3,4,0)]),(0,[(0,2,3)]),(0,[(2,0,3)]),(0,[(0,0,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,6,7,8,9,11,12,13,14,15,19,20,21,22,23,24,25,27,31],[0,1,2,4,5,10,16,17,18,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,64,128,256,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,16777216,33554432,134217728,2147483648]
def s11_QM : List Nat := [1,2,4,16,32,1024,65536,131072,262144,67108864,268435456,536870912,1073741824]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 40 40 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,1,3,4,5,8,10,9,7,12,14,11,40,41,44],[45,49,21,42,43,48,56,6,13,46,47,57,16,50,51,52],[54,86,17,20,53,58,63,69,71,84,19,23,55,61,62,64],[68,72,73,76,88,94,22,24,26,31,39,60,65,66,67,70],[74,75,77,78,80,85,87,89,91,92,93,95,98,99,25,29],[35,36,59,79,81,82,83,90,96,97,100,101,15,18,27,28],[30,32,33,34,37,38,102,103,104,105,106,107]]
def s11_d_3 : List (List Nat) := [[Kb,Jw,Je,JU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [43]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 1 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[Kb,Jw,Je,Jb,Jo],[Kb,Jy,Jb,Jo,Ja],[Kb,Je,Jb,JU,Ja],[Jw,Je,Jb,KD,Jo],[Jw,Je,J2,Jd,JU],[Jw,Je,Jd,JU,JD],[QQ,Je,Jb,J2,Jd],[0x3c3c0c0c3c3c0c0c,Je,Jo,JU,Ja],[Jy,Jb,J2,Jd,KF],[Jy,Jb,KD,Jo,Ja],[Jy,K8,Jo,Jd,Ja],[Jy,K9,Jo,Jd,Ja],[Jy,K9,Jd,Ja,Jc],[0x4454444444544444,K8,Jo,Jd,Ja],[0x44f4444444f44444,Jb,Jo,Jd,Ja],[0x44f4f4f444f4f4f4,Jb,Jd,Ja,Jc],[Je,Jb,J2,Jd,Qb],[Je,Jb,Jd,Qb,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 6 [60857430075]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 18 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[Qk,Jw,Je,Jb,Jo,Jd],[Qk,Jy,Jb,Jo,Jd,Ja],[Kb,Jw,Je,Jb,Jd,Jc],[Kb,Jy,Jb,Jd,Ja,Jc],[Kb,Je,Jb,Jo,Ja],[JJ,Jw,Je,Jb,Jo,Jd],[JJ,Jy,Jb,Jo,Jd,Ja],[0x0300330003003300,Je,Jb,Jo,Jd,Ja],[Ke,Qr,Je,Jb,Jd,Ja],[Ke,Jj,Je,Jb,Jd,Ja],[Ke,Jy,Jb,Jo,Jd,Ja],[Ke,Jy,Jb,Jd,Ja,Jc],[Ke,Je,J1,Jb,Jo,Ja],[Ke,Je,Jb,Jd,JU,Ja],[QN,Je,Jb,Jo,Jd,Ja],[QN,Je,Jb,Jd,Ja,Jc],[K0,Jw,Je,Jb,Jd,Jc],[K0,Jy,Jb,Jd,Ja,Jc],[K0,Je,Jb,Jd,JO,Jc],[Jw,0x7744774477447744,Jb,Jd,Ja,Jc],[Jw,Je,KC,Jb,Jo,Ja],[Jw,Je,Jb,J2,Jo,Jd],[Jw,Je,Jb,KD,Jd,Jc],[Jw,Je,Jb,Jo,Jd,JD],[Jw,Je,Jb,Jd,Qy,Jc],[Jw,Je,Jo,Jd,JU,Ja],[Jw,Je,Jd,JU,Ja,Jc],[QQ,Je,Jb,Jo,Jd,Ja],[Jy,Jb,J2,Jo,Jd,Ja],[Jy,Jb,J2,Jd,Ja,Jc],[Jy,Jb,KD,Jd,Ja,Jc],[Jy,Jb,Jo,Jd,JD,Ja],[Jy,Jb,Jo,Jd,Ja,KF],[Jy,Jb,Jd,Ja,Qy,Jc],[0x44f444f444f444f4,Jb,Jd,Ja,Jc],[Je,J1,Jb,Jo,Ja,KF],[Je,J1,Jo,JU,Ja],[Je,KC,Jb,Jo,Ja],[Je,Jb,K8,Jo,Jd,Ja],[Je,Jb,0xccfcfcfcccfcfcfc,Jd,Ja,Jc],[Je,Jb,Qu,Jo,Jd,Ja],[Je,Jb,0xcf00ff00cf00ff00,Jo,Jd,Ja],[Je,Jb,K9,Jo,Jd,Ja],[Je,Jb,K9,Jd,Ja,Jc],[Je,Jb,J2,Jo,Jd,JO],[Je,Jb,J2,Jd,JU,Ja],[Je,Jb,J2,Jd,JO,Jc],[Je,Jb,J2,Jd,KF],[Je,Jb,KD,Jo,Ja],[Je,Jb,Vb,Jo,Ja],[Je,Jb,Jo,0xf0f0c0c0f0f0c0c0,JU,Ja],[Je,Jb,Jo,Jd,Qb,Ja],[Je,Jb,Jo,Jd,0xfc00cc00fc00cc00,Ja],[Je,Jb,Jo,Jd,Ve,Ja],[Je,Jb,Jo,Jd,JD,JO],[Je,Jb,Jo,Jd,Ja,Qg],[Je,Jb,Jd,Qb,Ja,Jc],[Je,Jb,Jd,Ve,Ja,Jc],[Je,Jb,Jd,0xfcccfcfcfcccfcfc,Ja,Jc],[Je,Jb,Jd,JU,JD,Ja],[Je,K8,Jo,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 18) (nx := s11_x_4) (decHints s11_P 133 [0xb1d2b6b2c5c9b0ac,0x9b12b78b3b606013,0x82f01c4c03c1a6b0,0xc9b2b4bbba05251c,0xeb2a05b64b12b5b0,0xb0210ab3b86bab3b,0xa106021bd102c61f,0x4b65704ca252f03c,0x51eb562f1ab6518b,0xbb072f2019b506b6,0x02060c0102701062,0x0057bd19c68b75b6]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 61 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[Jh,Jw,Je,Jb,Jd,Ja],[Jh,Jy,Jb,Jd,Ja],[Jh,Je,Jb,Jd,Ja,JO],[Qk,Je,Jb,Jo,Jd,Ja],[Kx,Jw,Je,Jb,Jd,Jc],[Kx,Jy,Jb,Jd,Ja,Jc],[Kb,Je,Jb,Jd,Ja,Jc],[JJ,Jw,Je,Jb,Jd,Jc],[JJ,Jy,Jb,Jd,Ja,Jc],[JJ,Je,Jb,Jo,Jd,Ja],[Ke,Je,Jb,Jo,Jd,Ja],[Ke,Je,Jb,Jo,Jd,Ja,Jc],[Ke,Je,Jb,Jd,Ja,Jc],[K0,Je,Jb,Jd,Ja,Jc],[Qq,Je,Jb,Jd,Ja,Jc],[Qr,Je,Jb,Jo,Jd,Ja],[Qr,Je,Jb,Jd,Ja,Jc],[0x3300000033000000,Je,Jb,Jd,Ja,Jc],[Jw,Jy,Jb,Jd,Ja,Jc],[Jw,Je,KC,Jb,Jd,Ja,Jc],[Jw,Je,Jb,KN,Jd,Ja,Jc],[Jw,Je,Jb,JG,Jd,Jc],[Jw,Je,Jb,Jo,Jd,Ja],[Jw,Je,Jb,Jo,Jd,Ja,Jc],[Jw,Je,Jb,Jd,JD,Jc],[Jw,Q6,Jb,Jd,Ja,Jc],[JZ,Je,Jb,Jd,Ja,Jc],[Jj,Je,Jb,Jo,Jd,Ja],[Jj,Je,Jb,Jd,JD,Ja],[QR,Je,Jb,Jd,Ja,Jc],[Jy,0xbb00bb00bb00bb00,Jb,Jd,Ja,Jc],[Jy,Jb,JG,Jd,Ja,Jc],[Jy,Jb,Jo,Jd,Ja],[Jy,Jb,Jo,Jd,Ja,Jc],[Jy,Jb,Jd,JD,Ja,Jc],[Jy,Jb,Jd,Ja,0xff44ff44ff44ff44,Jc],[Jy,Jb,Jd,Ja,JO,Jc],[0x5544554455445544,Jb,Jd,Ja,Jc],[Je,J1,Jb,Jo,Ja],[Je,KC,Jb,Jd,Ja,Jc],[Je,Jb,0xccfcccfcccfcccfc,Jd,Ja,Jc],[Je,Jb,KN,Jd,Ja,Jc],[Je,Jb,Qu,Jd,Ja,Jc],[Je,Jb,J2,Jo,Jd,Ja],[Je,Jb,J2,Jd,Ja,Jc],[Je,Jb,JG,Jd,Qc,Ja,Jc],[Je,Jb,JG,Jd,JO,Jc],[Je,Jb,KD,Jd,Ja,Jc],[Je,Jb,Vb,Jd,Ja,Jc],[Je,Jb,Jo,Jd,JU,Ja],[Je,Jb,Jo,Jd,JU,Ja,Jc],[Je,Jb,Jo,Jd,JD,Ja],[Je,Jb,Jo,Jd,Ja,JO],[Je,Jb,Jo,Jd,Ja,JO,Jc],[Je,Jb,Jo,Jd,Ja,KF],[Je,Jb,Jo,Jd,Ja,KF,Jc],[Je,Jb,Jd,Qc,Ja,Jc],[Je,Jb,Jd,JU,Ja,Jc],[Je,Jb,Jd,JD,JO,Jc],[Je,Jb,Jd,Ja,Qy,Jc],[Je,Jb,Jd,Ja,Qz],[Je,Jb,Jd,Ja,QA,Jc],[Je,Jb,Jd,Ja,Qg,Jc],[Q5,Jb,Jd,Ja,Jc],[0xbabababababababa,Jb,Jd,Ja,Jc],[Q6,Jb,Jd,Ja,Jc],[0xbbbbaaaabbbbaaaa,Jb,Jd,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 61) (nx := s11_x_5) (decHints s11_P 595 [0xa202070720b0202f,0x0f1cb10107070202,0x50d13b659d10f1f8,0x0803a04d34a0512b,0xf010807d28fd850f,0x9b61f8c76081f161,0x3d324b78c18b718c,0xeb2840f085b2320b,0xb629d10d090f60b8,0x5fba1f0fc415b52e,0xcdb4cab9c2cfc1db,0x4fc11c12ed151511,0xb1c3cfcdb5102b1f,0x0c601c7b17b64db6,0xa010401a047bbbac,0x0ab101091f512cd1,0x1241720b10431012,0x401a0208208dd71f,0x430404042120b00f,0xf00f0fbd0f65a0bb,0xf4202b2d20510f70,0xbc234020f12101d1,0x242bc8b42424245b,0x01a010200b040b04,0x12310126b1012512,0x8020208081020912,0x3b6d5d20800c2cc0,0xb2dc0203c8cc202c,0x80808282dc9b0cce,0x90b020280807c820,0x14010104c60f18d0,0x121201210710a70f,0xf21013bd10b242f4,0x8ca0f10f0f5d6390,0xc6b0f51db4b12dec,0x17bdb17b6c40e1fc,0x32fac6c030a4031f,0x7b0d13d3111f040f,0x10acdc0f1013039d,0xf99ca0f210f018d0,0xc602106fb5e0f0c1,0x310bcad101f221fd,0xc515ec25050a24b1,0x11d3136c0ac0f505,0x60f6d22f1215ad20,0x5dbb0f51730f50ed,0x0140a31f121741ed,0x34020f210b2cd121,0x6ad76c230b221f04,0x231203171704d37d,0x00b030201f07170b,8203]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 67 = s11_d_6.length := rfl
def s11_d_7 : List (List Nat) := [[Jh,Je,Jb,Jd,Ja],[JI,Je,Jb,Jd,Ja,Jc],[Kx,Je,Jb,Jd,Ja,Jc],[JJ,Je,Jb,Jd,Ja,Jc],[Kf,Je,Jb,Jd,Ja,Jc],[Jw,Je,Jb,Jd,Ja,Jc],[Jj,Je,Jb,Jd,Ja,Jc],[Jy,Jb,Jd,Ja,Jc],[Je,J1,Jb,Jd,Ja,Jc],[Je,Jz,Jb,Jd,Ja,Jc],[Je,Js,Jb,Jd,Ja,Jc],[Je,Jb,JG,Jd,Ja,Jc],[Je,Jb,Jo,Jd,Ja],[Je,Jb,Jo,Jd,Ja,Jc],[Je,Jb,Jd,JD,Ja,Jc],[Je,Jb,Jd,Ja,JO,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 67) (nx := s11_x_6) (decHints s11_P 296 [0xb8b03ba2f9cb903f,0x51f303f1f29301b2,0x1f323fd3090f3c2f,0xb31704b31b5b51f2,0xb0f3030a1f341f71,0x932fb310d2ab41f9,0xb035c0cbd2f0936b,0x43e2f10f7c12102b,0x00f20c481f71f05c,0x32d423030ac7c91f,0x324d402b23dbc44b,0x30c20bb2cbf2f2fb,0x0f0cb5d30f901012,0x5b0dc2ac8d0240f6,0x30ab250f03b26d7d,0x020327c080f20cc2,0xfa0f0dcfd2020f23,0x17b02d46c305c4d1,0x11b309c1212ec103,0x80f1dc0f06dcb17b,0x9badb1f93de0f01b,0x6e1fc1f07dcb1b2c,0x130f9bcf0f01b2bb,0x091b4c3c31301fec,0x18c250f92f6bd0f9,0x4d411f30c40b2f70,0xf94310eb10ec15d9,0x0dd70f38ddd323d0,0xff0f1b9d6c3237c3,0x03202f11f308b2e0]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_7 : 16 = s11_d_7.length := rfl
def s11_d_8 : List (List Nat) := [[Je,Jb,Jd,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_8 : LevelN true s11_T 8 s11_d_8 := levelStep_fast (nl := 16) (nx := s11_x_7) (decHints s11_P 24 [0xd6b4b1babfb12fbb,0x8b1b3ceb92c5b3b1,0x009b95c1b2b94c9c]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
def s11_x_8 := toC16 s11_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_8 : 1 = s11_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 9 := lowSearch s11_B s11_l_8 (by decide +kernel)

def s12_T : Nat := 0x88fa88fa88fa88fa
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s12_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[Je,Jb,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 0x88b8fc8888b8fc88
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1431655765,6,[2,3,1,4],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (65535,4,[1,3,2,0],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (4278255360,4,[1,0,2,4],false) := mkSlice (w := 8) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (15728880,3,[0,4,1],false) := mkSlice (w := 4) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (16711680,3,[0,2,1],false) := mkSlice (w := 16) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (4042260480,3,[3,1,0],true) := mkSlice (w := 20) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (269488144,3,[3,4],false) := mkSlice (w := 4) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (538976288,3,[3,4],false) := mkSlice (w := 5) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(1431655765,6,[2,3,1,4],false),(4042322160,6,[0,1,3,4],false),(65535,4,[1,3,2,0],false),(4278255360,4,[1,0,2,4],false),(15728880,3,[0,4,1],false),(16711680,3,[0,2,1],false),(4042260480,3,[3,1,0],true),(269488144,3,[3,4],false),(538976288,3,[3,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_s_0,s13_s_1,s13_s_2,s13_s_3,s13_s_4,s13_s_5,s13_s_6,s13_s_7,s13_s_8,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(5,[]),(7,[]),(2,[]),(6,[]),(1,[]),(4,[]),(3,[]),(1,[(3,2,3)]),(0,[(3,1,3)]),(0,[(2,1,3),(3,1,3)]),(0,[(2,1,3)]),(0,[(1,1,3),(0,4,0)]),(0,[(1,1,3),(2,4,2)]),(0,[(1,1,3)]),(0,[(0,1,3),(3,4,0)]),(0,[(0,1,3),(1,4,2)]),(0,[(0,1,3)]),(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,7,10,11,12,13,14,15,19,20,21,23,27,31],[0,1,2,4,5,6,8,9,16,17,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,128,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,134217728,2147483648]
def s13_QM : List Nat := [1,2,4,16,32,64,256,512,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 19 19 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,3,2,4,19,20,21,23,6,22,24,25,26,7,27],[28,5,8,9,11,29,30,31,10,12,13,14,15,16,17,18],[32,33,34,35]]
def s13_d_4 : List (List Nat) := [[JE,JJ,Kf,Je,Jb],[JE,JJ,Jy,Jb,Jd],[0x0030303000303030,Je,Jb,Ja,Jc],[Kb,Jy,Jb,Ja,Jc],[0x3030300030303000,Je,Jb,Ja,Jc],[Jy,Jb,Vc,Ja,Jc],[0x4444ff444444ff44,Jb,Jd,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 7 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[JE,JJ,Je,Jb,Jd],[JE,Kf,Je,Jb,Ja,Jc],[JE,Jj,Je,Jb,Jd,Ja],[JE,Jy,Jb,Jd,Ja,Jc],[JE,Je,Jb,Jd,JO,Jc],[Kb,Je,Jb,Ja,Jc],[JJ,Kf,Je,Jb,Ja,Jc],[JJ,Jy,Jb,Jd,Ja,Jc],[Kf,Je,Jb,JD,Ja,Jc],[Kf,Je,Jb,Ja,Jc,Ka],[0x3333330033333300,Je,Jb,Jd,Ja,Jc],[Jy,Jb,Jd,JD,Ja,Jc],[Jy,Jb,Jd,Ja,Jc,Ka],[Je,Jb,0xccccffccccccffcc,Jd,Ja,Jc],[Je,Jb,Vc,Ja,Jc],[Je,Jb,Jd,Ja,Qg,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 7) (nx := s13_x_4) (decHints s13_P 43 [0xb20530546db1212b,0x3870651a1c792601,0x1840beb400ba3fb8,28716]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 16 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[JE,Je,Jb,Jd,Ja,Jc],[JJ,Je,Jb,Jd,Ja,Jc],[Kf,Je,Jb,Ja,Jc],[Jw,Je,Jb,Jd,Ja,Jc],[Jj,Je,Jb,Jd,Ja,Jc],[Jy,Jb,Jd,Ja,Jc],[Je,Jb,Jd,JD,Ja,Jc],[Je,Jb,Jd,Ja,JO,Jc],[Je,Jb,Jd,Ja,Jc,0xffffccccffffcccc],[Je,Jb,Jd,Ja,Jc,Ka]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 16) (nx := s13_x_5) (decHints s13_P 100 [0x9a9b1405c19b018c,0xb17b02108b517486,0xb65b4b0511b7b2b8,0x3b10230101010131,0x3c2bacbbb0720101,0x10b9092107c4b9bb,0xc1020321283b0103,0x06cab4013b5b4cb0,1]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 10 = s13_d_6.length := rfl
def s13_d_7 : List (List Nat) := [[Je,Jb,Jd,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 10) (nx := s13_x_6) (decHints s13_P 15 [0x84ba2b076b0b4cab,1700469611]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 1 = s13_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 0x88faffaa88faffaa
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,16,20),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s14_B s7_B s7_L (by decide +kernel)
def s14_Z : List SliceD := [(4042322160,6,[0,1,3,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_s_0,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,27,31],[0,2,4,6,16,18,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,134217728,2147483648]
def s14_QM : List Nat := [1,4,16,64,65536,262144,16777216,33554432,67108864,268435456,536870912,1073741824]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1]]
def s14_d_6 : List (List Nat) := [[Je,Jb,Jd,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1]) s14_cfg (LevelN_nil true s14_T 5) rfl rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 1 = s14_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 0x88a8f8a888a8f8a8
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (65535,4,[0,2,3,1],false) := mkSlice (w := 0) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(65535,4,[0,2,3,1],false),(808464432,3,[0,3,4],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_s_0,s15_s_1,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,5,7,11,12,13,14,15,19,21,23,27,31],[0,1,2,4,6,8,9,10,16,17,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,32,128,2048,4096,8192,16384,32768,524288,2097152,8388608,134217728,2147483648]
def s15_QM : List Nat := [1,2,4,16,64,256,512,1024,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3,4]]
def s15_d_4 : List (List Nat) := [[JE,Je,Jb,Jd,Ja],[Qo,Je,Jd,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 2 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[Je,Jb,Jd,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 2) (nx := s15_x_4) (decHints s15_P 5 [135940]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 1 = s15_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 0xeee2ece0eee2ece0
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (65535,4,[1,2,0,3],false) := mkSlice (w := 0) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (16711680,3,[2,0,1],false) := mkSlice (w := 16) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (168430090,3,[3,4,1],false) := mkSlice (w := 1) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(65535,4,[1,2,0,3],false),(16711680,3,[2,0,1],false),(168430090,3,[3,4,1],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_s_0,s16_s_1,s16_s_2,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[5,6,7,10,11,13,14,15,17,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,8,9,12,16,18,19,20,24,28])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [32,64,128,1024,2048,8192,16384,32768,131072,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s16_QM : List Nat := [1,2,4,8,16,256,512,4096,65536,262144,524288,1048576,16777216,268435456]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 3 3 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3,4,5]]
def s16_d_4 : List (List Nat) := [[JI,Je,Jb,Jd,Jc],[Qo,Jb,Jd,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 2 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[Je,Jb,Jd,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 2) (nx := s16_x_4) (decHints s16_P 7 [2298885]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 1 = s16_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 0x2c2c2c2c2c2c2c2c
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (170,3,[1,2],false) := mkSlice (w := 1) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(170,3,[1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_s_0,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32]
def s17_QM : List Nat := [1,2,16,64,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 31 3 5 32 (ofL [1057]) (ofL [32767]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1]]
def s17_d_3 : List (List Nat) := [[Je,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [1]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_3 : 1 = s17_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def stop_T : Nat := 0xddcc55f0ffcca000
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,12,13),(1,16,18),(2,9,13),(3,5,13),(4,2,18),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,9,[2,3,4,5,0],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (17361641481138401520,9,[1,4,3,5,0],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[1,4,2,3,5],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18374966859414961920,7,[4,1,2,5,0],false) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (56294136361779,7,[2,5,3,0],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (225176545447116,7,[2,5,3,0],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1085102592571150095,6,[4,1,3,5,0],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6148914691236517205,6,[5,4,3,1,2],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (2459565876494606882,6,[2,3,4,5],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (11574427654092267680,6,[1,4,3,5],false) := mkSlice (w := 5) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (17294086455919964160,6,[4,1,0,5],false) := mkSlice (w := 12) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (17361641477096079360,5,[0,3,4,1],true) := mkSlice (w := 36) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (2863311530,4,[3,4,1,2],false) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (4042322160,4,[3,4,1,0],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (361700864190383365,4,[3,4,1,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (12249977906276641280,4,[4,1,2,5],false) := mkSlice (w := 9) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (56075093029632,4,[2,5,0],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (56294136348672,3,[2,3,0],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (225176545394688,3,[2,3,0],false) := mkSlice (w := 34) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (22518341739479120,3,[1,5,4],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (23925738092625920,3,[1,2,4],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (45036683478958240,3,[1,5,4],false) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (47851476185251840,3,[1,2,4],false) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (216176080698999552,3,[4,5,0],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1157442765409226768,3,[3,5,4],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (11574427651397386240,3,[3,4,1],true) := mkSlice (w := 37) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (35321811050528,3,[3,5],false) := mkSlice (w := 5) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (141287244202112,3,[3,5],false) := mkSlice (w := 7) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (211106232582144,3,[0,5],false) := mkSlice (w := 14) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,9,[2,3,4,5,0],false),(17361641481138401520,9,[1,4,3,5,0],false),(12297829382473034410,8,[1,4,2,3,5],false),(18374966859414961920,7,[4,1,2,5,0],false),(56294136361779,7,[2,5,3,0],false),(225176545447116,7,[2,5,3,0],false),(1085102592571150095,6,[4,1,3,5,0],false),(6148914691236517205,6,[5,4,3,1,2],false),(2459565876494606882,6,[2,3,4,5],false),(11574427654092267680,6,[1,4,3,5],false),(17294086455919964160,6,[4,1,0,5],false),(17361641477096079360,5,[0,3,4,1],true),(2863311530,4,[3,4,1,2],false),(4042322160,4,[3,4,1,0],false),(361700864190383365,4,[3,4,1,5],false),(12249977906276641280,4,[4,1,2,5],false),(56075093029632,4,[2,5,0],false),(56294136348672,3,[2,3,0],false),(225176545394688,3,[2,3,0],false),(22518341739479120,3,[1,5,4],false),(23925738092625920,3,[1,2,4],false),(45036683478958240,3,[1,5,4],false),(47851476185251840,3,[1,2,4],false),(216176080698999552,3,[4,5,0],false),(1157442765409226768,3,[3,5,4],false),(11574427651397386240,3,[3,4,1],true),(35321811050528,3,[3,5],false),(141287244202112,3,[3,5],false),(211106232582144,3,[0,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,stop_s_24,stop_s_25,stop_s_26,stop_s_27,stop_s_28,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(28,[]),(20,[]),(26,[]),(11,[]),(12,[]),(14,[]),(7,[]),(10,[]),(17,[]),(4,[(0,2,3)]),(4,[(0,1,2),(3,4,0)]),(5,[(0,1,3)]),(21,[]),(15,[]),(4,[(0,1,2)]),(7,[(2,1,3)]),(2,[(3,1,4)]),(4,[(0,2,3),(0,4,1)]),(5,[(0,1,3),(3,4,2)]),(23,[]),(5,[(0,2,3),(3,4,1)]),(5,[(3,1,2)]),(5,[]),(5,[(3,1,3)]),(6,[]),(16,[]),(24,[]),(22,[]),(7,[(2,0,1)]),(5,[(3,1,3),(3,4,2)]),(5,[(0,2,3),(1,4,1)]),(5,[(2,2,3)]),(5,[(0,2,3),(0,1,3),(3,5,2)]),(11,[(0,0,1)]),(5,[(3,1,2),(3,4,3)]),(5,[(0,2,3),(2,4,1)]),(5,[(0,1,3),(0,2,3)]),(2,[]),(5,[(0,2,3),(3,1,3)]),(2,[(3,1,2)]),(2,[(0,3,4)]),(5,[(0,1,2),(3,4,0)]),(5,[(0,1,2),(3,4,3)]),(1,[(3,1,3)]),(5,[(0,2,3)]),(10,[(0,2,3)]),(8,[]),(2,[(3,0,1)]),(2,[(2,3,4)]),(5,[(0,1,2)]),(2,[(3,0,1),(0,3,4)]),(5,[(0,2,3),(0,4,1),(2,0,5)]),(13,[]),(2,[(0,3,4),(1,5,1)]),(5,[(0,2,3),(0,1,2)]),(5,[(0,2,3),(3,1,3),(3,5,2)]),(2,[(3,1,2),(0,3,4)]),(0,[(2,1,3)]),(2,[(1,1,4)]),(1,[(3,0,1),(0,3,4)]),(1,[(0,2,4),(3,5,3)]),(2,[(2,3,4),(3,1,4)]),(5,[(0,2,3),(1,4,1),(0,0,5)]),(2,[(2,3,4),(3,0,1)]),(2,[(2,3,4),(3,1,2)]),(2,[(0,3,4),(3,5,2)]),(6,[(2,0,1)]),(1,[(0,2,3)]),(2,[(2,3,4),(3,0,1),(1,5,6)]),(2,[(2,3,4),(1,5,1)]),(3,[(3,3,4)]),(2,[(3,0,1),(0,3,4),(3,6,2)]),(1,[(0,2,3),(1,5,1)]),(1,[(0,2,4)]),(2,[(3,1,2),(3,3,4)]),(2,[(3,3,4)]),(19,[]),(2,[(3,1,3)]),(1,[(3,0,1),(0,2,3)]),(4,[(0,1,3),(3,4,2)]),(2,[(3,0,1),(3,3,4)]),(1,[(3,1,3),(0,2,4)]),(5,[(0,2,3),(0,4,1)]),(1,[(0,2,4),(1,5,3)]),(2,[(1,1,3)]),(25,[]),(5,[(3,1,3),(3,4,2),(2,0,5)]),(1,[(0,3,4)]),(2,[(1,3,4)]),(1,[(3,0,1),(0,2,4)]),(2,[(0,3,4),(1,5,1),(2,2,6)]),(1,[(0,2,4),(1,5,1)]),(4,[(3,1,2)]),(2,[(3,1,2),(1,3,4)]),(0,[(0,1,4),(1,5,3),(0,0,6)]),(2,[(3,0,1),(1,3,4)]),(1,[(2,2,3)]),(1,[(1,1,3)]),(1,[(2,2,3),(3,0,1)]),(1,[]),(1,[(0,2,3),(1,1,3)]),(1,[(3,1,2)]),(1,[(3,3,4),(3,0,1)]),(0,[(3,3,4),(3,5,1),(2,0,6)]),(1,[(3,3,4)]),(4,[(0,1,3)]),(1,[(3,1,4)]),(4,[]),(2,[(1,3,4),(0,5,2)]),(18,[]),(1,[(2,2,3),(3,1,3)]),(1,[(0,2,3),(3,1,3)]),(1,[(2,2,3),(3,0,1),(1,5,6)]),(1,[(0,3,4),(3,5,2)]),(1,[(3,1,3),(2,2,4)]),(1,[(3,0,1)]),(1,[(0,2,4),(1,1,3)]),(1,[(3,0,1),(0,2,4),(3,6,3)]),(2,[(1,3,4),(2,5,1)]),(2,[(3,0,1),(1,3,4),(0,6,2)]),(0,[(0,1,4),(3,5,3)]),(4,[(0,2,3),(0,1,3),(3,5,2)]),(1,[(0,2,4),(0,5,3)]),(4,[(3,1,3)]),(1,[(2,2,4)]),(5,[(0,2,3),(0,1,2),(3,5,0)]),(0,[(0,3,4),(3,5,1),(0,6,4)]),(9,[]),(1,[(3,1,3),(3,5,2)]),(1,[(1,1,3),(0,5,2)]),(4,[(0,0,1)]),(4,[(3,1,2),(3,4,3)]),(0,[(2,1,3),(3,5,4)]),(1,[(3,3,4),(3,5,2)]),(1,[(3,1,3),(0,3,4)]),(1,[(3,1,3),(0,3,4),(3,6,2)]),(1,[(3,0,1),(0,3,4),(3,6,2)]),(1,[(2,2,4),(1,1,3)]),(4,[(2,2,3)]),(4,[(3,1,3),(0,2,3),(3,5,1)]),(1,[(0,2,4),(0,3,4)]),(0,[(0,3,4),(3,5,1)]),(0,[(0,1,4),(0,1,3),(1,6,2)]),(2,[(2,3,4),(3,3,4)]),(2,[(2,3,4),(3,1,2),(3,3,4)]),(2,[(2,3,4),(3,0,1),(3,3,4)]),(1,[(3,0,1),(0,2,4),(1,6,3)]),(1,[(3,0,1),(0,2,4),(0,6,3)]),(1,[(0,2,4),(0,5,3),(1,6,1)]),(0,[(0,1,4),(0,3,4),(3,6,1)]),(0,[(0,1,4),(1,5,3)]),(4,[(0,2,3),(1,4,1)]),(0,[(2,1,3),(0,1,4)]),(2,[(2,3,4),(1,1,3)]),(0,[(0,1,4),(0,1,3),(3,6,0)]),(4,[(0,2,3),(3,4,1)]),(4,[(0,2,3),(2,4,1)]),(0,[(2,1,3),(0,1,3),(1,6,2)]),(0,[(0,1,3),(3,5,0),(1,5,2)]),(1,[(3,1,3),(0,5,2)]),(0,[(2,1,3),(0,1,3),(3,6,0)]),(1,[(0,2,3),(3,5,4)]),(0,[(0,1,3),(0,5,4),(1,6,2)]),(0,[(0,1,3),(1,5,2)]),(4,[(2,0,1)]),(1,[(2,2,3),(1,5,1)]),(0,[(0,1,3),(1,1,3),(3,5,6)]),(0,[(2,1,3),(0,1,3)]),(1,[(2,2,3),(3,0,1),(0,2,3)]),(1,[(3,3,4),(3,1,3)]),(1,[(3,3,4),(1,5,1)]),(1,[(3,3,4),(3,5,2),(1,6,1)]),(0,[(3,3,4),(3,5,1),(2,0,6),(0,4,6)]),(1,[(0,3,4),(1,1,3)]),(0,[(0,3,4),(3,5,1),(3,3,4),(3,7,1)]),(0,[(0,1,3),(1,5,2),(2,0,6)]),(4,[(3,1,3),(3,4,2)]),(0,[(2,1,4),(0,1,3),(1,6,2)]),(0,[(2,1,4),(0,1,3),(3,6,0)]),(0,[(2,1,3),(2,1,4)]),(1,[(3,0,1),(2,2,4)]),(0,[(0,1,3),(3,5,4)]),(4,[(0,2,3),(3,1,3)]),(1,[(3,3,4),(0,2,4)]),(1,[(3,0,1),(0,2,4),(0,3,4)]),(0,[(3,1,3),(3,5,4)]),(0,[(3,3,4),(3,5,1)]),(0,[(1,1,3),(0,5,4)]),(0,[(0,1,3),(0,5,4),(3,6,0)]),(0,[(0,1,3),(0,5,4)]),(0,[(0,1,3),(3,5,0)]),(4,[(0,1,3),(0,2,3)]),(0,[(0,1,4),(0,1,3),(3,5,3)]),(0,[(0,1,4),(2,5,3),(3,6,1)]),(1,[(0,2,4),(3,3,4),(3,6,2)]),(1,[(0,2,4),(2,5,3)]),(0,[(2,1,3),(0,1,4),(3,6,3)]),(0,[(0,1,4),(0,1,3),(1,5,3)]),(1,[(0,2,4),(1,5,3),(3,1,6)]),(0,[(0,1,4),(0,5,3),(1,6,2),(2,0,7)]),(1,[(0,2,4),(0,3,4),(3,6,2)]),(1,[(0,2,4),(3,5,3),(2,5,1)]),(1,[(0,2,4),(2,5,1)]),(0,[(0,1,4),(2,5,3)]),(0,[(0,1,4),(0,1,3)]),(1,[(0,2,4),(3,5,3),(1,5,1)]),(0,[(0,1,4)]),(0,[(0,1,4),(3,5,3),(2,5,3)]),(0,[(0,1,4),(1,2,3),(3,5,6),(2,5,3)]),(27,[]),(1,[(2,2,3),(3,5,4)]),(0,[(1,1,3),(2,5,2)]),(0,[(0,1,3),(1,1,3),(3,5,6),(2,7,2)]),(0,[(0,1,3),(1,1,3),(3,5,6),(0,7,0)]),(0,[(0,1,3),(1,1,3),(3,5,6),(1,5,2)]),(0,[(0,1,3),(1,5,2),(1,1,3)]),(0,[(0,1,3),(1,5,2),(2,4,6)]),(0,[(0,1,3),(1,5,2),(0,4,6)]),(0,[(0,1,3),(1,5,2),(0,4,6),(3,7,0)]),(0,[(0,1,3),(3,5,0),(1,1,3),(3,5,7)]),(0,[(0,1,3),(1,1,3),(3,5,0)]),(0,[(0,1,3),(3,5,0),(3,6,4)]),(0,[(0,1,3),(3,5,4),(1,5,2)]),(0,[(0,1,3),(3,5,4),(3,5,0)]),(0,[(0,1,3),(0,5,4),(1,5,2)]),(0,[(0,1,3),(3,5,0),(0,5,4)]),(0,[(0,1,3),(3,5,0),(0,5,4),(1,7,2)]),(0,[(0,1,3),(0,5,4),(3,6,0),(1,5,2)]),(0,[(1,1,3),(0,5,0)]),(0,[(2,1,3),(3,1,3)]),(0,[(0,1,3),(1,1,3)]),(1,[(3,0,1),(0,2,3),(3,6,4)]),(0,[(0,1,3)]),(0,[(3,1,3),(3,3,4)]),(0,[(3,3,4),(0,1,3),(1,6,2)]),(0,[(3,3,4),(0,1,3),(3,6,0)]),(0,[(3,3,4),(0,1,3)]),(1,[(3,0,1),(3,3,4),(3,6,2)]),(0,[(3,3,4),(1,5,1)]),(0,[(0,3,4),(3,1,3)]),(0,[(2,1,3),(0,3,4)]),(0,[(0,3,4),(1,1,3),(2,6,2)]),(0,[(0,3,4),(1,1,3),(0,6,0)]),(0,[(0,3,4),(1,1,3)]),(0,[(0,3,4),(0,1,3),(1,6,2)]),(0,[(0,3,4),(0,1,3),(3,6,0)]),(0,[(0,3,4),(0,1,3)]),(1,[(0,3,4),(1,5,1)]),(0,[(3,1,3),(0,3,4),(3,6,1)]),(0,[(0,3,4),(3,5,1),(0,1,3),(1,7,2)]),(0,[(0,1,3),(3,5,0),(0,3,4),(3,7,1)]),(0,[(0,1,3),(0,3,4),(3,6,1)]),(0,[(0,3,4),(1,5,1)]),(1,[(3,3,4),(3,0,1),(0,3,4)]),(0,[(3,3,4),(0,3,4),(3,6,1)]),(0,[(0,3,4),(3,3,4),(3,6,1),(2,0,7)]),(0,[(0,3,4),(3,3,4),(3,6,1)]),(0,[(3,3,4),(3,5,1),(2,0,6),(0,3,4),(3,8,1)]),(0,[(3,3,4),(0,3,4)]),(0,[(0,3,4)]),(0,[(3,3,4)]),(1,[(0,3,4),(3,1,4)]),(0,[(2,1,4),(0,1,3),(1,6,2),(2,0,7)]),(0,[(2,1,3),(2,1,4),(0,1,3),(1,7,2)]),(0,[(2,1,3),(2,1,4),(0,1,3)]),(0,[(2,1,4),(0,1,3),(3,6,0),(1,6,2)]),(0,[(2,1,3),(2,1,4),(0,1,3),(3,7,0)]),(0,[(2,1,4),(0,1,3)]),(0,[(3,1,4),(3,5,3)]),(0,[(3,1,4),(1,5,3)]),(0,[(3,1,4)]),(1,[(3,3,4),(3,0,1),(0,2,4)]),(0,[(0,1,4),(3,3,4)]),(1,[(3,1,3),(0,2,4),(0,3,4)]),(1,[(0,2,4),(0,3,4),(1,1,3)]),(0,[(0,1,4),(0,3,4)]),(1,[(3,1,4),(0,2,4)]),(1,[(1,1,4),(0,2,4),(3,6,3)]),(0,[(3,3,4),(0,1,4),(3,6,3)]),(1,[(3,1,4),(0,2,4),(3,6,3)]),(0,[(0,1,4),(3,5,3),(3,6,4)]),(0,[(3,1,3)]),(0,[(1,1,3)]),(0,[(0,1,4),(0,1,3),(1,6,2),(2,0,7)]),(0,[(2,1,3),(0,1,4),(0,1,3)]),(0,[(0,1,4),(0,1,3),(3,6,0),(1,6,2)]),(0,[(0,1,4),(1,2,3),(0,6,1)]),(1,[(0,2,4),(1,1,3),(0,6,2)]),(1,[(3,0,1),(0,2,4),(2,6,3)]),(1,[(0,2,4),(2,5,3),(1,6,1)]),(0,[(0,1,4),(3,3,4),(3,6,1),(2,0,7)]),(1,[(3,0,1),(0,2,4),(3,3,4),(3,7,2)]),(0,[(2,1,3),(0,1,4),(1,6,3)]),(2,[(3,1,2),(1,3,4),(0,5,6)]),(1,[(3,1,3),(0,2,4),(0,6,3)]),(1,[(0,2,4),(0,5,3),(1,1,3)]),(0,[(0,1,4),(3,5,3),(1,5,3),(0,0,7)]),(0,[(0,1,4),(3,5,3),(1,5,3)]),(0,[(0,1,4),(0,5,3),(1,6,2)]),(0,[(2,1,4)]),(1,[(3,1,3),(0,2,4),(0,3,4),(3,7,2)]),(1,[(3,0,1),(0,2,4),(0,3,4),(3,7,2)]),(0,[(0,1,4),(0,5,3),(3,6,0)]),(1,[(0,2,4),(1,5,1),(0,6,3)]),(0,[(0,1,4),(0,5,3)]),(0,[(0,1,4),(1,5,2),(2,6,3),(3,5,3)]),(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[13,15,18,19,22,23,24,25,26,27,28,29,30,31,36,37,38,39,40,42,44,46,50,51,54,55,56,58,59,60,62,63],[0,1,2,3,4,5,6,7,8,9,10,11,12,14,16,17,20,21,32,33,34,35,41,43,45,47,48,49,52,53,57,61])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8192,32768,262144,524288,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,68719476736,137438953472,274877906944,549755813888,1099511627776,4398046511104,17592186044416,70368744177664,1125899906842624,2251799813685248,18014398509481984,36028797018963968,72057594037927936,288230376151711744,576460752303423488,1152921504606846976,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,16384,65536,131072,1048576,2097152,4294967296,8589934592,17179869184,34359738368,2199023255552,8796093022208,35184372088832,140737488355328,281474976710656,562949953421312,4503599627370496,9007199254740992,144115188075855872,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 307 307 4294967295 32 32 4294967296 (ofL [4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,15]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,4,2,5,3,6,12,8,7,13,9,14,10,11,21],[19,27,15,25,24,20,16,18,17,23,28,52,33,45,76,22],[30,35,39,40,29,48,85,54,41,34,50,56,63,64,32,61],[70,44,49,26,37,47,58,36,53,77,88,209,42,74,75,31],[51,62,38,82,340,60,65,69,307,338,68,79,80,92,105,329],[333,335,339,71,93,95,312,323,341,43,319,320,328,330,332,334],[348,84,90,120,311,313,325,327,343,347,351,355,362,372,55,83],[156,314,315,316,318,321,346,350,352,357,361,395,94,123,308,310],[317,326,342,345,356,358,359,366,368,385,534,57,59,67,81,91],[122,152,155,309,322,324,331,337,353,369,376,378,379,382,383,391],[397,409,411,413,419,428,448,499,66,72,73,100,107,108,110,111],[150,159,336,344,354,364,371,373,392,399,403,412,418,431,434,436],[443,444,446,450,457,458,473,494,501,515,516,545,562,46,78,86],[109,116,118,141,151,154,185,190,202,349,360,363,365,367,370,375],[377,380,386,387,388,389,396,398,401,402,414,416,420,422,430,432],[435,440,441,445,447,449,452,453,454,455,456,459,462,475,480,495],[497,500,504,505,507,512,513,524,527,538,543]]
def stop_d_4 : List (List Nat) := [[JP,Jj,Jn,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 1 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[Kl,JH,Je,Js,Ja,Jf],[JF,Jh,Ks,Jb,Ja,Jc],[JF,Jj,Ks,Jd,Ja,Jc],[JF,Ks,Js,Jd,Ja,Jc],[Jl,JH,Jr,Jb,Jc,Jf],[Jl,Jp,Jj,Jr,Jc,Jf],[Jl,Jj,Jg,JL,Ja,Jc],[Kw,Jh,Jq,Jb,Ja,Jc],[Kw,Jj,Jq,Jd,Ja,Jc],[1030792212480,JT,Je,Jb,Jc,Jf],[JH,JT,Je,Jb,Jc,Jf],[KW,Jq,Jb,Kj,Jc,Jf],[KY,Jq,Jb,Ja,Jc,Jf],[Jh,Jn,Jb,JA,Jc,Jf],[Jh,QS,Jb,Jc,Jf,JB],[Jh,Jq,Jb,Ja,Jc,Vu],[Jh,K4,Jb,Ja,Jc,Jf],[Jk,Qt,Jx,Jb,Ja,Jc],[Jk,Jx,Jb,JL,Ja,Jc],[JP,Jj,Jx,Ja,Jc,Jf],[JP,Jj,Jg,JA,Jc,Jf],[JP,Jj,Jg,Ja,Jc,Jf],[JP,Jj,Jm,Ja,Jc,Jf],[JP,Jn,Jb,Jc,Jf],[QJ,JT,Jj,Je,Jc,Jf],[Jp,JT,Jj,Je,Jc,Jf],[Jp,Jj,Jn,Je,Jc,Jf],[Jp,JV,Je,Ja,Jc,Jf],[JT,Je,Jb,Jc,0xffff00f0fffff000,Jf],[0x22220000aa22aa00,Kz,Jd,Ja,Jc,Jf],[0x30f000f0f0f0f0f0,JV,Je,Ja,Jc,Jf],[Jj,Jn,Jd,JA,Jc,Jf],[Jj,Jq,JL,Ja,Jc,Jf],[Jj,K4,Jd,Ja,Jc,Jf],[Jj,Jx,JL,Ja,Jc,Jf],[Jj,Jg,JL,Ji,Ja,Jc],[Jj,Je,JL,Ji,Ja,Jc],[K2,Jn,Jd,Ja,Jc,Jf],[K2,Jq,Jd,Ja,Jc,Jf],[Jn,Kz,Jg,Jd,Jc,Jf],[Jn,Jb,Jd,Jc,0xffffff0055ff5500,Jf],[Jn,Jb,Jd,Jc,J9,Jf],[0x550055f00000f0f0,Je,Jb,Ja,Jc,Jf],[K4,Js,Jd,Ja,Jc,Jf],[Kz,Jg,Jd,Ja,Jc,Jf],[0xaa0055ffaa00aa00,Jb,Jd,Ja,Jc,Jf],[Jx,Js,JL,Ja,Jc,Jf],[Jg,Jb,Kn,Jc,Vs,Jf],[Jg,Jb,0xff005ff0ff005ff0,Jc,Jf],[Jg,Jb,Ji,Ja,Jc,QB],[Jg,Jb,JA,Vh,Jc,Jf],[Jg,Jb,Vi,Jc,Jf],[Jg,Jb,Kj,Jc,Jf,Vv],[Je,0xcccc0000ccccff00,Jd,Ja,Jt,Jf],[Je,Jb,0xf00000f0f000f000,Vf,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 18 [0xfd0f01c40d0df34f,0xf21d0f101df147d0,263376]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 55 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[J7,Jg,Jb,Kj,Jc,Jf],[J7,Je,Jb,Ja,Qe,Jc],[J7,Je,Jb,Ja,Qe,Jc,Jf],[Kl,JH,Je,Jb,Ja,Jc,Jf],[Kl,Je,Js,Jd,Ja,Jt,Jf],[JF,Jh,Jn,Jb,Ja,Jc,Jf],[JF,Jh,Jq,Jb,Ja,Jc,Jf],[JF,Jk,Jn,Jb,Jd,Ja,Jc],[JF,Jj,Jn,Jd,Ja,Jc,Jf],[JF,Jj,Jq,Jd,Ja,Jc,Jf],[JF,0x3333333300000000,Jq,Jb,Jd,Ja,Jc],[JF,Jn,Js,Jd,Ja,Jc,Jf],[JF,Jn,Jb,Jd,Jc,Ka,Jf],[JF,Jq,Js,Jd,Ja,Jc,Jf],[JF,Jq,Jb,Jd,Ja,0xffff000000000000,Jc],[JF,Ks,Jb,Jd,Ja,Jc],[Ju,Jh,Jn,Jb,Ja,Jc,Jf],[Ju,Jh,Jq,Jb,Ja,Jc,Jf],[Ju,Jk,Jn,Jb,Jd,Ja,Jc],[Ju,JP,Jj,Je,Ja,Jc,Jf],[Ju,Jp,Jj,Je,Ja,Jc,Jf],[Ju,Jj,Jn,Jd,Ja,Jc,Jf],[Ju,Jj,Jq,Jd,Ja,Jc,Jf],[Ju,Jn,Jb,Jd,Jc,Ka,Jf],[Ju,Ks,Jb,Jd,Ja,Jc],[Jl,JH,Je,Jb,Ji,Jc,Jf],[Jl,JH,Je,Jb,Ja,Jc,Jf],[Jl,JY,Jh,Je,Jb,Ji,Jc],[Jl,Jh,Jr,Jb,Ji,Jc,Jf],[Jl,Jh,Jq,Jg,Jb,Ja,Jc],[Jl,Jh,Jq,Je,Jb,Ja,Jc],[Jl,Jh,Jg,Jb,Ji,Jc,Jf],[Jl,Jh,Jg,Jb,Ja,Jc,JB],[Jl,Jk,Jp,Je,Jb,Ja,Jc],[Jl,Jk,Jg,Jb,Jd,Ji,Jc],[Jl,Jk,Je,Jb,Kc,Ja,Jc],[Jl,Jk,Je,Jb,Jd,Ja,Jt],[Jl,J8,Jg,Jb,Jd,Ja,Jc],[Jl,Jp,Jj,Je,Ji,Jc,Jf],[Jl,Jp,Jj,Je,Ja,Jc,Jf],[Jl,Jp,Jr,Jb,Jc,Jf],[Jl,Jj,Jr,Jd,Ji,Jc,Jf],[Jl,Jj,Jq,Jg,Jd,Ja,Jc],[Jl,Jj,Jq,Je,Jd,Ja,Jc],[Jl,Jj,Jg,Jd,Ji,Jc,Jf],[Jl,Jj,Jg,Jd,Ja,Jc,JB],[Jl,JV,Jr,Jd,Ja,Jc,Jf],[Jl,JV,Jg,Jd,Ja,Jc,Jf],[Jl,Jr,Jb,Jd,Jc,Jt,Jf],[Jl,Jg,Jb,JL,Ja,Jc],[Jl,Je,Jb,Ji,KO,Jc,Jf],[Kw,Jq,Jb,Jd,Ja,Jc],[QD,Je,Jb,JA,Ja,Jc,Jf],[QD,Je,Jb,Ja,Jc,J9,Jf],[JH,JX,Je,Jb,Ja,Jt,Jf],[JH,JS,Je,Jb,Ja,Jt,Jf],[JH,JE,Je,Jb,Ja,Jt,Jf],[JH,Jk,Je,Jb,Ji,Ja,Jt],[JH,Jk,Je,Jb,Ja,Jt,Jf],[JH,Jr,Jb,Ji,Ja,Jc,Jf],[JH,Jr,Jb,Ja,Jc,Jt,Jf],[JH,Jr,Jb,Ja,Jc,Jf],[JH,Jg,Jb,Ji,Ja,Jc,Jf],[JH,Jg,Jb,Ja,Jc,Jt,Jf],[JH,Jg,Jb,Ja,Jc,Jf],[JH,Je,Jb,Ji,Jc,Jf,JR],[JH,Je,Jb,Ja,Ku,Jt,Jf],[1095216725760,JT,Je,Jb,Jd,Jc,Jf],[Qj,Jh,Jq,Jb,Ja,Jc,Jf],[Qj,Jg,Jb,Kn,Jc,Jf],[KT,Jg,Jb,Ja,Jc,Kv,Jf],[KT,Jg,Jb,Ja,Jc,Jf],[KT,Je,Jb,Ji,Ja,Jc,Jf],[KT,Je,Jb,Ja,Jc,Kv,Jf],[KU,Jg,Jb,Ja,Jc,KH,Jf],[KU,Jg,Jb,Ja,Jc,JM,Jf],[KU,Jg,Jb,Ja,Jc,Jf],[KU,Je,Jb,Ja,Jc,JM,Jf],[KV,QY,Jb,Jd,Ja,Jc,Jf],[KW,Jh,Jq,Jb,Ja,Jc,Jf],[KW,Jg,Jb,Kj,Jc,Jf],[Ko,Jh,Jn,Jb,Ja,Jc,Jf],[Ko,Jh,Jq,Jb,Ja,Jc,Jf],[QG,KA,Jb,Jd,Ja,Jc,Jf],[0x0000aaaaff00ff00,Jk,Je,Jb,Jd,Ja,Jc],[JY,Jg,Jb,Kn,Jc,Jf],[JY,Q3,Jb,Ja,Jc,Jf],[KY,J8,Jg,Jb,Ja,Jc,Jf],[KY,Jg,Jb,Ja,Jc,Jf],[KY,Jg,Jb,Ja,Jc,Jf,JB],[Jh,JN,Jn,Je,Jb,Jc,Jf],[Jh,JT,Je,Jb,Ji,Jc,Jf],[Jh,JT,Je,Jb,Jc,Jf],[Jh,0x550055005500f500,Je,Jb,Ja,Jc,Jf],[Jh,Jn,Jg,Jb,Ja,Jc,Jf],[Jh,Jn,Jg,Jb,Jc,Jf],[Jh,Jn,Je,Jb,Ji,Jc,Jf],[Jh,QS,Jg,Jb,Jc,Jf],[Jh,0x5500f50055005500,Je,Jb,Ja,Jc,Jf],[Jh,QT,K6,Jb,Ja,Jc,Jf],[Jh,QT,Je,Jb,Ja,Jc,Jf],[Jh,Jq,Jg,Jb,Kn,Jc,Jf],[Jh,Jq,Jg,Jb,Ji,Ja,Jc],[Jh,Jq,Jg,Jb,Kj,Jc,Jf],[Jh,Jq,J6,Jb,Ja,Jc,Jf],[Jh,Jq,Je,Jb,Ji,Ja,Jc],[Jh,Jq,Jb,Ja,Jc,Jf,JB],[Jh,Jx,Jb,JA,Ja,Jc,Jf],[Jh,Jx,Jb,Ja,Jc,Jf,JB],[Jh,Jg,Jb,Kn,Jc,Jf,JB],[Jh,Jg,Jb,Qv,Jc,Jf],[Jh,Jg,Jb,Ji,Ja,Jc,JB],[Jh,Jg,Jb,JA,Ja,Jc,Jf],[Jh,Jg,Jb,JA,Jc,Jf],[Jh,Jg,Jb,Vg,Jc,Jf],[Jh,Jg,Jb,Ja,Jc,0xffff5fff00000000,Jf],[Jh,Jg,Jb,Ja,Jc,Vs,Jf],[Jh,Jg,Jb,Ja,Jc,Jf,Vu],[Jh,Jg,Jb,Ja,Jc,Jf,Vv],[Jh,Jg,Jb,Kj,Jc,Jf,JB],[Jh,K6,Jb,Ja,Jc,Jf,0xffffffffaaaaaa0a],[Jh,Jm,Jb,JA,Ja,Jc,Jf],[Jh,Je,Jb,Qv,Ji,Jc,Jf],[Jh,Je,Jb,Ji,Ja,Jc,JB],[Jk,Jp,Jg,Jb,Ji,Ja,Jc],[Jk,Jp,Jg,Jb,Ja,Jc,Jf],[Jk,Km,Jg,Jb,Ja,Jc,Jf],[Jk,Jn,Jg,Jb,Jd,Ja,Jc],[Jk,Jn,Jg,Jb,Jd,Jc],[Jk,Jn,Jg,Jb,Jd,Jc,Jf],[Jk,Jn,KL,Jb,Jd,Ja,Jc],[Jk,Qt,Jg,Jb,Ja,Jc,Jf],[Jk,Jx,KA,Jb,Jd,Ja,Jc],[Jk,Jx,Jb,Jd,Ja,Jc,JB],[Jk,Jg,Jb,Kc,Ja,Jc,Jf],[Jk,Jg,Jb,0xf0f050f0f0f0f0f0,Ja,Jc,Jf],[Jk,Jg,Jb,JL,Ja,Jc,Jf],[Jk,Jg,Jb,Jd,JW,Ji,Jc],[Jk,Jg,Jb,Jd,Qw,Jc,Jf],[Jk,Jg,Jb,Jd,Ji,Ja,Jt],[Jk,Jg,Jb,Jd,JA,Ja,Jc],[Jk,Jg,Jb,Jd,JA,Jc],[Jk,Jg,Jb,Jd,Ja,Kv,Jf],[Jk,Jg,Jb,Jd,Ja,Jt,Jf],[Jk,Jm,Je,Jb,Va,Ja,Jc],[Jk,Jm,Je,Jb,Kt,Ja,Jc],[J8,Jq,Jb,Jd,Ja,Jc,Jf],[J8,Jx,Jb,Jd,Ja,Jc,Jf],[J8,Jg,Jb,JL,Ja,Jc,Jf],[J8,Jg,Jb,Jd,Ji,Ja,Jc],[J8,Je,Jb,Jd,Ji,Ja,Jc],[J4,Jp,Jj,Je,Ja,Jc,Jf],[J4,Je,Jb,Ja,KO,Jc,Jf],[Kq,Jr,Jb,Ja,Jc,Jf],[Kq,Jg,Jb,Kd,Jc,Jf],[Kq,Jg,Jb,Ja,Jc,Jf],[Kq,Je,Jb,Ja,0xff0fff0f00000000,Jc,Jv],[JP,Jj,Je,JA,Ja,Jc,Jf],[JP,Jj,Je,Ja,Jc,Jf],[JP,Jx,Jb,Ja,Jc,Jf],[JP,Jg,Jb,JA,Jc,Jf],[JP,Jg,Jb,Ja,Jc,Jf],[JP,Jm,Jb,Ja,Jc,Jf],[JP,Je,Jb,Ja,Jc,J9,Jf],[QJ,JT,Je,Jb,Jc,Jf],[Jp,JT,Je,Jb,Jc,Jf],[Jp,Jj,Jr,Ji,Ja,Jc,Jf],[Jp,Jj,Jr,Ja,Jc,Jf],[Jp,Jj,Jx,Je,Ja,Jc,Jf],[Jp,Jj,Jg,Je,Ja,Jc,Jf],[Jp,Jj,Jg,Ji,Ja,Jc,Jf],[Jp,Jj,Jg,Ja,Jc,Jf],[Jp,Jj,Q0,Je,Ja,Jc,Jf],[Jp,Jj,Jm,Je,Ja,Jc,Jf],[Jp,Jj,Je,Ji,Jc,Jf,JR],[Jp,Jr,Jb,Ja,Jc,Jt,Jf],[Jp,Jn,Je,Jb,Jc,Jf],[Jp,Jg,Jb,Ja,Jc,JM,Jf],[Jp,Jg,Jb,Ja,Jc,Jt,Jf],[Jp,Je,Jb,Ja,Jc,JQ,Jf],[Jp,Je,Jb,Ja,Jc,Kv,Jf],[Jp,Je,Jb,Ja,Jc,JM,Jf],[Jp,Je,Jb,Ja,Jc,0xffffaa0affff0a0a,Jf],[Ql,Jg,Jb,Ja,Jc,Jf],[Ql,Jm,Jb,Ja,Jc,Jf],[JN,Jj,Jn,Je,Jd,Jc,Jf],[JT,Jj,Je,Jd,Ji,Jc,Jf],[JT,Jj,Je,Jd,Jc,Jf],[JT,Je,Jb,Jd,Jc,Jt,Jf],[Jj,Km,Jg,Ja,Jc,Jf],[Jj,Km,Je,Ji,Ja,Jc,Jf],[Jj,Km,Je,Ja,Jc,Jf],[Jj,Jn,Jg,Jd,Ja,Jc,Jf],[Jj,Jn,Jg,Jd,Jc,Jf],[Jj,Jn,Je,Jd,Ji,Jc,Jf],[Jj,Jq,Jg,Jd,Ji,Ja,Jc],[Jj,Jq,J6,Jd,Ja,Jc,Jf],[Jj,Jq,Je,Jd,Ji,Ja,Jc],[Jj,Jq,Jd,Ja,Jc,Jf,JB],[Jj,Jx,Jd,JA,Ja,Jc,Jf],[Jj,Jx,Jd,Ja,Jc,Jf,JB],[Jj,Jg,Je,JL,Ja,Jc,Jf],[Jj,Jg,JL,Ja,Jc,Jf],[Jj,Jg,JL,Ja,Jc,Jf,JB],[Jj,Jg,Jd,Ji,Ja,Jc,JB],[Jj,Jg,Jd,JA,Ja,Jc,Jf],[Jj,Jg,Jd,JA,Jc,Jf],[Jj,Jm,Je,Kt,Ja,Jc,Jf],[Jj,Jm,Jd,JA,Ja,Jc,Jf],[Jj,Je,JL,Ja,Jc,Jf],[Jj,Je,Jd,Ji,Ja,Jc,JB],[K2,Jg,Jd,Ja,Jc,Jf],[K2,Je,Jd,Ja,Jc,Jf],[JV,Jr,Jd,Ja,Jc,Jf],[JV,0x8888aaaa008800aa,Je,Jd,Ja,Jc,Jf],[JV,Jg,Je,Jd,Ja,Jc,Jf],[JV,Jg,Jd,Ja,Jc,Jf],[JV,Jm,Je,Jd,Ja,Jc,Jf],[JV,J0,Je,Jd,Ja,Jc,Jf],[JV,Je,0xcc00ff0000000000,Jd,Ja,Jc,Jf],[JV,Je,Jd,Ji,Ja,Jc,Jf],[0x505050f05050f0f0,Je,Jb,Ja,Jc,Jt,Jf],[Km,Je,Jb,Ja,Jc,Jt,Jf],[Jr,Jb,Kc,Ja,Jc,Jf],[Jr,Jb,Ja,Jc,Ku,Jf],[Jn,Kz,Je,Jd,Ja,Jc,Jf],[Jn,Jg,Jb,Jd,Jc,KG,Jf],[Jn,Jg,Jb,Jd,Jc,Jv],[Jn,Jg,Q8,Jd,Jc,Jf],[Jn,Je,0xaaffaa0000ff0000,Jb,Jd,Jc,Jf],[Jn,Je,Jb,Jd,Jc,Jt,Jf],[Jn,Jb,Jd,JA,Jc,Jf],[Jn,Jb,Jd,Ja,Jc,Qh,Jf],[Jn,Jb,Jd,Ja,Jc,KR,Jf],[Jn,Jb,Jd,Ja,Jc,JM,Jf],[Jn,Jb,Jd,Jc,JM,Jf],[Jq,Jb,JL,Ja,Jc,Jf],[Jq,Jb,Jd,Ja,Jc,Qh,Jf],[K4,Jb,Jd,Ja,Jc,Jf],[Kz,Jm,Je,Jd,Ja,Jc,Jf],[Kz,Je,Jd,Ja,Jc,Jf],[Qt,Jg,Jb,Ja,Jc,Jf],[Jx,KA,Jb,Jd,Ja,Jc,Jf],[Jx,Je,Jb,Ja,KO,Jc,Jf],[Jx,Js,Jd,JA,Ja,Jc,Jf],[Jx,Js,Jd,Ja,Jc,Jf,JB],[Jx,Jb,JL,Ja,Jc,Jf],[Jx,Jb,Jd,Ja,Jc,J9,Jf],[Jg,Je,Jb,Ja,Jc,QB,Jf],[Jg,Jb,Kc,Ja,Jc,Jf],[Jg,Jb,0xf0f0f0f00000a000,Ja,Jc,Jf],[Jg,Jb,Vd,Ja,Jc,Jf],[Jg,Jb,JL,Ji,Ja,Jc],[Jg,Jb,0xf0f0f0f0f0f0a000,Ja,Jc,Jf],[Jg,Jb,Jd,JA,Jc,J9,Jf],[Jg,Jb,Jd,JA,Jc,Jv],[Jg,Jb,Jd,Ja,Jc,KG,Jf],[Jg,Jb,Jd,Ja,Jc,J9,Jf],[Jg,Jb,Ja,Jc,Ku,Jf],[Jg,Jb,Ja,Jc,0xffff0f0faa000a00,Jf,JB],[Jg,Jb,Ja,Jc,Vm,Jf],[Jg,Jb,Ja,Jc,QB,Jf],[0xaaaa0000aaaaaa00,Jb,Jd,Ja,Jc,KG,Jf],[Q2,Jb,Jd,Ja,Jc,J9,Jf],[KM,Jb,0xf0f0f0f0a0a0a000,Ja,Jc,Jf],[Jm,Jb,Jd,Ja,Jc,J9,Jf],[Je,Jb,Kc,Ja,Jc,JQ,Jf],[Je,Jb,JL,Ji,Ja,Jc],[Je,Jb,Jd,Vf,Jc,Jf],[Je,Jb,Jd,Ja,JQ,Jt,Jf],[Je,Jb,JA,Ja,Vh,Jc,Jf],[Je,Jb,Ja,Vi,Jc,Jf],[Je,Jb,Ja,Jc,0xffff00f0ffffa0f0,Jf],[Je,Jb,Ja,Jc,0xffff0f0f0000f0f0,Jf],[Je,Jb,Ja,Jc,Vm,Jf],[Je,Jb,Ja,Ku,Jt,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 55) (nx := stop_x_5) (decHints stop_P 687 [0x0300f40a4f5b413f,0xfd0f0f9fd0f2b05b,0x4fe0fad87f2c1f02,0xc0dfe2fe70df90f8,0xf0d34f1c85f44f1f,0x0df12e0ffc41f202,0x2f090df592f2b0b8,0x42f05b2020205b09,0xb1fa01df92f71b1f,0xdfa2f0b1f190df21,0xb1ca2f5b1292f701,0x63f1c73f131df105,0x2f2b49f5b4745b40,0x01df792f02b02b07,0x792f072f75b72f06,0x4f0404d70dfb11df,0x0df083f80dc2bdc5,0xb395f9c0df20f04d,0x7c0df7097f4003f5,0x0df7050f72f7450f,0x750f250f5b750f7c,0x93fdc0dfd3f50f5b,0x93f404b4f003f5b3,0xb40d3f511df40740,0x5b60f1c04030a4f5,0x5b60ff1f4521df1c,0xb04383f54f04f1f0,0x043d4970df3d0740,0xf0430404a3f30404,0xf402f0f1f93f4020,0x40e3f45b05b030c1,0x97f030405b033f47,0x404a3f04b4f095f4,0xda05b50f5b002f5b,0xdf970df3d1970df3,0x1c5b60f218d3dc21,0xb50f5b0b2fa5fa5f,0xa8d3d1cb2f5b60f5,0x4f1f8bdb33f233f2,0x7015b75b1c5b60f1,0x4f047d70df1d70df,0x49fd6f49fc2f81f6,0x2f1470441f81f12f,0x1df472164fca0df2,0x12f5b15b721c2f22,0x141fff0df22f143c,0xf83f61f049f5b472,0xd0df54f0cb5f5d0d,0x081f081fb1f032fb,0xf081f51f3b1f081f,0x901df0732f51f081,0x72151faf0df17470,0xbd70dfd11df0705b,0x702b3c02e0df0702,0x32f07b33c313dc2b,0xf50f54f06d0dfb5f,0xb3f0f2f81f50f081,0x1f3d7b3dd21df03d,0xf64fe0f770df71f5,0xd1f770df60fd1f90,0x071fa2f74f60f71f,0x321df7b33f12f74f,0x60f41fe0f033fc2f,0xf0f0d2fd2f8770df,0xf3f0f8f0f6c84f7b,0xf0f0f0f0f0f0f0f0,0x750fad0df0742fc5,0x707070250f3e0df0,0xc3d8d3db3ff0f05b,0x3d8d13d970df13db,0x49f0df1243d13dbc,0x2f22f7e0fea0df12,0x0df3d101bc2152f0,0x1f821df1a3d43d97,0x90fc3f11c1f1f1c7,0xf2f0f0f77f1c1f1c,0xa60fa4a60f4cbf0f,0xfca0dfea0df0e9f4,0x141cd1fd5f1d5fc3,0x60f104bc4052fb2f,0xb194f5b174f5b131,0x3f14733f8d160f15,0x075b033d32033f13,0xc60f1cbc4750f747,0x160f1401c60f94f1,0x51d2f5b102b4052f,0xf04e3f02b0f3f85b,0x750f704749f73ca4,33758606607]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 276 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[J7,Jl,Jh,Je,Jb,Ja,Jc],[J7,Jh,Jr,Jb,Ja,Jc,Jf],[J7,Jh,Jg,Jb,Ja,Jc,Jf],[J7,Jh,Je,Jb,Ji,Ja,Jc],[J7,Jh,Je,Jb,Ji,Ja,Jc,Jf],[J7,Je,Jb,Ja,Kj,Jc,Jf],[J7,Je,Jb,Ja,Jc,Vl,Jf],[Kl,Jr,Jb,Jd,Ja,Jc,Jf],[Kl,Jg,Jb,Jd,Ja,Jc,Jf],[Kl,Je,Jb,Jd,Ja,Jc,Jt,Jf],[JF,Jh,Jg,Jb,Ja,Jc,Jf],[JF,Jh,Je,Jb,Ja,Jc,Jf],[JF,Jk,Jg,Jb,Jd,Ja,Jc],[JF,Jk,Jg,Jb,Jd,Ja,Jc,Jf],[JF,Jk,Je,Jb,Jd,Ja,Jc],[JF,Jj,Jg,Jd,Ja,Jc,Jf],[JF,Jj,Je,Jd,Ja,Jc,Jf],[JF,Jn,Jb,Jd,Ja,Jc,Jf],[JF,Jq,Jb,Jd,Ja,Jc,Jf],[JF,Jg,Jb,Jd,Ja,Jc,Jv],[Ju,Jh,JN,Je,Jb,Ja,Jc,Jf],[Ju,Jh,Jg,Jb,Ja,Jc,Jf],[Ju,Jh,Jm,Jb,Ja,Jc,Jf],[Ju,Jh,Je,Jb,Ji,Ja,Jc,Jf],[Ju,Jh,Je,Jb,JA,Ja,Jc,Jf],[Ju,Jh,Je,Jb,Ja,Qx,Jc,Jf],[Ju,Jk,Jg,Jb,Jd,Ja,Jc],[Ju,Jk,Jg,Jb,Jd,Ja,Jc,Jf],[Ju,Jk,Jm,Jb,Jd,Ja,Jc],[Ju,JP,Je,Jb,Ja,Jc,Jf],[Ju,Jp,Je,Jb,Ja,Jc,Jf],[Ju,JN,Jj,Je,Jd,Ja,Jc,Jf],[Ju,Jj,Jg,Jd,Ja,Jc,Jf],[Ju,Jj,Jm,Jd,Ja,Jc,Jf],[Ju,Jj,Je,Jd,Ji,Ja,Jc,Jf],[Ju,Jj,Je,Jd,JA,Ja,Jc,Jf],[Ju,Jj,Je,Jd,Ja,Qx,Jc,Jf],[Ju,Jn,Jb,Jd,Ja,Jc,Jf],[Ju,Jq,Jb,Jd,Ja,Jc,Jf],[Ju,Jg,Jb,Jd,Ja,Jc,Jv],[Ju,Jm,Jb,Jd,Ja,Jc,Ka,Jf],[Ju,Je,Jb,Jd,Ja,Jc,Jt,Jf],[Ju,Je,Jb,Jd,Ja,Jc,J9,Jf],[Jl,Ko,Jh,Je,Jb,Ja,Jc,Jf],[Jl,KI,Jk,Je,Jb,Jd,Ja,Jc],[Jl,JY,Jh,Je,Jb,Ja,Jc],[Jl,JY,Jh,Je,Jb,Ja,Jc,Jf],[Jl,0x0000f0f0000000f0,Jh,Je,Jb,Ja,Jc,Jf],[Jl,Jh,JN,Je,Jb,Jc,Jf],[Jl,Jh,Jr,Jb,Ja,Jc,Jf],[Jl,Jh,Jg,Je,Jb,Ja,Jc,Jf],[Jl,Jh,Jg,Jb,Ja,Jc,Jf],[Jl,Jh,Jm,Je,Jb,Ja,Jc,Jf],[Jl,Jh,J0,Je,Jb,Ja,Jc,Jf],[Jl,Jh,Je,Jb,Ji,Ja,Jc,Jf],[Jl,Jh,Je,Jb,Ji,Jc,Jf],[Jl,JS,Jk,Je,Jb,Jd,Ja,Jc],[Jl,JE,Jr,Jb,Jd,Jc,Jf],[Jl,Jk,Jr,Jb,Jd,Ja,Jc],[Jl,Jk,Jr,Jb,Jd,Ja,Jc,Jf],[Jl,Jk,Jg,Je,Jb,Jd,Ja,Jc],[Jl,Jk,Jg,Jb,Jd,Ja,Jc],[Jl,Jk,Jg,Jb,Jd,Ja,Jc,Jf],[Jl,Jk,Jm,Je,Jb,Jd,Ja,Jc],[Jl,Jk,J0,Je,Jb,Jd,Ja,Jc],[Jl,Jk,Je,Jb,Jd,Ji,Ja,Jc],[Jl,Jk,Je,Jb,Jd,Ji,Jc],[Jl,Jp,Je,Jb,Ji,Jc,Jf],[Jl,Jp,Je,Jb,Ja,Jc,Jf],[Jl,JN,Jj,Je,Jd,Jc,Jf],[Jl,Jj,Jr,Jd,Ja,Jc,Jf],[Jl,Jj,Jg,Je,Jd,Ja,Jc,Jf],[Jl,Jj,Jg,Jd,Ja,Jc,Jf],[Jl,Jj,Jm,Je,Jd,Ja,Jc,Jf],[Jl,Jj,J0,Je,Jd,Ja,Jc,Jf],[Jl,Jj,Je,Jd,Ji,Ja,Jc,Jf],[Jl,Jj,Je,Jd,Ji,Jc,Jf],[Jl,JV,Je,Jd,Ja,Jc,Jf],[Jl,Jr,Jb,Jd,Ji,Jc,Jf],[Jl,Jr,Jb,Jd,Ja,Jc,JQ,Jf],[Jl,Jr,Jb,Jd,Ja,Jc,Jv],[Jl,Jr,K7,Jd,Ja,Jc,Jf],[Jl,Jq,Jg,Jb,Jd,Ja,Jc],[Jl,Jq,Je,Jb,Jd,Ja,Jc],[Jl,Jg,Jb,Jd,Ji,Jc,Jf],[Jl,Jg,Jb,Jd,Ja,Jc,JQ,Jf],[Jl,Jg,Jb,Jd,Ja,Jc,JM,Jf],[Jl,Jg,Jb,Jd,Ja,Jc,JB],[Jl,Jg,Jb,Jd,Ja,Jc,Jv],[Jl,Jg,K7,Jd,Ja,Jc,Jf],[Jl,Je,Jb,Jd,Ji,Jc,Jt,Jf],[Jl,Je,Jb,Jd,Ja,Jc,JM,Jf],[Jl,Je,Jb,Jd,Ja,Jc,Jt,Jf],[QC,Jh,Je,Jb,Ja,Jc],[QC,Jh,Je,Jb,Ja,Jc,Jf],[Kw,Jg,Jb,Jd,Ja,Jc,JM,Jf],[Kw,Jg,Jb,Jd,Ja,Jc,Jf],[Kw,Je,Jb,Jd,Ja,Jc,JM,Jf],[730144484010,Je,Jb,Jd,Ja,Jc,Jt,Jf],[JH,Jh,Je,Jb,Ji,Ja,Jc,Jf],[JH,Jp,Je,Jb,Ji,Ja,Jc,Jf],[JH,Je,Jb,Ji,Ja,Jc,Jt,Jf],[JH,Je,Jb,Ji,Ja,Jc,Jf],[JH,Je,Jb,Ja,Jc,Jt,Jf],[JH,Je,Jb,Ja,Jc,Jf],[QE,Je,Jb,Ja,Jc,Vt,Jf],[QE,Je,Jb,Ja,Jc,Jf],[QF,Je,Jb,Jd,JW,Jc,Jf],[Qj,Jh,Jg,Jb,Ja,Jc,Jf],[0x000055000000ff00,Je,Jb,Jd,Ja,Jc,Jf],[KV,Jk,Jg,Jb,Jd,Ja,Jc,Jf],[KV,Jg,Jb,Jd,Ja,Jc,Jf],[KV,Je,Jb,Jd,Ja,Jc,Jf],[KW,Jh,Jg,Jb,Ja,Jc,Jf],[Ko,Jh,Jg,Jb,Ja,Jc,Jf],[Ko,Jh,Jm,Jb,Ja,Jc,Jf],[Ko,Jh,Je,Jb,Ji,Ja,Jc,Jf],[QG,Jk,Jg,Jb,Jd,Ja,Jc,Jf],[KX,Jq,Jb,Jd,Ja,Jc,Jf],[0x0000aa00ff00ff00,Je,Jb,Jd,Ja,Jc,Jf],[KI,Jk,Jg,Jb,Jd,Ja,Jc,Jf],[KI,Je,Jb,Jd,Ja,KP,Jc,Jf],[0x0000aaaa000000aa,Je,Jb,Jd,Ja,Jc,JQ,Jf],[JX,Jp,Je,Jb,Ja,Jc,Jf],[JX,Jn,Jb,Jd,Ja,Jc,Jf],[JX,Jq,Jb,Jd,Ja,Jc,Jf],[JX,Je,Jb,Kt,Ja,Jc,Jf],[JX,Je,Jb,Jd,Ja,Jt,Jf],[0x0000f00000000000,Jh,Je,Jb,Ji,Ja,Jc,Jf],[JY,Jh,Jr,Jb,Ja,Jc,Jf],[JY,Jh,Jg,Jb,Ja,Jc,Jf],[JY,Jh,Je,Jb,Ji,Ja,Jc],[JY,Jh,Je,Jb,Ji,Ja,Jc,Jf],[JY,Q1,Je,Jb,Ja,Jc,Jf],[JY,Je,Jb,Kn,Ja,Jc,Jf],[JY,Je,Jb,Ja,Jc,Jf,Vx],[0x0000f0f00000f000,Je,Jb,Ja,Jc,Jf],[Jh,J4,Je,Jb,Ji,Ja,Jc,Jf],[Jh,J4,Je,Jb,Ja,Jc,Jf],[Jh,JN,Jm,Je,Jb,Ja,Jc,Jf],[Jh,0x00fff0ff00000000,Je,Jb,Ja,Jc,Jf],[Jh,Jr,Jb,Ji,Ja,Jc,Jf],[Jh,Jn,Jm,Je,Jb,Ja,Jc,Jf],[Jh,Jn,Je,Jb,Ja,Jc,Jf],[Jh,0x5555f5f500000000,Je,Jb,Ja,Jc,Jf],[Jh,Jq,Jg,Je,Jb,Ja,Jc,Jf],[Jh,Jq,Jg,Jb,Ja,Jc,Jf],[Jh,Jq,Je,Jb,Ja,Jc,Jf],[Jh,Jx,Jg,Jb,Ja,Jc,Jf],[Jh,Jx,Je,Jb,Ji,Ja,Jc,Jf],[Jh,Jx,Je,Jb,Ja,Jc,Jf],[Jh,Jg,Jm,Jb,Ja,Jc,Jf],[Jh,Jg,Je,Jb,Ji,Ja,Jc,Jf],[Jh,Jg,Je,Jb,Ja,Jc,Jf,JB],[Jh,Jg,Jb,Kn,Jc,Jf],[Jh,Jg,Jb,Ji,Ja,Jc,Jf],[Jh,Jg,Jb,Ja,Jc,Jf,JB],[Jh,Jg,Jb,Kj,Jc,Jf],[Jh,J6,Je,Jb,Ja,Jc,Jf],[Jh,J6,Jb,Ja,Jc,Jf],[Jh,0xaa00aaa0aa00aaa0,Jb,Ja,Jc,Jf],[Jh,0xaaaa0a0aaaaaaaaa,Je,Jb,Ja,Jc,Jf],[Jh,K6,Je,Jb,Ja,Jc,Jf],[Jh,K6,Jb,Ja,Jc,Jf],[Jh,Jm,Je,Jb,Ji,Ja,Jc,Jf],[Jh,Jm,Je,Jb,Ja,Qf,Jc,Jf],[Jh,Jm,Je,Jb,Ja,Jc,Jf,JR],[Jh,Q3,Jb,Ja,Jc,Jf],[Jh,J0,Je,Jb,Ja,Jc,Jf],[Jh,Kg,Je,Jb,Ja,Jc,Jf],[Jh,Kg,Jb,Ja,Jc,Jf],[Jh,0xaaaaaaaaaaaa0a0a,Je,Jb,Ja,Jc,Jf],[Jh,Je,Jb,Qv,Ja,Jc,Jf],[Jh,Je,Jb,Ji,Jc,Jf,JR],[Jh,Je,Jb,JA,Ja,Jc,Jf],[Jh,Je,Jb,Vg,Ja,Jc,Jf],[Jh,Je,Jb,Ja,Qe,Jc],[Jh,Je,Jb,Ja,Qe,Jc,Jf],[Jh,Je,Jb,Ja,KQ,Jc,Jf],[Jh,Je,Jb,Ja,Jc,0xffffff0f00000000,Jf],[Jh,Je,Jb,Ja,Jc,Jf,0xffffffff000000f0],[Jh,Je,Jb,Ja,Jc,Jf,Qi],[Jh,Je,Jb,Ja,Jc,Jf,JB],[Jh,Je,Jb,Ja,Jc,Jf,0xffffffffaaaa0a0a],[Jh,Je,Jb,Ja,Jc,Jf,0xffffffffff000f00],[JS,Jk,Jg,Jb,Jd,Ja,Jc,Jf],[JS,Jp,Je,Jb,Ja,Jc,Jf],[JS,Jr,Jb,Jd,Ja,Jc,Jf],[JS,Jg,Jb,Jd,Ja,Jc,Jf],[JS,Je,Jb,Kc,Ja,Jc,Jf],[JS,Je,Jb,Jd,JW,Jc,Jf],[JS,Je,Jb,Jd,Ja,Jc,JQ,Jf],[JS,Je,Jb,Jd,Ja,Jt,Jf],[JS,Je,Jb,Jd,KP,Jc,Jf],[0x0000ff0000005500,Je,Jb,Jd,Ja,Jc,Jf],[JE,Jp,Je,Jb,Ja,Jc,Jf],[JE,Jn,Je,Jb,Jd,Jc,Jf],[JE,Jg,Jb,Jd,Ja,JM,Jf],[JE,Je,Jb,Kc,Ja,Jc,Jf],[JE,Je,Jb,Jd,Ja,JQ,Jf],[JE,Je,Jb,Jd,Ja,JM,Jf],[JE,Je,Jb,Jd,Ja,Jt,Jf],[0x0000ff5500000000,Je,Jb,Jd,Ja,Jc,Jf],[Jk,J4,Je,Jb,Jd,Ja,Jc],[Jk,0x00aaaaaa00aa00aa,Je,Jb,Jd,Ja,Jc,Jf],[Jk,Jp,Je,Jb,Ji,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 276) (nx := stop_x_6) (decHints stop_P 1890 [0x5b05037f5b0742df,0x35b03270df5b300f,0x5f5a1df5b00b4040,0x5b05b0404d0f0433,0xb00c02b0505b047f,0xfd0f03242df5b355,0x42df080300f34f85,0x8b0101c0f78b0154,0xf042df8b0101cc1c,0x96f453f04144f092,0xa2f42d745c46c1bf,0x2d6c480d553f046c,0xb6f9bffb0fb5cfb8,0x0b5c6c4d153f6ca0,0x253f0fb81fb8d6c2,0xb602df6c7b84dfb8,0x6cbcfacf7b021df7,0x86c83f7b1d6c5c7b,0xfc8021df7b0702df,0xdfecf1bcac81d7b8,0xb1fbc73fe70dfb12,0x2df11c09f63f1f1f,0x1a2f1c83ffc0df02,0xf95f101019f10a3f,0x70f4040d1fb16c53,0xdf4370f1bf96f404,0xf59f0470fa5f4f70,0x0f4320f8c1f458a6,0xcfb349c43435a6f2,0x0df70fa0b6f9bf26,0x128d70f2370f316b,0xd1df48b2f28fb253,0xdf143c2121760df5,0x21be0df42164f760,0x21c2fbe0df143c21,0xdf7bb9f7b70f7bfc,0x0fbcfacf7b07bf01,0xf870f41f7b370f37,0x1f812f7be8f8df0d,0x7b37b0e8fc2f37b1,0xf1bcac37b9c864f3,0xc12fef0dfc12dfec,0x21c8cb2f122fc1fb,0x21a5f1c41f611df1,0xdfb5f170f319f101,0x22f2101bb170f6b0,0x0df310120259f86b,0xc02c32df12400fae,0x030434043400f319,0x0506b803b46f5b78,0xf58030405b542f5b,0xf9537f5805b04042,0x8b02d0090df505e7,0xd61f02d02d02d61f,0x7c402dc5f5304342,0x77f71f2d0e0f8b04,0xdfec533b591fe0f0,0x61fe0f51f02b0380,0x2f932fe3f859f2b5,0x102d2f74f0808084,0x28b04d018b201310,0xb0304d10208b04d0,0xf8b0fb04da0fb128,0x8b00b04d108b0ad1,0x0dfec56b33b51d1f,0xd2f90f02d1f8b038,0x0df32f79528280c5,0x10a0dfdc72184f0a,0x0dfe2f51f706e1df,0x08c8f0890f1b3f0a,0xd802dfd5f0190df8,0xf01d01d8b1d52f01,0xf87b37b1da02df52,0xd7bb02df97f01dc3,0x0e9fd3f1df2f07ba,0xd02df8a1f3ccff2f,0x3f52ff2f0dcf83ec,0xdf884f8a0df82b8b,0xfd02dff0f80808a0,0xdfd5f97fdcf8070d,0x2f801df131808070,0xb021003f61fe2f75,0x8b10101010108b18,0xc010bc8b10bc08b1,0xdf1af80df7a1a10b,0xf7a1a177f7e9f4c0,0x5f7c3f4c0df1f80d,0xf2fc11df1cc1cccc,0x108b18b0d1f1e0f7,0x990dfdba53f80fa0,0xd3f421df101a08ba,0xb101087f94f171f7,0xc010cc1c8b101c08,0x132f0c59fd90df01,0xb990dfdb353f0630,0xdf03f042df8b0a08,0x300f9d2f151f0d90,0x6c53fadb030300f0,0xca4f16c11c6c16ca,0xdd122b0a6c53f266,0x702b048d10f8d0df,0x0102bdc5b042bdc0,0xf13fdcfa0df705b7,0x472f45b702bdc0a7,0x1f32f2bc4fe5f72f,0xfc7f2bdc32f23f05,0xf3f2b2af3af0642d,0xc2bfa0df72f472f4,0x9b01af13f44f0afd,0x4f72f0b7f42b9b2b,0xf5b2b72f472f42bd,0x2b9b02b92b292b51,0xdf802b92b22b92b9,0x47c430b405b80f32,0x07a1df8a1df5bd9f,0x701f0104af404f5f,0x4fadb10b80fcb1cb,0x1a40475f0a75fabe,0x00c75fab0aabadba,0x5f430b405baaba21,0x048af02bf9a1df44,0x0df300b40307af43,0x3aaf4340343434f7,0xf43434343f70df34,0x345b0734342b039a,0xabf8bfab1df00bab,0xdf1db80f1681dfab,0x301ab10101ca19c0,0xcd836b8bf0b03231,0xc8d878034317808d,0x1012b412b12bdc4e,0x4cb31cb6b63c012b,0x00f6b711df1cb1cb,0x127f01a08b03cab1,0xb1dd1dd1dd71b7d0,0x1df02bdcf3f3c7d1,0xdf5b300f5b0e6fda,0xb00b404035b03980,0xd7f05b069f1a1df5,0x05b05b07f5b95b04,0xb0405da1df02b42f,0x2df5b050340442f5,0x9b09b0305d7f0324,0x405981df04442df0,0x40d4340cf0521df5,0x4020f10f0d510f47,0x56f940d010f0d40d,0x0d00dd4fc4f00d03,0x4c1f300f561f61f0,0xf7401fcb2d9af040,0xd91fcb401fcb2db1,0xcbc1f2dcbeafdaf2,0x0f4305040356ff7f,0x75fab4af7af04042,0x86fa0f891dfa91df,0xab20f4ab7c03099f,0x477f66faba2f86f4,0x0c75fab20faaf040,0xb20f91fab076f20f,0xba5f20fab20fab4a,0xb4706f404c5f08fa,0xb0dab4dbeafdaf4d,0x2df16f0dbf91df4d,0x9b40408ff7f0d462,0x0d4ab4db2d4db474,0x4cd34048d4db40d4,0x3cdeafdaf404cd45,0xd43408f3bf2d40cd,0xf5f303491fab4040,0x0891df0bf407cd7f,0xf18f0d47c4b7fe5f,0xdf99f5ce0fe0f066,0x004fbaf41c0bfaa1,0xf91df491f632df04,0x71f18f5c86fab86f,0xfd0f08af45c9307c,0x0a91dfaa1df4491d,0xf4020f420f40ab0d,0xf9439b393076f420,0x91df54034343591d,0x1dfba1df40343407,0xcb43f7f020f43069,0x3981df07c42d3434,0x491f2dec2d4ec540,0xf5402d91f0ec542d,0x3534343091f54091,0x5b4035343091df94,0xfda1df041a1df043,0x0b0df9c5e7fcaf23,0x0d50b4f9b142df04,0xc59ca6f1bf96ffaf,0x405b02b5b9c500d9,0xf035055a1df0435b,0x334f85f85f039334,0x43409b09b09b00d0,0xb54585c02d035403,0x1f050591f5c05059,0x3050508991f3bf89,0x88f7bf00b0305050,0x12b02b12bdc1018b,0x1dd212df708b012b,0x01ccc22df708b010,0x81022b12b102bdc1,0x042dfd32df0859f7,0x0c7d1b12b11b102b,0x0df0102f32df013f,0xdc79c19c19b1010b,0x0101cb761cb0102b,0x72bdc1a01a01cb17,0x1a01014b8b14b010,0x078b021b0af08b1b,0x110f2fb9cfb21202,0x012022b0c08dec87,0x000090f22b28f22b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Jk,Jp,Je,Jb,Ja,Jc,Jf],[Jk,Jr,Jb,Jd,JW,Ja,Jc,Jf],[Jk,Jr,Jb,Jd,Ji,Ja,Jc],[Jk,Jr,Jb,Jd,Ja,Jf,Jv],[Jk,Jn,Jm,Je,Jb,Jd,Ja,Jc],[Jk,Jn,Je,Jb,Jd,Ja,Jc],[Jk,Jn,Je,Jb,Jd,Ja,Jc,Jf],[Jk,Jq,Jg,Jb,Jd,Ja,Jc,Jf],[Jk,QY,Jg,Jb,Jd,Ja,Jc,Jf],[Jk,Jx,Jg,Jb,Jd,Ja,Jc],[Jk,Jx,Jg,Jb,Jd,Ja,Jc,Jf],[Jk,Jx,Je,Jb,Jd,Ja,Jc],[Jk,Jg,KA,Jb,Jd,Ja,Jc,Jf],[Jk,Jg,KL,Jb,Jd,Ja,Jc,Jf],[Jk,Jg,Jm,Jb,Jd,Ja,Jc],[Jk,Jg,Jm,Jb,Jd,Ja,Jc,Jf],[Jk,Jg,Je,Jb,Jd,Ji,Ja,Jc],[Jk,Jg,Jb,Jd,JW,Ja,Jc,Jf],[Jk,Jg,Jb,Jd,Ji,Ja,Jc],[Jk,Jg,Jb,Jd,Ji,Ja,Jc,Jf],[Jk,Jg,Jb,Jd,Ja,Jc,Jf,JB],[Jk,Jg,Jb,Jd,Ja,Jf,Jv],[Jk,J6,Jb,Jd,Ja,Jc,Jf],[Jk,QZ,Je,Jb,Jd,Ja,Jc,Jf],[Jk,QZ,Jb,Jd,Ja,Jc,Jf],[Jk,KL,Jm,Jb,Jd,Ja,Jc],[Jk,0xaaaaaa00aaaaaaaa,Jb,Jd,Ja,Jc,Jf],[Jk,Jm,Je,Jb,Jd,JW,Ja,Jc],[Jk,Jm,Je,Jb,Jd,Ja,KP,Jc],[Jk,Jm,Je,Jb,Jd,Ja,Qf,Jc],[Jk,Jm,Je,Jb,Jd,Ja,Jc,JR],[Jk,Jm,Je,Jb,Jd,Ja,KS],[Jk,Jm,Je,Jb,Jd,Ja,Jv],[Jk,J0,Je,Jb,Jd,Ja,Jc],[Jk,J0,Je,Jb,Jd,Ja,Jc,Jf],[Jk,Kg,Je,Jb,Jd,Ja,Jc,Jf],[Jk,Kg,Jb,Jd,Ja,Jc,Jf],[Jk,Je,Jb,Va,Ja,Jc,Jf],[Jk,Je,Jb,Kc,Ja,Jc,Jf],[Jk,Je,Jb,Kt,Ja,Jc,Jf],[Jk,Je,Jb,Jd,JW,Ji,Ja,Jc],[Jk,Je,Jb,Jd,JW,Ji,Jc],[Jk,Je,Jb,Jd,Qw,Ja,Jc,Jf],[Jk,Je,Jb,Jd,Ji,Ja,Jt],[Jk,Je,Jb,Jd,Ji,Ja,Jv],[Jk,Je,Jb,Jd,Ji,KP,Jc],[Jk,Je,Jb,Jd,JA,Ja,Jc],[Jk,Je,Jb,Jd,Ja,KQ,Jc],[Jk,Je,Jb,Jd,Ja,Jc,Qi],[Jk,Je,Jb,Jd,Ja,Vk,Jf],[Jk,Je,Jb,Jd,Ja,KS,Jf],[Jk,Je,Jb,Jd,Ja,Jt,Jf],[0x0000ffff000000aa,Je,Jb,Jd,Ja,Jc,Jf],[J8,Jg,Je,Jb,Jd,Ja,Jc,Jf],[J8,Jg,Jb,Jd,Ja,Jc,Jf],[J8,Jg,Jb,Jd,Ja,Jc,Jf,JB],[J8,Je,Jb,Jd,Ja,Jc,Jf],[QH,Jm,Je,Jb,Jd,Ja,Jc,Jf],[Kp,Je,Jb,Jd,Kd,Jc,Jf],[J4,Jp,Je,Jb,Ja,Jc,Jf],[J4,Jj,Je,Jd,Ji,Ja,Jc,Jf],[J4,Jj,Je,Jd,Ja,Jc,Jf],[J4,Je,Jb,Jd,Ja,Jc,Jt,Jf],[J4,Je,Jb,Jd,Ja,Jc,Jv],[0x00aaffff00aa00aa,Je,Jb,Jd,Ja,Jc,Jf],[Kq,Je,Jb,Kd,Ja,Jc,Jf],[Kq,Je,Jb,Ja,Jc,Jf],[Kq,Je,Jb,Ja,Jc,Jf,Jv],[JP,Je,Jb,JA,Ja,Jc,Jf],[JP,Je,Jb,Ja,Jc,Jf],[Jp,Jj,Je,Ji,Ja,Jc,Jf],[Jp,Jj,Je,Ja,Jc,Jf],[Jp,Jr,Jb,Ji,Ja,Jc,Jf],[Jp,Jr,Jb,Ja,Jc,Jf],[Jp,Jx,Je,Jb,Ja,Jc,Jf],[Jp,Jg,Je,Jb,Ja,Jc,Jf],[Jp,Jg,Jb,Ji,Ja,Jc,Jf],[Jp,Jg,Jb,Ja,Jc,Jf],[Jp,Q0,Je,Jb,Ja,Jc,Jf],[Jp,Jm,Je,Jb,Ja,Jc,Jf],[Jp,Je,Jb,Ji,Ja,Jc,Jt,Jf],[Jp,Je,Jb,Ji,Ja,Jc,Jv],[Jp,Je,Jb,Ji,Jc,Jf,JR],[Jp,Je,Jb,Ja,Jc,Ku,Jf],[Jp,Je,Jb,Ja,Jc,Jt,Jf],[Jp,Je,Jb,Ja,Jc,Jf,Jv],[Ql,Je,Jb,Ja,Jc,Jf],[JN,Jj,Jm,Je,Jd,Ja,Jc,Jf],[JN,Jn,Je,Jb,Jd,Jc,Jf],[JN,Je,Jb,Jd,JW,Jc,Jf],[QK,Jg,Jb,Jd,Jc,Jf,Jv],[JT,Je,Jb,Jd,Ji,Jc,Jf],[JT,Je,Jb,Jd,Jc,Jf],[0x00ffaaff00000000,Je,Jb,Jd,Ja,Jc,Jf],[Jj,Jr,Jd,Ji,Ja,Jc,Jf],[Jj,Jn,Jm,Je,Jd,Ja,Jc,Jf],[Jj,Jn,Je,Jd,Ja,Jc,Jf],[Jj,Jq,Jg,Je,Jd,Ja,Jc,Jf],[Jj,Jq,Jg,Jd,Ja,Jc,Jf],[Jj,Jq,Je,Jd,Ja,Jc,Jf],[Jj,Jx,Jg,Jd,Ja,Jc,Jf],[Jj,Jx,Je,Jd,Ji,Ja,Jc,Jf],[Jj,Jx,Je,Jd,Ja,Jc,Jf],[Jj,Jg,Jm,Jd,Ja,Jc,Jf],[Jj,Jg,Je,Jd,Ji,Ja,Jc,Jf],[Jj,Jg,Je,Jd,Ja,Jc,Jf,JB],[Jj,Jg,Jd,Ji,Ja,Jc,Jf],[Jj,Jg,Jd,Ja,Jc,Jf,JB],[Jj,J6,Je,Jd,Ja,Jc,Jf],[Jj,J6,Jd,Ja,Jc,Jf],[Jj,Jm,Je,Jd,Ji,Ja,Jc,Jf],[Jj,Jm,Je,Jd,Ja,Qf,Jc,Jf],[Jj,Jm,Je,Jd,Ja,Jc,Jf,JR],[Jj,J0,Je,Jd,Ja,Jc,Jf],[Jj,Kg,Je,Jd,Ja,Jc,Jf],[Jj,Kg,Jd,Ja,Jc,Jf],[Jj,Je,Kt,Ja,Jc,Jf],[Jj,Je,Jd,Ji,Jc,Jf,JR],[Jj,Je,Jd,JA,Ja,Jc,Jf],[Jj,Je,Jd,Ja,KQ,Jc,Jf],[Jj,Je,Jd,Ja,Jc,Jf,Qi],[Jj,Je,Jd,Ja,Jc,Jf,JB],[JV,Je,Jd,Ja,Jc,Jf],[Km,Jg,Jb,Ja,Jc,Jf],[Km,Je,Jb,Ji,Ja,Jc,Jf],[Km,Je,Jb,Ja,Jc,Jf],[Jr,Jb,Jd,JW,Ja,Jc,Jf],[Jr,Jb,Jd,Ji,Ja,Jc,Jt,Jf],[Jr,Jb,Jd,Ji,Ja,Jc,Jv],[Jr,Jb,Jd,Kd,Ja,Jc,Jf],[Jr,Jb,Jd,Ja,Jc,JQ,Jf],[Jr,Jb,Jd,Ja,Jc,Jt,Jf],[0x550055005500ff00,Je,Jb,Jd,Ja,Jc,Jf],[Jn,Jg,Jb,Jd,Ja,Jc,Jf],[Jn,Jg,Jb,Jd,Jc,Jf],[Jn,Jm,Je,Jb,Jd,Jc,Ka,Jf],[Jn,Je,Jb,Jd,Ji,Jc,Jf],[Jn,Je,Jb,Jd,Ja,Jc,KG,Jf],[Jn,Je,Jb,Jd,Ja,Jc,Jv],[Jn,Je,Jb,Jd,Jc,Ka,Jf],[Jn,Je,Q8,Jd,Ja,Jc,Jf],[0x5500ff0055005500,Je,Jb,Jd,Ja,Jc,Jf],[0x55555500ffffff00,Je,Jb,Jd,Ja,Jc,Jf],[QU,KM,Jb,Jd,Ja,Jc,Jf],[QU,Je,Jb,Jd,Ja,Jc,Jf],[0x5555ff5500000000,Je,Jb,Jd,Ja,Jc,Jf],[Jq,Jg,Jb,Jd,Ji,Ja,Jc],[Jq,J6,Jb,Jd,Ja,Jc,Jf],[Jq,Je,Jb,Jd,Ji,Ja,Jc],[Jq,Jb,Jd,Ja,Jc,JM,Jf],[Jq,Jb,Jd,Ja,Jc,Jf,JB],[Ks,Jg,Jb,Jd,Ja,Jc,Jf],[Ks,Je,Jb,Jd,Ja,Jc,Jf],[Jx,Jg,Jb,Jd,Ja,Jc,Jv],[Jx,Je,Jb,Jd,Ja,Jc,Jt,Jf],[Jx,Je,Jb,Jd,Ja,Jc,Jv],[Jx,Jb,Jd,JA,Ja,Jc,Jf],[Jx,Jb,Jd,Ja,Jc,JM,Jf],[Jx,Jb,Jd,Ja,Jc,Jf,JB],[Jg,KA,Jb,Jd,Ja,Jc,Jf],[Jg,Jm,Jb,Jd,Ja,Jc,Jv],[Jg,Je,Jb,JL,Ja,Jc,Jf],[Jg,Je,Jb,Jd,Kd,Jc,Jf],[Jg,Je,Jb,Jd,Ja,Jc,JQ,Jf],[Jg,Je,Jb,Jd,Ja,Jc,KH,Jf],[Jg,Je,Jb,Jd,Ja,Jc,Jt,Jf],[Jg,Jb,JL,Ja,Jc,Jf],[Jg,Jb,JL,Ja,Jc,Jf,JB],[Jg,Jb,Jd,JW,Ja,Jc,Jf],[Jg,Jb,Jd,Qd,Ja,Jc,Jf],[Jg,Jb,Jd,Qd,Jc,Jf],[Jg,Jb,Jd,Ji,Ja,Jc,JM,Jf],[Jg,Jb,Jd,Ji,Ja,Jc,Jt,Jf],[Jg,Jb,Jd,Ji,Ja,Jc,JB],[Jg,Jb,Jd,Ji,Ja,Jc,Jv],[Jg,Jb,Jd,JA,Ja,Jc,Jf],[Jg,Jb,Jd,JA,Jc,Jf],[Jg,Jb,Jd,Kd,Ja,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 276) (nx := stop_x_6) (decHints stop_P 1882 [0x2b102bdc20c742df,0x8b02b190f2b4bf20,0x024d2028b2120201,0xb2b2f300f56b0102,0x01fcb5b1df4d0fb6,0xdf0201fcb4d63f12,0x0dfcb5bf38f4d780,0x0c01fcb14d01cb78,0x1a1a12b2f48f4d30,0xd6ce4f1adb182fab,0x80f7b1dffbdbfb28,0xf05bf38ffb0fb1db,0x0f522df1adb2621d,0xfabf48f1b1df0db8,0x024d20212db1fb6b,0xc1a681dfdb2621df,0x5f6b1df7b1df99f5,0xfb8fb28d70f326c3,0x11dffb1fb0dfcdbb,0xb8cd5bf38ffbcd31,0x02fba6b48f58dcdb,0x168f08b0a68f018b,0x18b78fd1f28f02fb,0x14f5c1d1f88f4bf0,0x10b6dfb058f6bf6c,0x1a101020208b0210,0xb0108b01afb8b01a,0x5b1dffb280c1280f,0x4d3801020208b028,0xd03fbcb03c1df3fb,0x6bfb6b3b2bbf3fb4,0xf5380dfec86b16b2,0x4dec4dfb4dfbcb80,0xb8b01a1a1838dec8,0x4a450fb0108b01af,0xc28083c1df0808b0,0x74f2b7bf2100c2bd,0x05bbf0108b01a101,0x1728280820268f01,0x8f208bf203a01fcb,0x120d2fa7f0c7d1b7,0xf9bf212020280210,0x0102020289c29cb6,0x21210128bfb01081,0x012e80df26b3b6b3,0xd2f1af0c7d1b288f,0x25c8fb0108b0c0f0,0xcafb79ffba043030,0x4f6c0dfa81df99f5,0xbffba79f6c5c1010,0xf5c187ffbf5ccbfd,0xdfebfcbf01cbaf14,0xb899f5c79ffb16c0,0xb198f879f5c80159,0x11f0df6b34300f16,0x21fd0df7018b17cc,0x321a8ffd0df14721,0xb10fa8f7e0dffc7b,0x011f10ffc87e0df7,0x3210ffc7bfc7b10f,0x24710fed0df2110f,0x706b10f110f6b16b,0x02b52bdc1df12b70,0x1cf72b9b67f9b52b,0xdf02b12b12bcc1df,0x101dc2b1180dffc1,0x0f2d1dfb4f70712b,0xd1df760df3d1df1b,0xdf9b2149f6d1df10,0x5d1df4d1dfb0f342,0x5b15b11d1df760df,0xf2b39f02b02b2121,0xb8fdd1dfa8f81f2c,0x4f1e1df02bb3f84f,0x6ffd1df81fd6f2b8,0xdf2b39fd6f2b39fd,0xd1df81f0ed1dfcd1,0xf02bc2f81f3cf2ba,0xf2b0dfc4f7012bb3,0x0f2102e1dfe2f1b8,0x97d4f5b312df75bb,0xd1df2b0dfb0f9b0f,0xe0df4734210e2f9a,0x16b07e1df3e1df11,0x1a9f47212cf1e0df,0x0b0f9a9f6b08e1df,0x5f70cd1dfa9f6b17,0x05e1df1dd1dfa9fe,0x2df75b728f1d70df,0xf1b0fa9f97b7f453,0x09ed1dfa9f104e1d,0x1df1dd0df1474bf1,0xd1dfdd0df170c09e,0xe1df1925f0df40cf,0x13cf5f0df16b16b3,0x1201dce90df2b702,0xf123f0c01dc102b0,0x78d1df11e1dfcd0d,0xc2b7dc2b70c9b72b,0x5e1dfe6f642df2b0,0x2be90df21212e1df,0x07f2b007f20101dc,0xf3022b1dc2b107f4,0x7bfc031be1dfae1d,0xf1bc2c1261ce1df0,0x1256fbcce1df8f0d,0xa0df10108b1cc180,0xaf8d1df0c5de1df6,0xd1df56a0df184cfc,0x056a0df671df6b07,0x3e7f5c8f6a0df212,0xc0fc8bfc1313130c,0x52f52fad1dfb8f0f,0xcb7b12f3803222df,0xf1d73f322df412df,0x0df1da1fcb7b880d,0x2f1dcb6cfc6f1d88,0xce1dfd8fcb880df1,0xc8cfab7b11f7b308,0xdf7babad03570df5,0x83f8cf7bab11f570,0x1df11fe9f6f1dfab,0xab11fa1f570df07f,0xf11fab11f570df7b,0xb07bdbc3f7cfab41,0xc6f7b0f1df390df7,0xfc390dfab7bdb6cf,0xffc5cf0db9cf7bdb,0xb2cf390df7b7cfd8,0x7b2f1dfd6f7b07bd,0xbfc390dfab7bdb1d,0xdf7b07bcddb7bfc7,0x8b0df7b87bcd38b0,0xcd3cd6cfc6f7b07b,0xb37b7cf502df1d7b,0xa1fab7bcd1df0fc7,0xd7b0cf1df29f037b,0x06f1dfff1dffc7ba,0xf2ff2fed1dfdd1df,0xfab8cf9cf7ba1f5c,0xdfef1df290df5c8c,0x030add3fff1dfdf1,0xb11f7b0abfc07b5c,0xf1df7b11f7b011f7,0xf37b3d8f011f7b07,0x2df37b1d7bcb7b3c,0xec1d7bd6f07bec20,0x87b1d7b1d7ba1f1d,0x0a1f87b01da1f0ec,0x0df8202df0a1f87b,0xc8fde1df1e1df077,0xbcfacfaf1dffc9c8,0x1df0d1dfde0dfe8f,0xc09c80fc9c7b9c1d,0x1f0808a1f5c01d0f,0xdf290dff8f8d6f8a,0xdff0f811fa1f8502,0x8e02df4b070df902,0x0b02dfa02df070df,0x0f8ccf4b802dff0f,0x08dcf4b070df4b0f,0x4706f4732df75b68,0xf1dfe21df6b0f8d1,0xb1df150f15b15b10,0xfcb0df16f7b0f2c1,0xf9b2150f112df15c,0xb0dfb0fe21df542d,0x21215b15b12f1dfc,0x2e1df01b0df10201,0xc01018b20103fc4f,0xbc0cc1df101cc10b,0xd8b108bc0f0c0f10,0xf2af08b1b0dfdd0d,0xb701f01010203fd4,0x90df01accb176bcc,0xd12df12c3332df75,0xd12cdaf7c6f590df,0x712df590df638f13,0xf590dfbc3d512df7,0xf590dfe12df68c0d,0xf4f13deaf8c0df6c,0x210122f3b05bf48f,0xf3e1df7d8fbf0df1,0x1fcbc0f21912dff7,0x1cb01f71512df010,0xccb1f4f6b10101cb,0x1fcb2cf1f1cb1cbb,0xdf62c1cb2c812df0,0x2cb14cb01f22f990,0x12df71cb701fec01,0xdf0101cb1cb7cb17,0xc12629c49b1010b0,0xcb2c3cb2ccb2c6b9,0xb1a1ab104ab1cb6b,0x1ab1a1ab10cab01a,0x0c0df1a7a161a010,0xc811dfa66f76f1df,0xf1df811df1a121a0,0x0df172131a76f0c7,0xf6010a008f77cf0c,0x4f1aabadc0dfab75,0xcf86f1c8cf921dfa,0xab1013104abcbf1f,0xb104ab01ab95f1a1,0x0f4f101abb5f1a1a,0x180fdb1db1721df1,0x912df112dfe6f1db,0x24780f0e0df12131,0x10180fdb16b10101,0xdf7af1df722dfecf,0xf6021a22dffaf2d1,0xdba6c60e12dfd12d,0xdf09f1a1adb1480f,0x2dff91df1c9cf822,0x2dfa5cadbf6bf192,0x5ca0a422df4a5c52,0x6bcd1211df1a5cfb,0x1bb1cdfb0df3f4f1,0x5b414f6b81a1414f,0xcf1df14f6b1a127f,0xc3701cc1374b22df,0x31c0f3131cc1cc1c,0x131401db2a180f31,0xf740e80df3131dd3,0x922df1a1a127f414,0xf1c5bdf1df14ffcf,0xf1a1a11c04f4832d,0xcf58f160f94ff22d,0x10baf1cef1df14ff,0x010107010ebf160f,0x8ba6361010ae1df3,0x0dfacc6ca14e1df0,0x8fcc1e5f5e1df0e8,0x8f7ff1df5c0df107,0xc0101fbfaf22df11,0xacf1c0df1010cc01,0xdf96f4d1df72c0df,0x69bf133f15d13432,0x1df2c0dfbcf1c0df,0x1233f132df11bf3d,0x1c01cf101b6f219f,16]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Jg,Jb,Jd,Kd,Jc,Jf],[Jg,Jb,Jd,Kd,Jc,Jf,Jv],[Jg,Jb,Jd,Ja,Jc,Qh,Jf],[Jg,Jb,Jd,Ja,Jc,KR,Jf],[Jg,Jb,Jd,Ja,Jc,JQ,Jf],[Jg,Jb,Jd,Ja,Jc,Vn,Jf],[Jg,Jb,Jd,Ja,Jc,Vo,Jf],[Jg,Jb,Jd,Ja,Jc,Vp,Jf],[Jg,Jb,Jd,Ja,Jc,KH,JM,Jf],[Jg,Jb,Jd,Ja,Jc,KH,Jf],[Jg,Jb,Jd,Ja,Jc,Kv,Jf],[Jg,Jb,Jd,Ja,Jc,KS,Jf],[Jg,Jb,Jd,Ja,Jc,Jt,Jf],[Jg,Jb,Jd,Ja,Jc,Jf,0xffffffff0000aa00],[Jg,Jb,Jd,Ja,Jc,Jf,Vw],[Jg,Jb,Jd,Ja,Jc,Jf,0xffffffffffffaa00],[0xaa00aa00aa00aaaa,Jb,Jd,Ja,Jc,Jf,Jv],[J6,Jb,Jd,Ja,Jc,Vq,Jf],[J6,Jb,Jd,Ja,Jc,Jf,Jv],[KA,Je,Jb,Jd,Ja,Jc,Jf],[Q2,Je,Jb,Jd,Ja,Jc,Jt,Jf],[KM,Jb,Jd,Ja,Jc,Jf,0xffffffffaaaaaa00],[Jm,Je,Jb,Kt,Ja,Jc,Jf],[Jm,Je,Jb,Jd,Ja,Jc,JQ,Jf],[Jm,Je,Jb,Jd,Ja,Jc,KG,Jf],[Jm,Je,Jb,Jd,Ja,Jc,Jt,Jf],[Jm,Jb,Jd,Qd,Ja,Jc,Jf],[Jm,Jb,Jd,JA,Ja,Jc,Jf],[Jm,Jb,Jd,Ja,Jc,KR,Jf],[Jm,Jb,Jd,Ja,Jc,JM,Jf],[0xaaaaaaaa0000aa00,Jb,Jd,Ja,Jc,Jf],[J0,Je,Jb,Jd,Ja,Jc,JQ,Jf],[J0,Je,Jb,Jd,Ja,Jc,Jv],[J0,Je,K7,Jd,Ja,Jc,Jf],[Kg,Jb,Jd,Ja,Jc,Vr,Jf],[Je,Jb,Kc,Ji,Ja,Jc,Jf],[Je,Jb,Kc,Ja,Jc,Jf],[Je,Jb,Vd,Ja,Jc,Jf],[Je,Jb,0xf0f0f0f00000f000,Ja,Jc,Jf],[Je,Jb,JL,Ja,Jc,Jf],[Je,Jb,Jd,0xff000000ff00aa00,Ja,Jc,Jf],[Je,Jb,Jd,JW,Ji,Jc,Jf],[Je,Jb,Jd,Qw,Ja,Jc,Jf],[Je,Jb,Jd,0xff00aa00ff000000,Ja,Jc,Jf],[Je,Jb,Jd,Ji,Ja,Jc,JQ,Jf],[Je,Jb,Jd,Ji,Ja,Jc,Kv,Jf],[Je,Jb,Jd,Ji,Ja,Jc,JM,Jf],[Je,Jb,Jd,Ji,Ja,Jc,JB],[Je,Jb,Jd,Ji,Jc,Jt,Jf,JR],[Je,Jb,Jd,0xff00ff000000aa00,Ja,Jc,Jf],[Je,Jb,Jd,JA,Ja,Jc,J9,Jf],[Je,Jb,Jd,JA,Ja,Jc,Jv],[Je,Jb,Jd,0xff00ff00ff005500,Ja,Jc,Jf],[Je,Jb,Jd,Ja,KQ,Jc,Jv],[Je,Jb,Jd,Ja,0xff55ff55ff550000,Jc,Jf],[Je,Jb,Jd,Ja,Jc,Qh,Jf],[Je,Jb,Jd,Ja,Jc,0xffff00aaffffaaaa,Jf],[Je,Jb,Jd,Ja,Jc,KG,Jf],[Je,Jb,Jd,Ja,Jc,Vo,Jf],[Je,Jb,Jd,Ja,Jc,Vp,Jf],[Je,Jb,Jd,Ja,Jc,KH,JM,Jf],[Je,Jb,Jd,Ja,Jc,KH,Jf],[Je,Jb,Jd,Ja,Jc,Kv,Jf],[Je,Jb,Jd,Ja,Jc,Vq,Jf],[Je,Jb,Jd,Ja,Jc,0xffffaaaaffff00aa,Jf],[Je,Jb,Jd,Ja,Jc,Vr,Jf],[Je,Jb,Jd,Ja,Jc,0xffffff0055555500,Jf],[Je,Jb,Jd,Ja,Jc,J9,Jf],[Je,Jb,Jd,Ja,Jc,0xffffff55ffff0000,Jf],[Je,Jb,Ji,Ja,KO,Jc,Jf],[Je,Jb,Ji,Ja,Jc,Ku,Jf],[Je,Jb,Ja,KO,Jc,Jf],[Je,Jb,Ja,Jc,Ku,Jf],[Je,Jb,Ja,Jc,0xffff0f0fff000f00,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 276) (nx := stop_x_6) (decHints stop_P 689 [0xc1cc31bb7cc742df,0xc1cccdc1dff11dfc,0xc1cce11dfcc1cc1c,0xdf6c0f1cc10cc1cc,0xf6c121df6c53f022,0x2636c5c10101121d,0x1010740470f6b0df,0x10108b31a1c0fbb0,0x5f1ab14014ab1313,0xa61ab10131014ab7,0xa1db2a126f080fdb,0xb36fd71dff21dfdb,0xfdba21df6ddadb1d,0x10106f5af490df80,0xdfb0df6baabfdb10,0x1a1dd6bbb6b06b4c,0xcb7f3af08be80df3,0xdf1c5c10188f010c,0x0e22df3615c10d22,0x0032df1c5c99f131,0x2010108b15c01bb1,0x9b8a080208b1208b,0x2df0a8a8afb5ca08,0xd80f9d0df1dd1201,0x1010b32df145c148,0xbc16b02c2f0df15c,0xb45202df2f0df16b,0x06b313b381a0bbf6,0x301912df013b31cb,0x66b2400f4f0df131,0xf18c31edbe1df370,0xd1df3ce8f001dfec,0xc12df21c32dfa6f5,0x12dfd12df6025158,0xd14cdfb0df36c60e,0x1ec8d8137010a1ac,0xc380df16bbc16bfb,0xc1ec171ec701fb1e,0xb72b02b6b08b6b0e,0xb212dfc22df72b12,0xf32b109b67f12b12,0x43f27f010535e22d,0x1a19b5f8f14f527f,0x1826c76c1e32df58,0xb7cb1601218100c8,0x09b707db1cb1cb2c,0xe1df02bdb1dbbcdb,0xdf02a0df01042df6,0x20dd16f77e1df490,0x18318e1df08b3620,0x3bf7502df5c0df12,0x07d0df98fae32df1,0xdf38533c014cf23f,0x60df21132dfdda22,0xb4f6d1dfba0df9c7,0x19c059c19c19f101,0x19c59c59b159c160,0xc38c0f60108b6b9c,0x3210f6b59c156c56,0xc0f332df210f710f,0xdb7404cb01f932df,0x75f1ab10cab13031,0x1df080fdb21014ab,0xb2f21dfdb2dba108,0xb2a0dfdd62dbcb29,0xb79b6af490df80fd,0x0df7208b2920ab2c,0x8b6b5a06bec7ec38,0x2402029c2025d6b0,0xfdd432df29c5d09b,0x9c0b0dfc32dfa32d,0x2126c79bf9fba0df,0xf00cf3622df108b1,0xb7dc7e3f02b02be3,0x2b0c00c2b0642df2,0xf532df72b03072b7,0xc2b0c3c73c2b312d,0x0038b0c2b9b0707d]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 458 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[43690,Je,Jb,Jd,Ja,Jc,Jf],[J7,Jh,Je,Jb,Ja,Jc,Jf],[Kl,JE,Je,Jb,Jd,Ja,Jc,Jf],[Kl,Je,Jb,Jd,Ja,Jc,Jf],[JF,Jg,Jb,Jd,Ja,Jc,Jf],[JF,Je,Jb,Jd,Ja,Jc,Jf],[Ju,Jh,Je,Jb,Ja,Jc,Jf],[Ju,JE,Je,Jb,Jd,Ja,Jc,Jf],[Ju,Jk,Je,Jb,Jd,Ja,Jc],[Ju,Jk,Je,Jb,Jd,Ja,Jc,Jf],[Ju,JN,Je,Jb,Jd,Ja,Jc,Jf],[Ju,Jj,Je,Jd,Ja,Jc,Jf],[Ju,Jg,Jb,Jd,Ja,Jc,Jf],[Ju,Jm,Jb,Jd,Ja,Jc,Jf],[Ju,Je,Jb,Jd,Ji,Ja,Jc,Jf],[Ju,Je,Jb,Jd,JA,Ja,Jc,Jf],[Ju,Je,Jb,Jd,Ja,Qx,Jc,Jf],[Ju,Je,Jb,Jd,Ja,Jc,KR,Jf],[Ju,Je,Jb,Jd,Ja,Jc,Ka,Jf],[Ju,Je,Jb,Jd,Ja,Jc,Jv],[Jl,JX,Je,Jb,Jd,Ja,Jc,Jf],[Jl,Jh,Je,Jb,Ja,Jc,Jf],[Jl,JE,Je,Jb,Jd,Ja,Jc,Jf],[Jl,Jk,Je,Jb,Jd,Ja,Jc],[Jl,Jk,Je,Jb,Jd,Ja,Jc,Jf],[Jl,JN,Je,Jb,Jd,Jc,Jf],[Jl,Jj,Je,Jd,Ja,Jc,Jf],[Jl,Jr,Jb,Jd,Ja,Jc,Jf],[Jl,Jg,Je,Jb,Jd,Ja,Jc,Jf],[Jl,Jg,Jb,Jd,Ja,Jc,Jf],[Jl,Jm,Je,Jb,Jd,Ja,Jc,Jf],[Jl,J0,Je,Jb,Jd,Ja,Jc,Jf],[Jl,Je,Jb,Jd,Ji,Ja,Jc,Jf],[Jl,Je,Jb,Jd,Ji,Jc,Jf],[Jl,Je,Jb,Jd,Ja,Jc,JQ,Jf],[Jl,Je,Jb,Jd,Ja,Jc,Jv],[Jl,Je,K7,Jd,Ja,Jc,Jf],[4294967040,Je,Jb,Jd,Ja,Jc,Jf],[1030792151280,Jh,Je,Jb,Ja,Jc,Jf],[QF,Jk,Je,Jb,Jd,Ja,Jc,Jf],[Ko,Jh,Je,Jb,Ja,Jc,Jf],[KX,JE,Je,Jb,Jd,Ja,Jc,Jf],[KX,Jg,Jb,Jd,Ja,Jc,Jf],[KX,Je,Jb,Jd,Ja,Jc,Jf],[KI,Jk,Je,Jb,Jd,Ja,Jc,Jf],[KI,Je,Jb,Jd,Ja,Jc,Jf],[JX,JN,Je,Jb,Jd,Ja,Jc,Jf],[JX,Jg,Jb,Jd,Ja,Jc,Jf],[JX,Jm,Jb,Jd,Ja,Jc,Jf],[JX,Je,Jb,Jd,Ji,Ja,Jc,Jf],[JX,Je,Jb,Jd,Ja,Jc,Jf,JR],[0x0000f0000000f000,Jh,Je,Jb,Ja,Jc,Jf],[JY,Jh,Je,Jb,Ja,Jc,Jf],[Jh,Kp,Je,Jb,Ja,Jc,Jf],[Jh,JN,Je,Jb,Ja,Jc,Jf],[Jh,Jr,Jb,Ja,Jc,Jf],[Jh,Jg,Je,Jb,Ja,Jc,Jf],[Jh,Jg,Jb,Ja,Jc,Jf],[Jh,Q1,Je,Jb,Ja,Jc,Jf],[Jh,Jm,Je,Jb,Ja,Jc,Jf],[Jh,Je,Jb,Kn,Ja,Jc,Jf],[Jh,Je,Jb,Ji,Ja,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 458) (nx := stop_x_7) (decHints stop_P 1515 [0xdf50524f3b6df2df,0xeb3ceb5bd65bb7e2,0xbed1df9b7c9b5eb5,0x2e1df9b99b4a0df3,0x3a2f9b5b1f9b0e1f,0xdf00f5434f3085f4,0x85bd0f544f92f4a0,0x1df4b11b78b011b1,0xb653507021f4b1af,0x3f708b4b51b521f4,0x65054b74b14b63f7,0x2df63c0dfbc0df6d,0x3f605b2df1b2df0b,0x5fbc0dfb2f6ac8d4,0x16c15d154f3c0df9,0x3b6f1f02f64f1c6c,0x50ae2df58c5bc0df,0x93f5c1fbc0df5ac6,0xc9b439ba3f5815d1,0x05032f93f5eb41f7,0x4feb7ceb1e1dfb5f,0x1f12f7c354534342,0x0251ebc2f522feb4,0xebedeb3cebd8f105,0xbb3eb1eb1eb3c24f,0x22df252a3f5eb61f,0x29a0df24febbbebf,0x9a0dfeb51fbb5828,0xfebbbeb205eb23eb,0x5861f42f215d1524,0x2159e0df28c15252,0x21359e0df65dbb21,0xb21c2f5e0f9e0df1,0xfc1f8660df90fade,0xfeb772df74f080d2,0x60df90f71fadeb29,0x0f8d1feb660dfeb6,0x7b0df011df696ebe,0x2df1b2df0b2df606,0x1df84f6bb8dbb06b,0x5d112f7b0df71f01,0x42fb3f1c70f170f1,0xfc2dfec2df5bb51f,0xf590f201dfbb87f6,0xe0df261f58e2f141,0xdf18c6212130f3cc,0xf22fc5f3c5d1fce0,0xcab0dfec2df21352,0xdf168c621255d503,0xfb5f77f3c574fab0,0x208c15ee0df213e9,0xfee0df230f65d621,0x2df21312132f3cd2,0xb24f26352525ebfc,0x1fe2fbbeb55d215e,0xd55d1eb5d5b05b03,0x65d15d35f2df5d25,0x3c5d4eb24fe2f62f,0xf5eb3b5212eb15d3,0xebbd5b3fbdeb6e2d,0x1353165bb5eb5eb5,0xb04b3c21f4b61ac6,0xc4b101ac173c21f4,0x3f59b97f09b54b13,0x3f21f4b2cff9f2d9,0xb02dc3f94b1b13ff,0x0d0fd3fd5f5021f4,0x4b94f2d0a4fe3f4b,0xf913ff3f4b2d5b4f,0xdf4b78b011b14b03,0x7f1057021f4b1af1,0x2dfb7f4da3f5070a,0x1bc7f23f521f4b22,0x37f21f4b84df2f4b,0x4f2af37f4b5800af,0xf2504b04b1af4d0d,0x718237f21f4b322d,0xc4fe5f801521f4b1,0x580c7f23f584d3af,0x055e0df595d52df9,0x5f5e0dff80df5012,0x72df081df4b03f5f,0x72dfd71df1dc1f8b,0x4b1b36f26f260df2,0xd016f06f260df4b0,0xf4b01d86af4b5af1,0x4bf5f36f26f0260d,0x0df40f9af3b0dfac,0x1382df7af0e4f93b,0xaf3b0dfac9ac063f,0xafbc0e4fa7f94f95,0xac61c61ac1afc4f8,0xf04a2df765f6d161,0x681df6b570caf765,0x6f65f6b170ac965f,0x1ac9d162af1e3f90,0x46f965f6dbaf65f6,0x5f073f17b2dfd7f0,0x81df10981df1ac96,0x6fa4f916f65faafa,0xc5fdd4fe5f04f104,0xac2df3c0f0df3b1a,0x6bbc16b3c0f0df53,0xaf1b4f56af0f0df1,0x4d2df480df1ac533,0x3c480df5ec2d2df7,0xd71df480df176b17,0xdf7db7f1f9f2d0df,0x4f46f10fd2df57a0,0x3f4af7526f7a0dfe,0xf5923f591910e7ff,0x6f7a0df2123c7a0d,0x9856f113f671df53,0x1f4b2d2dfc0fc7f5,0x717afd7f0fd2df52,0x4b50810154b05f81,0x051b53b3d2df54b0,0x4b14b8af04f6b54b,0xf500f54b505054b5,0x74b04b7d505f4d2d,0x054b74b14b9afbaf,0xb04b94b65354b505,0xc04b94b2c4b14b94,0xb93b6d1df5d1df97,0xdf7e1df9b560df90,0x1b000f43409b06e1,0xf00b23bb12df2bb0,0x02faf0208b021b19,0xf309b0b9b3b30202,0x60df9b39b39bf70d,0xa1df2bf5a1df39ba,0xcf01300b03c3f5b7,0x6d010100b6d0ed19,0xba2dfaa2df6d9f0b,0x40b9b2df0c2df60b,0xf0b70b9a1df606ed,0x63d9f0b3b60b10d9,0xdd9f0bde2df6560b,0x10d9f0b70bed60be,0xdf00c31f3b59f30b,0x68bb3332df3b2b22,0xa1df21a6f0c31f3b,0x631f4b63bf2f23bb,0x633bdd2df6069b43,0x03b13b0c3b3c3bbb,0x0106031a08b06131,0x1df0b6d00b10130f,0xbba2dfaa2df69641,0xb40b8b2df1c2df60,0x1df0b3c0b4bf606b,0xf6501df63b0b1041,0x0f28f606533bdc2d,0xb13b501df3b3c3b0,0x7131613163c1b7d3,0xc33c1b1018c618c1,0x1b138f1b3c1b3bf3,0xd61fd031061a08b0,0xb039b10131b1df0f,0x09b09b09b930b9b3,0x1df9b7c9b000f434,0xdf9b99b280df3b4d,0xbf6bf9b0160dffd1,0x1df43ab1df9be1f7,0x0df00f43448f305b,0x5f5b6b1df7b1df28,0x1df00b0280dfd3fd,0x1df07c07c5e1df8e,0x20f78f01b2d1df1d,0x80df40f7c03f0c2f,0x7c0b7c34f048f90a,0x9b440f94f9b6f40f,0xb6d05a1df7c09b40,0x0b7c0b0404934340,0x3f9e1dfcc1df98f4,0xc0b7c030bdbfbbf9,0xe3f90cf0b12fa8f7,0x00b6df91df01bf0b,0x5b1df9dc1df0d1df,0x1dfebf0b7c0b85f0,0xba4f91cfcbf54ffc,0xdfae1df09b6bf030,0xbf39b439b407c3c1,0x415f343431f3b7c2,0xdf98f43b41f7c343,0x7c3b88fabf0408d1,0xd1df3b41f7c3ba8f,0x037bf078fb4fb8f7,0xf9bfbe1df03dc1df,0x9b5bf1b7d00d7a1d,0x691dfaf2df8f2df0,0xf7b1df9076f66f9b,0xfbf1b44f92f06b1d,0xcf0cf8bf68f0d98f,0x0d7d1df1bb6f0d01,0x01b4b13ff3f1b22f,0x000001b13ff3f3cf]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[Jh,Je,Jb,Ja,Kj,Jc,Jf],[Jh,Je,Jb,Ja,Jc,Vl,Jf],[Jh,Je,Jb,Ja,Jc,Jf,Vx],[Jh,Je,Jb,Ja,Jc,Jf,JR],[JS,JE,Je,Jb,Jd,Ja,Jc,Jf],[JS,Jk,Je,Jb,Jd,Ja,Jc,Jf],[JS,Je,Jb,Jd,Ji,Ja,Jc,Jf],[JS,Je,Jb,Jd,Ja,Jc,Jf],[JE,Jr,Jb,Jd,Ja,Jc,Jf],[JE,Jg,Je,Jb,Jd,Ja,Jc,Jf],[JE,Jg,Jb,Jd,Ja,Jc,Jf],[JE,Jm,Je,Jb,Jd,Ja,Jc,Jf],[JE,Je,Jb,Jd,Ji,Ja,Jc,Jf],[Jk,Kp,Je,Jb,Jd,Ja,Jc,Jf],[Jk,JN,Je,Jb,Jd,Ja,Jc,Jf],[Jk,Jr,Jb,Jd,Ja,Jc,Jf],[Jk,Jg,Je,Jb,Jd,Ja,Jc,Jf],[Jk,Jg,Jb,Jd,Ja,Jc,Jf],[Jk,KL,Je,Jb,Jd,Ja,Jc,Jf],[Jk,Jm,Je,Jb,Jd,Ja,Jc],[Jk,Jm,Je,Jb,Jd,Ja,Jc,Jf],[Jk,Je,Jb,Jd,JW,Ja,Jc,Jf],[Jk,Je,Jb,Jd,Ji,Ja,Jc],[Jk,Je,Jb,Jd,Ji,Ja,Jc,Jf],[Jk,Je,Jb,Jd,Ja,KP,Jc,Jf],[Jk,Je,Jb,Jd,Ja,Jc,Jf,JR],[Jk,Je,Jb,Jd,Ja,Jf,Jv],[QH,Je,Jb,Jd,Ja,Jc,Jf],[Kp,Jj,Je,Jd,Ja,Jc,Jf],[Kp,Je,Jb,Jd,Ja,Jc,Jf,Jv],[J4,Je,Jb,Jd,Ji,Ja,Jc,Jf],[J4,Je,Jb,Jd,Ja,Jc,Jf],[Jp,Je,Jb,Ji,Ja,Jc,Jf],[Jp,Je,Jb,Ja,Jc,Jf],[JN,Jj,Je,Jd,Ja,Jc,Jf],[JN,Jm,Je,Jb,Jd,Ja,Jc,Jf],[JN,Je,Jb,Jd,Ja,Jc,Jf,Jv],[QK,Je,Jb,Jd,Ja,Jc,Jf,Jv],[Jj,Jr,Jd,Ja,Jc,Jf],[Jj,Jg,Je,Jd,Ja,Jc,Jf],[Jj,Jg,Jd,Ja,Jc,Jf],[Jj,Jm,Je,Jd,Ja,Jc,Jf],[Jj,Je,Jd,Ji,Ja,Jc,Jf],[Jj,Je,Jd,Ja,Jc,Jf,JR],[Jr,Jb,Jd,Ji,Ja,Jc,Jf],[Jr,Jb,Jd,Ja,Jc,Jf,Jv],[Jn,Jm,Je,Jb,Jd,Ja,Jc,Jf],[Jn,Je,Jb,Jd,Ja,Jc,Jf],[Jq,Jg,Je,Jb,Jd,Ja,Jc,Jf],[Jq,Jg,Jb,Jd,Ja,Jc,Jf],[Jq,Je,Jb,Jd,Ja,Jc,Jf],[Jx,Jg,Jb,Jd,Ja,Jc,Jf],[Jx,Je,Jb,Jd,Ji,Ja,Jc,Jf],[Jx,Je,Jb,Jd,Ja,Jc,Jf],[Jg,Jm,Jb,Jd,Ja,Jc,Jf],[Jg,Je,Jb,Jd,Ji,Ja,Jc,Jf],[Jg,Je,Jb,Jd,Ja,Jc,JM,Jf],[Jg,Je,Jb,Jd,Ja,Jc,Jf,JB],[Jg,Je,Jb,Jd,Ja,Jc,Jf,Jv],[Jg,Jb,Jd,Ji,Ja,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 458) (nx := stop_x_7) (decHints stop_P 1554 [0xd1df0b1f393df2df,0xe1df8b37c3d1df30,0x03091dfdaf3e1df4,0xf3ab1df0e1f03a2f,0x58f0160df07cad1d,0x1df091f5b8fcf2df,0xb3cf07c03dd1dfcd,0x14b8cf701b015104,0x20701b7d1cf1df1b,0x28722df0c67f1b3b,0x00c1b7d20432df1b,0x1bce1df25cf126cf,0x2df7911b7d1010af,0x71b101bcd2df106d,0x6f1b71bde1df767f,0x7f1b7d613131621c,0xb5cf17d2df0f1df6,0xc8f4cf708bc6f1b4,0xed1b100c1b71b11b,0xd63fc8f0a80df40f,0xd0ed0beda7f0ed9e,0xed06b9cf010100b6,0xf4cf00b6ded0b010,0xf10167017cf0ed73,0x3b3c31f3bed6100b,0x3b7f1df6b03c3b6b,0xf71b7d13b13b16b1,0xf1df101050205067,0x2df0807cf1df0106,0x108b0bbdf1df0214,0x32df20132df506d0,0x2067f01b2010bb00,0xf2bb0a52df1208b0,0x0201b00b19f0712d,0x70dfa80df40fbb02,0xf72df202df0c8f22,0x0fbb0bbbf8fa80df,0x0e8f20270df40f04,0xa862f8f40f1afc4f,0xa1df6896fa26c2df,0x35f0b6d6e02dfbbb,0xf2fb0b235f0b0101,0x335f0b2a3f5fb5cc,0xfdcf012dfbb0bbb0,0x12af112df0b51f42,0x2dfd02df68a1df0b,0xd902df18f1a1df0a,0xf04cfce1df35f0b6,0x5ff4f0b9a2df212d,0xfa02dfb02df0bbb3,0x0802dff1f02f512d,0x312df412df035f0b,0xbb683f4f0bd4fe5f,0x2082128143224feb,0x8bb8e02dfbbeb208,0xf3becfbb33b82ecf,0x3bc12dfd12df0c31,0xfccf0c3b61fbb09f,0x3b602df502dfe12d,0xbdcfbb680df022df,0xf3b68bb33b680df3,0x2df00c3b212c0c31,0x12df0c332df3b270,0xcf0c3b61f2bb3b20,0x4b171309f13b3aff,0x085cf120080df21f,0xf212dfff1df38faf,0xb080df8c12df202d,0xdf922df837f84b24,0x0201b47f1b7d2a22,0xba22df922dfe22df,0x1dfccf247fd22df1,0x8f20312df112dfef,0x7f23f1bacf47f1be,0xf1b7d2c22df1b4bc,0xf2cd2df129201b47,0xf1bbcf247f1b412d,0x23f20432df1b2547,0xa6f1bd22df11bc7f,0x084b86cf0208b08a,0xdfbb03912df812df,0xf80e1f622df08d12,0xb01a1837f00be22d,0xf422df5fcf04b808,0x1f822df0bb03522d,0x80c17f4c24b8250e,0x509ff8ff4f154c12,0x3b079f60d22df54c,0x50b0e1f58f03d0df,0x03d0df79f5a32df0,0xd872df972df00b05,0x10508e2df1506d0a,0x10b32df108b9e2df,0x0df18c6212137010,0x2df71a0dfd32df5b,0x62110ff32df68fc3,0xdf68c61a0df5b0df,0xdf8c68c68c5d0be2,0x8bf1a0dfe32df5b0,0x2042df12110f15d1,0xdf72b79c9f7ef1df,0xf25f966f791df9f2,0x2df1b0fb42df0cc9,0x942dfd42df1b0fc3,0x71df1742dfc9f212,0x552df152df2b4af6,0x2df919192bde1df1,0x252df129671df735,0x9ff42dfb0f9bacf2,0x2df452df9b25f9bc,0xfc9f25f9b2b76fbf,0x2dfb0f9e42dfc42d,0xf052df3bfb0f2ba4,0x1df92b842dfc9fc5,0x652df2b4af925f6f,0x62dfd62df0ad0bcf,0x0e0f11f852df01be,0x62c30f8c2c30ff5f,0xfe0df6b212cfe0df,0x22c6b16b952df12c,0x78f0c852dffe0df1,0xb01b05c2df1bd021,0xc2df1bd020508b11,0xbb52df11b01b0503,0xad40fad101051508,0xdf04b0df40f0ad0b,0x50df00b40f5aff52,0x2df762df7b0b29f9,0xf262dfc1fa72dfa6,0xd0bad03950df462d,0x50df0b071f862dfa,0x50df0b06f962df09,0xfc62df562df0bad9,0x0950df0b0362df95,0x0fad3b0b16fb62df,0x072df762df7b15f9,0x3b162df062df07b0,0xd3b862dfad15f29f,0xdf3b15f3b15f90fa,0x852df6af172dff62,0xc762df662df39f1b,0x962dfe32dfd32dff,0xf1bf52dffc0b62df,0x42df39fd1ffcf62d,0x6f26f39f1b842df7,0x6f26f672df01b4b3,0xdf0a1f8172df01b3,0x2df0ad03472df372,0x8c04b672df015f57,0xdf9f52dfb01df8c9,0xf0e4fb6fa42df942,0xf90c8f1482df082d,0xbbde8f2182df10e4,0xf40f040fa80dfbd0,0xdf8af182df10980d,0xff8f40f963f10282,0xf3c89f3b1ac62cf8,0xdf89f87f6b3bbc2d,0x16b6bc16b62c6170,0x2dfabfbc062df89f,0x89faca5f502df188,0x6170df89f3bd82df,0x0bf1ce2dfa82dfcb,0xfac170dfac2caccb,0xf87f28f782df682d,0x188f170df162df89,0x1cb7f1df1c82df2c,0x2df1cb952df982df,0x0f65602df702dfb8,0xf82f1a1aa0f82f63,0xa0f82f6a6ab1a1a0,0x82f16a6ab1a130f1,0x92df1bbfa0f262df,0x10130fa0f82f43f7,0x18faab2df1ab9d10,0xdfa130fa0f82f6ab,0x92dfa6a9a1df1692,0xa0f362df82fb2f67,0xaaf392df1a1a1cbf,0x492df30f802df1ab,0xb30f0120fa0f82f9,0x2f6ab96f2ee2df1a,0x82f84f4bf30fa0f8,0x1a1a1dbfa0f462df,0xdf6212681df592df,0x6c72df55f655f031,0x0db2df782df682df,0xf68c55f031dfa0f6,0xdf031dff92dfe92d,0x1db12c1ebf55f562,0x2dfb02dfa92df1db,0x3d72df791db0dfa0,0x2df100e2df982df1,0x2dfdb0df17618c59,0xffbfb42df755f766,0xfdb0df60c1dbb92d,0xdf6ac6e72df9b655,0x55fdb0dfa0f601f2,0x762dfdb0df68c68c,0xf121db12c198f55f,0xc80df696ccf2c92d,0xf311df650d2df6bb,0x82df682df606c80d,0xdf311dfbb0eb2df7,0xd12c1a8fc80df862,0xf012df1a2df1cd1c,0xf18c548c9cc0dfdc,0x592df2e2df101e2d,0xb1708c08c618c670,0x2df79962dfcc0df6,0xdf1cc06a2df0cfc4,0xa6a606345f0b0112,0x600b60b62fa45f0b,0xa2df1a45f6d0ba6a,0x0f1681a143f57fa5,0x65c1a1fd143f57fa,0x2df57ffd6fd9161c,0x2a2df1cc1df43fa6,0x69f0b632df10143f,0x45a615c92df10bbd,0xbd169f0b992df6b5,0x61bd6b3f1a2df10b,0x93a2df169f6d0bbd,0x19d167cc0df10b10,0xea2df10ca2df18c6,0x9b62dfcc0df392df,0x46f1cfe42dfd42df,0x04cf1fb2dfda2df0,0x2dffa2df1046f9cc,51568449]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[Jg,Jb,Jd,Ja,Jc,JM,Jf],[Jg,Jb,Jd,Ja,Jc,Jf,JB],[Jg,Jb,Jd,Ja,Jc,Jf,Jv],[J6,Je,Jb,Jd,Ja,Jc,Jf],[J6,Jb,Jd,Ja,Jc,Jf],[KL,Je,Jb,Jd,Ja,Jc,Jf],[0xaaaa00aaaaaa00aa,Je,Jb,Jd,Ja,Jc,Jf],[KM,Je,Jb,Jd,Ja,Jc,Jf],[KM,Jb,Jd,Ja,Jc,Jf],[Jm,Je,Jb,Jd,Ji,Ja,Jc,Jf],[Jm,Je,Jb,Jd,Ja,Qf,Jc,Jf],[Jm,Je,Jb,Jd,Ja,Jc,KS,Jf],[Jm,Je,Jb,Jd,Ja,Jc,Ka,Jf],[Jm,Je,Jb,Jd,Ja,Jc,Jf,JR],[Jm,Je,Jb,Jd,Ja,Jc,Jf,Jv],[Jm,Je,Jb,Jd,Ja,Jc,Jv],[J0,Je,Jb,Jd,Ja,Jc,Jf],[Kg,Je,Jb,Jd,Ja,Jc,Jf],[Kg,Jb,Jd,Ja,Jc,Jf],[Q4,Je,Jb,Jd,Ja,Jc,Jf],[Q4,Je,Jb,Jd,Ja,Jc,Jf,Jv],[Je,Jb,Kt,Ja,Jc,Jf],[Je,Jb,Jd,JW,Ja,Jc,Jf],[Je,Jb,Jd,Qd,Ja,Jc,Jf],[Je,Jb,Jd,Ji,Ja,Jc,Jt,Jf],[Je,Jb,Jd,Ji,Ja,Jc,Jf,Jv],[Je,Jb,Jd,Ji,Ja,Jc,Jv],[Je,Jb,Jd,Ji,Jc,Jf,JR],[Je,Jb,Jd,JA,Ja,Jc,Jf],[Je,Jb,Jd,Kd,Ja,Jc,Jf],[Je,Jb,Jd,Kd,Ja,Jc,Jf,Jv],[Je,Jb,Jd,Ja,KQ,Jc,Jf],[Je,Jb,Jd,Ja,Jc,KR,Jf],[Je,Jb,Jd,Ja,Jc,JQ,Jf],[Je,Jb,Jd,Ja,Jc,0xffff00aaffff00aa,Jf],[Je,Jb,Jd,Ja,Jc,0xffff00ff00000000,Jf],[Je,Jb,Jd,Ja,Jc,Vk,Jf],[Je,Jb,Jd,Ja,Jc,Vn,Jf],[Je,Jb,Jd,Ja,Jc,JM,Jf],[Je,Jb,Jd,Ja,Jc,KS,Jf],[Je,Jb,Jd,Ja,Jc,Vt,Jf],[Je,Jb,Jd,Ja,Jc,Jt,Jf],[Je,Jb,Jd,Ja,Jc,Jf,Vw],[Je,Jb,Jd,Ja,Jc,Jf,0xffffffff0000ff00],[Je,Jb,Jd,Ja,Jc,Jf,Qi],[Je,Jb,Jd,Ja,Jc,Jf,JB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 458) (nx := stop_x_7) (decHints stop_P 1017 [0x60b62f45f0bdf2df,0xb692dfa6ae92df60,0x2f7cf0b45f0b06d0,0xf0b6981dfca2df06,0xf2c2dfacb2dfbb2d,0xfd43f57f18ff7fea,0x792df1f92df6a1a1,0xc62df57f792dfa0f,0x2df8a2dffc1df43f,0x81dfea2df1a1a17a,0x12df15c01fd019da,0xf832df02c2df15c5,0xf10bbd69f0b6732d,0x162c2df1664fa92d,0x069f0b06d0b892df,0xdf2b2df04ffa2df1,0xdf973f103b2df4b2,0x9b9f0f4ff4f0bb52,0x09b9f30f602f2df6,0xb9f30f630f60630f,0x9f2101d1df9d62df,0xdf630f604c2df69b,0xd1df9e62dfb9f492,0x6eb6712df5c2df02,0xbbebe82df6069b23,0xb212eb3cebbb6bb6,0x0b01292df050681e,0x0b90b192df6560b9,0xb90b2c0b62f662f6,0xb092df8c2df60b90,0x0c6f0df50b90b2c0,0x6b982df192fc2c8c,0xf0df16b61bb3c6b1,0x2df3c15f0cf62df6,0xb213cc2df7d1df05,0x16b0ac162ccf0df6,0xdfcf0df1fd62c6bc,0x6b16b18d1df2c072,0x6b6366bbc3be12df,0x16bbc3b31f6b63b6,0xebe2f3bd022df23b,0x3bc82df882df2c3b,0x3f82df2c6b2c62c1,0x1fe2f62f62c13b2c,0xf52123b12c32c3b3,0xb1ac6b16b02c3f0d,0x5172df3f0dffd616,0x3fcf115f9c2dfb8f,0x1533b6b53ba32df5,0x23b153b31f15153b,0xfc92df6bbc3b509f,0xdfbdda0df33bb82d,0xdf3b31fbd533b1a2,0xf509f3b13b53bda0,0x2df6ac62d0df480d,0x6ac62d0dfac5603f,0xd0df272df480df15,0xdf5ec1ec12c12cf2,0x0df222df322df3d2,0xdf36fd04f2df69bb,0x0dffd5606fd09bb0,0xf10cd1df9372dfbb,0x5d2df69bb0df422d,0x9472dfbb0dffd560,0x363b522df50dd1df,0xd633b582df6069b4,0xb53b3c3b153bbd6b,0xb1533b6b53b53b13,0xf13b13153b31f153,0xdf1b1df27f094e0d,0x72df4e0df27f59c2,0x674b822df5058f95,0x72df9a2df7316131,0x0df4b080df4b14bf,0xdf14b04b1b5cf108,0xa2df3938a52dfcd2,0x2df39dc2dfba2dfa,0x2df31e52df353675,0xdfda2dff32dfddb9,0x7d1b3a0df2121082,0xf1b552df152dfe6f,0xe7f56f66f891dfe6,0x2df01010c6f1b11b,0x1bc22df21b156f3e,0x51b652df157d1b10,0xf1bd22df21b1501b,0xdf042dfc92df6b07,0xf7d1b11b182dffa2,0x01b507f1b252df07,0xe0dfd22df1b0501b,0x72df6e0df5012156,0x3e2df13cf352df56,0xdf8cd52dfc52df50,0x2df1b2df0b2dfd92,0x80df772dfab0dfec,0x1e1df642df542df5,0x8f16f2df5e2df9c5,0x2529c15d15d8c9cd,0x671bf22df26e2df1,0xb2df3a2df7316131,0x282dfb32df3b2df2,0xf242df180df1b11b,0x1b151b01b51b342d,0x42df157d1b4b2df1,0x51b1051b01b51b54,0x2dfc01df8c9c01df,0x27f2df105e1df987,0x2df28e2df10df1df,0x4ffc2df6b2dfbb03,0xbaa0dfebaa0dfeb2,0x208d8f202bd2df8e,0x5a0df4bbbeb53525,0xdfc0f07b2df4a2df,0x6da1dfc0f684b382,0xb21fc0f5ac2dfc0f,0xaf1df4b5a0df4b04,0x05fd2df4b1b2f1df,0x3b00b0ed04b08505,0x1b010603df1df050,0x19f03b00b0106030,0xa1df308b2df31b05,0x60b62f45f0b3b31a,0xb06d0b0d2df62f0b,0x2df062f9cf0b45f0,0x2dffe2df0b6caf1e,0xfbd96fa491df5a0f,0x3b7f0df3b31feb2d,0xb0ed2df6b3b7f0df,0x3332df3b66b00bf6,0x1b2326232621b91b,0x1b01b86f08f91b2c,0xdd0fb2df6a2dfe6f,0x67c2df38f1b482df,0xfcc2dfdd6591dfdd,0x6f1b07d1b3a0df52,0xcf1df1b76fa91dfe,0xfc6f1be7f01b583f,0x30b351c2df30432d,0x5304e2df5398d2df,0xdf0bb031d2df0610,0xdfac9d01df5099d2,0xf58e1df9972dfd01,0x3f57f532df50132d,0x72df57ffd9565fd4,0x1a19ad2df9e1df5a,0xdf50501fd2e2df58,2354]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 168 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[Ju,Je,Jb,Jd,Ja,Jc,Jf],[Jl,Je,Jb,Jd,Ja,Jc,Jf],[JX,Je,Jb,Jd,Ja,Jc,Jf],[Jh,Je,Jb,Ja,Jc,Jf],[JE,Je,Jb,Jd,Ja,Jc,Jf],[Jk,Je,Jb,Jd,Ja,Jc,Jf],[Kp,Je,Jb,Jd,Ja,Jc,Jf],[JN,Je,Jb,Jd,Ja,Jc,Jf],[Jj,Je,Jd,Ja,Jc,Jf],[Jr,Jb,Jd,Ja,Jc,Jf],[Jg,Je,Jb,Jd,Ja,Jc,Jf],[Jg,Jb,Jd,Ja,Jc,Jf],[Jm,Je,Jb,Jd,Ja,Jc,Jf],[Je,Jb,Jd,Ji,Ja,Jc,Jf],[Je,Jb,Jd,Ja,Jc,Ka,Jf],[Je,Jb,Jd,Ja,Jc,Jf,JR],[Je,Jb,Jd,Ja,Jc,Jf,Jv]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 168) (nx := stop_x_8) (decHints stop_P 545 [0x0df401df02f9d2cf,0xf95f959c1fb1f586,0xd0f5dc1dfa5feb98,0xf401df02ff1f9deb,0xfb2feba2f860df93,0xf64f5eb54f5a3f63,0x8bfe0facb1f73f83,0x060df05f4cd2f05f,0xcfd1f4b25f90f71f,0x060df05f94b44f51,0xac4b42fac977f61f,0xf51f05fac5c5fc2f,0x71f41f94b12f060d,0xfb5f74f54b32f90f,0xc3f6a60df17f4c22,0xf3d3f6bbbbf39693,0x3b2d1df3d0f67d1d,0xdf4c03f9d0b97f9d,0xf94f4ca60df4ca60,0x1af7ce2fd5fc2fe3,0xaf84fe5fa4f17f4c,0x3af34fb7fb4fe1f2,0x13ff9f7ca7f0af4c,0xfd4f4ca2f7cc4f4c,0xedc3f52ff3f12f23,0x0b560df17f4c5bf0,0x85f8d1df0f5fc7f9,0xf560df4c0d1df44f,0x6af4c5afed016f06,0xb560df4c94c63fed,0xf4c41f9d71df0b90,0xf4c38f8afbbd3ff2,0x1dff5f671dfe1f17,0x3c1df681dfb3f998,0xbb7afe4fe1f04f4c,0x9afaaf4c081df26f,0xf4ce1f4c73f83fbb,0xfa81df46fd7f4ce1,0xff6f904f36f22fb5,0xb8f90bfc1df9e01d,0xe01df9d929fcc1df,0xd926fcaf0f9f956f,0x9911df1b1df4bf99,0x911df25f90b1d1df,0x54f491dfd5f30f09,0x032ff3f9f7f911df,0xf370df4c36f591df,0x91df56fad66f891d,0x0df93fada91df4c7,0x8f76f4c370df4c37,0xdf9df6f9df7f51f0,0x13fc70df791dfb21,0x40f42f86f5af940f,0x6fec0df9081dffaf,0x63d1df9a1df0bbbf,0xdfaa1df2bf60bc3f,0xdf96f1a1dfb1fad1,0xf9d0b9d9bbf6fec0,0xfec0dff1f7a1df97,0x06f90b0aff6f891d,0xfba1df6d61f8a1df,0xdf6d9df6fec0dfe4,0xf92f3bf1bfe9fda1,0xa7ff6f66fec0df18,0x8f0b77fa6f16f90b,0xdf301df02f9d7af2,0xf9697b1df2bf6750,0xd1df6bf3b0bff91d,0xd750df29f3bd3f64,0x01df02f03f7a1df9,0x3bc4f750dfa91df3,0xab1df6b1df6af7bf,0xaf68f58f491dfc5f,0xa1df25f8e0df9afa,0xdf091dfe7f8c2bf5,0x8c1b86f8c9a6f8a1,0x8e0dfa3f6b1df94f,0xfd4feafdaf25f76f,0x1dfcbf1b05f90f71,0x71df91b9f5f4af6d,0xfdbf7d90f71ffbfd,0x8f94c94c46fd7feb,0x2f7bf9d9bb5b1df4,0x0b94c2c4c17fb2f6,0xf87f5d1df94c94c9,0xab1dfe3ffd09a11d,0xf9d9bb9bf78f9fd5,0x1f88f23f908fa11d,0x90b0a81df50fbf9e,0xdf160df4c905fbaf,0x4cfafcafbd28fba1,0xfabfbd64f568f58f,0x0df4c17fbdd0f5b6,0xbfdbf4c160df4c16,0xa8f0cf591df74f5e,0x04f4c9691df44f59,79]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 17 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Je,Jb,Jd,Ja,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 17) (nx := stop_x_9) (decHints stop_P 26 [0x54f360df231dfa5f,0xf9d4c83fa2f9d93f,0x73f231dfd0ff1f85,0x92fa3f4c44f360df,0xfc1f63f34f95f02f,177]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 15982243671203160064
def wit : Circuit := ⟨[⟨.and, [1,4]⟩,⟨.or, [4,5]⟩,⟨.and, [3,7]⟩,⟨.and, [0,3]⟩,⟨.or, [9,7]⟩,⟨.and, [2,10]⟩,⟨.not, [4]⟩,⟨.and, [11,12]⟩,⟨.or, [13,8]⟩,⟨.and, [9,5]⟩,⟨.not, [15]⟩,⟨.and, [16,14]⟩,⟨.or, [17,6]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 36) (p1 := 52) (p2 := 60) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133814__k13

theorem PEqualNP.Outside.V_meta_133814__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982243671203160064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982243671203160064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133814__k13.upper, PEqualNP.Outside.V_meta_133814__k13.lower⟩
