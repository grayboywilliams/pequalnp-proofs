import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130945__k13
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
def Jb : Nat := 0xaaaaaaaaaaaaaaaa
def Jc : Nat := 0xffff0000ffff0000
def Jd : Nat := 0xff00ff00ff00ff00
def Je : Nat := 0xf0f0f0f0f0f0f0f0
def Jf : Nat := 0xffffffff00000000
def Jg : Nat := 0xffffffffaaaaaaaa
def Jh : Nat := 0xfff0fff0fff0fff0
def Ji : Nat := 0x55555555aaaaaaaa
def Jj : Nat := 0xffffccccffffcccc
def Jk : Nat := 0xaaaaaaaa00000000
def Jl : Nat := 2863311530
def Jm : Nat := 0x5555555500000000
def Jn : Nat := 0x0000ffff0000aaaa
def Jo : Nat := 0xffffff00ffffff00
def Jp : Nat := 0xffffffffffaaffaa
def Jq : Nat := 0xffaaffaaffaaffaa
def Jr : Nat := 0xffffffffff00ff00
def Js : Nat := 0xff00ff00ffaaffaa
def Jt : Nat := 0xff55ff55ff00ff00
def Ju : Nat := 0xff55ff55ffaaffaa
def Jv : Nat := 0xffccffccffccffcc
def Jw : Nat := 0xfcfcfcfcfcfcfcfc
def Jx : Nat := 0xffffccccaaaa8888
def Jy : Nat := 0xaaa0aaa0aaa0aaa0
def Jz : Nat := 0x00ff000000ff0000
def JA : Nat := 4293984240
def JB : Nat := 0x5550555055505550
def JC : Nat := 0x0000ff000000ff00
def JD : Nat := 4289396650
def JE : Nat := 0x5555555555005500
def JF : Nat := 0xff000000ff000000
def JG : Nat := 0xfff0fff000000000
def JH : Nat := 0x00f000f000f000f0
def JI : Nat := 0x00aa00aa00aa00aa
def JJ : Nat := 0xaaa0aaa0fff0fff0
def JK : Nat := 0xfff0fff055505550
def JL : Nat := 0x00ff00ff00aa00aa
def JM : Nat := 0x55555555ffaaffaa
def JN : Nat := 0x00ffff0000ffff00
def JO : Nat := 0xaa00aa0055005500
def JP : Nat := 0xa0a0a0a050505050
def JQ : Nat := 1431328080
def JR : Nat := 0xeeeeeeeeeeeeeeee
def JS : Nat := 0xffffffffcccccccc
def JT : Nat := 0xaaa0aaa055505550
def JU : Nat := 0xf5f5f5f5fafafafa
def JV : Nat := 0x0a0a0a0a0a0a0a0a
def JW : Nat := 0x0000aaaa0000aaaa
def JX : Nat := 0xfff0fff0aaa0aaa0
def JY : Nat := 0xffffffffeeeeeeee
def JZ : Nat := 0xccccffccccccffcc
def J0 : Nat := 0xccffccccccffcccc
def J1 : Nat := 0xf0f0f0f0fafafafa
def J2 : Nat := 0xf5f5f5f5f0f0f0f0
def J3 : Nat := 0x00ff00ff00000000
def J4 : Nat := 4291624908
def J5 : Nat := 0x5544554455445544
def J6 : Nat := 4008636142
def J7 : Nat := 0x5555555544444444
def J8 : Nat := 0xf0fff0f0f0fff0f0
def J9 : Nat := 0x00aaaaaa00aaaaaa
def Ka : Nat := 0x55555555eeeeeeee
def Kb : Nat := 0xf0f0fff0f0f0fff0
def Kc : Nat := 0xffaaffaaff00ff00
def Kd : Nat := 0xaaaaaaaaffeeffee
def Ke : Nat := 0xffffffff55445544
def Kf : Nat := 0xaa00aa00aa00aa00
def Kg : Nat := 0xaaaa0000aaaa0000
def Kh : Nat := 1430541636
def Ki : Nat := 0xcccccccceeeeeeee
def Kj : Nat := 0xddddddddcccccccc
def Kk : Nat := 0xff00ffaaff00ffaa
def Kl : Nat := 0xffff00aaffff00aa
def Km : Nat := 0x3333333322222222
def Kn : Nat := 0xa0a0a0a0f0f0f0f0
def Ko : Nat := 0xccccffffcccceeee
def Kp : Nat := 0xf0f0f0f050505050
def Kq : Nat := 0xfafafafafafafafa
def Kr : Nat := 0xfff0fff0fffafffa
def Ks : Nat := 0xfff5fff5fff0fff0
def Kt : Nat := 0xfffafffaaaaaaaaa
def Ku : Nat := 0xffffffffaaa0aaa0
def Kv : Nat := 730144440490
def Kw : Nat := 0x0000ffff0000ffaa
def Kx : Nat := 0x000a000aaaaaaaaa
def Ky : Nat := 0x55505550fff0fff0
def Kz : Nat := 0x555f555f00000000
def KA : Nat := 0xaa00aa00ff00ff00
def KB : Nat := 0xddddddddeeeeeeee
def KC : Nat := 0xff00ff0055005500
def KD : Nat := 0x00f000f0aafaaafa
def KE : Nat := 0x55f555f500f000f0
def KF : Nat := 0x55f555f5aafaaafa
def KG : Nat := 0xaaa0aaa0aaf0aaf0
def KH : Nat := 0xaaaaaa00aaaaaa00
def KI : Nat := 0xfff0fff000500050
def KJ : Nat := 0xfffffffff0f0f0f0
def KK : Nat := 0x0c0c0c0c0c0c0c0c
def KL : Nat := 0x2222222222222222
def KM : Nat := 0xaa00aaaaaa00aaaa
def KN : Nat := 0xaaaa00aaaaaa00aa
def KO : Nat := 0xaaaaaaaaaa00aa00
def KP : Nat := 0xc0c0c0c0c0c0c0c0
def KQ : Nat := 0xfc00fcfcfc00fcfc
def KR : Nat := 0xfcfc00fcfcfc00fc
def KS : Nat := 0xffa0ffa0ffa0ffa0
def KT : Nat := 0xffaaffaa00000000
def KU : Nat := 0xfff0fff0ff00ff00
def KV : Nat := 0xfff5fff5fffafffa
def KW : Nat := 0x0000ffcc0000ffcc
def KX : Nat := 0x00cc00cc00cc00cc
def KY : Nat := 0x00ff00cc00ff00cc
def KZ : Nat := 0x0e0e0e0e0e0e0e0e
def K0 : Nat := 0x0f0f0f0f0c0c0c0c
def K1 : Nat := 0x3333333300000000
def K2 : Nat := 0xaaa0aaa000000000
def K3 : Nat := 0xeeeeeeeecccccccc
def K4 : Nat := 0xfc00fc00fc00fc00
def K5 : Nat := 0xfcfc0000fcfc0000
def K6 : Nat := 0x0000fcfc0000fcfc
def K7 : Nat := 0x0055005500aa00aa
def K8 : Nat := 0x00a000a000500050
def K9 : Nat := 0x00a000a000f000f0
def Qa : Nat := 0x00f000f000500050
def Qb : Nat := 0x00f000f000fa00fa
def Qc : Nat := 0x00f500f500f000f0
def Qd : Nat := 0x00fc00fc00fc00fc
def Qe : Nat := 0xaa00aa00aaaaaaaa
def Qf : Nat := 0xcc00cc00cc00cc00
def Qg : Nat := 0xccffffccccffffcc
def Qh : Nat := 0xf0fffff0f0fffff0
def Qi : Nat := 0xff005500ff005500
def Qj : Nat := 0xff550000ff550000
def Qk : Nat := 0xff55ff5500000000
def Ql : Nat := 0xffa0ffa0fff0fff0
def Qm : Nat := 0xfff0fff0ff50ff50
def Qn : Nat := 2862656160
def Qo : Nat := 4210752250
def Qp : Nat := 0x000a000affaaffaa
def Qq : Nat := 0x00f500f500fa00fa
def Qr : Nat := 0x0f0f00000f0f0000
def Qs : Nat := 0x0f0f0f0f0a0a0a0a
def Qt : Nat := 0x1111111122222222
def Qu : Nat := 0x3333000033330000
def Qv : Nat := 0x5550555000000000
def Qw : Nat := 0x5555555550505050
def Qx : Nat := 0x555f555f55005500
def Qy : Nat := 0xaaaaaaaa000a000a
def Qz : Nat := 0xaaafaaaf00000000
def QA : Nat := 0xaaffaaffaaaaaaaa
def QB : Nat := 0xcc0000cccc0000cc
def QC : Nat := 0xcc00cccccc00cccc
def QD : Nat := 0xcccc00cccccc00cc
def QE : Nat := 0xf000f000f000f000
def QF : Nat := 0xffa0ffa0ff50ff50
def QG : Nat := 0xffffffff00aa00aa
def QH : Nat := 0xfffffffffafafafa
def QI : Nat := 0x00ff00ffaaaaaaaa
def QJ : Nat := 0x0f000f000f000f00
def QK : Nat := 0x0f0f0f0f00000000
def QL : Nat := 0x55445544ffccffcc
def QN : Nat := 0x55ff55ff00aa00aa
def QO : Nat := 0xaa88aa88ffccffcc
def QP : Nat := 0xaaaaaaaa55445544
def QQ : Nat := 0xaaaaaaaafffafffa
def QR : Nat := 0xf0f00000f0f00000
def QS : Nat := 0xfafafafaf0f0f0f0
def QT : Nat := 0xff11ff11ff22ff22
def QU : Nat := 0xffccccccffcccccc
def QV : Nat := 0xffccffcc55445544
def QW : Nat := 0xffffffccffffffcc
def QX : Nat := 0xffffffff55505550
def QY : Nat := 0x0000aa000000aa00
def QZ : Nat := 0x000f000fffaaffaa
def Q0 : Nat := 0x00aa000000aa0000
def Q1 : Nat := 0x00aaffaa00aaffaa
def Q2 : Nat := 0x00fa00fa00fa00fa
def Q3 : Nat := 0x00ff00ff00f000f0
def Q4 : Nat := 0x00ffaaaa00ffaaaa
def Q5 : Nat := 0x0e0e0e0e0c0c0c0c
def Q6 : Nat := 0x0f0f0f0f0e0e0e0e
def Q7 : Nat := 0x3300330033003300
def Q8 : Nat := 0x3333333332323232
def Q9 : Nat := 0x555f555f550a550a
def Va : Nat := 0xaaa0aaa000500050
def Vb : Nat := 0xaaaaaaaaa0a0a0a0
def Vc : Nat := 0xbbbbbbbbaaaaaaaa
def Vd : Nat := 0xfafafafa00000000
def Ve : Nat := 0xfcfcfffcfcfcfffc
def Vf : Nat := 0xfcfffcfcfcfffcfc
def Vg : Nat := 0xff0aff0aff0aff0a
def Vh : Nat := 0xff0fff0fff00ff00
def Vi : Nat := 0xffffffff22222222
def Vj : Nat := 2863302792
def Vk : Nat := 4289396616
def Vl : Nat := 0x0000330055447744
def Vm : Nat := 0x00550055aaaaaaaa
def Vn : Nat := 0x00aa00aa00ee00ee
def Vo : Nat := 0x00fcfcfc00fcfcfc
def Vp : Nat := 0x00ff00ff00440044
def Vq : Nat := 0x00ff00ff00fa00fa
def Vr : Nat := 0x00ffffcc00ffffcc
def Vs : Nat := 0x02aaaaaa02aaaaaa
def Vt : Nat := 0x0a000a0a0a000a0a
def Vu : Nat := 0x0a0a000a0a0a000a
def Vv : Nat := 0x0ccc0ccc0ccc0ccc
def Vw : Nat := 0x0f000f0a0f000f0a
def Vx : Nat := 0x0f0f000a0f0f000a
def Vy : Nat := 0x0ff00ff00ff00ff0
def Vz : Nat := 0x0fff00000fff0000
def VA : Nat := 0x3333330033333300
def VB : Nat := 0x33333333aaaaaaaa
def VC : Nat := 0x5500ff005500ff00
def VD : Nat := 0x55505550aaa0aaa0
def VE : Nat := 0x5555444400000000
def VF : Nat := 0x5555554455005500
def VG : Nat := 0x5555555500aa00aa
def VH : Nat := 0x55555555fafafafa
def VI : Nat := 0x555f444caaaf888c
def VJ : Nat := 0x555f555faaaaaaaa
def VK : Nat := 0x555f555fffaaffaa
def VL : Nat := 0x55ff000055ff0000
def VM : Nat := 0x7777777722222222
def VN : Nat := 0x8888888888888888
def VO : Nat := 0xa0a0a0a0a0a0a0a0
def VP : Nat := 0xa0a0aaa0a0a0aaa0
def VQ : Nat := 0xa0aaa0a0a0aaa0a0
def VR : Nat := 0xaa000000aa000000
def VS : Nat := 0xaaa0aaa055405540
def VT : Nat := 0xaaa0aaa0ffe0ffe0
def VU : Nat := 0xaaa0aaa0fffafffa
def VV : Nat := 0xaaaaaaaa55505550
def VW : Nat := 0xaaaaaaaa88888888
def VX : Nat := 0xc0ccc0ccc0ccc0cc
def VY : Nat := 0xcc0ccc0ccc0ccc0c
def VZ : Nat := 0xcccceecccccceecc
def V0 : Nat := 0xcceecccccceecccc
def V1 : Nat := 0xeeeeeeee00000000
def V2 : Nat := 0xf0f0faf0f0f0faf0
def V3 : Nat := 0xf0faf0f0f0faf0f0
def V4 : Nat := 0xf0ff0000f0ff0000
def V5 : Nat := 0xfc000000fc000000
def V6 : Nat := 0xff000300ff000300
def V7 : Nat := 0xff00cc00ff00cc00
def V8 : Nat := 0xff00ff00aaaaaaaa
def V9 : Nat := 0xff00fffcff00fffc
def Xa : Nat := 0xff030000ff030000
def Xb : Nat := 0xff0f0000ff0f0000
def Xc : Nat := 0xff0fff0fff0aff0a
def Xd : Nat := 0xff55ff55aa00aa00
def Xe : Nat := 0xffaaff00ffaaff00
def Xf : Nat := 0xffcc0000ffcc0000
def Xg : Nat := 0xffccffccaa88aa88
def Xh : Nat := 0xffccffccffeeffee
def Xi : Nat := 0xffddffddffccffcc
def Xj : Nat := 0xfff0fff055405540
def Xk : Nat := 0xfff5fff555505550
def Xl : Nat := 0xffff0000ffff5550
def Xm : Nat := 0xffff00fcffff00fc
def Xn : Nat := 0xffffaa00ffffaa00
def Xo : Nat := 0xffffccccffaacc88
def Xp : Nat := 0xfffff0f0fffff0f0
def Xq : Nat := 0xffffffccffaaff88

def s0_T : Nat := 0x7e7e7e7e7e7e7e7e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 (ofL [1365]) (ofL [4095]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,6,1,2,4,5,7,8,9,10,11,12,13,14,15]]
def s0_d_2 : List (List Nat) := [[VN,JR,Je],[0x8a8a8a8a8a8a8a8a,Ja,Je],[0x8c8c8c8c8c8c8c8c,Jb,Je],[VO,Ja,Kq],[0xa2a2a2a2a2a2a2a2,Ja,Je],[Jb,0xb0b0b0b0b0b0b0b0,Ja],[Jb,KP,Jw],[Jb,0xc4c4c4c4c4c4c4c4,Je],[Jb,Ja,0xd0d0d0d0d0d0d0d0],[Jb,Ja,0xf2f2f2f2f2f2f2f2],[Jb,Ja,0xf4f4f4f4f4f4f4f4],[Jb,0xcececececececece,Je],[Jb,0xdcdcdcdcdcdcdcdc,Je],[0xaeaeaeaeaeaeaeae,Ja,Je],[0xbabababababababa,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 15 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[JV,Jb,Ja,Je],[KK,Jb,Ja,Je],[KL,Jb,Ja,Je],[0x3030303030303030,Jb,Ja,Je],[0x4444444444444444,Jb,Ja,Je],[0x5050505050505050,Jb,Ja,Je],[VN,Jb,Ja,Je],[VO,Jb,Ja,Je],[Jb,KP,Ja,Je],[Jb,Ja,JR,Je],[Jb,Ja,Je,Kq],[Jb,Ja,Je,Jw]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 19 [0xb6a33b8952b70b4b,553783361]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 12 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[Jb,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 13 [0x0130b860a754921b]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_4 : 1 = s0_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 0x8e8e8e8e8e8e8e8e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,128]
def s1_QM : List Nat := [1,16,32,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[Jb,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0xacacacacacacacac
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[Jb,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0x2aac2aac2aac2aac
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (52428,4,[2,3,0],true) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (255,3,[0,1,2],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(43690,5,[1,2,3],false),(52428,4,[2,3,0],true),(255,3,[0,1,2],false),(3855,3,[0,1,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,s3_s_1,s3_s_2,s3_s_3,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[(1,1,2)]),(0,[(2,0,2)]),(0,[(2,0,1)]),(0,[]),(0,[(3,1,2)]),(0,[(0,1,2),(1,1,2)]),(0,[(2,1,2)]),(0,[(0,0,2)]),(0,[(0,0,1)]),(0,[(0,1,2)]),(0,[(2,1,2),(3,3,0)]),(0,[(3,1,2),(3,3,0)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7,9,11,13],[0,1,4,6,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128,512,2048,8192]
def s3_QM : List Nat := [1,2,16,64,256,1024,4096,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 15 15 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[1,0,2,15,16,18,17,3,19,21,20,22,23,5,25,4],[7,9,24,28,32,6,8,10,11,12,13,14,26,27,29,30],[31,33,34,35,36,37]]
def s3_d_2 : List (List Nat) := [[KX,Jy,KP],[KK,Jy,Qf],[Jb,0xc00cc00cc00cc00c,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_2 : 3 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[KX,Jy,Ja,Je],[KX,Jb,KP,Jh],[KK,Jy,Ja,Jd],[KK,Jb,Qf,Jh],[Vv,Jb,Ja,Jh],[Vy,Jb,Ja,Jh],[Jy,KP,Ja,Jd],[Jy,Qf,Ja,Je],[Jy,Ja,QE,Jh],[0xaaa2aaa2aaa2aaa2,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 3) (nx := s3_x_2) (decHints s3_P 8 [1130644277]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 10 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[0x000c000c000c000c,Jb,Ja,Je,Jd],[KX,QJ,Jb,Ja,Je],[KX,Jb,KP,Je,Jd],[KX,Jb,Ja,Je,Jh],[JH,KK,Jb,Ja,Jd],[KK,Jb,Qf,Je,Jd],[KK,Jb,Ja,Jd,Jh],[Vv,Jb,Ja,Je,Jd],[Jy,Ja,Je,Jd],[Jy,Ja,Je,Jd,Jh],[Jb,KP,Ja,Jd,Jh],[Jb,VX,Ja,Je,Jd],[Jb,VX,Je,Jd],[Jb,Qf,Ja,Je,Jh],[Jb,VY,Ja,Je,Jd],[Jb,VY,Je,Jd],[Jb,0xccc0ccc0ccc0ccc0,Ja,Je,Jd],[Jb,Ja,QE,Jh],[Jb,Ja,Je,0xf0fcf0fcf0fcf0fc,Jd],[Jb,Ja,Je,0xfcf0fcf0fcf0fcf0,Jd],[Jb,Ja,Je,Jd,0xff0cff0cff0cff0c],[Jb,Ja,Je,Jd,0xffc0ffc0ffc0ffc0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 10) (nx := s3_x_3) (decHints s3_P 37 [0x615024304127b73b,0x10c4091b730b6985,0x000a811bbb0fb50b]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 22 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[KX,Jb,Ja,Je,Jd],[JH,Jb,Ja,Je,Jd],[KK,Jb,Ja,Je,Jd],[QJ,Jb,Ja,Je,Jd],[Jb,KP,Ja,Je,Jd],[Jb,Qf,Ja,Je,Jd],[Jb,Ja,QE,Je,Jd],[Jb,Ja,Je,Jd,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 22) (nx := s3_x_4) (decHints s3_P 97 [0x21264b236c014bac,0x806b74c3c0206b45,0x89a202b38c1202b1,0x0415b072c1c1215b,0x3b620219c02b0db1,0xeb8b1a207c121cb0,0xb1b7b79b10100b21,0x0109b10325c58b93]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 8 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[Jb,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 8) (nx := s3_x_5) (decHints s3_P 11 [0x00540b93a628ab1b]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_x_6 := toC16 s3_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_6 : 1 = s3_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 0x2aa82aa82aa82aa8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(43690,5,[1,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,5,7,9,11,13],[0,1,2,4,6,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32,128,512,2048,8192]
def s4_QM : List Nat := [1,2,4,16,64,256,1024,4096,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1]]
def s4_d_5 : List (List Nat) := [[Jb,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [1]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 1 = s4_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 0x02aaaaec02aaaaec
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (252645135,7,[0,1,3,4],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (168430090,5,[1,3,4],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (572662306,5,[2,3,4],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (202116108,4,[3,4,0],true) := mkSlice (w := 2) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_5 : SliceProp true s5_R s5_T (3233857728,4,[3,4,0],true) := mkSlice (w := 6) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_6 : SliceProp true s5_R s5_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_7 : SliceProp true s5_R s5_T (983055,3,[0,1,4],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(252645135,7,[0,1,3,4],false),(858993459,6,[0,2,3,4],false),(168430090,5,[1,3,4],false),(572662306,5,[2,3,4],false),(202116108,4,[3,4,0],true),(3233857728,4,[3,4,0],true),(3855,3,[0,1,3],false),(983055,3,[0,1,4],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,s5_s_1,s5_s_2,s5_s_3,s5_s_4,s5_s_5,s5_s_6,s5_s_7,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(3,[(1,1,2)]),(6,[]),(7,[]),(2,[]),(3,[(3,1,2)]),(3,[(2,1,2)]),(3,[]),(3,[(0,1,2),(1,1,2)]),(3,[(0,1,2)]),(0,[(1,2,3)]),(3,[(3,1,2),(3,3,0)]),(3,[(2,1,2),(3,3,0)]),(3,[(3,1,2),(1,3,0)]),(3,[(2,1,2),(1,3,0)]),(4,[]),(0,[(0,2,3),(1,2,3)]),(3,[(2,0,2)]),(3,[(0,0,2)]),(3,[(2,0,1)]),(3,[(0,0,1)]),(0,[(3,2,3)]),(0,[(2,2,3)]),(2,[(3,1,2)]),(2,[(2,1,2)]),(0,[]),(0,[(0,2,3)]),(0,[(0,2,3),(1,2,3),(3,4,5)]),(0,[(1,2,3),(0,4,0)]),(0,[(1,2,3),(0,2,3),(3,5,4),(3,6,1)]),(0,[(0,2,3),(1,2,3),(0,5,0)]),(1,[(2,1,3),(3,4,2)]),(1,[(2,1,3),(1,4,2)]),(1,[(2,1,2),(3,4,3)]),(1,[(2,1,2),(1,4,3)]),(0,[(0,2,3),(3,4,0)]),(0,[(3,2,3),(3,4,1)]),(2,[(3,1,2),(1,3,0)]),(0,[(2,2,3),(3,4,1)]),(2,[(2,1,2),(1,3,0)]),(0,[(1,2,3),(0,2,3),(3,5,0)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,6,7,9,11,13,15,17,19,21,23,25],[0,1,4,8,10,12,14,16,18,20,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768,131072,524288,2097152,8388608,33554432]
def s5_QM : List Nat := [1,2,16,256,1024,4096,16384,65536,262144,1048576,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 41 41 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,3,1,6,5,9,7,8,4,15,23,24,81,16,41],[43,46,49,50,69,42,53,99,100,13,45,48,54,71,10,14],[22,44,51,55,64,91,92,101,109,112,129,11,12,21,47,57],[59,61,70,72,73,79,85,86,90,97,106,113,115,118,121,128],[130,52,58,62,66,77,80,87,98,105,107,108,114,116,117,125],[127,133,140,141,148,149,26,27,60,65,67,68,74,76,78,82],[84,88,94,102,103,104,110,111,119,122,124,126,131,132,156,17],[18,19,20,56,63,75,83,89,93,95,96,120,123,134,139,142],[150,152,154,155,157,180,25,28,36,38,135,143,144,145,146,147],[151,153,170,171,172,185,192,199,200,207,208,210,211,212,220,221],[222,229,230,232,233,234,235,35,40,136,137,138,158,160,161,163],[175,181,183,186,187,188,190,193,194,195,196,197,198,201,202,203],[204,205,206,209,213,216,231,236,29,30,31,32,33,34,37,39],[159,162,164,165,166,167,168,169,173,174,176,177,178,179,182,184],[189,191,214,215,217,218,219,223,224,225,226,227,228,237]]
def s5_d_3 : List (List Nat) := [[Vr,Jb,Jw,Jo],[Vs,Ja,Jw,Jo],[Jb,QB,Qh,JF],[Jb,Ja,0xfc0000fcfc0000fc,Jo]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 4 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[K6,Jb,Ja,K4,Jo],[JC,J9,JV,Ja,Jc],[JC,KY,Jb,Jw,Jc],[JC,Jb,QC,J8,Jd],[JC,Jb,Ja,KQ,Jc],[KW,Jz,Jb,Jw,Jd],[KW,Jb,0xfcfc0030fcfc0030,Jd,Jc],[KW,Jb,Jw,Jd,Jo],[0x00aaaa0000aaaa00,Jb,Ja,Je,Jo],[J9,Jz,JV,Ja,Jd],[J9,JV,Ja,JF,Jo],[J9,JV,Ja,Jd,Jo],[J9,JV,Ja,Jc,Jo],[J9,JV,Ja,Jo],[J9,KH,Ja,Je,Jo],[0x00aaff0000aaff00,Jb,Ja,Je,Jo],[Q1,Jb,Ja,Kb,Jc],[Q1,Jb,JZ,Je,Jc],[Qd,Jb,Ja,K5,Jo],[Vo,Jb,Ja,Jw,Jo],[Jz,Jb,QD,Kb,Jc],[Jz,Jb,Ja,KR,Jd],[KY,Jb,0xfc00fc30fc00fc30,Jd,Jc],[KY,Jb,Jw,Jc,Jo],[0x00ffaa0000ffaa00,Jb,Ja,Je,Jo],[Q4,Jb,Ja,J8,Jd],[Q4,Jb,J0,Je,Jd],[JN,JV,Jb,Ja,JF],[JN,JV,Jb,Ja,Jd],[JN,JV,Jb,Ja,Jc],[JN,JV,Jb,Ja,Jo],[JN,Jb,QB,Je,JF],[JN,Jb,QB,Je,Jd],[JN,Jb,QB,Je,Jc],[JN,Jb,QB,Je,Jo],[JN,Jb,QC,Je,Jd],[JN,Jb,QD,Je,Jc],[JN,Jb,Ja,Je,Jo],[JN,Jb,Ja,Kb,Jc],[JN,Jb,Ja,J8,Jd],[JN,Jb,Ja,Qh,JF],[JN,Jb,Ja,Qh,Jd],[JN,Jb,Ja,Qh,Jc],[JN,Jb,Ja,Qh,Jo],[JN,Jb,Ja,Jw,JF],[JN,Jb,Ja,Jw,Jd],[JN,Jb,Ja,Jw,Jc],[JN,Jb,Ja,Jw,Jo],[JN,Jb,JZ,Je,Jc],[JN,Jb,J0,Je,Jd],[JN,Jb,Qg,Je,JF],[JN,Jb,Qg,Je,Jd],[JN,Jb,Qg,Je,Jc],[JN,Jb,Qg,Je,Jo],[Vr,Jb,Ja,Je,Jo],[Vs,Ja,Jw,Jd,Jc],[0x55ffff0055ffff00,Jb,Ja,Je,Jo],[VP,Kg,Ja,Jd,Jc],[VQ,Kf,Ja,Jd,Jc],[0xaa0000aaaa0000aa,Jb,Ja,Je,Jo],[Jb,Ja,Je,0xff0000aaff0000aa,Jo],[Jb,Ja,Je,0xff0055aaff0055aa,Jc],[Jb,Ja,Je,Jd,0xff5500aaff5500aa],[Jb,Ja,V2,Kk,Jc],[Jb,Ja,Kb,Kk,Jc],[Jb,Ja,V3,Jd,Kl],[Jb,Ja,J8,Jd,Kl],[Jb,Ja,Qh,JF,Jo],[Jb,Ja,V5,Jw,Jo],[Jb,Ja,K4,V9,Jc],[Jb,Ja,KQ,Jc,Jo],[Jb,Ja,K5,Jd,Xm],[Jb,Ja,KR,Jd,Jo],[Jb,Ja,Jw,V6,Jo],[Jb,Ja,Jw,Xa,Jo],[Jb,VZ,Je,Kk,Jc],[Jb,JZ,Je,Kk,Jc],[Jb,JZ,KR,Jd,Jc],[Jb,V0,Je,Jd,Kl],[Jb,J0,Je,Jd,Kl],[Jb,J0,KQ,Jd,Jc],[Jb,Qg,Je,JF,Jo],[Jb,KQ,Jd,Jv,Jc],[Jb,KQ,Jd,Jc,Jj],[Jb,KR,Jd,Jv,Jc],[Jb,KR,Jd,Jc,Jj],[Jb,Jw,JF,QU,Jo],[Jb,Jw,JF,Jv,Jo],[Jb,Jw,JF,Jj,Jo],[Jb,Jw,JF,Jo,QW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 4) (nx := s5_x_3) (decHints s5_P 14 [0x6c5bd8f5b08080fb,1269541707]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 90 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[Kv,KH,Ja,Je,Jd,Jc],[Kv,Jb,Ja,Je,JF,Jo],[Kv,Jb,Ja,Je,Qi,Jc],[Kv,Jb,Ja,Je,Jd,Qj],[Kv,Jb,Ja,Je,Jd,Kl],[Kv,Jb,Ja,Je,Kk,Jc],[1082331758844,Jb,Ja,Jw,Jd,Jc],[QY,Jb,Ja,Je,Kk,Jc],[JW,Jz,Jb,Ja,Je,Jo],[JW,Jz,Jb,Ja,J8,Jd],[JW,Jz,Jb,J0,Je,Jd],[JW,Vw,Jb,Ja,Jd,Jc],[JW,Kg,Ja,Je,Jd,Jo],[JW,KN,Ja,Je,Jd,Jc],[JW,KH,Ja,Je,Jd,Jc],[JW,KH,Ja,Je,Jd,Jo],[JW,Jb,Ja,Je,JF,Jo],[JW,Jb,Ja,Je,Qi,Jo],[JW,Jb,Ja,Je,Kk,Jo],[JW,Jb,Ja,V2,Jd,Jc],[JW,Jb,Ja,Kb,Jd,Jc],[JW,Jb,Ja,J8,Jd,Jc],[JW,Jb,VZ,Je,Jd,Jc],[JW,Jb,JZ,Je,Jd,Jc],[JW,Jb,J0,Je,Jd,Jc],[0x0000fc000000fc00,Jb,Ja,Jw,Jd,Jc],[K6,Jz,Jb,Ja,Jw,Jd],[K6,Jb,Ja,K4,Jd,Jc],[K6,Jb,Ja,K5,Jd,Jc],[K6,Jb,Ja,Jw,Jd,Jo],[JC,JI,Jb,Ja,Je,Jo],[JC,JI,Jb,Ja,Kb,Jc],[JC,JI,Jb,JZ,Je,Jc],[JC,J9,Jb,Ja,Je,Jc],[JC,Q1,Jb,Ja,Je,Jc],[JC,Qd,Jb,Ja,Jw,Jc],[JC,Jz,JV,Jb,Ja,Jd],[JC,Jz,JV,Jb,Ja,Jc],[JC,Jz,Jb,QC,Je,Jd],[JC,Jz,Jb,QD,Je,Jc],[JC,Jz,Jb,Ja,Je,Jo],[JC,Jz,Jb,Ja,Kb,Jc],[JC,Jz,Jb,Ja,J8,Jd],[JC,Jz,Jb,Ja,Jw,Jd],[JC,Jz,Jb,Ja,Jw,Jc],[JC,Jz,Jb,JZ,Je,Jc],[JC,Jz,Jb,J0,Je,Jd],[JC,KY,Jb,Ja,Je,Jc],[JC,JN,Jb,Ja,Je,Jc],[JC,Vu,Jb,Ja,Jd,Jc],[JC,JV,Jb,Ja,JF,Jc],[JC,JV,Jb,Ja,Jd,Jo],[JC,JV,Jb,JZ,Jd,Jc],[JC,KM,Jb,Ja,Je,Jc],[JC,Jb,Ja,Je,Kk,Jc],[JC,Jb,Ja,J8,Jd,Jc],[JC,Jb,Ja,K4,Jw,Jc],[JC,Jb,Ja,KR,Jd,Jc],[JC,Jb,Ja,Jw,JF,Jc],[JC,Jb,Ja,Jw,Jd,Jo],[JC,Jb,Ja,Ve,Jd,Jc],[JC,Jb,JZ,Jw,Jd,Jc],[JC,Jb,JZ,Ve,Jd,Jc],[JC,Jb,J0,Je,Jd,Jc],[JC,Jb,Jw,Jd,Jv,Jc],[JC,Jb,Jw,Jd,Jc,Jj],[KW,Jz,Jb,Ja,Je,Jd],[KW,Jb,Ja,Je,Jd,Jo],[KW,Jb,Jw,Jd,Jc],[Q0,Jb,Ja,Je,Jd,Kl],[JI,Vx,Jb,Ja,Jd,Jc],[JI,Kf,Ja,Je,Jc,Jo],[JI,KM,Ja,Je,Jd,Jc],[JI,KH,Ja,Je,Jd,Jc],[JI,KH,Ja,Je,Jc,Jo],[JI,Jb,Ja,Je,JF,Jo],[JI,Jb,Ja,Je,Qj,Jo],[JI,Jb,Ja,Je,Kl,Jo],[JI,Jb,Ja,Kb,Jd,Jc],[JI,Jb,Ja,V3,Jd,Jc],[JI,Jb,Ja,J8,Jd,Jc],[JI,Jb,JZ,Je,Jd,Jc],[JI,Jb,V0,Je,Jd,Jc],[JI,Jb,J0,Je,Jd,Jc],[J9,Jz,Jb,Ja,Je,Jd],[J9,JV,Ja,JF,Jd,Jc],[J9,JV,Ja,Jd,Jc],[J9,Jb,Ja,Je,JF,Jo],[J9,Jb,Ja,Je,Jd,Jo],[J9,Jb,Ja,Je,Jc,Jo],[J9,Jb,Ja,Je,Jo],[0x00fc000000fc0000,Jb,Ja,Jw,Jd,Jc],[Qd,Jb,Ja,K4,Jd,Jc],[Qd,Jb,Ja,K5,Jd,Jc],[Qd,Jb,Ja,Jw,Jc,Jo],[Vo,Jb,Ja,Jw,Jd,Jc],[Jz,Q4,Jb,Ja,Je,Jd],[Jz,JN,Jb,Ja,Je,Jd],[Jz,Vt,Jb,Ja,Jd,Jc],[Jz,JV,Jb,Ja,JF,Jd],[Jz,JV,Jb,Ja,Jc,Jo],[Jz,JV,Jb,J0,Jd,Jc],[Jz,KN,Jb,Ja,Je,Jd],[Jz,Jb,Ja,Je,Jd,Kl],[Jz,Jb,Ja,Kb,Jd,Jc],[Jz,Jb,Ja,KQ,Jd,Jc],[Jz,Jb,Ja,K5,Jw,Jd],[Jz,Jb,Ja,Jw,JF,Jd],[Jz,Jb,Ja,Jw,Jc,Jo],[Jz,Jb,Ja,Vf,Jd,Jc],[Jz,Jb,JZ,Je,Jd,Jc],[Jz,Jb,J0,Jw,Jd,Jc],[Jz,Jb,J0,Vf,Jd,Jc],[Jz,Jb,Jw,Jd,Jv,Jc],[Jz,Jb,Jw,Jd,Jc,Jj],[KY,Jb,Ja,Je,Jc,Jo],[KY,Jb,Jw,Jd,Jc],[JN,Jb,Ja,Je,JF],[JN,Jb,Ja,Je,JF,Jo],[JN,Jb,Ja,Je,Jd],[JN,Jb,Ja,Je,Jd,Jc],[JN,Jb,Ja,Je,Jd,Jo],[JN,Jb,Ja,Je,Jc],[JN,Jb,Ja,Je,Jc,Jo],[JN,Jb,Ja,Je,Jo],[0x0300ff000300ff00,Jb,Ja,Jw,Jd,Jc],[0x03ff000003ff0000,Jb,Ja,Jw,Jd,Jc],[Vt,KM,Jb,Ja,Jd,Jc],[Vu,KN,Jb,Ja,Jd,Jc],[JV,Jb,Ja,JF,Jd,Jo],[JV,Jb,Ja,JF,Jc,Jo],[JV,Jb,Ja,JF,Jo],[Vw,Jb,Ja,Jd,Kk,Jc],[Vx,Jb,Ja,Jd,Jc,Kl],[VA,Jb,Ja,Je,JF,Jo],[0x5555ff005555ff00,Jb,Ja,Je,Jd,Jo],[0x55ff550055ff5500,Jb,Ja,Je,Jc,Jo],[VP,Jb,Ja,Jd,Jc],[VQ,Jb,Ja,Jd,Jc],[VR,Jb,Ja,Je,Jo],[Kf,Jb,Ja,J8,Jd,Jc],[Kf,Jb,Ja,0xf5fff0f0f5fff0f0,Jd,Jc],[Kf,Jb,J0,Je,Jd,Jc],[Kf,Jb,0xddffccccddffcccc,Je,Jd,Jc],[KM,Jb,Ja,Je,Jc,Jo],[KM,Jb,Ja,J8,Jd,Jc],[KM,Jb,J0,Je,Jd,Jc],[Kg,Jb,Ja,Kb,Jd,Jc],[Kg,Jb,Ja,0xf5f0fff0f5f0fff0,Jd,Jc],[Kg,Jb,JZ,Je,Jd,Jc],[Kg,Jb,0xddccffccddccffcc,Je,Jd,Jc],[KN,Jb,Ja,Je,Jd,Jo],[KN,Jb,Ja,Kb,Jd,Jc],[KN,Jb,JZ,Je,Jd,Jc],[KH,Jb,Ja,Je,JF,Jo],[Jb,QC,J8,Jd,Jc],[Jb,QD,Kb,Jd,Jc],[Jb,Ja,Je,JF,QU,Jo],[Jb,Ja,Je,JF,Jv,Jo],[Jb,Ja,Je,JF,Jj,Jo],[Jb,Ja,Je,JF,Jo,QW],[Jb,Ja,Je,Qi,Jc,Jo],[Jb,Ja,Je,Qi,Jo],[Jb,Ja,Je,V7,Jc,Jo],[Jb,Ja,Je,Jd,Qj,Jo],[Jb,Ja,Je,Jd,Xf,Jo],[Jb,Ja,Je,Jd,Kl,Jo],[Jb,Ja,Je,Kk,Jc,Jo],[Jb,Ja,Je,Qj,Jo],[Jb,Ja,Kb,Jd,Jc,Jo],[Jb,Ja,J8,Jd,Jc,Jo],[Jb,Ja,V5,Jw,Jd,Jc],[Jb,Ja,K4,Jw,Jc,Jo],[Jb,Ja,KQ,Jw,Jd,Jc],[Jb,Ja,KQ,Jd,Jc],[Jb,Ja,K5,Jw,Jd,Jo],[Jb,Ja,KR,Jw,Jd,Jc],[Jb,Ja,KR,Jd,Jc],[Jb,Ja,0xfcfcfc00fcfcfc00,Jw,Jd,Jc],[Jb,Ja,Jw,JF,Jd,Jo],[Jb,Ja,Jw,JF,Jc,Jo],[Jb,Ja,Jw,JF,Jo],[Jb,Ja,Jw,V6,Jd,Jc],[Jb,Ja,Jw,Jd,V9,Jc],[Jb,Ja,Jw,Jd,Xa,Jc],[Jb,Ja,Jw,Jd,0xfffcff00fffcff00,Jc],[Jb,Ja,Jw,Jd,Jc,Xm],[Jb,Ja,Jw,Jd,Jc,0xfffffc00fffffc00],[Jb,JZ,Je,Jd,Jc,Jo],[Jb,J0,Je,Jd,Jc,Jo],[Jb,Jw,JF,Jd,QU,Jc],[Jb,Jw,JF,Jd,Jv,Jc],[Jb,Jw,JF,Jd,Jc,Jj],[Jb,Jw,Jd,Jv,Jc,Jo],[Jb,Jw,Jd,Jc,Jj,Jo],[Jb,Jw,Jd,Jc,Jo,QW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 90) (nx := s5_x_4) (decHints s5_P 370 [0x21f092f82fcc313f,0x2f1feb90f882fa2f,0x0e4f31f21fe0fa2f,0x4d84b11f4b0b2f0d,0x9b04d70fab870f4c,0xd32f6da0f6c22f7d,0xc0f80fcd6cb0f6da,0xda0fc3f5bddc3ffb,0x3049fab84c09c1fa,0xd20f010eb0e0f31f,0xf01d4c000f800f01,0x0641fa05020f4c20,0x33d00c86b05b303f,0x192ffdd2f6b0c040,0x8bd6f04fd2ff0ffd,0xb1cbb60f67c8bab9,0xf87bbb160f27c8ba,0x0ec1d0d4f88c1cd6,0xff1fd1f035d10f5d,0x09c1fb0f22fdd890,0xf0f04f3039f8b8eb,0xf8c2f00d30f204c0,0x30f0320400deb0c2,0xf2f06b314f030feb,0xac5b9c0593f09c86,0x8e2fbd02fc1f2b8d,0xd9b42f9dbcc1f01f,0xb3f12fd3fc1f030c,0xfa3f72fdb7bc0f7d,0x2100d01d062f2c52,0x2f1c7c87dbb9b60f,0x1cbeb0d0f4c012c0,0xd0f0101cbcb8ed18,0xb8ce8f7b10202d0f,0xc40f51f6d24c6c1e,0x3f18e1f28e3f50ff,0xf4bdc0dc3f3f9128,0xc2ff2f0d14f10dd4,0x41f21de4f5ddc0fb,0x40f8080f00f03f1d,0xc50f851f1c0ffccd,0x1f0f8f062fbdd1fd,0xf019f00db2f009f1,0xf412301dec029f10,0xfc30c40ffc540f51,3385135004]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 196 = s5_d_5.length := rfl
def s5_d_6 : List (List Nat) := [[Kv,JW,Jb,Ja,Je,Jd,Jc],[Kv,JI,Jb,Ja,Je,Jd,Jc],[Kv,Jb,Ja,Je,Jd,Jc],[Kv,Jb,Ja,Je,Jd,Jc,Jo],[QY,JW,Jb,Ja,Je,Jd,Jc],[QY,Jb,Ja,Je,Jd,Jc],[JW,JC,Jb,Ja,Je,Jd,Jc],[JW,Jz,Jb,Ja,Je,Jd],[JW,Jz,Jb,Ja,Je,Jd,Jc],[JW,Kg,Ja,Je,Jd,Jc],[JW,Jb,Ja,Je,JF,Jd,Jc],[JW,Jb,Ja,Je,Qi,Jd,Jc],[JW,Jb,Ja,Je,Jd,Kk,Jc],[JW,Jb,Ja,Je,Jd,Jc,Jo],[JW,Jb,Ja,Je,Jd,Jo],[K6,Jb,Ja,Jw,Jd,Jc],[JC,JI,Jb,Ja,Je,Jd,Jc],[JC,JI,Jb,Ja,Je,Jc],[JC,Jz,Jb,Ja,Je,Jd],[JC,Jz,Jb,Ja,Je,Jd,Jc],[JC,Jz,Jb,Ja,Je,Jc],[JC,JV,Jb,Ja,Jd,Jc],[JC,Qu,Jb,Ja,Je,Jd,Jc],[JC,Kf,Jb,Ja,Je,Jc],[JC,Kg,Jb,Ja,Je,Jd,Jc],[JC,KN,Jb,Ja,Je,Jd,Jc],[JC,Jb,QD,Je,Jd,Jc],[JC,Jb,Ja,JZ,Je,Jd,Jc],[JC,Jb,Ja,Je,JF,Jc],[JC,Jb,Ja,Je,Jd,Jv,Jc],[JC,Jb,Ja,Je,Jd,Jc,Jj],[JC,Jb,Ja,Je,Jd,Jc,Jo],[JC,Jb,Ja,Je,Jd,Jo],[JC,Jb,Ja,Kb,Jd,Jc],[JC,Jb,Ja,Jw,Jd,Jc],[JC,Jb,JZ,Je,Jd,Jc],[KW,Jb,Ja,Je,Jd,Jc],[Q0,JI,Jb,Ja,Je,Jd,Jc],[Q0,Jb,Ja,Je,Jd,Jc],[JI,Jz,Jb,Ja,Je,Jd,Jc],[JI,Kf,Ja,Je,Jd,Jc],[JI,Jb,Ja,Je,JF,Jd,Jc],[JI,Jb,Ja,Je,Jd,Qj,Jc],[JI,Jb,Ja,Je,Jd,Jc,Kl],[JI,Jb,Ja,Je,Jd,Jc,Jo],[JI,Jb,Ja,Je,Jc,Jo],[J9,Jb,Ja,Je,JF,Jd,Jc],[J9,Jb,Ja,Je,Jd,Jc],[Qd,Jb,Ja,Jw,Jd,Jc],[Jz,JV,Jb,Ja,Jd,Jc],[Jz,Q7,Jb,Ja,Je,Jd,Jc],[Jz,Kf,Jb,Ja,Je,Jd,Jc],[Jz,KM,Jb,Ja,Je,Jd,Jc],[Jz,Kg,Jb,Ja,Je,Jd],[Jz,Jb,QC,Je,Jd,Jc],[Jz,Jb,Ja,J0,Je,Jd,Jc],[Jz,Jb,Ja,Je,JF,Jd],[Jz,Jb,Ja,Je,Jd,Jv,Jc],[Jz,Jb,Ja,Je,Jd,Jc,Jj],[Jz,Jb,Ja,Je,Jd,Jc,Jo],[Jz,Jb,Ja,Je,Jc,Jo],[Jz,Jb,Ja,J8,Jd,Jc],[Jz,Jb,Ja,Jw,Jd,Jc],[Jz,Jb,J0,Je,Jd,Jc],[KY,Jb,Ja,Je,Jd,Jc],[JV,Jb,Ja,JF,Jd,Jc],[JV,Jb,Ja,Jd,Jc,Jo],[Q7,Jb,Ja,Je,Jd,Jc,Jo],[Qu,Jb,Ja,Je,Jd,Jc,Jo],[VA,Jb,Ja,Je,Jd,Jc,Jo],[VC,Kg,Jb,Ja,Je,Jd,Jc],[VC,Jb,Ja,Je,Jd,Jc],[VL,Kf,Jb,Ja,Je,Jd,Jc],[VL,Jb,Ja,Je,Jd,Jc],[VR,Jb,Ja,Je,Jd,Jc],[Kf,Jb,Ja,Je,Jd,Jc,Xn],[Kf,Jb,Ja,Je,Jd,Jc,Jo],[Kf,Jb,Ja,Je,Jc,Jo],[KM,Jb,Ja,Je,Jd,Jc],[Kg,Jb,Ja,Je,Jd,Xe,Jc],[Kg,Jb,Ja,Je,Jd,Jc,Jo],[Kg,Jb,Ja,Je,Jd,Jo],[KN,Jb,Ja,Je,Jd,Jc],[KH,Jb,Ja,Je,Jd,Jc],[KH,Jb,Ja,Je,Jd,Jc,Jo],[Jb,0xcc00ff00cc00ff00,Ja,Je,Jd,Jc],[Jb,Ja,0xccff0000ccff0000,Je,Jd,Jc],[Jb,Ja,Je,JF,Jd,QU,Jc],[Jb,Ja,Je,JF,Jd,Jv,Jc],[Jb,Ja,Je,JF,Jd,Jc,Jj],[Jb,Ja,Je,JF,Jd,Jc,Jo],[Jb,Ja,Je,JF,Jd,Jo],[Jb,Ja,Je,JF,Jc,Jo],[Jb,Ja,Je,JF,Jo],[Jb,Ja,Je,Qi,Jd,Jc],[Jb,Ja,Je,V7,Jd,Jc],[Jb,Ja,Je,Jd,Kk,Jc],[Jb,Ja,Je,Jd,0xff33ff00ff33ff00,Jc],[Jb,Ja,Je,Jd,Qj,Jc],[Jb,Ja,Je,Jd,Xe,Jc],[Jb,Ja,Je,Jd,Xf,Jc],[Jb,Ja,Je,Jd,Jv,Jc,Jo],[Jb,Ja,Je,Jd,Jc,Kl],[Jb,Ja,Je,Jd,Jc,0xffff3300ffff3300],[Jb,Ja,Je,Jd,Jc,Xn],[Jb,Ja,Je,Jd,Jc,Jj,Jo],[Jb,Ja,Je,Jd,Jc,Jo,QW],[Jb,Ja,Kb,Jd,Jc],[Jb,Ja,J8,Jd,Jc],[Jb,Ja,K4,Jw,Jd,Jc],[Jb,Ja,K5,Jw,Jd,Jc],[Jb,Ja,Jw,JF,Jd,Jc],[Jb,Ja,Jw,Jd,Jc,Jo],[Jb,JZ,Je,Jd,Jc],[Jb,J0,Je,Jd,Jc],[Jb,Jw,Jd,Jv,Jc],[Jb,Jw,Jd,Jc,Jj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 196) (nx := s5_x_5) (decHints s5_P 1112 [0xfb11f55b6b8c42bf,0xf34fb6b0b0134b6c,0x1f93f1cab4be5ff5,0x21b024021b20c39d,0x96d9c1c32e3f3243,0x7b0b8b7c521f6f63,0xbb77b1980fe1f653,0x26b0c70f55b24d51,0xb3238ff5f5d60f0b,0xf70f5d2bb7b4d8cb,0xf9b043f7b583f348,0x3f043fcaf3ddaf90,0xf1f7d9b002f43f04,0xd6a3f2c29d2fe2f6,0x07f241232c1b8d49,0x2bb3fadc0f05f27f,0x25f555f37f52fa0f,0xc3f2b15cf3f4a2f1,0x72f2b42fb0fcd47f,0x40d3f40dd1bbd32f,0xfa0fbcac423bc6ac,0x4232323241030332,0xf23131a7fb7f3412,0x241ddb5f1bc7f4d7,0xf2432e4f08f20424,0x13b20cc282fa04b0,0x0e0f6a030cb12fac,0xf366f62f2fd43a03,0x323bb5f212b23b06,0x02c7f1b2bdb2cbc2,0x8ddd06f25c08f4c2,0xcc90f4082f442fcc,0x3db6cbaaf9afd0f0,0xbcb22fedfd4e0f24,0x2a202d7f42bd52fd,0x404cd92f9dd3f66f,0x01f0404dc04014a0,0xf3904f14f00f3f0f,0x51310b015010b1b2,0x30ff2f00f3115f31,0x1f46c121f42ec739,0xf20fc2f1b1fbb2f3,0xc21f11fec3168fe5,0x0f388f31f20f1ec2,0x0f41f12f103f2c41,0x251fc6f6124c6f64,0x41f12f13f50ffc61,0xf3d0bf23f61f063f,0x61f63f063f063fea,0x034f0b22ff4f24fa,0x51671f381f5044f5,0x030332fa0f81f71f,0x97f1323267f77f32,0x315134fa5f0b87f5,0xf105152151313131,0xfa05ad15131d4ff7,0x1f71f23b1054f164,0x0f174f53a03091f4,0x16f376f84f6a030f,0xf1313ba5f122b13b,0x0187f0b2ba1f7b81,0xb34f16f12df7feb1,0x23f5064f5b3f54f8,0xa1f8af7af35f054f,0x5f84f574f15691f3,0x1bd52fa1f91ff1f4,0xc44f76f1a10197f5,0x0515a0505c0f65f7,0x06162f33f050594f,0x71f4ac51f03f6909,0xc71fac95f85f75f5,0x95f85f75f3909033,0x2305bc481f581fbc,0x5af6af57f3031304,0x24321b024021b131,0x5010b2323af4af31,0x6526121525310b01,0xec2ec523212a4f12,0x51230af512a4f123,0x5100f5130b0b9f0b,0xb1bb41312172fa5f,0x213f9f421a4f213b,0xf1c4243410c9f1b4,0x32313c4f34b05fb5,0xc4f32318c11f3c4f,0x0204e7f4b383f10f,0x3a0150105140243a,0x5f4086f18f3b8f21,0xf21237fd5f5096fc,0x5f83b36f21f8fc75,0x850f85f127f69f2c,0xf79f1d5f83b46f4d,0x0f8a4f195f3b8247,0xf856f3babe7f13f4,0xf59f3b57f28f8118,0x8f38f21232689f17,0x30d9f0b5258f5264,0x62310316e3ff5f6b,0x10101388f68f1261,0x5f03a6f178f41623,0x0e9f1b40301f78fc,0x01320fb32615fe5f,0x5f03b6f213201013,0x8f03c8f0333f58fd,0xf1b21af0301f33f2,0x025f06f206da7fd2,0x0f0b130feb67f2af,0x73f073ff3f16f108,0xf26f061f73f073f0,0x8f02f61fa9f90f1b,0xf053f053f053fed9,0x9f23ffaf26f09b53,0x031645fa8f9b24f9,0x6f026f96f86f6b8f,0x6f46f36f591f4cbe,0xb6f3a6f3c391fcb5,0x7da8ff4f98f30c8f,0xb56f46f36f3d0baf,0xf420adb4a1f5a1fd,0xa55f66f209cb7fe2,0xf10e1f51f2f577f0,0x0fa6f86f307a2f76,0xdb6f96f07dc074fe,961512703]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_x_6 := toC16 s5_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_6 : 117 = s5_d_6.length := rfl
def s5_d_7 : List (List Nat) := [[JW,Jb,Ja,Je,Jd,Jc],[JC,Jb,Ja,Je,Jd,Jc],[JI,Jb,Ja,Je,Jd,Jc],[Jz,Jb,Ja,Je,Jd,Jc],[JV,Jb,Ja,Jd,Jc],[Q7,Jb,Ja,Je,Jd,Jc],[Qu,Jb,Ja,Je,Jd,Jc],[Kf,Jb,Ja,Je,Jd,Jc],[Kg,Jb,Ja,Je,Jd,Jc],[Jb,Ja,Je,JF,Jd,Jc],[Jb,Ja,Je,Jd,Jv,Jc],[Jb,Ja,Je,Jd,Jc,Jj],[Jb,Ja,Je,Jd,Jc,Jo],[Jb,Ja,Jw,Jd,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_7 : LevelN true s5_T 7 s5_d_7 := levelStep_fast (nl := 117) (nx := s5_x_6) (decHints s5_P 338 [0xf6fbb6bfb98b717f,0x7c978bf4f60f5b4b,0x0f46b20c7b3d8c1c,0x0274f022f02f14f9,0x9b291f12f5c7f1f4,0x280f5c43c9d8db1f,0xf5c3de1f70f4d49c,0xb25c93f2c427d4a3,0x92b76d5dd1f9d8d9,0xf5bab05f52fad32f,0xcdbd42f972b34fb3,0xfd3f5ad1b0f70f4d,0xf50184f0a2ff3fd2,0xcccdba1f82f2d7e3,0xf5bcdd2d5b1fed13,0x92f2d0c7b572f1b0,0xdbed12d1cbacd0f5,0xfd7973c6d5dd1fcc,0x1f15f030dd80ff0f,0xf07ac01f20707075,0x3fdc107070703f07,0xb25f21f10f292b79,0xf31f292b711f00f6,0x4f10f198b7bc9c20,0x198b7ecc2fad71f0,0xb1f672fe1fe2f30f,0xf6262fc0f610f1fd,0x40f664fb1f7c6142,0xb1f150f62fc60160,0x23f13f2ded15c9b2,0x3f07ed19b224f61f,0xd0f7d44ffc307073,0x070794f07a0f81f0,0xe0fe6fcb2c35f50f,0xdbd320f31ff0f3c3,0x2f41f8c1ce2f30fc,0x1f44f365f3c5b6cf,0xc0b2f3045fdc35f0,0xd8d24f61f23f13f3,0xd5c8dcc2ddbccdb9,0x3f054f94f33f7979,0xa3f65f64f83f55fc,2351]) s5_cfg s5_l_6 s5_n_6 rfl (by decide +kernel)
def s5_x_7 := toC16 s5_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_7 : 14 = s5_d_7.length := rfl
def s5_d_8 : List (List Nat) := [[Jb,Ja,Je,Jd,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_8 : LevelN true s5_T 8 s5_d_8 := levelStep_fast (nl := 14) (nx := s5_x_7) (decHints s5_P 21 [0xb7b5b90cfbb4f78c,0x3d60f6b7c71cb4f4,0x000006cabbb8bb4f]) s5_cfg s5_l_7 s5_n_7 rfl (by decide +kernel)
def s5_x_8 := toC16 s5_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_8 : 1 = s5_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 9 := lowSearch s5_B s5_l_8 (by decide +kernel)

def s6_T : Nat := 0x3efc3efc3efc3efc
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(43690,5,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192]
def s6_QM : List Nat := [1,2,256,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1]]
def s6_d_5 : List (List Nat) := [[Jb,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [1]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 1 = s6_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 0xeac8eac8eac8eac8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s7_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[Jb,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0x6666666666666666
def s8_R : List Nat := [0,1]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4]
def s8_QM : List Nat := [1,8]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_2 : 1 = s8_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 0x0eeaeee00eeaeee0
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (572662306,5,[2,3,4],false) := mkSlice (w := 1) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (2290649224,5,[2,3,4],false) := mkSlice (w := 3) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (16711935,4,[0,2,1,4],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (252645135,4,[0,3,1,4],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_6 : SliceProp true s9_R s9_T (1145307136,3,[2,3],false) := mkSlice (w := 18) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(858993459,6,[0,2,3,4],false),(3435973836,6,[0,2,3,4],false),(572662306,5,[2,3,4],false),(2290649224,5,[2,3,4],false),(16711935,4,[0,2,1,4],false),(252645135,4,[0,3,1,4],false),(1145307136,3,[2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,s9_s_1,s9_s_2,s9_s_3,s9_s_4,s9_s_5,s9_s_6,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(5,[]),(4,[]),(2,[(1,0,1)]),(3,[]),(2,[(3,0,1)]),(2,[(2,0,1)]),(0,[(0,1,2),(1,1,2)]),(1,[(0,1,2),(1,1,2)]),(2,[(0,0,1)]),(0,[(3,1,2),(3,4,3)]),(1,[(3,1,2),(3,4,3)]),(0,[(2,1,2),(3,4,3)]),(1,[(2,1,2),(3,4,3)]),(1,[(1,1,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[5,6,7,9,10,11,13,14,15,17,19,21,22,23,25,26,27],[0,1,2,3,4,8,12,16,18,20,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [32,64,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728]
def s9_QM : List Nat := [1,2,4,8,16,256,4096,65536,262144,1048576,16777216,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 15 15 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,0,2,15,16,18,3,17,19,20,21,23,5,6,8,22],[24,28,4,7,9,10,11,12,13,14,25,26,27,29,30,31],[32,33,34,35]]
def s9_d_3 : List (List Nat) := [[Jb,Ja,0xf00f0000f00f0000,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 1 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[Jz,Jb,Ja,QR,Jh],[Qr,Jb,Ja,JF,Jh],[Vy,Jb,Ja,Jh,Jc],[Vz,Jb,Ja,Jh,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 1) (nx := s9_x_3) (decHints s9_P 2 [52]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 4 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[0x000f0000000f0000,Jb,Ja,Je,Jd,Jc],[JH,Qr,Jb,Ja,Jd,Jc],[Jz,QJ,Jb,Ja,Je,Jc],[Jz,Jb,Ja,QR,Je,Jd],[Jz,Jb,Ja,Je,Jh,Jc],[Qr,Jb,Ja,Je,JF,Jd],[Qr,Jb,Ja,Jd,Jh,Jc],[Vz,Jb,Ja,Je,Jd,Jc],[Jb,Ja,QE,Jh,Jc],[Jb,Ja,QR,Jd,Jh,Jc],[Jb,Ja,Je,V4,Jd],[Jb,Ja,Je,V4,Jd,Jc],[Jb,Ja,Je,J8,Jd,Jc],[Jb,Ja,Je,JF,Jh,Jc],[Jb,Ja,Je,Jd,Xb],[Jb,Ja,Je,Jd,Xb,Jc],[Jb,Ja,Je,Jd,0xff0fff00ff0fff00,Jc],[Jb,Ja,Je,Jd,0xfff00000fff00000,Jc],[Jb,Ja,Je,Jd,0xfff0f0f0fff0f0f0,Jc],[Jb,Ja,Je,Jd,0xfff0ff00fff0ff00,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 4) (nx := s9_x_4) (decHints s9_P 26 [0x8b3b542430321618,0xcbdb42abbb35703b,0]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 20 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[JH,Jb,Ja,Je,Jd,Jc],[Jz,Jb,Ja,Je,Jd,Jc],[QJ,Jb,Ja,Je,Jd,Jc],[Qr,Jb,Ja,Je,Jd,Jc],[Jb,Ja,QE,Je,Jd,Jc],[Jb,Ja,QR,Je,Jd,Jc],[Jb,Ja,Je,JF,Jd,Jc],[Jb,Ja,Je,Jd,Jh,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 20) (nx := s9_x_5) (decHints s9_P 94 [0x02b2c3c010602b8c,0x1257812131c01402,0x2021bfb0c212621b,0x09b9104a1034c217,0xb1027c010b204b12,0x12916b26c0510105,0x6b0a5b200b20eb62,202184]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_6 : 8 = s9_d_6.length := rfl
def s9_d_7 : List (List Nat) := [[Jb,Ja,Je,Jd,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 8) (nx := s9_x_6) (decHints s9_P 11 [0x004a519734b87b0b]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_7 : 1 = s9_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 0x0eeeeef00eeeeef0
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1431655765,7,[1,2,3,4],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(1431655765,7,[1,2,3,4],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[4,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,25,26,27],[0,1,2,3,8,12,16,20,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,32,64,128,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728]
def s10_QM : List Nat := [1,2,4,8,256,4096,65536,1048576,16777216,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1]]
def s10_d_7 : List (List Nat) := [[Jb,Ja,Je,Jd,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1]) s10_cfg (LevelN_nil true s10_T 6) rfl rfl (by decide +kernel)
def s10_x_7 := toC16 s10_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_7 : 1 = s10_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 0x1ffa1ffa1ffa1ffa
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(13107,5,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096]
def s11_QM : List Nat := [1,4,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1]]
def s11_d_5 : List (List Nat) := [[Jb,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 1 = s11_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 0x1ffe1ffe1ffe1ffe
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(21845,5,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_s_0,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12],[0,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096]
def s12_QM : List Nat := [1,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 15 12 4 16 (ofL [18764998447377]) (ofL [281474976710655]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1]]
def s12_d_5 : List (List Nat) := [[Jb,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [1]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 0x03ffffec03ffffec
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (858993459,6,[0,3,4,2],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (84215045,5,[1,3,4],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (168430090,5,[1,3,4],false) := mkSlice (w := 1) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (572662306,5,[2,3,4],false) := mkSlice (w := 1) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (269488144,3,[3,4],false) := mkSlice (w := 4) s13_B s8_B s8_L (by decide +kernel)
def s13_Z : List SliceD := [(858993459,6,[0,3,4,2],false),(1431655765,6,[1,2,3,4],false),(2863311530,6,[1,2,3,4],false),(84215045,5,[1,3,4],false),(168430090,5,[1,3,4],false),(572662306,5,[2,3,4],false),(269488144,3,[3,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_s_0,s13_s_1,s13_s_2,s13_s_3,s13_s_4,s13_s_5,s13_s_6,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(4,[]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(2,1,2)]),(2,[(0,2,3),(1,2,3)]),(3,[(1,1,2)]),(3,[(3,1,2),(1,3,0)]),(3,[(2,1,2),(1,3,0)]),(5,[]),(3,[(3,1,2)]),(3,[(2,1,2)]),(1,[(0,2,3),(1,2,3)]),(3,[(0,1,2)]),(2,[(3,2,3),(1,4,0)]),(2,[(2,2,3),(1,4,0)]),(2,[(1,2,3)]),(0,[(0,1,2),(1,1,2)]),(2,[(3,2,3)]),(2,[(2,2,3)]),(0,[(1,1,2)]),(2,[(0,2,3)]),(3,[]),(2,[(3,2,3),(1,4,1)]),(2,[(3,2,3),(1,4,0),(1,5,1)]),(2,[(2,2,3),(1,4,1)]),(2,[(2,2,3),(1,4,0),(1,5,1)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],[0,1,4,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432]
def s13_QM : List Nat := [1,2,16,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 27 27 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[1,5,6,30,33,0,27,28,29,34,7,8,10,11,12,13],[3,4,14,15,16,18,19,21,31,36,37,2,38,39,9,22],[32,35,17,20,23,24,25,26,40,41,42]]
def s13_d_3 : List (List Nat) := [[Jb,Qg,Je,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[JC,Jb,J0,Je,Jd],[Jz,Jb,JZ,Je,Jc],[JN,Jb,Ja,Je,JF],[JN,Jb,Ja,Je,Jd],[JN,Jb,Ja,Je,Jc],[JN,Jb,Ja,Je,Jo],[Jb,JZ,Je,JF,Jc],[Jb,JZ,Kb,Jd,Jc],[Jb,JZ,Ve,Jd,Jc],[Jb,J0,Je,JF,Jd],[Jb,J0,J8,Jd,Jc],[Jb,J0,Vf,Jd,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 4 [11324519]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 12 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[JC,Jz,Jb,Ja,Je,Jd],[JC,Jz,Jb,Ja,Je,Jc],[JC,Jb,Ja,Je,JF,Jc],[JC,Jb,Ja,Je,Jd,Jo],[JC,Jb,Ja,Kb,Jd,Jc],[JC,Jb,JZ,Je,Jd,Jc],[Jz,Jb,Ja,Je,JF,Jd],[Jz,Jb,Ja,Je,Jc,Jo],[Jz,Jb,Ja,J8,Jd,Jc],[Jz,Jb,J0,Je,Jd,Jc],[Jb,Ja,Je,JF,Jd,Jo],[Jb,Ja,Je,JF,Jc,Jo],[Jb,Ja,Je,JF,Jo],[Jb,JZ,Je,Jd,Jc],[Jb,J0,Je,Jd,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 12) (nx := s13_x_4) (decHints s13_P 62 [0x8b095bc147db632c,0x0fb59c1eb40b950b,0x3b133b1ebafb5a7b,0x5c87c3b13b13b1db,0x746c0b8b0b8b0b8b,0x006eb1ca7ba7ba7b]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 15 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[JC,Jb,Ja,Je,Jd,Jc],[Jz,Jb,Ja,Je,Jd,Jc],[Jb,Ja,Je,JF,Jd,Jc],[Jb,Ja,Je,Jd,Jc,Jo]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 15) (nx := s13_x_5) (decHints s13_P 87 [0x5db0dc5c6b2bbbfc,0xb2bbb2bbb230c82b,0xb5b1bab76386b2bb,0xab0c4291b56c0ece,0x76945b1bab1bab1b,0x4bcb4bcb4bcb4bcb,0x2c1cfb5b46b84b0c,0x8c29b29b29b29b48,0x036b95b932c1cfb2]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 4 = s13_d_6.length := rfl
def s13_d_7 : List (List Nat) := [[Jb,Ja,Je,Jd,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 4) (nx := s13_x_6) (decHints s13_P 12 [0x63803c4c04c03cdb,7]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 1 = s13_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 0xeeeefaf0eeeefaf0
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (252645135,4,[0,4,1,3],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (3342387,3,[0,2,4],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (1426085120,3,[1,2,4],false) := mkSlice (w := 8) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(252645135,4,[0,4,1,3],false),(3342387,3,[0,2,4],false),(1426085120,3,[1,2,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_s_0,s14_s_1,s14_s_2,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[4,5,6,7,9,11,12,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,8,10,16,20,24,28])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,32,64,128,512,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s14_QM : List Nat := [1,2,4,8,256,1024,65536,1048576,16777216,268435456]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 3 3 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[3,0,1,4,2,5]]
def s14_d_3 : List (List Nat) := [[Qu,Jb,Jd,Xp]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_3 : 1 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[Qu,Jb,Je,Jd,Jc],[Jb,Ja,Jd,Jc,Xp]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 1) (nx := s14_x_3) (decHints s14_P 3 [3]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 2 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[Jb,Ja,Je,Jd,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 2) (nx := s14_x_4) (decHints s14_P 8 [557056533]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 1 = s14_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 0x0aac0aac0aac0aac
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (52428,4,[2,3,0],true) := mkSlice (w := 2) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (255,3,[0,1,2],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (8738,3,[2,3],false) := mkSlice (w := 1) s15_B s8_B s8_L (by decide +kernel)
def s15_Z : List SliceD := [(52428,4,[2,3,0],true),(255,3,[0,1,2],false),(3855,3,[0,1,3],false),(8738,3,[2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_s_0,s15_s_1,s15_s_2,s15_s_3,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,7,9,11],[0,1,4,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,128,512,2048]
def s15_QM : List Nat := [1,2,16,64,256,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,2,1,4,5,3]]
def s15_d_3 : List (List Nat) := [[Jy,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[Jb,Ja,Je,Jd,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 6 [2101300]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 1 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[Jb,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 1) (nx := s15_x_4) (decHints s15_P 9 [22313763076]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 1 = s15_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def stop_T : Nat := 0x555f444cffeaddc8
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,9,[1,3,2,0,5],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214294589695,8,[1,4,0,5,2],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085102592571150095,8,[1,4,3,0,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446462603027742720,8,[1,3,2,0,5],false) := mkSlice (w := 16) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (16557098929935,7,[1,3,0,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (217020518514230019,7,[4,3,0,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4294967295,6,[1,4,3,2,0],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6148914691236517205,6,[1,4,3,2,5],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (71776119077928960,6,[1,0,5,2],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3472328296227680304,6,[4,3,0,5],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (14757170082422194176,6,[2,3,0,5],false) := mkSlice (w := 18) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (876173328588,5,[0,2,5],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (13245679143948,5,[0,3,5],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (57420895262343168,5,[0,2,5],false) := mkSlice (w := 18) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (217017207094444032,5,[0,3,5],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (23925738098196565,4,[1,5,4,2],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (16492674420480,4,[0,5,1],true) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (263882790727680,4,[0,5,1],true) := mkSlice (w := 12) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (216176080698999552,4,[0,5,4],true) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (3458817291183992832,4,[0,5,4],true) := mkSlice (w := 12) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (3855,3,[1,3,0],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (50529027,3,[4,3,0],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (808464432,3,[4,3,0],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (5519032976645,3,[1,3,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (72340172838076673,3,[4,3,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1157442765409226768,3,[4,3,5],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (13510798885257216,3,[0,5],false) := mkSlice (w := 20) stop_B s8_B s8_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,9,[1,3,2,0,5],false),(71777214294589695,8,[1,4,0,5,2],false),(1085102592571150095,8,[1,4,3,0,5],false),(18446462603027742720,8,[1,3,2,0,5],false),(16557098929935,7,[1,3,0,5],false),(217020518514230019,7,[4,3,0,5],false),(4294967295,6,[1,4,3,2,0],false),(6148914691236517205,6,[1,4,3,2,5],false),(71776119077928960,6,[1,0,5,2],false),(3472328296227680304,6,[4,3,0,5],false),(14757170082422194176,6,[2,3,0,5],false),(876173328588,5,[0,2,5],false),(13245679143948,5,[0,3,5],false),(57420895262343168,5,[0,2,5],false),(217017207094444032,5,[0,3,5],false),(16711935,4,[0,1,2,4],false),(23925738098196565,4,[1,5,4,2],false),(16492674420480,4,[0,5,1],true),(263882790727680,4,[0,5,1],true),(216176080698999552,4,[0,5,4],true),(3458817291183992832,4,[0,5,4],true),(3855,3,[1,3,0],false),(50529027,3,[4,3,0],false),(808464432,3,[4,3,0],false),(5519032976645,3,[1,3,5],false),(72340172838076673,3,[4,3,5],false),(1157442765409226768,3,[4,3,5],false),(13510798885257216,3,[0,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,stop_s_24,stop_s_25,stop_s_26,stop_s_27,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(20,[]),(23,[]),(13,[]),(26,[]),(17,[]),(27,[]),(11,[(1,0,2)]),(16,[]),(21,[]),(5,[(1,2,3)]),(6,[]),(7,[]),(15,[]),(9,[(1,2,3)]),(9,[]),(11,[(2,0,2)]),(11,[(0,0,2),(1,0,2)]),(11,[(3,0,2)]),(24,[]),(3,[(0,3,4),(1,3,4)]),(11,[(0,0,2)]),(1,[(1,2,3)]),(4,[]),(0,[(1,3,4),(0,3,4),(3,6,5)]),(5,[(3,2,3)]),(5,[(2,2,3)]),(5,[(0,2,3),(1,2,3),(3,4,5)]),(5,[(1,2,3),(0,4,0)]),(5,[(0,2,3),(1,2,3)]),(1,[(3,2,3)]),(1,[(2,2,3)]),(8,[(2,1,2)]),(8,[(3,1,2)]),(7,[(1,2,4)]),(5,[(1,2,3),(2,4,0)]),(1,[(0,2,3),(1,2,3),(2,6,1)]),(1,[(0,2,3),(1,2,3)]),(5,[(0,2,3)]),(1,[]),(3,[(1,3,4)]),(1,[(1,2,3),(2,5,1)]),(1,[(0,2,3),(1,2,3),(3,5,6)]),(1,[(3,2,3),(3,5,4)]),(1,[(2,2,3),(3,5,4)]),(6,[(1,2,4)]),(0,[(0,3,4),(1,3,4)]),(11,[(2,0,2),(3,3,1)]),(11,[(3,0,2),(3,3,1)]),(6,[(3,1,4)]),(22,[]),(0,[(2,3,4),(3,3,4)]),(18,[]),(3,[(1,3,4),(0,3,4),(3,6,5)]),(25,[]),(5,[(0,2,3),(1,2,3),(2,5,0)]),(10,[(1,2,3)]),(0,[(1,3,4),(0,3,4),(3,6,5),(1,7,1)]),(5,[(1,2,3),(3,4,1)]),(1,[(1,2,3),(0,2,3),(3,6,5),(3,7,4)]),(7,[(3,1,4)]),(1,[(0,2,3)]),(19,[]),(5,[(3,2,3),(3,4,1)]),(5,[(2,2,3),(3,4,1)]),(10,[(0,2,3),(1,2,3)]),(3,[(2,3,4)]),(0,[(2,3,4),(1,5,1)]),(3,[(3,3,4)]),(0,[(3,3,4),(1,5,1)]),(5,[]),(5,[(2,1,3)]),(5,[(2,1,2)]),(5,[(2,1,3),(1,2,3)]),(5,[(2,1,2),(1,2,3)]),(3,[(3,3,4),(1,3,4)]),(3,[(2,3,4),(1,3,4)]),(5,[(0,2,3),(1,2,3),(0,5,0)]),(3,[(0,3,4)]),(9,[(1,2,3),(0,4,0)]),(3,[]),(0,[(0,3,4),(1,1,2),(1,3,4)]),(5,[(1,2,3),(0,2,3),(3,5,4),(3,6,1)]),(14,[(2,0,2)]),(1,[(1,2,3),(0,5,4)]),(0,[(1,1,2),(1,3,4)]),(0,[(1,3,4),(0,3,4),(3,6,5),(1,7,2)]),(1,[(0,3,4),(1,2,3)]),(1,[(0,2,4),(1,2,3)]),(3,[(3,3,4),(1,1,2),(3,5,6)]),(3,[(2,3,4),(1,1,2),(3,5,6)]),(0,[(0,3,4),(1,3,4),(3,5,6),(3,7,1)]),(5,[(2,1,3),(1,4,2)]),(5,[(2,1,2),(1,4,3)]),(5,[(1,2,3),(0,2,3),(3,5,1)]),(6,[(3,1,4),(1,2,4)]),(3,[(2,3,4),(1,5,1)]),(0,[(3,1,2),(1,3,4)]),(3,[(3,3,4),(1,5,1)]),(1,[(0,2,4),(1,5,3)]),(3,[(3,3,4),(1,5,2)]),(3,[(2,3,4),(1,5,2)]),(0,[(3,1,3),(1,5,4)]),(0,[(3,1,4),(1,5,3)]),(1,[(0,3,4)]),(1,[(0,2,4)]),(1,[(1,2,3),(3,5,4)]),(1,[(0,3,4),(1,5,2)]),(5,[(2,1,3),(3,2,3)]),(5,[(2,2,3),(2,1,2)]),(0,[(1,3,4),(1,5,1)]),(5,[(1,2,3),(0,4,1)]),(1,[(3,2,4),(0,3,4),(1,2,3)]),(1,[(3,3,4),(0,2,4),(1,2,3)]),(3,[(0,3,4),(1,1,2)]),(0,[(1,1,2),(1,3,4),(0,3,4),(3,7,6)]),(0,[(1,3,4),(1,1,2),(1,5,1)]),(0,[(1,3,4),(0,3,4),(1,5,1)]),(0,[(0,3,4),(1,1,2),(1,3,4),(1,7,1)]),(14,[(3,0,2)]),(1,[(3,2,4),(0,3,4)]),(1,[(3,3,4),(0,2,4)]),(12,[(2,0,2)]),(0,[(2,3,4),(3,3,4),(1,6,1)]),(0,[(1,1,2),(1,3,4),(2,5,6)]),(1,[(3,3,4),(1,2,3)]),(1,[(3,2,4),(1,2,3)]),(0,[(1,3,4),(2,5,1)]),(3,[(1,1,4),(2,3,4),(1,1,2),(3,6,7)]),(0,[(0,3,4),(1,3,4),(2,6,1)]),(3,[(0,3,4),(1,3,4),(3,5,6),(1,7,1)]),(0,[(3,3,4),(2,3,4),(1,6,1)]),(3,[(1,1,3),(3,3,4),(1,1,2),(3,6,7)]),(0,[(1,3,4)]),(0,[(3,3,4),(1,3,4)]),(12,[(3,0,2)]),(0,[(2,3,4),(1,3,4)]),(1,[(3,3,4)]),(0,[(1,3,4),(1,1,4),(2,6,3)]),(5,[(0,1,3),(1,2,3)]),(5,[(0,1,2),(1,2,3)]),(0,[(1,1,2),(1,3,4),(1,1,4),(2,7,3)]),(0,[(1,3,4),(0,3,4),(3,6,5),(1,1,2),(3,7,8)]),(3,[(0,3,4),(3,3,4)]),(0,[(3,1,2),(0,3,4),(1,3,4)]),(3,[(2,3,4),(0,3,4)]),(7,[(3,1,4),(1,2,4)]),(1,[(3,2,4)]),(0,[(1,3,4),(1,1,3),(2,6,4)]),(0,[(1,1,2),(1,3,4),(1,1,3),(2,7,4)]),(0,[(1,3,4),(0,3,4),(1,5,1),(3,6,7)]),(0,[(1,1,2),(1,3,4),(0,3,4),(1,6,1),(3,7,8)]),(0,[(3,3,4)]),(0,[(0,3,4)]),(0,[(2,3,4)]),(3,[(1,3,4),(3,5,0)]),(12,[]),(2,[(2,2,4),(0,2,3)]),(0,[(1,1,4),(0,5,3)]),(5,[(0,1,3)]),(2,[(0,2,3)]),(0,[(2,3,4),(3,3,4),(1,5,6)]),(0,[(2,3,4),(3,5,2),(3,5,1)]),(0,[(3,1,4),(1,3,4)]),(0,[(1,3,4),(1,1,4)]),(14,[(2,0,2),(1,3,1)]),(3,[(1,1,2),(1,3,4)]),(0,[(1,1,2),(1,3,4),(0,5,6)]),(0,[(1,1,2),(1,3,4),(2,5,4)]),(0,[(1,1,2),(1,3,4),(0,5,4)]),(0,[(1,1,2),(1,3,4),(1,1,4)]),(0,[(1,1,2),(1,3,4),(0,5,3)]),(2,[(2,2,4),(0,2,3),(1,3,4)]),(0,[(1,1,2),(1,3,4),(2,5,3)]),(0,[(1,3,4),(0,5,0)]),(10,[(1,2,3),(1,0,1)]),(3,[(3,3,4),(1,5,1),(1,2,6)]),(3,[(2,3,4),(3,3,4)]),(3,[(2,3,4),(1,5,1),(1,2,6)]),(0,[(2,3,4),(3,3,4),(1,3,4)]),(0,[(0,3,4),(1,1,4)]),(5,[(0,2,3),(3,4,1)]),(3,[(0,3,4),(1,1,2),(1,1,4)]),(0,[(0,3,4),(1,3,4),(1,1,4)]),(3,[(0,3,4),(1,1,2),(1,3,4)]),(0,[(1,1,2),(1,3,4),(0,3,4),(3,7,5)]),(10,[(0,2,3),(1,0,1),(1,2,3)]),(3,[(0,3,4),(1,5,1)]),(3,[(1,1,2),(0,3,4),(1,6,1)]),(0,[(0,3,4),(1,5,1),(1,3,4)]),(0,[(1,3,4),(1,1,4),(0,6,3)]),(0,[(3,3,4),(3,5,2),(3,5,1)]),(0,[(1,3,4),(3,3,4),(1,6,1)]),(0,[(3,1,3),(1,3,4)]),(0,[(1,1,3),(0,5,4)]),(2,[(2,2,3),(0,2,4)]),(0,[(1,3,4),(1,1,3),(0,6,4)]),(0,[(1,3,4),(2,3,4),(1,6,1)]),(0,[(1,1,3),(1,1,2),(1,3,4)]),(2,[(2,2,3),(0,2,4),(1,3,4)]),(0,[(1,1,3),(1,3,4)]),(3,[(0,3,4),(1,1,3)]),(3,[(0,3,4),(1,1,3),(1,1,2)]),(0,[(0,3,4),(1,1,3),(1,3,4)]),(14,[(3,0,2),(1,3,1)]),(0,[(1,1,4),(2,5,3),(1,1,2),(3,6,7)]),(0,[(3,3,4),(1,1,4)]),(1,[(3,3,4),(3,2,3)]),(0,[(3,1,4),(2,3,4)]),(1,[(3,2,4),(1,5,3)]),(1,[(2,2,3),(3,2,4)]),(0,[(1,1,4),(2,3,4),(1,1,2),(3,6,7)]),(0,[(2,3,4),(3,3,4),(3,6,1)]),(0,[(2,3,4),(3,3,4),(1,5,6),(3,6,1)]),(0,[(2,3,4),(3,3,4),(1,5,6),(1,6,1)]),(0,[(2,3,4),(3,3,4),(3,5,1)]),(0,[(2,3,4),(3,3,4),(1,5,6),(3,5,1)]),(0,[(2,3,4),(3,3,4),(1,5,6),(1,5,1)]),(0,[(2,3,4),(3,5,1)]),(3,[(1,3,4),(2,5,1)]),(0,[(1,3,4),(2,5,2)]),(0,[(1,3,4),(1,5,2)]),(0,[(3,2,4),(1,3,4)]),(0,[(1,3,4),(1,2,4)]),(0,[(1,1,2),(1,3,4),(2,5,4),(3,7,3)]),(3,[(1,1,2),(1,1,4),(1,6,3)]),(0,[(1,3,4),(1,1,2),(2,6,3),(0,6,4)]),(0,[(1,1,2),(1,3,4),(2,5,3),(3,7,4)]),(0,[(1,3,4),(1,1,2),(2,6,4),(0,6,3)]),(0,[(3,1,4)]),(0,[(1,1,4)]),(0,[(1,1,2),(1,1,4)]),(0,[(3,3,4),(1,1,2),(3,5,6)]),(0,[(3,3,4),(1,5,2)]),(0,[(3,3,4),(1,1,2),(1,3,4)]),(0,[(1,3,4),(3,3,4),(1,1,2),(3,6,7)]),(0,[(2,3,4),(1,1,2),(3,5,6)]),(0,[(2,3,4),(1,1,2),(1,3,4)]),(0,[(1,3,4),(2,3,4),(1,1,2),(3,6,7)]),(0,[(2,3,4),(1,1,4)]),(0,[(2,3,4),(1,1,2),(1,1,4)]),(3,[(0,3,4),(1,1,4)]),(3,[(3,1,2),(0,3,4)]),(0,[(0,3,4),(1,1,2),(1,3,4),(1,1,4)]),(3,[(0,3,4),(1,3,4),(2,6,1)]),(0,[(0,3,4),(1,3,4),(2,6,2)]),(0,[(0,3,4),(1,3,4),(1,6,2)]),(0,[(1,3,4),(0,3,4),(1,5,2),(3,6,7)]),(3,[(0,3,4),(1,1,2),(1,1,4),(1,7,3)]),(0,[(1,1,2),(1,3,4),(0,3,4),(0,7,5)]),(1,[(1,2,3),(0,2,3),(3,6,4)]),(0,[(0,3,4),(1,3,4),(0,6,0)]),(0,[(1,3,4),(0,3,4),(0,5,0),(3,6,7)]),(0,[(0,3,4),(1,3,4),(3,5,6),(3,7,1),(1,7,2)]),(0,[(3,1,2),(1,3,4),(0,3,4),(3,7,6)]),(0,[(1,3,4),(0,3,4),(3,6,5),(3,7,2)]),(0,[(1,3,4),(0,3,4),(3,6,5),(3,7,2),(3,7,1)]),(0,[(3,3,4),(1,1,2)]),(0,[(0,3,4),(1,5,1),(1,1,2),(1,3,4)]),(0,[(0,3,4),(1,1,2)]),(0,[(2,3,4),(1,1,2)]),(0,[(1,1,2)]),(0,[(2,3,4),(0,3,4)]),(0,[]),(0,[(3,3,4),(3,1,3)]),(0,[(3,3,4),(3,5,1)]),(0,[(3,1,3),(3,5,4)]),(0,[(0,3,4),(1,5,1)]),(0,[(3,1,4),(3,5,3)]),(0,[(1,1,4),(2,5,3)]),(0,[(1,1,3),(2,5,4),(1,1,2),(3,6,7)]),(0,[(1,1,2),(1,1,4),(2,6,3)]),(0,[(1,1,3),(3,3,4),(1,1,2),(3,6,7)]),(0,[(3,3,4),(1,1,3),(2,6,4)]),(0,[(3,3,4),(1,1,2),(1,1,3),(2,7,4)]),(0,[(2,3,4),(1,1,4),(2,6,3)]),(0,[(2,3,4),(1,1,2),(1,1,4),(2,7,3)]),(0,[(1,1,3),(2,3,4)]),(0,[(1,1,3),(2,5,4)]),(0,[(1,1,2),(1,1,3),(2,6,4)]),(0,[(1,1,3),(1,1,2)]),(0,[(3,3,4),(1,1,3),(1,1,2)]),(0,[(0,3,4),(1,1,3),(1,1,2),(1,3,4)]),(0,[(3,3,4),(1,1,3)]),(0,[(1,1,3),(0,3,4)]),(0,[(1,1,3)]),(0,[(1,3,4),(3,3,4),(1,6,2)]),(0,[(3,2,3),(1,3,4)]),(0,[(2,3,4),(1,5,2)]),(0,[(3,1,3)]),(1,[(3,3,4),(1,5,2)]),(0,[(1,3,4),(2,3,4),(1,6,2)]),(0,[(1,2,3),(1,3,4)]),(0,[(3,3,4),(0,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,6,7,8,10,11,12,14,15,17,19,21,22,23,24,25,26,27,28,29,30,31,34,35,38,42,46,48,49,50,51,52,54,56,58,60,62],[0,1,2,4,5,9,13,16,18,20,32,33,36,37,39,40,41,43,44,45,47,53,55,57,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,64,128,256,1024,2048,4096,16384,32768,131072,524288,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,17179869184,34359738368,274877906944,4398046511104,70368744177664,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,18014398509481984,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,2,4,16,32,512,8192,65536,262144,1048576,4294967296,8589934592,68719476736,137438953472,549755813888,1099511627776,2199023255552,8796093022208,17592186044416,35184372088832,140737488355328,9007199254740992,36028797018963968,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 293 293 134217727 37 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656,18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,3,4,5,2,6,10,7,9,8,11,12,13,15,17],[18,14,16,25,24,21,20,28,29,30,36,37,26,61,49,33],[19,23,34,41,51,22,42,69,32,44,53,27,43,60,31,38],[45,55,35,57,62,298,52,63,366,40,48,54,64,354,121,309],[293,315,300,306,313,324,373,59,312,314,331,358,388,389,46,66],[68,134,297,301,302,339,347,349,352,360,372,47,71,294,311,316],[322,332,333,364,371,374,385,387,409,56,155,295,299,323,326,330],[340,344,351,361,363,369,375,376,386,401,630,39,50,58,70,72],[73,82,305,307,329,335,341,350,355,362,382,383,410,749,296,303],[304,308,310,318,319,320,321,328,336,348,359,368,384,390,402,408],[421,493,499,502,503,592,689,235,325,334,337,338,342,345,357,370],[377,392,425,436,442,445,491,500,527,528,677,75,80,98,317,343],[346,356,365,378,380,391,394,396,403,404,405,411,416,420,423,424],[429,430,433,435,437,438,440,448,454,495,496,583,697,701,703,704],[710,711,746,83,106,327,353,367,379,381,395,400,415,417,419,427],[431,439,443,447,449,453,457,460,462,463,468,473,497,501,504,506],[507,508,538,581,582,587,589,593,605,606,608]]
def stop_d_2 : List (List Nat) := [[VI,Jv,Jg],[VS,Jj,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_2 : 2 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[Kh,Jk,Jh,Jx],[JQ,VK,Ja,Jc],[Jn,Va,Ja,Jp],[VI,Ja,Jd,Jg],[VS,Ja,Jc,Jg],[JT,Jv,Jj,Jg],[QP,Jh,Jj,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 2) (nx := stop_x_2) (decHints stop_P 4 [0x0050f150df50f03f]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 7 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[Kh,Jk,Je,Jd,Jx],[Kh,Jk,Jh,Jj,Jg],[Kh,Jb,Jh,Jx,Jf],[JQ,VJ,Ja,Jd,Jc],[JQ,K2,Ja,Jc,Jp],[Jl,Kd,Jh,Jj,Jf],[Vk,Jb,Ja,Jh,Jx],[JD,KG,Ja,Jc,Jg],[JD,JJ,Ja,Jc,Jg],[JD,Jb,Ja,Jh,Jx],[J4,Jb,JK,Jj,Jf],[J4,Jb,Jh,Jx,Jf],[JA,Jn,Jy,Ja,Jp],[JA,Q9,Ja,Jc,Jg],[Vl,Jb,Jh,Jx,Jf],[Jn,K8,Jk,Ja,Ju],[Jn,JH,Jk,Ja,Ju],[Jn,JB,Ja,JG,Jp],[Jn,Ky,Ja,Jh,Jp],[Jn,JM,Jk,Ja,Jh],[Jn,JM,Jb,Ja,Jh],[Jn,JM,Ja,Jh,Jf],[Jn,JM,Ja,Jh,Jg],[Jn,JM,Ja,Jh,Jp],[Jn,JP,JO,Ja,Jg],[Jn,JP,Jk,Ja,Ju],[Jn,K2,Ja,Jh,Jp],[Jn,JT,Ja,Jd,Jg],[Jn,KG,Ja,Jf,Jp],[Jn,JJ,Ja,Jf,Jp],[Jn,Jk,Ja,JU,Ju],[Jn,Jk,Ja,Ju,Jh],[Jn,Jk,Ja,Ju,KV],[Jn,Qy,Ja,Jh,Jp],[Jn,Jb,Ja,KI,Jp],[Jn,Jb,Ja,JK,Jp],[Jn,Qz,Ja,Jh,Jp],[Kw,JM,Ja,Jh,Jg],[QZ,JB,Ja,Jc,Jg],[J5,JJ,Jb,Jj,Jf],[J5,Jb,Jh,Jx,Jf],[0x55505550ffaaffaa,Ja,Jh,Jc,Jg],[Ky,Ja,JX,Jc,Jp],[VF,Ja,Jh,Jx,Jf],[Jm,Jb,Jh,Jj,Ke],[JE,Ja,KI,Jc,Jg],[JE,Ja,JK,Jc,Jg],[JE,Ja,Jh,Jx,Jf],[Ji,Jv,Jh,Jj,Jg],[Ka,Jb,Je,Jt,Jj],[Ka,Je,Jd,Jx,Jg],[Ka,Je,Js,Jj,Jf],[0x55555555ffa0ffa0,Ja,Jh,Jc,Jg],[JM,Va,Ja,Jc,Jg],[JM,JJ,Jb,Ja,Jc],[JM,Ja,QF,Jc,Jg],[JM,Ja,JK,Jc,Jf],[JM,Ja,Jh,Jc,Jg],[JM,Ja,Jh,Jj,Jg],[JM,Ja,KV,Jc,Jg],[VK,Ja,Jh,Jc,Jg],[KF,Jk,Ja,Ju,Jc],[KF,Jb,Ja,Ju,Jc],[KF,Ja,Ju,Jc,Jf],[KF,Ja,Ju,Jc,Jg],[JP,JO,Ja,Jc,Jg],[Va,Ja,Jc,Jg,Jp],[JT,Jk,Ja,Ju,Jc],[JT,Jk,Ja,Jc,Jp],[JT,Jb,Ja,Jt,Jc],[JT,Jb,Ja,Ju,Jc],[JT,Jb,Ja,Jc,Jr],[JT,Jb,Ja,Jc,Jp],[JT,Ja,Jd,Jc,Jg],[JT,Ja,Jd,0xffffaaa0ffff5550,Jg],[JT,Ja,Jd,Jj,Jg],[JT,Ja,Js,Jc,Jf],[JT,Ja,Ju,Jc,Jf],[JT,Ja,Ju,Jc,Jg],[JT,Ja,Kc,Jc,Jg],[JT,Ja,Jq,Jc,Jf],[JT,Ja,Jq,Jc,Jg],[JT,Ja,Jv,Jc,Jg],[JT,Ja,Jc,Jf,Jp],[JT,Ja,Jc,Jg,Jr],[JT,Ja,Jc,Jg,Jp],[VT,Jb,Kd,Jj,Jf],[Jk,Ja,Ko,Je,Ju],[Jk,KB,Je,Ju,Jj],[Jk,Je,Ju,Jj,JY],[Jk,Jv,Jh,Jx,Jg],[QP,Ja,Jh,Jc,Jg],[QP,Je,Jd,Jj,Jg],[Jb,Xj,Jj,Jf,Ke],[Jb,Jh,Jj,Ke,Jg],[Kd,Jh,Jj,Jf,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 22 [0x50f550f13f50f70f,0xf22fad5b03f3a22f,0xf71f50fadad35f03,10567443]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 96 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[Kh,Jk,Ja,Jh,Jc,Jg],[Kh,Jk,Je,Jd,Jj,Jg],[Kh,Jb,Je,Jd,Jx,Jf],[Kh,Jb,Jh,Jj,Jf,Jg],[JQ,K2,Ja,Jd,Jc,Jg],[JQ,Jy,Ja,Jq,Jc,Jf],[JQ,Jy,Ja,Jc,Jf,Jp],[JQ,JJ,Ja,Jq,Jc,Jf],[JQ,Jk,Ja,Jh,Jc,Jp],[JQ,Jb,Ja,JG,Jc,Jr],[JQ,Jb,Ja,JG,Jc,Jp],[JQ,Jb,Ja,JK,Jc,Jr],[Jl,J4,Jb,Jh,Jj,Jf],[Jl,JA,Jy,Ja,Jc,Jr],[Jl,Jn,Jb,Ja,Jh,Jp],[Jl,JB,Ja,JG,Jc,Jr],[Jl,J7,Je,Jd,Jj,Jg],[Jl,J7,Je,Js,Jj,Jf],[Jl,JE,Ja,JK,Jc,Jf],[Jl,JE,Ja,Qm,Jc,Jf],[Jl,JE,Ja,Jh,Jc,Jg],[Jl,JE,Ja,Jh,Jj,Jf],[Jl,JE,Ja,Kr,Jc,Jf],[Jl,Ka,Je,Jd,Jj,Jf],[Jl,JM,Ja,Jh,Jc,Jf],[Jl,KE,Jb,Ja,Jt,Jc],[Jl,JP,JO,Ja,Jc,Jf],[Jl,JT,Ja,Jd,Jc,Jf],[Jl,0xaaa0aaa0ff50ff50,Ja,Jd,Jc,Jf],[Jl,JJ,Jb,Ja,Jt,Jc],[Jl,JJ,Jb,Ja,Jc,Jr],[Jl,JJ,Ja,Jd,Jc,Jg],[Jl,JJ,Ja,Js,Jc,Jf],[Jl,JJ,Ja,Jq,Jc,Jf],[Jl,VU,Ja,Js,Jc,Jf],[Jl,Jb,Kj,Je,Jt,Jj],[Jl,Jb,Je,Jt,Jj,JS],[Jl,Kd,Ja,Jh,Jc,Jf],[Jl,Kd,Je,Jd,Jj,Jf],[J6,Jm,Jb,Je,Jt,Jj],[J6,Jm,Je,Jd,Jj,Jg],[J6,Jb,Je,Jd,Jx,Jf],[J6,Jb,Je,Jd,Jx,Jg],[J6,Jb,Je,Jt,Jj,Jf],[Vk,Jb,Ja,Je,Jd,Jx],[JD,JA,Jy,Ja,Jc,Jf],[JD,Jn,Jb,Ja,Jh,Jg],[JD,Jn,Jb,Ja,Jh,Jp],[JD,Kw,Jb,Ja,Jh,Jg],[JD,JB,Ja,JG,Jc,Jf],[JD,JB,Ja,KI,Jc,Jf],[JD,JB,Ja,Jh,Jc,Jg],[JD,Jm,JJ,Jb,Ja,Jc],[JD,Jm,Jb,Ja,Ql,Jc],[JD,Jm,Jb,Ja,Jh,Jj],[JD,Jm,Jb,Ja,Ks,Jc],[JD,Jm,Ja,Jh,Jc,Jg],[JD,JE,Ja,Jh,Jc,Jg],[JD,JJ,Jb,Ja,Jc,Jf],[JD,Jb,Ja,Je,Jd,Jx],[JD,Jb,Ja,KI,Jj,Jf],[JD,Jb,Ja,Jh,Jj,Jg],[J4,Jk,Je,Jd,Jj,Jg],[J4,Jb,Ja,JK,Jc,Jf],[J4,Jb,Je,Jd,Jx,Jf],[J4,Jb,Jh,Jj,Jf,Jg],[JA,Jn,Jy,Ja,Jd,Jg],[JA,Jn,Jb,Ja,Jh,Jp],[JA,Kx,Jb,Ja,Jc,Jr],[JA,Qp,Jb,Ja,Jc,Jf],[JA,Jm,Jy,Ja,Jq,Jc],[JA,JE,Jy,Jb,Ja,Jc],[JA,JE,KG,Jb,Ja,Jc],[JA,JE,Ja,Jh,Jc,Jg],[JA,Kz,Jy,Ja,Jq,Jc],[JA,Kz,Jb,Ja,KS,Jc],[JA,Qx,Jy,Jb,Ja,Jc],[JA,Jy,Ja,KS,Jc,Jg],[JA,Jy,Ja,Jq,Jc,Ku],[JA,Jy,Ja,Jq,Jc,Jg],[JA,Jy,Ja,Jc,Jg,Jr],[JA,Jy,Ja,Jc,Jg,Jp],[JA,Jb,Ja,KS,Jc,Ku],[JA,Jb,Ja,JK,Jc,Jr],[JA,Jb,Ja,JX,Jc,Jr],[JA,Jb,Ja,JX,Jc,Jp],[Vl,Jb,Je,Jd,Jx,Jf],[Jn,K7,Jk,Ja,Je,Jd],[Jn,Vm,Jb,Ja,Je,Jd],[Jn,JH,Ji,Jk,Ja,Jd],[Jn,JH,Ji,Jb,Ja,Jd],[Jn,JH,Ji,Ja,Jd,Jf],[Jn,JH,Ji,Ja,Jd,Jg],[Jn,JL,Jk,Ja,Je,Kc],[Jn,JL,Jk,Ja,Je,Jq],[Jn,JL,Jk,Ja,Je,Jr],[Jn,JL,Jk,Ja,Je,Jp],[Jn,JB,Ja,Jd,JG,Jg],[Jn,JB,Ja,Jh,Jf,Jp],[Jn,Ky,Ja,Je,Jd,Jg],[Jn,Ky,Ja,Jd,Jh,Jg],[Jn,Jm,Ja,Jh,Jf,Jp],[Jn,VG,Ja,Je,Jd,Jf],[Jn,JE,Ja,Jh,Jf,Jg],[Jn,JE,Ja,Jh,Jf,Jp],[Jn,Ji,JP,Jk,Ja,Jd],[Jn,Ji,JP,Jb,Ja,Jd],[Jn,Ji,JP,Ja,Jd,Jf],[Jn,Ji,JP,Ja,Jd,Jg],[Jn,Ji,JO,Jk,Ja,Je],[Jn,Ji,JO,Jb,Ja,Je],[Jn,Ji,JO,Ja,Je,Jf],[Jn,Ji,JO,Ja,Je,Jg],[Jn,Ji,Jk,Ja,Je,Ju],[Jn,Ji,Jk,Ja,JU,Jd],[Jn,Ji,Jk,Ja,Jd,Jh],[Jn,Ji,Jb,Ja,Je,Ju],[Jn,Ji,Jb,Ja,JU,Jd],[Jn,Ji,Jb,Ja,Jd,Jh],[Jn,Ji,Ja,Je,Jd,Jg],[Jn,Ji,Ja,Je,Ju,Jf],[Jn,Ji,Ja,Je,Ju,Jg],[Jn,Ji,Ja,JU,Jd,Jf],[Jn,Ji,Ja,JU,Jd,Jg],[Jn,Ji,Ja,Jd,Jh,Jf],[Jn,Ji,Ja,Jd,Jh,Jg],[Jn,VH,Ja,Je,Jd,Jg],[Jn,JM,Jk,Ja,Je,Jd],[Jn,JM,Jb,Ja,Je,Jd],[Jn,JM,Ja,Je,Jd,Jf],[Jn,JM,Ja,Je,Jd,Jg],[Jn,JM,Ja,Je,Jd,Jp],[Jn,K2,Ja,Jd,Jh,Jg],[Jn,Jy,Ja,Je,Jf,Jp],[Jn,Jy,Ja,Jh,Jf,Jp],[Jn,JJ,Ja,Jd,Jf,Jg],[Jn,Jk,Jb,Ja,Jh,Jp],[Jn,Jk,Ja,Je,Jd,Ju],[Jn,Jk,Ja,Je,Ju],[Jn,Jk,Ja,Je,Ju,Jg],[Jn,Jk,Ja,Je,Jh,Jp],[Jn,Jk,Ja,JU,Jd,Jg],[Jn,Jk,Ja,Kc,Jh,Jg],[Jn,Jk,Ja,Jq,Jh,Jg],[Jn,Jk,Ja,Jh,Jf,Jp],[Jn,Jk,Ja,Jh,Jg,Jr],[Jn,Jk,Ja,Jh,Jg,Jp],[Jn,Jk,Ja,Jh,Jp],[Jn,Qy,Ja,Jd,Jh,Jg],[Jn,Jb,Ja,Je,Ju,Jf],[Jn,Jb,Ja,Je,JG,Jp],[Jn,Jb,Ja,Jd,JK,Jg],[Jn,Jb,Ja,JG,Jh,Jp],[Jn,Qz,Ja,Jd,Jh,Jg],[Kw,JE,Ja,Jh,Jf,Jg],[Kw,JM,Ja,Je,Jd,Jg],[Kw,Jk,Ja,Jh,Jg,Jp],[Kx,JB,Ja,JG,Jc,Jr],[Kx,JB,Ja,KU,Jc,Jf],[Qp,JB,Ja,JG,Jc,Jf],[QZ,Jb,Ja,Je,Jc,Jg],[QZ,Jb,Ja,Jh,Jc,Jg],[K8,Ji,Jk,Ja,Ju,Jc],[K8,Ji,Jb,Ja,Ju,Jc],[K8,Ji,Ja,Ju,Jc,Jf],[K8,Ji,Ja,Ju,Jc,Jg],[K8,Jk,Ja,Ju,Jc,Jg],[K9,Ji,Jb,Ja,Jt,Jc],[0x00a000a0aafaaafa,Jb,Ja,Jt,Jc,Jf],[Vn,Jb,Kd,Je,Jj,Jf],[Qa,Ji,Ja,Js,Jc,Jf],[JH,Ji,Jk,Ja,Ju,Jc],[JH,Ji,Jb,Ja,Jt,Jc],[JH,Ji,Jb,Ja,Ju,Jc],[JH,Ji,Ja,Jd,Jc,Jg],[JH,Ji,Ja,Js,Jc,Jf],[JH,Ji,Ja,Ju,Jc,Jf],[JH,Ji,Ja,Ju,Jc,Jg],[JH,Jk,Ja,Ju,Jc,Jg],[Qb,Ji,Ja,Jd,Jc,Jf],[KD,Jm,Ja,Js,Jc,Jf],[KD,Ji,Ja,Jd,Jc,Jf],[KD,Jb,Ja,Jt,Jc,Jf],[Qc,Ji,Jb,Ja,Jd,Jc],[Qq,Ji,Jk,Ja,Jd,Jc],[Qq,Ji,Jb,Ja,Jd,Jc],[Qq,Ji,Ja,Jd,Jc,Jf],[Qq,Ji,Ja,Jd,Jc,Jg],[Qq,Jk,Ja,Jd,Jc,Jg],[Vp,Jb,Je,Jj,Jf,Ke],[JL,JM,Ja,Je,Jc,Jg],[Q5,Ji,Ja,Jd,Jc,Jg],[KZ,Ji,Ja,Jd,Jc,Jg],[K0,Ji,Ja,Jd,Jc,Jg],[Q6,Ji,Ja,Jd,Jc,Jg],[Qt,Jk,Ja,Je,Ju,Jc],[Km,Jk,Ja,Je,Ju,Jc],[Q8,Ji,Je,Jd,Jc,Jg],[J5,Jm,Jb,Jh,Jj,Jf],[J5,JJ,Jb,Ja,Jc,Jf],[J5,Jk,Je,Jd,Jj,Jg],[J5,Jb,Je,Jd,Jx,Jf],[J5,Jb,Jh,Jj,Jf,Jg],[QL,Jk,Je,Jd,Jj,Jg],[JB,Jm,Ja,Jq,JG,Jc],[JB,JE,Jb,Ja,JG,Jc],[JB,Kz,Ja,Jq,Jc,Jf],[JB,Qx,Jb,Ja,Jc,Jf],[JB,JJ,Ja,Jq,Jc,Jf],[JB,Ja,Jq,JG,Jc,Jg],[JB,Ja,Jq,JX,Jc,Jf],[JB,Ja,JG,KU,Jc,Jg],[JB,Ja,JG,Kt,Jc,Jr],[JB,Ja,JG,Jc,Jg,Jr],[JB,Ja,JG,Jc,Jg,Jp],[JB,Ja,JX,Jc,Jf,Jp],[JB,Ja,KU,Kt,Jc,Jf],[VD,Ja,Je,Jd,Jc,Jg],[VD,Ja,Jd,Jh,Jc,Jg],[0x55505550aaaaaaaa,Ja,Jd,Jh,Jc,Jg],[Ky,Ja,Jd,JX,Jc,Jg],[Ky,Ja,Jh,Jc,Jg,Jp],[0x55554444aaaa8888,Ja,Je,Jd,Jx,Jg],[VF,Ja,Je,Jd,Jx,Jf],[Jm,Ka,Jb,Je,Jd,Jj],[Jm,JM,Jb,Ja,Jh,Jc],[Jm,JP,JO,Jb,Ja,Jc],[Jm,JT,Jb,Ja,Jd,Jc],[Jm,Jb,Ja,Jd,0xffa0ffa055505550,Jc],[Jm,Jb,Ja,Jt,JK,Jc],[Jm,Jb,Ja,Jt,Xk,Jc],[Jm,Jb,Ja,JK,Jc,Jr],[Jm,Jb,Ja,Jh,Jc,Ke],[Jm,Jb,Je,Jd,Jj,Ke],[Jm,Ja,Jd,JK,Jc,Jg],[Jm,Ja,Js,JK,Jc,Jf],[Jm,Ja,Jq,JK,Jc,Jf],[Jm,Ki,Je,Js,Jj,Jf],[Jm,JR,Je,Js,Jj,Jf],[J7,Jb,Je,Jd,Jx,Jf],[J7,Jb,Je,Js,Jj,Jf],[J7,Je,Jd,Jx,Jf,Jg],[JE,KG,Jb,Ja,Jj,Jf],[JE,Jb,Ja,JK,Jc,Jf],[JE,Ja,Je,Jd,Jx,Jf],[JE,Ja,Jh,Jj,Jf,Jg],[0x55555555aaa0aaa0,Ja,Jd,Jh,Jc,Jg],[Ji,KE,Jb,Ja,Jd,Jc],[Ji,KF,Jk,Ja,Jd,Jc],[Ji,KF,Jb,Ja,Jd,Jc],[Ji,KF,Ja,Jd,Jc,Jf],[Ji,KF,Ja,Jd,Jc,Jg],[Ji,JP,JO,Jk,Ja,Jc],[Ji,JP,JO,Jb,Ja,Jc],[Ji,JP,JO,Ja,Jc,Jf],[Ji,JP,JO,Ja,Jc,Jg],[Ji,JP,KA,Jb,Ja,Jc],[Ji,JP,Jk,Ja,Ju,Jc],[Ji,JP,Jb,Ja,Jt,Jc],[Ji,JP,Jb,Ja,Ju,Jc],[Ji,JP,Ja,KC,Jc,Jf],[Ji,JP,Ja,Jd,Jc,Jg],[Ji,JP,Ja,Js,Jc,Jf],[Ji,JP,Ja,Ju,Jc,Jf],[Ji,JP,Ja,Ju,Jc,Jg],[Ji,Kn,JO,Jb,Ja,Jc],[Ji,Kn,Jb,Ja,Ju,Jc],[Ji,JO,Jk,Ja,Je,Jj],[Ji,JO,Jk,Ja,JU,Jc],[Ji,JO,Jb,Ja,Je,Jj],[Ji,JO,Jb,Ja,J2,Jc],[Ji,JO,Jb,Ja,JU,Jc],[Ji,JO,Ja,Kp,Jc,Jf],[Ji,JO,Ja,Je,Jc,Jg],[Ji,JO,Ja,Je,Jj,Jf],[Ji,JO,Ja,Je,Jj,Jg],[Ji,JO,Ja,J1,Jc,Jf],[Ji,JO,Ja,JU,Jc,Jf],[Ji,JO,Ja,JU,Jc,Jg],[Ji,KA,Jb,Ja,Je,Jj],[Ji,KA,Jb,Ja,JU,Jc],[Ji,JT,Jk,Ja,Jd,Jc],[Ji,JT,Jb,Ja,Jd,Jc],[Ji,JT,Ja,Jd,Jc,Jf],[Ji,JT,Ja,Jd,Jc,Jg],[Ji,JJ,Jb,Ja,Jd,Jc],[Ji,Jk,Ja,Ko,Je,Jd],[Ji,Jk,Ja,Je,Jd,Jx],[Ji,Jk,Ja,Je,QT,Jc],[Ji,Jk,Ja,Je,Ju,Jj],[Ji,Jk,Ja,JU,Ju,Jc],[Ji,Jk,Ja,Jd,QF,Jc],[Ji,Jk,Ja,Ju,Jh,Jc],[Ji,Jk,Ja,Ju,KV,Jc],[Ji,Jk,Ja,Jh,Jc,Jp],[Ji,Jk,KB,Je,Jd,Jj],[Ji,Jk,Je,Jd,Jv,Jj],[Ji,Jk,Je,Jd,Jj,JY],[Ji,Jb,Ja,Ko,Je,Jd],[Ji,Jb,Ja,Je,Jd,Jx],[Ji,Jb,Ja,Je,QT,Jc],[Ji,Jb,Ja,Je,Jt,Jj],[Ji,Jb,Ja,Je,Ju,Jj],[Ji,Jb,Ja,J2,Ju,Jc],[Ji,Jb,Ja,JU,Jt,Jc],[Ji,Jb,Ja,JU,Ju,Jc],[Ji,Jb,Ja,Jd,QF,Jc],[Ji,Jb,Ja,Jd,Ql,Jc],[Ji,Jb,Ja,Jt,Jh,Jc],[Ji,Jb,Ja,Jt,Ks,Jc],[Ji,Jb,Ja,Ju,Jh,Jc],[Ji,Jb,Ja,Ju,KV,Jc],[Ji,Jb,Ja,Jh,Jc,Jr],[Ji,Jb,Ja,Jh,Jc,Jp],[Ji,Jb,Kj,Je,Jd,Jj],[Ji,Jb,KB,Je,Jd,Jj],[Ji,Jb,Je,Jd,Jv,Jj],[Ji,Jb,Je,Jd,Jj,JS],[Ji,Jb,Je,Jd,Jj,JY],[Ji,Ja,Ko,Je,Jd,Jf],[Ji,Ja,Ko,Je,Jd,Jg],[Ji,Ja,Kp,Ju,Jc,Jf],[Ji,Ja,Je,KC,Jj,Jf],[Ji,Ja,Je,Jd,Jx,Jf],[Ji,Ja,Je,Jd,Jx,Jg],[Ji,Ja,Je,Jd,Jj,Jg],[Ji,Ja,Je,Js,Jj,Jf],[Ji,Ja,Je,0xff05ff05ff0aff0a,Jc,Jg],[Ji,Ja,Je,QT,Jc,Jf],[Ji,Ja,Je,QT,Jc,Jg],[Ji,Ja,Je,Ju,Jc,Jg],[Ji,Ja,Je,Ju,Jj,Jf],[Ji,Ja,Je,Ju,Jj,Jg],[Ji,Ja,J1,Ju,Jc,Jf],[Ji,Ja,0xf0f5f0f5f0faf0fa,Jd,Jc,Jg],[Ji,Ja,0xf1f1f1f1f2f2f2f2,Jd,Jc,Jg],[Ji,Ja,JU,KC,Jc,Jf],[Ji,Ja,JU,Jd,Jc,Jg],[Ji,Ja,JU,Jd,Jj,Jg],[Ji,Ja,JU,Js,Jc,Jf],[Ji,Ja,JU,Ju,Jc,Jf],[Ji,Ja,JU,Ju,Jc,Jg],[Ji,Ja,Jd,QF,Jc,Jf],[Ji,Ja,Jd,QF,Jc,Jg],[Ji,Ja,Jd,JK,Jc,Jf],[Ji,Ja,Jd,Qm,Jc,Jf],[Ji,Ja,Jd,Jh,Jc,Jg],[Ji,Ja,Jd,Jh,Jj,Jg],[Ji,Ja,Jd,KV,Jc,Jg],[Ji,Ja,Js,Jh,Jc,Jf],[Ji,Ja,Js,Kr,Jc,Jf],[Ji,Ja,Ju,Jh,Jc,Jf],[Ji,Ja,Ju,Jh,Jc,Jg],[Ji,Ja,Ju,KV,Jc,Jf],[Ji,Ja,Ju,KV,Jc,Jg],[Ji,Ja,Kc,Jh,Jc,Jg],[Ji,Ja,Jq,Jh,Jc,Jf],[Ji,Ja,Jq,Jh,Jc,Jg],[Ji,Ja,Jv,Jh,Jc,Jg],[Ji,Ja,Jh,Jc,Jf,Jp],[Ji,Ja,Jh,Jc,Jg,Jr],[Ji,Ja,Jh,Jc,Jg,Jp],[Ji,Ki,Je,Jd,Jj,Jf],[Ji,KB,Je,Jd,Jj,Jf],[Ji,KB,Je,Jd,Jj,Jg],[Ji,K3,Je,Jd,Jj,Jg],[Ji,JR,Je,Jd,Jj,Jf],[Ji,JR,Je,Jd,Jj,Jg],[Ji,Je,Jd,Jv,Jj,Jf],[Ji,Je,Jd,Jv,Jj,Jg],[Ji,Je,Jd,Jj,Jf,JY],[Ji,Je,Jd,Jj,Jg,JS],[Ji,Je,Jd,Jj,Jg,JY],[Ka,Jk,Je,Jd,Jj,Jg],[Ka,Jb,Ja,Je,Jt,Jc],[Ka,Jb,Je,Jd,Jj,Jg],[Ka,Ja,Je,Js,Jc,Jf],[Ka,Je,Jd,Jj,Jf,Jg],[Ka,Je,Jd,Jj,Jg],[JM,0xa0a0a0a000500050,Ja,Jd,Jc,Jg],[JM,Jk,Ja,Jh,Jc,Jg],[JM,Jb,Ja,Jh,Jc,Jf],[JM,Jb,Ja,Jh,Jc,Jg],[JM,Ja,Je,Jd,Jc,Jg],[JM,Ja,Je,Jd,Jj,Jg],[JM,Ja,Je,Ju,Jc,Jg],[JM,Ja,Je,Jh,Jc,Jg],[JM,Ja,0xf5f5f5f5fffafffa,Jd,Jc,Jg],[JM,Ja,Jh,Jc,Jf,Jg],[JM,Ja,Jh,Jc,Jg],[JM,Ja,Jh,Jc,Jg,Jp],[Q9,Ja,Je,Jc,Jf,Jg],[Q9,Ja,Jh,Jc,Jf,Jg],[VJ,Ja,Jd,Jh,Jc,Jg],[0x55f555f500500050,Jb,Ja,Js,Jc,Jf],[KE,Jb,Ja,Js,Jc,Jf],[KF,Jk,Ja,Jd,Jc,Jg],[JP,JO,Jk,Ja,Jc,Jg],[JP,JO,Jb,Ja,Jc,Jf],[JP,JO,Jb,Ja,Jc,Jg],[JP,JO,Ja,Jc,Jf,Jg],[JP,JO,Ja,Jc,Jg],[JP,Jk,Ja,Ju,Jc,Jg],[JO,Jk,Ja,JU,Jc,Jg],[QO,Jb,Je,Jt,Jj,Jf],[K2,Ja,Jh,Jc,Jg,Jp],[JT,Jk,Ja,Jd,Jc,Jg],[JT,Jb,Ja,Jd,Jc,Jf],[JT,Jb,Ja,Jd,Jc,Jg],[JT,Ja,Je,Jd,Jc,Jg],[JT,Ja,Jd,Jh,Jc,Jg],[JT,Ja,Jd,Jc,Jf,Jg],[JT,Ja,Jd,Jc,Jg],[Jy,JJ,Ja,Jq,Jc,Jf],[KG,Ja,Jc,Jf,Jg,Jp],[VT,Jb,Kd,Ja,Jc,Jf],[JJ,Jb,Ja,Js,Jc,Jf],[JJ,Jb,Ja,Jq,Jj,Jf],[JJ,Jb,Ja,Jc,Jf,Jp],[JJ,Jb,Jv,Jj,Jf],[JJ,Ja,Jq,Jc,Jf,Jg],[JJ,Ja,Jc,Jf,Jg,Jp],[VU,Jb,Ja,Js,Jc,Jf],[Jk,Ja,KB,Je,Ju,Jc],[Jk,Ja,Je,Jd,Xo,Jg],[Jk,Ja,Je,Ju,Jc,JY],[Jk,Ja,Je,Ju,Jj,Jg],[Jk,Ja,JU,Ju,Jc,Jg],[Jk,Ja,Jd,Jh,Jx,Jg],[Jk,Ja,Ju,Jh,Jc,Jg],[Jk,Ja,Ju,KV,Jc,Jg],[Jk,Ja,JX,Jh,Jc,Jp],[Jk,Ja,Jh,Jj,Jg,Jp],[Jk,K3,Je,Jd,Jx,Jg],[Jk,JR,Je,Jd,Jx,Jg],[Jk,Je,Jd,Jv,Jx,Jg],[Jk,Je,Jd,Jx,Jg,JS],[Jk,Je,Jd,Jx,Jg,JY],[Jk,Jv,Jh,Jj,Jg],[Qy,Ja,Jh,Jc,Jg,Jp],[QP,Ja,Je,Jd,Jc,Jg],[VV,Ja,Je,Jd,Jc,Jg],[VV,Ja,Jd,Jh,Jc,Jg],[KO,Ja,Je,Jd,Jx,Jf],[Jb,Kd,Jh,Jj,Jf],[Jb,Ja,Je,Jd,KT,Jx],[Jb,Ja,Je,0xff00ff00ffaaff88,Jx,Jf],[Jb,Ja,Je,Js,Jx,Jf],[Jb,Ja,Je,0xff55ff44ff00ff00,Jx,Jf],[Jb,Ja,Je,Jt,Jx,Jf],[Jb,Ja,Jt,JK,Jc,Jf],[Jb,Ja,Jt,Xk,Jc,Jf],[Jb,Ja,Jq,Jh,Jx,Jf],[Jb,Ja,JG,JK,Jc,Jr],[Jb,Ja,KI,Jc,Jg,Jp],[Jb,Ja,Xj,Jc,Jf,Ke],[Jb,Ja,JK,Jc,Jf,Jp],[Jb,Ja,JK,Jc,Jg,Jr],[Jb,Ja,JK,Jc,Jg,Jp],[Jb,Ja,JK,Jj,Jf,Jr],[Jb,Ja,Jh,Jc,Ke,Jg],[Jb,Ja,Jh,Jx,Xq,Jf],[Jb,Ja,Jh,Jx,Jf,Jr],[Jb,Ja,Jh,Jx,Jf,Jp],[Jb,Je,Jd,Jj,Ke,Jg],[Jb,Je,Js,QV,Jj,Jf],[Jb,Jv,JK,Jj,Jf],[Jb,Jv,Jh,Jx,Jf],[Jb,Jv,Jh,Jx,Jf,Jg],[Jb,Jh,Jj,Jf,Ke],[Kd,Ja,Jh,Jc,Jf,Jg],[Kd,Je,Jd,Jj,Jf,Jg],[Qz,Ja,Jh,Jc,Jg,Jp]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 96) (nx := stop_x_4) (decHints stop_P 416 [0x2fb2f22f7b16f21f,0xc2f11f03f50f50f2,0xf71f35fdd403f22f,0xf71f7f0df380df71,0x1bad45f06f70df71,0x1fc1f63f7b0c5f7d,0xc1f7b63f1a1fc4fa,0xb82fe4fa3f24fc4f,0xad3ca3fb0fa3fdd1,0xaaf7d013f7b17fad,0x1f8c81fb1f6c0df0,0x91f91f81f70f07f8,0x455f1611f55f45f1,0xa0df01b74f33f74f,0x0fe2f84f74f80f3b,0x52f32f75f94f75f4,0xe50df38f85fb5f7d,0xfa0f23f85f23f38f,0x2f60fe0f90fd0fa5,0x90f52f74f95f95f4,0x6f180df98f40fa0f,0x7be0f7de50df65fd,0xf42fd0f32f95f60f,0x75f95fc5fe50df33,0xff0f343f7d43f94f,0x5f24f37f68fd4f20,0x0f37f68fd4f20f46,0x2f62f2f6f6180df4,0xdf1572f26c2f72f6,0x24f75ff0f3808f60,0x7b32fa4fa4fd50df,0x4f17f27bd5fbf0df,0xf82f0ee4f24fb1fc,0xb0f8a3fddf6f5bf6,0xf20fdd53f53fa1f0,0x24f150df37f68fd4,0xb98f92f47f93fe1f,0xf183fe1fe1feafa7,0x93fe4fe4f5bf4fea,0x4f6c1c278f82f93f,0x47fa3fa3fb4f06f2,0xb0ff1f892f47f92f,0xf57fc3fb4fb3fa2f,0x17f6c1cab4f11c88,0x8cd0fe5f48f7b63f,0xfe0fd1fd1f73f90f,0xdf73fa58fd1fd50d,0xf43f42ff5f60f690,0x50df24fa35fdd380,0x8fff0df150df24f1,0x71fbaf1cf0df85f3,0xfb0f83f24ff1f95f,0x57f150df78fa2f82,0xdfcaf150dfc3f24f,0x80df06f24fb3fd80,0xfa5fd80df24f88fd,0xf02f102fdaf70fb5,0x2f380df81f02f162,0x180dff4faeaf81f5,0x0fc4f7b05f23ff4f,0x0df73fa4fd6fd1fa,0xb100f48f50f05fc4,0x27f05f22f7bb4f17,0xd11f4dd16fb2f33f,0x7f91f634b49ddafa,0xff70dfa1fd3faaf0,0xd5f5bc2f31fc5fa1,0xc2f91f53f53f13f6,0xf72f645f31f231f2,0xe40df55f84f6e40d,0xdf6fc2f3b03f605f,0xfe6f11f11fa4d3fc,148]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 473 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[Kh,Jk,Ja,Je,Jd,Jc,Jg],[Kh,Jb,Ja,Jh,Jc,Jf,Jg],[Kh,Jb,Je,Jd,Jj,Jf,Jg],[JQ,JA,Jb,Ja,Jh,Jc,Jr],[JQ,Jn,Jb,Ja,Je,Jd,Jf],[JQ,Jn,Jb,Ja,Jd,Jh,Jf],[JQ,JB,Ja,Jq,Jh,Jc,Jf],[JQ,Jy,Jb,Ja,Jd,Jc,Jf],[JQ,Jy,Ja,Jd,Jc,Jf,Jg],[JQ,JJ,Jb,Ja,Jd,Jc,Jf],[JQ,Jk,Ja,Je,Jd,Jc,Jg],[JQ,Jk,Ja,Jd,Jh,Jc,Jg],[JQ,Jb,Ja,Je,Jd,Xl,Jf],[JQ,Jb,Ja,Jd,JG,Jc,Jf],[JQ,Jb,Ja,Jd,JG,Jc,Jg],[JQ,Jb,Ja,Jd,JK,Jc,Jf],[JQ,Jb,Ja,Jd,JX,Jc,Jf],[JQ,Jb,Ja,Jd,Jh,Xl,Jf],[JQ,Jb,Ja,Jq,Jh,Jc,Jf],[JQ,Jb,Ja,Jh,Jc,Jf,Jr],[JQ,Jb,Ja,Jh,Jc,Jf,Jp],[Qn,JA,Jb,Ja,Jh,Jc,Jr],[Qn,Jb,Ja,Jh,Jc,Jf,Jr],[Vj,Jb,Ja,Je,Jd,Jx,Jf],[Vj,Jb,Ja,Je,Jd,Jx,Jg],[Jl,J4,Jb,Ja,Jh,Jc,Jf],[Jl,J4,Jb,Je,Jd,Jj,Jf],[Jl,JA,Jy,Ja,Jd,Jc,Jf],[Jl,JA,Jb,Ja,Jh,Jc,Jr],[Jl,Jn,JH,Jb,Ja,Jd,Jg],[Jl,Jn,JL,Jb,Ja,Je,Jd],[Jl,Jn,Jm,Ja,Je,Jd,Jg],[Jl,Jn,Jb,Ja,Je,Jd,Jp],[Jl,Jn,Jb,Ja,Jd,Jh,Jg],[Jl,K9,Jm,Jb,Ja,Jt,Jc],[Jl,K9,Jb,Ja,Jt,Jc,Jf],[Jl,Qa,Jm,Ja,Js,Jc,Jf],[Jl,JH,Jm,Jb,Ja,Jt,Jc],[Jl,JH,Jm,Ja,Jd,Jc,Jg],[Jl,JH,Jm,Ja,Js,Jc,Jf],[Jl,JH,Ji,Ja,Jd,Jc,Jf],[Jl,JH,Jb,Ja,Jt,Jc,Jf],[Jl,Qb,Jm,Ja,Jd,Jc,Jf],[Jl,KD,Jm,Ja,Jd,Jc,Jf],[Jl,Qc,Jm,Jb,Ja,Jd,Jc],[Jl,Qc,Jb,Ja,Jd,Jc,Jf],[Jl,J5,Jb,Je,Jd,Jj,Jf],[Jl,JB,Ja,Jd,JG,Jc,Jf],[Jl,JB,Ja,Jh,Jc,Jf,Jr],[Jl,Jm,KE,Jb,Ja,Jd,Jc],[Jl,Jm,KA,Jb,Ja,Je,Jj],[Jl,Jm,JJ,Jb,Ja,Jd,Jc],[Jl,Jm,Jb,Ja,Je,Jt,Jj],[Jl,Jm,Jb,Ja,Jd,Ql,Jc],[Jl,Jm,Jb,Ja,Jt,Jh,Jc],[Jl,Jm,Jb,Ja,Jt,Ks,Jc],[Jl,Jm,Jb,Ja,Jh,Jc,Jr],[Jl,Jm,Jb,Kj,Je,Jd,Jj],[Jl,Jm,Jb,Je,Jd,Jv,Jj],[Jl,Jm,Jb,Je,Jd,Jj,JS],[Jl,Jm,Ja,Je,KC,Jj,Jf],[Jl,Jm,Ja,Je,Jd,Jj,Jg],[Jl,Jm,Ja,Je,Js,Jj,Jf],[Jl,Jm,Ja,Jd,JK,Jc,Jf],[Jl,Jm,Ja,Jd,Qm,Jc,Jf],[Jl,Jm,Ja,Jd,Jh,Jc,Jg],[Jl,Jm,Ja,Js,Jh,Jc,Jf],[Jl,Jm,Ja,Js,Kr,Jc,Jf],[Jl,Jm,Ja,Jq,Jh,Jc,Jf],[Jl,Jm,Ki,Je,Jd,Jj,Jf],[Jl,Jm,JR,Je,Jd,Jj,Jf],[Jl,Jm,Je,Jd,Jv,Jj,Jf],[Jl,J7,Jb,Je,Jd,Jj,Jf],[Jl,J7,Ja,Je,Jd,Jc,Jg],[Jl,J7,Ja,Je,Js,Jc,Jf],[Jl,J7,Je,Jd,Jj,Jf],[Jl,JE,Jb,Ja,Jh,Jc,Jf],[Jl,JE,Ja,Kp,Jd,Jc,Jf],[Jl,JE,Ja,Je,Jd,Jc,Jg],[Jl,JE,Ja,Je,Jd,Jj,Jf],[Jl,JE,Ja,Je,Js,Jc,Jf],[Jl,JE,Ja,Je,Jh,Jc,Jf],[Jl,JE,Ja,J1,Jd,Jc,Jf],[Jl,JE,Ja,Jh,Jc,Jf],[Jl,Ji,JP,Ja,Jd,Jc,Jf],[Jl,Ji,JO,Ja,Je,Jc,Jf],[Jl,Ji,Ja,Je,Jd,Jj,Jf],[Jl,Ji,Ja,Je,Ju,Jc,Jf],[Jl,Ji,Ja,JU,Jd,Jc,Jf],[Jl,Ji,Ja,Jd,Jh,Jc,Jf],[Jl,Ka,Ja,Je,Jd,Jc,Jf],[Jl,JM,Ja,Je,Jd,Jc,Jf],[Jl,KE,Jb,Ja,Jd,Jc,Jf],[Jl,Jy,Ja,Jh,Jc,Jf,Jr],[Jl,JJ,Jb,Ja,Jd,Jc,Jf],[Jl,JJ,Ja,Jd,Jc,Jf],[Jl,Jk,Je,Jd,Jv,Jj,Jf],[Jl,Jb,Ja,Ko,Je,Jd,Jg],[Jl,Jb,Ja,Kj,Je,Jt,Jc],[Jl,Jb,Ja,Je,Jd,Jx,Jf],[Jl,Jb,Ja,Je,Jd,Jx,Jg],[Jl,Jb,Ja,Je,Jt,Jc,JS],[Jl,Jb,Ja,Je,Jt,Jj,Jf],[Jl,Jb,Ja,Jt,Jh,Jc,Jf],[Jl,Jb,Ja,Jt,Ks,Jc,Jf],[Jl,Jb,Ja,JG,Jh,Jc,Jr],[Jl,Jb,Ja,JK,Jc,Jf,Jr],[Jl,Jb,Ja,Qm,Jc,Jf,Jr],[Jl,Jb,Ja,Jh,Jc,Jf,Jp],[Jl,Jb,Ja,Jh,Jc,Jg,Jr],[Jl,Jb,Ja,Jh,Jc,Jg,Jp],[Jl,Jb,Ja,Jh,Jj,Jf,Jr],[Jl,Jb,Ja,Kr,Jc,Jf,Jr],[Jl,Jb,Ja,Kr,Jc,Jf,Jp],[Jl,Jb,Je,Jd,QV,Jj,Jf],[Jl,Jb,Je,Jd,Jv,Jj,Jg],[Jl,Jb,Je,Jd,Jj,Jg,JS],[Jl,Jb,Je,Jd,Jj,Jg,JY],[Jl,Jb,Je,Js,Jv,Jj,Jf],[Jl,Jb,Je,Js,Xh,Jj,Jf],[Jl,Jb,Je,Js,Jj,Jf,JS],[Jl,Jb,J1,Jd,Jv,Jj,Jf],[Jl,Jb,J1,Jd,Jj,Jf,JS],[Jl,Jb,Jv,Jh,Jj,Jf],[Jl,Kd,Ja,Je,Jd,Jc,Jf],[J6,Jm,Jb,Ja,Je,Jt,Jc],[J6,Jm,Jb,Je,Jd,Jj],[J6,Jm,Jb,Je,Jd,Jj,Jf],[J6,Jm,Ja,Je,Jd,Jc,Jg],[J6,Jb,Ja,Je,Jt,Jc,Jf],[J6,Jb,Je,Jd,Jj,Jf,Jg],[J6,Jb,Je,Jd,Jj,Jg],[Qo,Jn,Jb,Ja,Je,Jd,Jg],[JD,JA,Jb,Ja,Jh,Jc,Jf],[JD,Jn,Jb,Ja,Je,Jd,Jg],[JD,Jn,Jb,Ja,Je,Jd,Jp],[JD,Kw,Jb,Ja,Je,Jd,Jg],[JD,J3,Jb,Ja,Je,Jc,Jg],[JD,JL,Jb,Ja,Je,Jc,Jg],[JD,0x00ff00ffffaaffaa,Jb,Ja,Je,Jc,Jf],[JD,JB,Jb,Ja,Jh,Jc,Jf],[JD,JB,Ja,Jh,Jc,Jf],[JD,Jm,Kn,Jb,Ja,Jd,Jc],[JD,Jm,Jb,Ja,Je,Jd,Jj],[JD,Jm,Jb,Ja,Je,Jt,Jc],[JD,Jm,Jb,Ja,Je,Jh,Jc],[JD,Jm,Jb,Ja,J2,Jd,Jc],[JD,Jm,Jb,Ja,Jh,Jc],[JD,Jm,Jb,Ja,Jh,Jc,Jf],[JD,Jm,Ja,Je,Jd,Jc,Jg],[JD,JE,Ja,Je,Jd,Jc,Jg],[JD,Jy,Ja,Jh,Jc,Jf],[JD,Jb,Ja,Je,Jd,Jj,Jg],[JD,Jb,Ja,Je,Qk,Jc],[JD,Jb,Ja,Je,KI,Jc,Jf],[JD,Jb,Ja,Je,Jh,Jc,Jg],[JD,Jb,Ja,JG,Jh,Jc,Jf],[JD,Jb,Ja,KI,Jh,Jc,Jf],[JD,Jb,Ja,KI,Jc,Jf],[JD,Jb,Ja,Qm,Jc,Jf],[JD,Jb,Ja,Jh,Jc,Jf,Jg],[JD,Jb,Ja,Jh,Jc,Jg],[JD,Jb,Ja,Jh,Jc,Jg,Jp],[JD,Jb,Ja,Jh,Jj,Jf],[JD,Jb,Ja,Kr,Jc,Jf],[J4,Jm,Jb,Je,Jd,Jj,Jf],[J4,Jk,Jb,Je,Jd,Jj,Jf],[J4,Jk,Ja,Je,Jd,Jc,Jg],[J4,Jb,Ja,Jh,Jc,Jf,Jg],[J4,Jb,Je,Jd,Jj,Jf,Jg],[J4,Jb,Jh,Jj,Jf],[JA,Jn,Jb,Ja,Je,Jd,Jg],[JA,Jn,Jb,Ja,Jd,Jh,Jg],[JA,Kx,Jb,Ja,Jd,Jc,Jf],[JA,Jm,Jy,Jb,Ja,Jd,Jc],[JA,Jm,Jb,Ja,Jq,Jh,Jc],[JA,JE,Jb,Ja,Jh,Jc],[JA,JE,Jb,Ja,Jh,Jc,Jf],[JA,Kz,Jy,Jb,Ja,Jd,Jc],[JA,Jy,Jb,Ja,Jd,Jc,Ku],[JA,Jy,Jb,Ja,Jd,Jc,Jg],[JA,Jy,Jb,Ja,KS,Jc,Jf],[JA,Jy,Jb,Ja,Jq,Jc,Jf],[JA,Jy,Jb,Ja,Jc,Jf,Jr],[JA,Jy,Jb,Ja,Jc,Jr],[JA,Jy,Ja,Jd,Jc,Jf,Jg],[JA,Jy,Ja,Jd,Jc,Jg],[JA,Jy,Ja,Jq,Jc,Jf],[JA,Jb,Ja,Jd,JG,Jc,Jg],[JA,Jb,Ja,Jd,JK,Jc,Jf],[JA,Jb,Ja,Jd,JX,Jc,Jf],[JA,Jb,Ja,Jd,JX,Jc,Jg],[JA,Jb,Ja,Jq,JG,Jc,Jf],[JA,Jb,Ja,Jq,Jh,Jc,Jg],[JA,Jb,Ja,JG,Jc,Jr],[JA,Jb,Ja,Jh,Jc,Jg,Jr],[JA,Jb,Ja,Jh,Jc,Jg,Jp],[Jn,JI,Jb,Ja,Je,Jf,Jp],[Jn,JH,Jm,Ja,Jd,Jf,Jg],[Jn,JH,Jk,Jb,Ja,Jd,Jg],[Jn,JH,Jk,Ja,Jd,Jf,Jg],[Jn,JH,Jk,Ja,Jd,Jg],[Jn,J3,Jb,Ja,Je,Jf,Jp],[Jn,JL,Jm,Ja,Je,Jd,Jf],[Jn,JL,Jk,Jb,Ja,Je,Jd],[Jn,JL,Jk,Ja,Je,Jd],[Jn,JL,Jk,Ja,Je,Jd,Jf],[Jn,JL,Jk,Ja,Je,Jd,Jg],[Jn,JL,Jb,Ja,Je,Jq,Jf],[Jn,JL,Jb,Ja,Je,Jf,Jr],[Jn,JL,Jb,Ja,Je,Jf,Jp],[Jn,Qs,Jk,Ja,Je,Jd,Jg],[Jn,JB,Ja,Je,Jd,Jf,Jg],[Jn,JB,Ja,Jd,Jh,Jf,Jg],[Jn,Jm,Ja,Je,Jd,Jf,Jp],[Jn,Jm,Ja,Jd,Jh,Jf,Jg],[Jn,Qw,Ja,Je,Jd,Jf,Jg],[Jn,JE,Ja,Je,Jd,Jf,Jg],[Jn,JE,Ja,Je,Jd,Jf,Jp],[Jn,Ji,Jk,Ja,Je,Jd],[Jn,Ji,Jk,Ja,Je,Jd,Jg],[Jn,Ji,Jb,Ja,Je,Jd],[Jn,Ji,Jb,Ja,Je,Jd,Jf],[Jn,Ji,Jb,Ja,Je,Jd,Jg],[Jn,Ji,Ja,Je,Jd,Jf],[Jn,Ji,Ja,Je,Jd,Jf,Jg],[Jn,Ji,Ja,Je,Jd,Jg],[Jn,Jy,Ja,Je,Jd,Jf,Jg],[Jn,Jy,Ja,Jd,Jh,Jf,Jg],[Jn,Jk,Jb,Ja,Je,Jd,Jp],[Jn,Jk,Jb,Ja,Jd,Jh,Jg],[Jn,Jk,Ja,Je,QS,Jd,Jg],[Jn,Jk,Ja,Je,Kq,Jd,Jg],[Jn,Jk,Ja,Je,Jd,Kc,Jg],[Jn,Jk,Ja,Je,Jd,Jq,Jg],[Jn,Jk,Ja,Je,Jd,Jh,Jg],[Jn,Jk,Ja,Je,Jd,Jf,Jp],[Jn,Jk,Ja,Je,Jd,Jg,KJ],[Jn,Jk,Ja,Je,Jd,Jg,QH],[Jn,Jk,Ja,Je,Jd,Jg,Jr],[Jn,Jk,Ja,Je,Jd,Jg,Jp],[Jn,Jk,Ja,Je,Jd,Jp],[Jn,Jk,Ja,Jd,Jh,Jf,Jg],[Jn,Jk,Ja,Jd,Jh,Jg],[Jn,Vb,Ja,Je,Jd,Jf,Jg],[Jn,KO,Ja,Je,Jd,Jf,Jg],[Jn,Jb,Ja,Je,Vd,Jd,Jg],[Jn,Jb,Ja,Je,Jd,KT,Jg],[Jn,Jb,Ja,Je,Jd,JG,Jg],[Jn,Jb,Ja,Je,Jd,JX,Jf],[Jn,Jb,Ja,Je,Js,Jf,Jg],[Jn,Jb,Ja,Je,Jt,Jf,Jg],[Jn,Jb,Ja,Je,Jh,Jf,Jp],[Jn,Jb,Ja,J1,Jd,Jf,Jg],[Jn,Jb,Ja,J2,Jd,Jf,Jg],[Jn,Jb,Ja,Jd,JG,Jh,Jg],[Jn,Jb,Ja,Jd,JX,Jh,Jf],[Jn,Jb,Ja,Jq,Jh,Jf,Jg],[Jn,Jb,Ja,Jh,Jf,Jg,Jr],[Jn,Jb,Ja,Jh,Jf,Jg,Jp],[Jn,Jb,Ja,Jh,Jf,Jp],[Kw,JE,Ja,Je,Jd,Jf,Jg],[Kw,Jk,Ja,Je,Jd,Jg,Jp],[Kw,Jb,Ja,Jh,Jf,Jg,Jp],[Kx,JB,Ja,Jd,JG,Jc,Jf],[Kx,Jb,Ja,JG,Jh,Jc,Jr],[Kx,Jb,Ja,KU,Jh,Jc,Jf],[Kx,Jb,Ja,Jh,Jc,Jf,Jr],[Qp,Jb,Ja,Je,Jc,Jf],[Qp,Jb,Ja,JG,Jh,Jc,Jf],[Qp,Jb,Ja,Jh,Jc,Jf],[K7,Ji,Jk,Ja,Je,Jd,Jc],[K7,Ji,Jb,Ja,Je,Jd,Jc],[K7,Ji,Ja,Je,Jd,Jc,Jf],[K7,Ji,Ja,Je,Jd,Jc,Jg],[K7,Jk,Ja,Je,Jd,Jc,Jg],[Vm,Jb,Ja,Je,Jd,Jc,Jg],[K9,Jb,Ja,Jt,Jc,Jf,Jg],[JI,JE,Ja,Je,Jc,Jf,Jg],[JI,Jb,Ja,Je,Jd,Jx,Jf],[Vn,Jb,Kd,Ja,Je,Jc,Jf],[Qa,Jm,Jb,Ja,Js,Jc,Jf],[Qa,Jb,Ja,Js,Jc,Jf,Jg],[JH,Jm,Ji,Jb,Ja,Jd,Jc],[JH,Jm,Jb,Ja,Js,Jc,Jf],[JH,Ji,Jk,Ja,Jd,Jc],[JH,Ji,Jk,Ja,Jd,Jc,Jg],[JH,Ji,Jb,Ja,Jd,Jc],[JH,Ji,Jb,Ja,Jd,Jc,Jf],[JH,Ji,Jb,Ja,Jd,Jc,Jg],[JH,Ji,Ja,Jd,Jc,Jf],[JH,Ji,Ja,Jd,Jc,Jf,Jg],[JH,Ji,Ja,Jd,Jc,Jg],[JH,Jb,Ja,Js,Jc,Jf,Jg],[JH,Jb,Ja,Jt,Jc,Jf,Jg],[Qb,Jm,Jb,Ja,Jd,Jc,Jf],[Qb,Jb,Ja,Jd,Jc,Jf,Jg],[KD,Jm,Jb,Ja,Jd,Jc,Jf],[KD,Jb,Ja,Jd,Jc,Jf,Jg],[KD,Jb,Ja,Js,Jc,Jf],[Qc,Jb,Ja,Jd,Jc,Jf,Jg],[0x00ff00cc00aa0088,Jb,Ja,Je,Jd,Jx,Jf],[J3,Jb,Ja,Je,Jd,Jx,Jf],[Vp,Jb,Ja,Je,Jc,Jf,Ke],[JL,JE,Ja,Je,Jc,Jf,Jg],[JL,Ji,Jk,Ja,Je,Jd,Jc],[JL,Ji,Jb,Ja,Je,Jd,Jc],[JL,Ji,Ja,Je,Jd,Jc,Jf],[JL,Ji,Ja,Je,Jd,Jc,Jg],[JL,Jk,Ja,Je,Jd,Jj,Jg],[JL,Jk,Ja,Je,Kc,Jc,Jg],[JL,Jk,Ja,Je,Jq,Jc,Jg],[JL,Jk,Ja,Je,Jc,Jg,Jr],[JL,Jk,Ja,Je,Jc,Jg,Jp],[JL,Jb,Ja,Je,Jd,Jx,Jf],[Vq,Jk,Ja,Je,Jd,Jc,Jg],[QI,Jb,Ja,Kp,Jd,Jc,Jf],[QI,Jb,Ja,Je,Js,Jc,Jf],[QI,Jb,Ja,J1,Jd,Jc,Jf],[0x050505050a0a0a0a,Ji,Ja,Je,Jd,Jc,Jg],[Q5,Jk,Ja,Jd,Jc,Jg],[KZ,Jk,Ja,Jd,Jc,Jg],[Qs,Ji,Ja,Je,Jd,Jc,Jg],[K0,Jk,Ja,Jd,Jc,Jg],[Q6,Jk,Ja,Jd,Jc,Jg],[Qt,Ji,Jk,Ja,Je,Jd,Jc],[Qt,Ji,Jb,Ja,Je,Jd,Jc],[Qt,Ji,Ja,Je,Jd,Jc,Jf],[Qt,Ji,Ja,Je,Jd,Jc,Jg],[0x11111111aaaaaaaa,Jb,Ja,Je,Jd,Jc,Jg],[Km,Ji,Jk,Ja,Je,Jd,Jc],[Km,Ji,Jb,Ja,Je,Jd,Jc],[Km,Ji,Ja,Je,Jd,Jc,Jf],[Km,Ji,Ja,Je,Jd,Jc,Jg],[Q8,Jk,Je,Jd,Jc,Jg],[VB,Jb,Ja,Je,Js,Jc,Jf],[J5,Jm,Jb,Ja,Jh,Jc,Jf],[J5,Jm,Jb,Je,Jd,Jj,Jf],[J5,Jk,Jb,Je,Jd,Jj,Jf],[J5,Jk,Ja,Je,Jd,Jc,Jg],[J5,Jb,Ja,Jh,Jc,Jf,Jg],[J5,Jb,Je,Jd,Jj,Jf,Jg],[J5,Jb,Jh,Jj,Jf],[QL,Jk,Jb,Je,Jd,Jj,Jf],[QL,Jk,Ja,Je,Jd,Jc,Jg],[Qv,JB,Ja,Jq,Jh,Jc,Jf],[Qv,Jb,Ja,Jq,Jh,Jc,Jf],[JB,Jm,Jb,Ja,Jd,JG,Jc],[JB,Jm,Ja,Jq,Jh,Jc,Jf],[JB,JE,Jb,Ja,Jh,Jc,Jf],[JB,Kz,Jb,Ja,Jd,Jc,Jf],[JB,Jy,Jb,Ja,Jc,Jf,Jr],[JB,Jy,Ja,Jd,Jc,Jf,Jg],[JB,Jy,Ja,Jq,Jc,Jf],[JB,JJ,Jb,Ja,Jd,Jc,Jf],[JB,Jb,Ja,Jd,JG,Jc,Jg],[JB,Jb,Ja,Jd,JX,Jc,Jf],[JB,Jb,Ja,Jq,JG,Jc,Jf],[JB,Jb,Ja,JG,KU,Jc,Jf],[JB,Jb,Ja,JG,Jc,Jf,Jr],[JB,Jb,Ja,JG,Jc,Jr],[JB,Ja,Jd,JG,Kt,Jc,Jf],[JB,Ja,Jd,JG,Jc,Jf,Jg],[JB,Ja,Jd,JG,Jc,Jg],[JB,Ja,Jd,JX,Jc,Jf,Jg],[JB,Ja,Jq,JG,Jc,Jf],[JB,Ja,Jq,Jh,Jc,Jf,Jg],[JB,Ja,Jh,Jc,Jf,Jg,Jr],[JB,Ja,Jh,Jc,Jf,Jg,Jp],[Ky,Ja,Je,Jd,Jc,Jg],[Ky,Ja,Jd,Jh,Jc,Jg],[VE,Jb,Ja,Je,Jd,Jx,Jf],[VE,Ja,Je,Jd,Jx,Jf,Jg],[Jm,Ji,JP,Jb,Ja,Jd,Jc],[Jm,Ji,JO,Jb,Ja,Je,Jc],[Jm,Ji,Jb,Ja,Je,Jd,Jj],[Jm,Ji,Jb,Ja,Je,Ju,Jc],[Jm,Ji,Jb,Ja,JU,Jd,Jc],[Jm,Ji,Jb,Ja,Jd,Jh,Jc],[Jm,Ka,Jb,Ja,Je,Jd,Jc],[Jm,JM,Jb,Ja,Je,Jd,Jc],[Jm,QO,Jb,Je,Jd,Jj,Jf],[Jm,Jy,Ja,Jq,Jh,Jc,Jf],[Jm,JJ,Jb,Ja,Jq,Jc,Jf],[Jm,Jk,Jb,Je,Jd,Jv,Jj],[Jm,Jb,Ja,Je,Jd,Jc,Ke],[Jm,Jb,Ja,Je,Jd,Jx,Jf],[Jm,Jb,Ja,Je,Js,Jj,Jf],[Jm,Jb,Ja,Jd,JK,Jc],[Jm,Jb,Ja,Jd,JK,Jc,Jf],[Jm,Jb,Ja,Js,Jh,Jc,Jf],[Jm,Jb,Ja,Js,Kr,Jc,Jf],[Jm,Jb,Ja,Ql,Jq,Jc,Jf],[Jm,Jb,Ja,Jq,JG,Jh,Jc],[Jm,Jb,Ja,Jq,Jh,Jj,Jf],[Jm,Jb,Ja,Jq,Ks,Jc,Jf],[Jm,Jb,Ja,Jh,Jc,Jf,Jp],[Jm,Jb,Ja,Ks,Jc,Jf,Jp],[Jm,Jb,JR,Je,Jt,Jj,Jf],[Jm,Jb,JR,J2,Jd,Jj,Jf],[Jm,Jb,Je,Jt,Jv,Jj,Jf],[Jm,Jb,Je,Jt,Xi,Jj,Jf],[Jm,Jb,J2,Jd,Jv,Jj,Jf],[Jm,Jb,Jv,Jh,Jj,Jf],[Jm,Ja,Ki,Je,Js,Jc,Jf],[Jm,Ja,Ko,Je,Jd,Jf,Jg],[Jm,Ja,JR,Je,Js,Jc,Jf],[Jm,Ja,Je,Jd,Jx,Jf,Jg],[Jm,Ja,Jq,Jh,Jc,Jf,Jg],[Jm,Ja,Jh,Jc,Jf,Jg,Jp],[Jm,JR,Je,Jd,Jj,Jf,Jg],[Jm,Je,Jd,Jv,Jj,Jf,Jg],[Jm,Je,Jd,Jj,Jf,Jg,JY],[VG,Ja,Je,Jd,Jc,Jf,Jg],[0x5555555522222222,Ja,Je,Jd,Jc,Jf,Jg],[J7,Jb,Ja,Je,Js,Jc,Jf],[J7,Jb,Je,Jd,Jj,Jf,Jg],[J7,Je,Jd,Jj,Jf,Jg],[JE,0x55ff55ff55aa55aa,Jb,Ja,Je,Jc,Jf],[JE,Qe,Ja,Je,Jc,Jf],[JE,Jy,Jb,Ja,Jh,Jc,Jf],[JE,KG,Jb,Ja,Je,Jc,Jf],[JE,KG,Jb,Ja,Jh,Jc,Jf],[JE,KG,Jb,Ja,Jc,Jf],[JE,Jb,Ja,Ql,Jc,Jf],[JE,Jb,Ja,JG,Jh,Jc],[JE,Jb,Ja,Jh,Jc,Jf,Jg],[JE,Jb,Ja,Jh,Jj,Jf],[JE,Jb,Ja,Ks,Jc,Jf],[JE,Ja,Je,Jd,Jj,Jf,Jg],[JE,Ja,Je,Jh,Jc,Jf,Jg],[JE,Ja,Jh,Jc,Jf,Jg],[JE,Ja,Jh,Jc,Jf,Jg,Jp],[Ji,JP,Jk,Ja,Jd,Jc],[Ji,JP,Jk,Ja,Jd,Jc,Jg],[Ji,JP,Jb,Ja,Jd,Jc],[Ji,JP,Jb,Ja,Jd,Jc,Jf],[Ji,JP,Jb,Ja,Jd,Jc,Jg],[Ji,JP,Ja,Jd,Jc,Jf],[Ji,JP,Ja,Jd,Jc,Jf,Jg],[Ji,JP,Ja,Jd,Jc,Jg],[Ji,Kn,Jb,Ja,Jd,Jc],[Ji,JO,Jk,Ja,Je,Jc],[Ji,JO,Jk,Ja,Je,Jc,Jg],[Ji,JO,Jb,Ja,Je,Jc],[Ji,JO,Jb,Ja,Je,Jc,Jf],[Ji,JO,Jb,Ja,Je,Jc,Jg],[Ji,JO,Ja,Je,Jc,Jf],[Ji,JO,Ja,Je,Jc,Jf,Jg],[Ji,JO,Ja,Je,Jc,Jg],[Ji,KA,Jb,Ja,Je,Jc],[Ji,Jk,Ja,KB,Je,Jd,Jc],[Ji,Jk,Ja,Je,Jd,Ju,Jc],[Ji,Jk,Ja,Je,Jd,Jv,Jc],[Ji,Jk,Ja,Je,Jd,Jc,JY],[Ji,Jk,Ja,Je,Jd,Jc,Jp],[Ji,Jk,Ja,Je,Jd,Jj],[Ji,Jk,Ja,Je,Jd,Jj,Jg],[Ji,Jk,Ja,Je,Ju,Jc],[Ji,Jk,Ja,Je,Ju,Jc,Jg],[Ji,Jk,Ja,JU,Jd,Jc],[Ji,Jk,Ja,JU,Jd,Jc,Jg],[Ji,Jk,Ja,Jd,Jh,Jc],[Ji,Jk,Ja,Jd,Jh,Jc,Jg],[Ji,Jb,Ja,Kj,Je,Jd,Jc],[Ji,Jb,Ja,KB,Je,Jd,Jc],[Ji,Jb,Ja,Je,Jd,Jt,Jc],[Ji,Jb,Ja,Je,Jd,Ju,Jc],[Ji,Jb,Ja,Je,Jd,Jv,Jc],[Ji,Jb,Ja,Je,Jd,Jc,JS],[Ji,Jb,Ja,Je,Jd,Jc,JY],[Ji,Jb,Ja,Je,Jd,Jc,Jr],[Ji,Jb,Ja,Je,Jd,Jc,Jp],[Ji,Jb,Ja,Je,Jd,Jj],[Ji,Jb,Ja,Je,Jd,Jj,Jf],[Ji,Jb,Ja,Je,Jd,Jj,Jg],[Ji,Jb,Ja,Je,Jt,Jc],[Ji,Jb,Ja,Je,Ju,Jc],[Ji,Jb,Ja,Je,Ju,Jc,Jf],[Ji,Jb,Ja,Je,Ju,Jc,Jg],[Ji,Jb,Ja,J2,Jd,Jc],[Ji,Jb,Ja,JU,Jd,Jc],[Ji,Jb,Ja,JU,Jd,Jc,Jf],[Ji,Jb,Ja,JU,Jd,Jc,Jg],[Ji,Jb,Ja,Jd,Jh,Jc],[Ji,Jb,Ja,Jd,Jh,Jc,Jf],[Ji,Jb,Ja,Jd,Jh,Jc,Jg],[Ji,Ja,Ki,Je,Jd,Jc,Jf],[Ji,Ja,KB,Je,Jd,Jc,Jf],[Ji,Ja,KB,Je,Jd,Jc,Jg],[Ji,Ja,K3,Je,Jd,Jc,Jg],[Ji,Ja,JR,Je,Jd,Jc,Jf],[Ji,Ja,JR,Je,Jd,Jc,Jg],[Ji,Ja,Kp,Jd,Jc,Jf],[Ji,Ja,Je,JU,Jd,Jc,Jg],[Ji,Ja,Je,QS,Jd,Jc,Jg],[Ji,Ja,Je,Kq,Jd,Jc,Jg],[Ji,Ja,Je,KC,Jc,Jf],[Ji,Ja,Je,Jd,Js,Jc,Jf],[Ji,Ja,Je,Jd,Ju,Jc,Jf],[Ji,Ja,Je,Jd,Ju,Jc,Jg],[Ji,Ja,Je,Jd,Kc,Jc,Jg],[Ji,Ja,Je,Jd,Jq,Jc,Jf],[Ji,Ja,Je,Jd,Jq,Jc,Jg],[Ji,Ja,Je,Jd,Jv,Jc,Jf],[Ji,Ja,Je,Jd,Jv,Jc,Jg],[Ji,Ja,Je,Jd,Jh,Jc,Jg],[Ji,Ja,Je,Jd,Jc,Jf,JY],[Ji,Ja,Je,Jd,Jc,Jf,Jp],[Ji,Ja,Je,Jd,Jc,Jg],[Ji,Ja,Je,Jd,Jc,Jg,JS],[Ji,Ja,Je,Jd,Jc,Jg,JY],[Ji,Ja,Je,Jd,Jc,Jg,KJ],[Ji,Ja,Je,Jd,Jc,Jg,QH],[Ji,Ja,Je,Jd,Jc,Jg,Jr],[Ji,Ja,Je,Jd,Jc,Jg,Jp],[Ji,Ja,Je,Jd,Jj,Jf],[Ji,Ja,Je,Jd,Jj,Jf,Jg],[Ji,Ja,Je,Jd,Jj,Jg],[Ji,Ja,Je,Js,Jc,Jf],[Ji,Ja,Je,Ju,Jc,Jf],[Ji,Ja,Je,Ju,Jc,Jf,Jg],[Ji,Ja,Je,Ju,Jc,Jg],[Ji,Ja,J1,Jd,Jc,Jf],[Ji,Ja,JU,Jd,Jc,Jf],[Ji,Ja,JU,Jd,Jc,Jf,Jg],[Ji,Ja,JU,Jd,Jc,Jg],[Ji,Ja,Jd,Jh,Jc,Jf],[Ji,Ja,Jd,Jh,Jc,Jf,Jg],[Ji,Ja,Jd,Jh,Jc,Jg],[Ka,Jk,Ja,Je,Jd,Jc,Jg],[Ka,Jb,Ja,Je,Jd,Jc,Jg],[Ka,Ja,Je,Jd,Jc,Jf,Jg],[Ka,Ja,Je,Jd,Jc,Jg],[VH,Ja,Je,Jd,Jc,Jg],[JM,Jk,Ja,Je,Jd,Jc,Jg],[JM,Jb,Ja,Je,Jd,Jc,Jf],[JM,Jb,Ja,Je,Jd,Jc,Jg],[JM,Ja,Je,Jd,Jc,Jf,Jg],[JM,Ja,Je,Jd,Jc,Jg],[JM,Ja,Je,Jd,Jc,Jg,Jp],[Kz,Jy,Ja,Jq,Jh,Jc,Jf],[Kz,Jb,Ja,KS,Jh,Jc,Jf],[Kz,Jb,Ja,Jq,Jh,Jc,Jf],[Qx,Jy,Jb,Ja,Jh,Jc,Jf],[Qx,Jb,Ja,Je,Jc,Jf],[Qx,Jb,Ja,Jh,Jc,Jf],[KE,Jb,Ja,Jd,Jc,Jf,Jg],[KE,Jb,Ja,Jt,Jc,Jf],[QN,Kn,Jb,Ja,Jd,Jc,Jf],[QN,Jb,Ja,Je,Jt,Jc,Jf],[QN,Jb,Ja,J2,Jd,Jc,Jf],[VM,Jb,Ja,Je,Jt,Jc,Jf],[QO,Jb,Ja,Je,Jt,Jc,Jf],[K2,Ja,Jd,Jh,Jc,Jg],[Jy,JJ,Jb,Ja,Jd,Jc,Jf],[Jy,Jb,QQ,Ja,Jd,Jc,Jf],[Jy,Ja,Je,Jc,Jf,Jg,Jr],[Jy,Ja,Je,Jc,Jf,Jg,Jp],[Jy,Ja,KS,Jh,Jc,Jf,Jg],[Jy,Ja,Jq,Jh,Jc,Jf,Ku],[Jy,Ja,Jq,Jh,Jc,Jf,Jg],[Jy,Ja,Jh,Jc,Jf,Jg,Jr],[Jy,Ja,Jh,Jc,Jf,Jg,Jp],[KG,Jb,Ja,Jc,Jf,Jr],[JJ,Jb,Ja,Je,Jq,Jc,Jf],[JJ,Jb,Ja,Jd,Jc,Jf,Jg],[JJ,Jb,Ja,Jd,Jj,Jf],[JJ,Jb,Ja,Jt,Jc,Jf],[JJ,Jb,Ja,Jq,Jh,Jc,Jf],[JJ,Jb,Ja,Jq,Jc,Jf],[JJ,Jb,Ja,Jv,Jc,Jf],[JJ,Jb,Ja,Jc,Jf,Jr],[JJ,Ja,Jd,Jc,Jf,Jg],[Jk,Jb,Ja,Ko,Je,Jd,Jg],[Jk,Jb,Ja,Je,Jd,Jx,Jf],[Jk,Jb,Ja,Je,Jd,Jx,Jg],[Jk,Jb,Ja,Jh,Jc,Jf,Jp],[Jk,Jb,Ja,Jh,Jc,Jg,Jr],[Jk,Jb,Ja,Jh,Jc,Jg,Jp],[Jk,Jb,Je,Jd,Jv,Jj,Jg],[Jk,Jb,Je,Jd,Jj,Jg,JS],[Jk,Jb,Je,Jd,Jj,Jg,JY],[Jk,Jb,Jv,Jh,Jj,Jf],[Jk,Ja,Ko,Je,Jd,Jf,Jg],[Jk,Ja,Ko,Je,Jd,Jg],[Jk,Ja,Je,Jd,Xc,Jc,Jg],[Jk,Ja,Je,Jd,Ju,Jc,Jg],[Jk,Ja,Je,Jd,Kc,Jj,Jg],[Jk,Ja,Je,Jd,Jq,Jj,Jg],[Jk,Ja,Je,Jd,Xg,Jc,Jg],[Jk,Ja,Je,Jd,JX,Jc,Jg],[Jk,Ja,Je,Jd,Jx,Jf,Jg],[Jk,Ja,Je,Jd,Jx,Jg],[Jk,Ja,Je,Jd,Jj,Jg,Jr],[Jk,Ja,Je,Jd,Jj,Jg,Jp],[Jk,Ja,Je,Ju,Jc,Jg],[Jk,Ja,Je,Jh,Jc,Jg,Jp],[Jk,Ja,JU,Jd,Jc,Jg],[Jk,Ja,Jd,JX,Jh,Jc,Jg],[Jk,Ja,Jd,Jh,Jj,Jg],[Jk,Ja,Kc,Jh,Jc,Jg],[Jk,Ja,Jq,Jh,Jc,Jf,Jg],[Jk,Ja,Jq,Jh,Jc,Jg],[Jk,Ja,Jv,Jh,Jc,Jg],[Jk,Ja,Jh,Jc,Jf,Jg,Jp],[Jk,Ja,Jh,Jc,Jg,Jr],[Jk,Ja,Jh,Jc,Jg,Jp],[Jk,K3,Je,Jd,Jj,Jg],[Jk,JR,Je,Jd,Jj,Jf,Jg],[Jk,JR,Je,Jd,Jj,Jg],[Jk,Je,Jd,Jv,Jj,Jf,Jg],[Jk,Je,Jd,Jv,Jj,Jg],[Jk,Je,Jd,Jj,Jf,Jg,JY],[Jk,Je,Jd,Jj,Jg,JS],[Jk,Je,Jd,Jj,Jg,JY],[Qy,Ja,Jd,Jh,Jc,Jg],[KO,Ja,Je,Jd,Jj,Jf,Jg],[Jb,Kd,Ja,Jh,Jc,Jf],[Jb,Kd,Je,Jd,Jj,Jf],[Jb,QQ,Ja,Jq,Jh,Jc,Jf],[Jb,Vc,Ja,Je,Js,Jc,Jf],[Jb,Ja,Je,V8,Jc,Jf,Jp],[Jb,Ja,Je,Jd,KT,Jj,Jg],[Jb,Ja,Je,Jd,Jq,Jx,Jf],[Jb,Ja,Je,Jd,Jc,Ke,Jg],[Jb,Ja,Je,Jd,Jx,Xq,Jf],[Jb,Ja,Je,Jd,Jx,Jf,Jr],[Jb,Ja,Je,Jd,Jx,Jf,Jp],[Jb,Ja,Je,Jd,Xo,Jf,Jg],[Jb,Ja,Je,Js,QV,Jc,Jf],[Jb,Ja,Je,Js,Jj,Jf,Jg],[Jb,Ja,Je,Xd,Jc,Jf,Jp],[Jb,Ja,Je,Jt,Jc,Jf,Vi],[Jb,Ja,Je,Jt,Jj,Jf,Jg],[Jb,Ja,Je,Ju,Jc,Jf,Jg],[Jb,Ja,Je,Jq,JG,Jc,Jg],[Jb,Ja,Je,Jq,JX,Jc,Jf],[Jb,Ja,Je,JG,Jc,Jg,Jp],[Jb,Ja,Je,JK,Jc,Jf,Jr],[Jb,Ja,Je,JX,Jc,Jf,Jr],[Jb,Ja,Je,JX,Jc,Jf,Jp],[Jb,Ja,Je,0xfff0fff0ffaaffaa,Jc,Jf,Jg],[Jb,Ja,Je,0xfff5fff5ffa0ffa0,Jc,Jf,Jg],[Jb,Ja,Jd,JG,JK,Jc,Jf],[Jb,Ja,Jd,JG,Jc,Jf,QX],[Jb,Ja,Jd,JK,Jc,Jf,Jg],[Jb,Ja,Jd,JK,Jc,Jg],[Jb,Ja,Jd,JK,Jj,Jf],[Jb,Ja,Jd,Jh,Jx,Jf],[Jb,Ja,Jd,Jh,Jx,Jf,Jg],[Jb,Ja,Js,JK,Jc,Jf],[Jb,Ja,Js,Jh,Jc,Jf,Jg],[Jb,Ja,Js,Kr,Jc,Jf,Jg],[Jb,Ja,Jt,Jh,Jc,Jf,Jg],[Jb,Ja,Jt,Ks,Jc,Jf,Jg],[Jb,Ja,KS,Jh,Jc,Jf,Ku],[Jb,Ja,Kc,Jh,Jc,Jf,Jg],[Jb,Ja,Jq,JG,Jh,Jc,Jg],[Jb,Ja,Jq,KI,Jc,Jf],[Jb,Ja,Jq,JK,Jc,Jf],[Jb,Ja,Jq,JX,Jh,Jc,Jf],[Jb,Ja,Jq,Jh,Kt,Jc,Jf],[Jb,Ja,Jq,Jh,Jc,Jf,Ku],[Jb,Ja,Jq,Jh,Jj,Jf,Jg],[Jb,Ja,Jv,JK,Jc,Jf],[Jb,Ja,JG,KU,Jh,Jc,Jg],[Jb,Ja,JG,Jh,Kt,Jc,Jr],[Jb,Ja,JG,Jh,Jc,Jg,Jr],[Jb,Ja,JG,Jh,Jc,Jg,Jp],[Jb,Ja,JK,Jh,Jc,Jf,Jr],[Jb,Ja,JK,Jc,Jf,Jr],[Jb,Ja,JX,0xfff0fff0ffa0ffa0,Jh,Jc,Jf],[Jb,Ja,JX,Jh,Jc,Jf,Jr],[Jb,Ja,JX,Jh,Jc,Jf,Jp],[Jb,Ja,KU,Jh,Kt,Jc,Jf],[Jb,Ja,Jh,Kt,0xfffafffaffaaffaa,Jc,Jf],[Jb,Ja,Jh,Kt,Jc,Jf,Jr],[Jb,Ja,Jh,Jc,Jf,Ke],[Jb,Ja,Jh,Jc,Jf,QX,Jr],[Jb,Ja,Jh,Jc,Jf,Ku,Jr],[Jb,Ja,Jh,Jc,Jf,Ku,0xffffffffffa0ffa0],[Jb,Ja,Jh,Jj,Jf,Jg,Jr],[Jb,Ja,Jh,Jj,Jf,Jg,Jp],[Jb,Ki,Je,Js,Jj,Jf],[Jb,Ki,J1,Jd,Jj,Jf],[Jb,Kj,Je,Jt,Jj,Jf],[Jb,Kj,J2,Jd,Jj,Jf],[Jb,JR,Je,Jd,Jx,Jf],[Jb,JR,Je,Jd,Jx,Jf,Jg],[Jb,JR,Je,Js,Jj,Jf],[Jb,JR,Je,Jt,Jj,Jf],[Jb,Je,Jd,Jv,Jx,Jf],[Jb,Je,Jd,Jv,Jx,Jf,Jg],[Jb,Je,Jd,Jx,Jf,Jg,JS],[Jb,Je,Jd,Jx,Jf,Jg,JY],[Jb,Je,Jd,Jx,Jf,JS],[Jb,Je,Jd,Jx,Jf,JY],[Jb,Je,Jd,Jj,Jf,Ke],[Jb,Je,Js,Jj,Jf,JS],[Jb,Je,Jt,Jj,Jf,JS],[Jb,Jv,Jh,Jj,Jf,Jg],[Kd,Ja,Je,Jd,Jc,Jf,Jg],[Qz,Ja,Jd,Jh,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 473) (nx := stop_x_5) (decHints stop_P 2881 [0xf7b10fdd2dfef2df,0x1f2df6bf2df50f22,0x2dfea0df6435f50f,0x03f35f22f5f2dfcf,0xf7c535391f1357f4,0x1f21ad8d12ad3496,0x202f850dfa1b13f7,0xd2df7b5ced2df70f,0x581f71f7b7b0dfaf,0x45f71f2191f8d31f,0xd55f31f950df5b81,0xd358dad350664f58,0xf13f8d30e0df91f8,0xc28f1d40c3f45f81,0xb63e2df0de40df65,0x74f43f68f065b5c3,0x80f12b074ff0f534,0x1df7d80fc70dfc3f,0xcbf84fcb1df84fc9,0xbf0cf1b0dc1df85f,0xbf0cf1c85f1d1dfe,0xbd1df8cfbfad1dff,0x0cfad1df8d1df1b0,0xb02530bb404cd1df,0xfc60df065fc60df2,0xfc32df85fc12df65,0xf52fa0f802df242d,0x02df852dfc5f252d,0xdf52fa02df952df9,0xdfdcf52fb02dfa52,0x5f2f52df23f1bc02,0x94f21262df162dfc,0x62dfa62df762df5b,0x7fe7fd72df212dfb,0x72dfb5fe72dfa5fd,0xfe7f282dfa0fd7ff,0x2dfaafe7f382dfd6,0xf82df33f8112df98,0x312df392df212df1,0x2df9b1bb1592dfa2,0xd92df40f7b40f551,0x0f3b75f3c142f75f,0xf812df32a2df3b64,0xf3e0f090f8cd0f90,0x2f60f1b38f60f060,0xf1311dfe0f5b90f3,0x5fa22df922dfb22d,0xf8c532df932dfec9,0xfb62df1c1f82df95,0x1b662df272df762d,0x572df872dfaf62df,0xd72df11b282dff3f,0xf7bd92dfa5ff72df,0x040b2dfa438f8c42,0x5c2dfcb2df180f1b,0xfa5f123fa0f33f1b,0xc5f7b17b1a0f1bd6,0x3b64e2df0de40df6,0x4f4b304b94f05b5c,0x01b01b7e2df01b09,0xf65f47af01b8e2df,0x01d032f1d25fee2d,0xee2df1b25f0d0f1d,0x90ffe2dffb3d90f6,0xde0f3b0f2df0584f,0xdfcd60f25f60f401,0xb5b40fcb27b206f2,0x26f2df3b305b40fc,0xf03b2c026f2df530,0x30f4092404035b75,0xb7f2df20242025b1,0x0f74f3b2123b2623,0x2df262fb92df43ff,0xbb4b62ffc272fa50,0xf72f7b72f5d5f8b2,0xf4b625e6f72f29d5,0x7d07f0a85ca4f672,0xc0df430b4f53fa1f,0xf17f2c848f063f82,0xf8e5f0e5f30b1f58,0xf27fe5f8c1fa602d,0x73f02a2df111dfb1,0x80804c4fc1f8cc1f,0x80308d1f20f107f0,0xbaf801d48f0817f0,0xf86080830f8d01df,0xf63f8a80df83d3c1,0xffba1f490df20fc1,0x490df53f3c4fbe2d,0xf20f03bbaf03bb4f,0x0bb0808043b03bb1,0xf2dfd4f1d4f4b153,0x4f4cf2df5601f16b,0xf1401e2df37f01fd,0xf49b1dfc0f474f01,0x60df02b83f1e1ff5,0x01bb60df93f093fb,0xbdd4c90df482f78f,0x92fb3fcaf06f02b1,0x0070dff1f144f02b,0xbc47f006fb3f8d9d,0xfb0f1b093ff1f4ad,0xfb0f182fa3f01080,0xba0df070df10070d,0xa2f02b1070df47f0,0x2dff5f3e0df070df,0x107f0caf92f4ad2c,0xb57fc3f05b81044f,0xff1f8e4f088f44f2,0x1011b083f91f1044,0xdf04344f57fddb0f,0x44f088fdda2f8cd2,0xf00f190dfdc6e1f3,0x2ff4f7d00fa16f05,0x7bc2f7de50df3d6b,0xd3f21f98f7d3f0df,0x21f611fc2f21f11f,0x7d26fa8f4eb1dffd,0xdfc8fb8fca1dfb8f,0xf791df342dfbdd81,0xf5bf69f691dfe81d,0xb1dfaf4f46f36f98,0x2dfbd7d0b1df00f2,0xd8fd2ff81df15ff4,0xf6c597f7c405f09f,0x91df0bf1bfbd462d,0x2dfbda16f2bfe8fd,0xe91dfe3f19fe2f56,0x1dfb2f2a1dffdf8f,0xdf56ff5f4bf77faa,0x9f7d87f09f59f190,0xc2f87f98fd3f89f5,0x6a1df79f00f67ffd,0xf00f3bfae50df99f,0xf39f7b7d11fa9f10,0x9fe50df7b21f7d6b,0xf21fb9f7d79f49f2,0xb7b0df7b99fa9f2b,0x6f981df77f7d89f7,0x7d00f9b0df2a1df4,0xbffdeaffafb9f6bf,0xfd3e50dfc0f37c57,0x7c79faa1df6190df,0x6f77ffdac0f5b7bf,0xda1fdc87f67ca7f2,0x6370df3dc8fa9f3e,0xfa1f84fc8fb8f6bf,0x4fb9f99f59fa8f4b,0xfa7f5d81dfdcb8f8,0xbf470df53f3d7ce1,0xf9bf370df9bfc9f8,0xdf3c1df2b05b4f8b,0x3f2c1df1b7af02c1,0x1d3c1df1bcd09af8,0x4f4c1df30883f1b0,0xca18ce4f0808085e,0x2df8ceca14c5b274,0x8f4ca18f62df1c37,0xf430d6bc0dfaeaf9,0xf4a0df380fa2dfdb,0xb2df81d1df1cc12d,0x0d1df8cad12df800,0xf4f5b87d1dfb6f1c,0x041c2d1df8ce12df,0xf1baf12df05f5b8c,0xc022df16fa1c5d1d,0xfdf0df1c6d1df8c1,0x5b43804dca3d5bb2,0xcffc264f5b4bd1df,0x2e1df450d60d64a0,0x11fc2fd3f7b17b8c,0x3f2830d621f3e1df,0xe1df17ba8cc62dff,0x7b5e1df17b10f7b4,0x10f7b6e1df17b10f,0x11c10f7b7e1df17b,0xf5b278e1df188cfa,0xdf1c1bd62dfa18cc,0x1bda1c8ce62df472,0xc0bbdabd5b79e1df,0xd310f7bae1df1bd6,0xb7fce1df0d02df63,0x266fb7f3b3e02df4,0xf46e9f261f2df66f,0xee1dfe9f66f65f2d,0xf04b7fe9f2af2df4,0xb2bc02cf40f9f1f9,0xf2cf0d70df21cf02,0x7f076f22f1df5b1c,0x8076f8ad20254f2c,0x2f60df86f2cf2a1b,0x8dcd01cf86f896f0,0x1d3cf03c1dfdf1df,0x1f7af4065f4cf91f,0xf1df02c1df9f1df9,0xf2b9f1df0df1df42,0x60df20f60df4cf54,0x60df3cf2b26c0dff,0x1e0df2f60df05cff,0x1df022b6cf54f26f,0x86f363f54f217f4c,0xf2df04cf54f1496f,0x8f354f06cf5cf1bd,0x1d50dfef1df163fa,0xdfff1df167f8b0df,0x2df9f0df202dfd50,0xdf6981df8b0df110,0x5ca5c65e2df0de40,0x22df722dfa22df2a,0x2df632df4c702df5,0xdf6c702dfe22df33,0xc32df252df1c2f52,0x8f22df452dff62df,0xcd32df552df5bf3f,0x02df242df2952df8,0x8c502dfb92df27b8,0x0df11af9d40602df,0x9c2df93f2c2df075,0xe02df17b27fbc6af,0x2df0de40df6d02df,0xf312df3b303ba66e,0xdf802df2a02df8d7,0xf112dfcb2df287e2,0x5c2df0808c02dfd7,0xbc0bc08bc2df0808,0xf4051cf8650df58f,0xf0e5fbc40b1f4b5a,0x52c04be5f46af86a,0xf4b302a4092b62fa,0x14040311af53011a,0x14b8c2df101414b6,0x2df4b14b121b7f4b,0xffba5c312df07b21,0xfbac2dfdcc1f9c2d,0xb17b72facbc1fb8f,0xf19512dffaf72fac,0x612df63c6412df40,0x1b82f04c1b3040f1,0xcc0df712df1b78f0,0x1b2f1df01b01bbc0,0xdf04b0dc390f1b60,0xb0e0f7cf4b04b712,0xf7cf101b01b04b04,0x7cf1bb80df1b912d,0x8fc80dfdd1bc80df,0xdf3fb3c2df90f1bc,0xdfc4f8bfc80dfd81,0xf122df622df1c550,0xa2b2df7b2df1842d,0x22df1c550dfe81df,0x2df30752df222df8,0x81df4b2dfef0df3b,0x2dfc22df1c550dff,0x0bfa5b2dfb72df32,0x2dfd22df24f1cf3f,0xdfc72df1c6b2df42,0xdff22df1c2e3fef0,0x32df8c4c852dfe22,0xa50df032df122df1,0x50df2b2df8b2df4c,0x2df432df8c4c36fa,0xdf40a50df232df22,0xd8f4b2dfa50df3b2,0xdf322dfa32df8cec,0xe8f5b2dfa50df732,0xfb32df150df8ce2f,0x832df8c6b2df422d,0x32df8c4cf8fa50df,0x4d0dfc32df522dfd,0x42df8c42dfcc2df1,0xc2df1bcfa10d1df9,0xaacf8bda1ae42dfe,0x2df9cf3c1c42dfbd,0xf1c17b11c1abcf03,0x2df1c292df7bfc2d,0xc2dfe2fbd442dfe4,0xf8622df0af8e1dfc,0xf7c1dfa42df9cfe2,0x1dfe2f87b2df0d2d,0xf0af1ef0df1f3f69,0xf0d2dfadd1df132d,0x8c791df550df8b2d,0xd2dfae32df1942df,0xf8c882dfbb2df182,0xff52df46f270dfac,0x85b21d1df952dffc,0x2df5b22d1dfb52df,0x362df25b262df216,0xdecfdcf5bbd5b25b,0x32df352dffc2fcfb,0x530521c25b162df2,0x92df262df1c392df,0x52df7bda6f362df4,0xdf252df84c722df5,0xdfe2fcbfa52df5d0,0x2f352df8822df652,0x2f5308c1dfc52dfe,0x2df452df5b27d2fe,0xef0dff3fcd1df233,0xed1df432df652df2,0x2df8c15f550df403,0xb2df405bf32df2b5,0xdf2afdcf8c982dfc,0xdf09f270dfecfa82,0xf1c192df092dff82,0xf1392df4e1df292d,0xdf1c15e1df1c492d,0x2dfe72df532df662,0x762df8cec922df57,0x1fbf282df1b7d0df,0xca15d1df482df1ba,0x182df6d1df582df8,0x2df982df882df81c,0x2df692df1592dfa8,0xdf1ceb2dfef1dfb8,0xcbdac82dfbda1792,0x2df6e1df892df1c6,0x1df1cbd6c7e1df99,0x2dfd82df1bbd6cae,0xdf1c1092dfbd6ce8,0xc1a592df732df072,0xdf792df1c892df11,0x72df1c192dfbd862,0xf1cbd832df172df7,0x2df1c992df6c692d,0xdf872df962dfbd08,0xdfb62df0b1becb22,0x972dfebf382df8d0,0xf072dfe2f1bc22df,0x72dfd91dfbbf682d,0x172dfe2f8cd22dfa,0x1e91dfac1df782df,0xdf10b932df272dfa,0xdf972df1ef0df8d1,0x550dffd1dff3fa32,0xfb32dfa72df1c1bf,0xdf182df772df550d,0xdf11b482df19f0e1,0xdf4af11bf72df042,0xf270dfc82df8cd82,0xdfff1df8c582df2b,0x1c2df3af142df182,0xc270df082dfb82df,0x1df270df8ce82df1,0x92dfc92dfa92df2a,0x110f7b1cf92df7be,0xca13bf6f0df11c17,0x2df4ca029f1a2df4,0xc56f3a2df2a2df4a,0x8a2df6a1df9a2dfe,0xdff7f76a2df0a2df,0xfaa2df8c7a2df590,0xa2df39f590df3e1d,0xdf40c9f49f3e1dfb,0x9d028fcaf876f2c2,0xc7f0876fbc4006f8,0x0bc1b2c01b4c3a3f,0xc1670dfa1b01bc7f,0xdf1af1160df385f3,0xdf71f18ab2dfaea2,0xb2c2df1b9d77f8f0,0xfca2df4c1bb50df2,0x40847f0854f8aa1d,0xf1b4adf1f38ad92f,0xa2fda2dfab2df3b0,0xbc01b01b084bf13f,0x2f6afa0f1b9c2dfa,0x2f5af102f1850df0,0x850df18c2df02f10,0xf9d052f1bc6af101,0xf70f2c2df2cf2c2d,0xf33f9c2df380df02,0x73f6aff01df5af02,0x2df02f1ce1df02f1,0xf1bc11b6af23f18c,0xca1dfae0df1bac2d,0xac40df6f42dfa0f1,0xf5bc40df7d2dfa6f,0x5b0df1bdcffb2a2d,0x2df59f1b3a2dfecf,0x17b262df266f7b16,0x25b1c92df362df5b,0xbbbd2df121bb1410,0xb562df342df462df,0xdf8c17b00f7b00f7,0x7b69f8a17d1df2d2,0x2dfaef1df17b27b1,0xd2dfc40df9d2df86,0x2df442df302df5c6,0xf0df8d2dfc40df96,0x1d2dfad2dfc40dfa,0x7b5d2df17bf7f17b,0xfe2f6a2df8cdc2df,0xdf9e1dfec2dffc2d,0xdfe2f84cbc1df3d2,0x9fa7a2df4c5bf0b1,0xf550df1e1dff3f17,0xb102dfff1df12b1d,0x082df17b14d2df8c,0x2dfcb7bcbbd2df7b,0xb882df11d2df7b5d,0xfb982df89f101dff,0xffba82df289c0df8,0xcb8b82df187f911d,0x50f7b17b1bd2df7b,0xf9a2dfc82df9b0df,0xf0df11bd82df1899,0x202dfab2dffba9f2,0x2df1a2dfe82dfacf,0x70df5d2dfaa2dfba,0x0dfcb81f4d2df7b5,0x7b1c89bfb9f6bf57,0xdf7b1c7bcb292df1,0xdf27b2cb392df6d2,0xf7d2df7b17bcb492,0xbcff9fd4f7b1592d,0x7babd2df7b1692df,0x2df792df8d2df22f,0xb7b892df3c7b2ae9,0xe42df7b19d2df7bc,0xbf92dfa92df992df,0x2df17b6cad2df7bc,0xffd0df8cd2df5bb1,0xbf2df40e2df19b1d,0x2df4049d4c2df43f,0x4b50dff0fcf2df1e,0x0dfbc01e2df40dbf,0x62e2df1501b3d3b5,0xe2df9e2dfac0df0d,0xf61f2df5f2dfd1f2,0xff6f62f2df0d402d,0x3f2df0d912df0e2d,0x1f64f2df0d6912df,0x3b26f2df60dc2dfd,0x1dc3804e2df4a0df,0xfe2f6e2dfbc0df4b,0x45b7bfabf1b4c897,0xdf30a4a0df305b40,0x2bc50df7af8cdbc0,0xf31f25fee2dfd7f8,0xdf8fe2dfd7f2950d,0x31f231f2cb1dfde0,0xf2dfcd31fcd7f2df,0x0df69e2df0d631f0,0x0d60d60d8f2df6e4,0xe40df3f2df62f2df,0x2df0d69f2df1d2df,0xd36825f5be7f264f,0xdc361b1b0df34083,0x3f28f8fa0df3401b,0x86f8bb0df3fb8d0b,0xd25f112df2808080,0x20f0624080496f01,0x27f2df31f29e2df5,0xb044f3cf1b68f31f,0xf4cf1b91f09f1df1,0xf1b5cfab2df04391,0x3f7afcda7f345fd9,0xdf25fc02dfee2dfc,0x31f2d0df0f2df812,0x8d8f70dfcd55f7af,0xf44d2df6cf057f40,0xb8d09afdf1df1b88,0xf3bd02df1f2df401,0xdf1d4ce2dfcdaf2d,0xf2df6057cf180c50,0x4f2df607cf5d2df3,0x23b0212df23b020f,0x2fc22b9c2130f2fc,0x9b2b4b3c13c5f14b,0x0df60d61f3c19c12,0xa4f0d7d2dfe6f6a9,0xc23b03312df23b05,0xf602cd5f4b034b0f,0xf60d8f2df60dee1d,0xf9f2df8d2df37fda,0xd50d612df9d2df03,0xa4f7c612dfad2df0,0xdf60d412df6c40df,0xdf60d6412df0da90,0xf2df30f6e6f7ca90,0x0dfaf2df3be02df5,0x0512df3b2e1df4c5,0xc14b94f103b02c3b,0x1262be9f604b0313,0x435f01f6912bd2df,0xf28f2df9f2df62b6,0xfa002dfbf2dfcf2d,0xeb1df2e0df1bdf2d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 704 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[Kh,Jb,Ja,Je,Jd,Jc,Jf,Jg],[JQ,JA,Jb,Ja,Je,Jd,Jc,Jf],[JQ,JA,Jb,Ja,Jd,Jh,Jc,Jf],[JQ,JB,Jb,Ja,Je,Jd,Jc,Jf],[JQ,JB,Jb,Ja,Jd,Jh,Jc,Jf],[JQ,Jb,Ja,Je,Jd,Jc,Jf],[JQ,Jb,Ja,Je,Jd,Jc,Jf,Jg],[JQ,Jb,Ja,Jd,Jh,Jc,Jf],[JQ,Jb,Ja,Jd,Jh,Jc,Jf,Jg],[Qn,JA,Jb,Ja,Je,Jd,Jc,Jf],[Qn,JA,Jb,Ja,Jd,Jh,Jc,Jf],[Qn,Jb,Ja,Jd,Jh,Jc,Jf],[Jl,J4,Jb,Ja,Je,Jd,Jc,Jf],[Jl,JA,Jb,Ja,Je,Jd,Jc,Jf],[Jl,JA,Jb,Ja,Jd,Jh,Jc,Jf],[Jl,Jn,Jb,Ja,Je,Jd,Jf,Jg],[Jl,Jn,Jb,Ja,Je,Jd,Jg],[Jl,Qa,Jb,Ja,Js,Jc,Jf],[Jl,JH,Jm,Jb,Ja,Jd,Jc],[Jl,JH,Jm,Jb,Ja,Jd,Jc,Jf],[Jl,JH,Jm,Ja,Jd,Jc,Jf],[Jl,JH,Jk,Ja,Jd,Jc,Jf],[Jl,JH,Jb,Ja,Jd,Jc,Jf,Jg],[Jl,JH,Jb,Ja,Jd,Jc,Jg],[Jl,JH,Jb,Ja,Js,Jc,Jf],[Jl,Qb,Jb,Ja,Jd,Jc,Jf],[Jl,KD,Jb,Ja,Jd,Jc,Jf],[Jl,J3,Jb,Ja,Kp,Jd,Jc,Jf],[Jl,J3,Jb,Ja,Je,Jd,Jc,Jg],[Jl,J3,Jb,Ja,Je,Jd,Jj,Jf],[Jl,J3,Jb,Ja,Je,Js,Jc,Jf],[Jl,J3,Jb,Ja,Je,Jq,Jc,Jf],[Jl,J3,Jb,Ja,J1,Jd,Jc,Jf],[Jl,JL,Jb,Ja,Je,Jd,Jc,Jf],[Jl,JL,Jb,Ja,Je,Jd,Jc,Jg],[Jl,Q3,Jb,Ja,Je,Jd,Jc,Jf],[Jl,QI,Jb,Ja,Je,Jd,Jc,Jf],[Jl,KZ,Jb,Ja,Jd,Jc,Jf],[Jl,K0,Jb,Ja,Jd,Jc,Jf],[Jl,K1,Jb,Ja,Je,Jd,Jc,Jg],[Jl,K1,Jb,Ja,Je,Js,Jc,Jf],[Jl,K1,Jb,Ja,J1,Jd,Jc,Jf],[Jl,Km,Jb,Ja,Je,Jd,Jc,Jg],[Jl,VB,Jb,Ja,Je,Jd,Jc,Jf],[Jl,J5,Jb,Ja,Je,Jd,Jc,Jf],[Jl,JB,Ja,Je,Jd,Jc,Jf],[Jl,JB,Ja,Jd,Jh,Jc,Jf],[Jl,Jm,Kn,Jb,Ja,Jd,Jc],[Jl,Jm,KA,Jb,Ja,Je,Jc],[Jl,Jm,Jb,Ja,Kj,Je,Jd,Jc],[Jl,Jm,Jb,Ja,Je,Jd,Jt,Jc],[Jl,Jm,Jb,Ja,Je,Jd,Jv,Jc],[Jl,Jm,Jb,Ja,Je,Jd,Jc,JS],[Jl,Jm,Jb,Ja,Je,Jd,Jc,Jr],[Jl,Jm,Jb,Ja,Je,Jd,Jj],[Jl,Jm,Jb,Ja,Je,Jd,Jj,Jf],[Jl,Jm,Jb,Ja,Je,Jt,Jc],[Jl,Jm,Jb,Ja,J2,Jd,Jc],[Jl,Jm,Jb,Ja,Jd,Jh,Jc],[Jl,Jm,Jb,Ja,Jd,Jh,Jc,Jf],[Jl,Jm,Ja,Ki,Je,Jd,Jc,Jf],[Jl,Jm,Ja,JR,Je,Jd,Jc,Jf],[Jl,Jm,Ja,Kp,Jd,Jc,Jf],[Jl,Jm,Ja,Je,KC,Jc,Jf],[Jl,Jm,Ja,Je,Jd,Js,Jc,Jf],[Jl,Jm,Ja,Je,Jd,Jq,Jc,Jf],[Jl,Jm,Ja,Je,Jd,Jv,Jc,Jf],[Jl,Jm,Ja,Je,Jd,Jc,Jg],[Jl,Jm,Ja,Je,Jd,Jj,Jf],[Jl,Jm,Ja,Je,Js,Jc,Jf],[Jl,Jm,Ja,J1,Jd,Jc,Jf],[Jl,Jm,Ja,Jd,Jh,Jc,Jf],[Jl,J7,Jb,Ja,Je,Jd,Jc,Jf],[Jl,J7,Ja,Je,Jd,Jc,Jf],[Jl,Qw,Ja,Je,Jd,Jc,Jf],[Jl,JE,Jb,Ja,Je,Jd,Jc,Jf],[Jl,JE,Ja,Je,Jd,Jc,Jf],[Jl,Ji,Ja,Je,Jd,Jc,Jf],[Jl,Jy,Ja,Jd,Jh,Jc,Jf],[Jl,Jk,Ja,Je,Jd,Jv,Jc,Jf],[Jl,Jk,Ja,Je,Jd,Jj,Jf],[Jl,Jk,Ja,Jd,Jh,Jc,Jf],[Jl,Jb,QA,Ja,Je,Jd,Jc,Jf],[Jl,Jb,Vc,Ja,Je,Jd,Jc,Jf],[Jl,Jb,Ja,Kp,Jd,Jc,Jf,Jr],[Jl,Jb,Ja,Je,KC,Jj,Jf],[Jl,Jb,Ja,Je,Jd,Js,Jj,Jf],[Jl,Jb,Ja,Je,Jd,Vh,Jc,Jf],[Jl,Jb,Ja,Je,Jd,Jt,Jc,Jf],[Jl,Jb,Ja,Je,Jd,Jq,Jj,Jf],[Jl,Jb,Ja,Je,Jd,QV,Jc,Jf],[Jl,Jb,Ja,Je,Jd,Jv,Jc,Jg],[Jl,Jb,Ja,Je,Jd,Jc,Jf,Jp],[Jl,Jb,Ja,Je,Jd,Jc,Jg,JS],[Jl,Jb,Ja,Je,Jd,Jc,Jg,JY],[Jl,Jb,Ja,Je,Jd,Jc,Jg,Jr],[Jl,Jb,Ja,Je,Jd,Jc,Jg,Jp],[Jl,Jb,Ja,Je,Jd,Jj,Jf,Jg],[Jl,Jb,Ja,Je,Jd,Jj,Jf,Jr],[Jl,Jb,Ja,Je,Jd,Jj,Jg],[Jl,Jb,Ja,Je,Js,Jv,Jc,Jf],[Jl,Jb,Ja,Je,Js,Xh,Jc,Jf],[Jl,Jb,Ja,Je,Js,Jc,Jf,JS],[Jl,Jb,Ja,Je,Js,Jc,Jf,Jr],[Jl,Jb,Ja,Je,Js,Jc,Jf,Jp],[Jl,Jb,Ja,Je,Js,Jj,Jf],[Jl,Jb,Ja,Je,Jt,Jc,Jf],[Jl,Jb,Ja,Je,Jh,Jc,Jf,Jr],[Jl,Jb,Ja,J1,Jd,Jv,Jc,Jf],[Jl,Jb,Ja,J1,Jd,Jc,Jf,JS],[Jl,Jb,Ja,J1,Jd,Jc,Jf,Jr],[Jl,Jb,Ja,J1,Jd,Jj,Jf],[Jl,Jb,Ja,J2,Jd,Jc,Jf],[Jl,Jb,Ja,Jd,JG,Jh,Jc,Jf],[Jl,Jb,Ja,Jd,JK,Jc,Jf],[Jl,Jb,Ja,Jd,Qm,Jc,Jf],[Jl,Jb,Ja,Jd,Jh,Jc,Jf,Jg],[Jl,Jb,Ja,Jd,Jh,Jc,Jg],[Jl,Jb,Ja,Jd,Jh,Jj,Jf],[Jl,Jb,Ja,Jd,Kr,Jc,Jf],[Jl,Jb,Ja,Js,Jh,Jc,Jf],[Jl,Jb,Ja,Js,Kr,Jc,Jf],[Jl,Jb,Ja,Jq,Jh,Jc,Jf],[Jl,Jb,Ja,Jv,Jh,Jc,Jf],[Jl,Jb,Ja,Jh,Jc,Jf,Jr],[Jl,Jb,Ki,Je,Jd,Jj,Jf],[Jl,Jb,JR,Je,Jd,Jj,Jf],[Jl,Jb,Je,Jd,Jv,Jj,Jf],[Jl,Jb,Je,Jd,Jj,Jf,JS],[J6,Jm,Jb,Ja,Je,Jd,Jc],[J6,Jm,Jb,Ja,Je,Jd,Jc,Jf],[J6,Jb,Ja,Je,Jd,Jc,Jf,Jg],[J6,Jb,Ja,Je,Jd,Jc,Jg],[J6,Jb,Je,Jd,Jj,Jf],[Qo,Jm,Jb,Ja,Je,Jd,Jc],[Qo,Jb,Ja,Je,Jd,Jc,Jf,Jg],[Qo,Jb,Ja,Je,Jd,Jc,Jg],[JD,JI,Jb,Ja,Je,Jc,Jf],[JD,J3,Jb,Ja,Je,Jc,Jf],[JD,Jm,Jb,Ja,Je,Jd,Jc],[JD,Jm,Jb,Ja,Je,Jd,Jc,Jf],[JD,Jb,Ja,0xf0f0f0f000500050,Jd,Jc,Jf],[JD,Jb,Ja,Je,Jd,Jc,Jf,Jg],[JD,Jb,Ja,Je,Jd,Jc,Jg],[JD,Jb,Ja,Je,Jd,Jc,Jg,Jp],[JD,Jb,Ja,Je,Jd,Jj,Jf],[JD,Jb,Ja,Je,Js,Jc,Jf],[JD,Jb,Ja,Je,Jh,Jc,Jf],[JD,Jb,Ja,0xf0f0f0f0fffafffa,Jd,Jc,Jf],[JD,Jb,Ja,Jq,Jh,Jc,Jf],[JD,Jb,Ja,Jh,Jc,Jf],[J4,Jm,Jb,Ja,Je,Jd,Jc,Jf],[J4,Jk,Jb,Ja,Je,Jd,Jc,Jf],[J4,Jb,Ja,Je,Jd,Jc,Jf,Jg],[J4,Jb,Ja,Jh,Jc,Jf],[J4,Jb,Je,Jd,Jj,Jf],[JA,Jm,Jb,Ja,Je,Jd,Jc],[JA,Jm,Jb,Ja,Jd,Jh,Jc],[JA,Jy,Jb,Ja,Jd,Jc,Jf],[JA,Jb,Ja,Je,Jd,Jc,Jf,Jg],[JA,Jb,Ja,Je,Jd,Jc,Jg],[JA,Jb,Ja,Jd,JG,Jc,Jf],[JA,Jb,Ja,Jd,Jh,Jc,Jf,Jg],[JA,Jb,Ja,Jd,Jh,Jc,Jg],[JA,Jb,Ja,Jq,Jh,Jc,Jf],[JA,Jb,Ja,Jh,Jc,Jf,Jr],[JA,Jb,Ja,Jh,Jc,Jr],[Jn,JI,Jb,Ja,Je,Jd,Jf,Jg],[Jn,JH,Jb,Ja,Jd,Jf,Jg],[Jn,J3,Jb,Ja,Je,Jd,Jf,Jg],[Jn,JL,Jb,Ja,Je,Jd,Jf],[Jn,JL,Jb,Ja,Je,Jd,Jf,Jg],[Jn,JV,Jb,Ja,Je,Jd,Jf,Jg],[Jn,QK,Jb,Ja,Je,Jd,Jf,Jg],[Jn,Qs,Jb,Ja,Je,Jd,Jf,Jg],[Jn,Jm,Jb,Ja,Je,Jd,Jf,Jg],[Jn,Jm,Ja,Je,Jd,Jf,Jg],[Jn,Jk,Jb,Ja,Je,Jd,Jf,Jg],[Jn,Jk,Jb,Ja,Je,Jd,Jg],[Jn,Jk,Ja,Je,Jd,Jf,Jg],[Jn,Jk,Ja,Je,Jd,Jg],[Jn,Jb,Ja,Je,Kq,Jd,Jf,Jg],[Jn,Jb,Ja,Je,Jd,Jq,Jf,Jg],[Jn,Jb,Ja,Je,Jd,Jh,Jf,Jg],[Jn,Jb,Ja,Je,Jd,Jf,Jg,KJ],[Jn,Jb,Ja,Je,Jd,Jf,Jg,QH],[Jn,Jb,Ja,Je,Jd,Jf,Jg,Jr],[Jn,Jb,Ja,Je,Jd,Jf,Jg,Jp],[Jn,Jb,Ja,Je,Jd,Jf,Jp],[Jn,Jb,Ja,Jd,Jh,Jf,Jg],[Kw,Jb,Ja,Je,Jd,Jf,Jg,Jp],[Kx,Jb,Ja,Jd,JG,Jh,Jc,Jf],[Kx,Jb,Ja,Jd,Jh,Jc,Jf],[K9,Jm,Jb,Ja,Jt,Jc,Jf],[K9,Jb,Ja,Jt,Jc,Jf],[JI,Jm,Kn,Jb,Ja,Jd,Jc,Jf],[JI,Jm,Jb,Ja,Je,Jd,Jj,Jf],[JI,Jm,Jb,Ja,Je,Jt,Jc,Jf],[JI,Jm,Jb,Ja,Je,Jc,Jf,Jr],[JI,Jm,Jb,Ja,J2,Jd,Jc,Jf],[JI,Jm,Ja,Je,Jd,Jc,Jf,Jg],[JI,JE,Jb,Ja,Je,Jc,Jf],[JI,Jb,Ja,Je,Jd,Jj,Jf,Jg],[JI,Jb,Ja,Je,Jc,Jf,Jg,Jr],[JI,Jb,Ja,Je,Jc,Jf,Jg,Jp],[Qa,Jb,Ja,Js,Jc,Jf],[JH,Jm,Jk,Jb,Ja,Jd,Jc],[JH,Jm,Jb,Ja,Jd,Jc,Jf,Jg],[JH,Jm,Jb,Ja,Jt,Jc,Jf],[JH,Jm,Ja,Jd,Jc,Jf,Jg],[JH,Jk,Jb,Ja,Jd,Jc,Jf,Jg],[JH,Jk,Jb,Ja,Jd,Jc,Jg],[JH,Jk,Ja,Jd,Jc,Jf,Jg],[JH,Jk,Ja,Jd,Jc,Jg],[JH,Jb,Ja,Js,Jc,Jf],[JH,Jb,Ja,Jt,Jc,Jf],[Qb,Jb,Ja,Jd,Jc,Jf],[KD,Jb,Ja,Jd,Jc,Jf],[Qc,Jm,Jb,Ja,Jd,Jc,Jf],[Qc,Jb,Ja,Jd,Jc,Jf],[Q2,Jm,Jb,Ja,Je,Jd,Jc,Jf],[Q2,Jb,Ja,Je,Jd,Jc,Jf,Jg],[J3,JE,Jb,Ja,Je,Jc,Jf],[J3,Jb,Ja,Je,Jd,Jj,Jf,Jg],[J3,Jb,Ja,Je,Jq,Jc,Jf,Jg],[J3,Jb,Ja,Je,Jc,Jf,Jg,Jp],[JL,Jm,Jb,Ja,Je,Jd,Jc,Jf],[JL,Jm,Ja,Je,Jd,Jc,Jf,Jg],[JL,Jk,Jb,Ja,Je,Jd,Jc,Jf],[JL,Jk,Jb,Ja,Je,Jd,Jc,Jg],[JL,Jk,Ja,Je,Jd,Jc,Jf,Jg],[JL,Jk,Ja,Je,Jd,Jc,Jg],[JL,Jb,Ja,Je,Jd,Jj,Jf,Jg],[JL,Jb,Ja,Je,Jq,Jc,Jf,Jg],[JL,Jb,Ja,Je,Jc,Jf,Jg,Jr],[JL,Jb,Ja,Je,Jc,Jf,Jg,Jp],[Q3,Jb,Ja,Je,Jd,Jc,Jf,Jg],[Vq,Jb,Ja,Je,Jd,Jc,Jf,Jg],[Q5,Jk,Jb,Ja,Jd,Jc,Jf],[KZ,Jm,Jb,Ja,Jd,Jc,Jf],[KZ,Jk,Jb,Ja,Jd,Jc,Jf],[KZ,Jb,Ja,Jd,Jc,Jf,Jg],[Qs,Jk,Ja,Je,Jd,Jc,Jg],[K0,Jm,Jb,Ja,Jd,Jc,Jf],[K0,Jk,Jb,Ja,Jd,Jc,Jf],[K0,Jb,Ja,Jd,Jc,Jf,Jg],[Q6,Jb,Ja,Jd,Jc,Jf,Jg],[KL,Jm,Jb,Ja,Je,Jt,Jc,Jf],[KL,Jm,Jb,Ja,J2,Jd,Jc,Jf],[KL,Jm,Ja,Je,Jd,Jc,Jf,Jg],[KL,Jb,Ja,Je,Jt,Jc,Jf],[K1,Jb,Ja,Je,Js,Jc,Jf],[Km,Jm,Ja,Je,Jd,Jc,Jf,Jg],[Km,Jk,Jb,Ja,Je,Jd,Jc,Jg],[Km,Jk,Ja,Je,Jd,Jc,Jf,Jg],[Km,Jk,Ja,Je,Jd,Jc,Jg],[Q8,Jb,Je,Jd,Jc,Jf,Jg],[J5,Jm,Jb,Ja,Je,Jd,Jc,Jf],[J5,Jk,Jb,Ja,Je,Jd,Jc,Jf],[J5,Jb,Ja,Je,Jd,Jc,Jf,Jg],[J5,Jb,Ja,Jh,Jc,Jf],[J5,Jb,Je,Jd,Jj,Jf],[QL,Jk,Jb,Ja,Je,Jd,Jc,Jf],[Qv,JB,Jb,Ja,Je,Jd,Jc,Jf],[Qv,JB,Jb,Ja,Jd,Jh,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 704) (nx := stop_x_6) (decHints stop_P 2619 [0x3df66d3e3df5e3df,0x02422f6403f50f69,0xe1df0428d2b12343,0xf80f8d960df12343,0xf04128d2b3430135,0x70f8d960df34982d,0xdf574f68d2b113f2,0x5c612b8d2b8d2b70,0x1fb70df2b8d45f26,0x0f8af8d960df2b17,0xf32f2b70df575f34,0xdfd0f8d2b70f960d,0x5a0df9612b80f960,0x960df90f55f81f26,0x0adb70df2b40f84f,0xb2e1df402b212b43,0xc6f85202e0f5b812,0x5306860f5b22b235,0x0df32b85f95f22bf,0xdf2b870df02b21c7,0xf5cb5fa5f5b812e1,0xf3bedf12df7c222d,0xfc0f5cc0ffda0fc0,0x33fa0fc0f5b26f08,0x1da6ffc23fd6f52f,0x2df94ffc2f32df5b,0x3ff0f817f442df04,0x42df8cfae42dffc4,0x0fa3be6f5bb2f1b1,0xf1b62f0af72fd5ff,0x2df3c1cb8083c1f0,0xbaf0f86a42dfcbf4,0x5bf0ffc268cb83d3,0x2df5bebfc0a6f52f,0xb0fc088b62ffc2a4,0xfc0a4ffc2bcf5b45,0xd5f8f42df5b4a6f8,0x63dfb1d30162df8b,0xab30262df3b23b30,0x060403362df21b30,0xb284304023ffb263,0x262df162df362dff,0xf1230f623b020292,0x21230f623b028b30,0xb40a2b52c0472df1,0xb472df92b108f5b7,0x0202a1f530bb08f3,0x20202c60df2122b2,0x0dfb4fc60df2122b,0x5bed2df75b253f1d,0xe2df78fc58f75b72,0x3d0df48f87878787,0xf2dfc4fa8f25f2df,0x9f2df5b243fb1f87,0x1fb8f21af2df273f,0x1f23b1bcf2df25bd,0x0b0dfef2dfc92dfc,0xf48f27ffcc4f220f,0x14bff2df2fc25b73,0xaf8b23b4b8a2df9b,0x4c2d1f20f193f3bf,0x87a8f4c74c103df7,0x72aafe5f27fa70df,0xff6f275b272503df,0x1f9a2df903dff92d,0xa03df5b63f28b1f0,0xc8faa2df11bba2df,0xc1f01f1b83fc2f28,0x3dfe4f1af1c03df8,0xa0b1a93f2bb2df01,0xb0b37f3c0b1213df,0xaf1b0b1b0b613df1,0xf5f713df1b6d0dfb,0x3f3b1bb13dfa162f,0x3df70b82fd13df18,0x01f20f2b0df70b22,0xf923df1dafa0ff0f,0x0df20fbafd4f3ce4,0xfec0b13c1a82f10b,0x280df1b0b1afc23d,0xfe1f280dfd4fec0b,0x4f10ba033df10b94,0xf11bf5f433dff4fa,0x9b1bb11b11f01f68,0x105f78fdd254c2df,0x206f3b1dd3bcaf3c,0xb21b30d33dfa2a20,0x3f1b16fa3f92f4c5,0xf1f92f1b0b0f47fb,0xf0bc3f1ba2f211df,0xa0b033df10b1c03d,0x23df713df0b213df,0xc0b0a0df613df1bc,0xf0b88f98f57feaf6,0x20272ff4f0a0dfda,0x5f28d3f5b2122b20,0x90df15c20221f7ba,0x81fb2023c1a21f10,0x5293df92b1276301,0x7f21d31d3008f3b7,0xb03b2cd42cd50bf4,0x3bfc3bbaf23b2623,0xb2fc23b209f3b230,0x01b01b3082404308,0xb30585b2e6fc8f1b,0x1df0b93dfcd423bb,0x11df630246f7b279,0x2d2fdd5bcb3de3f2,0xb08f5b25b15fddcb,0xf92ffb3d36f92f2f,0xf92b6108f5bd6fd8,0x3b2d2f120f26c93d,0xf1f23b630567f64f,0x08f208f25ce8f23b,0xffc215f5b46f20f2,0x93df02530981df08,0x1dfb93df530209fb,0xf5b03b052c03b2c9,0x2eb03b302d91dfca,0xdfb0feb630f8fb0f,0x1d3df2f50df5b691,0xdf2f50df3b2c2020,0x91dfd4f2f50dfc93,0x04b12fc2d91df5bc,0x0dfdb4c04c34c04c,0xafa70df4c1b74ca7,0xdf8c5fd81df7b8ff,0x2f4c54a3df303a70,0x30f2e91df40408ba,0x4038b1bf130f408b,0x8b2d3dff8fb3f240,0x0df22b2460df4202,0x21bf5be91df21246,0x72a4242029b202fc,0x19a3df2b4007f212,0xf1d2e81df3b8b53f,0xfba3df2c6f020b3d,0x1df81df5b68fca3d,0x292364f21d421d02,0x1b3dffb80bf5b37f,0x836f101f2ba3df2b,0xca3df2fb23d3be3f,0xce0df8d8f5b01f26,0xdf2023b028b5233f,0x9f3b123b2623bda3,0x42023be8f8b3b8b1,0x8f5b2122b23421d2,0x33d0b3df2083b28f,0xebe3f5bf5f1b3df2,0x231b0df0b3df2482,0x8691df5be1f2b3df,0xab2359b3df2082d2,0x0242028e3f83f23b,0x3d2812623beb3df2,0xf60f05185f3b219f,0xc3df3c3dff81dff8,0xebe3fab36ffe0df4,0x3fc1f36f1bb4fd3f,0xbfe0dfe8fc3fa3fe,0x2023d8bb5fe81df3,0x21d3df3b28b2d3df,0xc28b23be4f23b8b6,0x627d3df3b28b6b20,0x3b8b3b8b93f23b8b,0x9f58b0e91df0c21f,0x646f3b4791df3b00,0xf73f46f21fa1f30f,0x3c95f3b5b19f3b82,0xdfd91df3b8b6b1bf,0x2f13b8b3b6d2f0e3,0x3b8b06f78f3bd1fd,0x2a1dffc56f0a2df2,0x6a1df8b21bb3bf4b,0xf56f23bcb29f56f5,0x9f656f4b60b25639,0xf258b58b28b6d624,0x258b53bf29f49f39,0x190b95b15b1012b1,0xb65b75b49c5b2b5b,0x8eb77f5b2b5b2b15,0x1df08eb1dfec08ab,0xf8069fec0830ab0b,0x99f89f6bf97f1a2d,0x9f8a9f011df87f80,0x7f3b300ba1d33dfb,0x1d3031f8ec9b1df9,0x92bfb384c1df2c83,0x3d369fabf97f800b,0x390dfa7f97f86878,0xf390df5bfd9f8c9f,0xbf387c1df7bffb4b,0x3b59f390dfca1df5,0x03b03b03b2c03b5c,0x3b8c1df03b87fa7f,0xb8bbf083eb3083b0,0xfc9f08308bf302ce,0x89c80308ec0303a9,0xb3df38080808bbf0,0x803b8eb0830803b8,0xc1df2c1dfbbf034f,0x803b0611dfe90df3,0xdf2b1df79f0cb1df,0xf9b1dfd9fabf8611,0x3b08c1df611df0b9,0x11dfaa1df9bf33b0,0xbf4b1ac1df530bb6,0xf60b3e3df1bc1dfc,0x3df4dc1df60dbfcb,0xbf485fdc1df143f8,0xdbfbc1df40093dfe,0x12b12ebfac1df95f,0x2b60df1b60df1010,0xec0dffbf101012b1,0x53df1ec0df13d1df,0x070f153df170fbc0,0xad1df4c90df870df,0xdf8d1df1870df34f,0x1df870dfbd1df7d1,0xffd1dfed1df0cf0e,0xdf870df6b3d1dfa5,0x4f18d261dd1dfcd1,0x2b844f2b0b1249c4,0xdf02b44f2b12b44f,0x1df080f10d1df7a0,0xb11e1df2d1df1b5e,0xf29617e1df1b34f1,0xf8e1dfed1df1960d,0xf1e1df870df0c70d,0xdfd83df212433e1d,0x2b82b1e1df44fc70,0xf2b0cfc70df6e1df,0x9e1df044f2b1fd1d,0xa0df2b4e1dfc70df,0x032f193df81d1df7,0xdf45e1df334f034f,0xbf6e1df0e1df0bd1,0xf5e1dfaa1df034ff,0x1df880df43d0f160,0xd1df0b5f8e1df1cd,0x0f4334f07e1df1b6,0xd1df037e1df35f1e,0xdcc0fdc305d1df3d,0xe1df7ced7c6ae1df,0xcb7f52fee1df66fc,0x3d352f3ded7cb7fd,0xdad0df65d3de9ffd,0xfed96f7c47c54fde,0x1df76f1cf2cfedc0,0x7fed386ff9f23f2f,0x670df323f96ff9fc,0xd7c4fd64f37c4c0f,0xc322dfa7c43cf7c0,0xfa0ffd5ced022df7,0xcfdaa40dfab2dfc0,0xf5cfb7f6cfa40df5,0xc0f302dfaa0ffdf9,0xdfc0f5b363df5cfd,0xdf00f10f202df402,0xdd7fc0f00fc0fd02,0x2dfce1dfb02dffd7,0xffda5cd63df1cfa0,0xf00f10f502df602d,0x2df00f66f712df10,0x2dffd7d412dffd21,0xce63df5cc0f76f11,0xfdc02df00f10ffd6,0x02df7de02dffd00f,0x0f00f702df002df1,0xf00f10f00f7d00f1,0x1df812dfe7f00f10,0xd3cf312df00f7dee,0xdfc7f612df512df7,0x12df47cd02df32f1,0x2dfdcd7f347c77fb,0x0df4bfc12df2cf62,0xf9f1df802df3dcd6,0x2df122df47c47ce7,0x371fe12df0d1dfd1,0xcdf1df912df212df,0xdf312df0d64f7c47,0x37c77f47c6d7cdf1,0x2dfef1df7cf412df,0x2df6c0fed86f3d72,0xd822dfef1df5cf51,0x1dfed64bfd6f96fe,0x12df112dfa02dfae,0x54ff1dfdc5cfd6f6,0x7c922dfed122df54,0xdf3d96fe9fed47c4,0xd622df65a0df6ca1,0xdfb02df4cf902dfe,0xdc6cf33f812df712,0xdf7c5454ea0df6cf,0xf922df822dfed722,0xd4522df1d1df422d,0xb22dfd60df33f3da,0x59f0edc22dfa22df,0xd22df19a3df2b405,0x2d1dfe22df8f22df,0x12026265c6f25202,0xa2d1df28032df5b2,0xabca32df3c1943df,0xc5fa32dfa303caaf,0x514b6bc3a43df9c0,0x301ab30b43df4b30,0xfabdcfb403c43df8,0xcb32df5301b01b6a,0xbc32df50524b9604,0x3dfab53b32df4c71,0xae1df3b32df4c7d9,0x30e32dff32df5b08,0x9843dffcacba01ba,0x3dfa8dcf0fafbacf,0x3fadbacf3c11b094,0xfb7fa3c6acb1b3c4,0xf85b1f0dfa88cff0,0xf80dffbcb442df9c,0x2df3c1ce1df5bcba,0x866ff80dffb0af84,0xdf342dfafbcbfbcb,0x80dffbcb942df242,0xdfa42df5b0ee1dff,0xa0e6facfa3030142,0xdf5b4c42dfbcf5b0,0xc140a4a4e42dff42,0xfa43cf6fa4a0ccf3,0x061430a040407fcc,0x4c0db434032b5b49,0x3b9601b34b08c2df,0x9fec80b352df5051,0x31bec0b393df5356,0xffb3010b1b69fe9f,0x752dffb1fb0fb0f9,0x852dffb21cfc52df,0x1c7b1832df76fdcf,0xdffb080dffbecfa1,0x2df952df652dfb52,0xdfecffb7b080dfa5,0xdf6962f1dfc7f080,0xfc52dff52df60a52,0x52dfdcf62cf3ab5b,0xf3552dfecf686f35,0x34032ba49065bf96,0x34032bfcfe60df64,0xf562df121bb2bb14,0x1214b016161f9b30,0x2b6662df121bb2bb,0x3df26d612662df12,0x1cb762df1a5c7bf6,0x1f019b3cf4f0dfcb,0x1bb2bb1214b01616,0x62df122b6862df12,0x962df129626d6128,0xb52c0d43df26d612,0xbae93df4b04c4092,0x03b0ec2293df3b04,0x5c5bacba40dfa0ec,0xf2cb5cacb7b072df,0xbcb7b17bcb7b172d,0x2dfcb7b1a5c7b6c7,0x7b17bcb7b272dff6,0x92b12372df12610f,0xb306a2df144b26d6,0xdf872df572dff3f3,0x872df67693df2772,0xdf45972df60a72df,0xf4572df972df2bc3,0x772dffd3df40b72d,0xb72dff3fa1fa72df,0x432b1c72dfd72df0,0xf2a1b782df402b21,59181]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Qv,Jb,Ja,Jd,Jh,Jc,Jf],[JB,Jm,Jb,Ja,Je,Jd,Jc,Jf],[JB,Jm,Jb,Ja,Jd,Jh,Jc,Jf],[JB,Jy,Jb,Ja,Jd,Jc,Jf],[JB,Jb,Ja,Je,Jd,Jc,Jf,Jg],[JB,Jb,Ja,Jd,JG,Jc,Jf],[JB,Jb,Ja,Jd,Jh,Jc,Jf,Jg],[JB,Jb,Ja,Jq,Jh,Jc,Jf],[JB,Jb,Ja,Jh,Jc,Jf,Jr],[JB,Ja,Je,Jd,Jc,Jf,Jg],[JB,Ja,Jd,Jh,Jc,Jf,Jg],[JB,Ja,Jq,Jh,Jc,Jf],[Ky,Jb,Ja,Je,Jd,Jc,Jf],[Ky,Jb,Ja,Jd,Jh,Jc,Jf],[Jm,Ji,Jb,Ja,Je,Jd,Jc],[Jm,KE,Jb,Ja,Jd,Jc,Jf],[Jm,QN,Jb,Ja,Je,Jd,Jc,Jf],[Jm,VM,Jb,Ja,Je,Jd,Jc,Jf],[Jm,Kn,Jb,Ja,Jd,Jq,Jc,Jf],[Jm,KA,Jb,Ja,Je,Jj,Jf],[Jm,QO,Jb,Ja,Je,Jd,Jc,Jf],[Jm,Jy,Jb,Ja,Jd,Jh,Jc,Jf],[Jm,JJ,Jb,Ja,Jd,Jc,Jf],[Jm,Jk,Jb,Ja,Je,Jd,Jv,Jc],[Jm,Jk,Jb,Ja,Je,Jd,Jj],[Jm,Jk,Jb,Ja,Jd,Jh,Jc],[Jm,Jb,Ja,JR,Je,Jt,Jc,Jf],[Jm,Jb,Ja,JR,J2,Jd,Jc,Jf],[Jm,Jb,Ja,Je,Jd,Js,Jc,Jf],[Jm,Jb,Ja,Je,Jd,Vg,Jc,Jf],[Jm,Jb,Ja,Je,Jd,Jt,Jj,Jf],[Jm,Jb,Ja,Je,Jd,Jq,Jj,Jf],[Jm,Jb,Ja,Je,Jd,Jc,Jf,QG],[Jm,Jb,Ja,Je,Jd,Jc,Jf,Vi],[Jm,Jb,Ja,Je,Jd,Jc,Jf,Jp],[Jm,Jb,Ja,Je,Jd,Jj,Jf,Jg],[Jm,Jb,Ja,Je,Jd,Jj,Jf,Jr],[Jm,Jb,Ja,Je,Js,Jc,Jf],[Jm,Jb,Ja,Je,Jt,Jq,Jc,Jf],[Jm,Jb,Ja,Je,Jt,Jv,Jc,Jf],[Jm,Jb,Ja,Je,Jt,Xi,Jc,Jf],[Jm,Jb,Ja,Je,Jt,Jc,Jf,Jp],[Jm,Jb,Ja,Je,Jt,Jj,Jf],[Jm,Jb,Ja,Je,Jq,Jh,Jc,Jf],[Jm,Jb,Ja,J1,Jd,Jc,Jf],[Jm,Jb,Ja,J2,Jd,Jq,Jc,Jf],[Jm,Jb,Ja,J2,Jd,Jv,Jc,Jf],[Jm,Jb,Ja,J2,Jd,Jj,Jf],[Jm,Jb,Ja,Jd,Ql,Jc,Jf],[Jm,Jb,Ja,Jd,JG,Jh,Jc],[Jm,Jb,Ja,Jd,Jh,Jc,Jf,Jg],[Jm,Jb,Ja,Jd,Jh,Jj,Jf],[Jm,Jb,Ja,Jd,Ks,Jc,Jf],[Jm,Jb,Ja,Jt,Jh,Jc,Jf],[Jm,Jb,Ja,Jt,Ks,Jc,Jf],[Jm,Jb,Ja,Jq,Jh,Jc,Jf],[Jm,Jb,Ja,Jv,Jh,Jc,Jf],[Jm,Jb,Ja,Jh,Jc,Jf,Jr],[Jm,Jb,Kj,Je,Jd,Jj,Jf],[Jm,Jb,JR,Je,Jd,Jj,Jf],[Jm,Jb,Je,Jd,Jv,Jj,Jf],[Jm,Jb,Je,Jd,Jj,Jf,JS],[Jm,Ja,JR,Je,Jd,Jc,Jf,Jg],[Jm,Ja,Je,Jd,Jq,Jc,Jf,Jg],[Jm,Ja,Je,Jd,Jv,Jc,Jf,Jg],[Jm,Ja,Je,Jd,Jc,Jf,Jg,JY],[Jm,Ja,Je,Jd,Jc,Jf,Jg,Jp],[Jm,Ja,Je,Jd,Jj,Jf,Jg],[Jm,Ja,Jd,Jh,Jc,Jf,Jg],[J7,Jb,Ja,Je,Jd,Jc,Jf,Jg],[J7,Jb,Je,Jd,Jj,Jf],[J7,Ja,Je,Jd,Jc,Jf,Jg],[Qw,Jb,Ja,Je,Jd,Jc,Jf,Jg],[Qw,Ja,Je,Jd,Jc,Jf,Jg],[JE,0xa0a0a0a0a0f0a0f0,Jb,Ja,Jd,Jc,Jf],[JE,Jb,Ja,Je,Jd,Jc,Jf,Jg],[JE,Jb,Ja,Je,Jd,Jj,Jf],[JE,Jb,Ja,Je,Jt,Jc,Jf],[JE,Jb,Ja,Je,Jh,Jc,Jf],[JE,Jb,Ja,0xf5f5f5f5f5f0f5f0,Jd,Jc,Jf],[JE,Jb,Ja,Jh,Jc,Jf],[JE,Jb,Ja,Jh,Jc,Jf,Jr],[JE,Ja,Je,Jd,Jc,Jf,Jg],[JE,Ja,Je,Jd,Jc,Jf,Jg,Jp],[Ji,Jk,Ja,Je,Jd,Jc],[Ji,Jk,Ja,Je,Jd,Jc,Jg],[Ji,Jb,Ja,Je,Jd,Jc],[Ji,Jb,Ja,Je,Jd,Jc,Jf],[Ji,Jb,Ja,Je,Jd,Jc,Jf,Jg],[Ji,Jb,Ja,Je,Jd,Jc,Jg],[Ji,Ja,Je,Jd,Jc,Jf],[Ji,Ja,Je,Jd,Jc,Jf,Jg],[Ji,Ja,Je,Jd,Jc,Jg],[Kz,Jy,Jb,Ja,Jd,Jh,Jc,Jf],[Kz,Jb,Ja,Jd,Jh,Jc,Jf],[KE,Jb,Ja,Jd,Jc,Jf],[Kn,KA,Jb,Ja,Jc,Jf],[Kn,Jb,Ja,Jt,Jc,Jf],[Qe,Jb,QA,Ja,Je,Jd,Jc,Jf],[Qe,Jb,Ja,Je,Jd,Jj,Jf],[Qe,Jb,Ja,Je,Jc,Jf,Jr],[KA,Jb,Ja,J2,Jc,Jf],[K2,Jb,Ja,Jd,Jh,Jc,Jf],[Jy,Jb,Ja,Je,Jc,Jf,Jr],[Jy,Jb,Ja,Jd,Jh,Jc,Jf,Ku],[Jy,Jb,Ja,Jd,Jh,Jc,Jf,Jg],[Jy,Jb,Ja,KS,Jh,Jc,Jf],[Jy,Jb,Ja,Jq,Jh,Jc,Jf],[Jy,Jb,Ja,Jh,Jc,Jf,Jr],[Jy,Ja,Je,Jd,Jc,Jf,Jg],[Jy,Ja,Jd,Jh,Jc,Jf,Jg],[Jy,Ja,Jq,Jh,Jc,Jf],[JJ,Jb,Ja,Je,Jd,Jc,Jf],[JJ,Jb,Ja,Jd,Jh,Jc,Jf],[JJ,Jb,Ja,Jd,Jc,Jf],[Jk,Jb,Ja,Je,Jd,Kc,Jj,Jf],[Jk,Jb,Ja,Je,Jd,Jq,Jj,Jf],[Jk,Jb,Ja,Je,Jd,Jv,Jc,Jg],[Jk,Jb,Ja,Je,Jd,Jc,Jf,Jp],[Jk,Jb,Ja,Je,Jd,Jc,Jg,JS],[Jk,Jb,Ja,Je,Jd,Jc,Jg,JY],[Jk,Jb,Ja,Je,Jd,Jc,Jg,Jr],[Jk,Jb,Ja,Je,Jd,Jc,Jg,Jp],[Jk,Jb,Ja,Je,Jd,Jj,Jf,Jg],[Jk,Jb,Ja,Je,Jd,Jj,Jf,Jr],[Jk,Jb,Ja,Je,Jd,Jj,Jg],[Jk,Jb,Ja,Jd,Jh,Jc,Jf,Jg],[Jk,Jb,Ja,Jd,Jh,Jc,Jg],[Jk,Jb,Ja,Jd,Jh,Jj,Jf],[Jk,Jb,Ja,Kc,Jh,Jc,Jf],[Jk,Jb,Ja,Jq,Jh,Jc,Jf],[Jk,Jb,Ja,Jv,Jh,Jc,Jf],[Jk,Jb,Ja,Jh,Jc,Jf,Jr],[Jk,Jb,K3,Je,Jd,Jj,Jf],[Jk,Jb,JR,Je,Jd,Jj,Jf],[Jk,Jb,Je,Jd,Jv,Jj,Jf],[Jk,Jb,Je,Jd,Jj,Jf,JS],[Jk,Ja,K3,Je,Jd,Jc,Jg],[Jk,Ja,JR,Je,Jd,Jc,Jf,Jg],[Jk,Ja,JR,Je,Jd,Jc,Jg],[Jk,Ja,Je,QS,Jd,Jc,Jg],[Jk,Ja,Je,Kq,Jd,Jc,Jg],[Jk,Ja,Je,Jd,Kc,Jc,Jg],[Jk,Ja,Je,Jd,Jq,Jc,Jf,Jg],[Jk,Ja,Je,Jd,Jq,Jc,Jg],[Jk,Ja,Je,Jd,Jv,Jc,Jf,Jg],[Jk,Ja,Je,Jd,Jv,Jc,Jg],[Jk,Ja,Je,Jd,Jh,Jc,Jg],[Jk,Ja,Je,Jd,Jc,Jf,Jg,JY],[Jk,Ja,Je,Jd,Jc,Jf,Jg,Jp],[Jk,Ja,Je,Jd,Jc,Jg,JS],[Jk,Ja,Je,Jd,Jc,Jg,JY],[Jk,Ja,Je,Jd,Jc,Jg,KJ],[Jk,Ja,Je,Jd,Jc,Jg,QH],[Jk,Ja,Je,Jd,Jc,Jg,Jr],[Jk,Ja,Je,Jd,Jc,Jg,Jp],[Jk,Ja,Je,Jd,Jj,Jf,Jg],[Jk,Ja,Je,Jd,Jj,Jg],[Jk,Ja,Jd,Jh,Jc,Jf,Jg],[Jk,Ja,Jd,Jh,Jc,Jg],[Qy,Jb,Ja,Jd,Jh,Jc,Jf],[VW,Ja,Je,Jd,Jc,Jf,Jg],[Vb,Ja,Je,Jd,Jc,Jf,Jg],[KO,Jb,Ja,Je,Jd,Jj,Jf],[KO,Jb,Ja,Jh,Jc,Jf,Jr],[KO,Ja,Je,Jd,Jc,Jf,Jg],[Jb,Kd,Ja,Je,Jd,Jc,Jf],[Jb,QQ,Ja,Je,Jd,Jc,Jf],[Jb,QQ,Ja,Jd,Jh,Jc,Jf],[Jb,Qz,Ja,Jd,Jh,Jc,Jf],[Jb,QA,Ja,Je,Jd,Jj,Jf],[Jb,0xccccccccaaaaaaaa,Ja,Je,Jd,Jc,Jf,Jg],[Jb,Ja,Ki,Je,Js,Jc,Jf],[Jb,Ja,Ki,J1,Jd,Jc,Jf],[Jb,Ja,Ko,Je,Jd,Jf,Jg],[Jb,Ja,0xdddddddd88888888,Je,Jd,Jc,Jf,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 704) (nx := stop_x_6) (decHints stop_P 2382 [0xf1b51019af15e3df,0x1b1f72df1b357e0d,0x2a1b2b1432b212b1,0xdf182df782df402b,0x2df812f70f202082,0x2df2582df682df38,0x49c3254f2ba26848,0x9a3df22c0df770df,0xdf80faa3df280f1d,0xdf2292df770dfa82,0x2df882dfd22dfe82,0xb082df53f092dff8,0xdf770dfb82df12f6,0x2b1b2960d82dfc82,0x2582dfd70df392df,0x982df882df770df0,0x32f2f72df3205243,0xdf392df2682df380,0xa82df79f012f8182,0xfd0fcc3df13482df,0x92df482df012f012,0xdfc82df282dfb4f4,0x154fd70df012fd82,0xf02b54f2b54f2b72,0xfd70df29f1dfca0d,0x3df1b212b582df54,0x70df492df54f2b4e,0xdf2bd70df0592dfd,0x0df192df092dff82,0x72df682df324cfca,0x292df2b1df013f2e,0x2df121564b0df023,0x2153101524b0df69,0x6c7214b0df792df1,0xb7503df2725f2df7,0x03df7f2df7ed2df5,0x2df70a0df7e2df81,0x92dfd92dfa92dfe9,0xf92df0a0dfc92dfb,0x1b843df3c9b042df,0xfb9b17f1ba4943df,0x1b43dfa43dfc43df,0x30dca24bd43df92b,0x4b89f1da2dfbc3bc,0x4b14b9d419d4b610,0xe43df9d44b1a48f1,0xb053df402b12a2df,0x013d1df3a2df24b9,0x3dfbc263dfb53df1,0x4a2df1a1b7e0dfd5,0x5c101f7f7b63f1bc,0x13c1af7f2e80df21,0x52c04b04ba21fb10,0xb61f2a1df1a3b2df,0x83029b4b2df409b2,0x142dfba2df1b8080,0x4b1304b1404308a1,0x059b13c14b15b2df,0x63087ffa2df14b63,0xca0b5e93df92b10b,0xf92b68dcab6f630d,0xf4b20f13af26f93d,0xbbb30527a2df670d,0x3ec0ec03b00bec14,0xdf0b280dfebec0ec,0x80dfec280df1bbb2,0xe32dfca2df8a2df2,0x9f10b2dfdb04b308,0x5b2dfe43df015309,0x016b2dfe43df5301,0xf160dfa2b2dfdb63,0x0103d3dff93df199,0x3b2df1160df4b2c1,0x60df3c1a6b2df27f,0xeca9faa53df43031,0x9c4141018b1010b1,0x2df40403c42df121,0x7b2df404036bf10b,0xf41019b4d3df12b1,0xb2df124b2df1360d,0xbc0191360df3c1a7,0xda2df1b364f1bc41,0x2df101012b19b58f,0xdf11b082df121bea,0xb2af2b53df2b63b3,0x4b612dc4bb6f01f1,0x4bc53df1014b019b,0x4b1214bfa2df14b1,0xb14b19b4b9b8b2df,0x1b341bc141012b14,0xb3b3df11b120b2df,0xf1b3dcd53df101b4,0x1b4b3df11b1b1fb6,0xf1b3fa0dfd53df14,0xab2af11b1e5f2b2d,0xff72dfdbb6fab050,0xfe53df4a2df00b2d,0xa2df4b2811dff53d,0xb83f2af2dc182df3,0x6f89b811dffa2df4,0xbfea2dfb9f9b1dfb,0xb063df101414b61f,0xc11b121572df4b14,0x63df101ab18b2dfd,0xb1b6fc1f1b2d1351,0x4b19b4d3df19b611,0x9b4bc4f14b13d3df,0xb4b2df9b4b63af4b,0x28d3df3b2df4b9b6,0x9f4b9b93f3af24b1,0x9b07b2df94af3bf2,0xb42a2df4b05b2df5,0xff7ff3f61fbbf7f4,0xa8b2df4b82f73f4a,0xb19b6b161ac1df4b,0xb4bd1f10c11e3df4,0xf1a3afcb14b9b4b9,0xf7bdc97f12affb56,0x0dfa1a1c2dfcb14a,0xa5cfeb2dffb56fa4,0xc1a40df197fa40df,0xc2df1a4af1a40df5,0x0f1cb2dfa40df3c1,0xba19e0dffb263df2,0x16cf9e0df1eb2df1,0x65c2dfdd14bcb01f,0x5c2df159b19b59b5,0xf67151506f78f5af,0x22ba127dd16d615a,0xf1dfa2ba2b7a49ca,0xc2df31b3bc2c9c2d,0xfb792b1b2c1b31bd,0xc2df92fb32df1b01,0x04b14b2c04b3dc3f,0x4b0f1f2d2df4b04b,0xc1b3db304b0d2df0,0xf302cdb1d2df01b4,0xf3d2df4c3035ac2d,0x9c1b0301b03030a2,0x4b01b1d2df01b01b,0xc2df1d2df012f1b0,0xe01dff90dfcc2dfb,0x2df9c2df04b01bdb,0xdffc2df1be01df28,0xfe01df0c3fa3f4d2,0x2df1b31b04b00d2d,0x1df5d1df6d1df0ec,0xb301b953df31b0e0,0x2df2d2df980df071,0xdf552df4d2df1b3d,0xffb92f1bef1df980,0xf1df552df31b5d2d,0x6c7bfa22df980dff,0x2df1a62df8e2df1c,0xdf9e2df86d2dfa1f,0x76cfd2df432dffe2,0xf2df1825f6c87af1,0xf1c7b16c1242dfa3,0xb7d2dfb73df12f2d,0x3df073df0f2dffbc,0xf76c0e2df832df97,0xf71c7413df1cf03d,0xf1cee2df6c8ca13d,0xdf4f2dff62dfbe2d,0x52dfce2df81a1342,0xf0b002df102df6c6,0xb62df6f2df1c223d,0xdf88d2df5b603df2,0x2df532df203df8f2,0xf6c89f2df20b6c1e,0x2df5b903df28ef2d,0xf0703df95076c244,0xe2df0303df539d2d,0xba11c013df0b6c52,0xf0a0df6c1bb13df0,0xa03df7af2df2ff2d,0x6c7cf2df825b28cf,0xf6c70b60a3df92b1,0xd2df803df70b302d,0x3df0b3e2df403dfa,0xf0b1c0b513df1c11,0x6c003df76c8cc13d,0x03df072dfbf2df1c,0xdfdf2df825b29cfb,0xc202df402df6c752,0x33df1c62dfd03df1,0xdf813df1bbd2dfa1,0x76c4e2df632dfd23,0xf6c1bd13df1223df,0x0afa433df13c923d,0xfcd2df233df76ca1,0xa23df0b5e2dfe23d,0x23df1c7323df1c6c,0x842df533df172df0,0x23df8c1a1a7523df,0x6c852df123df1b77,0xdf1c0b502df602df,0x3df313dfd62dfe03,0xdf8cdd2df462df33,0x2df732dff23df913,0xf6c8ce13df1c6c6e,0x272df423df1cb23d,0xc942df633dff13df,0xc762df623df1c6c8,0xf6c952df823df8c6,0x3df053df402b702d,0xf243df2382df1b34,0x0df1510131617d1d,0x82df1443df1b357e,0xb2f843dfa411b123,0xd7eb0df9dbc9dbc4,0x2c0523032c732c79,0x02c3b213b2108f3b,0xc2df04ca54c1303b,0x1515101085847488,0xc1301baf43df1213,0xc0253df4c643df04,0x3df125b3df28f304,0xf8d1df40750df255,0x750df653df126970,0x0f30cf802582df2b,0xb3df2312f8430f47,0x53df2860df343df5,0x3df2384ad1df0804,0x8682df380443dfcb,0x1df0803a2df653df,0x0fdc3df13482dfbd,0x82df743df543df06,0xdf9c2dfd3f753df4,0x80df10b4dd1dfcd1,0xf2bb80df2b750dfb,0xdf750df253dfb80d,0xdf2802dfaa0df353,0x22b582df750df453,0xfb80df2b12f43df1,0xf0853df750df753d,0xfd1dfed1df2b750d,0x342902dfaa0df81f,0x243df553df2682df,0x18d130e1dfcb1df0,0x53df9d19d1569dbc,0x850df02f9dbc1bca,0xdf19dbc1960df101,0x053dfbce53df17e0,0xf17e0df19d782df1,0xdf02f9dbc91f053d,0xff53dfbc102f1850,0xf263dfb53df17e0d,0xe0df063dfbc11fc2,0xdf163dfbc1c53df7,0x51173dfbb10bb7e0,0xf2df2273dfbb3b04,0x4c2963df872df7b9,0xc663df470dfd33df,0xba63df12cbaf2df5,0x3df1833dfbf2df25,0x4ccf2df5c5b25bb6,0xc0f0df763df1b2fb,0x3df1be33dfdf2df4,0xdfcb65c5ba02df86,0x2a63df12683dfff2,0xdf4b04bb463df1bb,0xf003df25c21bb773,0x73df2cb783dfef2d,0xdf5b963df215c7b2,0x3df563df5ccb2b63,0x12f73dfa03dffb6b,0x0dfbb663df8763df,0xffb903dfb03df217,0x63df5b2118f2083d,0x010c52b02df18f88,0xfbbd73df121bb1bb,0xbb2bb10cbb0cc63d,0x2e73df1213bb0df1,0x9c0df2bbdb2352eb,0x663df083dff73df2,0xf121bb141bb0c528,0xb1c63dfbb0c8183d,0xdf1b763dfdb1351e,0x285b0df1663df383,0xbb0c583df121bb0c,0xbb14b2bb0c8b20c1,0xcbb0c783df683df2,0x72dfbb0c3b21fbbf,0x772dfbb4bf7fbb4c,0xf983df883df963df,0xbbac63dfbb1f7f21,0xf9b1bb0c3b1bc1df,0xbb3cbbb83df1a63d,0x83df7bf03df1bb0c,0xcb7b562df1cb7b15,0xa683df013df10f7b,0xdf7b113df27b27b1,0x7b662df2cb7b2783,0x81a413df110f7bcb,0xdf1c02dfa1cba1a1,0x1cb5b15b1815b513,0x17ba13df8d02df5b,0x3df81cb0df173df8,0xbcb0dfb52df8a1e7,0xe02dfcb0df832dff,0x18fbecf73dfb13df,0xf817bc13df88c0df,0x083df82ac0df273d,0x1fbac0dfc52df8a1,0x3dfd13dfd7fac0df,0x2df7b1cbcbf7b188,0xb983dfe13df7afd7,0xf7bcb183df7b17bc,0x2df17110f50f373d,0x1cb18f1cbf13df69,0xdf18ffba73dfa1cb,0x3dfe7f18f45f1473,0xca1aa83df933df02,0x83dff33df123df25,0x3df785ca112dfec2,0x7bcb7b1b83df7b32,0xbe2df2cb10f862df,0x33df7b733df423df,0xdf7bcb7bcbc83dfa,0x3df15c7b6c10f962,0xf1a1212dfa181a52,0x72df1cbb33df623d,0xdf5f0dffcf181cb3,0xf723df1b5b5c1312,0x11b17b16b0df773d,0xdfdcf1ba1383df1b,0x2df4c8fb412df6b0,0x43dfc33df823dfce,0x470df873df043df1,0xffba73df7b17b17b,0xecfecffb1a1a483d,0xf612df512df470df,0xa23df15c185cb22d,0x83df1a883df923df,0x73df1cb1a83dfcbb,0x83df2573df5c17b7,0x2df5c7b173df1cb5,0x83dfcbb23df25fee,0xcd73dfc83dfcb5c9,0xca52df873df7bcb5,0x33df533df1673df5,0x283dffb383df1ba4,0x73dffb2712df18f1,0xf18f792dff43df1e,0xfb633df3f2df4f2d,0xb1d73df18f1183df,0x18f483dffbcb7b17,0x12df18f55f1c73df,0x3df1210235151028,0xb6d63c2df3c718d8,0x1bb052912dfa2b10,0xb302cbb2e83dfbb2,0x2df1bfb01b01bdb1,0xdf1bdb0dfe83df2c,0x2bf3e3df427cfdb0,0xf41bbd32df4b50df,0x50df12bf83df093d,0xdf153121df15131b,0x21df193df12b1121,0x531bc10151153df1,0x4e3df12021121df1,0x06160611b1351510,0xaf26d62702c603b6,0x23b03b021d3df3b1,0x22d3df30f5b1fc20,0x363dffc28b2b30f0,0x2df26fe63dfd63df,0x5d67c5cab2df4bab,0x0026d6126f3b67c6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Jb,Ja,Kj,Je,Jt,Jc,Jf],[Jb,Ja,Kj,J2,Jd,Jc,Jf],[Jb,Ja,V1,Je,Jd,Jc,Jg],[Jb,Ja,JR,Je,Js,Jc,Jf],[Jb,Ja,JR,Je,Jt,Jc,Jf],[Jb,Ja,Kp,KC,Jc,Jf],[Jb,Ja,Kp,Js,Jc,Jf],[Jb,Ja,0xf0f0f0f0aaaaaaaa,Je,Jd,Jc,Jf,Jg],[Jb,Ja,Je,0xf5f5f5f5a0a0a0a0,Jd,Jc,Jf,Jg],[Jb,Ja,Je,Vd,Jd,Jc,Jg],[Jb,Ja,Je,V8,Jd,Jc,Jf,Jg],[Jb,Ja,Je,Jd,Js,Jc,Jf,Jg],[Jb,Ja,Je,Jd,Vg,Jc,Jf,Jg],[Jb,Ja,Je,Jd,Vh,Jc,Jf,Jg],[Jb,Ja,Je,Jd,Xc,Jc,Jf,Jg],[Jb,Ja,Je,Jd,Qk,Jc,Jf,QG],[Jb,Ja,Je,Jd,Qk,Jj,Jf],[Jb,Ja,Je,Jd,Xd,Jc,Jf,Jg],[Jb,Ja,Je,Jd,Jt,Jc,Jf,Jg],[Jb,Ja,Je,Jd,KT,Jc,Jg],[Jb,Ja,Je,Jd,KT,Jj,Jf],[Jb,Ja,Je,Jd,Kc,Jc,Jf,Jg],[Jb,Ja,Je,Jd,Jq,Jj,Jf,Jg],[Jb,Ja,Je,Jd,Xg,Jc,Jf,Jg],[Jb,Ja,Je,Jd,0xffeeffeeaaaaaaaa,Jc,Jf],[Jb,Ja,Je,Jd,JG,Jc,Jg],[Jb,Ja,Je,Jd,JK,Jc,Jf],[Jb,Ja,Je,Jd,JX,Jc,Jf],[Jb,Ja,Je,Jd,JX,Jc,Jf,Jg],[Jb,Ja,Je,Jd,Kt,Jc,Jf],[Jb,Ja,Je,Jd,Jc,Jf,Ke],[Jb,Ja,Je,Jd,Jc,Jf,QX],[Jb,Ja,Je,Jd,Jc,Jf,0xffffffffaa88aa88],[Jb,Ja,Je,Jd,Jc,Jf,Ku],[Jb,Ja,Je,Jd,Jx,Jf],[Jb,Ja,Je,Jd,Jx,Jf,Jg],[Jb,Ja,Je,Jd,Jj,Jf,QG],[Jb,Ja,Je,Jd,Jj,Jf,Jg,Jr],[Jb,Ja,Je,Jd,Jj,Jf,Jg,Jp],[Jb,Ja,Je,Js,Jc,Jf,Jg],[Jb,Ja,Je,Js,Jc,Jf,JS],[Jb,Ja,Je,Js,Jj,Jf],[Jb,Ja,Je,Qk,Jq,Jc,Jf],[Jb,Ja,Je,Jt,Jc,Jf,Jg],[Jb,Ja,Je,Jt,Jc,Jf,JS],[Jb,Ja,Je,Jt,Jj,Jf],[Jb,Ja,Je,0xffa0ffa0ffaaffaa,Jc,Jf],[Jb,Ja,Je,Jq,JG,Jc,Jf],[Jb,Ja,Je,Jq,Jh,Jc,Jf,Jg],[Jb,Ja,Je,Jh,Jc,Jf,Jg,Jr],[Jb,Ja,Je,Jh,Jc,Jf,Jg,Jp],[Jb,Ja,Je,0xfff5fff5ff00ff00,Jc,Jf],[Jb,Ja,J1,KC,Jc,Jf],[Jb,Ja,J1,Jd,Jc,Jf,Jg],[Jb,Ja,J1,Js,Jc,Jf],[Jb,Ja,J2,Jd,Jc,Jf,Jg],[Jb,Ja,J2,Jt,Jc,Jf],[Jb,Ja,Jd,JG,Jh,Kt,Jc,Jf],[Jb,Ja,Jd,JG,Jh,Jc,Jf,Jg],[Jb,Ja,Jd,JG,Jh,Jc,Jg],[Jb,Ja,Jd,JK,Jh,Jc,Jf],[Jb,Ja,Jd,JK,Jc,Jf],[Jb,Ja,Jd,JX,Jh,Jc,Jf],[Jb,Ja,Jd,JX,Jh,Jc,Jf,Jg],[Jb,Ja,Jd,Jh,Kt,Jc,Jf],[Jb,Ja,Jd,Jh,Jc,Jf,QX],[Jb,Ja,Jd,Jh,Jc,Jf,Ku],[Jb,Ja,Jd,Jh,Jj,Jf,Jg],[Jb,Ja,Js,Jh,Jc,Jf],[Jb,Ja,Js,Kr,Jc,Jf],[Jb,Ja,Jt,Jh,Jc,Jf],[Jb,Ja,Jt,Ks,Jc,Jf],[Jb,Ja,KT,Jq,Jh,Jc,Jf],[Jb,Ja,Kc,Jh,Jc,Jf],[Jb,Ja,Jq,JG,Jh,Jc,Jf],[Jb,Ja,Jq,Jh,Jc,Jf,Jg],[Jb,Ja,Jq,Jh,Jj,Jf],[Jb,Ja,Jv,Jh,Jc,Jf,Jg],[Jb,Ja,JG,KU,Jh,Jc,Jf],[Jb,Ja,JG,Jh,Jc,Jf,Jr],[Jb,Ja,JG,Jh,Jc,Jr],[Jb,Ja,Jh,Jc,Jf,Jg,Jr],[Jb,Ja,Jh,Jc,Jf,Jg,Jp],[Jb,Ja,Jh,Jc,Jf,Jp],[Jb,Ja,Jh,Jj,Jf,Jr],[Jb,JR,Je,Jd,Jj,Jf,Jg],[Jb,Je,Jd,Jv,Jj,Jf,Jg],[Jb,Je,Jd,Jj,Jf,Jg,JS],[Jb,Je,Jd,Jj,Jf,Jg,JY],[Jb,Jv,Jh,Jj,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 704) (nx := stop_x_6) (decHints stop_P 1183 [0x4ba8f14b14b5e3df,0x161f3c14b013d3df,0x014d3df61fa29b2b,0xe62dffc1873c161f,0x7d3df3bbb2df26d6,0x4b14c03b23b23b03,0xa1df4b14b038d3df,0xa0df1dcd1dcd0b06,0x867a3df0b732c0b1,0x8a3dfa2ba64f5b2b,0x2b10b5b670df61f6,0x0b92b7b12df5b2cb,0xf1b3df83d393df3b,0x3d368080892ba42d,0x62b74364043062b8,0x62bf63df43640430,0xb04b013043640430,0x102c04b04b124b94,0x93df792b1b4b04b0,0xacf3b3df1b2dc4bd,0xbdc360b01b01b92b,0xdf83c0df493df12f,0x1bbc12df3c0df932,0xbb0bb0bb1493df3b,0xdf3fb06b3df1bbb0,0xb3df4596273dfab0,0x93df06a7f493df0d,0xdf2b74a6d373df65,0x127650df1a3dfa80,0xfa80df2b7a80df2b,0xf8a0df23a3df650d,0xdc6f21dcd1d2d12d,0xf1d4a3df21d2cd2c,0x2a3dfe60df2b20c6,0xdf8afe60df12b8af,0x3df8afe60df2be60,0x3df10b22b6a0df5a,0xaf6a3dfe60df2b47,0x2bae12df6a0df278,0x93df76539af2b9af,0x3bfd3df30f6a2df6,0x452df4c50dfbc3df,0x320d0df232c50df2,0xb28f2b0b40b22b52,0x5d3df0d2535328f2,0xdf04fc32df593df6,0x7a2df67f463df892,0xdf0dda0df9d3df0d,0xdf793df6ea3dfdd3,0x04f352df893df252,0x2df04f0d6d3df42f,0x73df573df563df99,0x7a2dfcb2df981df6,0xa0dfad3df0dcb2df,0x3dfcd3dfbd3df0dd,0x2df993df6fa3dfed,0x981df67f38f04ff5,0xdf0602c606016206,0x6052d2dfe83df773,0x605893df05fc3df9,0x3df9602d2df873df,0xfa93df6993df060d,0x4c0dfc93dfec0ba7,0xf32df2b3df3b03b0,0x2df4c0dfeb080303,0xf4c2df3b2f50dff1,0xdf03b02c3bec0e3d,0xdfc93df2f50df7d3,0x0df00e3df2c308a2,0xb1dfec0db302dbf5,0xf93dffb0df4c71be,0xa32df4b3df4b04b0,0xdffb0dfdb01b0303,0x4bb8f14c160df022,0x04b02c3c1e3df4b1,0xf93df1160df8d3df,0x0df01e3df2c30faf,0x3df2430300b00b16,0x132dfec0ec30ec1a,0xbc9f90303920bec0,0x3df532a3df1a3dfa,0xdf7903033d2df125,0xdf353dfab53905a3,0x3df903033d2dfa73,0xf122df3906a3df3a,0x2b10b40b307305c9,0x22df221df0404bcf,0xccf2b127a9c00b42,0x24322dfd11df0404,0xc3dfe82df1a079c0,0x0f2b20c3df409af8,0x3df650df9f82df18,0x380f1e1df2b2401c,0x3df12650df7b3df4,0x092df882df2b12f4,0x02b650dffb3df2b1,0xb1e1df650df2c3df,0x22df8a0df84f2b22,0x6f21d3c3dfcd1d24,0xdf29a3dfc6f2b20c,0xf2c6f29b3df1d2e1,0xdfaa2dfca3dfba3d,0xdfc6f2eb3df1d9a2,0xdcd1d31f231f2da3,0xf29a3dfc6f4c3df1,0x12b8afab3dfc6f65,0xaf5c3df05982df2b,0x2b40f8af6c3df2b8,0x13e1df2b82b6a0df,0xdf8af9c73df192df,0x40f4e1df2b82b7c3,0xfbb3df522df6a0df,0xdf052b9af2b12b9a,0x3532bac3df9af9c3,0xd0dfcc3dfc50df26,0xb52321daa3df2020,0xf2b16228fcb3df22,0xc3df28fdc3df2b28,0xdf96253532b28f0e,0x12d73df1262b6db3,0xfc3df969692e3df6,0xfa3df62b600d3df6,0xf1b3df23502ea3df,0xf23403611df0ba2d,0xb03bbf0ca2df2b3d,0xf0350c8f3b3df13d,0xd81df4b3df131d2d,0x235083eb80808340,0xbb3df2435016b3df,0x292dfa82df0f72df,0xf232dfea2df7b3df,0x1df35e1df9bf332d,0xdf2392df653df65e,0x2afdb2af083dff73,0x950505c0dfdb3df6,0x3df0abd9fabf8ab8,0xf32fab3df6e1df7b,0x12f0585622df5c0d,0x505fa2dfdb3df250,0xb972df65058c1df0,0x3df69612183df122,0x0422fdc1df69692e,0xf8c3df12ea0df62b,0x3dfb82df11b0f22d,0xfac3df1334f1b4fb,0xdf1c3dfc82df032d,0x37e1df14311b0e81,0xdf3e22df0c3df101,0x437e1df0ec2dfd82,0x763df492df753df0,0xc2dfab36f383df1b,0x0dffc3df4d2df1bf,0x8e1df1c3df60509a,0xf9a0df9d0f06c3df,0xdf60ab36feb5722d,0x3df863df592df853,0xfeb2dfd8f483df28,0xd2dffc2dfeb2dfb6,0x370df0d3df4d2df5,0xdf9e1df2c3df6060,0x2df370df990f07c3,0xfe3fc22df922df82,0xf06d9f7c1dfabfd8,0x0b6fe3f663df370d,0xfc3df15053eb30db,0x53f2f050d2df0e8f,0xf783df683df26950,0x949f39f693af4b3a,0xf625d3df6d3df696,0xdf883df963dfa72d,0x694af4b4af46f983,0x03fdbf6960d2e3df,0x6f3b9d3dfad3df64,0xd2fb83df1a63df64,0xbd3df695af5c2df6,0xdf6959d2f3bdd3df,0x15fc83dfa83dfb63,0xc2df1c2df4b1c2df,0xd3dfcd3df695af65,0x49f639f15f3b65de,0xfc63df56bb72df59,0xf5ac8b2df19f2e3d,355307]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 531 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[11141290,Jb,Ja,Je,Jd,Jc,Jf],[Jl,JH,Jb,Ja,Jd,Jc,Jf],[Jl,J3,Jb,Ja,Je,Jd,Jc,Jf],[Jl,QK,Jb,Ja,Je,Jd,Jc,Jf],[Jl,K1,Jb,Ja,Je,Jd,Jc,Jf],[Jl,Jm,Jb,Ja,Je,Jd,Jc],[Jl,Jm,Jb,Ja,Je,Jd,Jc,Jf],[Jl,Jm,Ja,Je,Jd,Jc,Jf],[Jl,Jk,Ja,Je,Jd,Jc,Jf],[Jl,Jb,Ja,Ki,Je,Jd,Jc,Jf],[Jl,Jb,Ja,JR,Je,Jd,Jc,Jf],[Jl,Jb,Ja,Kp,Jd,Jc,Jf],[Jl,Jb,Ja,Je,J1,Jd,Jc,Jf],[Jl,Jb,Ja,Je,Kq,Jd,Jc,Jf],[Jl,Jb,Ja,Je,KC,Jc,Jf],[Jl,Jb,Ja,Je,Jd,Js,Jc,Jf],[Jl,Jb,Ja,Je,Jd,Jq,Jc,Jf],[Jl,Jb,Ja,Je,Jd,Jv,Jc,Jf],[Jl,Jb,Ja,Je,Jd,Jh,Jc,Jf],[Jl,Jb,Ja,Je,Jd,Jc,Jf,Jg],[Jl,Jb,Ja,Je,Jd,Jc,Jf,JS],[Jl,Jb,Ja,Je,Jd,Jc,Jf,KJ],[Jl,Jb,Ja,Je,Jd,Jc,Jf,Jr],[Jl,Jb,Ja,Je,Jd,Jc,Jg],[Jl,Jb,Ja,Je,Jd,Jj,Jf],[Jl,Jb,Ja,Je,Js,Jc,Jf],[Jl,Jb,Ja,J1,Jd,Jc,Jf],[Jl,Jb,Ja,Jd,Jh,Jc,Jf],[J6,Jb,Ja,Je,Jd,Jc,Jf],[Qo,Jb,Ja,Je,Jd,Jc,Jf],[JD,Jb,Ja,Je,Jd,Jq,Jc,Jf],[JD,Jb,Ja,Je,Jd,Jc,Jf],[J4,Jb,Ja,Je,Jd,Jc,Jf],[JA,Jb,Ja,Je,Jd,Jc,Jf],[JA,Jb,Ja,Jd,Jh,Jc,Jf],[Jn,Jb,Ja,Je,Jd,Jf,Jg],[0x0055005500000000,Jb,Ja,Je,Jd,Jc,Jf],[0x00aa00aa00000000,Jb,Ja,Je,Jd,Jc,Jf],[JI,Jm,Jb,Ja,Je,Jd,Jc,Jf],[JI,Jb,Ja,Je,Jd,Qk,Jc,Jf],[JI,Jb,Ja,Je,Jd,Jc,Jf,QG],[JI,Jb,Ja,Je,Jd,Jc,Jf,Jg],[JI,Jb,Ja,Je,Jd,Jj,Jf],[JI,Jb,Ja,Je,Jq,Jc,Jf],[JI,Jb,Ja,Je,Jc,Jf,Jr],[JH,Jm,Jb,Ja,Jd,Jc,Jf],[JH,Jk,Jb,Ja,Jd,Jc,Jf],[JH,Jb,Ja,Jd,Jc,Jf,Jg],[Q2,Jb,Ja,Je,Jd,Jc,Jf],[J3,Qe,Jb,Ja,Je,Jd,Jc,Jf],[J3,Jb,QA,Ja,Je,Jd,Jc,Jf],[J3,Jb,Ja,Je,Jd,Jc,Jf,Jg],[J3,Jb,Ja,Je,Jd,Jj,Jf],[J3,Jb,Ja,Je,Jq,Jc,Jf],[J3,Jb,Ja,Je,Jc,Jf,Jr],[JL,Jb,Ja,Je,Jd,Jc,Jf],[JL,Jb,Ja,Je,Jd,Jc,Jf,Jg],[Q3,Jb,Ja,Je,Jd,Jc,Jf],[JV,Jm,Jb,Ja,Je,Jd,Jc,Jf],[JV,Jb,Ja,Je,Jd,Jc,Jf,Jg],[KZ,Jb,Ja,Jd,Jc,Jf],[QK,Jb,Ja,Je,Jd,Jc,Jf,Jg],[Qs,Jb,Ja,Je,Jd,Jc,Jf,Jg],[K0,Jb,Ja,Jd,Jc,Jf],[KL,Jm,Jb,Ja,Je,Jd,Jc,Jf],[KL,Jb,Ja,Je,Jd,Jc,Jf,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 531) (nx := stop_x_7) (decHints stop_P 1806 [0xf0b90b6b00b833df,0xdf95f8b300bab341,0x38feb8b0ce0f8ef1,0x942f60f3b3d3b5cf,0x60fe0f5beb8beb8b,0xeb8b90f32fd0f42f,0xc51ab94f3d3b3d3b,0xeb023f53a5f0d6f3,0xb3b2b3f7b5ffc0df,0x0febfc0dfeb75b28,0xb3bfc0df52fb5f7a,0x42028b02923deb7e,0x25b3d3b98f292342,0x6f8ba9d5f8b78b21,0xf022df72f3b8b6be,0x62f73b30f2c3f762,0xfc32df0b3b23b73b,0x4f2fc17f7e1f482d,0x4f8c1f48f753f5bc,0x1f14f863f20b14fb,0xb14f232f5b73f28b,0xdf10b14b1582df70,0xdfa42df0b9b0ba52,0x3b20b70b14fdb352,0x1dfeaf78b7f8f272,0xa13c20f0b14febf8,0xe1f70b14f1b01f0b,0x0fd1f727f214fe5f,0x7f714f758f825b2d,0x3f13cbaf0b882df4,0xf1be4f37f0bd4fa9,0xf1bf5f1e1f714f68,0x190fa82f13c83f14,0x175d0b501df714fa,0xf13cb0f501df8f1f,0x0b7501dfa1e0faa2,0xdf3b2bd2df8b0b8b,0xa1df3bbaf0b62ad2,0x0b0c23b23b23b8b2,0xf2621e2df3b28b6b,0xb43f30f8b3bf3b20,0xb8b0b8b0b3b23b23,0x2df1d0b4e2df30b6,0x0b90b30f64f30f3e,0xf85b64f846f8bd4f,0x264f5b64f5ba5f57,0xfc122b5b42028b0b,0xb25b2825b25b25b2,0x42020c0b8b025b25,0x5b25b2825b21295b,0x3df40bcd3b0b75b2,0xfeb0b3e2dfcd0b21,0x68f0bab0b9d0df41,0xb23b288f9d0dfeb2,0x9d0dfeb25b25beb3,0xb41feb0b380803b8,0x8981df237f9e2df0,0x1df82841fdaf823b,0xbc91df8238f85bd9,0x23fc8feb41f28b85,0xb3808058b2feb41f,0xab8411df2d0beb00,0x411dff4f823b01f8,0x11dfa0f85b21bf82,0xe3f8bbbf1f7b2f84,0x3b423b0981df58b0,0xf6f3b2616f3b405f,0x229ff5f63f16ff1f,0x74f3b73b30f19f3b,0x20b2eb028b080232,0x92301df8f2df2080,0x301df28b107f20b2,0x1dfeb0bf5b28b28b,0x2b0b2b69780f2730,0xf9e2df0b90b313df,0x1f70b780dfab503d,0x62fd3f2780df26fe,0x5b25b60fd2f3b23b,0x2fb5f11f825b25b2,0x40df65f780df33fb,0xf3b8b6b36f8b3b71,0xb3b8b6d3f603dffa,0x8f3b0b1227fd3f18,0xf0f3b8b3b756fdd7,0x28b9234242028b02,0x828bcaf20b2128b0,0xf2c50764f23bc5f2,0xdfeb0c8f5357f0d8,0xeb0b2f3bab11fee0,0x2f0b1b258f11f74c,0xe0dfa8fa3f1b06fb,0xbfeb0bf3b23b23be,0xbee0df7eb25b25b2,0x6f2e1f0b90b5d0b3,0xfc2ffc67f780df81,0xb25b242f5b15f2a4,0xdfaaf21f8780df25,0xdf8b0cb0f240f780,0xf3b8b6be8f8b52a1,0xb02703df0e81dfda,0x67f26f140df588f3,0x40df3bf4f23bf8b9,0x1fe5f67f26fb0f21,0x6f8b14f29f8b83fb,0xa8f3b8b140df09f5,0x0ad2df0b140df52f,0x4e2df30b413df00b,0x2e4f503df0b41feb,0xaffce81df41f8b8f,0x275f5be91df272ff,0xfd81df841f25b25b,0x0b8bbd2df0b41f23,0xdf213df40b413df0,0x3f293f313df0bf11,0xf36ffce8ff11df8e,0x5b285f5bc91df2e6,0xd6fd8f8f11df25b2,0xb3b8b2da2f2f11df,0x5f2223dfd91dfeb8,0x791df2026bc91df5,0xf301dfb13dfa13df,0x2f21bfeb2ab15fd2,0xd2fa2f2301dfa1f9,0x9feb82f73fd1f15f,0x3b23b209f301df21,0x91df301df2bfeb8b,0x8b728b301df84f26,0xdf39f77f49f258b5,0x718b58baa1df56a1,0x6b8b9c49c4048b6b,0xbf159fca1df5b404,0x815b414046b8b6b4,0x869f97f08378eb30,0x1df02c3b078eb083,0xbfeb92b1df306b9b,0x2c3b0511dfeb41f6,0x89f8511df69feb30,0x11df00b1df79f87f,0xfb9feb3b03b0a9f5,0x511df5bfeb03037b,0xdfa7f4340b4d2df4,0xbfc9fcb1df74feb1,0xd22f5d2df10b91f8,0xb34f343434f6b0ba,0xf4c1df1343880df6,0xf6b34f6b9bf80fab,0xdf55f45f1341880d,0x6bec2df70f03f6d2,0x43d9f6b434f880df,0xbbbf880df6b7a0df,0xf7c1df13433c1df6,0x4f6b2c1df84f8c1d,0xbc1dfac1df880df3,0xd2df04f1341d9f6b,0xdfad1df7c6d7c5dc,0x1dfcbfbd1dfed1d1,0xf0cf8d1df7d1df6d,0xfbf5d1dffbf40f65,0x7c6d7c5d1df340df,0x7c6d7c6d7c6d7ced,0xdf2e1dfcd1df7c6d,0xd1dfdd1df7ceddc1,0xd43d1df7c4ed1df2,0xdf0e1dfdbffd1dfe,0xdf65febf0d1df1e1,0xf7976b0ab040f140,0x0b730eb307307351,0x19b4b0be32dfab70,0x42df0b701dfdb0ba,0xce1dffc500b66f1e,0xdb0ae1df538e1df0,0x6f0bdc0b4b2701df,0xb7fdb701df9e1df6,0xb25f3ab25f803df0,0x5f3063db0db300bd,0xab0ab00b00b725f2,0xab0b92b960b560df,0x2dfdb70bab70c0df,0xe9f66f66f0b60bfe,0xf0303ab50500c0df,0xf0c0dfab01cfabf9,0xf203df05090585cb,0x9e1dfe9f2505ee2d,0x0803df0b50502c53,0x3051f0705369f00b,0x53ee1df0b7ff9f4c,0xfadbd82dfd32df9b,0x6cf2cfdb9b986fc7,0xdb9b0c76fa4bdc4b,0xd0f86fc7f76fadca,0xa2d0cadb9b90f32f,0xf0dfbb2d0c8be0f8,0xf5b2d0c9b76fabb1,0xe0f4cf9f1df3cf96,0xfab9ab9a2d0c76fa,0xf9f1df3cf96f060d,0x7f86fc7f42f60f4c,0xdf060dfab986f9bc,0x494042f8b60f5dc1,0xf202df5b40340435,0x092dfab4036b102d,0xb01df292df092df0,0x2df701eb073eb308,0x6660df00b092df09,0x0b7ab7073ab0aab0,0xb65c3a0df792b969,0x5f7ab502df8e2dfe,0xb50502a0df402dfb,0xab0602dfab70303a,0xdf0b5f75dbf2a0df,0x05090f2f192df8d2,0x502c5352f402df15,0xdfec3505041f00b0,0x292df35bf0a0f502,0x050ab3302df07305,0x70dfab050abe70df,0xb0702df33f902dfe,0xbe7f92b96967ab3a,0x02dfab0babe70dfa,0xc02dfb02dfa02dfe,0x2df702df802dfaaf,0x6060e70dfd02df80,0xb0e7fabd7f0303ab,0x3febf0d1dfe70dfa,0x403494354040aaf3,0x914036bc5f112dfa,0x010b14bdc4bacf1a,0x210b9b5b4141019b,0x1dfab7af2b0b19b1,0x2b6e2df9b70b97e1,0x40492b92b92b10b9,0xf2f241d1dfe11df0,0x43f612df512df56b,0xe2df2b0b797412df,0x5e2df8b9dd0dfabb,0x492b72b92b12792b,0x9242d1dfdd0df040,0xd0dfabce2df2b0b7,0x2712df1292b90b9b,0xdf040492b92b92b1,0x56bf2f243d1dfbd0,0x812dff0f7cf912df,0x42df4b9b0bf32df9,0xbd12df9b6e12df1f,0xbf12dfc12df4b9b6,0x90b4be12df0b4b10,0x0b60bdd2df9b7696,0x26d696e12dfe12df]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[K1,Jb,Ja,Je,Jd,Jc,Jf,Jg],[Km,Jb,Ja,Je,Jd,Jc,Jf,Jg],[J5,Jb,Ja,Je,Jd,Jc,Jf],[JB,Jb,Ja,Je,Jd,Jc,Jf],[JB,Jb,Ja,Jd,Jh,Jc,Jf],[Jm,Kn,Jb,Ja,Jd,Jc,Jf],[Jm,KA,Jb,Ja,Je,Jc,Jf],[Jm,Jk,Jb,Ja,Je,Jd,Jc],[Jm,Jb,Ja,Kj,Je,Jd,Jc,Jf],[Jm,Jb,Ja,JR,Je,Jd,Jc,Jf],[Jm,Jb,Ja,Je,J2,Jd,Jc,Jf],[Jm,Jb,Ja,Je,Kq,Jd,Jc,Jf],[Jm,Jb,Ja,Je,Jd,Jt,Jc,Jf],[Jm,Jb,Ja,Je,Jd,Jq,Jc,Jf],[Jm,Jb,Ja,Je,Jd,Jv,Jc,Jf],[Jm,Jb,Ja,Je,Jd,Jh,Jc,Jf],[Jm,Jb,Ja,Je,Jd,Jc,Jf,Jg],[Jm,Jb,Ja,Je,Jd,Jc,Jf,JS],[Jm,Jb,Ja,Je,Jd,Jc,Jf,KJ],[Jm,Jb,Ja,Je,Jd,Jc,Jf,Jr],[Jm,Jb,Ja,Je,Jd,Jj,Jf],[Jm,Jb,Ja,Je,Jt,Jc,Jf],[Jm,Jb,Ja,J2,Jd,Jc,Jf],[Jm,Jb,Ja,Jd,Jh,Jc,Jf],[Jm,Ja,Je,Jd,Jc,Jf,Jg],[J7,Jb,Ja,Je,Jd,Jc,Jf],[Qw,Jb,Ja,Je,Jd,Jc,Jf],[JE,Jb,Ja,Je,Jd,Jc,Jf],[JE,Jb,Ja,Je,Jd,Jc,Jf,Jr],[0x88888888aaaaaaaa,Jb,Ja,Je,Jd,Jc,Jf],[0xa0a0a0a0aaaaaaaa,Jb,Ja,Je,Jd,Jc,Jf],[Qe,Jb,Ja,Je,Jd,Jc,Jf],[0xaa88aa88aa88aa88,Jb,Ja,Je,Jd,Jc,Jf],[Jy,Jb,Ja,Je,Jd,Jc,Jf],[Jy,Jb,Ja,Jd,Jh,Jc,Jf],[Jk,Jb,Ja,K3,Je,Jd,Jc,Jf],[Jk,Jb,Ja,JR,Je,Jd,Jc,Jf],[Jk,Jb,Ja,Je,QS,Jd,Jc,Jf],[Jk,Jb,Ja,Je,Kq,Jd,Jc,Jf],[Jk,Jb,Ja,Je,Jd,Kc,Jc,Jf],[Jk,Jb,Ja,Je,Jd,Jq,Jc,Jf],[Jk,Jb,Ja,Je,Jd,Jv,Jc,Jf],[Jk,Jb,Ja,Je,Jd,Jh,Jc,Jf],[Jk,Jb,Ja,Je,Jd,Jc,Jf,Jg],[Jk,Jb,Ja,Je,Jd,Jc,Jf,JS],[Jk,Jb,Ja,Je,Jd,Jc,Jf,KJ],[Jk,Jb,Ja,Je,Jd,Jc,Jf,Jr],[Jk,Jb,Ja,Je,Jd,Jc,Jg],[Jk,Jb,Ja,Je,Jd,Jj,Jf],[Jk,Jb,Ja,Jd,Jh,Jc,Jf],[Jk,Ja,Je,Jd,Jc,Jf,Jg],[Jk,Ja,Je,Jd,Jc,Jg],[VW,Jb,Ja,Je,Jd,Jc,Jf],[Vb,Jb,Ja,Je,Jd,Jc,Jf],[KO,Jb,Ja,Je,Jd,Jc,Jf],[KO,Jb,Ja,Je,Jd,Jc,Jf,Jr],[Jb,QA,Ja,Je,Jd,Jc,Jf],[Jb,0xafafafafaaaaaaaa,Ja,Je,Jd,Jc,Jf],[Jb,Vc,Ja,Je,Jd,Jc,Jf],[Jb,Ja,0xdddddddd00000000,Je,Jd,Jc,Jf],[Jb,Ja,V1,Je,Jd,Jc,Jf],[Jb,Ja,JR,Je,Jd,Jc,Jf,Jg],[Jb,Ja,Je,0xf5f5f5f500000000,Jd,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 531) (nx := stop_x_7) (decHints stop_P 1813 [0x8b96970b696833df,0x6d6967662f79d2df,0x04f65d69696962f7,0x22df222df969696c,0x4b122dfa4f422df3,0xb6d69696969122df,0x22df47cf2df4a4f3,0xdf622dff6f822df7,0x43412f6b922dfa22,0x35fdf2df27c22df3,0x342290df6b12f7ad,0xdf07f732df232df2,0x3290df6b12f6bf22,0x6b412f290df6b434,0x2dfd22df343132df,0xdf70f71ff13df2e2,0x2df532df290df7d2,0x2df2342132df6b93,0xb032dfa1f832df43,0x6b632df290df12f6,0x976b9b74343332df,0x82dfbc7f82df379b,0xf9b761f670df61fe,0xfa8e1df042df1bec,0xdfa9b53f761f670d,0xdab751fdb761f670,0xf9d7392df479d4b9,0xc4b1db7801dfe82d,0xdf1b4f7801df3c13,0x7421dfa1142df801,0xf421df88cf10b75d,0x21df176fa0af189c,0xb1fd2df9b79b7614,0x17f14b14b1ed2df4,0xdf4b9b4b1862df4b,0x42df9b4b9b4b6c62,0xe2df842df4b9b6b9,0x0fc62df24b14b0b2,0x2df61f9b962df4b2,0x16a1df39f4b74b41,0x2a1a1a41019b712b,0x1df1dc4ba1a1a13c,0x4141019b019b0132,0x11b19b121a0b9b5b,0xf74bf171dca102df,0x1fdb7370704b0f2d,0x6fae1df452dfdb75,0x14b1b552df148f7a,0xdf1b1a51fc42df1b,0x62df1b12cf1ba362,0xf751f751f19b1ba2,0x0b52df2c50abd62d,0xfdb0452df53042df,0xbdb4b8a11dfdb0a6,0x14b101fd62df8dc0,0xb952dfa11dfbcf4b,0xdfec0b1a1a562dfd,0xb1df79f8a6f78a11,0x0c52df9b6e62df10,0xf4b414b0552df59b,0x4b0bbb8cf4b4242d,0x63fe62df8cf622df,0x662df4b1a62dff5f,0xab1cb1df4b14b61f,0x171db019b01b019b,0xb1001dfe92df10a0,0xdf10bdb952df9b19,0xf1db1dc4b9b12f22,0xb72b699bf171001d,0xdf0f2df797513df2,0xdf3c0b580dfab903,0x62df1ba1e12dfc62,0xe1f70b7580df66fd,0xf61f14b1580dfccf,0x2dfa6f1b1a1c7ffc,0xb340dffbf580df70,0xa03df4b19b6b1610,0x62df4b14b27f10c7,0xd0df1812df4b9b1b,0xa21a0ca41019b01e,0x3707050ab7a1a1a1,0x7f1b2d7dc0dfdb07,0x252df1b0ba6f58fb,0xdf1b11b14b1dc0df,0xcf1bdc0df1ba1762,0xb5862df9b9172dfc,0xfc42df4b9b6bdcf9,0xdf4b01b03df0852d,0xb0c9cf1340df5142,0x9e1dfbcf4b962df9,0x72dfccf9cf1340df,0x62df9b83fb1fe5f1,0x162dfb62df9b14fa,0xdf1252df4b1340df,0x70ed2df903df7340,0xfdbf82df37613df0,0x1c12df842df3c751,0x51fae1df752df1ba,0xf51f1b652df1c1f7,0x1dfa462df13c852d,0x2df513df751fa16e,0x2df47613df079bfd,0xf942df9b78e0df39,0x1dfb52df1ba1d12d,0x52df1c4f78e0dfce,0xdf13cdcf8e0df1bc,0x8e0dfa1ff1dfa262,0xb4b9bab272dffcf7,0xdf1423df362dfdb9,0x2df1016b262dfe22,0x01df0a2dff92df44,0x2dfdb14b12d0af10,0x1df032df1342df56,0x1f272dffcf0af100,0xf1662dfdb82f73fd,0xdfdb9b1162df001d,0xdff52df1001df762,0x580df5d7001df2c1,0x2df580df1be62df1,0xf1122dff62df3c17,0x0df1a1a186fa272d,0xdf802df072df1b58,0x5f2fe1f75d1df580,0x2df372df159b719b,0xb51472df5dd78f57,0xb729b9c49c4049b6,0xdff3f29c424026b9,0x4046b9b6bacaf772,0x306bd72df02c4b0a,0x51fb72dfdb9872df,0xc4b071bdbc01dfdb,0xbc01dfee1dfdb302,0x3f06f082df972df1,0x04b0a72dfc01df0a,0x03e72dfc72dfdb1b,0x30c01df302dfdb03,0x2df01b01b0b1b3db,0xb58b4b302df3dbf7,0x8b6b58b570b58b90,0x9c49c50bc03df30b,0xb6b70b40b6b8b90b,0x3b045b474048b6b8,0xfeb41f0b90b6b0b0,0xb00b30beb90bb01d,0x3b0192dfb01df070,0xf292dfeb0303eb70,0x40b47ef2df43b01d,0xb343860dff90df6b,0xdf0b00b6b7ff2df0,0x90df6b860df6bb92,0xb4343592df860dff,0x0dfac892df860df6,0x2df2343132df6b86,0xf55f023df692df49,0xdf860dfc82dfb82d,0x2132df6bd92df992,0x92fc92df792df234,0x60dff90df6b342df,0x3433c1df6ba92df8,0xb7b2df127bb0c0b4,0xb312df10ca3b2dfb,0xbb24b2bb0c8bfc1b,0xb2dfbb1af8b2df0b,0xb2bb1bb512df20c4,0xab2df12a401cb72b,0x018b10b0c0ba1a1a,0x815bbb2df129b5b4,0x7302cbb815cbb5b1,0xcb2df1b87a01dffb,0x81a01df1a2df81bb,0x587a01df1a1fa2df,0xb11dfeb80b2d302c,0xf2af88c0df8bbdb8,0x1df2a2df81bbeb2d,0xdfec2a10b2df82b1,0xb3bf1f14a2df8b11,0xb4b22dfbb41bb0cb,0xdf722dfbb24b8cfb,0xf8cff1f4af3af3a2,0xb1bb0cb6fbb15b2d,0x2d010c080132a7fb,0x01dfa32df1080171,0x0dfbb0c1c2df1212,0x960b1201df12d117,0xdf75dab3f2df792b,0xb8b2df0b582df682,0xf70b5d1b2af0ba1c,0xb1bb17f7f25d9a2d,0x1a25b2796fca2dfb,0xf4a2df877a2df81a,0xd40df6d1df5d902d,0xf1f7f9b7bb0c3b12,0xc16b2dfbb1bb4c2d,0xa40170c2912dfbb0,0x50eb7a1a25af129b,0xdb73b0df572d302c,0xdf28c2df77a2df4c,0xb3b0dfaa2df1b4a2,0x12b2df1b11b1bb1b,0x82df0b1b3b0df1ba,0x2df0bcb1af482df7,0x75dfbeb2df0bcbbb,0xcbba2df5d83a2df2,0xda2df2222df6a2df,0xf85d25b25b23cf5b,0x7d1df5da02df8a2d,0x0c53b2df0c8bb0f2,0x40dfbb0101a2dfbb,0xf24b2df0c9b9cf1d,0x9a2dfd40dfbb2a2d,0x2bc2dfac2dfba2df,0x5d5b2df0c9cf1b0f,0x40dfea2df6b2df0c,0x2d40df1aa2dfbb1d,0x2df2d0cbb0ceba2f,0x010492df1723dffa,0xb0af1201dfb32df1,0xf201df20b2df2d2d,0xdfcc2dfda2dfca2d,0xb6f2d0af1a2f2dc2,0x2d0c1ea2df201df1,0x201df1201df2b2df,0xb3af1882df982df7,0xcb4c2df7ac2df5d1,0xdf1322df2c2dfcb7,0x5af75d19f1dfacc2,0xb8c2df75d1a1a7cb,0x5db02df3c2dffb7f,0xdfcb7b2df0b8d1df,0x5dfbcb2df7cb7ab2,0xba82df282df382df,0xfcbbc2df5dfb4afc,0xdf1c2df422df5c2d,0xf6afcb5dfb4cfdc2,0x2df9c2dffb5d712d,0x5710c5f2f0cf5dc0,0xc4046b515fc2df0b,0xd2df0b6b7a0c9c49,0x302cbb0a4040c6b0,0x0b0270b2dd90df2d,0x1d2dfd90df03d2df,0xdf2d03032d1b0bb0,0x1b04cdb1b32d0d90,0xc60832d2d2df01b0,0xb3fab7660dfab302,0xab660dfab302c607,0xd2df660df060bb3f,0x0dfab0303ab70608,0x972979c424046b66,0x96b70b299c49c404,0x7c3f975979c47404,0x59570bc3f95f2f59,0x20c5159b0b759b97,0x5150c0e2df750c0b,0x2df1af8b2df290b9,0x9333df6c62df4bc6,0xe2df76612df2b696,0xb26d696977f49f60,0xb79c4a4049b979b6,0x113df379b6b76b70,706417564759]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[Jb,Ja,Je,Vd,Jd,Jc,Jf],[Jb,Ja,Je,Kq,Jd,Jc,Jf,Jg],[Jb,Ja,Je,Jd,Js,Jc,Jf],[Jb,Ja,Je,Jd,Vg,Jc,Jf],[Jb,Ja,Je,Jd,Vh,Jc,Jf],[Jb,Ja,Je,Jd,Qk,Jc,Jf],[Jb,Ja,Je,Jd,Jt,Jc,Jf],[Jb,Ja,Je,Jd,KT,Jq,Jc,Jf],[Jb,Ja,Je,Jd,KT,Jc,Jf],[Jb,Ja,Je,Jd,Kc,Jc,Jf],[Jb,Ja,Je,Jd,Jq,Jc,Jf,Jg],[Jb,Ja,Je,Jd,Jq,Jj,Jf],[Jb,Ja,Je,Jd,0xffccffcc00000000,Jc,Jf],[Jb,Ja,Je,Jd,Jv,Jc,Jf,Jg],[Jb,Ja,Je,Jd,JG,Jc,Jf],[Jb,Ja,Je,Jd,Jh,Jc,Jf,Jg],[Jb,Ja,Je,Jd,Jc,Jf,QG],[Jb,Ja,Je,Jd,Jc,Jf,0xffffffff0a0a0a0a],[Jb,Ja,Je,Jd,Jc,Jf,Vi],[Jb,Ja,Je,Jd,Jc,Jf,Jg,JS],[Jb,Ja,Je,Jd,Jc,Jf,Jg,JY],[Jb,Ja,Je,Jd,Jc,Jf,Jg,KJ],[Jb,Ja,Je,Jd,Jc,Jf,Jg,QH],[Jb,Ja,Je,Jd,Jc,Jf,Jg,Jr],[Jb,Ja,Je,Jd,Jc,Jf,Jg,Jp],[Jb,Ja,Je,Jd,Jc,Jf,Jp],[Jb,Ja,Je,Jd,Jj,Jf,Jg],[Jb,Ja,Je,Jd,Jj,Jf,Jr],[Jb,Ja,Je,Js,Jc,Jf],[Jb,Ja,Je,Jt,Jc,Jf],[Jb,Ja,Je,Jq,Jh,Jc,Jf],[Jb,Ja,Je,Jh,Jc,Jf,Jr],[Jb,Ja,J1,Jd,Jc,Jf],[Jb,Ja,J2,Jd,Jc,Jf],[Jb,Ja,Jd,JG,Jh,Jc,Jf],[Jb,Ja,Jd,Jh,Jc,Jf,Jg],[Jb,Ja,Jd,Jh,Jj,Jf],[Jb,Ja,Jq,Jh,Jc,Jf],[Jb,Ja,Jv,Jh,Jc,Jf],[Jb,Ja,Jh,Jc,Jf,Jr],[Jb,JR,Je,Jd,Jj,Jf],[Jb,Je,Jd,Jv,Jj,Jf],[Jb,Je,Jd,Jj,Jf,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 531) (nx := stop_x_7) (decHints stop_P 1164 [0x5b40470b70c833df,0x49c4040c6b7e2df7,0x12bb2df1290b979c,0x202df2b62b92b92b,0xf2b7e2df72b321df,0xdf04042b959fca1d,0xeb00b024ad1df321,0xf0a42df9e2df8350,0xb0eb3906b5cf223d,0x900b303511df053e,0x430506bacf7af840,0xdf7400b043034073,0x093730506b98fbe2,0x803dfdb303c4b035,0x4b070b7901dfdb97,0x3db1ee2df901df70,0x1f707379c9736b70,0xdb0db07901df7db5,0xdf0eaf0f2df73db0,0x3db073906b6cf423,0x0ec02d623df083db,0xb82d303cbb083eb8,0xbb01f2df71c0df70,0x32d12f2df1c0df70,0x0b071c0df2d19c30,0xdf073f2df83500b0,0xaf860bab32d37723,0x2dfdbd62dfeb2df2,0x7c0df4f2df6969d6,0x923dfabe03df5050,0xdfab0b03032b92b9,0x787c0df0e02df502,0xb787f89f8ab1f2df,0x585bd1df7c0df70a,0x4f4f2df2a2df5050,0x3df2c590f2f0bcff,0x5a9f2f2df05050a2,0xf60b54740b6f2df4,0xf4af3af3a2df822d,0xf6e62df4be62df16,0x769b23df6969433d,0x50f645f2dfeb1df6,0xe90df6b16f3b6d64,0xbf2df7d03df760df,0x90df7f2df734370b,0x0df6be90df760dfe,0xf92b9a347760dfe9,0xfb92df2b0babe03d,0x1c2df12732df232d,0x2b92b9450df2b912,0xdfabf03df92b92b9,0xdf72b450dfab0013,0x2dfabf4c1df2b7f2,0x50dfad13f9f2dfaf,0xab302c6025cd1df4,0xe42df0bab0b560df,0xdf560df07e42dfab,0x303ab60606060203,0x0493560dfab03030,0xb71910b90b9c40b4,0x319c49c405140496,0xf42df0b90b5949c4,0x7f5f2f5957f42df9,0x2df60bd3f4c2df1f,0x33df572df372dffc,0x3f3b6d7cf6969795,0xdf2c2df6a2df969d,0x2df4bf62dfc2f5c2,0x3df572df6372dff6,0x65d6db12df696963,0x977f649fc2f3b04f,0x2df2b0b125af122b,0x42b979772dff3f0d,0xed0df112df2b6040,0x92b92ed0df4dd1df,0xdf2bf3f126af122b,0xb92b9522df2b9772,0x0df212df2b604042,0xf2bcd0df4ed1dfcd,0xab959f2bca1df204,0x1f8c2df77a2dff9f,0xdf0bab3d2df1b0b1,0xf303df082df1b972,0x03df696950503a0d,0x92b90303f23dfabf,0xa0df70d7fab7ab2b,0x1feb3a0df5fd1df3,0x8a2df1cfab00bab1,0x2df21f9c2df3c2df,0xf972df072dfa6f07,0xdf403df082df182d,0x013df69696060d60,0xb92b90303033dfab,0x7fab0e7f602dfab2,0x1e1df0e1dfd60dfe,0x9f21fb2f04f3e1df,0xa2df3ab0687f99f8,0x3df0db0a6fb2fab4,0x0eb050d60df0ab13,0xfe9f4f2df6333df9,0xc2dfba2df9a2df04,0xfccf67f26fbc2dfa,0xf9172df9bccf172d,0x3df533df904f433d,0xdf6904f123df9563,0xf60403df402df303,0x3df103df04f0d02d,0xf5050567f8b26f00,0x52dfa8f303dfaa2d,0x2f05a72df1d2df02,0x0b5050233df2c90f,0x1feb00b302c1e2df,0x1f0352df503df0b4,0x22df603df0703df4,0x9c3032f1df323df0,0x2e2df2c41f6bf0eb,0xfb72df0db30f12df,0x1f0f81df903df751,0xdf37a03df0b03df5,0xdb079c307e1df523,0x230b012f302c51f0,0x030390952dfe03df,0xdf302cd03dfb9f39,0x2df00bff03df1592,0x46b53907090303c7,0xdf313df0bf11df40,0xdf0404df1df6ba52,0xdf78e0df4046bf11,0x404002df6bf8f513,0x3df760df6b8e0df0,0x3df713df492df182,0x22df5e1df4e1dfe1,0x13df1343332df6be,0xf52df691df913df8,0xdfacc23df760df6b,0xfd23df760df6b760,0x8a0df43d9f6be23d,0xdfab9691341d9f6b,0xf2bc92df792df923,0xdf450df832df432d,0x2dfcc2dfda2dfca2,0x272dffcf15fd2fdc,0x23dfab272dfdbfcf,0x969123df450df2bb,0x3dff23dfab969696,0x13df450df133df03,0x1df7c1df2b913df8,0xf81fc13dfd13df8c,0xd2f52e1df450df70,0x6ba23df56b515feb,0xdf09f123dfea2df5,0xdf5cc5cc733df162,0xf992df505056b233,0xf932df532df0d92d,0xbf923df0b2df711d,0x711df05350562df1,0xf390ac05050a23df,0xf7bf97f133df623d,0x2df5711dfbbf823d,0x19fb23dfb6f56b92,0x5ac733df5cc662df,0xdfa92df05056b8bf,0x3df2b2df6e0df632,0x02d2df762df2bff2,0xfe72dff72df133df,0x3505050233df6e0d,0xc1dfe23dfd23df35,0x6e0df090acbc1dfa,0xf333df4b2df5ccab,0xcaa1df5ac962df3b,0xf5b2dfa22df5cc5c,0xf56ba62df29f433d,0xdf5ccc9f5f2f733d,0xb62df56f533df6b2,40211083999]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 172 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[Jl,Jb,Ja,Je,Jd,Jc,Jf],[JI,Jb,Ja,Je,Jd,Jc,Jf],[JH,Jb,Ja,Jd,Jc,Jf],[J3,Jb,Ja,Je,Jd,Jc,Jf],[JV,Jb,Ja,Je,Jd,Jc,Jf],[QK,Jb,Ja,Je,Jd,Jc,Jf],[KL,Jb,Ja,Je,Jd,Jc,Jf],[K1,Jb,Ja,Je,Jd,Jc,Jf],[Jm,Jb,Ja,Je,Jd,Jc,Jf],[Jk,Jb,Ja,Je,Jd,Jc,Jf],[Jb,Ja,JR,Je,Jd,Jc,Jf],[Jb,Ja,Je,Kq,Jd,Jc,Jf],[Jb,Ja,Je,Jd,Jq,Jc,Jf],[Jb,Ja,Je,Jd,Jv,Jc,Jf],[Jb,Ja,Je,Jd,Jh,Jc,Jf],[Jb,Ja,Je,Jd,Jc,Jf,Jg],[Jb,Ja,Je,Jd,Jc,Jf,JS],[Jb,Ja,Je,Jd,Jc,Jf,KJ],[Jb,Ja,Je,Jd,Jc,Jf,Jr],[Jb,Ja,Je,Jd,Jj,Jf],[Jb,Ja,Jd,Jh,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 172) (nx := stop_x_8) (decHints stop_P 728 [0xb890df81f0b1d1df,0x95f74f8b50b591f8,0xac55f8b6b0bd9f6b,0x2c1df49f85f65feb,0x90df4d84feb50f0b,0x5f0b480df42fd0f9,0xb40f0b8b0b80f8b4,0x2fd0f81f0b990dfe,0xeb75f8b70fad13f4,0x71f90f8b38f990df,0x990dfeb22fa5f32f,0xfeb990df35fe0f8b,0x905905990df03f60,0xfd5f4d906b06b090,0x0fa9f72f43f0021d,0x5f4d302c54bf62f5,0xf0f0fe6f0b021dfd,0x3034d5050a4f021d,0xc4dac021dff6f4d0,0x7f22f53fa1fac4dc,0xbf48f43f0ac4dcc0,0x90905926f17f94f1,0x0dfb1f4d906b06b0,0xdf58f4d302c5054e,0x4e0df003f63f74e0,0xf4d03034d705027f,0xc577f6bac4e0dfb1,0xac404ac56f6bf6ba,0xcc6bac6b73fd1f0b,0xdf21f19f6bac0404,0x7ac404ac6bac5aa1,0x04cc6bac6b35f20f,0xa1dfb9f5f2f9ac04,0x5cc537f01f0b5cc2,0xf5f75cc5cc11f2bf,0x05fb3f5cc5cc571f,0xf9b575caf9b480df,0xb6b77c1df6beafa3,0xdf98f92fdbac82f9,0x8fdb94f73c1dfca1,0x890dfdd7790df4d7,0xdb73f47f37f06f9b,0x3fdd7790dff0ff1f,0x0f9b70fad13f05fb,0xc3f9bdaf790dfdbb,0xdfdb07ff4fa2f9b7,0xdb790df757f9b790,0xdf81f0b790df788f,0xc8f0c575b8f0c990,0xbfe81df2d0c6b76b,0xfdd7890df2d43f75,0xd81df0cfaf0b790d,0x0df2df81df0b0c0b,0x15fd2f691df36f89,0xf2d0bf0cdd781f0b,0xc7d8f0c791df890d,0x90df2da1f46fe3f0,0x8f2d890df7e8f0c8,0xfaf5cc5cc890df7f,0x2facdbf06f45f29f,0xcc5ccb5f3bf5baff,0x39fd81dfac40496b,0xf6b56bac6b47f80f,0x0452f6a1df6bacb4,0xfd5f4d302c50ac04,0x0f0b1dff81dfc11d,0x1df79f590590f1f4,0x1df4c1df4d5050c1,0x03036b0906b090bc,0x59fc11df58fd5f4d,0x94fa0f23f8bf069f,0xbf83fa8f5ccc11df,0xd6bebfb0f75f89f0,0xd6f2b1df5f2fcbf4,0xf6b4c1df4dac6bcc,0x99fe3f401dfe4f67,0xbac6bac5cca2f32f,0x3f87f6bacabf4d96,0xd1f39f01f29f9ac3,0xf480dfe6f0b1dfab,0xd0f15fd2f691df36,0x90dfb3f05fb3f42f,0xf480dfab89f905f7,0x9597ff5f9b1df9c9,0xab53fbbf99f95e1f,0xb1df20f7bf9480df,0xab480df6bd4f96bc,0x1f8bfeb1df63fa7f,0x40dfc5f480dfe5fc,0xf5cc42f990dfd0ff,0x09fc3f90f9b1dfd8,0x8f5cc5cc0d1df16f,0x7bfe8fac4046bcc6,0xb2fc91df6b57fe0f,0xacc4f6b504046bac,0x5e0dff6f4d302c50,0x91df88f60fa7ff8f,0xc2f50f8bf0d91dfe,0x050509bf5e0dfd3f,0x3dc1dfabf4d59059,0x1f4d6b0906b09030,0x5dbfcc55e0dfb1fb,0x791dff40dfa4f79f,0xacebfccdaf38fc9f,0x40dfac1df0d1dfcc,0xbf40df27f9bf5ccf,0x981dfbc1df4d6b56,0xbbf46f401df93f6b,0x1df6bcbf4df4fa5f,0xdcc56b56bac1df40,0x8c1df401dfdc1df4,275380875115]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 21 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Jb,Ja,Je,Jd,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 21) (nx := stop_x_9) (decHints stop_P 34 [0x1f55f13f45fcce0f,0x1f601df22f74f4d7,0xd80fcc81f50f65f9,0x0f40fccd0f601df4,0x5fac4d03f90f84f7,0x35f32f4d601dfad7,393695]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 12295033360196379191
def wit : Circuit := ⟨[⟨.or, [0,1]⟩,⟨.and, [6,2]⟩,⟨.or, [7,3]⟩,⟨.and, [0,8]⟩,⟨.or, [0,5]⟩,⟨.not, [10]⟩,⟨.or, [1,11]⟩,⟨.or, [12,4]⟩,⟨.and, [9,5]⟩,⟨.or, [8,10]⟩,⟨.and, [13,15]⟩,⟨.not, [16]⟩,⟨.or, [14,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 8) (p2 := 9) (p3 := 11) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130945__k13

theorem PEqualNP.Outside.V_meta_130945__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295033360196379191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295033360196379191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130945__k13.upper, PEqualNP.Outside.V_meta_130945__k13.lower⟩
