import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130075__k13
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
def Jc : Nat := 0xf0f0f0f0f0f0f0f0
def Jd : Nat := 0xffff0000ffff0000
def Je : Nat := 0xffffffff00000000
def Jf : Nat := 0xff00ff00ff00ff00
def Jg : Nat := 0xffffffffffff0000
def Jh : Nat := 0x5555555500000000
def Ji : Nat := 0xfffff0f0fffff0f0
def Jj : Nat := 0xfff0fff0fff0fff0
def Jk : Nat := 0x0a0a0a0a0a0a0a0a
def Jl : Nat := 0x00aa00aa00aa00aa
def Jm : Nat := 0xfafafafafafafafa
def Jn : Nat := 0xaaa0aaa0aaa0aaa0
def Jo : Nat := 0xffffaaaaffffaaaa
def Jp : Nat := 4294901760
def Jq : Nat := 0x0000ffff00000000
def Jr : Nat := 0xcccccccc88888888
def Js : Nat := 0xaaaaaaaa00000000
def Jt : Nat := 0xffffaaaaffff0000
def Ju : Nat := 0x0f0f00000f0f0000
def Jv : Nat := 0xffffffffaaaaaaaa
def Jw : Nat := 0xfcfcfcfcfcfcfcfc
def Jx : Nat := 0x0000aaaa0000aaaa
def Jy : Nat := 0x0000f0f00000f0f0
def Jz : Nat := 0xffffccccffffcccc
def JA : Nat := 0x0f0f0f0f00000000
def JB : Nat := 0xf5f5f0f0f5f5f0f0
def JC : Nat := 0xaaa0aaa0fff0fff0
def JD : Nat := 0xf5f5f5f5f0f0f0f0
def JE : Nat := 0xfffff0f000000000
def JF : Nat := 0x000a000a000a000a
def JG : Nat := 0xfafafafa00000000
def JH : Nat := 0xfff0fff0fff00000
def JI : Nat := 0xffff0a0affff0a0a
def JJ : Nat := 0xffffff00ffffff00
def JK : Nat := 0xaaaa0000aaaa0000
def JL : Nat := 0xffccffccffccffcc
def JM : Nat := 0xfffffafaffff0000
def JN : Nat := 0xf5f5f5f500000000
def JO : Nat := 0xffff000000000000
def JP : Nat := 0x3333000033330000
def JQ : Nat := 0x5555000055550000
def JR : Nat := 0xffffaaaa00000000
def JS : Nat := 0xfffff0f0ffff0000
def JT : Nat := 0x5555555555550000
def JU : Nat := 0xaaaaaaaaffff0000
def JV : Nat := 0xffff5555ffff0000
def JW : Nat := 0xfffffffff0f0f0f0
def JX : Nat := 0xa0a0a0a0a0a0a0a0
def JY : Nat := 4294963440
def JZ : Nat := 0x5500550055005500
def J0 : Nat := 0xfafafafaf0f0f0f0
def J1 : Nat := 0x0000ff000000ff00
def J2 : Nat := 0x5555505055555050
def J3 : Nat := 0xfcfc0000fcfc0000
def J4 : Nat := 0x0000fafa0000fafa
def J5 : Nat := 0xaaaaaaaaaaaa0000
def J6 : Nat := 0xffff0f0fffff0000
def J7 : Nat := 0x0f0f0a0a0f0f0a0a
def J8 : Nat := 0x4c4c4c4c4c4c4c4c
def J9 : Nat := 0xaaaaa0a0aaaaa0a0
def Ka : Nat := 2863311530
def Kb : Nat := 0x00cc00cc00cc00cc
def Kc : Nat := 0xf0f0f0f000000000
def Kd : Nat := 0xfffffafafffffafa
def Ke : Nat := 0x0000555500000000
def Kf : Nat := 0x00aaaaaa00aaaaaa
def Kg : Nat := 0xcccccccc08080808
def Kh : Nat := 0xf0faf0faf0faf0fa
def Ki : Nat := 0xff55ff55ff00ff00
def Kj : Nat := 0xffaaffaaffaaffaa
def Kk : Nat := 0xfffff0f0f0f0f0f0
def Kl : Nat := 0xfffffafa00000000
def Km : Nat := 0xffffffffaaaa0000
def Kn : Nat := 0xccccc8c8ccccc8c8
def Ko : Nat := 0xffffffff0a0a0a0a
def Kp : Nat := 0x00ff00ff00ff0000
def Kq : Nat := 0x4444444400000000
def Kr : Nat := 0xaaaaaa00aaaaaa00
def Ks : Nat := 0xffaaff00ffaaff00
def Kt : Nat := 0x5050505050505050
def Ku : Nat := 0xffffaaaaaaaaaaaa
def Kv : Nat := 0x55550000ffff0000
def Kw : Nat := 0xff000000ff000000
def Kx : Nat := 0x55555555aaaaaaaa
def Ky : Nat := 0x0f0f0f0f0a0a0a0a
def Kz : Nat := 0xaaaa0000ffff0000
def KA : Nat := 0xaaaaaaaaffffaaaa
def KB : Nat := 0xf5f5f0f0f0f0f0f0
def KC : Nat := 0x00fa00fa00fa00fa
def KD : Nat := 0x0505050500000000
def KE : Nat := 0xa0a0a0a0f0f0f0f0
def KF : Nat := 4210752250
def KG : Nat := 0xcccc0000cccc0000
def KH : Nat := 0xfff0aaa0fff0aaa0
def KI : Nat := 0xaa00aa00aa00aa00
def KJ : Nat := 0xccccc8c888888888
def KK : Nat := 0xfcfcf0f0fcfcf0f0
def KL : Nat := 4294945450
def KM : Nat := 0x00ff000000ff0000
def KN : Nat := 0x00000f0f00000000
def KO : Nat := 0x00ff00aa00ff00aa
def KP : Nat := 0x0f0f0f0f0f0f0000
def KQ : Nat := 0x4c4c4c4c0c0c0c0c
def KR : Nat := 0x5555000000000000
def KS : Nat := 0xaaaaa0a0fffff0f0
def KT : Nat := 0xffaa5500ffaa5500
def KU : Nat := 0xfffffafaaaaaaaaa
def KV : Nat := 0x5555ffff00000000
def KW : Nat := 0xf5f5f5f5f5f50000
def KX : Nat := 0x0c0c0c0c0c0c0c0c
def KY : Nat := 0x4c4c4c4c08080808
def KZ : Nat := 0x5555505000000000
def K0 : Nat := 0x5f5f5f5f0a0a0a0a
def K1 : Nat := 0xf5f5f0f000000000
def K2 : Nat := 0x0000ffcc0000ffcc
def K3 : Nat := 0xaaaaaaaafffffafa
def K4 : Nat := 0xfff0fff0aaa0aaa0
def K5 : Nat := 0xffff555500000000
def K6 : Nat := 0xfffffafaf0f0f0f0
def K7 : Nat := 4294966010
def K8 : Nat := 0x00000f0fffff0000
def K9 : Nat := 0x55555f5f00000000
def Qa : Nat := 0xf0f0f0f0fffff0f0
def Qb : Nat := 0xfafafafafafa0000
def Qc : Nat := 0xffff5500ffff5500
def Qd : Nat := 4042322160
def Qe : Nat := 0x0000ffff0000f0f0
def Qf : Nat := 0x0088aaaa0088aaaa
def Qg : Nat := 0x00ff00cc00ff00cc
def Qh : Nat := 0x555f555f000a000a
def Qi : Nat := 0xafafafafaaaaaaaa
def Qj : Nat := 0xff330000ff330000
def Qk : Nat := 0xff33ff00ff33ff00
def Ql : Nat := 0xfff5fff0fff5fff0
def Qm : Nat := 0xffff0a0a0a0a0a0a
def Qn : Nat := 0xffffffff0f0f0000
def Qo : Nat := 0x00000a0a00000a0a
def Qp : Nat := 0x0000ffff0000aaaa
def Qq : Nat := 0x05050000ffff0000
def Qr : Nat := 0x0a0a0a0affff0a0a
def Qs : Nat := 0x0c0c0c0c08080808
def Qt : Nat := 0x5555550055555500
def Qu : Nat := 0x555f555f00000000
def Qv : Nat := 0x8888aaaa8888aaaa
def Qw : Nat := 0xaaaaaaaafafafafa
def Qx : Nat := 0xaaaaffff00000000
def Qy : Nat := 0xf0f0fafaf0f0fafa
def Qz : Nat := 0xff55ff55ff550000
def QA : Nat := 0xfff5fff5fff50000
def QB : Nat := 0x0000f5f50000f0f0
def QC : Nat := 0x00f000f000f000f0
def QD : Nat := 0x55555050fffff0f0
def QE : Nat := 0xaaaa0a0aaaaa0a0a
def QF : Nat := 0xaaaafafaaaaafafa
def QG : Nat := 0xcccccccc0c0c0c0c
def QH : Nat := 0xf0f0a0a0f0f0a0a0
def QI : Nat := 0xf0f0f0f0f0f00000
def QJ : Nat := 0xf0f0ffff00000000
def QK : Nat := 0xf5f50000f5f50000
def QL : Nat := 0xfafa0000fafa0000
def QN : Nat := 0xffffa0a0ffffa0a0
def QO : Nat := 0xfffff0f00000f0f0
def QP : Nat := 0xfffff0f0aaaaa0a0
def QQ : Nat := 0xfffff5f5ffff0000
def QR : Nat := 0x0f0f0f000f0f0f00
def QS : Nat := 0x55555555ffff0000
def QT : Nat := 0x555f555f555f0000
def QU : Nat := 0xaa88aa88aa88aa88
def QV : Nat := 0xaaa0aaa0aaa0fff0
def QW : Nat := 0xccccc0c0ccccc0c0
def QX : Nat := 0xccccccccc8c8c8c8
def QY : Nat := 0xccccffccccccffcc
def QZ : Nat := 0xf0f0fff0f0f0fff0
def Q0 : Nat := 0xf5f5f5f5a0a0a0a0
def Q1 : Nat := 0xffffaa00ffffaa00
def Q2 : Nat := 0xffffffff55550000
def Q3 : Nat := 0xffffffffaaa0aaa0
def Q4 : Nat := 0xfffffffffafafafa
def Q5 : Nat := 0xffffffffffffaaaa
def Q6 : Nat := 4294904330
def Q7 : Nat := 0x0000fafa0000f0f0
def Q8 : Nat := 0x0000ffaa0000ffaa
def Q9 : Nat := 0x000a000a000aaaaa
def Va : Nat := 0x00ff00fa00ff0000
def Vb : Nat := 0x0a0a0a0a00000000
def Vc : Nat := 0x5500ff005500ff00
def Vd : Nat := 0x5555555550505050
def Ve : Nat := 0xaaaa8888aaaa8888
def Vf : Nat := 0xaaaaffffaaaaaaaa
def Vg : Nat := 0xafafaaaaafafaaaa
def Vh : Nat := 0xcccc00cccccc00cc
def Vi : Nat := 0xcccccccccccc8888
def Vj : Nat := 0xf0f0f0f0a0a0a0a0
def Vk : Nat := 0xf5f5f5f5f5f5f0f0
def Vl : Nat := 0xfafaf0f0fafaf0f0
def Vm : Nat := 0xffff0a0a00000000
def Vn : Nat := 0xffff5050ffff5050
def Vo : Nat := 0x5555aaaa5555aaaa
def Vp : Nat := 0xaaaaaaaa0000aaaa
def Vq : Nat := 0xf0f0f0f0fafafafa
def Vr : Nat := 0xfafaf0f0fffff0f0
def Vs : Nat := 0xfcfc5454fcfc5454
def Vt : Nat := 0xff0fff00ff0fff00
def Vu : Nat := 0xffaaff88ffaaff88
def Vv : Nat := 0xfff5fff5fff0fff0
def Vw : Nat := 0xffff0a0affff0000
def Vx : Nat := 0xffffaaa0ffffaaa0
def Vy : Nat := 0xfffffafafffff0f0
def Vz : Nat := 0xfffffffffffff0f0
def VA : Nat := 0x000050500000f0f0
def VB : Nat := 0x0000cccc0000cccc
def VC : Nat := 0x0000ffff0000fafa
def VD : Nat := 0x0000ffffffff0000
def VE : Nat := 0x00ff00aa00ff0000
def VF : Nat := 0x00ffff0000ffff00
def VG : Nat := 0x0a0a0a0a0a0aaaaa
def VH : Nat := 0x0a0a0a0aaaaaaaaa
def VI : Nat := 0x0f0f0a0a0a0a0a0a
def VJ : Nat := 0x3300330033003300
def VK : Nat := 0x555f0000555f0000
def VL : Nat := 0x5a5a5a5a5a5a5a5a
def VM : Nat := 0xa0a0a0a0aaaaaaaa
def VN : Nat := 0xaaaaaaaa0a0a0a0a
def VO : Nat := 0xaaaafafa0000f0f0
def VP : Nat := 0xeeeecccceeeecccc
def VQ : Nat := 0xf0f00000f0f00000
def VR : Nat := 0xf0f00000ffff0000
def VS : Nat := 0xf0f0a0a0f0f00000
def VT : Nat := 0xf0f0f5f5f0f0f0f0
def VU : Nat := 0xfafafafaaaaaaaaa
def VV : Nat := 0xfafafafafafaf0f0
def VW : Nat := 0xffaaaaaaffaaaaaa
def VX : Nat := 0xfff5fff5fff5f0f0
def VY : Nat := 0xffffaaaaf0f0a0a0
def VZ : Nat := 0xffffffccffffffcc
def V0 : Nat := 0xffffffff0000aaaa
def V1 : Nat := 0xfffffffff5f50000
def V2 : Nat := 0x0000fff00000fff0
def V3 : Nat := 0x00cc00cc00880088
def V4 : Nat := 0x00ff000a00ff000a
def V5 : Nat := 0x00ff00fa00ff00fa
def V6 : Nat := 0x0f000f000f000f00
def V7 : Nat := 0x2222222222222222
def V8 : Nat := 0x3030303030303030
def V9 : Nat := 0x3333cccc3333cccc
def Xa : Nat := 0x50505050f0f0f0f0
def Xb : Nat := 0x5555050555550000
def Xc : Nat := 0x5555444455554444
def Xd : Nat := 0x5555f5f50000f0f0
def Xe : Nat := 0xa0a0f0f0a0a0f0f0
def Xf : Nat := 0xaa00aaaaaa00aaaa
def Xg : Nat := 0xaaa0aaa0fff0aaa0
def Xh : Nat := 0xaaa0fff0aaa0fff0
def Xi : Nat := 0xaaaaa0a0aaaa0000
def Xj : Nat := 0xaaaaaaaaf0f0f0f0
def Xk : Nat := 0xcc00cc00cc00cc00
def Xl : Nat := 0xeecceecceecceecc
def Xm : Nat := 0xf000f000f000f000
def Xn : Nat := 0xfafaf0f000000000
def Xo : Nat := 0xfafafafa0000fafa
def Xp : Nat := 0xfca8fca8fca8fca8
def Xq : Nat := 0xff00ffaaff00ffaa
def Xr : Nat := 0xffcc0000ffcc0000
def Xs : Nat := 0xfff0aaa0fff00000
def Xt : Nat := 0xffff0000ffffaaaa
def Xu : Nat := 0xffff0f0f00000000
def Xv : Nat := 0xffffaaaa0000aaaa
def Xw : Nat := 0xffffbbbbffff0000
def Xx : Nat := 0xfffffafa0000fafa
def Xy : Nat := 0xffffffffffff0a0a
def Xz : Nat := 0x000055550000aaaa
def XA : Nat := 0x0000f5f500000000
def XB : Nat := 0x0000fafafafafafa
def XC : Nat := 0x0000ffff00000a0a
def XD : Nat := 0x00aa00aa00aa0000
def XE : Nat := 0x00aa00aa00ff0000
def XF : Nat := 0x00cccccc00cccccc
def XG : Nat := 0x00ff000f00ff0000
def XH : Nat := 0x00ff00ff00aa00aa
def XI : Nat := 0x05050505f0f0f0f0
def XJ : Nat := 0x0a0a0a0a0f0f0a0a
def XK : Nat := 0x0a0a0a0affff0000
def XL : Nat := 0x0a0a5f5f0a0a0a0a
def XM : Nat := 0x0f0c0f0c0f0c0f0c
def XN : Nat := 0x0f0f0000ffff0000
def XO : Nat := 0x0f0f0a0a0f0f0000
def XP : Nat := 0x0f0f0f0ff0f0f0f0
def XQ : Nat := 0x444c444c444ccccc
def XR : Nat := 0x50505050fafafafa
def XS : Nat := 0x5544ffcc5544ffcc
def XT : Nat := 0x555550500000f0f0
def XU : Nat := 0x5555505055550000
def XV : Nat := 0x555550505555f0f0
def XW : Nat := 0x5555555505050000
def XX : Nat := 0x5555f5f500000000
def XY : Nat := 0x55ff55ff00aa00aa
def XZ : Nat := 0x5f5f5f5f00000000
def X0 : Nat := 0x8888888888888888
def X1 : Nat := 0xaaa0aaa0aaa00000
def X2 : Nat := 0xaaaaaaaaa0a0a0a0
def X3 : Nat := 0xaaaaffffffff0000
def X4 : Nat := 0xaaff0000aaff0000
def X5 : Nat := 0xafafafaf00000000
def X6 : Nat := 0xbbbbbbbb00000000
def X7 : Nat := 0xcccceeeecccceeee
def X8 : Nat := 0xddccddccddccddcc
def X9 : Nat := 0xeeeeeeeeeeeeeeee
def Ya : Nat := 0xf0f0fffff0f0f0f0
def Yb : Nat := 0xf4f4f4f4f0f0f0f0
def Yc : Nat := 0xf5f5a0a0f5f5a0a0
def Yd : Nat := 0xfafaaaaaf0f00000
def Ye : Nat := 0xfafaaaaafafaaaaa
def Yf : Nat := 0xfcf0fcf0fcf0fcf0
def Yg : Nat := 0xfcfc00fcfcfc00fc
def Yh : Nat := 0xfcfcfc00fcfcfc00
def Yi : Nat := 0xff55ff55aa00aa00
def Yj : Nat := 0xff55ff55ff55ff00
def Yk : Nat := 0xffccff00ffccff00
def Yl : Nat := 0xfff5fff0fff0fff0
def Ym : Nat := 0xfff5fff0fff50000
def Yn : Nat := 0xfff5fff5ff00ff00
def Yo : Nat := 0xffff00ccffff00cc
def Yp : Nat := 0xffffa0a0fffff0f0
def Yq : Nat := 0xffffaaaaaaaa0000
def Yr : Nat := 0xfffff5f500000000
def Ys : Nat := 64250
def Yt : Nat := 730144440490
def Yu : Nat := 0x00000a0affff0a0a
def Yv : Nat := 0x00000f0ffffff0f0
def Yw : Nat := 0x0000505000005050
def Yx : Nat := 0x00005050f0f0f0f0
def Yy : Nat := 0x00005555ffff0000
def Yz : Nat := 0x0000aaa00000fff0
def YA : Nat := 0x0000aaaa00000000
def YB : Nat := 0x0000aaaa0000fafa
def YC : Nat := 0x0000aaaaaaaaaaaa
def YD : Nat := 0x0000eecc0000eecc
def YE : Nat := 0x0000f0f00000fafa
def YF : Nat := 0x0000ffff0000aaa0
def YG : Nat := 0x000a000a000afafa
def YH : Nat := 0x000a0a0a000a0a0a
def YI : Nat := 0x000f000a000f000a
def YJ : Nat := 0x00aa000000aa0000
def YK : Nat := 0x00aa00aa00ff00aa
def YL : Nat := 0x00aaaa0000aaaa00
def YM : Nat := 0x00cc000000cc0000
def YN : Nat := 0x00cc00c800880088
def YO : Nat := 0x00cc00c800cc00c8
def YP : Nat := 0x00ccff0000ccff00
def YQ : Nat := 0x00fc00fc00fc00fc
def YR : Nat := 0x00ff00f000ff00f0
def YS : Nat := 0x0505000005050000
def YT : Nat := 0x0505050505050000
def YU : Nat := 0x050505050a0a0a0a
def YV : Nat := 0x05050f0f00000000
def YW : Nat := 0x0a0a0a0a0a0a0000
def YX : Nat := 0x0a0a0a0af0f0f0f0
def YY : Nat := 0x0a0a0f0f00000000
def YZ : Nat := 0x0a0aaaaa0a0aaaaa
def Y0 : Nat := 0x0a0affff00000000
def Y1 : Nat := 0x0a0affff0a0a0a0a
def Y2 : Nat := 0x0f050f050f000f00
def Y3 : Nat := 0x0f050f050f050000
def Y4 : Nat := 0x0f0f000000000000
def Y5 : Nat := 0x0f0f000c0f0f000c
def Y6 : Nat := 0x0f0f0f0f0a0a0000
def Y7 : Nat := 0x0f0fffff00000000
def Y8 : Nat := 0x2a2a2a2a2a2a2a2a
def Y9 : Nat := 0x3333303033333030
def Za : Nat := 0x3333330033333300
def Zb : Nat := 0x4c4c4c4c08080c0c
def Zc : Nat := 0x5050505000000000
def Zd : Nat := 0x5500770055007700
def Ze : Nat := 0x55555050ffff0000
def Zf : Nat := 0x55555555f0f0f0f0
def Zg : Nat := 0x55ff44cc55ff44cc
def Zh : Nat := 0x5f5f0a0a0a0a0a0a
def Zi : Nat := 0xa0a0a0a0f5f5f0f0
def Zj : Nat := 0xa0a0aaaaa0a0aaaa
def Zk : Nat := 0xa0a0f0f00000f0f0
def Zl : Nat := 0xa0a2a0a2a0a2a0a2
def Zm : Nat := 0xa5a5a5a5f0f0f0f0
def Zn : Nat := 0xa8a8a8a8a8a8a8a8
def Zo : Nat := 0xaaa00000fff00000
def Zp : Nat := 0xaaa0aaa0fff00000
def Zq : Nat := 0xaaa0aaa0fff5fff0
def Zr : Nat := 0xaaaa5555ffff0000
def Zs : Nat := 0xaaaaa0a0ffff0000
def Zt : Nat := 0xaaaaaaa0aaaaaaa0
def Zu : Nat := 0xaaaaafafaaaaaaaa
def Zv : Nat := 0xaaff88ccaaff88cc
def Zw : Nat := 0xaaffaaccaaffaacc
def Zx : Nat := 0xbbb0bbb0fff0fff0
def Zy : Nat := 0xc0c0c0c0c0c0c0c0
def Zz : Nat := 0xc0c0ccccc0c0cccc
def ZA : Nat := 0xcc00ff00cc00ff00
def ZB : Nat := 0xcc44cc4488008800
def ZC : Nat := 0xccc0ccc0ccc0ccc0
def ZD : Nat := 0xccc4c4c4ccc4c4c4
def ZE : Nat := 0xccccc8c808080808
def ZF : Nat := 0xccccc8c8cccc8888
def ZG : Nat := 0xcccccccccccc0808
def ZH : Nat := 0xccccff00ccccff00
def ZI : Nat := 0xccff0000ccff0000
def ZJ : Nat := 0xccffccccccffcccc
def ZK : Nat := 0xcf00cf00cf00cf00
def ZL : Nat := 0xddddccccddddcccc
def ZM : Nat := 0xecececececececec
def ZN : Nat := 0xeeeeeecceeeeeecc
def ZO : Nat := 0xf0c0f0c0f0c0f0c0
def ZP : Nat := 0xf0f0f0f0a0a00000
def ZQ : Nat := 0xf0f0fcfcf0f0fcfc
def ZR : Nat := 0xf0fff0faf0fff0fa
def ZS : Nat := 0xf3f0f3f0f3f0f3f0
def ZT : Nat := 0xf500f500f500f500
def ZU : Nat := 0xfafa0000f0f00000
def ZV : Nat := 0xfafafafaaaaa0000
def ZW : Nat := 0xfafafafafafaaaaa
def ZX : Nat := 0xfafafafaffff0000
def ZY : Nat := 0xfcf00000fcf00000
def ZZ : Nat := 0xfcfc5400fcfc5400
def Z0 : Nat := 0xfcfca8a8fcfca8a8
def Z1 : Nat := 0xff00cc00ff00cc00
def Z2 : Nat := 0xff00fff0ff00fff0
def Z3 : Nat := 0xff44ff44ff00ff00
def Z4 : Nat := 0xff550f05ff550000
def Z5 : Nat := 0xffaa0000ffaa0000
def Z6 : Nat := 0xffaaaa00ffaaaa00
def Z7 : Nat := 0xffccccccffcccccc
def Z8 : Nat := 0xfff00000fff00000
def Z9 : Nat := 0xfff0aaa0aaa0aaa0
def Jaa : Nat := 0xfff0aaa0fff0fff0
def Jab : Nat := 0xfff0fff0aaa00000
def Jac : Nat := 0xfff5fff50a000a00
def Jad : Nat := 0xfff5fff5faf0faf0
def Jae : Nat := 0xfffafffafffaaaaa
def Jaf : Nat := 0xffff0000fafa0000
def Jag : Nat := 0xffff050500000000
def Jah : Nat := 0xffff0505ffff0000
def Jai : Nat := 0xffff0f0cffff0f0c
def Jaj : Nat := 0xffff0f0fffff0a0a
def Jak : Nat := 0xffff3300ffff3300
def Jal : Nat := 0xffff505000000000
def Jam : Nat := 0xffff5050ffff0000
def Jan : Nat := 0xffff555fffff0000
def Jao : Nat := 0xffffa0a000000000
def Jap : Nat := 0xffffaa88ffffaa88
def Jaq : Nat := 0xffffaaa000000000
def Jar : Nat := 0xffffaaaaffff0a0a
def Jas : Nat := 0xffffaaaafffffafa
def Jat : Nat := 0xfffff5f5f0f0f0f0
def Jau : Nat := 0xfffff5f5fffff0f0
def Jav : Nat := 0xfffffafa0000f0f0
def Jaw : Nat := 0xfffffafa0a0a0a0a
def Jax : Nat := 0xfffffafaaaaa0000
def Jay : Nat := 0xfffffafaffffaaaa
def Jaz : Nat := 0xfffffff0fffffff0
def JaA : Nat := 0xffffffff50505050
def JaB : Nat := 0xfffffffff0f00000
def JaC : Nat := 0xfffffffffafa0000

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
def s0_d_2 : List (List Nat) := [[Jb,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x2e2e2e2e2e2e2e2e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32]
def s1_QM : List Nat := [1,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[Jb,Ja,Jc]]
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
def s2_d_2 : List (List Nat) := [[Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0x1bf81bf81bf81bf8
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (21845,3,[2,3,1],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_4 : SliceProp true s3_R s3_T (8738,3,[2,3],false) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(3855,3,[0,3,1],false),(21845,3,[2,3,1],false),(52428,3,[0,2,3],false),(65280,3,[2,1,0],true),(8738,3,[2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,s3_s_1,s3_s_2,s3_s_3,s3_s_4,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(3,[]),(0,[]),(2,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4,5,6,7,8,9,11,12],[0,1,2,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,16,32,64,128,256,512,2048,4096]
def s3_QM : List Nat := [1,2,4,1024,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 5 5 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,4,3,5,6,7,8,10,12,17,9,11,13,14],[15,16,18,19,20,21,22,23,24,25,26]]
def s3_d_3 : List (List Nat) := [[Jb,Ja,Xm,ZS],[Jb,Ja,ZT,Jj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[QC,Jk,Jb,Ja,Jf],[QC,VJ,Jb,Ja,Jc],[Jk,Jb,Ja,Jf,Jj],[V6,Jb,Ja,Jc,Jf],[XM,Jb,Ja,Jc,Jf],[VJ,Jb,Ja,Xm,Jc],[0x5f005f005f005f00,Jb,Ja,Jc,Jf],[JX,Jb,Ja,Jf,Jj],[Zn,Ja,Jc,Jf],[0xaa0aaa0aaa0aaa0a,Ja,Jc,Jf],[QU,Ja,Jc,Jf],[Jb,Ja,ZK,Jc,Jf],[Jb,Ja,Xm,Jc,JL],[Jb,Ja,Jc,Kh,Jf],[Jb,Ja,Jc,ZS,Jf],[Jb,Ja,Jc,ZT,Jf],[Jb,Ja,Jc,0xfaf0faf0faf0faf0,Jf],[Jb,Ja,Jc,0xfc00fc00fc00fc00,Jf],[Jb,0xccfcccfcccfcccfc,Jc,Jf],[Jb,ZM,Jc,Jf],[Jb,Xl,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 17 [0x0303605134045607,3]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 21 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[Jl,Jb,Ja,Jc,Jf],[QC,Jb,Ja,Jc,Jf],[Jk,Jb,Ja,Jc,Jf],[V6,Jb,Ja,Jc,Jf],[V8,Jb,Ja,Jc,Jf],[VJ,Jb,Ja,Jc,Jf],[JX,Jb,Ja,Jc,Jf],[KI,Jb,Ja,Jc,Jf],[Jb,Ja,Xm,Jc,Jf],[Jb,Ja,Jc,Jw,Jf],[Jb,Ja,Jc,Jf,JL],[Jb,Ja,Jc,Jf,Jj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 21) (nx := s3_x_4) (decHints s3_P 127 [0x4b31013027b101fb,0x021261521201cb41,0x4030357030209b13,0xb4026b1240121210,0xb12db03690104028,0x30302ab3eb03a202,0x3b4021890b204030,0xb405b1041bb04020,0x812410137a1b1210]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 12 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[Jb,Ja,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 12) (nx := s3_x_5) (decHints s3_P 14 [0xb95b1b4b5a72b00b,550579]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_x_6 := toC16 s3_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_6 : 1 = s3_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 0x28ec28ec28ec28ec
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (43520,3,[1,2],false) := mkSlice (w := 9) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(61680,3,[0,1,3],false),(43520,3,[1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,s4_s_1,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,6,7,11,13],[0,1,4,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,64,128,2048,8192]
def s4_QM : List Nat := [1,2,16,256,512,1024,4096,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,3,4,1,5]]
def s4_d_3 : List (List Nat) := [[Y8,Ja,Jc,Jf],[Jb,Ja,ZK,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[V8,Jb,Ja,Jc,Jf],[Jb,Zy,Ja,Jc,Jf],[Jb,Xk,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 4 [4611]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 3 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[Jb,Ja,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 3) (nx := s4_x_4) (decHints s4_P 7 [50414085]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 1 = s4_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 0x88b088b088b088b0
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,s5_s_1,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [16,32,128,2048,32768]
def s5_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_3 : List (List Nat) := [[QC,Jb,Ja,Jf],[X0,Ja,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[Jb,Ja,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 5 [131380]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 1 = s5_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 0x038baa80038baa80
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (252645135,6,[0,4,3,1],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (16711935,5,[0,1,4,2],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (11141290,3,[1,4,2],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (16711680,3,[2,1,0],true) := mkSlice (w := 16) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (251662080,3,[0,4,1],false) := mkSlice (w := 8) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_6 : SliceProp true s6_R s6_T (572662306,3,[3,4,2],false) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_7 : SliceProp true s6_R s6_T (855651072,3,[0,4,2],false) := mkSlice (w := 8) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_8 : SliceProp true s6_R s6_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_9 : SliceProp true s6_R s6_T (2863267840,3,[3,2,1],true) := mkSlice (w := 17) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_10 : SliceProp true s6_R s6_T (134744072,3,[3,4],false) := mkSlice (w := 3) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(2863311530,7,[1,2,3,4],false),(252645135,6,[0,4,3,1],false),(16711935,5,[0,1,4,2],false),(11141290,3,[1,4,2],false),(16711680,3,[2,1,0],true),(251662080,3,[0,4,1],false),(572662306,3,[3,4,2],false),(855651072,3,[0,4,2],false),(2694881440,3,[1,3,4],false),(2863267840,3,[3,2,1],true),(134744072,3,[3,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,s6_s_2,s6_s_3,s6_s_4,s6_s_5,s6_s_6,s6_s_7,s6_s_8,s6_s_9,s6_s_10,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(10,[]),(4,[]),(7,[]),(8,[]),(2,[]),(9,[]),(2,[(2,2,3)]),(0,[(3,2,3)]),(1,[(0,1,3)]),(1,[]),(6,[]),(5,[]),(1,[(3,1,2)]),(0,[(0,2,3)]),(0,[(2,0,2),(3,4,3)]),(1,[(0,1,2)]),(0,[(0,0,3),(1,4,1)]),(0,[(3,1,3)]),(0,[(0,0,3)]),(1,[(0,1,2),(3,4,0)]),(0,[]),(0,[(1,2,3)]),(0,[(2,0,2)]),(0,[(1,1,3)]),(0,[(1,1,2)]),(0,[(2,0,3)]),(0,[(2,2,3)]),(0,[(3,1,3),(0,2,3)]),(0,[(1,1,2),(0,4,3)]),(1,[(3,1,2),(3,4,3)]),(3,[]),(0,[(2,2,3),(3,1,3)]),(0,[(0,2,3),(1,1,3)]),(0,[(3,1,2)]),(0,[(2,2,3),(1,4,1)]),(0,[(1,2,3),(2,0,2),(3,5,3)]),(0,[(2,2,3),(2,0,2)]),(2,[(0,0,1)]),(0,[(0,0,2),(3,4,3)]),(0,[(0,0,2)]),(0,[(3,1,3),(1,4,2)]),(0,[(0,0,3),(1,4,2)]),(0,[(2,0,2),(1,2,3)]),(0,[(0,0,2),(1,2,3)]),(0,[(0,0,2),(1,4,1)]),(0,[(1,1,3),(0,4,0)]),(0,[(2,2,3),(3,4,0)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[7,9,11,13,15,16,17,19,23,24,25],[0,1,2,3,4,5,6,8,10,12,14,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [128,512,2048,8192,32768,65536,131072,524288,8388608,16777216,33554432]
def s6_QM : List Nat := [1,2,4,8,16,32,64,256,1024,4096,16384,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 47 47 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,4,3,11,8,5,10,6,12,9,15,51,47,48],[49,50,14,55,57,58,84,7,19,52,56,59,60,62,69,70],[72,78,16,53,54,61,64,66,67,74,76,80,82,30,63,71],[73,81,83,90,95,100,22,25,65,68,75,77,79,85,87,88],[89,92,93,94,96,98,102,103,104,118,119,121,139,140,141,142],[144,13,18,21,27,29,32,37,86,97,99,105,106,109,110,111],[113,114,115,117,122,126,127,128,130,133,134,135,145,156,17,24],[26,31,33,34,35,36,38,39,42,44,91,101,107,108,112,116],[120,123,124,125,129,131,132,136,137,138,143,146,161,162,20,23],[28,40,41,43,45,46,147,148,149,150,151,152,153,154,155,157],[158,159,160,163,164]]
def s6_d_3 : List (List Nat) := [[Kf,Ju,ZD,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[0x0000aa000000aa00,Qf,Ja,Jc,Jd],[J1,Qf,Ja,Jc,Jd],[J1,Kb,KX,Ju,Jb],[J1,Kb,Jb,KK,Jd],[J1,Kb,Jb,Jw,Ji],[YH,Kf,Ju,Ja,Jf],[0x008800aa008800aa,Qf,Ja,Jc,Jd],[0x0088aa880088aa88,Kb,Ja,Jc,Jd],[Qf,Ju,Ja,Jc,Jf],[Qf,Ja,Jc,Jf,Ji],[Qf,Ja,Jc,Qj,JJ],[Qf,Ja,Jc,Qk,Jd],[Qf,Ja,Jc,Jd,JJ],[0x00a8aaaa00a8aaaa,Ja,Jc,Jf,Jd],[YL,Kf,Ja,Jc,Jd],[Kf,KX,Ju,Ja,Jf],[Kf,Ju,Ja,Jc,Vt],[Kf,JP,Ja,Jc,JJ],[Kf,ZD,Jc,Jf,Jd],[Kf,Ja,Jc,Vt,Jd],[Kf,Ja,Jc,Qk,Jd],[Kf,Ja,Jc,Yk,Jd],[Kf,Ja,KK,Jf,Jd],[Kf,Ja,Jw,Jf,Ji],[Kf,0xcccecececccecece,Jc,Jf,Jd],[Kb,Jb,ZH,Jc,Jd],[YP,Jb,Ja,Jc,Qj],[YP,Jb,Ja,Jc,Jd],[0x03030c0c03030c0c,V9,Jb,Jf,Jd],[V9,Jb,KK,Jf,Jd],[0x8088aaaa8088aaaa,Ja,Jc,Jf,Jd],[Qv,Vh,Jc,Jf,Jd],[Qv,Ja,QZ,Jf,Jd],[QU,KK,Jf,Jd],[Jb,Ja,0xcfcfccc0cfcfccc0,Jf,Jd],[Jb,Ja,QZ,Qk,Jd],[Jb,Ja,0xfcfc000cfcfc000c,Jf,Jd],[Jb,0xfc30f030fc30f030,KK,Jf,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 1) (nx := s6_x_3) (decHints s6_P 5 [254393532235]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 38 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[J1,YM,Jb,Ja,Jc,Jd],[J1,Kb,KX,Jb,Jc,Jd],[J1,Kb,Ju,Jb,Ja,Jc],[J1,Kb,JP,Jb,Jc,Jd],[J1,Kb,Jb,KG,Jc,Jd],[J1,Kb,Jb,Ja,Jc,Ji],[J1,Kb,Jb,Jc,Jw,Jd],[J1,YQ,Jb,Ja,Jc,Jd],[J1,KX,Ju,Jb,Ja,Jf],[J1,Qv,Ja,Jc,Jf,Jd],[J1,Jb,Ja,Jc,Qj,Jd],[J1,Jb,Ja,Jc,Qk,Jd],[J1,Jb,Ja,KK,Jf,Jd],[J1,Jb,Ja,Jw,Jf,Ji],[V2,Jb,Ja,Jw,Jf,Jd],[YH,Kf,Ja,Jc,Jf,Jd],[0x0022222200222222,Kf,Ja,Jc,Jf,Jd],[0x0088888800888888,Kf,Ja,Jc,Jf,Jd],[Qf,Kb,Ja,Jc,Jf,Jd],[Qf,Ja,Jc,Jf,Qj,Jd],[Qf,Ja,Jc,Jf,Jd],[YJ,Kf,Ja,Jc,Jf,Jd],[Kf,KX,Ja,Jc,Jf,Jd],[Kf,Ju,Ja,Jc,Jf],[Kf,Ju,Ja,Jc,Jf,Jd],[Kf,JP,Ja,Jc,Jf,Jd],[Kf,KG,Ja,Jc,Jf,Jd],[Kf,Ja,Jc,Jw,Jf,Jd],[Kf,Ja,Jc,Jf,Ji],[Kf,Ja,Jc,Jd,JJ],[Kb,0x00ccffcc00ccffcc,Jb,Ja,Jc,Jd],[Kb,KX,Ju,Jb,Jf,Jd],[Kb,Y5,Jb,Ja,Jf,Jd],[Kb,JP,Jb,Jc,Jd,JJ],[Kb,Jb,Jc,J3,Jf,Jd],[Kb,Jb,Jc,KK,Jf,Jd],[Kb,Jb,KK,Jf,Jd],[Kb,Jb,Jw,Jf,Jd,Ji],[XF,JP,Jb,Jc,Jf,Jd],[XF,Jb,Jc,Jw,Jf,Jd],[0x00fcfcfc00fcfcfc,Jb,Ja,Jc,Jf,Jd],[KM,Qv,Ja,Jc,Jf,Jd],[VF,Jb,Ja,Jc,Jd],[KX,Ju,Jb,Ja,Kw,Jf],[0x0ccc00cc0ccc00cc,Ju,Jb,Jc,Jf,Jd],[Ju,Jb,ZC,Ja,Jf,Jd],[Ju,Jb,Vh,Jc,Jf,Jd],[Ju,Jb,QW,Ja,Jf,Jd],[Ju,Jb,QW,Jf,Jd],[Ju,Jb,Ja,Jc,Kw,Vt],[Ju,Jb,Ja,Jc,Jf,Qj],[Ju,Jb,Ja,Jc,Jf,Yo],[Y5,Jb,Ja,Jf,Jd],[0x0fcf00cc0fcf00cc,Jb,Ja,Jc,Jf,Jd],[0x3030333030303330,Jb,Ja,QZ,Jf,Jd],[JP,Jb,Vh,Jc,Jf,Jd],[JP,Jb,Ja,Jc,Kw,JJ],[JP,Jb,Ja,QZ,Jf,Jd],[V9,Jb,KG,Jc,Jf,Jd],[V9,Jb,Jc,Jf,Jd],[0x333f0000333f0000,Jb,Ja,Jc,Jf,Jd],[0x3f3300003f330000,Jb,Ja,Jc,Jf,Jd],[Qv,Ja,Jc,Kw,Jf,Jd],[Qv,Ja,Jc,Jf,Jd,JJ],[QU,KG,Jc,Jf,Jd],[Zt,Ja,Jc,Jf,Jd],[Jb,0xc0c0ccc0c0c0ccc0,Ja,QZ,Jf,Jd],[Jb,KG,Ja,QZ,Jf,Jd],[Jb,KG,KK,Jf,Jd,Jz],[Jb,Vh,Jc,0xfcfcf0fcfcfcf0fc,Jf,Jd],[Jb,Vh,Jc,Jw,Jf,Jd],[Jb,QW,KK,Jf,Jd],[Jb,QW,Jw,Jf,Jd],[Jb,0xccccccc0ccccccc0,Jc,Jf,Jd],[Jb,Ja,ZH,Jc,Jf,Jd],[Jb,Ja,0xcf0fcc00cf0fcc00,Jc,Jf,Jd],[Jb,Ja,Jc,ZY,Jf,Jd],[Jb,Ja,Jc,Yg,Jf,Jd],[Jb,Ja,Jc,Yh,Jf,Jd],[Jb,Ja,Jc,Kw,Vt,Jd],[Jb,Ja,Jc,Kw,Qk,Jd],[Jb,Ja,Jc,Kw,Yk,Jd],[Jb,Ja,Jc,Jf,0xff030000ff030000,Jd],[Jb,Ja,Jc,Jf,Qj,Ji],[Jb,Ja,Jc,Jf,0xff33f030ff33f030,Jd],[Jb,Ja,Jc,Jf,0xfff30000fff30000,Jd],[Jb,Ja,Jc,Qj,Qk,Jd],[Jb,Ja,Jc,Qj,Jd,JJ],[Jb,Ja,Jc,Qj,JJ],[Jb,Ja,0xf0fcf0f0f0fcf0f0,Jf,Jd],[Jb,Ja,0xfc00f000fc00f000,KK,Jf,Jd],[Jb,Ja,ZY,Yf,Jf,Jd],[Jb,Ja,J3,KK,Jf,Jd],[Jb,Ja,J3,Jf,Jj,Jd],[Jb,Ja,J3,Jf,Jd,Ji],[Jb,Ja,KK,Kw,Jf,Jd],[Jb,Ja,0xfcfcfcf0fcfcfcf0,Jf,Jd],[Jb,Ja,Jw,Kw,Jf,Ji],[Jb,KK,Jf,JL,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 38) (nx := s6_x_4) (decHints s6_P 171 [0xb6b5c25b5b0ec20f,0x4b210f6c5b0402b2,0x4d7d2b6b04201d20,0x3b9b4bab7c1febdd,0xebdb2c4b0c8bfb8c,0x1cc92cdb93d191f9,0x1eddb3cbc1dc7b89,0xbcac191db4cb1f4c,0xb280bb8025c5b09c,0x3d140606d2c712b6,0xf2dbc2126c7248b5,0x207b00ffdfc01d10,0x2062046fca4540d0,0xc0cc21645c124620,0x93fab02fb1cecedd,0x3c0620425d9bec0c,10214198360]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 99 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[876173328588,Jb,Ja,Jc,Jf,Jd],[0x00000c0c00000c0c,Jb,Ja,Jc,Jf,Jd],[VB,Ju,Jb,Ja,Jc,Jf,Jd],[VB,JP,Jb,Jc,Jf,Jd],[VB,Jb,KG,Jc,Jf,Jd],[VB,Jb,Ja,Jc,ZQ,Jf,Jd],[0x0000fcfc0000fcfc,Jb,Ja,Jc,Jf,Jd],[J1,Kb,Jb,Ja,Jc,Jd],[J1,KM,Jb,Ja,Jc,Jd],[J1,KX,Jb,Ja,Jc,Jf,Jd],[J1,Ju,Jb,Ja,Jc,Jf],[J1,Ju,Jb,Ja,Jc,Jf,Jd],[J1,JP,Jb,Ja,Jc,Jf,Jd],[J1,Jb,KG,Ja,Jc,Jf,Jd],[J1,Jb,Ja,Jc,Jw,Jf,Jd],[J1,Jb,Ja,Jc,Jf,Ji],[K2,Jb,Ja,Jc,Jf,Jd],[V2,Jb,Ja,Jc,Jf,Jj,Jd],[V2,Jb,Ja,Jc,Jf,Jd],[0x000c000c000c000c,Jb,Ja,Jc,Jf,Jd],[0x000f0000000f0000,Jb,Ja,Jc,Jf,Jd],[Kf,Ja,Jc,Jf,Jd],[YM,Jb,Ja,Jc,Jf,Jd],[Kb,KX,Jb,Jc,Jf,Jd],[Kb,Ju,Jb,Ja,Jc,Jf,Jd],[Kb,JP,Jb,Jc,Jf,Jd],[Kb,Jb,KG,Jc,Jf,Jd],[Kb,Jb,Ja,Jc,Jf,Qj,Jd],[Kb,Jb,Ja,Jc,Jf,Jd,Yo],[Kb,Jb,Ja,Jc,Jf,Jd,Ji],[Kb,Jb,Ja,Jc,Jd,JJ],[Kb,Jb,Jc,Jw,Jf,Jd],[XF,Jb,Ja,Jc,Jf,Jd],[YQ,Jb,Ja,Jc,Jf,Jd],[KM,Ju,Jb,Ja,Jc,Jf,Jd],[KM,JP,Jb,Ja,Jc,Jf,Jd],[KM,Jb,Ja,Jc,Jw,Jf,Jd],[KM,Jb,Ja,Jc,Jd,JJ],[Qg,Jb,Ja,Jc,Jf,Jd],[YR,Jb,Ja,Jc,Jf,Jd],[0x0c0c00000c0c0000,Jb,Ja,Jc,Jf,Jd],[KX,Ju,Jb,Ja,Jf,Jd],[KX,Jb,Ja,Jc,Kw,Jf,Jd],[V6,Jb,KG,Ja,Jc,Jf,Jd],[Ju,Jb,Zz,Ja,Jc,Jf,Jd],[Ju,Jb,Xk,Ja,Jc,Jf,Jd],[Ju,Jb,KG,Ja,Jc,Jf,Jd],[Ju,Jb,Ja,0xf000ff00f000ff00,Jc,Jf,Jd],[Ju,Jb,Ja,Jc,Kw,Jf],[Ju,Jb,Ja,Jc,Kw,Jf,Jd],[Ju,Jb,Ja,Jc,Jf,Vt,Jd],[Ju,Jb,Ja,Jc,Jf,Jd,JJ],[Ju,Jb,Ja,Jf,Jj,Jd],[Ju,Jb,Ja,Jf,Jd,Ji],[0x0f0f0c0c0f0f0c0c,Jb,Ja,Jf,Jd],[QR,Jb,Ja,Jc,Jf,Jd],[0x3030f0f03030f0f0,Jb,KG,Ja,Jf,Jd],[JP,Jb,Ja,Jc,Kw,Jf,Jd],[JP,Jb,Ja,Jc,Jf,Jd,JJ],[Y9,Jb,Jc,Jf,Jd],[Y9,Jb,Jc,Jf,Jd,Ji],[0x33ff000033ff0000,Jb,Ja,Jc,Jf,Jd],[Qv,Ja,Jc,Jf,Jd],[QU,Ja,Jc,Jf,Jd],[Jb,Zz,Ja,Jc,Jf,Jd],[Jb,0xc0ccc0ccc0ccc0cc,Ja,Jc,Jf,Jd],[Jb,Xk,Ja,Jc,Jd,JJ],[Jb,0xcc00cccccc00cccc,Ja,Jc,Jf,Jd],[Jb,ZA,Ja,Jc,Jd],[Jb,ZC,Ja,Jc,Jf,Jd],[Jb,KG,Ja,Jc,KK,Jf,Jd],[Jb,KG,Ja,Jc,Kw,Jf,Jd],[Jb,KG,Ja,Jc,Jf,Jd,Ji],[Jb,KG,Ja,KK,Jf,Jd],[Jb,KG,Jc,Jf,JL,Jd],[Jb,KG,Jc,Jf,Jd,Jz],[Jb,Vh,Ja,Jc,Jf,Jd],[Jb,Vh,Jc,Jf,Jd],[Jb,QW,Ja,Jc,Jf,Jd],[Jb,QW,Ja,Jc,Jf,Jd,Ji],[Jb,QW,Jc,Jf,Jd],[Jb,QW,Jc,Jf,Jd,Ji],[Jb,0xcccccc00cccccc00,Ja,Jc,Jf,Jd],[Jb,Ja,ZI,Jc,Jf,Jd],[Jb,Ja,Jc,ZQ,Jf,Jd],[Jb,Ja,Jc,QZ,Jf,Jd],[Jb,Ja,Jc,0xf0fcf0fcf0fcf0fc,Jf,Jd],[Jb,Ja,Jc,0xf0ff0000f0ff0000,Jf,Jd],[Jb,Ja,Jc,0xf0fff0f0f0fff0f0,Jf,Jd],[Jb,Ja,Jc,Yf,Jf,Jd],[Jb,Ja,Jc,J3,Jf,Jd],[Jb,Ja,Jc,KK,Jf,Jd],[Jb,Ja,Jc,Jw,Kw,Jf,Jd],[Jb,Ja,Jc,Jw,Jf,Jd,JJ],[Jb,Ja,Jc,Kw,Jf,Ji],[Jb,Ja,Jc,Kw,Jd,JJ],[Jb,Ja,Jc,Jf,0xff00ffccff00ffcc,Jd],[Jb,Ja,Jc,Jf,Vt,Jd],[Jb,Ja,Jc,Jf,Qj,Jd],[Jb,Ja,Jc,Jf,Qk,Jd],[Jb,Ja,Jc,Jf,Xr,Jd],[Jb,Ja,Jc,Jf,Yk,Jd],[Jb,Ja,Jc,Jf,Z8,Jj,Jd],[Jb,Ja,Jc,Jf,Z8,Jd],[Jb,Ja,Jc,Jf,0xfff0f0f0fff0f0f0,Jd],[Jb,Ja,Jc,Jf,Jd,Yo],[Jb,Ja,Jc,Jf,Jd,0xffff0f00ffff0f00],[Jb,Ja,Jc,Jf,Jd,Jak],[Jb,Ja,Jc,Jf,Jd,0xffffcc00ffffcc00],[Jb,Ja,Jc,Jf,Jd,Jaz],[Jb,Ja,Jc,Qk,Jd],[Jb,Ja,QZ,Jf,Jd],[Jb,Ja,Yf,Jf,Jd],[Jb,Ja,KK,Jf,Jd],[Jb,Ja,Jw,Jf,Jj,Jd],[Jb,Ja,Jw,Jf,Jd,Ji],[Jb,QY,Jc,Jf,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 99) (nx := s6_x_5) (decHints s6_P 919 [0x2f0101214675805f,0xf00f301012107011,0x8c9b3b1a3f2303a3,0x3b750f5beb6b2b4b,0x963f58b4b0420201,0xf055b98ba63f2190,0x2dd0fb0f02910470,0xc062f2001f6babfb,0xf010482f02b3b1a0,0x1c701079c31c8c74,0xb41010101019eb1a,0x1aac73a83f120741,0xbc241b5240b4f158,0xed61f32c2ddb3d2d,0x1db35c15d33cecdb,0x20c4f583fc4c4dfd,0x4b26c020833b287b,0xc3202e1fa0f404ad,0x386b0d02301015b6,0x812b2017d1d81261,0x43210f027b2320dd,0xeb02bba4f12d2f10,0x25d3f003ff2f2d3f,0x88c506dbb505030d,0x0320fd1f237b0204,0x10129109c2094f12,0x27102041240fcb12,0x8121052102151073,0xd6c040140102027c,0x02158d23c02018b8,0x209041292f402042,0x91b194a4f3f04264,0x8d1b91f4c991f90f,0x49104d4a2f120909,0xf40343409190fa41,0x1019d80f40149060,0x0207c09124010504,0x0b2f107b22f2d202,0x1f1232f7c0f20f5c,0xb3f1406010c0f0d0,0x2f0121b3f3140102,0x2c1f42f40ffb32f2,0x24f1510202085c1f,0x301648301585f020,0x0f02014f120e3f20,0xf12011b41f5d0626,0xf2620208060420c2,0x0180113f0242f072,0x120481612f02f72f,0xa5fb0f12a1f82f20,0xa1f3b0f72a1f44f2,0x126f0f0207c870f1,0x95f80f01640480f0,0x6106419d6012e0f6,0x01501262f4f489d1,0x042a4a4012120142,0x01541542010341a3,0x0410301515415151,0x1f07c11f6d04164f,0x42021d06012131f2,0xf04d1fec01214040,0xf084f212530f0151,0x1b11b51fb1ffd1b1,0x1250fc0f127fc171,0x20a2f5265f151582,0xf40402021dccc7ba,0x2f29b1e2f01e1fd2,0x17bab2b2f09b03ff,0x10c2f5275f212102,0x4211b020255f2140,0x12721b341b10421b,0xf141010a0f101312,0x41012720450127f1,0xf0145054f2034f43,0x304f452f83fab2e2,0x2e3f141a3d0f762f,0x27c141e4f3012304,0x4f0207d13f264e0f,0x0200c241f011f42d,0x0f4bb0ac221f4301,0x01021c51f07c31ff]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_6 : 117 = s6_d_6.length := rfl
def s6_d_7 : List (List Nat) := [[VB,Jb,Ja,Jc,Jf,Jd],[J1,Jb,Ja,Jc,Jf,Jd],[Kb,Jb,Ja,Jc,Jf,Jd],[KM,Jb,Ja,Jc,Jf,Jd],[KX,Jb,Ja,Jc,Jf,Jd],[V6,Jb,Ja,Jc,Jf,Jd],[Ju,Jb,Ja,Jc,Jf,Jd],[VJ,Jb,Ja,Jc,Jf,Jd],[JP,Jb,Ja,Jc,Jf,Jd],[Jb,Xk,Ja,Jc,Jf,Jd],[Jb,KG,Ja,Jc,Jf,Jd],[Jb,Ja,Jc,Jw,Jf,Jd],[Jb,Ja,Jc,Kw,Jf,Jd],[Jb,Ja,Jc,Jf,JL,Jd],[Jb,Ja,Jc,Jf,Jj,Jd],[Jb,Ja,Jc,Jf,Jd,Jz],[Jb,Ja,Jc,Jf,Jd,Ji],[Jb,Ja,Jc,Jf,Jd,JJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 117) (nx := s6_x_6) (decHints s6_P 432 [0x4feb071f2b2cd96f,0xd033bf4f13104b1a,0x3f5b10126b02b20c,0xb4f74f64f386f035,0xbaca53f81f30b56f,0xab2c7a30c71c9c3f,0x0cce2f503bd8b39b,0xd13fec3b06ffd3c5,0xc0205d23034c6c0b,0xb29c300f234dfc55,0x03f5062f20203c2c,0x57d2cb381fbb10dc,0x08b3bb236d151d12,0x0f40f4c4b30fcc03,0x43f34f30373ffb25,0x018d3073ff2f16f3,0xff3f030f433f10b3,0xc451fe1f34ad0b42,0x0f40f0b33f6380fd,0xadf1f0b5b70f4d06,0xf06d9baba0f9d90f,0x0cb0103d2f26f0c3,0x1f072f346f05f22f,0x1d0c02fd0f6b5c07,0x30b66fc4f3bd3c3f,0x0f1030123024f36f,0x2f0cd2b271f352f6,0xf030f276fe4f54f8,0x06033cc5f2320bc0,0x202b292f05d01f26,0x01c2e0f70ff0f08d,0xcd4f0d0325f15f6c,0xd361f7dac21f11f8,0xf30350f11f1b61fe,0xb30f5f3d0f1e0f10,0x1f3cb39d90f31f11,0x0bd01f030cb32f04,0xf0b43f3db5f02323,0xb02020cc4044f215,0x5fd5f2323f1f0b30,0x0b92f0dcddbc23fe,0x45f0cd20f03104f0,0x2f01f0ffc0125f0b,0x4f04b1b2fc2f84fa,0x2c31f1adad0b12f1,0xf281f0d1f1323f13,0xf202f100f52f2521,0xf105a0f1503b2094,0xcbbb141f3b0f5023,955]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
def s6_x_7 := toC16 s6_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_7 : 18 = s6_d_7.length := rfl
def s6_d_8 : List (List Nat) := [[Jb,Ja,Jc,Jf,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_8 : LevelN true s6_T 8 s6_d_8 := levelStep_fast (nl := 18) (nx := s6_x_7) (decHints s6_P 21 [0xb1cfb2bab0b35fdd,0xdebac8b3b2c9b9c5,0x000006b4bbc0c8c3]) s6_cfg s6_l_7 s6_n_7 rfl (by decide +kernel)
def s6_x_8 := toC16 s6_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_8 : 1 = s6_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 9 := lowSearch s6_B s6_l_8 (by decide +kernel)

def s7_T : Nat := 0x1818181818181818
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16]
def s7_QM : List Nat := [1,2,4,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 63 2 6 64 (ofL [65]) (ofL [4095]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14,15]]
def s7_d_2 : List (List Nat) := [[Jk,Kt,Ja],[KX,V8,Jb],[Y8,Ja,Jc],[0x3232323232323232,Jb,Jc],[J8,Jb,Jc],[0x5454545454545454,Ja,Jc],[X0,X9,Jc],[Zn,Ja,Jc],[Jb,0xb0b0b0b0b0b0b0b0,Ja],[Jb,0xc8c8c8c8c8c8c8c8,Jc],[Jb,Ja,0xd0d0d0d0d0d0d0d0],[Jb,Ja,0xf2f2f2f2f2f2f2f2],[Jb,Ja,0xf4f4f4f4f4f4f4f4],[Jb,ZM,Jc],[Ja,0xeaeaeaeaeaeaeaea,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_2 : 15 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[Jk,Jb,Ja,Jc],[KX,Jb,Ja,Jc],[V7,Jb,Ja,Jc],[V8,Jb,Ja,Jc],[0x4444444444444444,Jb,Ja,Jc],[Kt,Jb,Ja,Jc],[X0,Jb,Ja,Jc],[JX,Jb,Ja,Jc],[Jb,Zy,Ja,Jc],[Jb,Ja,X9,Jc],[Jb,Ja,Jc,Jm],[Jb,Ja,Jc,Jw]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 15) (nx := s7_x_2) (decHints s7_P 19 [0x52b2081b1a0b104b,1732846395]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 12 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[Jb,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 12) (nx := s7_x_3) (decHints s7_P 13 [0x0410b860a753921b]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 1 = s7_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 0x0357aacc0357aacc
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,17,21),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (252645135,7,[0,3,4,1],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (808464432,5,[0,3,4],false) := mkSlice (w := 4) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (15728880,3,[1,4,0],false) := mkSlice (w := 4) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (84215045,3,[4,1,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (202116108,3,[4,3,0],true) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_6 : SliceProp true s8_R s8_T (251662080,3,[0,4,1],false) := mkSlice (w := 8) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_7 : SliceProp true s8_R s8_T (572662306,3,[3,4,2],false) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_8 : SliceProp true s8_R s8_T (855651072,3,[0,4,2],false) := mkSlice (w := 8) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_9 : SliceProp true s8_R s8_T (3233857728,3,[4,3,0],true) := mkSlice (w := 6) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_10 : SliceProp true s8_R s8_T (655370,3,[1,4],false) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(252645135,7,[0,3,4,1],false),(808464432,5,[0,3,4],false),(61680,3,[0,1,3],false),(15728880,3,[1,4,0],false),(84215045,3,[4,1,3],false),(202116108,3,[4,3,0],true),(251662080,3,[0,4,1],false),(572662306,3,[3,4,2],false),(855651072,3,[0,4,2],false),(3233857728,3,[4,3,0],true),(655370,3,[1,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,s8_s_2,s8_s_3,s8_s_4,s8_s_5,s8_s_6,s8_s_7,s8_s_8,s8_s_9,s8_s_10,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(10,[]),(2,[]),(1,[]),(8,[]),(9,[]),(4,[]),(1,[(2,0,2)]),(1,[(2,1,2)]),(7,[]),(0,[(1,1,2)]),(3,[]),(1,[(0,0,2)]),(5,[]),(0,[(1,1,2),(0,4,0)]),(1,[(1,0,1)]),(1,[(1,1,2)]),(1,[(1,0,2)]),(1,[(0,0,1)]),(1,[(1,1,2),(0,3,0)]),(0,[(0,0,2),(1,4,1)]),(6,[]),(1,[(2,0,1)]),(1,[(3,1,2)]),(0,[(2,0,2)]),(1,[(1,1,2),(2,3,0)]),(1,[(0,1,2)]),(0,[(0,2,3),(1,1,3)]),(0,[(3,1,2)]),(0,[(2,0,2),(1,2,3)]),(0,[(0,0,2)]),(0,[(2,0,2),(2,2,3)]),(0,[(0,0,2),(1,2,3)]),(1,[(0,0,2),(3,3,1)]),(0,[(1,2,3)]),(1,[(3,0,1)]),(1,[(0,0,2),(1,3,1)]),(1,[(0,1,2),(3,3,0)]),(0,[(1,1,3),(2,4,2)]),(0,[(2,2,3)]),(1,[(3,0,2)]),(0,[]),(1,[(0,1,2),(1,3,0)]),(0,[(1,1,2),(0,4,3)]),(1,[(2,0,2),(3,0,2)]),(1,[(3,0,1),(3,3,2)]),(1,[(3,0,1),(1,3,2)]),(1,[(0,0,1),(1,0,1)]),(0,[(1,1,3)]),(0,[(2,0,3),(1,4,2)]),(0,[(2,0,3)]),(0,[(0,2,3)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,6,7,9,11,13,15,16,17,18,20,22,24,25],[0,1,4,5,8,10,12,14,19,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,64,128,512,2048,8192,32768,65536,131072,262144,1048576,4194304,16777216,33554432]
def s8_QM : List Nat := [1,2,16,32,256,1024,4096,16384,524288,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 51 51 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,3,2,4,5,6,8,7,12,11,15,20,16,22,51],[52,53,59,10,14,55,9,13,17,54,57,58,60,23,56,64],[25,34,79,90,61,71,78,117,19,65,69,77,81,83,89,92],[97,99,103,114,115,128,18,21,39,62,63,66,70,73,80,82],[84,85,87,91,101,110,116,123,126,127,136,67,68,74,86,88],[94,96,98,104,111,113,120,121,122,124,125,132,134,135,184,24],[27,28,29,30,72,75,76,93,95,100,102,105,106,112,118,119],[130,133,137,144,147,148,155,174,183,186,26,31,35,108,109,129],[131,138,140,141,142,143,145,146,149,150,152,153,157,158,159,160],[167,175,177,182,187,189,190,192,194,195,244,32,33,107,139,151],[154,156,162,163,164,165,166,168,169,170,173,176,178,179,180,181],[188,191,193,196,239,242,243,245,36,37,38,40,45,46,47,48],[161,171,172,185,197,198,203,205,210,212,215,218,220,221,226,227],[228,229,231,232,233,234,235,236,237,238,240,241,246,247,248,249],[250,41,42,43,44,49,50,199,200,201,202,204,206,207,208,209],[211,213,214,216,217,219,222,223,224,225,230,251]]
def s8_d_3 : List (List Nat) := [[Jx,Xp,Jf,Jz],[Jx,Jw,Vu,Jz],[Ju,Ja,KT,JJ],[Ju,Ja,Ks,Qc],[JP,Jc,KT,JL],[Jb,Zw,Jw,Jd],[Jb,ZZ,Jf,Jz],[Jw,Jf,KT,Jz],[Jw,KT,JL,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 9 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[Jx,Jl,Jw,Jf,Jz],[Jx,Ju,Ja,Kj,JJ],[Jx,JP,Jc,Kj,JL],[Jx,Xc,Jw,Jf,Jz],[Jx,Ve,Jw,Jf,Jz],[Jx,Jb,Vs,Jf,Jz],[Jx,Ja,Jc,Ks,Jz],[Jx,Ja,Jc,Vu,Jz],[Jx,Ja,Xp,Jf,Jd],[Jx,Jw,Jf,Kj,Jz],[Jx,Jw,Kj,JL,Jd],[YD,Jb,Jw,Jf,Jd],[J1,Qg,Jb,Jw,Jd],[J1,Jb,J3,Jf,Jz],[Q8,Jb,Jw,Jf,Jz],[K2,JZ,Jb,Jw,Jd],[K2,Jb,J3,Jf,Jd],[K2,Jb,0xfcfc0030fcfc0030,Jf,Jd],[K2,Jb,Jw,Kj,Jd],[YL,VF,Ja,Jc,Jd],[Qg,KI,Jb,Jw,Jd],[Qg,Jb,J3,Jf,Jd],[VF,Kr,Ja,Jc,Jd],[0x0300ffcc0300ffcc,Jb,J3,Jf,Jd],[0x0302ffaa0302ffaa,Jb,Ja,Jf,Jd],[0x0f0a05000f0a0500,Ja,Jf,KT,Jd],[Ju,JZ,JK,Ja,JJ],[Ju,JZ,Kr,Ja,Jd],[Ju,JZ,Ja,Ks,Jd],[Ju,KI,Ja,Ks,Jd],[Ju,JK,Ja,Jf,Qc],[Ju,Kr,Ja,Ks,Jd],[Ju,Ja,Jf,KT,Jd],[QR,JZ,Kr,Ja,Jd],[JP,JZ,JK,Jc,JL],[JP,XS,Jb,Jc,Jf],[JP,Ja,Jc,Jf,KT],[JZ,JK,Jw,Jf,Jz],[JZ,JK,Jw,JL,Jd],[JZ,Kr,Ja,Jw,Jd],[JZ,Jb,J3,JL,Jd],[JZ,Jb,Jw,Jd,VZ],[Zd,Jb,Jw,Jd,Jz],[XS,Jb,Jw,Jf,Jd],[0x5554550055545500,Ja,J3,Jf,Jd],[Qt,Ja,J3,Jf,Jd],[Qt,Jw,Jf,Jd,Jz],[Zg,Jb,Jw,Jf,Jd],[KI,JK,Jw,Jf,Jz],[0xaaa8aa00aaa8aa00,Ja,J3,Jf,Jd],[Kr,Ja,J3,Jf,Jd],[Kr,ZN,Jw,Jf,Jd],[Kr,Jw,Jf,Jd,Jz],[Jb,Zv,Jw,Jf,Jd],[Jb,Zw,Ja,Jc,Jd],[Jb,Ja,J3,Jf,Q1],[Jb,Ja,0xfcfc0054fcfc0054,Jf,Jd],[Jb,Ja,ZZ,Jf,Jd],[Jb,Ja,0xfcfca800fcfca800,Jf,Jd],[Jb,QY,J3,Jf,Jd],[Jb,X8,J3,Jf,Jd],[Jb,Xl,J3,Jf,Jd],[Jb,Xp,Jf,Jd,Jz],[Jb,J3,Jf,Jd,VZ],[Jb,J3,Jf,Jo,Jz],[Jb,J3,Kj,JL,Jd],[Jb,Yg,Jf,Jd,Jz],[Jb,Vs,Jf,JL,Jd],[Jb,Vs,Jf,Jd,Jz],[Jb,Vs,Jf,Jz],[Jb,Z0,Jf,Jd,Jz],[Jb,Yh,Jf,Jd,Jz],[Jb,Jw,Jf,Qc,Jz],[Jb,Jw,Vu,Jd,Jz],[Ja,Jc,Jf,KT,Jz],[Ja,Jc,KT,Ks,Jd],[Ja,Jc,KT,JL,Jd],[Ja,Jc,KT,Jd,JJ],[Ja,Jc,Z6,Ks,Jd],[Ja,Jc,Z6,Jd,JJ],[Ja,Jc,Ks,Jd,Qc],[Ja,Jc,Ks,Jd,Q1],[Ja,Jc,Vu,Jd,Jo],[Ja,Jc,Kj,Jd,Jap],[Ja,Qy,Jf,KT,Jd],[Ja,Jw,Jf,KT,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 9) (nx := s8_x_3) (decHints s8_P 39 [0xb0c4b5b15bab6b1c,0xb6bebeb6b3c0b7b4,0xfb3c1b53c7b0caba,0xab7b0c55bfb684b0,209447787]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 86 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[Yt,Ju,Jb,Ja,Jf,Jd],[Jx,Jl,Ju,Ja,Jf,Jd],[Jx,Jl,JP,Ja,Jc,Jf],[Jx,Jl,Ja,Jc,Jf,Jz],[Jx,Jl,Ja,Jw,Jf,Jd],[Jx,KM,Ju,Jb,Ja,Jf],[Jx,Ju,Jb,Ja,Jf,JJ],[Jx,Ju,Ja,Jf,Kj,Jd],[Jx,JP,Jb,Jc,Jf,JL],[Jx,JP,Jb,Jc,Jf,Jz],[Jx,JP,Ja,Jc,Jf,Kj],[Jx,Xc,Ja,Jc,Jf,Jz],[Jx,Vo,Ja,Jc,Jf,Jd],[Jx,JK,Ja,Jc,Jf,Jz],[Jx,Ve,Ja,Jc,Jf,Jz],[Jx,Jb,Ja,J3,Jf,Jd],[Jx,Jb,Ja,Vs,Jf,Jd],[Jx,Jb,X7,Jc,Jf,Jz],[Jx,Jb,Jw,Jf,JL,Jd],[Jx,Jb,Jw,Jf,Jd,Jz],[Jx,Jb,Jw,Jf,Jz],[Jx,Ja,Jc,Jf,KT,Jd],[Jx,Ja,Jc,Jf,Ks,Jd],[Jx,Ja,Jc,Jf,Kj,Jz],[Jx,Ja,Jc,Ks,Jd],[Jx,Ja,Jc,Kj,JL,Jd],[Jx,Ja,Jc,Kj,Jd,JJ],[Jx,Ja,Qy,Jf,Kj,Jd],[Jx,Ja,Jw,Jf,Kj,Jd],[YD,Jb,Ja,Jc,Jf,Jd],[J1,Qg,Jb,Ja,Jc,Jd],[J1,Jb,Ja,J3,Jf,Jd],[J1,Jb,Jw,Jf,Jd,Jz],[0x0000ff220000ff22,Jb,Ja,Jc,Jf,Jd],[Q8,Ju,Jb,Ja,Jf,Jd],[Q8,JP,Jb,Ja,Jc,Jf],[Q8,Jb,Ja,Jc,Jf,Jz],[Q8,Jb,Ja,0xf0f0fffaf0f0fffa,Jf,Jd],[Q8,Jb,Ja,Jw,Jf,Jd],[K2,JP,Jb,Jc,Jf,Jd],[K2,JZ,Jb,Ja,Jc,Jd],[K2,Jb,Ja,Jc,Kj,Jd],[K2,Jb,QY,Jc,Jf,Jd],[K2,Jb,Jw,Jf,JL,Jd],[K2,Jb,Jw,Jf,Jd],[Jl,Jb,Ja,J3,Jf,Jd],[Jl,Jb,Jw,Jf,Jd,Jz],[Kf,Ju,Ja,Jf,Jd],[Kf,Ja,Jc,Jf,Jd,Jz],[Kf,Ja,Jw,Jf,Jd],[Qg,JP,Jb,Jc,Jf,Jd],[Qg,KI,Jb,Ja,Jc,Jd],[Qg,Jb,Jw,Jf,Jd],[Qg,Jb,Jw,Jf,Jd,Jz],[VF,Jb,Ja,Jc,Jd],[VF,Jb,Ja,Jc,Jd,JJ],[0x0202aaaa0202aaaa,Jb,Ja,J3,Jf,Jd],[0x0300ff000300ff00,Jb,Ja,J3,Jf,Jd],[0x0f0a0f000f0a0f00,Jb,Ja,Ks,Jd],[Ju,JZ,JK,Ja,Jf,Jd],[Ju,JZ,Jb,Ja,Jd,JJ],[Ju,Vc,Jb,Ja,Jd],[Ju,Qt,Ja,Jf,Jd],[Ju,Qt,Ja,Jf,Jd,JJ],[Ju,KI,JK,Ja,Jf,Jd],[Ju,Xf,Jb,Ja,Jf,Jd],[Ju,JK,Jb,Ja,Jf,JJ],[Ju,Kr,Jb,Ja,Jf,Jd],[Ju,Kr,Ja,Jf,Jd],[Ju,Kr,Ja,Jf,Jd,JJ],[Ju,Jb,X4,Ja,Jf],[Ju,Jb,Ja,Jf,Xq,Jd],[Ju,Jb,Ja,Jf,Ks,Jd],[Ju,Jb,Ja,Jf,Jd,Qc],[Ju,Jb,Ja,Jf,Jd,Q1],[Ju,Jb,Ja,Jf,Qc],[Ju,Jb,Ja,Ks,Jd],[Ju,Jb,Ja,Kj,Jd,JJ],[Ju,Jb,QY,Jf,Jd],[Ju,Ja,Jf,VW,Jd],[0x0f0f05000f0f0500,Jb,Ja,Jf,Jd,Qc],[0x0f0f0a000f0f0a00,Jb,Ja,Jf,Jd,Q1],[QR,JZ,Jb,Ja,Jd,JJ],[QR,Qt,Ja,Jf,Jd],[QR,Kr,Jb,Ja,Jf,Jd],[QR,Kr,Ja,Jf,Jd],[JP,JZ,JK,Ja,Jc,Jf],[JP,JZ,Jb,Jc,JL,Jd],[JP,Qt,Ja,Jc,Jf,Jd],[JP,KI,JK,Ja,Jc,Jf],[JP,JK,Jb,Jc,Jf,JL],[JP,Kr,Ja,Jc,Jf,Jd],[JP,Jb,Ja,Jc,Jf,Qc],[JP,Jb,Jc,Kj,JL,Jd],[Za,JZ,Jb,Ja,Jc,Jd],[JZ,JK,Ja,Jc,Jf,Jz],[JZ,JK,Ja,Jc,Ks,Jd],[JZ,JK,Ja,Jc,JL,Jd],[JZ,JK,Ja,Jc,Jd,JJ],[JZ,JK,Ja,Jw,Jf,Jd],[JZ,Ve,Ja,Jc,Jf,Jd],[JZ,Kr,Ja,Jc,Jd],[JZ,Kr,Ja,Jc,Jd,JJ],[JZ,Jb,Ja,Jc,Qk,Jd],[JZ,Jb,Ja,Jc,Jd,VZ],[JZ,Jb,Ja,J3,Jf,Jd],[JZ,Jb,Ja,Jw,Jd,JJ],[JZ,Jb,Jw,Jf,Jd,Jz],[JZ,Jb,Jw,JL,Jd],[JZ,Ja,Jc,Ks,Jd],[Zd,Jb,Ja,Jc,Jd,Jz],[Vc,JK,Jb,Ja,Jc,Jz],[Vc,Jb,Ja,VP,Jc,Jd],[Vc,Jb,Ja,Jc,Jd,Jz],[Vc,Jb,Ja,Jw,Jd],[XS,Jb,Ja,Jc,Jf,Jd],[Xc,Jb,Jw,Jf,Jd,Jz],[Qt,Ja,Jc,Jf,Jd,Jz],[Qt,Ja,Jw,Jf,Jd],[Vo,Ja,Jc,Jf,Jd],[Zg,Jb,Ja,Jc,Jf,Jd],[0x7733550077335500,Jb,Ja,Jc,Jf,Jd],[Qv,Ja,Jc,Jf,Kj,Jd],[KI,JK,Ja,Jc,Jf,Jz],[KI,JK,Ja,Jw,Jf,Jd],[KI,Jb,Ja,J3,Jf,Jd],[KI,Jb,Jw,Jf,Jd,Jz],[KI,Ja,Jc,Ks,Jd],[Xf,Jb,Ja,Jw,Jf,Jd],[QU,Jb,Jw,Jf,JL,Jd],[QU,Ja,Jc,Kj,Jd],[JK,Jb,Ja,Jc,Ks,Jz],[JK,Jb,Jw,Jf,JL,Jd],[JK,Jb,Jw,Jf,Jz],[JK,Ja,Jc,Jf,KT,Jd],[JK,Ja,Jc,Jf,Jd,Qc],[JK,Ja,Jc,Jf,Jd,Q1],[Ve,Jb,Jw,Jf,Jd,Jz],[Ve,Ja,Jc,Jf,Jd,Jo],[Kr,Jb,Ja,Jw,Jf,Jd],[Kr,Ja,ZN,Jc,Jf,Jd],[Kr,Ja,Jc,Kw,Jd,JJ],[Kr,Ja,Jc,Jf,Jd,Q1],[Kr,Ja,Jc,Jf,Jd,Jz],[Kr,Ja,Jc,Ks,Jd],[Kr,Ja,Jw,Jf,Jd],[0xaaaaaa88aaaaaa88,Ja,Jc,Jf,Jd],[Jb,X4,Ja,Jc,Jf,Jz],[Jb,Zv,Ja,Jc,Jf,Jd],[Jb,0xaaffaa00aaffaa00,Ja,Jc,Jd,JJ],[Jb,0xbb33aa00bb33aa00,Ja,Jc,Jf,Jd],[Jb,0xcc88ffaacc88ffaa,Ja,Jc,Jf,Jd],[Jb,Ja,VP,Jc,Ks,Jd],[Jb,Ja,0xf0a0ffaaf0a0ffaa,Jf,Jd],[Jb,Ja,Jc,Jf,Z5,Jz],[Jb,Ja,Jc,Jf,0xffaacc88ffaacc88,Jd],[Jb,Ja,Jc,Jf,0xffcc5544ffcc5544,Jd],[Jb,Ja,Jc,Jf,Jd,0xffff0022ffff0022],[Jb,Ja,Jc,Jf,Jd,Jap],[Jb,Ja,Jc,Jf,Qc,Jz],[Jb,Ja,Jc,0xff22ff00ff22ff00,Jd],[Jb,Ja,Jc,Ks,Jd,Jz],[Jb,Ja,Jc,Vu,Jd],[Jb,Ja,Jc,Vu,Jd,Jz],[Jb,Ja,Qy,Jf,Xq,Jd],[Jb,Ja,Xp,Jf,Jd],[Jb,Ja,J3,0xfefeaaaafefeaaaa,Jf,Jd],[Jb,Ja,J3,Jf,Kj,Jd],[Jb,Ja,J3,Jf,0xfffcff00fffcff00,Jd],[Jb,Ja,J3,Jf,Jd,Jo],[Jb,Ja,J3,Jf,Jd,JJ],[Jb,Ja,Yg,Jf,Jd],[Jb,Ja,Vs,Jf,Jd],[Jb,Ja,Z0,Jf,Jd],[Jb,Ja,Yh,Jf,Jd],[Jb,Ja,Jw,Jf,Jd,Qc],[Jb,Ja,Jw,Jf,Jd,Q1],[Jb,Ja,Jw,Ks,Jd],[Jb,QY,Jw,Jf,Jd],[Jb,QY,0xfcfcfffcfcfcfffc,Jf,Jd],[Jb,ZJ,Jw,Jf,Jd],[Jb,X8,Jw,Jf,Jd],[Jb,ZL,Jw,Jf,Jd],[Jb,Xl,Jw,Jf,Jd],[Jb,VP,Jw,Jf,Jd],[Jb,J3,Jf,JL,Jd],[Jb,J3,Jf,Jd,Jz],[Jb,Jw,Z1,Jf,Jd,Jz],[Jb,Jw,Jf,Kj,Jd,Jz],[Jb,Jw,Jf,Xr,JL,Jd],[Jb,Jw,Jf,Z7,Jd],[Jb,Jw,Jf,Jd,Jo,Jz],[Jb,Jw,Jf,Jd,Jz,JJ],[Jb,Jw,Jf,Jd,VZ],[Jb,Jw,Kj,JL,Jd],[Ja,Jc,Jf,KT,Jd],[Ja,Jc,Jf,VW,Jd,Jz],[Ja,Jc,VW,Jd,JJ],[Ja,Jc,Ks,Jd,Jo],[Ja,Jw,Jf,VW,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 86) (nx := s8_x_4) (decHints s8_P 558 [0xb2d5b4b4b0cb073f,0x018afeb6b70f66b5,0x33f3c602bab0c1fb,0x1f3c610643f19c02,0x22f662febab4b1cb,0xfb51d0f51cf1f010,0xf5bad6b9c5e0f151,0xded917b1c9cf0f22,0x04ccc0b4c00ba0ff,0xf08ec26f0bec01fd,0x1f82f3f804fc0500,0xf4b1b01f800ffc21,0x2ac03f3b101010d7,0x23bfd1b3b92f2ac3,0xf3f5120f0101010f,0x00d7c1d2d1210203,0xfcb042f006fbc0d1,0xbc40f0bdbc10d030,0xb1d0cb7c30f019af,0x7c40f014f1d018fc,0xfbd0106af0415b01,0x0f1bbd50f1b42f50,0x42f60f06c60f70f5,0x6b09b8bbd060f31f,0x0f3de0fd0f41ff1f,0x8c41f3d2f0f0dad6,0x0391f4d03f50fbc5,0xf81f41c0f4d8c80f,0x0f03d8bdb8b4d041,0xc02054f500f4d8b8,0x1f51f101018bc2f7,0x42f5d042f5d0eba3,0xd26d51071f10161f,0x6d71f40113f323f6,0x2030f1b2002f2ac0,0x1fb28f028f512f05,0x1f6d71613d51f202,0x2f1d54f0d0f104f4,0x2463f5abac2fe1f0,0xd002f20f53ff2f8c,0x0f5202f020bd07db,0x90fbd7d1b8c2f2f4,0x4f01410181f01495,0xb19c0f8b012f4041,0xf0c14f52563f210f,0x021a1f27b014f5e1,0xf1bd2fe2fa2f1b0f,0x8d061f90f69d03f3,0x0b1f43f33f68cc08,0x0f01d1f27af2bc1f,0x4f13f34224f18f4c,0x40a0f8201211b123,0x0491f748b120a0f8,0x0fb0f1223fed4041,0x19d01f8d321ff3f8,0xf1c3b0392f8d4c13,0x0c1f9d318ec11ba1,0x8d44d21d1f05d7d6,0xb0f09b9c026c2820,0xff1fe0f0f0ffc29b,0x0101add0f2db2f70,0x0144f0101053f101,257]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 200 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[Yt,Jb,Ja,Jc,Jf,Jd],[0x0000222200002222,Jb,Ja,Jc,Jf,Jd],[Jx,Jl,Ja,Jc,Jf,Jd],[Jx,KM,Jb,Ja,Jc,Jf,Jd],[Jx,Ju,Jb,Ja,Jf,Jd],[Jx,JP,Jb,Ja,Jc,Jf],[Jx,JP,Jb,Ja,Jc,Jf,Jd],[Jx,JQ,Ja,Jc,Jf,Jd],[Jx,JK,Ja,Jc,Jf,Jd],[Jx,Jb,Ja,X7,Jc,Jf,Jd],[Jx,Jb,Ja,Jc,Jf,Xq,Jd],[Jx,Jb,Ja,Jc,Jf,JL,Jd],[Jx,Jb,Ja,Jc,Jf,Jd,Jz],[Jx,Jb,Ja,Jc,Jf,Jd,JJ],[Jx,Jb,Ja,Jc,Jf,Jz],[Jx,Jb,Ja,Qy,Jf,Jd],[Jx,Jb,Ja,Jw,Jf,Jd],[Jx,Ja,Jc,Jf,Kj,Jd],[0x0000eeee0000eeee,Jb,Ja,Jc,Jf,Jd],[J1,KM,Jb,Ja,Jc,Jd],[J1,Ju,Jb,Ja,Jf,Jd],[J1,JP,Jb,Ja,Jc,Jf,Jd],[J1,Jb,Ja,Jc,Jf,Jd,Jz],[J1,Jb,Ja,Jw,Jf,Jd],[Q8,Jb,Ja,Jc,Jf,Jd],[K2,Jb,Ja,Jc,Jf,JL,Jd],[K2,Jb,Ja,Jc,Jf,Jd],[0x0022002200220022,Jb,Ja,Jc,Jf,Jd],[0x0033000000330000,Jb,Ja,Jc,Jf,Jd],[YJ,Jb,Ja,Jc,Jf,Jd],[Jl,Ju,Jb,Ja,Jf,Jd],[Jl,JP,Jb,Ja,Jc,Jf,Jd],[Jl,Jb,Ja,Jc,Jf,Jd,Jz],[Jl,Jb,Ja,Jw,Jf,Jd],[Kf,Ja,Jc,Jf,Jd],[KM,Ju,Jb,Ja,Jf,Jd],[KM,V7,Jb,Ja,Jc,Jf,Jd],[KM,Xf,Jb,Ja,Jc,Jf,Jd],[KM,Jb,Ja,Jc,Jf,Jd,Jz],[KM,Jb,Ja,Jc,Jd,JJ],[KM,Jb,Ja,Jw,Jf,Jd],[Qg,Jb,Ja,Jc,Jf,Jd],[Qg,Jb,Ja,Jc,Jf,Jd,Jz],[Ju,JZ,Jb,Ja,Jf,Jd],[Ju,JQ,Jb,Ja,Jf,Jd],[Ju,KI,Jb,Ja,Jf,Jd],[Ju,JK,Jb,Ja,Jf,Jd],[Ju,Jb,Ja,Kw,Jf,Jd],[Ju,Jb,Ja,Jf,Kj,Jd],[Ju,Jb,Ja,Jf,Jd,Jo],[Ju,Jb,Ja,Jf,Jd,JJ],[QR,Jb,Ja,Jf,Jd,JJ],[0x2222000022220000,Jb,Ja,Jc,Jf,Jd],[V7,Jb,Ja,Jc,Jf,Jd,JJ],[0x3322332233223322,Jb,Ja,Jc,Jf,Jd],[JP,JZ,Jb,Ja,Jc,Jf,Jd],[JP,Qv,Jb,Ja,Jc,Jf,Jd],[JP,KI,Jb,Ja,Jc,Jf,Jd],[JP,JK,Jb,Ja,Jc,Jf],[JP,Jb,0xbbbbaaaabbbbaaaa,Ja,Jc,Jf,Jd],[JP,Jb,ZA,Ja,Jc,Jf,Jd],[JP,Jb,Ja,Jc,Jf,Qk,Jd],[JP,Jb,Ja,Jc,Jf,Kj,Jd],[JP,Jb,Ja,Jc,Jf,Jd,Jo],[JP,Jb,Ja,Jc,Jf,Jd,JJ],[JP,Jb,Jc,Jf,JL,Jd],[JP,Jb,Jc,Jf,Jd,Jz],[0x3333222233332222,Jb,Ja,Jc,Jf,Jd],[Za,Jb,Ja,Jc,Jf,Jd],[JZ,JK,Ja,Jc,Jf,Jd],[JZ,Jb,Ja,Jc,Jf,Jd,Jz],[JZ,Jb,Ja,Jc,JL,Jd],[JZ,Jb,Ja,Jc,Jd,JJ],[JZ,Jb,Ja,Jw,Jf,Jd],[Vc,JK,Jb,Ja,Jc,Jd],[Vc,Jb,Ja,Jc,Jd],[JQ,Jb,Ja,Jc,Jf,Jd,Jz],[JQ,Jb,Ja,Jw,Jf,Jd],[Xc,Jb,Ja,Jc,Jf,Jd,Jz],[Qt,Ja,Jc,Jf,Jd],[Qt,Ja,Jc,Jf,Jd,JJ],[0x55ff000055ff0000,Jb,Ja,Jc,Jf,Jd],[Qv,Jb,Ja,Jc,Jf,Jd],[KI,JK,Ja,Jc,Jf,Jd],[KI,Jb,Ja,Jc,Jf,Jd,Jz],[KI,Jb,Ja,Jw,Jf,Jd],[Xf,Jb,Ja,Jc,Jf,Jd],[QU,Jb,Ja,Jc,Jf,JL,Jd],[QU,Jb,Ja,Jc,Jf,Jd],[JK,Jb,Ja,VP,Jc,Jf,Jd],[JK,Jb,Ja,Jc,Jf,Ks,Jd],[JK,Jb,Ja,Jc,Jf,JL,Jd],[JK,Jb,Ja,Jc,Jf,Jd,Jz],[JK,Jb,Ja,Jc,Jf,Jd,JJ],[JK,Jb,Ja,Jc,Jf,Jz],[JK,Jb,Ja,Jc,Ks,Jd],[JK,Jb,Ja,Jw,Jf,Jd],[JK,Ja,Jc,Jf,Jd,Jo],[Ve,Jb,Ja,Jc,Jf,Jd],[Ve,Jb,Ja,Jc,Jf,Jd,Jz],[Kr,Jb,Ja,Jc,Jf,Jd],[Kr,Jb,Ja,Jc,Jf,Jd,JJ],[Kr,Ja,Jc,Jf,Jd],[Kr,Ja,Jc,Jf,Jd,JJ],[Jb,X4,Ja,Jc,Jf,Jd],[Jb,Ja,X7,Jc,Jf,Jd],[Jb,Ja,QY,Jc,Jf,Jd],[Jb,Ja,ZI,Jc,Jf,Jd],[Jb,Ja,ZJ,Jc,Jf,Jd],[Jb,Ja,X8,Jc,Jf,Jd],[Jb,Ja,0xdddd0000dddd0000,Jc,Jf,Jd],[Jb,Ja,ZL,Jc,Jf,Jd],[Jb,Ja,Xl,Jc,Jf,Jd],[Jb,Ja,0xeeee0000eeee0000,Jc,Jf,Jd],[Jb,Ja,VP,Jc,Jf,Jd],[Jb,Ja,Jc,Kw,Jf,Jd,Jz],[Jb,Ja,Jc,Kw,Jd,JJ],[Jb,Ja,Jc,Z1,Jf,Jd,Jz],[Jb,Ja,Jc,Jf,Xq,Jd],[Jb,Ja,Jc,Jf,0xff22ff22ff22ff22,Jd],[Jb,Ja,Jc,Jf,Qk,Jd],[Jb,Ja,Jc,Jf,Z5,Jd],[Jb,Ja,Jc,Jf,Ks,Jd],[Jb,Ja,Jc,Jf,Kj,Jd,Jz],[Jb,Ja,Jc,Jf,Xr,JL,Jd],[Jb,Ja,Jc,Jf,Xr,Jd],[Jb,Ja,Jc,Jf,Z7,Jd],[Jb,Ja,Jc,Jf,Jd,0xffff2222ffff2222],[Jb,Ja,Jc,Jf,Jd,Jak],[Jb,Ja,Jc,Jf,Jd,Qc],[Jb,Ja,Jc,Jf,Jd,Q1],[Jb,Ja,Jc,Jf,Jd,Jo,Jz],[Jb,Ja,Jc,Jf,Jd,Jz,JJ],[Jb,Ja,Jc,Jf,Jd,VZ],[Jb,Ja,Jc,Ks,Jd],[Jb,Ja,Jc,Kj,JL,Jd],[Jb,Ja,Jc,Kj,Jd,JJ],[Jb,Ja,J3,Jf,Jd],[Jb,Ja,Jw,Kw,Jf,Jd],[Jb,Ja,Jw,Jf,Kj,Jd],[Jb,Ja,Jw,Jf,Jd,Jo],[Jb,Ja,Jw,Jf,Jd,JJ],[Jb,QY,Jc,Jf,Jd],[Jb,Jw,Jf,JL,Jd],[Jb,Jw,Jf,Jd,Jz],[Ja,Jc,Jf,VW,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 200) (nx := s8_x_5) (decHints s8_P 1515 [0x64b5205032cb20cf,0xebab010504970204,0xd1f0613c05015b6b,0x3cfb61015b0c064b,0x9c682f61c082f617,0x82f1c1682f2b7b6b,0xf10501010e6f1fd6,0x611f96514c5a2f20,0x01b34105020f8f60,0x67937bfcb2f2bf45,0xb60662f1c10f054c,0x04f4c6fb050d01b0,0xeceb21f6762f11f6,0x2c61662f1cac6ed0,0x1f612c615bc0f8f5,0x6101ab7c6020cbf0,0xf050bc00fac10ffc,0xc9c21fb2f7c1af92,0x003f1060606010d0,0xbb044f80bb010101,0x2d82934809342108,0x02bbf8b69f81d080,0x41f534301040f82d,0x10360f31f70f3d03,0xe7f80c2f3505451f,0x7f8cd2f880f4d208,0x245049013bf2028e,0x0cd1250dc120125c,0x02015b0cd4b010cd,0xb0cd5deb0426bcd5,0x1fcd5dab0202cd01,0x171f016dd7fe2f06,0x03c13b0bb13bb0f0,0x1021201015c17471,0x10120279f3b127f0,0xd3b1bf2f5c23b502,0xf81f01d23b1b90f7,0xe1f06c06c93b1b90,0x91f6ca0f0c1f1d0f,0x0db0db1010dd0dd0,0xc0f1a2c1a9d01f1f,0xcca1a0f9d23f0e0f,0x10105c71f53f05c1,0xf01ad09b0c0bf09b,0x02b0102c02b02b60,0x3ffbcc91fad00b06,0x0ba1f8d4b43fb1f3,0xf22f63f200b01010,0x5bf24502112f20f0,0x9b03057240214701,0x8b078f4024074210,0x064f73f1a4f3456f,0x4fa48b0eaf169651,0xf74f13182f1a1017,0x026912b05184fa73,0xf01934010b1b9348,0x83f9cfaf01029bf6,0xf80b06962b031f19,0xf304043493436f94,0x38c4397b84f64f83,0x742b02b0390f41c1,0x4f203b0b02040740,0xfe3f1af88f04924b,0x3fc4fa3fe4f45f93,0xaf4a8fd8fd4fa0f7,0xb3f8b25f046fc4fc,0x064f735f0a3f7db7,0x4fdaf01280fb3f6c,0xb4fb3f15ff4f05fd,0x139f089f6c63f91f,0x6c25f35f07e4f06c,0x6f86f50dc015f66f,0xf06fa6f0176f0100,0xfdd0dd01a23f0196,0x055f4eda10101099,0x1f036fc6f2d6f0dd,0x4102012f28d02cba,0x6f67020561010103,0xf0595f0cb565615f,0x8f49d74fc3f65f17,0xbf2f0db75f05c3f6,0xf65f08b149f0a9fd,0x27f05034207fdb75,0xbf50db37f1b6cb0f,0x31db0db0547f0414,0x3f5020f1a186fb8f,0xf05a3fb6f2102109,0xf14c796fe8f84fd3,0xc1cc05d4f0210a04,0x4fc3f76f85f762f4,0x8fa2f5a04f132fac,0x5185f5193f50dc2b,0xf0159f21b9fa12c1,0x2f1d3fa1e4f65fa6,0xa50101e6f014af03,0x5f46f54dd056bf25,0x7f4ec058f7bfa5aa,0x4f05020dc5342a55,0x5f20233fb5f0505f,0x0e5f25267f522f00,0x5f287fcb077f5f4f,0x05f202043fcb94fd,0x10c5ff0f2b1fcb20,0xa50c1f1a8f010134,0x9f40490102046464,0xb020408203484806,0xb9324279f1242423,0x174974104789f073,0x4049dd0199f07102,0xa0430f9104db0a9f,0x4930204b9fa16510,0xc5f3af021016d2af,0xbe9f003f13f10101,0x09b020d1f1b20428,0xb02556f50f21029b,0x17101010b1b0b020,0xc10131bbc8f13410,0x0f0cb245f17f010d,0xf02020c0f1b32022,0xc8f029b039397f21,0x01284f9f241bf70f,0xc0100af402815c05,0x2b48f2b48f715c45,0xe3f00b00b0204270,0x4343a4fd8f39fe3f,0xf95f0354fd0fe1f0,0xf1f0434349f0cb77,0xb0393a7fa5f0302f,0xb04b7fc6fd5f3462,0x8f25b3f200b20390,0x820b049f5f0b0209,0xf0145f02e5f52502,0xe8f259fdc1a2f54a,0x47f2021e0f34fdc1,0x29b083f2c7f0b2f7,0x30dc21ad1b20d04d,0x61f09f07f26f9bf1,0xc9f3baf00f19f66f,0xf29f1324fabf1d9f,0x5c0af04e2f5af040,0xb97fc7f27c012810,0x3d010209f9b8bf09,0xbf019f2ba7f0102b,0x87fb5f15f20602bd,0xf0bf5fb7f20d6f20,0x8fbf02100bebf229,0x35fc7f0344f0c2f4,0x20c9f3fcd3f0237f,0xf3d2f51ff5ff9f20,0x7f32f125f5d97f75,0x9f355f457fac10fa,0xf4e9f2db7f1316fd,0x2af75af037d81ff5,989150977]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 146 = s8_d_6.length := rfl
def s8_d_7 : List (List Nat) := [[Jx,Jb,Ja,Jc,Jf,Jd],[J1,Jb,Ja,Jc,Jf,Jd],[Jl,Jb,Ja,Jc,Jf,Jd],[KM,Jb,Ja,Jc,Jf,Jd],[Ju,Jb,Ja,Jf,Jd],[V7,Jb,Ja,Jc,Jf,Jd],[VJ,Jb,Ja,Jc,Jf,Jd],[JP,Jb,Ja,Jc,Jf,Jd],[JZ,Jb,Ja,Jc,Jf,Jd],[JQ,Jb,Ja,Jc,Jf,Jd],[KI,Jb,Ja,Jc,Jf,Jd],[JK,Jb,Ja,Jc,Jf,Jd],[Jb,Ja,X9,Jc,Jf,Jd],[Jb,Ja,Jc,Kw,Jf,Jd],[Jb,Ja,Jc,Jf,Kj,Jd],[Jb,Ja,Jc,Jf,JL,Jd],[Jb,Ja,Jc,Jf,Jd,Jo],[Jb,Ja,Jc,Jf,Jd,Jz],[Jb,Ja,Jc,Jf,Jd,JJ],[Jb,Ja,Jw,Jf,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := levelStep_fast (nl := 146) (nx := s8_x_6) (decHints s8_P 461 [0x566f1c672f7b598f,0x6f9c02c300f2c65b,0xb56b11f050504b5d,0xfd60ed601f2c0c07,0xfeb4c0ab2c3cfbec,0xf0bb0bb030377f15,0x310fac092f20f821,0x2d250f6b4b30fbc0,0x3f41f030f11d040f,0x8c252f37c35f23b7,0xf52feb0170f020bb,0x8c2031f52f13d280,0xf1d6d61f3bb310f0,0xf71fd2fabe2f5d51,0xc4e6f706031fac90,0x58f75b417f77d40b,0x1f03aaf305050606,0x0325f27f038f70f8,0x26f010a0f7d10303,0xf23f013f7fcc363f,0xa1f24f3091f7c168,0x3cfb8d34f113f40f,0x92f9d13f7fccb0f3,0xfb1fb3f37f0345f0,0x51f013fc1f7d1fe1,0xad0c072f0376fc0f,0x7f0386fd2f01e0f7,0xf22fdbf0f12f02f4,0xf74fa2c7b561f024,0xc4f84f072fa7d1a6,0x0ff1f030f188ff6f,0xb5a3fb1f12f0505d,0x4fa094fa93f72f07,0x3f05d72f34f1b4fa,0xf03fc96f03030318,0xf5c0375fa5f60f87,0x1f55f052f71f01b6,0xc3f203f03e3fb5f1,0x8f95f6d030bb0a1f,0xf64fd1fe3f03a2f7,0x0d5f3ed94f0bc236,0xf65f2020338fb0f3,0xa3f07c0db2f32f07,0x2f33f08d85f2b67f,0xc3f22f302c030bbe,0xfd85fb4fa4fc1f2d,0x5b404d4fe4fe0fec,0x316fcccce5f3044f,0xf3d20fd3fb6f316f,0x00b4dc2f032f40c6,0x4f4c83fc0f95f81f,0x4f04b205f56f46ff,0x39dd3f2c5fbb53f5,0x2f90fbb43f2332f2,0x308c52f8c255f03f,0xf93fe1f50fb5ff0f,0x57fe5fd5fad01f67,0x000080f21fc5fa5f]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_x_7 := toC16 s8_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_7 : 20 = s8_d_7.length := rfl
def s8_d_8 : List (List Nat) := [[Jb,Ja,Jc,Jf,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 20) (nx := s8_x_7) (decHints s8_P 25 [0x6bec9c08f3cfd3ac,0xf310f1c4b01fed7b,0x4cab08f0c11ffb00,15424508]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
def s8_x_8 := toC16 s8_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_8 : 1 = s8_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 0x0280028002800280
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s9_B s7_B s7_L (by decide +kernel)
def s9_Z : List SliceD := [(43690,5,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[7,9],[0,1,2,3,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [128,512]
def s9_QM : List Nat := [1,2,4,8,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 16383 2 14 16384 (ofL [16385]) (ofL [268435455]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1]]
def s9_d_5 : List (List Nat) := [[Jb,Ja,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [1]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 1 = s9_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 0x03ca03ca03ca03ca
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceD := [(21845,5,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,64,128,256,512]
def s10_QM : List Nat := [1,4,16,32,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1]]
def s10_d_5 : List (List Nat) := [[Jb,Ja,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 1 = s10_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 0x08ea08ea08ea08ea
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(52428,3,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,6,7,11],[0,2,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64,128,2048]
def s11_QM : List Nat := [1,4,16,256,512,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1]]
def s11_d_4 : List (List Nat) := [[Jb,Ja,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 1 = s11_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 0x000ea08c000ea08c
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (65535,5,[0,2,1,3],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (16711935,5,[1,0,4,2],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (572662306,5,[2,3,4],false) := mkSlice (w := 1) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (52428,3,[3,2,0],true) := mkSlice (w := 2) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(858993459,6,[0,2,3,4],false),(2863311530,6,[1,2,3,4],false),(65535,5,[0,2,1,3],false),(16711935,5,[1,0,4,2],false),(572662306,5,[2,3,4],false),(52428,3,[3,2,0],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_s_0,s12_s_1,s12_s_2,s12_s_3,s12_s_4,s12_s_5,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(3,[]),(5,[]),(2,[]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(1,1,3)]),(1,[(1,0,2),(1,1,2)]),(1,[(1,2,3)]),(1,[(2,1,3)]),(0,[(2,1,3)]),(0,[(1,1,3),(2,4,2)]),(0,[(1,1,3)]),(2,[(0,0,1)]),(0,[(1,1,3),(0,4,0)]),(0,[(1,1,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,7,13,15,17,18,19],[0,1,4,5,6,8,9,10,11,12,14,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,128,8192,32768,131072,262144,524288]
def s12_QM : List Nat := [1,2,16,32,64,256,512,1024,2048,4096,16384,65536,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 16 16 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,0,2,18,17,16,19,23,3,20,21,24,29,6,9,22],[26,28,33,5,10,15,25,27,30,34,35,37,38,4,7,8],[11,12,13,14,31,32,36,39]]
def s12_d_3 : List (List Nat) := [[Zl,JL,Jj,Jd],[J9,JL,Jj,Jd],[Jb,JL,Jj,Jai]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 3 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[0x0000a0a00000a0a0,J9,Ja,Jc,Jf],[Jy,J9,Ja,Jc,Jf],[Jy,Jb,Ja,Jj,JJ],[Jy,Jb,JL,Jj,Jd],[QC,J9,Ja,Jf,Jd],[XM,Jb,JL,Jj,Jd],[Zl,Jc,Jf,JL,Jd],[J9,Ja,Jf,Jj,Jd],[J9,Jc,Jf,JL,Jd],[Zt,Ja,Jc,Jf,Jd],[Jb,ZO,JL,Jj,Jd],[Jb,Jc,Jf,JL,Jai],[Jb,Jc,Z2,JL,Jd],[Jb,JL,Jj,Jd,Ji]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 3) (nx := s12_x_3) (decHints s12_P 8 [1128551254]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 14 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[1030792151280,Jb,Ja,Jc,Jf,Jd],[Jy,QC,Jb,Ja,Jf,Jd],[Jy,Jb,Ja,Jc,Jf,Ji],[Jy,Jb,Ja,Jc,Jf,JJ],[Jy,Jb,Ja,Jf,Jj,Jd],[Jy,Jb,Jc,Jf,JL,Jd],[V2,Jb,Ja,Jc,Jf,Jd],[QC,Jb,Ja,Jc,Jj,Jd],[QC,Jb,Ja,Jf,Jd,Ji],[YR,Jb,Ja,Jc,Jf,Jd],[XM,Jb,Jc,Jf,JL,Jd],[QR,Jb,Ja,Jc,Jf,Jd],[J9,Ja,Jc,Jf,Jd],[J9,Ja,Jc,Jf,Jd,Ji],[Jb,Ja,0xf0f0f000f0f0f000,Jc,Jf,Jd],[Jb,Ja,Jc,Jf,Z2,Jd],[Jb,Ja,Jc,Jf,Jd,0xffff00f0ffff00f0],[Jb,Ja,Jc,Jf,Jd,Jaz],[Jb,Ja,Jc,Jj,Jd,JJ],[Jb,Ja,Jf,Jj,Jd,Ji],[Jb,ZO,Jc,Jf,JL,Jd],[Jb,Jc,Jf,JL,Jd,Ji],[Jb,Jc,JL,Jj,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 14) (nx := s12_x_4) (decHints s12_P 50 [0x4b15c966b36340db,0x978c0b52b0a2cb10,0x7231bb6b2124147c,0x0a5b1b3c0b5b011b,5659]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 23 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[Jy,Jb,Ja,Jc,Jf,Jd],[QC,Jb,Ja,Jc,Jf,Jd],[Jb,Ja,Jc,Jf,Jj,Jd],[Jb,Ja,Jc,Jf,Jd,Ji],[Jb,Ja,Jc,Jf,Jd,JJ],[Jb,Jc,Jf,JL,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 23) (nx := s12_x_5) (decHints s12_P 87 [0x3b2b359c029b3bcc,0x2701218b638499ba,0xc0ab2c40b708b5ac,0x4b7b2eb79fb70ab1,0x380bfb6c0c6b1b2b,0xb212104c33bbb7b0,0x01020cb57bdb680e,0x000201a0c5b2bc1c]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_6 : 6 = s12_d_6.length := rfl
def s12_d_7 : List (List Nat) := [[Jb,Ja,Jc,Jf,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 6) (nx := s12_x_6) (decHints s12_P 12 [0x000809568430a14b]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_x_7 := toC16 s12_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_7 : 1 = s12_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 0x0288eecc0288eecc
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,25,29),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(252645135,6,[0,1,3,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_s_0,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,6,7,9,10,11,13,14,15,19,23,25],[0,1,4,5,8,12,16,17,18,20,21,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,64,128,512,1024,2048,8192,16384,32768,524288,8388608,33554432]
def s13_QM : List Nat := [1,2,16,32,256,4096,65536,131072,262144,1048576,2097152,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1]]
def s13_d_6 : List (List Nat) := [[Jb,Ja,Jc,Jf,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1]) s13_cfg (LevelN_nil true s13_T 5) rfl rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 1 = s13_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 0x18f818f818f818f8
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s14_B s7_B s7_L (by decide +kernel)
def s14_Z : List SliceD := [(65280,5,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_s_0,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,4,5,6,7,11,12],[0,1,2,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,16,32,64,128,2048,4096]
def s14_QM : List Nat := [1,2,4,256,512,1024,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1]]
def s14_d_5 : List (List Nat) := [[Jb,Ja,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 1 = s14_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def stop_T : Nat := 0x444c40480008f8f8
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,19,27),(4,4,20),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,9,[1,5,4,0,2],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,9,[5,2,3,4,0],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18374966859414961920,8,[1,2,5,4,0],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (281470681808895,7,[1,2,3,0,5],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1095216660735,6,[1,2,0,5],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (868082074056920076,6,[4,5,0,3],false) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1080880403494997760,6,[1,4,5,0],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (280375465148160,5,[2,1,0,5],false) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (23925738098196565,5,[1,5,2,4],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (6124988953138320640,5,[1,5,2,4],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (864704322795998208,5,[4,5,0],false) := mkSlice (w := 10) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (11141290,3,[1,2,4],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (13369548,3,[0,2,4],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (730144440490,3,[1,2,5],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (22518341739479120,3,[4,5,1],true) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (57420895262343168,3,[5,0,2],false) := mkSlice (w := 18) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (868068828377776128,3,[5,0,3],false) := mkSlice (w := 18) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (868082073854803968,3,[4,0,3],false) := mkSlice (w := 34) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (4899991162510656512,3,[5,2,4],false) := mkSlice (w := 10) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (5764695485306654720,3,[4,5,1],true) := mkSlice (w := 12) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (13835269164735971328,3,[0,4,5],true) := mkSlice (w := 14) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (876173328384,3,[0,2],false) := mkSlice (w := 34) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(71777214294589695,9,[1,5,4,0,2],false),(14757395258967641292,9,[5,2,3,4,0],false),(18374966859414961920,8,[1,2,5,4,0],false),(281470681808895,7,[1,2,3,0,5],false),(1095216660735,6,[1,2,0,5],false),(868082074056920076,6,[4,5,0,3],false),(1080880403494997760,6,[1,4,5,0],false),(280375465148160,5,[2,1,0,5],false),(23925738098196565,5,[1,5,2,4],false),(6124988953138320640,5,[1,5,2,4],false),(864704322795998208,5,[4,5,0],false),(11141290,3,[1,2,4],false),(13369548,3,[0,2,4],false),(730144440490,3,[1,2,5],false),(22518341739479120,3,[4,5,1],true),(57420895262343168,3,[5,0,2],false),(868068828377776128,3,[5,0,3],false),(868082073854803968,3,[4,0,3],false),(4899991162510656512,3,[5,2,4],false),(5764695485306654720,3,[4,5,1],true),(13835269164735971328,3,[0,4,5],true),(876173328384,3,[0,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(21,[]),(19,[]),(11,[]),(10,[]),(16,[]),(9,[]),(7,[]),(13,[]),(17,[]),(10,[(2,1,2)]),(4,[]),(4,[(3,1,2)]),(5,[(0,1,2)]),(8,[]),(20,[]),(9,[(0,0,1)]),(12,[]),(5,[(0,0,1)]),(9,[(2,2,3)]),(0,[(2,1,3)]),(6,[(1,1,2)]),(5,[(2,0,2)]),(1,[(0,0,4),(1,5,3)]),(0,[(1,3,4),(3,5,1)]),(2,[(1,3,4)]),(1,[(2,0,4),(1,5,1)]),(2,[(1,2,3)]),(10,[(1,1,2)]),(6,[(0,1,3)]),(1,[(1,3,4),(1,5,1)]),(2,[(2,2,4),(1,2,3)]),(0,[(2,1,4),(2,5,2)]),(2,[(2,2,4)]),(3,[(0,1,3)]),(2,[(1,2,3),(2,5,4)]),(10,[(1,0,2)]),(14,[]),(2,[(1,2,4),(0,5,0)]),(2,[(1,2,4)]),(2,[]),(2,[(2,2,3)]),(1,[(3,3,4)]),(6,[(0,2,3),(1,4,1)]),(15,[]),(0,[(2,1,2),(2,5,3)]),(1,[(1,1,3),(0,5,0)]),(6,[(0,2,3)]),(2,[(2,2,4),(1,1,3),(1,2,3)]),(2,[(1,1,3),(0,5,2)]),(2,[(1,3,4),(0,5,2)]),(6,[(2,1,2)]),(2,[(1,1,3),(1,2,3)]),(1,[(3,1,4),(2,0,4)]),(2,[(2,2,4),(1,1,3)]),(1,[(1,0,3),(3,1,4),(3,6,0)]),(1,[(1,3,4),(0,5,0)]),(1,[(0,0,4),(1,5,1)]),(1,[(3,1,4),(2,0,4),(1,0,3)]),(1,[(3,1,4),(2,0,4),(1,1,3),(1,0,3)]),(1,[(3,1,4),(1,5,3)]),(6,[(0,2,3),(3,4,1)]),(2,[(2,2,3),(2,2,4)]),(6,[(3,1,3)]),(1,[(3,1,4),(3,5,0)]),(1,[(1,1,4),(0,5,0)]),(1,[(1,1,4),(2,5,3)]),(1,[(0,0,4),(1,1,4)]),(1,[(2,0,4),(1,1,3),(1,0,3)]),(1,[(2,0,4),(1,0,3)]),(1,[(2,0,4),(1,5,3)]),(1,[(3,2,4),(0,0,4),(1,6,3)]),(1,[(3,1,4),(1,0,3),(2,6,4)]),(0,[(1,1,2),(1,2,4),(0,6,1)]),(1,[(2,0,4),(1,1,4)]),(2,[(1,1,3)]),(1,[(1,1,3)]),(1,[(2,0,4),(1,1,2),(3,5,6)]),(0,[(0,1,4),(1,5,2)]),(1,[(1,1,3),(2,5,4)]),(1,[(1,3,4)]),(3,[(0,1,3),(3,5,0)]),(1,[(2,0,1)]),(1,[(1,1,3),(1,0,3)]),(1,[(0,0,4)]),(6,[(0,1,3),(3,4,2)]),(1,[(3,1,4),(1,0,3)]),(1,[(2,0,3),(3,1,4),(2,0,4)]),(1,[(3,1,4),(2,0,4),(1,1,3)]),(1,[(1,1,4),(1,0,3)]),(1,[(1,1,4)]),(1,[(1,0,3)]),(1,[(2,0,1),(1,5,3)]),(1,[(2,0,4)]),(1,[(1,0,3),(2,5,4)]),(1,[(1,0,4)]),(1,[(2,3,4),(1,5,1)]),(1,[(2,0,3)]),(1,[(2,0,4),(1,1,3)]),(1,[(3,3,4),(3,5,0)]),(1,[(1,3,4),(2,5,1)]),(1,[(2,0,3),(3,1,4)]),(1,[(3,1,4),(1,1,3),(1,0,3)]),(1,[(3,1,4),(1,1,3)]),(1,[(3,1,4)]),(1,[(1,1,4),(0,5,0),(1,6,3)]),(1,[(1,1,3),(0,5,4)]),(1,[(1,0,4),(2,5,1)]),(1,[(3,3,4),(1,5,1)]),(1,[(1,3,4),(1,0,3)]),(2,[(1,3,4),(3,5,2)]),(1,[(2,0,3),(2,0,4)]),(6,[(3,1,2)]),(1,[(1,0,3),(2,5,1)]),(1,[(2,0,1),(1,5,4)]),(1,[(1,0,1)]),(1,[(1,1,2),(1,0,3),(0,5,6)]),(1,[(2,0,4),(1,1,2)]),(1,[(3,2,4),(1,0,3)]),(1,[(3,1,4),(1,0,3),(3,5,6)]),(2,[(1,1,3),(1,2,3),(0,5,2)]),(1,[(1,1,4),(1,0,3),(0,5,6)]),(1,[]),(1,[(1,0,1),(2,5,4)]),(1,[(3,0,3),(1,1,3)]),(1,[(1,1,2),(1,0,3)]),(1,[(3,0,4),(1,5,1)]),(1,[(3,0,4)]),(6,[(2,1,2),(1,4,3)]),(1,[(1,0,3),(1,1,2),(0,6,4)]),(1,[(2,0,4),(1,1,3),(3,5,6)]),(0,[(1,2,4),(2,1,3),(3,6,4)]),(1,[(1,1,2),(1,1,3)]),(1,[(1,1,3),(1,1,2),(0,6,4)]),(4,[(0,1,3)]),(1,[(1,1,2),(0,5,4)]),(2,[(2,2,4),(1,5,3)]),(2,[(1,3,4),(1,2,3)]),(6,[(3,2,3)]),(1,[(3,0,3)]),(1,[(2,0,3),(1,1,2)]),(1,[(1,1,2)]),(1,[(0,0,4),(3,5,3)]),(1,[(1,1,2),(1,3,4),(0,5,6)]),(1,[(2,0,3),(3,2,4)]),(1,[(3,3,4),(3,2,4)]),(1,[(1,0,3),(3,2,4),(1,6,1)]),(6,[(0,1,3),(1,4,2)]),(1,[(3,2,4)]),(2,[(2,2,4),(1,3,4),(1,2,3)]),(1,[(3,0,3),(1,5,4)]),(1,[(0,0,3),(1,5,4)]),(1,[(3,0,3),(1,3,4)]),(6,[(2,1,3)]),(0,[(1,2,3),(1,5,4),(0,6,1)]),(1,[(3,0,3),(1,5,1)]),(1,[(0,0,3),(1,5,1)]),(1,[(2,0,3),(1,1,2),(0,6,4)]),(1,[(1,0,4),(1,1,2),(0,5,6)]),(1,[(1,0,4),(1,1,2)]),(1,[(2,3,4)]),(1,[(1,1,2),(1,3,4)]),(1,[(0,3,4),(1,5,1)]),(1,[(3,2,4),(1,1,3),(1,0,3)]),(1,[(2,0,4),(3,2,4)]),(1,[(3,2,4),(1,3,4)]),(2,[(1,3,4),(2,5,2)]),(8,[(0,0,1)]),(0,[(1,2,3),(1,5,4)]),(0,[(2,1,3),(1,5,4)]),(1,[(0,0,3)]),(2,[(1,1,3),(1,2,4)]),(6,[(0,1,2)]),(1,[(0,0,1),(1,5,3),(0,4,6)]),(1,[(3,0,3),(1,1,2)]),(1,[(1,1,2),(1,1,3),(0,6,0)]),(1,[(1,1,2),(1,1,3),(1,0,3)]),(1,[(3,0,3),(1,1,2),(1,1,3)]),(1,[(2,0,4),(1,1,2),(1,0,3)]),(1,[(0,0,4),(1,1,2)]),(1,[(0,3,4)]),(1,[(3,0,3),(3,2,4)]),(1,[(3,2,4),(3,0,3),(1,6,4)]),(1,[(3,2,4),(1,0,3),(3,5,6)]),(1,[(3,2,4),(2,0,1),(1,6,3)]),(1,[(3,2,4),(1,0,4)]),(0,[(3,3,4),(0,5,1)]),(1,[(3,0,3),(3,1,4)]),(2,[(1,1,3),(2,2,4),(1,6,3)]),(2,[(2,2,4),(1,2,4),(0,6,0)]),(2,[(2,2,4),(1,2,4)]),(1,[(3,1,4),(1,5,0)]),(2,[(2,2,3),(1,5,4)]),(2,[(1,1,3),(2,5,2)]),(2,[(2,2,3),(1,2,4)]),(1,[(2,0,3),(2,5,4)]),(1,[(2,0,1),(2,5,4)]),(1,[(3,1,3)]),(1,[(1,0,3),(1,1,3),(0,6,0)]),(1,[(1,1,2),(0,0,3)]),(1,[(3,0,3),(1,1,2),(0,6,4)]),(1,[(1,1,3),(1,0,3),(1,1,2),(0,7,4)]),(1,[(2,0,4),(1,1,2),(1,0,3),(0,6,7)]),(1,[(2,0,4),(1,5,2)]),(1,[(1,1,2),(0,0,4),(1,6,1)]),(1,[(1,3,4),(2,5,2)]),(0,[(1,2,3),(1,5,4),(0,0,6)]),(1,[(0,3,4),(3,5,0)]),(1,[(0,3,4),(1,5,0)]),(1,[(3,2,4),(0,0,3)]),(1,[(3,0,3),(3,2,4),(1,1,3)]),(1,[(0,0,4),(3,2,4)]),(1,[(3,0,3),(3,1,4),(1,5,6)]),(1,[(3,1,4),(0,0,3)]),(1,[(0,0,4),(3,1,4)]),(2,[(1,2,3),(1,5,4)]),(1,[(3,0,3),(3,1,4),(1,6,3)]),(6,[(1,2,3),(2,4,1)]),(0,[(1,1,2),(2,3,4),(3,6,1)]),(0,[(0,1,3),(1,5,2)]),(2,[(2,2,4),(1,1,4),(2,6,2)]),(2,[(2,2,3),(1,2,4),(0,6,0)]),(2,[(1,1,3),(1,2,4),(0,6,0)]),(0,[(2,3,4),(1,1,2),(3,5,6)]),(1,[(2,0,3),(2,5,1)]),(1,[(3,1,3),(1,5,4)]),(1,[(1,1,2),(3,0,3),(1,6,4)]),(1,[(1,1,2),(1,0,3),(2,6,4)]),(1,[(1,1,2),(0,0,3),(1,6,4)]),(1,[(0,0,3),(1,1,2),(0,6,4)]),(1,[(2,0,3),(2,0,4),(1,1,2)]),(1,[(2,0,4),(1,1,2),(1,1,3),(1,0,3)]),(1,[(2,0,4),(1,1,2),(1,1,3)]),(1,[(1,0,4),(1,1,2),(0,6,4)]),(1,[(2,0,4),(0,0,4),(1,6,3)]),(1,[(2,3,4),(1,1,2),(3,5,6)]),(1,[(2,3,4),(1,1,2)]),(1,[(3,3,4),(1,1,2)]),(1,[(3,0,3),(1,3,4),(2,6,1)]),(1,[(3,0,3),(1,1,2),(1,3,4)]),(1,[(1,1,2),(1,3,4),(0,6,0)]),(6,[(2,1,2),(3,4,3)]),(0,[(2,1,3),(1,2,4),(1,1,2)]),(1,[(3,2,4),(2,3,4)]),(1,[(3,1,4),(3,0,3),(1,6,4)]),(1,[(3,1,4),(0,0,3),(1,5,6)]),(1,[(3,0,3),(3,1,4),(1,1,3)]),(2,[(1,2,4),(1,2,3)]),(2,[(1,1,3),(1,2,4),(1,2,3)]),(1,[(3,1,4),(1,0,4)]),(2,[(2,2,4),(1,3,4)]),(0,[(2,3,4),(3,5,1)]),(1,[(2,0,3),(1,1,4)]),(1,[(3,0,3),(1,1,4)]),(1,[(1,1,4),(2,5,0)]),(1,[(1,1,4),(0,5,3)]),(0,[(1,3,4),(1,1,2),(0,5,6)]),(1,[(1,1,4),(1,0,4)]),(0,[(1,2,3),(0,5,4)]),(0,[(1,3,4),(0,5,1),(1,6,2)]),(0,[(2,1,3),(1,3,4)]),(0,[(2,3,4),(1,1,2),(2,6,3)]),(0,[(1,1,2),(2,5,3)]),(0,[(2,3,4),(2,1,3),(1,1,2)]),(0,[(2,3,4),(2,1,3),(1,2,4),(1,1,2)]),(0,[(1,2,3),(2,5,4)]),(0,[(2,1,3),(1,1,2)]),(0,[(1,2,3),(1,1,2)]),(1,[(2,0,1),(3,5,4)]),(1,[(2,0,1),(0,5,4)]),(1,[(1,1,3),(0,5,0),(1,4,6)]),(1,[(1,0,3),(1,1,3),(0,6,0),(1,4,7)]),(1,[(1,0,3),(1,1,3),(2,6,4)]),(1,[(1,1,2),(3,0,3),(1,6,1)]),(1,[(3,0,3),(1,5,4),(1,1,2),(0,6,7)]),(1,[(1,0,3),(2,5,4),(1,1,2),(3,6,7)]),(1,[(1,1,2),(0,0,3),(1,6,1)]),(1,[(1,1,2),(0,0,3),(1,6,4),(0,5,7)]),(0,[(1,1,2),(2,5,4)]),(1,[(1,1,2),(0,5,4),(1,0,3),(3,6,7)]),(1,[(1,1,2),(0,5,4),(0,0,3),(1,7,4)]),(1,[(3,0,3),(1,1,3),(1,1,2),(0,7,4)]),(1,[(1,1,2),(0,5,4),(3,6,0)]),(1,[(1,1,2),(0,5,4),(1,6,0)]),(1,[(1,1,2),(0,5,4),(1,6,3)]),(1,[(2,0,4),(1,1,2),(0,6,4)]),(1,[(1,1,3),(2,0,4),(1,1,2),(3,6,7)]),(1,[(2,0,4),(3,0,4),(1,6,5)]),(1,[(0,0,4),(1,1,3)]),(0,[(2,1,3),(3,5,4),(3,6,0)]),(1,[(0,0,4),(1,5,3),(3,2,6)]),(1,[(1,1,2),(0,0,4),(1,6,3)]),(1,[(1,0,4),(0,0,4),(1,6,3)]),(1,[(1,1,2),(2,3,4),(1,6,1)]),(1,[(2,3,4),(1,5,1),(1,6,2)]),(1,[(1,1,2),(3,3,4),(3,6,0)]),(1,[(2,0,1),(1,3,4)]),(1,[(1,3,4),(1,5,1),(0,6,0)]),(1,[(1,3,4),(1,1,2),(0,6,4)]),(1,[(2,0,4),(1,3,4),(1,0,3)]),(1,[(2,0,4),(1,3,4)]),(0,[(2,1,3),(1,2,4)]),(2,[(2,2,3),(1,2,3)]),(0,[(1,2,4),(0,5,1)]),(2,[(1,1,3),(1,2,3),(2,5,2)]),(0,[(2,1,2),(2,1,3)]),(2,[(1,2,3),(1,2,4),(0,6,0)]),(2,[(1,1,3),(1,2,3),(1,2,4),(0,7,0)]),(1,[(3,1,4),(1,3,4)]),(1,[(3,1,4),(3,5,3)]),(1,[(1,1,3),(3,5,4)]),(1,[(3,0,3),(1,1,4),(3,5,6)]),(1,[(1,1,4),(0,0,3)]),(1,[(3,0,3),(1,1,4),(0,6,0)]),(1,[(3,0,3),(1,1,3),(1,6,4)]),(0,[(1,3,4),(1,1,2)]),(0,[(2,1,4),(1,5,2)]),(0,[(2,1,3),(3,5,4)]),(1,[(2,0,4),(1,1,4),(1,0,3)]),(1,[(1,0,4),(1,1,4),(0,6,0),(1,7,3)]),(1,[(1,0,4),(1,1,4),(0,6,0)]),(0,[(1,1,3),(0,5,0)]),(1,[(2,3,4),(1,1,4)]),(1,[(1,1,4),(1,3,4)]),(0,[(2,1,4),(1,5,3)]),(0,[(3,1,4),(1,5,3)]),(0,[(1,1,3),(2,5,4)]),(0,[(1,1,4),(2,5,3)]),(0,[(1,2,4),(2,5,3)]),(0,[(1,3,4)]),(0,[(1,3,4),(0,5,1)]),(0,[(1,3,4),(2,5,2)]),(0,[(2,3,4),(1,5,2)]),(0,[(2,3,4),(1,1,2)]),(0,[(2,3,4),(1,2,4),(1,1,2)]),(0,[(2,1,2),(2,3,4),(2,1,3)]),(0,[(2,3,4),(2,1,3),(1,2,4)]),(0,[(2,3,4),(2,1,3)]),(0,[(1,1,3)]),(0,[(1,2,3)]),(1,[(3,0,3),(3,5,4)]),(1,[(1,0,3),(0,5,4)]),(1,[(0,0,3),(3,5,4)]),(1,[(2,0,1),(1,5,3),(3,4,6)]),(1,[(3,0,3),(1,1,3),(2,6,4)]),(1,[(1,1,2),(1,1,3),(2,6,4)]),(1,[(1,1,2),(1,1,3),(0,6,4)]),(1,[(1,1,2),(0,5,4),(3,6,3)]),(0,[(3,2,4),(2,1,3),(1,5,6)]),(0,[(2,1,3),(1,2,4),(3,5,6)]),(1,[(2,0,4),(1,5,2),(1,0,3)]),(1,[(2,0,4),(1,5,2),(1,5,3)]),(1,[(2,0,4),(1,0,3),(3,5,6)]),(0,[(3,2,4),(2,1,3),(1,6,4)]),(1,[(3,0,4),(1,1,2)]),(1,[(0,0,4),(1,1,3),(3,5,6)]),(1,[(0,0,4),(1,1,2),(1,1,3)]),(1,[(0,0,4),(1,0,4)]),(1,[(2,0,4),(0,0,4)]),(0,[(0,1,3),(1,5,2),(0,4,6)]),(1,[(0,0,4),(3,5,3),(1,5,1)]),(1,[(0,0,4),(1,5,1),(1,5,3)]),(1,[(2,3,4),(1,1,2),(0,6,4)]),(1,[(3,3,4),(2,0,1)]),(1,[(0,3,4),(1,1,2)]),(1,[(0,3,4),(1,3,4),(3,5,6)]),(1,[(3,2,4),(1,1,3),(0,6,0)]),(1,[(3,2,4),(2,0,4),(1,0,3)]),(1,[(3,2,4),(2,0,4),(1,6,3)]),(1,[(3,0,4),(3,2,4)]),(1,[(3,2,4),(2,3,4),(1,6,1)]),(1,[(3,2,4),(1,3,4),(0,6,0)]),(1,[(3,2,4),(1,3,4),(1,0,3)]),(1,[(0,3,4),(3,2,4)]),(1,[(2,0,3),(3,2,4),(1,6,1)]),(1,[(3,0,3),(3,2,4),(1,6,1)]),(2,[(1,1,3),(2,5,2),(1,6,4)]),(2,[(1,1,3),(1,2,3),(2,5,2),(1,7,4)]),(0,[(2,1,3),(1,5,2)]),(0,[(2,1,3),(2,3,4),(1,6,5),(0,7,0)]),(0,[(2,1,3),(2,3,4),(1,6,5)]),(2,[(1,2,4),(2,5,3)]),(1,[(3,1,4),(2,3,4)]),(2,[(1,2,3),(1,5,4),(0,0,6)]),(0,[(3,2,4),(2,3,4),(2,1,3)]),(1,[(1,1,4),(3,0,3),(1,6,4)]),(1,[(1,1,4),(1,0,3),(2,6,4)]),(1,[(1,1,4),(0,0,3),(2,5,6)]),(1,[(1,1,4),(0,5,0),(3,6,3)]),(1,[(0,0,3),(1,1,4),(2,6,3)]),(1,[(1,1,4),(2,5,0),(2,5,2)]),(1,[(1,1,4),(2,5,2),(0,5,0)]),(1,[(1,1,4),(2,5,3),(2,5,2)]),(0,[(1,2,4),(1,1,2)]),(1,[(2,0,3),(2,0,4),(1,1,4)]),(1,[(2,0,4),(1,1,4),(2,6,0)]),(1,[(2,0,4),(1,1,4),(0,6,0),(1,7,3)]),(1,[(2,0,4),(1,1,4),(0,6,0)]),(1,[(2,0,4),(1,5,1),(1,1,4)]),(1,[(0,0,4),(1,1,4),(3,5,3)]),(1,[(0,0,4),(1,1,4),(1,5,3)]),(1,[(2,3,4),(1,1,4),(2,6,3)]),(1,[(3,2,4),(1,1,4),(0,6,0)]),(1,[(3,2,4),(1,1,4),(2,6,3)]),(0,[(0,1,3),(1,3,4)]),(0,[(1,1,2)]),(1,[(3,1,4),(1,1,4)]),(0,[(2,1,2),(2,3,4)]),(0,[(0,3,4),(1,2,4),(1,1,2)]),(0,[(2,3,4),(1,2,4)]),(0,[(0,3,4),(1,2,4)]),(0,[(1,2,3),(0,5,1)]),(6,[(3,1,2),(1,4,3)]),(0,[(2,3,4)]),(18,[]),(1,[(2,0,3),(0,5,4)]),(1,[(3,0,3),(1,5,4),(2,6,2)]),(1,[(1,0,3),(2,5,4),(1,6,2)]),(1,[(0,0,3),(1,5,4),(3,2,6)]),(1,[(1,0,1),(0,5,4)]),(1,[(3,1,3),(3,5,4)]),(1,[(1,1,2),(0,5,4),(3,0,3),(1,7,1)]),(1,[(1,1,2),(0,5,4),(0,0,3),(1,7,1)]),(1,[(3,0,4),(2,0,4)]),(0,[(3,2,4),(2,1,3)]),(1,[(1,1,2),(0,0,4),(1,1,3),(3,6,7)]),(1,[(1,1,2),(0,0,4),(3,6,3)]),(1,[(1,1,2),(0,5,4),(2,3,4),(1,7,1)]),(1,[(1,3,4),(3,0,3),(3,6,5)]),(1,[(1,3,4),(2,5,2),(0,5,0)]),(1,[(3,0,3),(1,3,4),(2,6,2)]),(1,[(0,0,4),(1,3,4)]),(1,[(3,3,4),(1,3,4)]),(1,[(0,3,4),(1,3,4)]),(1,[(1,1,2),(0,3,4),(3,6,0)]),(1,[(1,1,2),(0,3,4),(1,6,0)]),(1,[(1,3,4),(0,3,4),(1,6,0)]),(1,[(1,1,2),(0,3,4),(1,6,1)]),(1,[(3,2,4),(3,0,3),(3,6,4)]),(1,[(3,2,4),(1,0,3),(2,6,4)]),(1,[(3,2,4),(0,0,3),(1,6,4)]),(1,[(3,2,4),(2,0,1),(1,6,3),(3,5,7)]),(1,[(3,2,4),(1,0,3),(1,1,3),(0,7,0)]),(1,[(2,0,3),(3,2,4),(2,0,4)]),(1,[(1,0,4),(3,2,4),(3,6,5)]),(1,[(3,2,4),(0,0,4),(3,6,3)]),(0,[(3,2,3),(3,5,1)]),(1,[(3,2,4),(1,3,4),(3,6,0)]),(1,[(3,0,3),(3,2,4),(1,3,4)]),(1,[(3,2,4),(2,0,4),(1,3,4),(1,0,3)]),(1,[(3,2,4),(2,0,4),(1,3,4)]),(1,[(3,2,4),(0,0,4),(1,3,4)]),(1,[(3,2,4),(0,3,4),(3,6,0)]),(1,[(3,2,4),(0,3,4),(1,6,0)]),(1,[(0,0,3),(3,2,4),(1,6,1)]),(1,[(2,3,4),(3,2,4),(1,6,1)]),(0,[(1,2,4)]),(1,[(3,1,4),(0,0,4),(1,1,3)]),(0,[(3,1,4),(3,5,3)]),(0,[(2,1,4)]),(1,[(1,1,4),(1,0,3),(0,6,4)]),(6,[(1,1,3),(0,4,2)]),(1,[(3,0,3),(1,1,3),(1,6,4),(3,5,7)]),(1,[(1,1,4),(2,5,2),(0,5,0),(1,7,3)]),(0,[(2,1,2)]),(0,[(1,1,2),(0,5,4)]),(0,[(1,1,3),(0,5,4)]),(1,[(0,0,4),(1,1,4),(2,6,2)]),(1,[(0,3,4),(1,1,4)]),(0,[(3,3,4),(1,1,2)]),(0,[(3,1,3),(1,5,4)]),(1,[(3,2,4),(1,1,4),(0,6,0),(1,7,3)]),(0,[(0,1,3),(1,5,4)]),(0,[(3,1,3)]),(0,[(0,1,4),(1,5,3)]),(0,[(0,1,3)]),(0,[(3,2,3),(1,5,4)]),(0,[(1,2,3),(3,5,4)]),(0,[(3,2,4),(1,5,3)]),(0,[(3,2,3)]),(1,[(3,2,4),(0,0,4),(1,1,4)]),(0,[(3,3,4)]),(0,[(3,2,4),(2,3,4)]),(0,[]),(0,[(3,1,2),(0,3,4),(1,2,4)]),(0,[(0,3,4)]),(0,[(0,3,4),(3,5,1)]),(0,[(1,1,4)]),(0,[(0,3,4),(1,5,2)]),(0,[(3,1,2),(1,5,3),(0,6,4)]),(0,[(3,1,2),(1,5,3),(0,6,4),(3,7,0)]),(0,[(1,1,2),(2,5,3),(3,6,4),(3,7,0)]),(0,[(1,1,2),(2,5,3),(3,6,4)]),(0,[(0,1,2),(1,5,3),(0,4,6)]),(1,[(2,0,1),(0,5,4),(1,6,3)]),(0,[(0,1,4),(1,5,2),(0,3,6)]),(0,[(1,2,4),(1,1,2),(0,6,4)]),(0,[(1,2,4),(2,1,3),(3,6,4),(3,7,0)]),(0,[(0,1,4),(2,5,3),(1,6,2)]),(0,[(3,2,4),(3,5,1)]),(0,[(3,2,4),(0,1,3),(1,5,6)]),(0,[(2,1,3),(1,1,2),(0,6,4)]),(0,[(3,2,4),(0,1,3)]),(0,[(3,1,4),(3,5,0)]),(1,[(0,0,4),(1,5,3),(1,0,4),(0,6,7)]),(1,[(0,0,4),(3,5,1),(3,5,3)]),(1,[(3,3,4),(2,0,4)]),(1,[(3,3,4),(2,3,4)]),(0,[(3,2,3),(0,1,4)]),(0,[(3,2,4)]),(1,[(3,3,4),(3,2,4),(2,0,4)]),(1,[(3,2,4),(3,3,4),(3,6,0)]),(1,[(3,0,3),(1,5,4),(3,2,4),(1,7,1)]),(1,[(0,0,4),(3,2,4),(1,6,1)]),(1,[(0,3,4),(3,2,4),(1,6,1)]),(1,[(2,1,4),(0,3,4)]),(0,[(3,3,4),(1,5,2)]),(0,[(1,1,2),(1,2,3),(2,6,4)]),(1,[(3,1,4),(0,0,4),(1,1,3),(3,6,7)]),(1,[(1,1,4),(3,0,3),(3,6,4)]),(1,[(2,0,4),(1,1,4),(2,6,0),(2,6,2)]),(0,[(2,1,3),(3,5,4),(1,3,4)]),(1,[(3,0,4),(1,1,4)]),(0,[(3,3,4),(3,5,1)]),(1,[(2,0,4),(0,0,4),(1,1,4)]),(1,[(2,0,4),(1,1,4),(0,0,4),(1,7,3)]),(1,[(3,3,4),(1,1,4)]),(1,[(1,1,4),(0,3,4),(3,6,0)]),(1,[(1,1,4),(0,3,4),(1,6,0)]),(0,[(0,1,4)]),(0,[(3,1,4)]),(1,[(3,1,4),(1,1,4),(2,6,3)]),(1,[(3,1,4),(2,0,4),(1,1,4)]),(0,[(0,3,4),(3,1,2)]),(0,[(3,1,2),(0,3,4),(1,5,6)]),(0,[(0,3,4),(1,1,2)]),(0,[(0,3,4),(1,1,2),(3,5,6)]),(0,[(2,1,2),(0,3,4)]),(0,[(0,3,4),(0,1,2),(1,6,3)]),(0,[(0,3,4),(0,1,2)]),(0,[(0,3,4),(0,1,2),(1,5,6)]),(0,[(1,1,2),(0,3,4),(3,6,1)]),(0,[(3,1,2),(0,3,4),(1,6,2)]),(0,[(3,1,2),(0,3,4),(3,6,0)]),(0,[(1,1,2),(0,3,4),(3,6,0)]),(0,[(2,1,2),(0,3,4),(3,6,0)]),(0,[(0,3,4),(3,5,0),(0,1,2),(1,7,3)]),(0,[(0,1,2),(0,3,4),(3,6,0)]),(0,[(3,1,2),(1,2,4),(0,3,4),(3,7,0)]),(0,[(1,2,4),(1,1,2),(0,3,4),(3,7,0)]),(0,[(1,2,4),(0,3,4),(3,6,0)]),(0,[(0,3,4),(3,5,0)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,4,5,6,7,11,12,13,14,15,19,35,38,46,50,51,54,58,62],[0,1,2,8,9,10,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,39,40,41,42,43,44,45,47,48,49,52,53,55,56,57,59,60,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,16,32,64,128,2048,4096,8192,16384,32768,524288,34359738368,274877906944,70368744177664,1125899906842624,2251799813685248,18014398509481984,288230376151711744,4611686018427387904]
def stop_QM : List Nat := [1,2,4,256,512,1024,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,68719476736,137438953472,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,140737488355328,281474976710656,562949953421312,4503599627370496,9007199254740992,36028797018963968,72057594037927936,144115188075855872,576460752303423488,1152921504606846976,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 551 551 35184372088831 19 45 35184372088832 (ofL [35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,2,1,4,5,3,7,8,6,9,14,10,11,16,13,12],[43,20,27,15,18,35,17,21,36,19,50,28,33,62,23,111],[42,46,30,31,44,34,29,32,24,22,37,26,38,60,47,137],[152,40,171,49,551,80,25,51,61,77,560,53,57,58,552,561],[568,39,71,167,553,567,54,320,559,564,577,580,583,584,586,594],[598,52,72,84,109,168,557,558,576,581,582,648,703,772,1191,66],[86,87,104,133,554,555,566,569,570,572,573,574,579,585,587,593],[595,597,603,617,622,624,638,651,700,742,751,755,764,881,48,55],[65,67,119,250,562,565,575,589,590,592,608,610,621,625,635,652],[674,679,681,695,701,710,725,730,735,741,745,765,773,781,808,810],[813,827,853,45,68,78,563,571,588,591,596,604,609,611,618,619],[631,639,649,659,684,685,697,706,709,714,722,727,743,744,754,758],[760,767,769,774,777,800,801,816,821,836,845,847,879,880,1389,56],[59,63,69,74,113,136,153,218,556,578,599,602,605,606,612,614],[623,632,633,642,644,647,650,653,667,680,692,704,705,707,708,717],[721,723,734,738,739,740,752,757,762,789,797,805,807,815,825,837],[838,843,846,850,851,858,863,867,870,872,874]]
def stop_d_3 : List (List Nat) := [[Jn,KJ,Jc,Jg],[Jn,KJ,Ji,Jg],[Jb,KJ,Jc,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 3 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[JF,Jb,Kg,Ji,Jg],[Q9,Jh,Ja,Ji,Jg],[YG,Jh,Ja,Jc,Jd],[YN,Jb,KJ,Jc,Jg],[V3,Jb,Jr,Jc,JM],[0x00ff00bb00ff0000,Kq,Jr,Jc,Xw],[Va,Jb,Jr,Jc,JM],[Kp,Jb,KJ,Jc,Jg],[Jk,XT,Ja,Jf,Jg],[Jk,Jh,Ja,QA,Ji],[Jk,Qh,Ja,Ji,Jg],[Qs,Kq,Jc,Jf,Xw],[Kq,Jr,Jc,Jj,Xw],[0x444c444c000ccccc,Jb,Jc,Jd,Je],[XQ,Jb,Ji,Je,Jg],[Zb,Jb,JB,Jf,Jg],[KQ,Jb,KB,Jf,Jg],[KZ,Jb,Ja,Jc,JH],[XT,Jb,Ja,Jj,Jg],[Jh,Jb,Ja,KB,JH],[Jh,Jb,Ja,KB,0xfff5fff0fff00000],[Jh,Jb,Ja,JB,Ym],[Jh,Ja,Jc,JH,Ku],[Jh,Ja,Jc,QA,JI],[Qh,Ja,Jc,JI,Jg],[Qh,Ja,JI,Ji,Je],[Jn,Jb,Jr,Ji,Jg],[Jn,KJ,Jc,Jd,Je],[Jn,KJ,Jd,Ji,Je],[Jn,Jr,Jc,Jo,Jg],[Jn,Ja,Jc,KU,Jg],[Jn,Ja,Ji,KU,Jg],[JC,Jb,JU,Ja,Ji],[JC,Jb,Ja,KB,Jg],[JC,Jb,Ja,Kk,Jg],[JC,Ja,Jc,Ku,Jg],[Zq,Jb,Ja,JB,Jg],[J5,KJ,Jc,Jf,Jg],[Jb,ZE,Jc,Jf,Jg],[Jb,KJ,Jc,Jj,Jg],[Jb,KJ,Jj,Ji,Jg],[Jb,Kg,Jc,Jf,JM],[Jb,Kg,Jc,QA,Jd],[Jb,Jr,Jc,JH,Jo],[Jb,Jr,Jc,Jj,JM],[Jb,Ja,Jc,JH,KU],[Jb,Ja,JH,K6,Je],[Jb,Ja,QA,Ji,Ko]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 3) (nx := stop_x_3) (decHints stop_P 9 [0xf9d30f9d30f9d92f,2431848336]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 48 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[Jp,YO,Jb,Kn,Jc,Je],[Jp,Jk,QD,Ja,Jf,Je],[Jp,Jk,Jn,Ja,Ji,Je],[Jp,QD,Jb,Ja,Jj,Je],[Jp,JC,Jb,Ja,Ji,Je],[Jp,Jb,Kn,Jc,Jj,Je],[Jp,Jb,Kn,Jj,Ji,Je],[Jp,Jb,Ja,Jc,Jj,Kl],[Jp,Jb,Ja,Jj,Ji,Kl],[Jp,Jb,Ja,Jj,K6,Je],[Jp,Jb,Ja,Jj,Vy,Je],[Q6,JF,Jb,Ja,Ji,Je],[KL,JC,Jb,Ja,Jc,Jd],[JY,Jk,J2,Ja,Jf,Jg],[JY,J2,Jb,Ja,Jj,Jg],[JY,Jn,Jb,Ja,Ji,Jg],[JY,Jb,Kn,Jj,Jd,Je],[JY,Jb,Ja,JG,Jj,Jd],[JY,Jb,Ja,Jj,Jd,Kl],[Qo,Jb,Ja,Jj,QO,Je],[Yu,Jb,Ja,Jj,Ji,Je],[K8,Jl,Jb,Ja,Jc,Jg],[K8,Kp,Jb,Ja,Jc,JE],[K8,Jb,Ja,Jc,Jj,JE],[K8,Jb,Ja,Jj,JE,Ji],[K8,Jb,Ja,Jj,Ji,Je],[Ke,Jh,Jb,Ja,Jc,JH],[Xz,Jb,Jr,Jc,Jf,Jt],[Yy,Jb,Ja,Jc,Jj,Je],[Yz,JC,Jb,Ja,Ji,Je],[Jy,YF,Jn,Jb,Ja,Je],[Jy,Qp,Jn,Jb,Ja,Je],[Jy,Jh,Jb,Ja,JH,Jd],[Jy,QT,Jb,Ja,Jd,Je],[Jy,Jn,Jb,Jr,Jd,Je],[Jy,QV,Jb,Ja,Jd,Je],[XB,Jn,Ja,Jc,Jd,Je],[0x0000fff50000f0f0,Jb,Ja,Jc,Qz,Je],[Jq,JF,Jb,Kg,Jc,Jd],[Jq,Jk,KY,Jc,Jf,Jd],[Jq,Jk,Qh,Ja,Jc,Jd],[Jq,KY,Jh,Jc,Jf,Jd],[Jq,KY,Jb,Jc,Jf,Jd],[Jq,Jh,Jb,Ja,Jc,JH],[Jq,Jn,Jb,Jr,Jc,Jd],[VD,Jn,Jb,Ja,Jc,Je],[JF,Jk,Jh,Ja,Ji,Jg],[JF,Qr,Jb,Ja,Ji,Je],[JF,Kq,Kg,Jc,Jd,Je],[JF,Kq,Jr,Jc,Jd,Je],[JF,KY,Jh,Jc,Jd,Je],[JF,Jh,Kg,Jc,Jd,Je],[JF,Jh,Ja,Jc,JI,Jg],[JF,Jh,Ja,JI,Ji,Je],[JF,Jb,Kg,Jc,Jd,Jg],[JF,Jb,Kg,Jd,Ji,Je],[JF,Jb,ZG,Jc,Jd,Je],[JF,Jb,Ja,JN,Ji,Jg],[JF,Jb,Ja,Ji,QQ,Je],[JF,Jb,Ja,Ji,Je,Xy],[JF,Jb,Ja,Ji,Ko,Jg],[Q9,Jh,Ja,Jc,JH,Jd],[Q9,Jh,Ja,Jc,Jd,Jg],[Q9,JT,Ja,Jc,Jd,Je],[Q9,Jb,Ja,Ji,Je,Jg],[YG,Jb,Ja,Jc,Jd,Je],[Jl,Jk,Jh,Ja,Ji,Jg],[Jl,Qs,Kq,Jc,Jd,Je],[Jl,J7,Jh,Ja,Jc,Jg],[Jl,KY,Jh,Jc,Jd,Je],[Jl,Jh,Ja,Jc,JI,Jg],[Jl,Jb,Jr,Jc,Ji,Jg],[Jl,Jb,Ja,Jc,QP,Jg],[Jl,JU,Ja,Jc,Jo,Jg],[Jl,K3,Ja,Jc,Ji,Jg],[YN,Jb,KJ,Jc,Jd,Je],[V3,Jb,Jr,Jc,JG,Jd],[Va,Jh,Jb,Ja,Jc,JM],[Va,Jh,Ja,Jc,Jm,JM],[Va,Jb,Ja,Jc,JM,Jv],[Kp,Jk,Jh,Ja,Ji,Jg],[Kp,KZ,Jb,Ja,Jc,Jg],[Kp,Jb,Ja,Jc,KU,Jg],[Qq,Jn,Ja,Jc,Jm,Je],[Qq,Jb,Ja,J0,Jj,Je],[XI,Jb,Ja,Jc,Jf,JM],[Jk,KY,Jf,Jd,Ji,Je],[Jk,KZ,Ja,Jc,Jf,Jg],[Jk,KZ,Ja,Jf,Ji,Jg],[Jk,XV,Ja,Jf,Je,Jg],[Jk,QD,Ja,Jf,Je,Jg],[Jk,Jh,JU,Ja,Jf,Ji],[Jk,Jh,X3,Ja,Jc,Jf],[Jk,Jh,Ja,Jc,Jf,JM],[Jk,Jh,Ja,Jc,JH,Jd],[Jk,Jh,Ja,Jc,QA,Jd],[Jk,Jh,Ja,KB,Jf,Jg],[Jk,Jh,Ja,JB,Jf,Jg],[Jk,Jh,Ja,Jf,Kk,Jg],[Jk,Jh,Ja,Jf,Ji,V1],[Jk,Jh,Ja,Ki,Ji,Jg],[Jk,Jh,Ja,Jj,Ji,Jg],[Jk,QS,Ja,Jf,Ji,Je],[Jk,K9,Ja,Jf,Ji,Jg],[Jk,Qh,Ja,Jc,Jd,Jg],[Jk,Qh,Ja,Jd,Ji,Je],[Jk,QT,Ja,Jc,Jd,Je],[Jk,0x555f555f555f000a,Ja,Jc,Jd,Je],[Jk,Jn,Ja,Ji,Je,Jg],[Jk,QV,Ja,Jc,Jd,Je],[Jk,Xg,Ja,Jc,Jd,Je],[Jk,JC,Ja,Jd,Ji,Je],[Jk,0xaaa0aaa0fff5aaa0,Ja,Jc,Jd,Je],[Jk,J9,Ja,Jf,QO,Je],[Jk,KS,Ja,Jf,Ji,Jg],[Jk,Jb,Kg,Jf,Ji,Jg],[Jk,Jb,Jr,Jf,Ji,Jg],[Jk,Jb,Ja,QA,Ji,Je],[Jk,JU,Ja,Jf,Ji,Je],[Jk,JU,Ja,Jf,Ji,Jg],[Jk,K3,Ja,Jf,Ji,Jg],[VG,Jh,Ja,Jf,Ji,Jg],[Qr,Jb,Ja,Jj,Ji,Je],[XL,Jh,Ja,Jc,Jf,Jg],[Qs,Kq,X6,Jc,Jf,Jd],[Qs,Kq,Jc,Z3,Jd,Je],[Qs,Kq,Yb,Jf,Jd,Je],[Qs,Jb,ZB,Jc,Jd,Je],[Ju,Jh,Jb,Ja,Jc,JH],[VI,Jh,Ja,Jc,Jf,Jg],[J7,Jb,Jr,Jc,Jf,Jg],[0x0f0f0a0a5f5faaaa,Jb,Ja,Jc,Jf,Km],[Kq,Jn,Jr,Jc,Jd,Je],[Kq,Zx,Jr,Jc,Jd,Je],[Kq,X6,Jr,Jc,Jj,Jd],[Kq,Jr,Jc,Jf,Xw],[Kq,Jr,Jc,0xfff0fff000000000,Jj,Jd],[Kq,Jr,Jc,0xfff4fff4fff0fff0,Jd,Je],[0x444c444c00080008,Jb,Jr,Jc,Jd,Je],[XQ,Jb,Jc,JH,Jd,Je],[XQ,Jb,Jc,Jd,Je,Jg],[0x444ccccc000ccccc,JC,Jb,Jc,Jd,Je],[KY,Jh,Jc,Ki,Jd,Je],[KY,Jh,Jf,Jd,Ji,Je],[KY,Jb,Jf,Jd,Ji,Je],[Zb,Jb,JB,Jf,Jd,Je],[KQ,KR,Jb,Jc,Jf,Jg],[KQ,Jh,Jb,Jc,Jf,Jt],[KQ,Jh,Jb,Jf,Ji,Jg],[KQ,Kx,Jb,Jc,Jf,Jd],[KQ,Kz,Jb,Jf,Ji,Je],[KQ,Jb,KB,Jf,Jd,Je],[KQ,Jb,Vr,Jf,Jd,Je],[J8,Jh,Jb,Jf,Ji,Jg],[J8,Jb,JB,Jf,Je,Jg],[KR,Jh,Jb,Ja,Jc,JH],[KR,JC,Jb,Ja,Jc,Jg],[JQ,Jh,Jb,Ja,Jc,JH],[KZ,Jb,Ja,Jc,Jj,Jg],[KZ,Jb,Ja,Jj,Ji,Jg],[XT,Jb,Ja,Jc,Jf,Jg],[J2,Jb,Ja,Jc,JH,Je],[XV,Jb,Ja,Jj,Je,Jg],[QD,Jb,Ja,Jj,Je,Jg],[Jh,Zh,Ja,Jc,Jf,Jg],[Jh,Jn,Jb,Ja,Ji,Jg],[Jh,Jn,Jr,Jc,Jd,Je],[Jh,Zp,Jb,Ja,Jc,Jd],[Jh,JC,Jb,Ja,Ji,Jg],[Jh,JC,Jr,Jc,Jd,Je],[Jh,Jb,JU,Ja,Jj,Ji],[Jh,Jb,X3,Ja,Jc,Jj],[Jh,Jb,QG,Jc,Jf,Jt],[Jh,Jb,Ja,Jc,JH,JO],[Jh,Jb,Ja,Jc,JH,Jo],[Jh,Jb,Ja,Jc,JH,Ji],[Jh,Jb,Ja,Jc,Jj,JM],[Jh,Jb,Ja,KB,Jj,Jg],[Jh,Jb,Ja,KB,Yl,Jg],[Jh,Jb,Ja,JB,Jj,Jg],[Jh,Jb,Ja,JB,Ql,Jg],[Jh,Jb,Ja,JH,Jd,Ji],[Jh,Jb,Ja,JH,Ji,Jg],[Jh,Jb,Ja,Jj,Kk,Jg],[Jh,Jr,Jc,Jf,Jt],[Jh,QX,Jc,Vv,Jd,Je],[Jh,Ja,Jc,Jm,JH,Jd],[Jh,Ja,Jc,Jm,Jj,JM],[Jh,Ja,Jc,Jf,Qm,Jg],[Jh,Ja,Jc,JH,Jae,Jd],[Jh,Ja,Jc,Jj,Ku,Jg],[Jh,Ja,Jm,Jj,Ji,Jg],[Kx,JC,Ja,Jc,Jd,Je],[QS,Jb,Ja,Jj,Ji,Je],[K9,Jb,Ja,Jj,Ji,Jg],[VK,Qu,Jb,Ja,Jc,Jg],[Qu,Jn,Jb,Ja,Ji,Jg],[Qh,Jb,Jr,Jc,Jd,Je],[Qh,Ja,Jc,Jd,JI,Je],[0x555f555f050f0000,Jb,Ja,Jc,Jd,Je],[QT,Jb,Ja,Jd,Ji,Je],[QT,Jb,Ja,Ji,Je,Jg],[QT,Ja,Jc,Jm,Jd,Je],[KE,Jb,JU,Ja,Jf,Ji],[KE,Jb,Ja,KB,Jf,Jg],[Zi,Jb,Ja,JB,Jf,Jg],[Zo,JC,Jb,Ja,Ji,Je],[X1,Jb,Ja,Ji,Je,Jg],[Jn,Jb,Jr,Jc,Jd,Jg],[Jn,Jb,Jr,Jd,Ji,Je],[Jn,Jb,Vi,Jc,Jd,Je],[Jn,Jb,Ja,Jc,JE,Jg],[Jn,Jb,Ja,Jc,JM,Je],[Jn,Jb,Ja,JB,Je,Jg],[Jn,Jb,Ja,JV,Ji,Je],[Jn,Jb,Ja,Jan,Ji,Je],[Jn,Jb,Ja,JE,Ji,Jg],[Jn,Jb,Ja,QO,Ji,Je],[Jn,Jb,Ja,Kk,Je,Jg],[Jn,Jb,Ja,Ji,Q3,Jg],[Jn,Jb,Ja,Ji,Jv,Jg],[Jn,Jr,Jc,Jm,Jd,Je],[Jn,Jr,Jc,Jd,Jo,Je],[Jn,Ja,Jc,Jm,JM,Je],[Jn,Ja,Jc,Jd,Qm,Je],[Jn,Ja,Jc,Jd,KU,Je],[Jn,Ja,Jc,Ku,Je,Jg],[Jn,Ja,Jc,Jo,Jv,Jg],[Jn,Ja,Jd,Ji,KU,Je],[QV,Jb,Ja,Jd,Ji,Je],[QV,Jb,Ja,Ji,Je,Jg],[QV,Ja,Jc,Jm,Jd,Je],[Zp,Jb,Ja,Jc,Jd,Je],[Xg,Ja,Jc,Jm,Jd,Je],[JC,Kz,Jb,Ja,Ji,Je],[JC,Jb,JU,Ja,Jc,Jd],[JC,Jb,Jr,Jc,Jd,Je],[JC,Jb,0xcccccccc888c888c,Jc,Jd,Je],[JC,Jb,Ja,Jc,JO,Jg],[JC,Jb,Ja,Jc,Jd,Jaq],[JC,Jb,Ja,Jc,Jd,JR],[JC,Jb,Ja,Qa,Jd,Je],[JC,Jb,Ja,KB,Jd,Je],[JC,Jb,Ja,JB,Jd,Je],[JC,Jb,Ja,Vr,Jd,Je],[JC,Jb,Ja,Jd,Kk,Je],[JC,Jb,Ja,JV,Ji,Je],[JC,Jb,Ja,Ji,Je,Jg],[JC,0xaaaaaaaafffaaaaa,Ja,Jc,Jd,Je],[JC,Ja,Jc,Jd,Ku,Je],[JC,Ja,JD,Jm,Jd,Je],[JC,Ja,Jm,Jd,Ji,Je],[JC,Ja,Jm,Jd,Je,JW],[Zq,Jb,Ja,JB,Jd,Je],[Zr,Jb,Ja,Jc,Jj,Je],[J9,Jb,Ja,Jj,QO,Je],[J9,KJ,Jc,Jf,Jd,Je],[KS,Jb,Ja,Jj,Ji,Jg],[J5,Ja,Jc,Jf,KU,Jg],[Jb,JU,Ja,Jc,Jf,JS],[Jb,JU,Ja,Jc,Jf,JM],[Jb,JU,Ja,Jc,JH,Jd],[Jb,JU,Ja,Jj,Ji,Je],[Jb,JU,Ja,Jj,Ji,Jg],[Jb,K3,Ja,Jj,Ji,Jg],[Jb,0xaaaaafafffff0000,Ja,Jc,Jf,Jg],[Jb,Zx,Jr,Jc,Jd,Je],[Jb,0xccc4ccc408000800,Kg,Jc,Jd,Je],[Jb,ZE,Jc,Jf,Jd,Je],[Jb,KJ,Jc,Jf,Ji,Jg],[Jb,KJ,Jc,Jf,Jg],[Jb,KJ,Jc,Jj,Jd,Je],[Jb,KJ,Jj,Jd,Ji,Je],[Jb,Kg,Jc,JG,Jf,Jd],[Jb,Kg,Jc,Jf,JI,Jg],[Jb,Kg,Jc,Jac,Jd,Je],[Jb,Jr,Vj,Jc,Jf,Jt],[Jb,Jr,Jc,JG,Jj,Jd],[Jb,Jr,Jc,0xfcf4fcf4f8f0f8f0,Jd,Je],[Jb,Jr,Jc,Jf,JI,Jg],[Jb,Jr,Jc,Jf,JM],[Jb,Jr,Jc,KH,Jd,Je],[Jb,Jr,Jc,JH,Jd],[Jb,Jr,Jc,Jj,Jo,Jg],[Jb,Jr,Jc,Jad,Jd,Je],[Jb,Jr,Jj,Ji,Jg],[Jb,Ja,Jc,K1,Jj,Jg],[Jb,Ja,Jc,K1,Ql,Jg],[Jb,Ja,Jc,JB,JH,Je],[Jb,Ja,Jc,JB,Ym,Je],[Jb,Ja,Jc,JN,JH,Jd],[Jb,Ja,Jc,JN,QA,Jd],[Jb,Ja,Jc,Jf,Jaw,Jg],[Jb,Ja,Jc,Jf,Jax,JM],[Jb,Ja,Jc,Jf,Jax,Jg],[Jb,Ja,Jc,Jf,JM,Ko],[Jb,Ja,Jc,Jf,JM,Km],[Jb,Ja,Jc,Qz,JI,Je],[Jb,Ja,Jc,Xs,JO,Je],[Jb,Ja,Jc,Xs,JR,Je],[Jb,Ja,Jc,KH,Xv,Je],[Jb,Ja,Jc,K4,Jd,JR],[Jb,Ja,Jc,JH,JR,Je],[Jb,Ja,Jc,JH,Ku,Je],[Jb,Ja,Jc,JH,Jo,Jv],[Jb,Ja,Jc,JH,JE],[Jb,Ja,Jc,Jj,Xx,Je],[Jb,Ja,Jc,Jj,KU,Jg],[Jb,Ja,Jc,Jj,JM,Jv],[Jb,Ja,Jc,QA,Jd,Ko],[Jb,Ja,Jc,QA,JI,Je],[Jb,Ja,Jc,0xfff5fff5fff50a00,Jd,Je],[Jb,Ja,K1,JB,Jj,Jg],[Jb,Ja,K1,JB,Ql,Jg],[Jb,Ja,KB,Jj,JV,Je],[Jb,Ja,KB,Yl,JV,Je],[Jb,Ja,JB,Jj,JV,Je],[Jb,Ja,JB,Ym,Je],[Jb,Ja,JB,Ql,JV,Je],[Jb,Ja,JN,Jj,Ji,Jg],[Jb,Ja,Q0,Jf,Ji,Jg],[Jb,Ja,Xo,Jj,Ji,Je],[Jb,Ja,J0,JH,Jd,Je],[Jb,Ja,J0,Jj,JM,Je],[Jb,Ja,VV,JH,Jd,Je],[Jb,Ja,KH,Jd,K6,Je],[Jb,Ja,JH,Kk,Je],[Jb,Ja,Jj,Jd,Jav,Je],[Jb,Ja,Jj,JV,Kk,Je],[Jb,Ja,Jj,JE,Kk,Jg],[Jb,Ja,Jj,QP,Ji,Jg],[Jb,Ja,Jj,Ji,Xx,Je],[Jb,Ja,Jj,Ji,KU,Jg],[Jb,Ja,Jj,K6,Je,Jg],[Jb,Ja,Jj,JM,Je,JW],[Jb,Ja,0xfff5faf0fff5f0f0,Jt,Je],[Jb,Ja,VX,Jd,J6,Je],[Jb,Ja,VX,Ji,Je,Jg],[JU,Ja,Jc,Jm,Jf,JM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 48) (nx := stop_x_4) (decHints stop_P 188 [0x3fb4ffd40f013f9f,0x9d51f9d9d43fd1f0,0x1231df190f30f30f,0x1fb1fa2f92f871df,0xd1f40fb4ffd03f7c,0x51f80231df09d40f,0x6f94f1871dfd0ffd,0xf8bd9fb6f94f010b,0xff2fa0fa0fb2f7a4,0x2fd0f50f21f31fd2,0xf11f11f7f0df50fc,0xf21fd2f21f50f2f2,0xb123f30fe2f33fc6,0xd1ff2f31f90f8b08,0xfa4f3db2fa0f0b4f,0x0ff1fe1ff0ff0f01,0xf490dfe1fe9f01ff,0xf11f0e0ff1f13f01,0x3f31f23f21f23f31,0x4f8b871dfc2fd6f3,0x2fd6f1e01dfe6f1c,0x13fd4fe9fc1fd4f9,0xf1e31df53fe4fe6f,0x1f0741f0b1f53fa2,0x1df0231dff0f41f0,0x63f2e4fc4f82f023,0x82f50ff6f341ff2f,0x3ff6fd4fe1f082f0,0x082f003f151f43f5,0x82f382f08082fe2f,0x000012063fe6ff1f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 339 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[Ys,KC,Jb,Ja,Jc,Jd,Je],[1431328080,JC,Jb,Ja,Jc,Jd,Je],[1515870810,VL,Jb,Ja,Jf,Jd,Je],[Ka,KQ,Jh,Jb,Jc,Jf,Jd],[Ka,Jh,JC,Ja,Jc,Jd,Je],[3435972808,Jb,Kn,Jc,Jf,Jd,Je],[Qd,Jh,Jb,Ja,Jc,Jf,Jt],[KF,Jl,Jh,Ja,Jc,Jd],[KF,KC,Jh,Ja,Jc,Jd],[KF,Jk,Jh,Ja,Jc,Jf,Jd],[KF,Jh,Jb,Ja,Jc,Jj,Jd],[KF,Jh,Ja,Jc,Jm,Jj,Jd],[KF,Jn,Jb,Ja,Jc,Jd,Je],[KF,Jn,Ja,Jc,Jm,Jd,Je],[4293962400,Jb,Ja,Jc,KH,Jd,Je],[Jp,Qo,Jb,Ja,Jj,Ji,Je],[Jp,KN,Jb,Ja,Jj,Ji,Je],[Jp,Ke,Jb,Ja,Jc,Jj,Je],[Jp,QB,Jb,Ja,Jc,Jf,Je],[Jp,Jq,Jn,Jb,Ja,Jc,Je],[Jp,JF,Jk,Jb,Ja,Ji,Je],[Jp,JF,Jb,Ja,Jc,JI,Je],[Jp,YI,J7,Jb,Ja,Jc,Je],[Jp,Jl,Jk,Jb,Ja,Ji,Je],[Jp,Jl,J7,Jb,Ja,Jc,Je],[Jp,Jl,Jb,Ja,Jc,JI,Je],[Jp,Jl,Jb,Ja,Jc,Jt,Je],[Jp,V4,Jb,Ja,Jc,JI,Je],[Jp,VE,Jb,Ja,Jc,Jt,Je],[Jp,KO,J7,Jb,Ja,Jc,Je],[Jp,Jk,J2,Ja,Jc,Jf,Je],[Jp,Jk,J2,Ja,Jf,Ji,Je],[Jp,Jk,Jh,Ja,Jf,Ji,Je],[Jp,Jk,Jn,Ja,Jc,Jd,Je],[Jp,Jk,J9,Ja,Jf,Ji,Je],[Jp,Jk,Js,Ja,Jf,Ji,Je],[Jp,Jk,Jb,Ja,Jj,Ji,Je],[Jp,XO,Jb,Ja,Jc,Jf,Je],[Jp,J7,Jb,Ja,Jc,Jj,Je],[Jp,J8,Jb,Jc,Jf,Jo,Je],[Jp,J8,Jb,Jf,Ji,Je],[Jp,J2,Jb,Ja,Jc,Jj,Je],[Jp,J2,Jb,Ja,Jj,Ji,Je],[Jp,QD,Jb,Ja,Jc,Jf,Je],[Jp,Jh,Jb,Ja,Jj,Ji,Je],[Jp,Jn,Jb,Ja,Jc,Vx,Je],[Jp,Jn,Jb,Ja,Jc,Jo,Je],[Jp,Jn,Jb,Ja,Jc,Ji,Je],[Jp,Jn,Jb,Ja,Ji,Je],[Jp,Jn,Ja,Jc,Jm,Jd,Je],[Jp,JC,Jb,Ja,Jc,Jd,Je],[Jp,J9,Jb,Ja,Jj,Ji,Je],[Jp,Js,Jb,Ja,Jc,Jf,JS],[Jp,Js,Jb,Ja,Jj,Ji,Je],[Jp,Jb,Kn,Jc,Jf,Ji,Je],[Jp,Jb,Kn,Jc,Jf,Je],[Jp,Jb,Ja,Jc,VT,Jf,Je],[Jp,Jb,Ja,Jc,JG,Jf,Ji],[Jp,Jb,Ja,Jc,JG,Jf,JM],[Jp,Jb,Ja,Jc,JG,Jj,Jd],[Jp,Jb,Ja,Jc,Jf,Vw,Je],[Jp,Jb,Ja,Jc,Jf,Ji,Kl],[Jp,Jb,Ja,Jc,Jf,Kl],[Jp,Jb,Ja,Jc,Jf,K6,Je],[Jp,Jb,Ja,Jc,Jf,JM],[Jp,Jb,Ja,Jc,Jf,JM,Je],[Jp,Jb,Ja,Jc,Jf,Vy,Je],[Jp,Jb,Ja,Jc,KH,Jo,Je],[Jp,Jb,Ja,Jc,Jj,JI,Je],[Jp,Jb,Ja,Jc,Jj,JR,Je],[Jp,Jb,Ja,Jc,Jj,Jt,Je],[Jp,Jb,Ja,Jc,Jj,Kd,Je],[Jp,Jb,Ja,JD,Jf,Ji,Je],[Jp,Jb,Ja,J0,Jj,Jd,Je],[Jp,Jb,Ja,Jm,Jj,Ji,Je],[Jp,Jb,Ja,Jj,JE,Ji,Je],[Jp,Jb,Ja,Jj,Ji,Kd,Je],[Q6,JF,Jb,Ja,Jc,Jd,Je],[Q6,V4,Jb,Ja,Jc,Jd,Je],[Q6,Jk,Jb,Ja,Jf,Ji,Je],[Q6,Jb,Ja,Jc,JN,Jf,Jd],[4294945440,Jn,Jb,Ja,Jc,Jd,Je],[KL,Jh,Jb,Ja,Jc,Jj,Jd],[KL,Jn,Jb,Ja,Jc,Jd,Je],[KL,Jb,Ja,Jc,Jf,JS],[KL,Jb,Ja,Jc,KH,Jd,Je],[JY,Jl,Jb,Ja,Jc,Ji,Jg],[JY,Jk,J2,Ja,Jf,Jd,Je],[JY,Jk,Jb,Ja,Jf,Ji,Jg],[JY,J8,Jb,Jf,Jd,Ji,Je],[JY,J2,Jb,Ja,Jc,Jf,Jg],[JY,J2,Jb,Ja,Jj,Jd,Je],[JY,K9,Jb,Ja,Jc,Jf,Jd],[JY,Jn,Jb,Ja,Jc,Jd,Je],[JY,Jn,Jb,Ja,Jd,Ji,Je],[JY,Jb,Kn,Jc,Jf,Jd,Je],[JY,Jb,Ja,Jc,JG,Jf,Jd],[JY,Jb,Ja,Jc,Jf,Jd,Kl],[JY,Jb,Ja,Jc,Jf,JI,Je],[JY,Jb,Ja,Jc,Jf,Jt],[JY,Jb,Ja,Jm,Jj,Jd,Je],[JY,Jb,Ja,Jj,Jd,Kd,Je],[JY,Jb,Ja,Jj,Ji,Jg],[K7,Jl,Jb,Ja,Jc,Jd],[K7,KC,Jb,Ja,Jc,Jd],[K7,KO,Jb,Ja,Jc,Jd],[K7,V5,Jb,Ja,Jc,Jd],[K7,Jb,Kn,Jc,Jf,Jd],[K7,Jb,Ja,Jc,Jj,Jd],[K7,Jb,Ja,Jj,Jd,Ji],[Qo,Jb,Ja,Jc,Jf,QO,Je],[Yu,Jb,Ja,Jc,Jf,Ji,Je],[K8,Jb,Ja,Jc,Jf,Jd,JE],[K8,Jb,Ja,Jc,Jf,JE],[K8,Jb,Ja,Jc,Jf,JE,Ji],[K8,Jb,Ja,Jc,Jf,JE,Jg],[K8,Jb,Ja,Jc,Jf,Ji,Je],[K8,Jb,Ja,Jc,Jf,Je],[K8,Jb,Ja,Jc,Jf,Jg],[Yv,Jb,Ja,Jc,Jf,Jd],[Yv,Jb,Ja,Jc,Jf,Jd,JE],[VA,Jh,Jb,Ja,Jc,Jf,Jt],[VA,Jb,Ja,Jc,Jf,Jt,Jv],[VA,Jb,Ja,Jj,Jt,Je],[Yx,Jb,Ja,Jj,Jd,JR,Je],[Ke,Kp,Jh,Jb,Ja,Jc,Jg],[Ke,Jk,Jh,Ja,Jc,Jf,Jg],[Ke,Jh,Jb,Ja,Jc,Jj,Jg],[Ke,Jn,Jb,Ja,Jc,Jd,Je],[Ke,JC,Jb,Ja,Jc,Jd,Je],[Ke,Kz,Jb,Ja,Jc,Jj,Je],[Ke,Jb,JU,Ja,Jc,Jf,Jg],[Xz,Kx,Jb,Ja,Jc,Jf,Jd],[Xz,Jb,Ja,Jc,Jf,Jt,Jv],[Yy,Jb,Ja,Jc,Jf,Je],[0x00005555ffffaaaa,Jb,Ja,Jc,Jf,Jd],[0x0000555f00000000,Jn,Jb,Ja,Jc,Jd,Je],[0x00005a5a00005a5a,VL,Jb,Ja,Jf,Jd,Je],[Yz,JC,Jb,Ja,Jc,Jd,Je],[0x0000aaaaffff0000,Jb,Ja,Jc,Jf,Jt,Je],[Jy,Jq,Jk,Jh,Ja,Jf,Jd],[Jy,Jq,Jh,Jb,Ja,Jj,Jd],[Jy,Jq,Jn,Jb,Ja,Jd,Je],[Jy,XC,Jk,Jb,Ja,Jf,Je],[Jy,Qp,Jk,Jb,Ja,Jf,Je],[Jy,Qp,Jb,Ja,Jj,Je],[Jy,Jk,Jh,Ja,Jf,Jd,Jg],[Jy,Jk,JT,Ja,Jf,Jd,Je],[Jy,Jk,Jb,Kg,Jf,Jd,Je],[Jy,Jk,Jb,Jr,Jf,Jd,Je],[Jy,Jh,Jn,Jb,Ja,Jd,Je],[Jy,Jh,JC,Jb,Ja,Jd,Je],[Jy,Jh,Jb,Ja,Jc,Jf,Jt],[Jy,Jh,Jb,Ja,Jj,Jd,Jg],[Jy,JT,Jb,Ja,Jj,Jd,Je],[Jy,Kx,Jb,Ja,Jc,Jf,Jd],[Jy,Qu,Jn,Jb,Ja,Jd,Je],[Jy,Jn,Jb,Ja,Jd,Vx,Je],[Jy,Jn,Jb,Ja,Jd,Jo,Je],[Jy,Jn,Jb,Ja,Jd,Je,Q3],[Jy,Jn,Jb,Ja,Jd,Je,Jv],[Jy,Jn,Jb,Ja,Jd,Je,Jg],[Jy,JC,Jb,Ja,Jd,Je],[Jy,Jb,Jr,Jj,Jd,Je],[Jy,Jb,Ja,Jc,Jf,Jt,Jv],[Jy,Jb,Ja,KW,Jf,Jd,Je],[Jy,Jb,Ja,Vk,Jf,Jd,Je],[Jy,Jb,Ja,KH,Jd,Je],[Jy,Jb,Ja,K4,Jd,Je],[Jy,Jb,Ja,JH,Jd,Je],[Jy,Jb,Ja,Jj,Jd,K5,Je],[Jy,Jb,Ja,Jj,Jd,JR,Je],[Jy,Jb,Ja,Jj,Jt,Je],[YE,Jl,Jb,Ja,Jc,Jd,Je],[XA,JF,Jb,Ja,Jc,Jd,Je],[QB,Jl,Jb,Ja,Jc,Jd,Je],[QB,Jh,Jb,Ja,Jc,Jf,Jg],[QB,Kz,Jb,Ja,Jc,Jf,Je],[QB,Jb,Ja,Jc,Ki,Jd,Je],[QB,Jb,Ja,Jc,Vv,Jd,Je],[Q7,Jl,Jb,Ja,Jc,Jd,Je],[Q7,Kv,Jb,Ja,Jc,Jf,Je],[Q7,Jb,Ja,J0,Jj,Jd,Je],[Q7,Jb,Ja,Jj,Jd,Je],[J4,Jl,Js,Ja,Jc,Jd,Je],[J4,KC,Js,Ja,Jc,Jd,Je],[J4,JQ,Jb,Ja,Jc,Jj,Je],[J4,Jn,Jb,Ja,Jc,Jd,Je],[J4,Jn,Ja,Jc,Jm,Jd,Je],[J4,Jb,Kn,Jc,Jf,Je],[J4,Jb,Ja,Jc,Jf,Kl],[J4,Jb,Ja,Jc,Jj,JO,Je],[J4,Jb,Ja,JB,Jf,Je],[J4,Jb,Ja,Jj,Jd,Je,JW],[J4,Jb,Ja,Jj,Ji,Je],[XB,Jb,Ja,Jc,Jj,Jd,Je],[0x0000fff00000aaa0,Jb,Ja,Jc,K4,Jd,Je],[Jq,JF,Jk,Jh,Ja,Jc,Jd],[Jq,JF,Jb,Ja,Jc,JN,Jd],[Jq,JF,Jb,Ja,Jc,Jd,Ko],[Jq,Jl,Jk,Jh,Ja,Jc,Jd],[Jq,Jl,Jb,Jr,Jc,Jd],[Jq,Jk,Jh,Kz,Ja,Jc,Jf],[Jq,Jk,Jh,Ja,Jc,Jf,JV],[Jq,Jk,Jh,Ja,Jc,Jf,Jg],[Jq,Jk,Jh,Ja,Jc,Ki,Jd],[Jq,Jk,Jh,Ja,Jc,Jj,Jd],[Jq,Jk,Jh,Ja,Jf,Jd,Ji],[Jq,Jk,K0,Ja,Jc,Jf,Jd],[Jq,Jk,Jn,Ja,Jc,Jd,Je],[Jq,Jk,Jb,Kg,Jc,Jf,Jd],[Jq,Jk,Jb,Jr,Jc,Jf,Jd],[Jq,KQ,Jh,Jb,Jc,Jf,Jd],[Jq,J8,Jh,Jb,Jc,Jf,Jd],[Jq,J8,Jb,Jc,Jf,Jd,Jv],[Jq,Jh,K0,Ja,Jc,Jf,Jd],[Jq,Jh,Jn,Jb,Ja,Jc,Jd],[Jq,Jh,JC,Jb,Ja,Jc,Jd],[Jq,Jh,Kz,Jb,Ja,Jc,Jj],[Jq,Jh,QE,Ja,Jc,Jf,Jd],[Jq,Jh,Jb,Ja,Jc,Jj,JV],[Jq,Jh,Jb,Ja,Jc,Jj,Jg],[Jq,Jh,Jb,Ja,Jj,Jd,Ji],[Jq,Jh,Ja,Jc,Jm,Jj,Jd],[Jq,Xd,Jb,Ja,Jc,Jf,Jd],[Jq,Qu,Jn,Jb,Ja,Jc,Jd],[Jq,K0,Jb,Ja,Jc,Jf,Jd],[Jq,JX,Jb,Jr,Jc,Jf,Jd],[Jq,Jn,Jb,Ja,Jc,Jd,Q3],[Jq,Jn,Jb,Ja,Jc,Jd,Jv],[Jq,Jn,Jb,Ja,Jc,Je,Jg],[Jq,Jn,Jb,Ja,Jd,Ji,Je],[Jq,Jn,Ja,Jc,Jm,Jd,Je],[Jq,JC,Jb,Ja,Jc,Jd,Je],[Jq,KS,Jb,Ja,Jc,Jf,Jd],[Jq,Jb,Jr,Jc,Jj,Jd],[Jq,Jb,Ja,Jc,JN,Jj,Jd],[Jq,Jb,Ja,Jc,Q0,Jf,Jd],[Jq,Jb,Ja,Jc,JH,Je],[Jq,Jb,Ja,J0,Jj,Jd,Je],[XC,JF,Jb,Ja,Jc,Jd,Je],[YF,Jn,Jb,Ja,Jc,Jd,Je],[Qp,Jn,Jb,Ja,Jc,Jd,Je],[Qe,Jn,Jb,Ja,Jc,Jd,Je],[Qe,Jb,Ja,Jc,JN,Jf,Jd],[Qe,Jb,Ja,Jm,Jj,Jd,Je],[Qe,Jb,Ja,Jj,Ji,Je],[VC,Jl,Jb,Ja,Jc,Je],[VC,KC,Jb,Ja,Jc,Je],[VC,Jb,Ja,Jc,Jj,Je],[VD,Jl,Jb,Ja,Jc,Je],[VD,Jk,Jb,Ja,Jc,Jf,Je],[VD,Jb,Ja,Jc,Jj,Je],[JF,Jk,Jh,Ja,Jc,Jd,Jg],[JF,Jk,Jh,Ja,Jd,Ji,Je],[JF,Jk,JT,Ja,Jc,Jd,Je],[JF,Jk,Jb,Ja,Ji,Je,Jg],[JF,Jk,KA,Ja,Jc,Jd,Je],[JF,Qr,Jb,Ja,Jc,Jd,Je],[JF,Y1,Jb,Ja,Jc,Jd,Je],[JF,Jh,K0,Ja,Jc,Jd,Je],[JF,Jh,Ja,Jc,Jd,JI,Je],[JF,Jh,Ja,Jc,Jd,Je,Ko],[JF,Jb,Kg,Jc,Jd,Je],[JF,Jb,Kg,Jc,Jd,Je,Ko],[JF,Jb,Ja,Jc,JN,Jd,Jg],[JF,Jb,Ja,Jc,KW,Jd,Je],[JF,Jb,Ja,Jc,Jd,Vm,Je],[JF,Jb,Ja,Jc,Jd,Qm,Je],[JF,Jb,Ja,Jc,Jd,QQ,Je],[JF,Jb,Ja,Jc,Jd,Je,Xy],[JF,Jb,Ja,Jc,Jd,Ko,Jg],[JF,Jb,Ja,Jc,JI,Je,Jg],[JF,Jb,Ja,JN,Jd,Ji,Je],[JF,Jb,Ja,Jd,JI,Ji,Je],[JF,Jb,Ja,Jd,JI,Kd,Je],[JF,Jb,Ja,Jd,Ji,Je,Ko],[JF,Jb,Ja,JI,Ji,Je],[Q9,Jb,Ja,Jc,JH,Jd,Je],[Q9,Jb,Ja,Jc,Jd,Je,Jg],[0x000a000a00ff000a,Qr,Jb,Ja,Jc,Jd,Je],[0x000f555f00000000,Jb,Ja,Jc,KH,Jd,Je],[XD,J5,Ja,Jc,Jo,Je,Jg],[XD,Jb,Ja,Jc,Jt,Je,Jg],[Jl,Jk,Jh,Ja,Jc,Jd,Jg],[Jl,Jk,Jh,Ja,Jd,Ji,Je],[Jl,Jk,JT,Ja,Jc,Jd,Je],[Jl,Jk,Jb,Ja,Ji,Je,Jg],[Jl,Jk,KA,Ja,Jc,Jd,Je],[Jl,XJ,KA,Ja,Jc,Jd,Je],[Jl,Qr,Jb,Ja,Jc,Jd,Je],[Jl,Qs,Jb,Jr,Jc,Jd,Je],[Jl,J7,Jh,Ja,Jc,Jd,Je],[Jl,J7,Jb,Ja,Jc,Je,Jg],[Jl,Ky,Jh,Ja,Jc,Jd,Je],[Jl,Ky,Jb,Jr,Jc,Jd,Je],[Jl,KP,Jb,Ja,Ji,Je,Jg],[Jl,Kq,Jr,Jc,Jd,Je],[Jl,Jh,K0,Ja,Jc,Jd,Je],[Jl,Jh,Jb,Ja,Jc,Ji,Jg],[Jl,Jh,Jr,Jc,Jd,Je],[Jl,Jh,Ja,Jc,Jd,JI,Je],[Jl,Jh,Ja,Jc,Jo,Jg],[Jl,Kx,Ja,Jc,Jd,Je],[Jl,KS,Jb,Ja,Jc,Jd,Je],[Jl,Js,Jr,Jc,Jd,Je],[Jl,J5,Ja,Jc,Jo,Je,Jg],[Jl,Jb,JU,Ja,Jc,Jd,Je],[Jl,Jb,JU,Ja,Jc,Jd,Jg],[Jl,Jb,Kn,Jc,Jd,Je],[Jl,Jb,Kg,Jc,Jd,Je],[Jl,Jb,Jr,Jc,Jd,Ji,Je],[Jl,Jb,Jr,Jc,Jd,Jg],[Jl,Jb,QX,Jc,Jd,Je],[Jl,Jb,Vi,Jc,Jd,Je],[Jl,Jb,Ja,Jc,JB,Je,Jg],[Jl,Jb,Ja,Jc,JN,Jd,Jg],[Jl,Jb,Ja,Jc,KW,Jd,Je],[Jl,Jb,Ja,Jc,Qb,Jd,Je],[Jl,Jb,Ja,Jc,Jd,Qm,Je],[Jl,Jb,Ja,Jc,Jd,Jaj,Je],[Jl,Jb,Ja,Jc,Jd,JR,Jg],[Jl,Jb,Ja,Jc,Jd,VY,Je],[Jl,Jb,Ja,Jc,Jd,JE,Jg],[Jl,Jb,Ja,Jc,Jd,QP,Je],[Jl,Jb,Ja,Jc,Jd,QQ,Je],[Jl,Jb,Ja,Jc,Jd,Kl],[Jl,Jb,Ja,Jc,Jd,JM,Je],[Jl,Jb,Ja,Jc,JI,Je,Jg],[Jl,Jb,Ja,Jc,JV,Ji,Je],[Jl,Jb,Ja,Jc,Jt,Je,Jg],[Jl,Jb,Ja,Jc,JE,Ji,Jg],[Jl,Jb,Ja,Jc,JE,Jg],[Jl,Jb,Ja,Jc,Kk,Je,Jg],[Jl,Jb,Ja,Jc,Ji,Jv,Jg],[Jl,Jb,Ja,Jc,JM,Je],[Jl,Jb,Ja,JB,Je,Jg],[Jl,K3,Ja,Jc,Jd,Ji,Je],[Jl,K3,Ja,Jc,Jd,Je],[Jl,Zu,Ja,Jc,Jd,Je],[XE,Jh,Jb,JU,Ja,Jc,Jd],[XE,Jb,JU,Ja,Jc,Jd,Je],[XE,Jb,JU,Ja,Jc,Jd,Jg],[YK,Jk,KA,Ja,Jc,Jd,Je],[YO,Jb,Kn,Jc,Jd,Je],[V3,Jb,Jr,Jc,Jm,Jd,Je],[0x00fa00fa00fa0000,Jb,Ja,Jc,Qb,Jd,Je],[KC,Jb,Kn,Jc,Jd,Je],[KC,Jb,QX,Jc,Jd,Je],[KC,Jb,Ja,Jc,Qb,Jd,Je],[KC,Jb,Ja,Jc,Jd,Kl],[KC,Jb,Ja,Jc,Jd,JM,Je],[KC,Jb,Ja,Jc,JM,Je],[0x00ff000a000a000a,Jb,Ja,Jc,Jd,Qm,Je],[V4,Jb,Ja,Jc,Jd,Vm,Je],[XG,JQ,Jb,Ja,Jc,J6,Je],[XG,Xb,Jb,Ja,Jc,Jd,Je],[VE,Jb,Ja,Jc,JO,Jt,Je],[VE,Jb,Ja,Jc,JR,Jt,Je],[KO,Jb,Kn,Jc,Jd,Je],[KO,Jb,Vi,Jc,Jd,Je],[KO,Jb,Ja,Jc,Jd,VY,Je],[KO,Jb,Ja,Jc,Jd,Kl],[Va,Jb,Ja,Jc,JG,JM,Je],[Va,Jb,Ja,Jc,Jm,JM,Je],[Va,Jb,Ja,Jc,JM,Je],[V5,Jb,Kn,Jc,Jd,Je],[V5,Jb,Ja,Jc,Jd,Kl],[Kp,Jk,Jh,Ja,Jc,Jd,Jg],[Kp,Jk,JT,Ja,Jc,Jd,Je],[Kp,Jk,Jb,Ja,Ji,Je,Jg],[Kp,J2,Jb,Ja,Jc,Je,Jg],[Kp,Jh,Jb,JU,Ja,Jc,Jd],[Kp,Jh,Jb,Ja,Jc,Jo,Jg],[Kp,Jh,Jb,Ja,Jc,Ji,Jg],[Kp,Jh,Ja,Jc,Jm,Jd,Jg],[Kp,JT,Ja,Jc,Jm,Jd,Je],[Kp,Jb,Ja,Jc,JN,Jd,Jg],[Kp,Jb,Ja,Jc,KW,Jd,Je],[Kp,Jb,Ja,Jc,Qb,Jd,Je],[Kp,Jb,Ja,Jc,JE,Jg],[Qq,Jb,Ja,Jc,JG,Jf,JW],[Qq,Jb,Ja,Jc,JG,Jj,Je],[Qq,Jb,Ja,Jc,J0,Jf,Je],[Qq,Jb,Ja,Jc,Jm,Jj,Je],[Qq,Jb,Ja,Jc,Jf,JM,Je],[KD,JC,Jb,Ja,Jc,Jd,Je],[YU,Jh,Ja,Jc,Jf,Jd,Je],[YU,Kx,Ja,Jc,Jf,Jd,Je],[XI,Jb,Ja,Jc,JG,Jf,Jd],[XI,Jb,Ja,JD,Jf,Jd,Je],[0x05050505fafafafa,Jb,Ja,Jc,Jf,Jd],[0x0505fafa0505fafa,Jb,Ja,Jc,Jf,Je],[0x050f050f000a000a,Jh,Jb,Ja,Jc,Jd,Je],[0x0a000a00fff0fff0,Jb,Ja,Jc,JN,Jd,Je],[YW,Jb,Ja,Jf,Ji,Je,Jg],[Jk,Qr,Jb,Ja,Jf,Ji,Je],[Jk,Y0,Jh,Ja,Jc,Jf,Jd],[Jk,Ju,Jh,Ja,Jc,Jf,Jg],[Jk,Kq,Kg,Jc,Jf,Jd,Je],[Jk,Kq,Jr,Jc,Jf,Jd,Je],[Jk,KY,Jh,Jc,Jf,Jd,Je],[Jk,KY,Jc,Jf,Jd,Je],[Jk,KR,Jh,Ja,Jc,Jf,Jg],[Jk,JQ,Jh,Ja,Jc,Jf,Jg],[Jk,KZ,Ja,Jc,Jf,Jd,Je],[Jk,KZ,Ja,Jf,Jd,Ji,Je],[Jk,J2,Ja,Jc,Jf,Je,Jg],[Jk,J2,Ja,Jf,Ji,Je,Jg],[Jk,QD,Ja,Jf,Jd,Je],[Jk,Jh,Qh,Ja,Jc,Jd,Je],[Jk,Jh,XY,Ja,Jc,Jd,Je],[Jk,Jh,JC,Ja,Jc,Jd,Je],[Jk,Jh,Kz,Ja,Jf,Ji,Je],[Jk,Jh,Jb,Ja,Jf,Ji,Jg],[Jk,Jh,JU,Ja,Jc,Jf,Jd],[Jk,Jh,Qx,Ja,Jc,Jf,Jd],[Jk,Jh,Kg,Jc,Jf,Jd,Je],[Jk,Jh,Jr,Jc,Jf,Jd,Je],[Jk,Jh,Ja,Jc,QJ,Jf,Jd],[Jk,Jh,Ja,Jc,QK,Jf,Jg],[Jk,Jh,Ja,Jc,JG,Jf,Jd],[Jk,Jh,Ja,Jc,Jf,JO,Jg],[Jk,Jh,Ja,Jc,Jf,Jd,JR],[Jk,Jh,Ja,Jc,Jf,Jd,Qn],[Jk,Jh,Ja,Jc,Jf,Jd,Q2],[Jk,Jh,Ja,Jc,Jf,Jd,V1],[Jk,Jh,Ja,Jc,Jf,JI,Jg],[Jk,Jh,Ja,Jc,Jf,Jo,Jg],[Jk,Jh,Ja,Jc,Jf,Ji,Jg],[Jk,Jh,Ja,Jc,Ki,Jd,Jg],[Jk,Jh,Ja,Jc,Jj,Jd,Jg],[Jk,Jh,Ja,Qa,Jf,Jd,Je],[Jk,Jh,Ja,Kh,Jd,Je],[Jk,Jh,Ja,QK,Jf,Ji,Je],[Jk,Jh,Ja,KB,Jf,Jd,Je],[Jk,Jh,Ja,JB,Jf,Jd,Je],[Jk,Jh,Ja,Vr,Jf,Jd,Je],[Jk,Jh,Ja,Jf,Jd,Kk,Je],[Jk,Jh,Ja,Jf,Jd,Ji,Jg],[Jk,Jh,Ja,Jf,JI,Ji,Je],[Jk,Jh,Ja,Jf,JV,Ji,Je],[Jk,Jh,Ja,Jf,Ji,Je,Jg],[Jk,Jh,Ja,Jf,Ji,Jg],[Jk,Jh,Ja,Ki,Jd,Ji,Je],[Jk,Jh,Ja,Jj,Jd,Ji,Je],[Jk,XW,Ja,Jc,Jf,Jd,Je],[Jk,JT,Ja,Jc,Yj,Jd,Je],[Jk,JT,Ja,Jc,Jj,Jd,Je],[Jk,JT,Ja,Jf,Jd,Ji,Je],[Jk,JT,Ja,Jf,Ji,Je,Jg],[Jk,QS,Ja,Jc,Jf,Jd,Je],[Jk,K9,Ja,Jf,Jd,Ji,Je],[Jk,Qh,Ja,Jc,Jd,Je],[Jk,K0,Ja,Jf,Jd,Ji,Je],[Jk,Jn,Ja,Jc,JO,Jd,Je],[Jk,Jn,Ja,Jc,Jd,Je,Jg],[Jk,Jn,Ja,Jd,Ji,Je],[Jk,JC,Ja,Jc,Jd,Je],[Jk,J9,Ja,Jf,Ji,Je,Jg],[Jk,KS,Ja,Jc,Jf,Jd,Je],[Jk,KS,Ja,Jf,Jd,Ji,Je],[Jk,Js,Ja,Jf,Ji,Je,Jg],[Jk,J5,Ja,Jf,Ji,Je,Jg],[Jk,Jb,Kg,Jc,Jf,Jd,Jg],[Jk,Jb,Kg,Jf,Jd,Ji,Je],[Jk,Jb,Jr,Jc,Jf,Jd,Jg],[Jk,Jb,Jr,Jf,Jd,Ji,Je],[Jk,Jb,ZG,Jc,Jf,Jd,Je],[Jk,Jb,Vi,Jc,Jf,Jd,Je],[Jk,Jb,Ja,Jc,Jf,JE,Jg],[Jk,Jb,Ja,Jc,Jf,JM,Je],[Jk,Jb,Ja,Jc,Qz,Jd,Je],[Jk,Jb,Ja,Jc,JH,Jd,Je],[Jk,Jb,Ja,Jc,QA,Jd,Je],[Jk,Jb,Ja,Kh,Jd,Je,Jg],[Jk,Jb,Ja,JB,Jf,Je,Jg],[Jk,Jb,Ja,JN,Jf,Ji,Jg],[Jk,Jb,Ja,KW,Jf,Ji,Je],[Jk,Jb,Ja,Jf,Vn,Je,Jg],[Jk,Jb,Ja,Jf,JV,Ji,Je],[Jk,Jb,Ja,Jf,JE,Ji,Jg],[Jk,Jb,Ja,Jf,QO,Ji,Je],[Jk,Jb,Ja,Jf,Kk,Je,Jg],[Jk,Jb,Ja,Jf,Ji,QQ,Je],[Jk,Jb,Ja,Jf,Ji,Je,V1],[Jk,Jb,Ja,Jf,Ji,Je,Xy],[Jk,Jb,Ja,Jf,Ji,Ko,Jg],[Jk,Jb,Ja,Jf,Ji,Jv,Jg],[Jk,Jb,Ja,Jj,Ji,Je,Jg],[Jk,JU,Ja,Jc,Jf,Jd,Je],[Jk,JU,Ja,Jc,Jf,Jd,Jg],[Jk,KA,Ja,Jc,Jj,Jd,Je],[Jk,K3,Ja,Jc,Jf,Jd,Je],[Jk,K3,Ja,Jf,Jd,Ji,Je],[VG,Jh,Ja,Jc,Jf,Jd,Jg],[VG,JT,Ja,Jc,Jf,Jd,Je],[VG,Jb,Ja,Jf,Ji,Je,Jg],[0x0a0a0a0aa0a0a0a0,XP,Jb,Ja,Jf,Jd,Je],[VH,Jh,Ja,Jc,Jf,Jd,Jg],[YX,Jb,Ja,Jc,JN,Jf,Jd],[YX,Jb,Ja,J0,Jf,Jd,Je],[XK,Jb,Ja,Jc,JN,Jf,Jd],[XK,Jb,Ja,Jc,Jf,Jd,Je],[XK,Jb,Ja,Jc,Jf,Jd,Jg],[Qr,Jb,Ja,Jc,Jf,Ji,Je],[Qr,Jb,Ja,Jc,Jj,Jd,Je],[XL,Jh,Ja,Jc,Jf,Jd,Je],[XL,Jb,Ja,Jc,Jf,Jd,Je],[Qs,Kq,Jb,Jc,Jf,Jd,Je],[Qs,Kq,Jc,Jf,Jd,Je],[Y2,Jb,Ja,JD,Jd,Je],[Y3,Jb,Ja,Jc,Jd,Je],[Y3,Jb,Ja,Jc,Jd,Je,Jg],[Ju,Jh,Jb,Ja,Jc,Jj,Jg],[Ju,Jn,Jb,Ja,Jc,Je,Jg],[Ju,JC,Jb,Ja,Jc,Jd,Je],[Ju,Jb,Ja,Jc,JN,Jf,Jg],[Ju,Jb,Ja,Jc,KW,Jf,Je],[Ju,Jb,Ja,Jc,Qb,Jf,Je],[Ju,Jb,Ja,Jc,JH,Je],[VI,Jh,Ja,Jc,Jf,Jd,Je],[VI,Jb,Ja,Jc,Jf,Je,Jg],[J7,Jh,Jb,Ja,Jc,Jf,Jg],[J7,Jb,Jr,Jc,Jf,Jd,Je],[J7,Jb,Ja,Jc,Jf,Jv,Jg],[J7,Jb,Ja,Kh,Jd,Je],[J7,Jb,Ja,ZR,Jd,Je],[0x0f0f0a0affff0000,Jb,Ja,Jc,Jf,Je],[JA,JC,Jb,Ja,Jc,Jd,Je],[JA,Xh,Jb,Ja,Jc,Jd,Je],[JA,Jb,Ja,Jc,KH,Jd,Je],[Ky,Jh,Ja,Jc,Ki,Jd,Je],[Ky,Jh,Ja,JD,Jf,Jd,Je],[Ky,Jb,Ja,Jc,Yi,Jd,Je],[Ky,Jb,Ja,Kh,Jd,Je],[KP,Jh,Jb,Ja,Jf,Ji,Jg],[KP,Jb,Ja,Jc,Qz,Jd,Je],[0x0f0f5a5a0f0f5a5a,Jb,Ja,Jf,Jd,Je],[0x4444404044444040,Kn,Jc,Jf,Jd,Je],[Kq,Jb,Jr,Jc,Jj,Jd,Je],[Kq,X6,Jr,Jc,Jf,Jd],[Kq,Jr,Jc,Yb,Jf,Jd,Je],[Kq,Jr,Jc,Z3,Jd,Je],[Kq,Jr,Jc,Jj,Jd,Je],[KY,Jh,Jb,Jc,Jf,Jd,Je],[KY,Jh,Jc,Jf,Jd,Je],[KY,Jb,Jc,Jf,Jd,Je],[KQ,KR,Jb,Jc,Jf,Jd,Je],[KQ,Jh,Js,Jb,Jc,Jf,Jd],[KQ,Jh,Jb,Jc,Jf,Jd,Jg],[KQ,Jh,Jb,Jf,Jd,Ji,Je],[KQ,Kz,Jb,Jc,Jf,Jd,Je],[0x4c4c4c4c0c0c4c4c,Jb,KA,Jc,Jf,Jd,Je],[0x4c4c4c4c4c4c0c0c,JT,Jb,Jc,Jf,Jd,Je],[J8,JQ,Jb,Jc,Jf,Je,Jg],[J8,Jh,Jb,Jc,Jf,Jd,Jg],[J8,Jh,Jb,Jf,Jd,Ji,Je],[J8,JT,Jb,Jc,Jf,Jd,Je],[J8,Jb,KA,Jc,Jf,Jd,Je],[J8,Jb,Qx,Jc,Jf,Jd,Je],[J8,Jb,Vf,Jc,Jf,Jd,Je],[J8,Jb,Jc,Jf,Jd,JR,Je],[J8,Jb,Jc,Jf,Jd,Ku,Je],[J8,Jb,Qa,Jf,Jd,Je],[J8,Jb,JB,Jf,Jd,Je],[J8,Jb,Jf,Jd,JE,Ji,Je],[J8,Jb,Jf,Jd,Kk,Je],[J8,Jb,Jf,Jd,Ji,Je,Jv],[J8,Jb,Jf,Ji,Je,Jg],[0x50505050a0a0a0a0,Kx,Jb,Ja,Jc,Jf,Jd],[0x5050a0a05050a0a0,Vo,Jb,Ja,Jc,Jf,Je],[0x5550555000000000,Jb,Ja,Jc,K4,Jd,Je],[0x5550555055500000,Jb,Ja,Jc,JH,Jd,Je],[KR,Jh,Jb,Ja,Jc,Jj,Jg],[KR,KE,Jb,Ja,Jc,Jf,Jg],[KR,JC,Jb,Ja,Jc,Jd,Je],[KR,Jb,Ja,Jc,Jj,JV,Je],[JQ,Jh,Jb,Ja,Jc,Jj,Jg],[JQ,Jn,Jb,Ja,Jc,Je,Jg],[JQ,Jn,Ja,Jc,Jm,Jd,Je],[JQ,JC,Jb,Ja,Jc,Jd,Je],[JQ,Jb,Ja,Jc,JH,Je],[JQ,Jb,Ja,Jc,Jj,J6,Je],[JQ,Jb,Ja,Jc,Jj,JV,Je],[Kv,Zk,Jb,Ja,J0,Jf,Je],[Kv,Jb,VO,Ja,Jc,Jf,Je],[Kv,Jb,Ja,Jc,Kh,Je],[Kv,Ja,Jc,Jm,Jf,Jt,Je],[Xb,Jb,Ja,Jc,Jj,Jd,Je],[KZ,Jb,Ja,Jc,Jf,Ji,Jg],[KZ,Jb,Ja,Jc,Jf,Jg],[KZ,Jb,Ja,Jc,Jj,Jd,Je],[KZ,Jb,Ja,Jj,Jd,Ji,Je],[J2,Jb,Ja,Jc,Jj,Je,Jg],[J2,Jb,Ja,Jj,Ji,Je,Jg],[J2,Kn,Jc,Jf,Jd,Je],[XV,Jb,Ja,Jc,Jf,Je,Jg],[Ze,Jb,Ja,Jc,Jf,JS,Je],[Ze,Jb,Ja,Jc,Jf,Je],[QD,Jb,Ja,Jc,Jf,Je,Jg],[QD,Jb,Ja,Jj,Jd,Je],[Jh,Kx,Ja,Jc,Jj,Jd,Je],[Jh,Zh,Ja,Jc,Jf,Jd,Je],[Jh,K0,Ja,Jc,Ki,Jd,Je],[Jh,K0,Ja,Jf,Jd,Ji,Je],[Jh,JX,Jb,Ja,Jf,Ji,Jg],[Jh,KE,Jb,Ja,Jc,Jf,Jt],[Jh,KE,Jb,Ja,Jf,Ji,Jg],[Jh,Jn,Jb,Ja,Jc,Jd,Jg],[Jh,Jn,Jb,Ja,Jd,Ji,Je],[Jh,Jn,Ja,Jc,Jm,Jd,Je],[Jh,Jn,Ja,Jc,Jd,Je,Jv],[Jh,JC,Jb,Ja,Jc,Jd,Jg],[Jh,JC,Jb,Ja,Jd,Ji,Je],[Jh,JC,Ja,Jc,Jm,Jd,Je],[Jh,JC,Ja,Jc,Jd,Je,Jv],[Jh,Xh,Jb,Ja,Jc,Jd,Je],[Jh,0xaaa0fff0fff0fff0,Jb,Ja,Jc,Jd,Je],[Jh,Kz,Jb,Ja,Jj,Ji,Je],[Jh,QE,Ja,Jc,Jf,Jd,Jg],[Jh,Js,Jb,QG,Jc,Jf,Jd],[Jh,Js,Jr,Jc,Jf,Jd],[Jh,J5,Ja,Jc,Jf,Jo,Jg],[Jh,Jb,JU,Ja,Jc,Jf,Jt],[Jh,Jb,JU,Ja,Jc,Jf,Ji],[Jh,Jb,JU,Ja,Jc,Jj,Jd],[Jh,Jb,Qx,Ja,Jc,Jj,Jd],[Jh,Jb,X3,Ja,Jc,Jf],[Jh,Jb,Jr,Jc,Jj,Jd,Je],[Jh,Jb,Ja,VS,Jc,Jf,Jt],[Jh,Jb,Ja,QI,Jf,Ji,Jg],[Jh,Jb,Ja,Jc,VT,Jf,Jg],[Jh,Jb,Ja,Jc,QJ,Jj,Jd],[Jh,Jb,Ja,Jc,KB,Jf,Jg],[Jh,Jb,Ja,Jc,JB,Jf,Jg],[Jh,Jb,Ja,Jc,JG,Jj,Jd],[Jh,Jb,Ja,Jc,Jf,JI,Jg],[Jh,Jb,Ja,Jc,Jf,QN,Jg],[Jh,Jb,Ja,Jc,Jf,Yp,Jg],[Jh,Jb,Ja,Jc,Jf,Jt,Jg],[Jh,Jb,Ja,Jc,Jf,Kk,Jg],[Jh,Jb,Ja,Jc,Jf,JS,Jg],[Jh,Jb,Ja,Jc,Jf,JM],[Jh,Jb,Ja,Jc,Ki,Ji,Jg],[Jh,Jb,Ja,Jc,KH,Jd,Je],[Jh,Jb,Ja,Jc,Jaa,Jd,Je],[Jh,Jb,Ja,Jc,K4,Jd,Je],[Jh,Jb,Ja,Jc,JH,Jd],[Jh,Jb,Ja,Jc,JH,Jd,Je],[Jh,Jb,Ja,Jc,JH,Jd,Jg],[Jh,Jb,Ja,Jc,Jj,JO,Jg],[Jh,Jb,Ja,Jc,Jj,Jd,JR],[Jh,Jb,Ja,Jc,Jj,Jd,Qn],[Jh,Jb,Ja,Jc,Jj,Jd,Q2],[Jh,Jb,Ja,Jc,Jj,Jo,Jg],[Jh,Jb,Ja,Jc,Jj,Ji,Jg],[Jh,Jb,Ja,Jc,0xfff5fff5aaa0aaa0,Jd,Je],[Jh,Jb,Ja,Qa,Jj,Jd,Je],[Jh,Jb,Ja,KB,Jf,Jg],[Jh,Jb,Ja,KB,Jj,Jd,Je],[Jh,Jb,Ja,KB,Yl,Jd,Je],[Jh,Jb,Ja,JB,Jf,Jg],[Jh,Jb,Ja,JB,Jj,Jd,Je],[Jh,Jb,Ja,JB,Ql,Jd,Je],[Jh,Jb,Ja,JD,Jf,Ji,Jg],[Jh,Jb,Ja,Vr,Jj,Jd,Je],[Jh,Jb,Ja,Jj,Jd,Kk,Je],[Jh,Jb,Ja,Jj,Jd,Ji,Jg],[Jh,Jb,Ja,Jj,JV,Ji,Je],[Jh,Jb,Ja,Jj,Ji,Je,Jg],[Jh,Jb,Ja,Jj,Ji,Jg],[Jh,Jr,Jc,JD,Jf,Jd,Je],[Jh,Jr,Jc,Ki,Jd,Je],[Jh,Jr,Jc,Jj,Jd,Je],[Jh,QX,Jc,JD,Jf,Jd,Je],[Jh,Ja,Jc,JG,Jm,Jj,Jd],[Jh,Ja,Jc,Jm,Jf,Jt],[Jh,Ja,Jc,Jm,Jf,Ji,Jg],[Jh,Ja,Jc,Jm,Jf,JM],[Jh,Ja,Jc,Jm,Jj,Jd,Jg],[Jh,Ja,Jc,Jf,Jd,Qm,Je],[Jh,Ja,Jc,Jf,Ku,Jg],[Jh,Ja,Jc,Jf,Jt,Jv],[Jh,Ja,Jc,Jj,Jd,Ku,Je],[Jh,Ja,Jc,Vv,Jd,Je,Q4],[Jh,Ja,JD,Jm,Jj,Jd,Je],[Jh,Ja,JD,Jm,Vv,Jd,Je],[Jh,Ja,Jm,Jj,Jd,Ji,Je],[Jh,Ja,Jm,Jj,Jd,Je,JW],[XW,Jb,Ja,Jc,Jj,Jd,Je],[JT,Jn,Jb,Ja,Jc,Jd,Je],[JT,QV,Jb,Ja,Jc,Jd,Je],[JT,QE,Ja,Jc,Jf,Jd,Je],[JT,Jb,Ja,Jc,JH,Jd,Je],[JT,Jb,Ja,Jj,Jd,Ji,Je],[JT,Jb,Ja,Jj,Ji,Je,Jg],[JT,Ja,Jc,Jm,Jj,Jd,Je],[Kx,KE,Jb,Ja,Jc,Jf,Jd],[Kx,Jb,Jr,Jc,Jf,Jd],[Kx,Jb,Ja,Vj,Jc,Jf,Jd],[Kx,Ja,Jc,JD,Jf,Jd,Je],[Kx,Ja,Jc,J0,Jf,Jd,Je],[Kx,Ja,Jc,Jf,Jt,Je],[Kx,Ja,Jc,Ki,Jd,Je],[Kx,Ja,Jc,Jj,Jd,Je],[QS,Jb,Ja,Jc,Jf,Jt,Je],[QS,Jb,Ja,Jc,Jf,Ji,Je],[QS,Jb,Ja,Jc,Jj,Jd,Je],[0x55555a5a55555a5a,Ja,Jc,Jf,Jd,Je],[K9,Xi,Jb,Ja,Jc,Jf,JS],[K9,Jb,Ja,Jc,Jf,Jd,JS],[K9,Jb,Ja,Jc,Jf,Jd,Jg],[K9,Jb,Ja,Jc,Jf,JS],[K9,Jb,Ja,Jc,Jf,Ji,Jg],[K9,Jb,Ja,Jj,Jd,Ji,Je],[Vo,Jb,Ja,QH,Jc,Jf,Je],[XX,Jb,Ja,Jc,Jf,Jd,J6],[XX,Jb,Ja,Jc,Jf,Jd,Jg],[Xd,Jb,Ja,Jc,Jf,Jd,Jg],[KV,Jb,Ja,Jc,Kh,Jd],[KV,Jb,Ja,Jc,Jf,JS],[0x555f0000000f0000,JC,Jb,Ja,Jc,Jd,Je],[VK,Qu,Jb,Ja,Jc,Jd,Je],[VK,Jn,Jb,Ja,Jc,Je,Jg],[VK,Jn,Ja,Jc,Jm,Jd,Je],[Qu,Jn,Jb,Ja,Jc,Jd,Jg],[Qu,Jn,Jb,Ja,Jd,Ji,Je],[Qu,Jn,Ja,Jc,Jm,Jd,Je],[Qu,Jb,Ja,Jc,Jd,Je,Q3],[Qh,Jb,Ja,Jc,Jd,Je,Jv],[QT,Jn,Jb,Ja,Jc,Jd,Je],[QT,Jb,Ja,Jc,Jd,Je],[QT,Jb,Ja,Jc,Jd,Je,Jg],[XY,Jb,Ja,Jc,JD,Jd,Je],[VL,Jb,Ja,Jf,Jd,Je,Jg],[0x5f5f5a5a5f5f5a5a,Jb,Ja,Jf,Jd,Je],[K0,Jb,Ja,Jf,Jd,Ji,Je],[JX,Jb,Jr,Jf,Jd,Ji,Je],[JX,Jb,Ja,JB,Jf,Je,Jg],[KE,Kz,Jb,Ja,Jf,Ji,Je],[KE,Jb,JU,Ja,Jc,Jf,Jd],[KE,Jb,Ja,KB,Jf,Jd,Je],[KE,Jb,Ja,Vr,Jf,Jd,Je],[Zi,Jb,Ja,JB,Jf,Jd,Je],[Xe,Jb,Ja,Jf,Jt,Je],[0xa5a5a5a5aaaaaaaa,Ja,Jc,Jf,Jd,Je],[Zm,Jb,Ja,JD,Jf,Jd,Je],[Zm,Jb,Ja,Jf,Jd,Je],[Zo,JC,Jb,Ja,Jc,Jd,Je],[X1,Jb,Ja,Jc,JH,Jd,Je],[X1,Jb,Ja,Jc,Jd,Je,Jg],[Jn,0xaaa0aaa0ffffaaa0,Jb,Ja,Jc,Jd,Je],[Jn,0xaaa0ffff00000000,Jb,Ja,Jc,Jd,Je],[Jn,0xaaa0ffffaaa0aaa0,Jb,Ja,Jc,Jd,Je],[Jn,Jb,KA,Ja,Jc,Jd,Je],[Jn,Jb,Qx,Ja,Jc,Jd,Je],[Jn,Jb,Vf,Ja,Jc,Jd,Je],[Jn,Jb,Jr,Jc,Jd,Je],[Jn,Jb,Jr,Jc,Jd,Je,Jv],[Jn,Jb,Ja,Jc,QJ,Jd,Je],[Jn,Jb,Ja,Jc,JG,Jd,Je],[Jn,Jb,Ja,Jc,JO,Je,Jg],[Jn,Jb,Ja,Jc,Jd,J6,Je],[Jn,Jb,Ja,Jc,Jd,JV,Je],[Jn,Jb,Ja,Jc,Jd,Jan,Je],[Jn,Jb,Ja,Jc,Jd,Jaq,Je],[Jn,Jb,Ja,Jc,Jd,0xffffaaa0aaa0aaa0,Je],[Jn,Jb,Ja,Jc,Jd,JR,Je],[Jn,Jb,Ja,Jc,Jd,Ku,Je],[Jn,Jb,Ja,Jc,Jd,JE,Je],[Jn,Jb,Ja,Jc,Jd,Je,Qn],[Jn,Jb,Ja,Jc,Jd,Je,Q2],[Jn,Jb,Ja,Jc,Jd,Je,0xffffffff555f0000],[Jn,Jb,Ja,Jc,Jd,Je,0xffffffffffffaaa0],[Jn,Jb,Ja,Jc,Jd,Je,Q5],[Jn,Jb,Ja,Jc,Jd,Q3,Jg],[Jn,Jb,Ja,Jc,Jd,Jv,Jg],[Jn,Jb,Ja,Jc,Vx,Je,Jg],[Jn,Jb,Ja,Jc,Jo,Je,Jg],[Jn,Jb,Ja,Jc,Ji,Je,Jg],[Jn,Jb,Ja,Qa,Jd,Je],[Jn,Jb,Ja,JB,Jd,Je],[Jn,Jb,Ja,Jd,Vx,Ji,Je],[Jn,Jb,Ja,Jd,Jo,Ji,Je],[Jn,Jb,Ja,Jd,JE,Ji,Je],[Jn,Jb,Ja,Jd,Kk,Je],[Jn,Jb,Ja,Jd,Ji,Je,Q3],[Jn,Jb,Ja,Jd,Ji,Je,Jv],[Jn,Jb,Ja,Jd,Ji,Je,Jg],[Jn,Jb,Ja,Ji,Je,Jg],[Jn,Ja,Jc,QL,Jm,Jd,Je],[Jn,Ja,Jc,JG,Jm,Jd,Je],[Jn,Ja,Jc,Jm,JO,Jd,Je],[Jn,Ja,Jc,Jm,Jd,Vx,Je],[Jn,Ja,Jc,Jm,Jd,Jo,Je],[Jn,Ja,Jc,Jm,Jd,Je,Q3],[Jn,Ja,Jc,Jm,Jd,Je,Jv],[Jn,Ja,Jc,Jm,Jd,Je,Jg],[Jn,Ja,Jc,Jd,Ku,Je],[Jn,Ja,Jc,Jd,Jo,Je,Jv],[Jn,Ja,Jm,Jd,Je,JW],[QV,Jb,Ja,Jc,Jd,Je],[QV,Jb,Ja,Jc,Jd,Je,Jg],[Xg,Jb,KA,Ja,Jc,Jd,Je],[Xg,Jb,Ja,Jc,Jd,Je],[JC,Kz,Jb,Ja,Jc,Jd,Je],[JC,Jb,Ja,Jc,JD,Jd,Je],[JC,Jb,Ja,Jc,Jm,Jd,Je],[JC,Jb,Ja,Jc,JO,Jd,Je],[JC,Jb,Ja,Jc,Jd,JV,Je],[JC,Jb,Ja,Jc,Jd,0xffffaaa0fffffff0,Je],[JC,Jb,Ja,Jc,Jd,Jo,Je],[JC,Jb,Ja,Jc,Jd,Ji,Je],[JC,Jb,Ja,Jc,Jd,Je,Jv],[JC,Jb,Ja,Jc,Jd,Je,JW],[JC,Jb,Ja,Jc,Jd,Je,Jg],[JC,Jb,Ja,Jd,Ji,Je],[JC,Ja,Jc,Jm,Jd,Je],[0xaaa0fff0aaa0aaa0,Jb,Ja,Jc,Jd,Je],[Xh,Jb,Ja,Jc,Jm,Jd,Je],[JK,Jb,Ja,Jc,Jf,JM,Je],[Kz,Jb,Ja,Jc,VT,Jf,Je],[Kz,Jb,Ja,Jc,Jf,Yp,Je],[Kz,Jb,Ja,JD,Jf,Ji,Je],[QE,Ja,Jc,Jf,Jd,JR,Je],[0xaaaa0a0affff0000,Jb,Ja,Jc,Jf,Jd,Je],[Zr,Jb,Ja,Jc,Jf,Je],[Xi,Jb,Ja,Jc,Jf,JS,Km],[J9,Jb,Ja,Jc,Jf,JE,Jg],[J9,Jb,Ja,Jc,Jf,QO,Je],[J9,Jb,Ja,Jj,Ji,Je,Jg],[J9,K3,Ja,Jc,Jf,Jd,Je],[J9,Kn,Jc,Jf,Jd,Je],[J9,Ja,Jc,Jf,Jd,KU,Je],[0xaaaaa0a0f0f0f0f0,Jb,Ja,Jc,Jf,Jd,Je],[Zs,Jb,Ja,Jc,Jf,Jd,Je],[Zs,Jb,Ja,Jc,Jf,JS,Je],[KS,Jb,Ja,Jc,Jf,Jd,Je],[KS,Jb,Ja,Jc,Jf,Jd,Jg],[KS,Jb,Ja,Jc,Jf,Ji,Jg],[KS,Jb,Ja,Jc,Ki,Jd,Je],[KS,Jb,Ja,Jc,Jj,Jd,Je],[KS,Jb,Ja,Jj,Jd,Ji,Je],[KS,Ja,Jc,Jm,Jf,Jd,Je],[Js,Jb,QG,Jc,Jf,Jt,Je],[Js,Jb,Jr,Vj,Jc,Jf,Jd],[Js,Jb,Ja,Jc,JH,Jd,Je],[Js,Jb,Ja,Jj,Ji,Je,Jg],[Js,Jr,Jc,J0,Jf,Jd,Je],[Js,Jr,Jc,Jf,Jt,Je],[Js,Jr,Jc,Jj,Jd,Je],[Js,Ja,Jc,Jf,Jd,Qm,Je],[Js,Ja,Jc,Jj,Jd,Ku,Je],[Vp,Jb,Ja,Jc,Jf,JS,Je],[Vp,Ja,Jc,Kh,Jd,Je],[J5,Jb,Ja,Jc,Jf,JE,Jg],[J5,Jb,Ja,Jc,Jf,JS,Je],[J5,Jb,Ja,Jc,Jf,JM,Je],[J5,Jb,Ja,Jc,Qz,Jd,Je],[J5,Jb,Ja,Jc,JH,Jd,Je],[J5,Jb,Ja,Jj,Ji,Je,Jg],[J5,QF,Ja,Jc,Jf,Jd,Je],[J5,Ja,Jc,VU,Jf,Jd,Je],[J5,Ja,Jc,ZW,Jf,Jd,Je],[J5,Ja,Jc,Jm,Jf,JM,Je],[Jb,Xj,Ja,Jc,Jf,Jt,Je],[Jb,JU,Ja,Kc,Jc,Jf,Jd],[Jb,JU,Ja,QI,Jc,Jf,Jd],[Jb,JU,Ja,Jc,Jf,Jt,Je],[Jb,JU,Ja,Jc,Jf,Jt,Jg],[Jb,JU,Ja,Jc,Jf,Jo,Jg],[Jb,JU,Ja,Jc,Jf,Ji,Je],[Jb,JU,Ja,Jc,Jf,Ji,Jg],[Jb,JU,Ja,Jc,Ki,Jd,Je],[Jb,JU,Ja,Jc,Ki,Jd,Jg],[Jb,JU,Ja,Jc,Jj,Jd,Je],[Jb,JU,Ja,Jc,Jj,Jd,Jg],[Jb,K3,Ja,Jc,Jf,Ji,Jg],[Jb,K3,Ja,Jc,Jj,Jd,Je],[Jb,K3,Ja,Jj,Jd,Ji,Je],[Jb,0xaaaaafafaaaa0000,Ja,Jc,Jf,Je,Jg],[Jb,VO,Ja,Jc,Jf,Jt,Je],[Jb,VO,Ja,Jj,Jd,Je],[Jb,0xaaaafafaaaaa0000,Ja,Jc,Jf,Jd,Je],[Jb,0xaaaafafaaaaaf0f0,Ja,Jc,Jf,Jd,Je],[Jb,0xafafaaaaffff0000,Ja,Jc,Jf,Je],[Jb,0xc4c4c4c400000000,Kg,Jc,Jf,Jd,Je],[Jb,0xc4c4c4c480808080,Jr,Jc,Jf,Jd,Je],[Jb,0xc8c8c8c888888888,Jr,Jc,Jf,Jd,Je],[Jb,ZB,Jr,Jc,Jd,Je],[Jb,0xccc0ccc088808880,Jr,Jc,Jd,Je],[Jb,0xcccc4c4c0c0c0c0c,Jc,Jf,Jd,K5,Je],[Jb,KJ,Jc,Jf,Jd,Ji,Je],[Jb,KJ,Jc,Jf,Jd,Je],[Jb,0xccccc8c8c8c8c8c8,Jc,Jf,Jd,Je],[Jb,ZF,Jc,Jf,Jd,Je],[Jb,ZF,Jc,Jf,JS,Je],[Jb,Kn,Jc,QL,Jf,Je],[Jb,Kn,Jc,Jf,Jd,Kl],[Jb,Kn,Jc,Jf,Je,Jg],[Jb,Kn,Jc,Jj,Jd,Je],[Jb,Kn,JB,Jf,Jd,Je],[Jb,Kn,Jj,Jd,Ji,Je],[Jb,0xccccc8c8cccccccc,Jc,Jf,Jd,Je],[Jb,Kg,Jc,JN,Jf,Jd,Je],[Jb,Kg,Jc,Jm,Jf,Jd,Je],[Jb,Kg,Jc,Jf,Jd,JI,Je],[Jb,Kg,Jc,Jj,Jd,Je],[Jb,QG,Jc,Jf,Jt,Je],[Jb,Jr,Jc,Kh,Jd,Je],[Jb,Jr,Jc,Yb,Jf,Jd,Je],[Jb,Jr,Jc,Q0,Jf,Jd,Je],[Jb,Jr,Jc,JD,Jf,Jd,Je],[Jb,Jr,Jc,JG,Jf,Jd],[Jb,Jr,Jc,J0,Jf,Jd,Je],[Jb,Jr,Jc,Jm,Jj,Jd,Je],[Jb,Jr,Jc,Jf,Jd,JI,Je],[Jb,Jr,Jc,Jf,Jd,QN,Je],[Jb,Jr,Jc,Jf,Jt,Je],[Jb,Jr,Jc,Jf,Jt,Jv],[Jb,Jr,Jc,Jf,Jo,Jg],[Jb,Jr,Jc,Jf,JS,Je],[Jb,Jr,Jc,Jf,Ji,Jg],[Jb,Jr,Jc,Yi,Jd,Je],[Jb,Jr,Jc,K4,Jd,Je],[Jb,Jr,Jc,Jj,Jd,Jo,Je],[Jb,Jr,Jc,Jj,Jd,Ji,Je],[Jb,Jr,Jc,Jj,Jd,Jg],[Jb,Jr,Jj,Jd,Ji,Je],[Jb,QX,Jc,JG,Jf,Jd],[Jb,QX,Jc,Jj,Jd,Je],[Jb,Vi,Jc,Jj,Jd,Je],[Jb,Ja,VR,Jc,Jf,Vw,Je],[Jb,Ja,0xf0f00f0fffff0000,Jc,Jf,Je],[Jb,Ja,VS,Jc,Jf,Jt,Jv],[Jb,Ja,VS,J0,Jf,Jt,Je],[Jb,Ja,QH,Jc,Jf,Xv,Je],[Jb,Ja,QH,Jc,Jf,Jo,Km],[Jb,Ja,QH,Jf,Jd,K6,Je],[Jb,Ja,0xf0f0a0a0ffff0000,Jc,Jf,Jt,Je],[Jb,Ja,ZP,Jc,Jf,Jo,Km],[Jb,Ja,Vj,Jc,Jf,Jt,Jv],[Jb,Ja,QI,Vk,Jf,Jd,Je],[Jb,Ja,QI,VV,Jf,Jd,Je],[Jb,Ja,Jc,Kh,Jd,Jt,Je],[Jb,Ja,Jc,Kh,Jd,Je,Km],[Jb,Ja,Jc,Kh,Jd,Km],[Jb,Ja,Jc,Kh,Jt,Je],[Jb,Ja,Jc,0xf0fff0faf0fff0f0,Jt,Je],[Jb,Ja,Jc,QK,JN,Jf,Jg],[Jb,Ja,Jc,QK,Jf,QQ,Je],[Jb,Ja,Jc,0xf5f5a0a0f0f0f0f0,Jf,Jd,Je],[Jb,Ja,Jc,Yc,Jf,Je,Jg],[Jb,Ja,Jc,K1,JB,Jf,Jg],[Jb,Ja,Jc,K1,Jf,Jg],[Jb,Ja,Jc,K1,Jj,Jd,Je],[Jb,Ja,Jc,K1,Ql,Jd,Je],[Jb,Ja,Jc,KB,Jf,JV,Je],[Jb,Ja,Jc,JB,Jf,JV,Je],[Jb,Ja,Jc,JB,Jj,Je,Jg],[Jb,Ja,Jc,JB,Ql,Je,Jg],[Jb,Ja,Jc,0xf5f5f0f0ffff0000,Jf,Je],[Jb,Ja,Jc,JN,0xf5fff5ff000a000a,Jd,Je],[Jb,Ja,Jc,JN,Jf,Jd,J6],[Jb,Ja,Jc,JN,Jf,Jd,Qn],[Jb,Ja,Jc,JN,Jf,Jd,V1],[Jb,Ja,Jc,JN,Jf,JI,Jg],[Jb,Ja,Jc,JN,Jf,Ji,Jg],[Jb,Ja,Jc,JN,Jj,Jd,Jg],[Jb,Ja,Jc,JN,Yn,Jd,Jg],[Jb,Ja,Jc,Q0,Jf,Jd,Jg],[Jb,Ja,Jc,KW,Jf,Jd,Je],[Jb,Ja,Jc,KW,Jf,Ji,Je],[Jb,Ja,Jc,KW,Jj,Jd,Je],[Jb,Ja,Jc,KW,0xfff5fff5fff5ff00,Jd,Je],[Jb,Ja,Jc,0xf5f5f5f5f5f5a0a0,Jf,Jd,Je],[Jb,Ja,Jc,0xf5f5f5f5ffff0000,Jf,Jd,Je],[Jb,Ja,Jc,QL,Jf,Kl],[Jb,Ja,Jc,QL,Jf,JM,Je],[Jb,Ja,Jc,0xfafa0a0afafa0000,Jf,Jd,Je],[Jb,Ja,Jc,0xfafa0a0affff0000,Jf,Jd,Je],[Jb,Ja,Jc,Yd,Jf,Jt,Je],[Jb,Ja,Jc,0xfafaaaaafafa0000,Jf,Jt,Je],[Jb,Ja,Jc,Xn,Jj,Jd,Je],[Jb,Ja,Jc,JG,ZX,Jf,Jd],[Jb,Ja,Jc,JG,Jf,Jaf],[Jb,Ja,Jc,JG,Jf,Jd,Ko],[Jb,Ja,Jc,JG,Jf,Jd,Km],[Jb,Ja,Jc,JG,Jf,Jd,JaC],[Jb,Ja,Jc,JG,Jf,JM,JW],[Jb,Ja,Jc,JG,Jj,JO,Jd],[Jb,Ja,Jc,JG,Jj,Jd,Jv],[Jb,Ja,Jc,JG,Jj,JM,Je],[Jb,Ja,Jc,0xfafafafa00000a0a,Jf,Jd,Je],[Jb,Ja,Jc,Xo,Jf,Ji,Je],[Jb,Ja,Jc,Xo,Jj,Jd,Je],[Jb,Ja,Jc,0xfafafafa0a0a0000,Jf,Jd,Je],[Jb,Ja,Jc,ZV,Jf,Jd,Je],[Jb,Ja,Jc,ZV,Jf,Jd,Km],[Jb,Ja,Jc,J0,Jf,JM,Je],[Jb,Ja,Jc,Qb,Jf,Jd,Je],[Jb,Ja,Jc,Qb,Jf,Ji,Je],[Jb,Ja,Jc,Qb,Jf,JM,Je],[Jb,Ja,Jc,Qb,Jj,Jd,Je],[Jb,Ja,Jc,Jm,KH,Jd,Je],[Jb,Ja,Jc,Jm,K4,Jd,Je],[Jb,Ja,Jc,Jm,JH,Jd,Je],[Jb,Ja,Jc,Jm,Jj,JM,Je],[Jb,Ja,Jc,ZX,Jf,Jd,Je],[Jb,Ja,Jc,Jf,Jd,Vm,Ko],[Jb,Ja,Jc,Jf,Jd,0xffff0a0af0f00000,Je],[Jb,Ja,Jc,Jf,Jd,JR,0xffffaaaaf0f0f0f0],[Jb,Ja,Jc,Jf,Jd,0xfffff5f50000f0f0,Je],[Jb,Ja,Jc,Jf,Jd,Kl],[Jb,Ja,Jc,Jf,Jd,0xfffffafa00000a0a,Je],[Jb,Ja,Jc,Jf,Jd,Jav,Je],[Jb,Ja,Jc,Jf,Jd,Jaw,Je],[Jb,Ja,Jc,Jf,0xffff0a0a00000a0a,JI,Je],[Jb,Ja,Jc,Jf,Qm,Je,Jg],[Jb,Ja,Jc,Jf,JI,Ko,Jg],[Jb,Ja,Jc,Jf,JI,Jv,Jg],[Jb,Ja,Jc,Jf,J6,JE],[Jb,Ja,Jc,Jf,Jal,Jg],[Jb,Ja,Jc,Jf,JV,Kk,Je],[Jb,Ja,Jc,Jf,Yq,Jt,Je],[Jb,Ja,Jc,Jf,Yq,Jt,Jv],[Jb,Ja,Jc,Jf,Yq,Jo,Km],[Jb,Ja,Jc,Jf,0xffffaaaaf0f00000,Jt,Je],[Jb,Ja,Jc,Jf,Jt,JE],[Jb,Ja,Jc,Jf,Jt,Kl],[Jb,Ja,Jc,Jf,JE,Kk,Jg],[Jb,Ja,Jc,Jf,0xfffff0f0aaaa0000,JS,Je],[Jb,Ja,Jc,Jf,QP,Ji,Jg],[Jb,Ja,Jc,Jf,QP,Jg],[Jb,Ja,Jc,Jf,JS,Kl],[Jb,Ja,Jc,Jf,JS,Km],[Jb,Ja,Jc,Jf,Ji,Xx,Je],[Jb,Ja,Jc,Jf,Ji,KU,Jg],[Jb,Ja,Jc,Jf,Kl,JM],[Jb,Ja,Jc,Jf,Kl,Jg],[Jb,Ja,Jc,Jf,Xx,Je],[Jb,Ja,Jc,Jf,KU,Jg],[Jb,Ja,Jc,Jf,K6,Je,Jg],[Jb,Ja,Jc,Jf,JM,Je],[Jb,Ja,Jc,Jf,JM,Je,JW],[Jb,Ja,Jc,Jf,JM,Jv],[Jb,Ja,Jc,Z4,Jd,J6,Je],[Jb,Ja,Jc,Z4,Jd,Je],[Jb,Ja,Jc,0xff55aa00ff550000,Jt,Je],[Jb,Ja,Jc,0xff55ff550f050000,Jd,Je],[Jb,Ja,Jc,0xff55ff55aa000000,Jd,Km],[Jb,Ja,Jc,Ki,JV,Ji,Je],[Jb,Ja,Jc,Qz,VX,Jd,Je],[Jb,Ja,Jc,Qz,Jd,Ji,Je],[Jb,Ja,Jc,Qz,Ji,Je,Jg],[Jb,Ja,Jc,0xff55ff55ff55f050,Jd,Je],[Jb,Ja,Jc,0xfff0aaa000000000,KH,Jd,Je],[Jb,Ja,Jc,Z9,Jd,Ku,Je],[Jb,Ja,Jc,Z9,Jd,Je],[Jb,Ja,Jc,Xs,Jd,Je],[Jb,Ja,Jc,Xs,Jt,Je],[Jb,Ja,Jc,KH,Jd,JR,Je],[Jb,Ja,Jc,KH,Jd,Je,Jv],[Jb,Ja,Jc,KH,Jd,Je,JW],[Jb,Ja,Jc,KH,Jd,Je,0xfffffffffff0aaa0],[Jb,Ja,Jc,Jaa,Jd,Je],[Jb,Ja,Jc,Jab,Jd,Je],[Jb,Ja,Jc,Jab,Jd,Km],[Jb,Ja,Jc,K4,Jd,Jo,Je],[Jb,Ja,Jc,K4,Jd,Ji,Je],[Jb,Ja,Jc,K4,Jd,0xfffffff0ffffaaa0,Je],[Jb,Ja,Jc,JH,Jae,Jd,Je],[Jb,Ja,Jc,JH,JO,Je],[Jb,Ja,Jc,JH,Jd,Jv],[Jb,Ja,Jc,JH,Jo,Je],[Jb,Ja,Jc,JH,Ji,Je],[Jb,Ja,Jc,0xfff0fff0fff0aaa0,Jd,Je],[Jb,Ja,Jc,Jj,JO,JV,Je],[Jb,Ja,Jc,Jj,JO,Jt,Je],[Jb,Ja,Jc,Jj,Jd,Jag,Je],[Jb,Ja,Jc,Jj,Jd,Vm,Je],[Jb,Ja,Jc,Jj,Jd,Qm,Je],[Jb,Ja,Jc,Jj,Jd,JR,Jv],[Jb,Ja,Jc,Jj,Jd,VY,Je],[Jb,Ja,Jc,Jj,Jd,QP,Je],[Jb,Ja,Jc,Jj,Jd,Kl],[Jb,Ja,Jc,Jj,Jd,Kl,Je],[Jb,Ja,Jc,Jj,Jd,KU,Je],[Jb,Ja,Jc,Jj,JR,Jt,Je],[Jb,Ja,Jc,Jj,JR,Je,Jg],[Jb,Ja,Jc,Jj,Xv,Jo,Je],[Jb,Ja,Jc,Jj,Ku,Je,Jg],[Jb,Ja,Jc,Jj,Jo,Jv,Jg],[Jb,Ja,Jc,Jj,JE,Jg],[Jb,Ja,Jc,Jj,JM,Je],[Jb,Ja,Jc,Jac,Jd,Je,Ko],[Jb,Ja,Jc,Jad,Jd,Je,Jv],[Jb,Ja,Jc,Yn,Jd,QQ,Je],[Jb,Ja,Jc,VX,Jd,Je],[Jb,Ja,Jc,VX,Jd,Je,Jg],[Jb,Ja,Kh,JB,Jd,Je],[Jb,Ja,Kh,JD,Jd,Je],[Jb,Ja,K1,JB,Jf,Jg],[Jb,Ja,K1,JB,Jj,Jd,Je],[Jb,Ja,K1,JB,Ql,Jd,Je],[Jb,Ja,KB,Jf,JV,Je],[Jb,Ja,JB,0xf5fff0faf5fff0fa,Jd,Je],[Jb,Ja,JB,Jf,Jd,Kl],[Jb,Ja,JB,Jf,J6,Je],[Jb,Ja,JB,Jf,JV,Je],[Jb,Ja,JB,Jf,Jt,Je],[Jb,Ja,JB,Jf,JS,Je],[Jb,Ja,JB,Jj,Je,Jg],[Jb,Ja,JB,Ql,Je,Jg],[Jb,Ja,JN,Jj,Jd,Ji,Je],[Jb,Ja,Q0,Jf,Jd,Ji,Je],[Jb,Ja,JD,Jf,Jd,J6,Je],[Jb,Ja,JD,Jf,Jd,JS,Je],[Jb,Ja,JD,Jf,Jam,Je],[Jb,Ja,JD,Jf,JV,Ji,Je],[Jb,Ja,JD,Jf,JS,Je],[Jb,Ja,JD,Jf,Ji,Je,Jg],[Jb,Ja,KW,Jf,Jd,Ji,Je],[Jb,Ja,KW,Jf,Ji,Je,Jg],[Jb,Ja,Vk,Jf,Jd,J6,Je],[Jb,Ja,Vk,Jf,Ji,Je,Jg],[Jb,Ja,ZU,J0,Jj,Jd,Je],[Jb,Ja,Xn,Vl,Jj,Jd,Je],[Jb,Ja,JG,J0,Jj,Jd,Je],[Jb,Ja,JG,Jj,Jd,Ji,Je],[Jb,Ja,JG,Jj,Jd,Je,JW],[Jb,Ja,J0,Jj,JO,Jd,Je],[Jb,Ja,J0,Jj,Jd,Je,Jg],[Jb,Ja,VV,Jj,Jd,Je,Jg],[Jb,Ja,Jm,Jj,Ji,Je,Jg],[Jb,Ja,KH,Jd,Ji,Je],[Jb,Ja,K4,Jd,Ji,Je],[Jb,Ja,JH,Jd,Ji,Je],[Jb,Ja,JH,Ji,Je,Jg],[Jb,Ja,Jj,Jd,K5,Ji,Je],[Jb,Ja,Jj,Jd,JR,Ji,Je],[Jb,Ja,Jj,Jd,JR,K6,Je],[Jb,Ja,Jj,Jd,Jo,K6,Je],[Jb,Ja,Jj,Jd,JE,Kk,Je],[Jb,Ja,Jj,Jd,QP,Ji,Je],[Jb,Ja,Jj,Jd,Ji,Yr,Je],[Jb,Ja,Jj,Jd,Ji,Kl],[Jb,Ja,Jj,Jd,Ji,Kl,Je],[Jb,Ja,Jj,Jd,Ji,KU,Je],[Jb,Ja,Jj,Jd,K6,Je],[Jb,Ja,Jj,Jd,Vy,Je],[Jb,Ja,Jj,JI,Ji,Je],[Jb,Ja,Jj,J6,Ji,Je],[Jb,Ja,Jj,JV,Ji,Je],[Jb,Ja,Jj,Jt,Ji,Je],[Jb,Ja,Jj,Jt,Vy,Je],[Jb,Ja,Jj,JE,JS,Ji,Je],[Jb,Ja,Jj,JE,Ji,Je,Jg],[Jb,Ja,Jj,JE,Ji,Jg],[Jb,Ja,Jj,QO,Ji,Je],[Jb,Ja,Jj,Kk,Je,Jg],[Jb,Ja,Jj,Ji,Jv,Jg],[Qw,Ja,Jc,Jf,Jd,JR],[Qw,Ja,Jc,Jf,Jt,Je],[JU,Ja,Jc,Jm,Jf,Jd,Je],[JU,Ja,Jc,Jm,Jf,Jd,Jg],[KA,Ja,Jc,Kh,Jd,Je],[KA,Ja,Jc,Jm,Jj,Jd,Je],[QF,Ja,Jc,Jf,Jt,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 339) (nx := stop_x_5) (decHints stop_P 2807 [0x13df96ff0dfa73df,0xfd91df1318fd3f24,0xdf620bd0df10db6b,0xdf702dfbd0df1bd0,0xd1fd2fc6f4825bd0,0xb62890f51ff6f13f,0xffb220fcaf12121f,0xf30fd92df892df90,0x2df7bb7190f01a2d,0x92f30f3e1df0fb32,0xf890f05a2f83d28f,0x13df811df8cd003d,0x6f646f623dfa2f98,0x931df1b1f92f40f5,0x2b12bd0f32d9f9d1,0xf40f1363631fdc1f,0x9f953df40f3fd29c,0x1becf40f4b28c1fd,0x0d0f80b1f273df30,0x25f313b6f94f94f8,0xff92dfe0f2f21df1,0x4fe0f017e0f0f21d,0x3a0f1b2f580a4f2a,0x0f0232313c2f150f,0xb2f302cfc2f3a0f5,0x20f21dfa4f3f21df,0x3a20232a125ba1a1,0x03f2b12b3c6fd2f6,0x01712b0d1ff2fb4f,0x9b09b121323e2f01,0xf2055f203239b35c,0x0cf713df8fb0dff0,0x3113f2b1e9f02020,0xdff1f08d0df01f9b,0x3d9b1217b20f08d0,0x9e1f89b0231f11f8,0x9821f9bcdf1f823f,0x07b07b23f07b900f,0x37baa0df7ab39b02,0x30e63df3811f039b,0x29b205020202139b,0x21219b29b5239b30,0x0232120953df2121,0xc4f1021e6f33f323,0x20f382df0cd0df10,0xf81fcd0dfc4f0d4f,0x0f7f41c0df2e4f43,0x0df43f043f23d41f,0xd0df52cd53fdd0cd,0xcd0df0cd0df53f0c,0x1fe1f8d0df41f030,0x8d0df0a2025b205f,0x08f6f080810201a0,0x3f73f682df6f82df,0x92df63f07f092df6,0xf4f27f8c92df87f2,0x51f86792df63f05f,0x3f07fde2df952df1,0xf9f7b233df0af8b7,0xc4f1af7b2af0af8b,0x4fa43df00afa33df,0xdf17f50703df5c2f,0x9d0df05ff52dfe53,0x3df1b27f1afc53df,0x9bf4f1b17f273fd5,0xab1ba205f27f2af5,0xaf280394f05f07f2,0x762df4af2562df83,0xf83f15f61490df10,0xdf18b1b18183f883,0x818b47f47f37f6a2,0xdf137f060852df10,0x1cb0df83f13d0c62,0x490df15f060cb0df,0x1df1490df0490df1,0x447f10c1dfa3f10c,0x1aa3f612108b1041,0xf93f68bdd0df07b0,0x93f010131df6131d,0x12101810e71df102,0x053df1601a5af11b,0xf074f121bb0df15f,0x1df69b1df174f174,0x0df7f0df18e2f19b,0x5c6d1df5af93f11f,0x10616d1df66d1df1,0xf025f771df010608,0x218620201a60f70d,0xdb25c372df08b9d3,0xcec1df1621a121a1,0x261ec1df6ec1df15,0xc81a13125bab5b20,0xf35c5b5c572df5b5,0x12dc0df472df672d,0x26af57f06b057f1a,0xf057f6af3d2490df,0xf374f074f5b29d0d,0xdf35f35ff2f6af7a,0x9c72df051861ba72,0x20f51f8924212121,0x52df09d91dff9f09,0x1df8b952dfa71df8,0x4fd72df78b78b7a7,0x2f382dfaafbc2dfd,0xe0f67fb3f67fb3f0,0x0f182df2db502df2,0x83f701df03d720f3,0x2fcb0df0af08af21,0x3fbaf277f9bf9af0,0xf45fb3f21490df17,0x4582df45fc3f701d,0x77f02faafbaf6291,0xf20f7d92df20f07f,0x3f20f02f163f701d,0xaf992df67f701dfc,0x7f701df20fe92df8,0x92df45f692dfc3f5,0xe2df949e82dfcaf4,0xff82df9092df294d,0x252703df7d72dfe6,0x0f87f92a87f192df,0x2dfe82df692df949,0x2dfcaf20f182df99,0xafa92df3cf1af008,0xe33df131dfa92df2,0x2dfdaf0dd0dfdaf0,0xf16cf74f0e71dff5,0x53df29af17cf5cb3,0x82df2943df032100,0x43dfc53df8d53df5,0x8126c92df682df2a,0xbb0df20ff4f02f10,0x7f892df867f074f0,0xf027f05fbaf117f7,0x3df17f0dfa92df20,0x7fdcf06bdaf20f76,0xf8e92dfd92df45f8,0xff92df0771df592d,0xa2df210a2df80a2d,0x7f08b55f1a2df1b1,0xf04a2df5a2df7973,0xd65f3d5a09073a2d,0xeafeaf65f70300fc,0x631275f75ffc47f1,0xb1a1231323d12313,0xa2df9d91df133df8,0xfea2df0101852dfb,0x2df95a2dfa7f3a2d,0xb2df4a2df068b00b,0x0a7f97f0b2df7960,0x62dfa71df8bfa2df,0x8ba71df5b2df78bc,0xf85f78be4f6b2df7,0xb7f021df5eb2df43,0xdf5bb2dfb7fab2df,0xf12fbb2df95f30f1,0x59e1dff70df95f81,0xd3db20bf1bfae1df,0xf23bf70df3b20bfa,0x275122df323bb91d,0x2bb3fb1bfad232cb,0x6b422df72db585f7,0xdfe5fdb202730bf7,0x004fc7f2bff7f8d2,0xf9913dfa8f91fb7f,0x3bfc5f0cf163df2b,0x3dfac91f5214fa9f,0x23bf02743df039a1,0x7f0522d1219bccf0,0x2bb3f1c8f2b1a5f6,0xd7f5280df06afd7f,0x2dfd7fa5f05280df,0x13a4f0a5f791df8c,0x2d2b9c2df082df12,0xdf52e7f182df12d1,0x92fe7f28a1df28a1,0xdf5b2dfbc2df18f4,0xd0bf20f763df76b2,0x38f1ab2dfd91df13,0x26f0df3dbb2df20f,0xdf806faa0dfcc2df,0x213df2bf4bf92cc2,0x3dffbffc2dfec2df,0x80d2dfb8ffc2df11,0x53d113df834211df,0x490df08bd5f616bf,0x3df5bf8af138f210,0xdf1015bf2ec2df21,0x13dfcb0dff7f0382,0x3d0a2df1218b4bf3,0x2f8d2dfaaf104f01,0xf13215f08f3bc5f0,0x1b23df2b46f7bf77,0xc3f472df08f2b9af,0xdf04111df6d0df3d,0x0f0c7fec2df7c9c0,0x582df1e2df9c0dff,0x0df3bfb5f3afabf2,0xf11fcd2df6d2df9c,0x4d2df043f03df865,0x2df562dfc23df41f,0xdf7bfe5febf41fdd,0xf490df12713df4d2,0xd2df45fe3fd7f2b5,0xaaf1004f10813df6,0x63df913df89d2df0,0x263df913df8d2df1,0x2f104f2df109d2df,0xccfa13df8bd2df00,0x2df563df423dfc5f,0xfb13df803d20f1bd,0xfcd2df7bf19fc13d,0xfe13df3d0fbfbb0d,0xffc2df3d6e0df056,0x0dfe23df5bf36fa5,0x3d6e0df3dcc2df6e,0xb0df10cb0dfdd2df,0x08b0d2dfcb0df01c,0xf18bf0e2df0cb0df,0xdfe3f20f12dbc02d,0xafb81df973df1b81,0x2dfe3f572df8bf19,0x0eaf1e5f02b9bf1e,0xa8f14023b4d5f02b,0xb8fb8f0e2dfe5f6c,0x0df323dfe3f223df,0x4af07c3026d0df28,0x6f3dc03dfbb0df03,0x208b62d3fe03df02,0xcaf1014040404040,0xf181f2b0328f028f,0xf5f83f5fe82df181,0x80df81f10281f63b,0xdf791dfae2dfac92,0xdfbe2dfae2df2ae2,0xce2df92be2df8ef2,0xf2df611df0611df2,0xbfdb21ff3f192df1,0x0df85f7285f1ab2b,0x60895f1081bf07dd,0x12f04f0eb2dfa38f,0xb34f2df028b2df02,0x94f13df92b919739,0x0cbf47c9280dffaf,0xf3b2df27c032b2df,0x2df8b91f848f712d,0x16f22fba2df8b01b,0x3f7f2df23f58f4bf,0xbf2df254bfce2df5,0x06f520f6f78f98f8,0x825282528ef2dfac,0xee2df2dbf52803df,0x03dfd91df9f2dfac,0xdf7f2dfa03df27c2,0xfb87f0a03df28303,0xf0aa1df84a1dfdbf,0x52b03df14f82aa1d,0xdf78f8a5a1df68f8,0x2303df558f00f203,0xdf203df8c0df8f3f,0xdf303dfbbf48fbe2,0x8f25285b2f68fcc2,0x222f933f25a72df8,0x1df8711df1f2df25,0x16f9f0df98f82871,0xf0211df5258a03df,0xdf492dfe03df211d,0x1df826fac231fc03,0x2df013df111df011,0x2113df49b13df859,0xbf9c13dfa8f49b8f,0xf713df8613dffbfe,0xdf9692df223df0b6,0x0ff03df323df0313,0xbfd11dfebfe13df0,0x491a2fe13df901fc,0x09f50323df9223df,0x2df1010cf0102081,0x11cfaf5f0623df89,0xbf36f2d036f992df,0xf327c03963df66f6,0x8bd5f108b28f3de7,0xf620f0df108b08b0,0x3df1f8f74f020f0d,0xb81df09f5c105c92,0x7c0323b63df01010,0x103d09c2df3848f2,0x92dfa3f15c46f46f,0xdf7c2dfe92df56fd,0xf03df5c26246fe23,0x2dfc23dfe23df56f,0xdff70df2cf125ff9,0x38280df771df2280,0x04b9b29b4b9b12cf,0x8b0a08b03139b05c,0x33df01bb1df07b10,0xf078b08b6a2df01d,0x1df433df733df11c,0xf16633df272df1d0,0x31ab1ab1ab1212d8,0xa2313131a5b12121,0xba23121ad9f3ab23,0xf8b08b01aa0fb1f5,0x6a0df03cf8b0833d,0x7b17b36bf05c08b0,0x1df08b08b08b68b1,0xdf6c33df372df1f3,0x33df8b022f18bf33,0x5f18b07e33df8b0c,0x8b0d5f108b018b0d,0x43df01e9f08b66f0,0xf0daf71071075f12,0x1343df06e8f07193,0xb043df16f0fc08b0,0x31df7f2df7243df8,0x31dfe8f070243df1,0x0dd0df58f143df01,0x201212e8f07dd0df,0x210e71df9f2df020,0x21266faa2df12020,0x2290df6290df6250,0x3b15b325b05c15c1,0x04cf2b15cfbcf021,0xf0163df5cf504cf5,0x3df5cf743df4cfcc,0xcf1dcf3b02d02d84,0x670df763df943dfd,0x62d20202121db202,0x609f7cf833df1212,0xb53dfc33df3c72df,0x05c05cecfecf0fcf,0x15c1870dffcf09f8,0x62df01e2df255c02,0x5c201df8bf88f038,0xf0e63df5bb9f45c0,0x3cf9bfdb6cf5333d,0x9f5b1312b31e33df,0xb31db20207f1df21,0x715af24f029f1322,0x1290df013cc1df2b,0x73df433df1273df7,0x1dc1df6313131303,0xe01df6953dfdc1df,0xfd8f1e01df923df1,0x72f473dff8f7afac,0xe31df1e31df573df,0x672dfb53dff33df1,0x8b1df2773dfc43df,0x3df02040128b1df0,0x0290df2040205c67,0xdf01201d6f6bb0df,0x1df83101df201873,0x1df34380411df241,0x61df343153df2366,0x43dfc63df38cf236,0x7040323403891f80,0xf07b0453df870402,0xf74d2df653df02ab,0x753df2080d63df82,0x3df0230143df77c0,0xf78c2df76f3b5f75,0x53df730fe1df6d2d,0x153df3213f19f028,0x2453df31b703df32,0x1f3cc1df23a23707,0x633df803dfc1f32c,0x6f473df8cf3acf20,0x3dfe5f98f9cf13f7,0x53df243dfa03df65,0x3d7facf74fdbf327,0x03f853df374f29f0,0x308fb53df5cbf2df,0xf2a33df7b573df31,0xdf26ba2a427b343d,0x91a2aed0df26b873,0xbcf0cb063df01010,0xa263df01063df05d,0xdf01020a012121a2,0x4f05d05d02021563,0x0814f08bcfc5f081,0x63df08063dfbd2df,0x192b763dfdcf8324,0x316b16b192bbb0df,0xf50f20335ffcf00c,0xf5b2963df329573d,0x323d41dfe3f2b63d,0xcdcd2df0207b0208,0x2df762df48f082f3,0xf5fd2720303038dd,0x0324f29f7bb2c63d,0xfd0f30c2fd0f3a23,0xdfa0733dfb03dfc2,0xa2afd473df3a2373,0x303a2721b3240f30,0x05bb0df3bb0df06f,0xb23232305c232323,0x8f30d1f71f040f33,0x74f3a5f373df74f6,0xdf8003dfbb3b4f03,0x0878f07dbbd2f623,0x3df29fd63df087bf,0x0dfe8f03d7f0df30,0xff1df3103124f77f,0x315b013df8ff1df1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1170 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[Ys,Jb,Ja,Jc,Jm,Jf,Jd,Je],[Ka,Jy,Jh,Jb,Ja,Jc,Jf,Jd],[Ka,Jy,Jb,Ja,Jj,Jd,Je],[Ka,J4,Jb,Ja,Jc,Jf,Jd,Je],[Ka,Jl,Jh,Ja,Jc,Jd,Je],[Ka,Jh,KE,Jb,Ja,Jc,Jf,Jd],[Ka,Jh,Ja,Jc,JD,Jf,Jd,Je],[Ka,Jh,Ja,Jc,Ki,Jd,Je],[Ka,Jh,Ja,Jc,Jj,Jd,Je],[Ka,Jb,Ja,Jc,Kh,Jd,Je],[Ka,Jb,Ja,Jc,Jf,Jd,JE],[Ka,Jb,Ja,Jc,Jf,JS,Je],[Ka,Jb,Ja,Jj,Jd,Ji,Je],[Qd,Jh,Js,Jb,Ja,Jc,Jf,Jd],[Qd,Js,Jb,Ja,Jc,Jf,Jt,Je],[Qd,Jb,Ja,Jc,Jf,Jd,JR],[Qd,Jb,Ja,Jc,Jf,Jt,Je],[KF,J4,Jb,Ja,Jc,Jf,Jd,Je],[KF,Jl,Jb,Ja,Jc,Jd,Je],[KF,KC,Jb,Ja,Jc,Jd,Je],[KF,KD,Jb,Ja,Jc,Jf,Jd],[KF,Jk,Jb,Ja,Jc,Jf,Jd,Je],[KF,JA,Jb,Ja,Jc,Jf,Jd],[KF,Jh,Jb,Ja,Jc,Jf,Jd],[KF,Jh,Ja,Jc,Jm,Jf,Jd],[KF,Jb,Ja,Jc,Jm,Jj,Jd,Je],[KF,Jb,Ja,Jc,Jj,Jd,Je],[Jp,Qo,Jb,Ja,Jc,Jf,Ji,Je],[Jp,KN,Jb,Ja,Jc,Jf,Ji,Je],[Jp,KN,Jb,Ja,Jc,Jf,Je],[Jp,Ke,Jb,Ja,Jc,Jf,Je],[Jp,Jq,Jl,Jb,Ja,Jc,Je],[Jp,Jq,Jk,Jb,Ja,Jc,Jf,Je],[Jp,Jq,Jb,Ja,Jc,Jj,Je],[Jp,JF,Jk,Jb,Ja,Jc,Jd,Je],[Jp,Jl,Jk,Jb,Ja,Jc,Jd,Je],[Jp,Jl,JA,Jb,Ja,Jc,Jd,Je],[Jp,Jl,Js,Jb,Ja,Jc,Jd,Je],[Jp,Jl,Jb,Ja,Jc,Jo,Je],[Jp,Jl,Jb,Ja,Jc,Ji,Je],[Jp,KO,Jb,Ja,Jc,Jo,Je],[Jp,Vb,Jb,Ja,Jc,Jf,Jd,Je],[Jp,Jk,Jh,Ja,Jc,Jf,Jd,Je],[Jp,Jk,Js,Ja,Jc,Jf,Jd,Je],[Jp,Jk,Jb,Ja,Jc,Jf,JI,Je],[Jp,Jk,Jb,Ja,Jc,Jf,Jo,Je],[Jp,Jk,Jb,Ja,Jc,Jf,Ji,Je],[Jp,Jk,Jb,Ja,Jc,Jj,Jd,Je],[Jp,Jk,Jb,Ja,Jf,Ji,Je],[Jp,VH,Jb,Ja,Jc,Jf,Jd,Je],[Jp,J7,Jb,Ja,Jc,Jf,Jo,Je],[Jp,J7,Jb,Ja,Jc,Jf,Je],[Jp,J8,Jb,Jc,Jf,Jd,Je],[Jp,J2,Jb,Ja,Jc,Jf,Ji,Je],[Jp,J2,Jb,Ja,Jc,Jf,Je],[Jp,Jh,Jb,Ja,Jc,Jf,Ji,Je],[Jp,Jh,Jb,Ja,Jc,Jj,Jd,Je],[Jp,JX,Jb,Ja,Jc,Jf,Jo,Je],[Jp,JX,Jb,Ja,Jf,Ji,Je],[Jp,Jn,Jb,Ja,Jc,Jd,Je],[Jp,J9,Jb,Ja,Jc,Jf,Ji,Je],[Jp,Js,Jb,Ja,Kc,Jc,Jf,Jd],[Jp,Js,Jb,Ja,Jc,Jf,Jt,Je],[Jp,Js,Jb,Ja,Jc,Jf,Ji,Je],[Jp,Js,Jb,Ja,Jc,Jj,Jd,Je],[Jp,Js,Ja,Jc,Jm,Jf,Jd,Je],[Jp,Jb,Ja,QH,Jc,Jf,Jo,Je],[Jp,Jb,Ja,Jc,Kh,Jd,Je],[Jp,Jb,Ja,Jc,JN,Jf,Jd,Je],[Jp,Jb,Ja,Jc,JD,Jf,Jd,Je],[Jp,Jb,Ja,Jc,JG,Jf,Jd],[Jp,Jb,Ja,Jc,JG,Jf,Jd,Je],[Jp,Jb,Ja,Jc,J0,Jf,Jd,Je],[Jp,Jb,Ja,Jc,Jm,Jf,Ji,Je],[Jp,Jb,Ja,Jc,Jm,Jj,Jd,Je],[Jp,Jb,Ja,Jc,Jf,JI,Je],[Jp,Jb,Ja,Jc,Jf,Vn,Je],[Jp,Jb,Ja,Jc,Jf,QN,Je],[Jp,Jb,Ja,Jc,Jf,JR,Je],[Jp,Jb,Ja,Jc,Jf,Jt,Je],[Jp,Jb,Ja,Jc,Jf,JE,Ji,Je],[Jp,Jb,Ja,Jc,Jf,JE,Je],[Jp,Jb,Ja,Jc,Jf,JS,Je],[Jp,Jb,Ja,Jc,Jf,Ji,Kd,Je],[Jp,Jb,Ja,Jc,Jf,Kd,Je],[Jp,Jb,Ja,Jc,Jj,Jo,Je],[Jp,Jb,Ja,Jc,Jj,Ji,Je],[Jp,Jb,Ja,Jj,Ji,Je],[Q6,Jk,Jb,Ja,Jc,Jf,Jd,Je],[Q6,Jb,Ja,Jc,Jf,Jd,JI,Je],[4294942880,Jb,Ja,Jc,Jf,Jd,QN,Je],[KL,Ke,Jb,Ja,Jc,Jf,Jd],[KL,Jl,Jb,Ja,Jc,Jd,Je],[KL,KO,Jb,Ja,Jc,Jd,Je],[KL,Jk,Jb,Ja,Jc,Jf,Jd,Je],[KL,J7,Jb,Ja,Jc,Jf,Jd,Je],[KL,Jh,Jb,Ja,Jc,Jf,Jd],[KL,Jb,Ja,Kc,Jc,Jf,Jd],[KL,Jb,Ja,Jc,Jf,Jo,Jg],[KL,Jb,Ja,Jc,Jj,Jd,Jo,Je],[KL,Jb,Ja,Jc,Jj,Jd,Je],[JY,Qo,Jb,Ja,Jc,Jf,Jd,Je],[JY,KN,Jb,Ja,Jc,Jf,Jd],[JY,Jl,Jb,Ja,Jc,Jd,Ji,Je],[JY,Jl,Jb,Ja,Jc,Jd,Je],[JY,Jk,Jb,Ja,Jc,Jf,Jd,Je],[JY,Jk,Jb,Ja,Jf,Jd,Ji,Je],[JY,JA,Jb,Ja,Jc,Jf,Jd],[JY,J2,Jb,Ja,Jc,Jf,Jd,Je],[JY,JX,Jb,Ja,Jf,Jd,Ji,Je],[JY,J9,Jb,Ja,Jc,Jf,Jd,Je],[JY,Js,Jb,Ja,Jc,Jf,Jd],[JY,Jb,Ja,Jc,Jm,Jf,Jd,Je],[JY,Jb,Ja,Jc,Jf,Jd,Kd,Je],[JY,Jb,Ja,Jc,Jf,Ji,Jg],[JY,Jb,Ja,Jc,Jj,Jd,Ji,Je],[JY,Jb,Ja,Jc,Jj,Jd,Je],[JY,Jb,Ja,Jj,Jd,Ji,Je],[K7,Jb,Ja,Jc,Jm,Jf,Jd],[K7,Jb,Ja,Jc,Jf,Jd],[K7,Jb,Ja,Jc,Jf,Jd,Jo],[K7,Jb,Ja,Jc,Jf,Jd,Ji],[K7,Jb,Ja,Jc,Jf,Jd,Kd],[0x0000050500000000,Jb,Ja,Jc,Jf,Jd,Je],[Qo,J2,Ja,Jc,Jf,Jd,Je],[Qo,Jb,Ja,Jc,Jf,Jd,JE,Je],[Qo,Jb,Ja,Jj,Jd,Ji,Je],[0x00000a0a0000aaaa,Jb,Ja,Jc,Jf,JS,Je],[KN,Jl,Jb,Ja,Jc,Jd,Je],[KN,Jb,Ja,VR,Jc,Jf,Je],[KN,Jb,Ja,Jc,Jf,Jd,JE],[KN,Jb,Ja,Jc,Jf,J6,Je],[KN,Jb,Ja,Jc,Jf,JS,Je],[KN,Jb,Ja,Jc,Jf,Je,Jg],[KN,Jb,Ja,Jc,Jj,Jd,Je],[KN,Jb,Ja,Jj,Jd,Ji,Je],[0x00000f0f00000a0a,Jb,Ja,Jc,Jf,Jd,Je],[Yw,J7,Jb,Ja,Jf,Jd,Je],[VA,Js,Jb,Ja,Jc,Jf,Jt,Je],[VA,Jb,Ja,Jc,Jf,Jt,Je],[Yx,Jb,Ja,Jc,Jf,Jd,JR,Je],[Ke,Jl,Jb,Ja,Jc,Jd,Je],[Ke,KO,Jb,Ja,Jc,Jd,Je],[Ke,Jk,Jh,Ja,Jc,Jf,Jd,Je],[Ke,Jk,Jb,Ja,Jc,Jf,Jd,Je],[Ke,Jh,Jb,Ja,Jc,Jf,Jg],[Ke,Jh,Jb,Ja,Jc,Jj,Jd,Je],[Ke,Kz,Jb,Ja,Jc,Jf,Je],[Ke,Jb,Ja,Jc,JD,Jf,Jd,Je],[Ke,Jb,Ja,Jc,Jf,Jd,JR],[Ke,Jb,Ja,Jc,Jf,JV,Je],[Ke,Jb,Ja,Jc,Jf,Jt,Je],[Ke,Jb,Ja,Jc,Jf,Je,Jg],[Ke,Jb,Ja,Jc,0xff00ff55ff00ff00,Jd,Je],[Ke,Jb,Ja,Jc,Ki,Jd,Je],[Ke,Jb,Ja,Jc,Jj,Jd,Je],[0x0000555500005050,Jb,Ja,Jc,Jf,Jd,Je],[0x00005f5f00000000,Jb,Ja,Jc,Jf,Jd,Je],[0x0000a0a0f0f0f0f0,Jb,Ja,Jc,Jf,Jd,K5,Je],[Jx,Jy,Jb,Ja,Jj,Jd,Je],[Jx,Jq,Jl,Jb,Ja,Jc,Jd,Je],[Jx,Qe,Jb,Ja,Jc,Jf,Je],[Jx,Jl,Jh,Ja,Jc,Jd,Je],[Jx,Jl,Jb,Ja,Jc,Jd,Je,Jg],[Jx,J2,Ja,Jc,Jf,Jd,Je],[Jx,JT,Ja,Jc,Jf,Jd,Je],[Jx,Jb,QG,Jc,Jf,Jd,Je],[Jx,Jb,Jr,Jc,Jf,Jd,Je],[Jx,Jb,Ja,Jc,Kh,Jd,Je],[Jx,Jb,Ja,Jc,JG,Jf,Jd,Je],[Jx,Jb,Ja,Jc,Jf,Jd,Xu,Je],[Jx,Jb,Ja,Jc,Jf,Jd,JR,Je],[Jx,Jb,Ja,Jc,Jf,Jd,JE,Je],[Jx,Jb,Ja,Jc,Jf,JS,Je],[Jx,Jb,Ja,Jj,Jd,Ji,Je],[Jx,Qw,Ja,Jc,Jf,Jd,Je],[Jx,QF,Ja,Jc,Jf,Jd,Je],[YB,Jb,Ja,Jc,Jf,Jd,Je],[YB,Qw,Ja,Jc,Jf,Jd,Je],[YC,Jh,Ja,Jc,Jf,Jd,Je],[0x0000aaaaf0f0fafa,Jb,Ja,Jc,Jf,Jd,Je],[0x0000afaf00000000,Jb,Ja,Jc,Jf,Jd,Je],[0x0000afaf0000aaaa,Jb,Ja,Jc,Jf,Jd,Je],[Jy,Jq,Jk,Jb,Ja,Jf,Jd,Je],[Jy,Jq,Jh,Jb,Ja,Jc,Jf,Jd],[Jy,Jq,Jb,Ja,Jj,Jd,Je],[Jy,Qp,Jb,Ja,Jc,Jf,Je],[Jy,Jk,Jh,Jb,Ja,Jf,Jd,Je],[Jy,Jk,Jh,Ja,Jf,Jd,Je],[Jy,Jk,Js,Ja,Jf,Jd,Je],[Jy,Jk,Jb,Ja,JN,Jf,Jd,Je],[Jy,Jk,Jb,Ja,Jf,Jd,JI,Je],[Jy,Jk,Jb,Ja,Jf,Jd,Jo,Je],[Jy,Jk,Jb,Ja,Jf,Jd,Je,Ko],[Jy,Jk,Jb,Ja,Jf,Jd,Je,Jv],[Jy,Jk,Jb,Ja,Jf,Jd,Je,Jg],[Jy,J7,Jb,Ja,Jf,Jd,Je],[Jy,Ky,Jb,Ja,Jf,Jd,Je],[Jy,KP,Jb,Ja,Jf,Jd,Je],[Jy,Kv,Js,Jb,Ja,Jc,Jf,Je],[Jy,Jh,Js,Jb,Ja,Jc,Jf,Jd],[Jy,Jh,Jb,Ja,Jc,Jf,Jd,Jg],[Jy,Jh,Jb,Ja,JD,Jf,Jd,Je],[Jy,Jh,Jb,Ja,Jj,Jd,Je],[Jy,JT,Jb,Ja,Jc,Jf,Jd,Je],[Jy,Jn,Jb,Ja,Jd,Je],[Jy,Js,Jb,Ja,Jc,Jf,Jd,Jv],[Jy,Js,Jb,Ja,Jc,Jf,Jt,Je],[Jy,Js,Jb,Ja,Jj,Jd,Je],[Jy,J5,Jb,Ja,Jc,Jf,Jd,Je],[Jy,Jb,Jr,Jc,Jf,Jd,Je],[Jy,Jb,Ja,Jc,Jf,Jd,K5,Je],[Jy,Jb,Ja,Jc,Jf,Jd,JR,Je],[Jy,Jb,Ja,Jc,Jf,Jt,Je],[Jy,Jb,Ja,Qy,Jf,Jd,Je],[Jy,Jb,Ja,JD,Jf,Jd,Je],[Jy,Jb,Ja,Jj,Jd,Jo,Je],[Jy,Jb,Ja,Jj,Jd,Je,Jv],[Jy,Jb,Ja,Jj,Jd,Je,Jg],[YE,Jb,Ja,Jc,Jf,Jd,Je],[0x0000f0f0aaaafafa,Jb,Ja,Jc,Jf,Jd,Je],[XA,Jk,Jb,Ja,Jc,Jf,Jd,Je],[XA,Jb,Ja,Jc,Jf,Jd,Je],[QB,Jh,Jb,Ja,Jc,Jf,Jd,Je],[QB,Jb,Ja,Jc,JD,Jf,Jd,Je],[QB,Jb,Ja,Jc,Jf,Jd,Je],[0x0000fafa00000000,Jb,Ja,Jc,Jf,Jd,Je],[0x0000fafa0000aaaa,Jb,Ja,Jc,Jf,Jd,Je],[Q7,Js,Jb,Ja,Jc,Jf,Jd,Je],[Q7,Jb,Ja,Jc,J0,Jf,Jd,Je],[Q7,Jb,Ja,Jc,Jf,Jd,Je],[J4,Jq,Jb,Ja,Jc,Jf,Je],[J4,Jl,Jb,Ja,Jc,Jd,Je],[J4,KC,Jb,Ja,Jc,Jd,Je],[J4,YS,Jb,Ja,Jc,Jf,Je],[J4,Jk,Jb,Ja,Jc,Jf,Jd,Je],[J4,Jk,Jb,Ja,Jf,Jd,Je],[J4,Ju,Jb,Ja,Jc,Jf,Je],[J4,JA,Jb,Ja,Jc,Jf,Jd,Je],[J4,JQ,Jb,Ja,Jc,Jf,Je],[J4,JX,Jb,Ja,Jf,Jd,Je],[J4,Js,Jb,Ja,Jc,Jf,Jd,Je],[J4,Js,Ja,Jc,Jm,Jf,Jd,Je],[J4,Jb,Ja,Jc,JG,Jf,Jd,Je],[J4,Jb,Ja,Jc,Jm,Jj,Jd,Je],[J4,Jb,Ja,Jc,Jf,JO,Je],[J4,Jb,Ja,Jc,Jf,Jd,Je,JW],[J4,Jb,Ja,Jc,Jf,Jo,Je],[J4,Jb,Ja,Jc,Jf,Ji,Je],[J4,Jb,Ja,Jc,Jf,Kd,Je],[J4,Jb,Ja,Jc,Jj,Jd,Je],[XB,Jb,Ja,Jc,Jf,Jd,Je],[Jq,JF,Jk,Jb,Ja,Jc,Jd,Je],[Jq,Jl,Jk,Jb,Ja,Jc,Jd,Je],[Jq,Jl,Jh,Jb,Ja,Jc,Jd],[Jq,Jl,Jb,Ja,Jc,Jd,Ji,Je],[Jq,Jl,Jb,Ja,Jc,Jd,Jv],[Jq,Jl,Jb,Ja,Jc,Je,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1170) (nx := stop_x_6) (decHints stop_P 2208 [0xd5b6016df219b6df,0x04d04b79b02c7f09,0x1014653df1609b07,0xdf1292f1e4df0104,0x1410147e4df144e4,0x0a2f48e4df184df7,0x210124d121212152,0x61df017171307121,0x91df127202020203,0x985dfb1f01494dfd,0xb1f01475dfd91df1,0xdf44fcc1df2b6df1,0x03cc1dfb16df0cc1,0x5df3ec5c403b6df1,0x13b1f05c033b344b,0x0604d04d014d6363,0x84d581df14d02c1f,0x1581df4d581df9d1,0xea3df162581dfd0f,0x02fd104d14b2120a,0x81dfc1ffd101201a,0x81df1a81df6140fa,0xf4b24bd0f94f1fda,0xd0204da4d0294fe0,0x2df0240f04db6f04,0xf0dafb2f6592df69,0x12b060c92df101a0,0xf01f52df2b1a7f67,0x23df0818106b8f50,0x0750f08323df0812,0x536f2923df878d2f,0x943dfc6f8e2f21f6,0xb03fd1f6fb743df2,0x64810f0f2acf1216,0xfb1df1fb1df08181,0x0df06b87d858b4f1,0x103ffb1d0df8fb1d,0x1df081816101d0df,0x14df01f1da1df0da,0x97d3dfae3df027fe,0xf04b2114df11f10f,0xf11c8021e2f1b231,0x3fe1f7018050024d,0xb5314df2124df1b3,0xf3b3df33f21f47f1,0xb5f0df7560df904d,0xf1b5f0df1b18c6f1,0xf11f31ff1f123f03,0x1b18180212105f0d,0xf2f1b1de0df0301f,0xe0dfb4f1b1de0df1,0xbad2654df71bc4fd,0xfbe12df7adb54dff,0x081c7e6fad7add4f,0x101751df143f6f1f,0x4f751dfe1f1751df,0x0fb5af64fae4df1e,0xb4dfbe4df53f11f1,0xf50f0952dffb7c99,0x71b7bb711b8d4f53,0x3e1df763e1df8e6f,0xa15df2715df871fb,0x58435df287c0df28,0xdf8f6f07c0df80d8,0xf863f21f852df7c0,0xdfd2ff9f851f7c0d,0xa85df0af23f67565,0xff85df6c85df73f3,0x95df107f31f41f83,0xf07f015f7a3f4b23,0x6df61b80d5df4b6d,0xb8fb671dfe75df6b,0x18fb671df6671df6,0x213e1df8b0f8f5df,0x831dfc2f685af929,0x1df6831df006df62,0x62df17ff4f605f83,0xb24b2862df816df7,0xb1a06df0683fa3f4,0xdff4f0931df825f1,0x52dfb06df20527b6,0xdf2005f93f1b25f8,0xd0df3126df1b27d0,0x1b47f7d0dfd1f1b7,0xbb72767151e9f1b1,0xb1041070fbd12df7,0x20210104afc62df2,0xf83f15f06f0f0103,0x10272df3613f03d6,0xf10171771f82fbb0,0x0773f1fb0157d75d,0x372df01af436df13,0xdf1836df603af81b,0x93f2af1931df1931,0x3a66df82562df11b,0xf0ee0df863fee0df,0x0fc62df837fc4f93,0x851f33f25f7bb855,0x878700b0dfe4f93f,0xf9f80b0dfcdfa6df,0x7f43fb2f372df0af,0x272df80b0df53f00,0x72df0521b21ba0f0,0xdf0121b672df57f4,0x313ea2df13173572,0xa0df1012015b0df1,0xa0df101201010605,0xa0df141b20103105,0x035a0df01b130105,0x30135f3137af0636,0x5a0dfc72df8d2831,0xa72df05a0df72803,0x05a0df37af05a0df,0xfa0ae92df20277f1,0x2df0c0df1fb2873d,0xb040973df10fb2d7,0x14df20102020fb0f,0x1b514df2077ffb04,0x2067f2b3f00c0df5,0xfb3f20fb012120a0,0x0df082df7182df8a,0x2df0765df239f70c,0x2021202baf020238,0x10aaffb0c3f906df,0xfb45f0682dfe16df,0x7f371f595df002f3,0xaf0182df3d72df06,0x2695df0327bbfb2c,0xaffbc3f0fb011df0,0xdf02795df0fb7029,0x82df034f050870c0,0xdf028af45f0c0df5,0x60a2a102caf070c0,0x87fe82df020f82df,0x92dfa20092df3036,0x2df32ad16df15b34,0x5df30192df602029,0x21ad16df2b3035fa,0x1dfe16df323ce4df,0x31a6df07a6df3a95,0xc5b105b30cb2f3a2,0xa16ba4a73df23132,0xf3a2022bdc5df0a1,0x6df2b071a2b0526d,0x31312b5b02b13252,0xa23bb3a27135371f,0x334f8a6df3a27203,0x4df30a0a20a0f3a2,0x2d121995df313614,0x438b6df139b0a2df,0x5c5b9b5b1033b343,0x55f9b30a2df1a2df,0x0313a2df3208d013,0x1f191f16521eb1df,0x24df131301eb1df9,0xdf5a2dfec3df3b42,0x4df2b091f01b2324,0xf1aa2df2b0432ff9,0x4a2df6a2df2b5a2d,0xf91f3b4dfda4df40,0x65df66a2df75f3ea,0xf75f2b10d55df2b2,0x31303191fdb2fd5d,0x2b03b3430312b031,0x2b30303134013131,0x1f12b60522b191f1,0xd3156df91f353019,0xf391f5b391f65f38,0x2b5b313101053150,0xc12043a5df0414c1,0x839b32c5bf038302,0x6463230320606023,0x61620df1df464064,0x0360362636262602,0x068b6703032c032c,0x212612c65208b08b,0x106720360622c626,0xc5b10155b3036262,0x23b96df038303132,0x5b1362c606368323,0x03606303606362c6,0xb322c60304102b41,0x6323105b361212b5,0x3df1703df3b2df80,0x34cfaf3b2df0dd20,0xfaf0385b2df08030,0x8d0df085f371204c,0x9f71df9718b2df03,0xf9f71df9762f969b,0xb3b2dfb7f99bf71d,0xb99b4b9b4b24b9b4,0xb8151bab261b9b94,0x51bbb2df99b7b1bc,0x51bd3f97b6b2df1b,0x2df9b8560df85f1b,0x61b51bab2dfb7fcc,0x1b076ab1bab1bab3,0x6b0539b077b02057,0x219b3021174df2d0,0x4df66f4df9b12f01,0x0bfb7f01f0df7c39,0x2df9000f9061df91,0x95f99b0309c2dfeb,0x152faf0bf909b09b,0x2df054bf0accd4df,0x83bf9b589f51bfab,0xb8d7f9b52bfa5f9b,0x8c2df8595f7c2df9,0xbc7fbc2df025b2df,0x9b12f01213995df9,0xb4b026ca95df9b4b,0x09b4b99b89b6bf39,0x0585df2c95df4b9b,0x0fc78b179b05c09b,0x0e7f7b07b0d3f707,0x5df5bf1c16df5041,0xf7f31f16df508d06,0x43c9f343238b6df1,0xbc2df5c5b9b5b101,0x15b63236bf9b312f,0x61df9061df912969,0xf3ab09b8d7f3ab00,0x07b30f7f83abec2d,0xbe7f0909b7c2df7b,0xb2df0807bfc2df07,0x0bf0388c2df3cd78,0x2080d2df081bf09b,0x14d2df09b0705321,0x353b5f11b2071013,0x9d2df04091312b30,0xfdb26908f8d2df5b,0x5b10303532025bc5,0xf131c2f5b326d2df,0xb363105b36312b72,0xd2df09bcd2df3014,0xf5b9b5b105b3012d,0x1313037bf9b3bd2d,0xf6012c291df6315b,0xfd5f6291df2c291d,0x612c781df612291d,0xf6781df2c781df9d,0xa3df612781df0e2d,0x32c60c212118fa1f,0x9b212df9b25269b6,0x20263a3631212df6,0x91df118f21091df1,0x29b11e2df091df10,0xdfd5f9b63136139b,0xb9bf0256363610e2,0x836df622ca41df29,0x1e3f481df1481df0,0x31315b06328f6032,0xbf32a1031f5fa2a0,0x32c5b2c302ce5f1a,0xf32c8bf9b3f56df0,0x1e3f28ff5f361e2d,0xf1281df1620281df,0x5f46f21ae2df281d,0xfde2dfee2df58f1b,0x18f3f1018010ce2d,0xf6ab1df0dd1dd07c,0x0184c6b2f3f6ab1d,0xd0031df01c0df102,0x1d21df0b101bbf0d,17637855]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Jq,Jk,Jh,Jb,Ja,Jc,Jf,Jd],[Jq,Jk,Jh,Ja,Jc,Jf,Jd],[Jq,Jk,Jh,Ja,Jc,Jf,Jd,Je],[Jq,Jk,Js,Ja,Jc,Jf,Jd,Je],[Jq,Jk,Jb,Ja,Jc,JN,Jf,Jd],[Jq,Jk,Jb,Ja,Jc,Jf,Jd,Ko],[Jq,Jk,Jb,Ja,Jc,Jf,Jd,Jv],[Jq,Jk,Jb,Ja,Jc,Jf,Je,Jg],[Jq,Jk,Jb,Ja,Jc,Jj,Jd,Je],[Jq,Jk,Jb,Ja,Jf,Jd,Ji,Je],[Jq,JA,Jb,Ja,Jc,Jj,Jd,Je],[Jq,J8,Jb,Jc,Jf,Jd,Je],[Jq,Jh,JX,Jb,Ja,Jc,Jf,Jd],[Jq,Jh,KE,Jb,Ja,Jc,Jf,Jd],[Jq,Jh,Kz,Jb,Ja,Jc,Jf],[Jq,Jh,Jb,Ja,Jc,JD,Jf,Jd],[Jq,Jh,Jb,Ja,Jc,Jf,Jd,Ji],[Jq,Jh,Jb,Ja,Jc,Jf,JV],[Jq,Jh,Jb,Ja,Jc,Jf,Jg],[Jq,Jh,Jb,Ja,Jc,Ki,Jd],[Jq,Jh,Jb,Ja,Jc,Jj,Jd],[Jq,Jh,Jb,Ja,Jc,Jj,Jd,Je],[Jq,Jh,Ja,Jc,Jm,Jf,Jd],[Jq,XZ,Jb,Ja,Jc,Jf,Jd],[Jq,JX,Jb,Ja,Jc,Jf,Jd,Jv],[Jq,Jn,Jb,Ja,Jc,Jd,Je],[Jq,QE,Jb,Ja,Jc,Jf,Jd,Je],[Jq,J9,Jb,Ja,Jc,Jf,Jd,Je],[Jq,Js,Jb,Ja,Jc,Jj,Jd,Je],[Jq,Jb,Jr,Jc,Jf,Jd],[Jq,Jb,Ja,Jc,Kh,Jd,Je],[Jq,Jb,Ja,Jc,JN,Jf,Jd],[Jq,Jb,Ja,Jc,JD,Jf,Jd,Je],[Jq,Jb,Ja,Jc,J0,Jf,Jd,Je],[Jq,Jb,Ja,Jc,Jm,Jj,Jd,Je],[Jq,Jb,Ja,Jc,Jf,Jd,Xu],[Jq,Jb,Ja,Jc,Jf,Jd,K5],[Jq,Jb,Ja,Jc,Jf,Jd,JR],[Jq,Jb,Ja,Jc,Jf,Jd,JE],[Jq,Jb,Ja,Jc,Jf,J6,Je],[Jq,Jb,Ja,Jc,Jf,JV,Je],[Jq,Jb,Ja,Jc,Jf,Jt,Je],[Jq,Jb,Ja,Jc,Jf,JS,Je],[Jq,Jb,Ja,Jc,Jj,Jd,Jv],[Jq,Jb,Ja,Jc,Jj,Je,Jg],[Jq,Jb,Ja,Jj,Jd,Ji,Je],[XC,Jk,Jb,Ja,Jc,Jf,Jd,Je],[Qp,Jl,Jb,Ja,Jc,Jd,Je],[Qp,Jk,Jb,Ja,Jc,Jf,Jd,Je],[Qp,Jb,Ja,Jc,Jf,Jo,Je],[Qp,Jb,Ja,Jc,Jj,Jd,Je],[Qe,Jl,Jb,Ja,Jc,Jd,Je],[Qe,Jk,Jb,Ja,Jc,Jf,Jd,Je],[Qe,Jb,Ja,Jc,Jm,Jf,Jd,Je],[Qe,Jb,Ja,Jc,Jf,Ji,Je],[Qe,Jb,Ja,Jc,Jj,Jd,Je],[VC,Jb,Ja,Jc,Jm,Jf,Je],[VC,Jb,Ja,Jc,Jf,Je],[VD,Jb,Ja,Jc,Jf,Je],[JF,Jk,Jh,Ja,Jc,Jd,Je],[JF,Jk,Jb,Ja,Jc,JO,Jd,Je],[JF,Jk,Jb,Ja,Jc,Jd,Je,Jg],[JF,Jk,Jb,Ja,Jd,Ji,Je],[JF,Jb,Ja,Jc,JN,Jd,Je],[JF,Jb,Ja,Jc,Jd,JI,Je],[JF,Jb,Ja,Jc,Jd,Je,Ko],[YI,J7,Jb,Ja,Jc,Jd,Je],[0x000f000f000a000a,Ky,Jb,Ja,Jc,Jd,Je],[0x000f000f000f0000,KP,Jb,Ja,Jc,Jd,Je],[XD,J5,Jb,Ja,Jc,Jd,Je,Jg],[Jl,KD,Jb,Ja,Jc,Jd,Je],[Jl,Jk,Jh,Ja,Jc,Jd,Je],[Jl,Jk,Jb,Ja,Jc,JO,Jd,Je],[Jl,Jk,Jb,Ja,Jc,Jd,Je,Jg],[Jl,Jk,Jb,Ja,Jd,Ji,Je],[Jl,Ju,Jb,Ja,Jc,Je,Jg],[Jl,J7,Jb,Ja,Jc,Jd,Jo,Je],[Jl,J7,Jb,Ja,Jc,Jd,Je],[Jl,JA,Jb,Ja,VR,Jc,Jd,Je],[Jl,JA,Jb,Ja,Jc,Jd,J6,Je],[Jl,JA,Jb,Ja,Jc,Jd,Je,Jg],[Jl,JA,Jb,Ja,Jd,Je,JW],[Jl,Ky,Jb,Ja,Jc,Jd,Je],[Jl,Ky,Jb,Ja,Jc,Jd,Je,Jv],[Jl,KP,Jb,Ja,Jc,Jd,Je],[Jl,KP,Jb,Ja,Jc,Jd,Je,Jg],[Jl,JQ,Jb,Ja,Jc,Je,Jg],[Jl,Kv,Jb,Ja,Jc,Je],[Jl,J2,Jb,Ja,Jc,Jd,Je],[Jl,Jh,Jb,Ja,Jc,JD,Jd,Je],[Jl,Jh,Jb,Ja,Jc,Jd,Ji,Je],[Jl,Jh,Jb,Ja,Jc,Jd,Je,JW],[Jl,Jh,Jb,Ja,Jc,Jd,Je,Jg],[Jl,Jh,Jb,Ja,Jc,Jd,Jg],[Jl,Jh,Ja,Jc,Jm,Jd,Je],[Jl,Jh,Ja,Jc,Jd,Jo,Je],[Jl,Jh,Ja,Jc,Jd,Je,Jv],[Jl,Vd,Jb,Ja,Jc,Jd,Je],[Jl,JT,Jb,Ja,Jc,Jd,Je],[Jl,JT,Jb,Ja,Jc,Jd,Je,Jg],[Jl,KV,Jb,Ja,Jc,Jd],[Jl,KV,Jb,Ja,Jc,Jd,Je],[Jl,Js,Jb,Ja,Jc,Jd,Je,Jg],[Jl,Js,Ja,Jc,Jm,Jd,Je],[Jl,Js,Ja,Jc,Jd,Jo,Je],[Jl,Js,Ja,Jc,Jd,Je,Jv],[Jl,Vp,Ja,Jc,Jd,Je],[Jl,J5,Jb,Ja,Jc,Jd,Je,Jg],[Jl,Jb,KA,Ja,Jc,Jd,Je],[Jl,Jb,Qx,Ja,Jc,Jd,Je],[Jl,Jb,Vf,Ja,Jc,Jd,Je],[Jl,Jb,Vg,Ja,Jc,Jd,Je],[Jl,Jb,Qi,Ja,Jc,Jd,Je],[Jl,Jb,Jr,Jc,Jd,Je],[Jl,Jb,Jr,Jc,Jd,Je,Jv],[Jl,Jb,Ja,Jc,Vq,Jd,Je],[Jl,Jb,Ja,Jc,Qa,Jd,Je],[Jl,Jb,Ja,Jc,Qy,Jd,Je],[Jl,Jb,Ja,Jc,QJ,Jd,Je],[Jl,Jb,Ja,Jc,Ya,Jd,Je],[Jl,Jb,Ja,Jc,JB,Jd,Je],[Jl,Jb,Ja,Jc,JN,Jd,Je],[Jl,Jb,Ja,Jc,JD,Jd,Je],[Jl,Jb,Ja,Jc,Vl,Jd,Je],[Jl,Jb,Ja,Jc,JG,Jd,Je],[Jl,Jb,Ja,Jc,J0,Jd,Je],[Jl,Jb,Ja,Jc,Jm,Jd,Je,Jg],[Jl,Jb,Ja,Jc,JO,Je,Jg],[Jl,Jb,Ja,Jc,Jd,Xt,Je],[Jl,Jb,Ja,Jc,Jd,JI,Je],[Jl,Jb,Ja,Jc,Jd,J6,Je],[Jl,Jb,Ja,Jc,Jd,K5,Je],[Jl,Jb,Ja,Jc,Jd,JV,Je],[Jl,Jb,Ja,Jc,Jd,JR,Je],[Jl,Jb,Ja,Jc,Jd,Ku,Je],[Jl,Jb,Ja,Jc,Jd,Jt,Je],[Jl,Jb,Ja,Jc,Jd,Jo,Ji,Je],[Jl,Jb,Ja,Jc,Jd,Jo,Je,JW],[Jl,Jb,Ja,Jc,Jd,Jo,Je,Jg],[Jl,Jb,Ja,Jc,Jd,JE,Ji,Je],[Jl,Jb,Ja,Jc,Jd,JE,Je],[Jl,Jb,Ja,Jc,Jd,Kk,Je],[Jl,Jb,Ja,Jc,Jd,Ji,Je,Jv],[Jl,Jb,Ja,Jc,Jd,Ji,Je,Jg],[Jl,Jb,Ja,Jc,Jd,Kd,Je],[Jl,Jb,Ja,Jc,Jd,Je,V0],[Jl,Jb,Ja,Jc,Jd,Je,Ko],[Jl,Jb,Ja,Jc,Jd,Je,Qn],[Jl,Jb,Ja,Jc,Jd,Je,Q2],[Jl,Jb,Ja,Jc,Jd,Je,Km],[Jl,Jb,Ja,Jc,Jd,Je,Q4],[Jl,Jb,Ja,Jc,Jd,Je,Q5],[Jl,Jb,Ja,Jc,Jd,Je,Vz],[Jl,Jb,Ja,Jc,Jd,Km],[Jl,Jb,Ja,Jc,Jd,Jv,Jg],[Jl,Jb,Ja,Jc,Jt,Je],[Jl,Jb,Ja,Jc,Jo,Je,Jg],[Jl,Jb,Ja,Jc,Ji,Je,Jg],[Jl,Jb,Ja,JB,Jd,Je],[Jl,KA,Ja,Jc,Jd,Je],[YK,Jb,KA,Ja,Jc,Jd,Je],[0x00af00aa00af00aa,Jb,Vg,Ja,Jc,Jd,Je],[0x00af00af00aa00aa,Jb,Qi,Ja,Jc,Jd,Je],[V3,Jb,Jr,Jc,Jd,Je],[KC,KD,Jb,Ja,Jc,Jd,Je],[KC,Jh,Ja,Jc,Jm,Jd,Je],[KC,Js,Ja,Jc,Jm,Jd,Je],[KC,Jb,Ja,Jc,JG,Jd,Je],[KC,Jb,Ja,Jc,Jm,Jd,Je,Jg],[KC,Jb,Ja,Jc,Jd,Kd,Je],[KC,Jb,Ja,Jc,Jd,Je,Q4],[V4,Jb,Ja,Jc,Jd,JI,Je],[XG,Jb,Ja,Jc,Jd,J6,Je],[0x00ff00aa00aa00aa,Jb,Ja,Jc,Jd,Ku,Je],[VE,Jb,Ja,Jc,Jd,Jt,Je],[VE,Jb,Ja,Jc,Jt,Je],[KO,J7,Jb,Ja,Jc,Jd,Je],[KO,Jb,Ja,Jc,Jd,JR,Je],[KO,Jb,Ja,Jc,Jd,Jo,Je,JW],[KO,Jb,Ja,Jc,Jd,Kd,Je],[KO,Jb,Ja,Jc,Jd,Je,Q5],[KO,Jb,Ja,Jc,Jo,Je,Jg],[V5,Jb,Ja,Jc,Jd,Kd,Je],[0x00ff00ff00aa0000,Jb,Ja,Jc,Jd,Km],[XH,Ky,Jb,Ja,Jc,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1170) (nx := stop_x_6) (decHints stop_P 1872 [0x1df1dd098f29b6df,0x2df10f04f40f3fe4,0xe41df152fef2df7f,0x1df4f2df52fce2df,0xcbf52f1f2df38fe4,0x4f03b2df48fe41df,0x252fde2df10252f0,0x09f2df52f1ee2df0,0xdbf52f413df1c0df,0x0204f10d21df0210,0xfcbf58f313df0803,0x4df3724c48f8560d,0x4c022df3bb34c285,0x2f413df27314f06f,0xdf52f081f0dd14f5,0xf106b94df06ddbf2,0x0dd52f1278f01f2d,0xb16f48f113df164f,0x0303df2b38f12b02,0x1422f004f1010106,0x01dd4f2df12b02b6,0x0df07c22fdd20204,0xf303df0003dfdd5e,0x68fcbf88f5e0df78,0xddfaf16f05e0dfdd,0xf122f03013df8043,0xf981df1981dfd31d,0x2b1c0df31088f152,0x98f01c0df06f0313,0xfa2df915df2a03df,0x525c90df65fc15df,0x03df0c90df80d26f,0xf03dfc90df803dfb,0xe03df68fc03df58f,0x0102d2f26f85b2df,0x021010203df1085b,0x03df0dd03613df03,0xf1213dfbbf0dbf1a,0x1571df16b14c571d,0x22b181691df571df,0x313df2b12bb0f101,0x352613df02180210,0x31303888ff03df02,0x02b31302b031302b,0x03031030313071f1,0x02b13105b3102b31,0xdf01c0df2031034c,0x213df0dd1c0dfc03,0x21df26f08301c0df,0x02ebf0d21df22f7d,0xf08e03df03cd0803,0x3713df010304c816,0x71df6025066b2df0,0xdf030208d0df010c,0x2302031085f63c71,0x303c71df913df023,0x0124c0c71df8b2df,0x09b302020204c04c,0x3df0232b13df024c,0x3020fbfa20304cc1,0x13df4cc13df02350,0xa12a604cfbf0202a,0xfe13df020f13df10,0x3dfb8f0223df17a8,0x3df1c3df9601df32,0x49b23df7b8d3dfce,0x90cf2956f4c23df9,0xee3df1ce2df423df,0xffe3df0528333df2,0x8733df104df2204d,0x33dfd8f2c8f633df,0xdf1cf623df423df1,0x828c33df3cf250f3,0xcf50cf2833df66fa,0xf9490ae5df94c6f1,0x8f4b5f433df8833d,0x3df4ab1babde2dfc,0x33dfc33df3cfabc2,0xf233dfe2f733df4a,0x66df7bb5f472dfd8,0xf7b56f56f47b84ff,0xf633df66fe23df2c,0x202713dfd8f8ee2d,0x2f3a323238634dfa,0x07b27a727a20720f,0x3df285df03732032,0x1df20143dfac7c24,0x9601df916a7ba134,0x53df7b8d3df2c3df,0x9e8f2904453df191,0x202dcf18f3f343df,0x9fff3df2204df06b,0x43df463df02ccf01,0x820251b55cf4cf43,0x6b003f5cf6be8f25,0xb251b1850606b010,0x204a5d534dfab1ba,0xfc43dfab6cf2ab10,0x27b51fb1fb126bb4,0x63dfa9e34df7b03c,0xf1407bf8f27b0207,0x26b07cff8f7bd34d,0xba104c6ba2a724df,0x51044df824df6b26,0xf01810a01df1009f,0x1df0b01773df263d,0xdf4cb1df274df8cb,0x2015d1280f201cb1,0x5df16212062171df,0x29f5200f04152950,0x8cf41e8f753df218,0xc67c010acf1406c0,0x1dfb53df6e61df67,0x61df076f343df6e6,0x6925151919168cfe,0x9f0df19f0df6c1f0,0xf61c1df1861c1df0,0xb0df1db0df76f16c,0x916909f8f9cf040d,0x5216b1df0ac1ac06,0x61ac04cf66b1df16,0x07f4df43c1df4012,0xb3c1df823c1df021,0x1202010402104140,0x1df2fd1df216024f,0x140d5f2fd1df15fd,0x22c1df1812c1df14,0x53df0653df104141,0xe75df85b1df0b028,0xf0df85b1df45b1df,0xf6024f285df20200,0x0df5b0df8180953d,0x255b0df1743df6f7,0x0402106018180b16,0x9cfb0df1fb0df9c1,0x1212ab0250b91df0,0x167b12127b3c12ab,0x0df5b5df1a5dffc0,0xf168b18b053df18b,0xfa43df07b9cf853d,0xbfbcf010107be53d,0x7b9cf13c5df0fc1b,0xa04d2df10a1a7cf0,0x016a62a207d0a2a8,0x0a2a0504c0104c02,0xdf2a880f28476dfa,0x263df20182018171,0x10c63df194901918,0xa290576dfaa1fccf,0xa2a8a296d2df2029,0x191df6c191df1018,0xdfe63df16c191df1,0x1a2a4a7d1df68673,0x24d1df26cbd2df20,0x01081810563df126,0x010141b8f01473df,0xab453df4ab1bab1b,0x7b0df0101d1f19f2,0xb0dff36dfe36df6b,0x5016b7b0df121217,0xf026521ef1df1414,0x6f61df780df6780d,0xd101252629ff61df,0x1271df1271df8d18,0xcf104140cc1df252,0xb1df107b1df0818e,0xd5df640df0182157,0xc640df4640df6048,0xf0f24f1a52525c25,0xf1402cab25140810,0x0ecf64614010963d,0xf02273dffb34f104,0x61df1d61df7dd61d,0x8a0373dffcf107dd,0xdf27d473df810a2a,0x5e53df14c21dfaa0,0xdf820b63df573df2,0xdfa16b0fcf825546,0xf16abc53dfa12741,0x0406464e82dfd63d,0xdf04020eb07b0205,0x26146df06b07bd53,0xf02010108106b010,0x290df040eb049d5d,0xf090641df2020520,0xf1e13df0807b063d,0xdf0ac0501df06d0d,0x2746df06b0205163,0x6dfad5df84c1df0a,0xdf84c1df44c1df24,0x1df06f0df6020290,0xf08573dfbcf06090,0x6dfbd5df4640dfc9,0x25c640df4640df04,0x9ff0f24f15c2125c,0x1371df1a9f0a9f1a,0xdf1371df953df76f,0xdf0b1640df24fc43,0xa0df646dfcd6b2a0,0xf8cf573df15cf6b2,0x1273df09f6b02a0d,0xf0b16bd72df373df,0x2171dfa76df8171d,0x3df0b2018171df18,0x0df6b6df85b0df77,0xdf1843df6f70df5b,0x91df8180b10185b0,0x625f91df0e73df1f,0xfc167970135d30b1,0x20207083df8b0fc0,0x519301df91216adb,0x22d1df6d0f169251,0xf16c2d1df152d1df,0x681df6c681df0e2d,0xdf683df16c681df1,0xd483df1262068783,0xf16ab283dfa120a9,0xfa123caf82df583d,0xb1f13df6867b383d,0x983dfe9f3431bab3,0x83df3035b6b572df,0xdf081817b83df32a,0xb182151a1df101a1,0x13fc83df343045b3,0xcd5df4121df4308d,0x23121df4121df43b,0x1dfab13f3d83df23,0x3a10230634dfab80,0xf1ca1df8d18d101f,0x310413032521ca1d,0x2acd1dfa1093df01,0xf193df16abe83df3,0x83df0ac09c13092d,0x431315b313cc0dff,0x16ab593df32a0a63,0x40403b192df693df,0x00001020541df7b0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[XH,Jb,Jr,Jc,Jd,Je],[Kp,Jk,Jb,Ja,Jc,Jd,Je,Jg],[Kp,KP,Jb,Ja,Jc,Jd,Je],[Kp,Jh,Jb,Ja,Jc,Jd,Jg],[Kp,JT,Jb,Ja,Jc,Jd,Je],[Kp,Jb,Ja,Jc,Jm,Jd,Je,Jg],[Kp,Jb,Ja,Jc,Jo,Je,Jg],[Kp,Jb,Ja,Jc,Ji,Je,Jg],[Qq,Jb,Ja,Jc,JG,Jf,Jd,Je],[Qq,Jb,Ja,Jc,JG,Jf,Je],[Qq,Jb,Ja,Jc,Jm,Jf,Je],[KD,Jk,Jh,Ja,Jc,Jf,Jd,Je],[KD,Jh,Jb,Ja,Jc,Jj,Jd,Je],[KD,VM,Ja,Jc,Jf,Jd,Je],[KD,KE,Jb,Ja,Jf,Jd,Je],[KD,Jb,Ja,Jc,JG,Jf,Jd],[KD,Jb,Ja,Jc,Jf,Jd,J6,Je],[KD,Jb,Ja,Jc,Jf,Jd,Je,Jg],[KD,Jb,Ja,Jc,0xff05ff05ff00ff00,Jd,Je],[KD,Jb,Ja,Jc,Ki,Jd,Je],[KD,Jb,Ja,Jc,Jj,Jd,Je],[KD,Jb,Ja,JD,Jf,Jd,Je],[KD,Qi,Ja,Jc,Jf,Jd,Je],[YT,Jb,Ja,Jc,Jf,Jd,Je],[YT,Jb,Ja,Jc,Jf,Jd,Je,Jg],[YV,KV,Jb,Ja,Jc,Jf,Jd],[YV,Jb,Ja,Jc,Jf,Jd,Je],[0x0505555500000000,Jb,Ja,Jc,Jf,Jd,Je],[0x0a0a0000ffff0000,Jb,Ja,Jc,JN,Jf,Jd,Je],[Vb,Jb,Ja,VR,Jc,Jf,Jd,Je],[Vb,Jb,Ja,Jc,Jf,Jd,J6,Je],[Vb,Jb,Ja,Jc,Jf,Jd,Je,Jg],[Vb,Qi,Ja,Jc,Jf,Jd,Je],[YW,Jb,Ja,Jc,Jf,Jd,Je,Jg],[Jk,Qr,Jb,Ja,Jc,Jf,Jd,Je],[Jk,0x0a0afafa0a0afafa,Jb,Ja,Jf,Jd,Je],[Jk,Y0,Jb,Ja,Jc,Jf,Jd,Je],[Jk,Y1,Jb,Ja,Jc,Jf,Jd,Je],[Jk,Ju,Jh,Ja,Jc,Jf,Jd,Je],[Jk,Ju,Jb,Ja,Jc,Jf,Je,Jg],[Jk,JA,Jh,Ja,Jc,Jf,Jd,Je],[Jk,Kt,Jb,Ja,Jf,Jd,Je,Jg],[Jk,KR,Jh,Ja,Jc,Jf,Jd,Je],[Jk,JQ,Jh,Ja,Jc,Jf,Jd,Je],[Jk,JQ,Jb,Ja,Jc,Jf,Je,Jg],[Jk,J2,Jb,Ja,Jf,Jd,Je],[Jk,J2,Ja,Jc,Jf,Jd,Je],[Jk,J2,Ja,Jf,Jd,Ji,Je],[Jk,Jh,K0,Ja,Jc,Jf,Jd,Je],[Jk,Jh,Kz,Ja,Jc,Jf,Jd,Je],[Jk,Jh,Jb,Ja,Jc,Jf,Jd,Jg],[Jk,Jh,Jb,Ja,Jf,Jd,Ji,Je],[Jk,Jh,Ja,Jc,QK,Jf,Jd,Je],[Jk,Jh,Ja,Jc,JN,Jf,Jd,Je],[Jk,Jh,Ja,Jc,JD,Jf,Jd,Je],[Jk,Jh,Ja,Jc,Jm,Jf,Jd,Je],[Jk,Jh,Ja,Jc,Jf,JO,Jd,Je],[Jk,Jh,Ja,Jc,Jf,Jd,JI,Je],[Jk,Jh,Ja,Jc,Jf,Jd,JV,Je],[Jk,Jh,Ja,Jc,Jf,Jd,Jo,Je],[Jk,Jh,Ja,Jc,Jf,Jd,Ji,Je],[Jk,Jh,Ja,Jc,Jf,Jd,Je,Ko],[Jk,Jh,Ja,Jc,Jf,Jd,Je,Jv],[Jk,Jh,Ja,Jc,Jf,Jd,Je,JW],[Jk,Jh,Ja,Jc,Jf,Jd,Je,Jg],[Jk,Jh,Ja,Jc,Jf,Jd,Jg],[Jk,Jh,Ja,Jc,Ki,Jd,Je],[Jk,Jh,Ja,Jc,Jj,Jd,Je],[Jk,Jh,Ja,Jm,Jf,Jd,Je],[Jk,Jh,Ja,Jf,Jd,Ji,Je],[Jk,Vd,Ja,Jc,Jf,Jd,Je],[Jk,JT,Jb,Ja,Jc,Jf,Jd,Je],[Jk,JT,Ja,Jc,Jf,Jd,Je],[Jk,JT,Ja,Jc,Jf,Jd,Je,Jg],[Jk,K0,Ja,Jc,Jf,Jd,Je],[Jk,Jn,Ja,Jc,Jd,Je],[Jk,J9,Ja,Jf,Jd,Ji,Je],[Jk,Js,Ja,Jc,Jf,JO,Jd,Je],[Jk,Js,Ja,Jc,Jf,Jd,Je,Jg],[Jk,Js,Ja,Jf,Jd,Ji,Je],[Jk,J5,Ja,Jc,Jf,Jd,Je,Jg],[Jk,Jb,KA,Ja,Jc,Jf,Jd,Je],[Jk,Jb,QF,Ja,Jf,Jd,Je],[Jk,Jb,Qx,Ja,Jc,Jf,Jd,Je],[Jk,Jb,Vf,Ja,Jc,Jf,Jd,Je],[Jk,Jb,Kg,Jc,Jf,Jd,Je],[Jk,Jb,Kg,Jc,Jf,Jd,Je,Ko],[Jk,Jb,Jr,Jc,Jf,Jd,Je],[Jk,Jb,Jr,Jc,Jf,Jd,Je,Jv],[Jk,Jb,Ja,Jc,QJ,Jf,Jd,Je],[Jk,Jb,Ja,Jc,QK,Jf,Je,Jg],[Jk,Jb,Ja,Jc,JN,Jf,Jd,Jg],[Jk,Jb,Ja,Jc,KW,Jf,Jd,Je],[Jk,Jb,Ja,Jc,JG,Jf,Jd,Je],[Jk,Jb,Ja,Jc,Jf,JO,Je,Jg],[Jk,Jb,Ja,Jc,Jf,Jd,Vm,Je],[Jk,Jb,Ja,Jc,Jf,Jd,Qm,Je],[Jk,Jb,Ja,Jc,Jf,Jd,J6,Je],[Jk,Jb,Ja,Jc,Jf,Jd,JV,Je],[Jk,Jb,Ja,Jc,Jf,Jd,JR,Je],[Jk,Jb,Ja,Jc,Jf,Jd,Ku,Je],[Jk,Jb,Ja,Jc,Jf,Jd,JE,Je],[Jk,Jb,Ja,Jc,Jf,Jd,QQ,Je],[Jk,Jb,Ja,Jc,Jf,Jd,Je,Qn],[Jk,Jb,Ja,Jc,Jf,Jd,Je,Q2],[Jk,Jb,Ja,Jc,Jf,Jd,Je,V1],[Jk,Jb,Ja,Jc,Jf,Jd,Je,Xy],[Jk,Jb,Ja,Jc,Jf,Jd,Je,Q5],[Jk,Jb,Ja,Jc,Jf,Jd,Ko,Jg],[Jk,Jb,Ja,Jc,Jf,Jd,Jv,Jg],[Jk,Jb,Ja,Jc,Jf,JI,Je,Jg],[Jk,Jb,Ja,Jc,Jf,Jo,Je,Jg],[Jk,Jb,Ja,Jc,Jf,Ji,Je,Jg],[Jk,Jb,Ja,Jc,Jj,JO,Jd,Je],[Jk,Jb,Ja,Jc,Jj,Jd,Je,Jg],[Jk,Jb,Ja,Qa,Jf,Jd,Je],[Jk,Jb,Ja,Kh,Jd,Je],[Jk,Jb,Ja,QK,Jf,Ji,Je],[Jk,Jb,Ja,JB,Jf,Jd,Je],[Jk,Jb,Ja,JN,Jf,Jd,Ji,Je],[Jk,Jb,Ja,Jm,Jf,Jd,Je,Jg],[Jk,Jb,Ja,Jf,Jd,JI,Ji,Je],[Jk,Jb,Ja,Jf,Jd,JI,Kd,Je],[Jk,Jb,Ja,Jf,Jd,Vn,Je],[Jk,Jb,Ja,Jf,Jd,Jo,Ji,Je],[Jk,Jb,Ja,Jf,Jd,JE,Ji,Je],[Jk,Jb,Ja,Jf,Jd,Kk,Je],[Jk,Jb,Ja,Jf,Jd,Ji,Je,Ko],[Jk,Jb,Ja,Jf,Jd,Ji,Je,Jv],[Jk,Jb,Ja,Jf,Jd,Ji,Je,Jg],[Jk,Jb,Ja,Jf,Jd,Kd,Je],[Jk,Jb,Ja,Jf,JI,Ji,Je],[Jk,Jb,Ja,Jf,Ji,Je,Jg],[Jk,Jb,Ja,Jj,Jd,Ji,Je],[Jk,KA,Ja,Jc,Jf,Jd,Je],[Jk,Vg,Ja,Jc,Jf,Jd,Je],[Jk,Qi,Ja,Jc,Jf,Jd,Je],[VG,Jb,Ja,Jc,Jf,Jd,Je,Jg],[XJ,Jb,KA,Ja,Jc,Jf,Jd,Je],[XJ,Jb,Ja,Jc,Jf,Jd,Je],[VH,Jh,Ja,Jc,Jf,Jd,Je],[VH,Jb,Ja,Jc,Jf,Jd,Je,Jg],[Qr,Jb,Ja,Jc,Jf,Jd,Je],[YY,Jb,Ja,Jc,Jf,Jd,Je],[YY,Jb,Ja,JB,Jf,Jd,Je],[0x0a0a0f0f0a0a0a0a,Jb,Ja,Jc,Jf,Jd,Je],[YZ,Jh,Ja,Jc,Jf,Jd,Je],[Qs,Jb,Jr,Jc,Jf,Jd,Je],[Y2,Jh,Jb,Ja,Jc,Jd,Je],[Y4,Jb,Ja,Jc,Jf,J6,Je],[Ju,Jh,Jb,Ja,Jc,Jf,Jg],[Ju,Jh,Jb,Ja,Jc,Jj,Jd,Je],[Ju,Jn,Jb,Ja,Jc,Jd,Je],[Ju,Jb,Ja,Jc,JN,Jf,Jd,Je],[Ju,Jb,Ja,Jc,JG,Jf,Jd,Je],[Ju,Jb,Ja,Jc,Jm,Jf,Je,Jg],[Ju,Jb,Ja,Jc,Jf,JI,Je],[Ju,Jb,Ja,Jc,Jf,J6,Je],[Ju,Jb,Ja,Jc,Jf,JV,Je],[Ju,Jb,Ja,Jc,Jf,Jt,Je],[Ju,Jb,Ja,Jc,Jj,Je,Jg],[XN,Jh,Jb,Ja,Jc,Jf,Je],[XN,Js,Jb,Ja,Jc,Jf,Je],[0x0f0f050500000000,Jb,Ja,Jc,Jf,Jd,Je],[0x0f0f05050f0f0000,Jb,Ja,Jc,Jf,Jd,Je],[0x0f0f0a0a00000000,Jb,Ja,Jc,Jf,Jd,Je],[VI,Jb,Ja,Jc,Jf,Jd,Ku,Je],[VI,Jb,Ja,Jc,Jf,Jd,Je],[XO,Jb,Ja,Jc,Jf,Jd,Je],[XO,Jb,Ja,Jc,Jf,Jt,Je],[J7,Kt,Jb,Ja,Jf,Jd,Je],[J7,Jh,Jb,Ja,Jc,Jf,Jd,Je],[J7,Jb,Ja,Jc,Jf,Jd,JR,Je],[J7,Jb,Ja,Jc,Jf,Jd,Je,Jv],[J7,Jb,Ja,Jc,Jf,Je,Jg],[J7,Jb,Ja,Jc,Jj,Jd,Je],[J7,Jb,Ja,Jm,Jf,Jd,Je],[J7,Jb,Ja,Jf,Jd,Ji,Je],[J7,Jb,Ja,Jf,Jd,Kd,Je],[0x0f0f0a0affffaaaa,Jb,Ja,Jc,Jf,Jd,Je],[JA,XP,Jb,Ja,Jf,Jd,Je],[JA,JQ,Jb,Ja,Jc,Jj,Jd,Je],[JA,Kv,Jb,Ja,Jc,Jf,Je],[JA,Jh,Jb,Ja,Jc,Jf,Jd,Jg],[JA,Jh,Jb,Ja,Jc,Jj,Jd,Je],[JA,KV,Jb,Ja,Jc,Jf,Jd],[JA,Jn,Jb,Ja,Jc,Jd,Je],[JA,Jb,Jr,Jc,Jf,Jd,Je],[JA,Jb,Ja,Jc,QJ,Jf,Jd],[JA,Jb,Ja,Jc,0xf5f50000ffff0000,Jf,Je],[JA,Jb,Ja,Jc,JN,Jf,Jd],[JA,Jb,Ja,Jc,JG,Jf,Jd],[JA,Jb,Ja,Jc,Jf,Jd,Jah,Je],[JA,Jb,Ja,Jc,Jf,Jd,Vw,Je],[JA,Jb,Ja,Jc,Jf,Jd,JI,Je],[JA,Jb,Ja,Jc,Jf,Jd,JV,Je],[JA,Jb,Ja,Jc,Jf,Jd,Jt,Je],[JA,Jb,Ja,Jc,Jf,Jd,JE],[JA,Jb,Ja,Jc,Jf,Jd,Ko],[JA,Jb,Ja,Jc,Jf,Jd,Qn],[JA,Jb,Ja,Jc,Jf,Jd,Km],[JA,Jb,Ja,Jc,Jf,Vw,Je],[JA,Jb,Ja,Jc,Jf,Jt,Je],[JA,Jb,Ja,Jc,Jj,JO,Jd,Je],[JA,Jb,Ja,Jc,Jj,Jd,Jo,Je],[JA,Jb,Ja,JB,Jf,Jd,Je],[JA,Jb,Ja,JD,Jf,Jd,Je],[JA,Jb,Ja,J0,Jf,Jd,Je],[JA,Jb,Ja,Jf,Jd,Kk,Je],[JA,Jb,Ja,Jj,Jd,Ji,Je],[JA,Jb,Ja,Jj,Jd,Je,JW],[0x0f0f0f0f00000a0a,Jb,Ja,Jc,Jf,Jd,Je],[0x0f0f0f0f05050000,Jb,Ja,Jc,Jf,Jd,Je],[Y6,Jb,Ja,Jc,Jf,Jd,Je],[Y6,Jb,Ja,Jc,Jf,Jd,Km],[Ky,Kt,Jb,Ja,Jf,Jd,Je],[Ky,Jh,Jb,Ja,Jc,Jf,Jd,Je],[Ky,Jh,Ja,Jc,Jf,Jd,Je],[Ky,Js,Ja,Jc,Jf,Jd,Je],[Ky,Jb,Jr,Jc,Jf,Jd,Je],[Ky,Jb,Ja,Jc,Jf,Jd,Jo,Je],[Ky,Jb,Ja,Jc,Jj,Jd,Je],[Ky,Jb,Ja,Jm,Jf,Jd,Je],[Ky,Jb,Ja,Jf,Jd,Ji,Je],[KP,Jh,Jb,Ja,Jc,Jf,Jd,Je],[KP,Jh,Jb,Ja,Jc,Jf,Jd,Jg],[KP,JT,Jb,Ja,Jc,Jf,Jd,Je],[KP,Jb,Ja,Jc,Jj,Jd,Je],[KP,Jb,Ja,Jf,Jd,Ji,Je],[KP,Jb,Ja,Jf,Ji,Je,Jg],[0x0f0f0f0f0f0f0a0a,Jb,Ja,Jc,Jf,Jd,Je],[0x0f0f0f0faaaaaaaa,Jb,Ja,Jc,Jf,Jd,Je],[XP,Jb,Ja,Jf,Jd,Je],[0x0f0f0f0fffff0000,Jb,Ja,Jc,Jf,Jd,Je],[0x0f0fafaf0000aaaa,Jb,Ja,Jc,Jf,Jd,Je],[Y7,Jh,Jb,Ja,Jc,Jf,Jd],[Kq,Jb,Jr,Jc,Jf,Jd,Je],[Kq,Jr,Jc,Jf,Jd,Je],[KQ,Jh,Jb,Jc,Jf,Jd,Je],[J8,JQ,Jb,Jc,Jf,Jd,Je],[J8,Jh,Jb,Jc,Jf,Jd,Je],[J8,Jb,Jc,Jf,JO,Jd,Je],[J8,Jb,Jc,Jf,Jd,Jo,Je],[J8,Jb,Jc,Jf,Jd,Je,Jv],[J8,Jb,Jc,Jf,Jd,Je,Jg],[J8,Jb,Jf,Jd,Ji,Je],[Zc,Jb,Ja,JD,Jf,Jd,Je],[Kt,Kv,Jb,Ja,Jc,Jf,Je],[Kt,KV,Jb,Ja,Jc,Jf,Jd],[Kt,Jb,Jr,Jc,Jf,Jd,Je],[Kt,Jb,Ja,Jc,Jf,Jd,Km],[Kt,Jb,Ja,Jc,Jf,Jt,Je],[Kt,Jb,Ja,JB,Jf,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1170) (nx := stop_x_6) (decHints stop_P 2174 [0x8b170fc0c0f9b6df,0xf020a3df031b0801,0xf893df2793df1a3d,0x07c07c020a05993d,0xfe93dfb93df4a2df,0xd93df02c93df793d,0xff93df05250ac0ac,0x3df2e93df108893d,0x9f0a9f22a3df03f9,0x06b043032c93df0a,0xdf7a93df993df3cd,0xf6306b3a3df03d93,0xf672f8a3df618a3d,0x6a3df0381df1381d,0x1df64a3df5a3df2b,0xdf11b381df12d138,0xcc3df3b4718107a3,0x3df923a4dfa1f797,0x15df917a115df29a,0xb64ba292b94b6973,0x5df15b6b486df1a2,0x60a2816df15b82cf,0x792b69b0dfa7ba2b,0x9a294b20303ca1fa,0x25a7a7ba2b60a292,0x016df15b8212163b,0x2b097a2b0212101a,0xdfcf5df1081b0f39,0x0321be5df6030cc5,0xa115df218f5dfb0f,0x3df3f5dfb0f03807,0x51b2923df1b23b2b,0x102569b569b3b3df,0x1b46f014b3df2108,0xfac3dffc3df62f32,0x4dfc24df08035b3d,0xf905b3df560df3d2,0x284df91604df605d,0xb3df7c3df3bad3df,0xd3df3b9bd3df70fa,0x10803bb3df7c3df0,0x705df2bb3df304df,0xcb3dfdbcb3a31216,0xa3e1feb3dfcb2cb2,0xffb3dfcb2db3dfdb,0x23dfb71df1b3f2f1,0x3df93b98b3df3b4b,0x1f2df4c3df410fcd,0xf601df64a4df7c07,0xf2bb3df3d3df343d,0x1b2000f805df5c3d,0xf21e8ff41df704df,0xb9d3df9bd3df5c3d,0xbc3df4b3df1d3df3,0x43b49173b9173b47,0xd3df0d4dffdcc3df,0xfc23dfdc3df52f9d,0x2d3df4f71df1fd3d,0xf0df210f38f0e3df,0xc3df3d3df93b11b9,0x4e3df3f3dfcb3dfe,0x456f04d3df9f41df,0x9db0df043b98c3df,0x4df094b043b9c3df,0xfdc3df43b1e3df11,0x23df601df610f704,0xdf10fbc3df2d3df4,0x2dfab3df601df5d3,0xf10f214df6c3df5a,0xdf4d3df601df6d3d,0x5b3dfb7f2e3dfed3,0x4df7b04f52f793df,0xf3e3df93b9041938,0x90494974f2df5d3d,0xe3df921f3df3c3df,0x2df4914cbf6d3df4,0xf484dfde3df64131,0xffd3df0cff41df62,0x3df62fbd3df19d3d,0xc3df0e3dff41df3e,0x962f24f3dfdb3df4,0xf2e3df1e3dfed3df,0xc039a4290a748f11,0x0f34cf401df11b2a,0x0f03623df401df17,0x70f4401df6e3df57,0xf8e3df401df7e3df,0xf9e3df210f03ab2d,0xf747474893df401d,0x457f2dfde3df9b3d,0xfee3df0f3df54545,0x3dfdba58f21ffe3d,0xdf023f2f3df0c2be,0xfae3df10f04b2b75,0x1df28c1df23b5f3d,0x8c1df62f0c3df28c,0x10f0331f5f3df29b,0xb180723b6f3df70f,0x69b15151b1743df1,0xf037c3df2108109b,0xbe95df08b1b1fb0d,0xdfe23df8b01b5df8,0x5df8beb0df8b02b5,0x3df6a0df76b3df0b,0xdf8f3df6a0df8b8c,0xcf09f2df7f3dfbb2,0xdf58c3df0b5df8b2,0xb08b1f95df08b6a0,0x8b1010cb5df8bfc8,0x9c3df6a0df77b3df,0xfd3faf3df6a0df8b,0xf7b5dffc0dbf9f3d,0x08108b6a0df59c3d,0xd5df08035ac3df31,0xdf0304dfbc3df3bd,0xdd5dfee5dfc8f9d0,0xd0df0404df3b10f2,0x2504df70f2133dfe,0xf4b1206df6c14d3b,0x6df81bef3df2cc3d,0xdfa04dfdc3df1022,0x16df121b233df223,0x021b2333df1b2529,0x1b2be5df0602036b,0xdf70f0303780df02,0xc3df2101028d0704,0x234f021b11c8025e,0x3df5cb3df20026df,0x20ed5df433df5bdf,0x380b04df70f3f5df,0x3bfc3df102ce5df0,0xd3df10108025e3df,0x232de5df08070f20,0x4df70f1d3df3f5df,0xf70f23f5dfd8f0c0,0x0df021bd04dfbf3d,0xbcf3df70f7f5df6d,0xb0f326df633df021,0xe04df7f3df3b10f2,0xf5df0426df6f0df0,0xb2f04df9f3df10f2,0xe5df326df0733df5,0xdfa9f03b12d3df2e,0x016b023d3df100e5,0xeb3df34f5dffe5df,0x5d41df014df4d3df,0xdf02166df1bdf3df,0xf5df03c41df52ee3,0x3dffe3df5f5df020,0x4df014df7e3df26d,0x7d3dfdba02820a00,0x04df658d3df45452,0x1b29d3dfdba1b212,0x1b820acb1bc04df2,0xdf1b2bd3dfdba102,0x1b262f21833df304,0xcf5126404dfb04df,0xb9b21a33df1b21b3,0x151b11c8604df62d,0x4df1b5db3df2034f,0xd3dfdba1028abb80,0x2f2066fa04df1b2d,0xdfe04df21b8f3df6,0x386df1aa0df1bd04,0xf04df21baf3df62f,0x3dfed3dfa86dfdb8,0xfa319b212021b28e,0xb2fd3dfdba1bc33d,0x0df3672dfd04df2d,0xdf10cd1cfd41df56,0xdf404dfe04df0304,0x6df504dfd04df2b3,0xf5cfd41df560dfb8,0xf5f3dffb3df12f3d,0xdf1e3df5c3dff04d,0x0df9e3df6f3df2e3,0x04df993dfd41df56,0xa6df328251b567f8,0xdf25286df0282027,0x3f014df54e3df0f3,0xf0836f1b13f0df73,0xf4e73df1b5153f0d,0x323a21b314df3f0d,0x3b12b0f01807a21b,0xf714df614df3f5df,0xdf188e1df1b2814d,0xa1021b520a21b843,0x14df14191911b2db,0xa14df102b0f0380a,0x3df1b63d0df1c212,0xf1b3d0df1021b5f3,0x1b124df3d0df943d,0xdf0a1a2b0a2024df,0x0202052020a02c76,0xc0f718b043b09469,0xdf524df424df0fc7,0xdf92b192b0907a43,0xdc5df7a261926624,0xb3df606064f01720,0x4df00f303924df05,0xf03b24df20a4df4b,0xa25df889f852924d,0x103a24df825f15df,0x03c24df0302ce5df,0xa40e24df80616323,0x036031727a3032a3,0x4df0cd0303203031,0x24df06b924df78a2,0xb0d95df10919109f,0x631a2b6a24b14b14,0xa2b02de1dfa23230,0x1021b520a21b1581,0x134df1b2034dfdba,0x23023de1df253032,0x323023433b32d6f3,0xb0231212705dfd6f,0x34df6cf11b31b243,0xf302401b323028d2,0x3130434df21b334d,0x434dfc43df402df1,0x1df80f321b3234df,0x02c4f3aba2302380,0x3230334f31b13212,0x1313ab031323021b,0x64df0270150101ab,0x0212b020934df52e,0x1010834df5272917,0x525258225df25212,0xa2b0232320171701,0x2b19abe5df2b92b1,0xdf320314ba2b624b,0x3120321b32032cc5,0x526df3a207320306,0x2327a727041a2b02,0xa2bcc5df5ba27270,0x212123d5df322b21,0x2a34df732835274c,0xdf0a1a02c76df020,0xb0a1a2b0a1a2b486,0x82828a6df3a201a2,0x0a02052502027a25,0x0272db7057020a02,0x4147b21272db7047,0x7b71df2f8f0107b2,0x720720b34dfc34df,0x010fc7c0f718b072,0xb0b72017124077cf,0x5062120272727307,0x6b2041232702025a,0xac0323f34df107c0,0xa7a2726b0b3db6b2,0x2b3df727a05b34f3,0x0203f34df09f03cd,0xf17b107b01072053,0x76b0b3120507914d,0x65060267676716b0,0x0fc176b5df101909,0x3df171bd01461df6,0xf424df0053df107b,0xf07544df10bd344d,0xdf524df444df644d,0xb44df021df979744,0xdf94bc44dff44df3,0xdf992f7c44df9021,0x3cbbf2dfd44dfe44,0xdf7ad3bc54df5dad,0x54dfad3b434cb754,0xb7492ad3ad3b9792,0xb14f354df454df93,0xada54df27d222dfb,0x77dadbbe54dfadbb,0xfd4f3ab3b3ad4373,0x747ba44df737954d,0xad06f743bf54df74,0x254df36bf12df737,0x4df554df32354df7,0xf574c736bf12df06,0xff54df2ad325522d,0xfad064df3ad5454d,0xf91082dfd54df3e6,0xb686df6315df215d,0x0143b1213b420692,0xf7fc7143b1263b42,0x763b4767b17176c0,0x8201323133b43272,93702873291]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[Kt,Jb,Ja,JD,Jf,Jd,Je],[0x5050505055555050,Jb,Ja,Jc,Jf,Jd,Je],[Xa,Kv,Jb,Ja,Jc,Jf,Jd,Je],[Xa,Kv,Jb,Ja,Jc,Jf,Je],[Xa,Jb,Ja,Jc,Jf,Jt,Je],[XR,Js,Ja,Jc,Jf,Jd,Je],[XR,Jb,Ja,Jc,Jf,Jd,Je],[XR,Ja,Jc,Jm,Jf,Jd,Je],[0x50505050ffff5050,Jb,Ja,Jc,Jf,Jd,Je],[0x5050555500000000,Jb,Ja,Jc,Jf,Jd,Je],[0x5050555550505050,Jb,Ja,Jc,Jf,Jd,Je],[0x5050f0f000000000,KV,Jb,Ja,Jc,Jf,Jd],[0x5050fafa5050fafa,Jb,Ja,Jc,Jf,Jd,Je],[KR,Jh,Jb,Ja,Jc,Jf,Jg],[KR,Jh,Jb,Ja,Jc,Jj,Jd,Je],[KR,KE,Jb,Ja,Jc,Jf,Jd,Je],[KR,Jb,Ja,Jc,JD,Jf,Jd,Je],[KR,Jb,Ja,Jc,Jf,JV,Je],[JQ,Jh,Jb,Ja,Jc,Jf,Jg],[JQ,Jh,Jb,Ja,Jc,Jj,Jd,Je],[JQ,JX,Jb,Ja,Jc,Jf,Je,Jg],[JQ,Jn,Jb,Ja,Jc,Jd,Je],[JQ,Jb,Ja,Jc,Kh,Jd,Je],[JQ,Jb,Ja,Jc,JD,Jf,Jd,Je],[JQ,Jb,Ja,Jc,J0,Jf,Jd,Je],[JQ,Jb,Ja,Jc,Jm,Jj,Jd,Je],[JQ,Jb,Ja,Jc,Jf,J6,Je],[JQ,Jb,Ja,Jc,Jf,Vn,Je],[JQ,Jb,Ja,Jc,Jf,JV,Je],[JQ,Jb,Ja,Jc,Jf,Jt,Je],[JQ,Jb,Ja,Jc,Jf,JS,Je],[JQ,Jb,Ja,Jc,Jj,Je,Jg],[Kv,Jh,Jb,Ja,Jc,Jf,Je],[Kv,Zk,Js,Jb,Ja,Jc,Jf,Je],[Kv,Js,Ja,Jc,Jm,Jf,Jd,Je],[Kv,Js,Ja,Jc,Jm,Jf,Je],[Kv,Jb,Ja,Kc,Jc,Jf,Je],[Kv,Jb,Ja,Jc,J0,Jf,Jd,Je],[Kv,Jb,Ja,Jc,J0,Jf,Je],[Kv,Jb,Ja,Jc,Jm,Jf,Je],[Kv,Jb,Ja,Jc,Jf,Jt,Je],[Kv,Jb,Ja,Jc,Jj,Je],[0x5555050500000000,Jb,Ja,Jc,Jf,Jd,Je],[Xb,Jb,Ja,Jc,Jf,Jd,J6,Je],[Xb,Jb,Ja,Jc,Jf,Jd,Je],[KZ,Jb,Ja,Jc,Jf,Jd,Ji,Je],[KZ,Jb,Ja,Jc,Jf,Jd,Je],[0x5555505050505050,Jb,Ja,Jc,Jf,Jd,Je],[XU,Jb,Ja,Jc,Jf,Jd,JS,Je],[XU,Jb,Ja,Jc,Jf,Jd,Je],[XU,Jb,Ja,Jc,Jf,JS,Je],[J2,JX,Jb,Ja,Jf,Jd,Je],[J2,Jb,Ja,Jc,Jf,Jd,Je,Jg],[J2,Jb,Ja,Jc,Jf,Ji,Je,Jg],[J2,Jb,Ja,Jc,Jf,Je,Jg],[J2,Jb,Ja,Jc,0xff55ff50ff55ff50,Jd,Je],[J2,Jb,Ja,Jc,Jj,Jd,Je],[J2,Jb,Ja,JB,Jf,Jd,Je],[J2,Jb,Ja,Jj,Jd,Ji,Je],[J2,Ja,Jc,Jm,Jf,Jd,Je],[J2,Ja,Jc,Jf,Jd,Jo,Je],[J2,Ja,Jc,Jf,Jd,Kd,Je],[QD,Jb,Ja,Jc,Jf,Jd,Je],[Jh,Kx,Jb,Ja,Jc,Jf,Jd],[Jh,Kx,Ja,Jc,Jf,Jd,Je],[Jh,Zf,Jb,Ja,Jc,Jf,Jd,Je],[Jh,Xd,Jb,Ja,Jc,Jf,Jd,Je],[Jh,KV,Jb,Ja,Jc,Jf,Jd],[Jh,XY,Jb,Ja,Jc,Jd,Je],[Jh,K0,Jb,Ja,Jc,Jf,Jd,Je],[Jh,K0,Ja,Jc,Jf,Jd,Je],[Jh,JX,Jb,Ja,Jc,Jf,Jd,Jg],[Jh,JX,Jb,Ja,Jf,Jd,Ji,Je],[Jh,VM,Ja,Jc,Jf,Jd,Je],[Jh,KE,Js,Jb,Ja,Jc,Jf,Jd],[Jh,KE,Jb,Ja,Jc,Jf,Jd,Jg],[Jh,KE,Jb,Ja,Jf,Jd,Ji,Je],[Jh,KE,Ja,Jm,Jf,Jd,Je],[Jh,Xe,Jb,Ja,Jf,Jd,Je],[Jh,0xa0a0f0f0f0f0f0f0,Jb,Ja,Jf,Jd,Je],[Jh,Jn,Jb,Ja,Jc,Jd,Je],[Jh,JC,Jb,Ja,Jc,Jd,Je],[Jh,Kz,Jb,Ja,Jc,Jf,Ji,Je],[Jh,Kz,Jb,Ja,Jc,Jj,Jd,Je],[Jh,QE,Ja,Jc,Jf,Jd,Je],[Jh,KS,Jb,Ja,Jc,Jf,Jd,Je],[Jh,Js,Jb,Ja,Jc,Jf,Jd,Jg],[Jh,Js,Ja,Jc,Jm,Jf,Jd],[Jh,Js,Ja,Jc,Jf,Jd,Jv],[Jh,VN,Ja,Jc,Jf,Jd,Je],[Jh,J5,Jb,Ja,Jc,Jf,Jd,Jg],[Jh,Jb,Xj,Ja,Jc,Jf,Jd,Je],[Jh,Jb,JU,Ja,Jc,Jf,Jd],[Jh,Jb,JU,Ja,Jc,Jf,Jd,Je],[Jh,Jb,JU,Ja,Jc,Jf,Jd,Jg],[Jh,Jb,Qx,Ja,Jc,Jf,Jd],[Jh,Jb,0xafaf0000ffff0000,Ja,Jc,Jf,Je],[Jh,Jb,X5,Ja,Jc,Jf,Jd],[Jh,Jb,QG,Jc,Jf,Jd,Je],[Jh,Jb,Jr,Jc,Jf,Jd,Je],[Jh,Jb,Ja,Kc,Jc,Jf,Jd,Jg],[Jh,Jb,Ja,QI,Jc,Jf,Jd,Jg],[Jh,Jb,Ja,Jc,Qa,Jf,Jd,Je],[Jh,Jb,Ja,Jc,VT,Jf,Jd,Je],[Jh,Jb,Ja,Jc,QJ,Jf,Jd],[Jh,Jb,Ja,Jc,Kh,Jd,Je],[Jh,Jb,Ja,Jc,KB,Jf,Jd,Je],[Jh,Jb,Ja,Jc,JB,Jf,Jd,Je],[Jh,Jb,Ja,Jc,Q0,Jf,Jd,Je],[Jh,Jb,Ja,Jc,JD,Jf,Jd,Jg],[Jh,Jb,Ja,Jc,JD,Ki,Jd,Je],[Jh,Jb,Ja,Jc,JD,Jj,Jd,Je],[Jh,Jb,Ja,Jc,JD,Vv,Jd,Je],[Jh,Jb,Ja,Jc,Vl,Jf,Jd,Je],[Jh,Jb,Ja,Jc,Vr,Jf,Jd,Je],[Jh,Jb,Ja,Jc,JG,Jf,Jd],[Jh,Jb,Ja,Jc,J0,Jf,Jd,Je],[Jh,Jb,Ja,Jc,Jm,Jj,Jd,Je],[Jh,Jb,Ja,Jc,Jf,JO,Jg],[Jh,Jb,Ja,Jc,Jf,Jd,Xt],[Jh,Jb,Ja,Jc,Jf,Jd,JI,Je],[Jh,Jb,Ja,Jc,Jf,Jd,J6,Je],[Jh,Jb,Ja,Jc,Jf,Jd,QN,Je],[Jh,Jb,Ja,Jc,Jf,Jd,Yp,Je],[Jh,Jb,Ja,Jc,Jf,Jd,JR],[Jh,Jb,Ja,Jc,Jf,Jd,Jt],[Jh,Jb,Ja,Jc,Jf,Jd,Jt,Je],[Jh,Jb,Ja,Jc,Jf,Jd,Kk,Je],[Jh,Jb,Ja,Jc,Jf,Jd,JS,Je],[Jh,Jb,Ja,Jc,Jf,Jd,Ji,Jg],[Jh,Jb,Ja,Jc,Jf,Jd,Jau,Je],[Jh,Jb,Ja,Jc,Jf,Jd,Qn],[Jh,Jb,Ja,Jc,Jf,Jd,JaA],[Jh,Jb,Ja,Jc,Jf,Jd,Q2],[Jh,Jb,Ja,Jc,Jf,Jd,Km],[Jh,Jb,Ja,Jc,Jf,Jd,JaB],[Jh,Jb,Ja,Jc,Jf,Jam,Je],[Jh,Jb,Ja,Jc,Jf,JV,Ji,Je],[Jh,Jb,Ja,Jc,Jf,Jt],[Jh,Jb,Ja,Jc,Jf,Jt,Je],[Jh,Jb,Ja,Jc,Jf,Jo,Jg],[Jh,Jb,Ja,Jc,Jf,JS,Je],[Jh,Jb,Ja,Jc,Jf,Ji,Je,Jg],[Jh,Jb,Ja,Jc,Jf,Ji,Jg],[Jh,Jb,Ja,Jc,Ki,Jd,Ji,Je],[Jh,Jb,Ja,Jc,Ki,Jd,Je,JW],[Jh,Jb,Ja,Jc,Ki,Jd,Je,Jg],[Jh,Jb,Ja,Jc,Ki,Jd,Jg],[Jh,Jb,Ja,Jc,Jj,JO,Jd,Je],[Jh,Jb,Ja,Jc,Jj,Jd,JV,Je],[Jh,Jb,Ja,Jc,Jj,Jd,Jo,Je],[Jh,Jb,Ja,Jc,Jj,Jd,Ji,Je],[Jh,Jb,Ja,Jc,Jj,Jd,Je,Jv],[Jh,Jb,Ja,Jc,Jj,Jd,Je,JW],[Jh,Jb,Ja,Jc,Jj,Jd,Je,Jg],[Jh,Jb,Ja,Jc,Jj,Jd,Jg],[Jh,Jb,Ja,KB,Jf,Jd,Je],[Jh,Jb,Ja,JB,Jf,Jd,Je],[Jh,Jb,Ja,JD,Jf,Jd,Ji,Je],[Jh,Jb,Ja,Jj,Jd,Ji,Je],[Jh,Qw,Ja,Jc,Jf,Jd,Je],[Jh,QF,Ja,Jc,Jf,Jd,Je],[Jh,Qi,Ja,Jc,Jf,Jd,Je],[Jh,Jr,Jc,Jf,Jd,Je],[Jh,Ja,Jc,Vq,Jf,Jd,Je],[Jh,Ja,Jc,JD,Jm,Jf,Jd,Je],[Jh,Ja,Jc,JD,Jf,Jd,Je,Jv],[Jh,Ja,Jc,JD,Jf,Jd,Je,Q4],[Jh,Ja,Jc,Ye,Jf,Jd,Je],[Jh,Ja,Jc,JG,Jm,Jf,Jd],[Jh,Ja,Jc,VU,Jf,Jd,Je],[Jh,Ja,Jc,Jm,Jf,Jd,Ji,Je],[Jh,Ja,Jc,Jm,Jf,Jd,Je,JW],[Jh,Ja,Jc,Jm,Jf,Jd,Je,Jg],[Jh,Ja,Jc,Jm,Jf,Jd,Jg],[Jh,Ja,Jc,Jm,Ki,Jd,Je],[Jh,Ja,Jc,Jm,Jj,Jd,Je],[Jh,Ja,Jc,Jf,Jd,Ku,Je],[Jh,Ja,Jc,Ki,Jd,Je,Jv],[Jh,Ja,Jc,Jj,Jd,Je,Jv],[Jh,Ja,JD,Jm,Jf,Jd,Je],[0x5555555500005050,Jb,Ja,Jc,Jf,Jd,Je],[XW,Jb,Ja,Jc,Jf,Jd,Je],[0x5555555550500000,Jb,Ja,Jc,Jf,Jd,Je],[Vd,Jb,Ja,Jc,0xff55ff55ff50ff50,Jd,Je],[Vd,Jb,Ja,Jc,Jj,Jd,Je],[Vd,Ja,Jc,Jm,Jf,Jd,Je],[JT,JX,Jb,Ja,Jc,Jf,Jd,Je],[JT,0xa0a0a0a0a0a0f0f0,Jb,Ja,Jc,Jf,Jd,Je],[JT,J5,Jb,Ja,Jc,Jf,Jd,Je],[JT,Jb,Ja,QI,Jc,Jf,Jd,Je],[JT,Jb,Ja,Jc,Vk,Jf,Jd,Je],[JT,Jb,Ja,Jc,Jf,Jd,Ji,Je],[JT,Jb,Ja,Jc,Jf,Ji,Je,Jg],[JT,Jb,Ja,Jc,Yj,Jd,Je],[JT,Jb,Ja,Jc,Yj,Jd,Je,Jg],[JT,Jb,Ja,Jc,Jj,Jd,Je],[JT,Jb,Ja,Jc,Jj,Jd,Je,Jg],[JT,Ja,Jc,Jm,Jf,Jd,Je],[JT,Ja,Jc,Jm,Jf,Jd,Je,Jg],[JT,Ja,Jc,Jf,Jd,Jo,Je],[JT,Ja,Jc,Jf,Jo,Je,Jg],[0x5555555555555050,Jb,Ja,Jc,Jf,Jd,Je],[Kx,Js,Ja,Jc,Jf,Jd,Je],[Kx,Jb,Ja,Jc,Jf,Jd],[Kx,Jb,Ja,Jc,Jf,Jd,Je],[Kx,Jb,Ja,Jc,Jf,Jd,Jv],[Kx,Ja,Jc,Jf,Jd,Je],[Zf,Jb,Ja,Jc,Jf,Jd,Je],[QS,Js,Jb,Ja,Jc,Jf,Jd,Je],[QS,Jb,Ja,Jc,Jf,Jd,Je],[K9,Jb,Ja,Jc,Jf,Jd,Ji,Je],[K9,Jb,Ja,Jc,Jf,Jd,Je],[Vo,Jb,Ja,Jc,Jf,Jo,Je],[Vo,Jb,Ja,Jc,Jf,Je],[XX,Jb,Ja,Jc,Jf,Jd,Je],[Xd,Jb,Ja,Jc,Jf,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1170) (nx := stop_x_6) (decHints stop_P 2159 [0x757072126219b6df,0x522d20425272763b,0x13b48f1df022d204,0xf1df42d8f1df2d20,0x3231033b43422d48,0x727030572172db34,0x105312db76721272,0x41012db053131320,0x3281f12b8f4df010,0x4df01d4df1262016,0x4df1b94dfab4df1a,0x3564df0ab3df1066,0x194df9bb4df3d4df,0x864df764df8a94df,0x5d05dffd5df564df,0x4df08b44df0280df,0x5e5df018db239266,0xf2b10265df6976df,0xdb4df2a4df01864d,0xac964df0bb3df101,0x4df094df9eb4df30,0x4dfc64df4a94df5b,0x5df0e5df964df0f6,0xf48dc8108254dfa0,0xdf858535df28961d,0xf20961dfb15dfb25,0x4df8284b64df961d,0x76df5d16c1dfdca6,0xf66c1df125d80f14,0x4db23209211b6c1d,0xf5dab243b6c24b20,0x1e2df1bb64dfb55d,0x4df01020c76df203,0xf01cb1651a83dfe6,0x4df0106d76df6e5d,0x15df30e76df203f6,0x5d01404104103b40,0x1cb100c0ed0f76df,0x64df086df7e5df03,0x64df0802964df08a,0x2d3041413b42d21d,0xb2d074df021174df,0xf81df374df374df9,0x102e81df12de81df,0x202d20410109e5df,0x4dfcd2df2044b24b,0xf2761df174df2007,0xe81df6018124761d,0x432041402e81df14,0xd22d040404374df0,0xa1df49a1df804022,0xb63b192b74202d09,0xdf13206bc86df692,0xb1515121651dfb83,0xdf651df6651df16e,0xb3df39f05b501474,0x102b1574df874dfd,0x12b61f1df13b1515,0xdf16774df2bcb3df,0xb12063b252020674,0x50df1cb30c05012d,0x1cb6cb16cbeb15df,0x0c1ed1f76df5d1cb,0x8126261c1cb31cb1,0x74df06b062120630,0x82dfa74df1fb3df5,0xdf674df101f01df1,0xdfeb3df1f01df895,0x56a93df1974dff01,0x1df2126a12160282,0x0cb3b25d421df285,0x1df32851df2774df,0xe4f974df5d2cb285,0xf2126a1206028201,0xf250991df252851d,0xdf232851df20874d,0xf243fa74dfcb2851,0x021306313a10218a,0x202261df21b74df3,0xf0c3df2261df1015,0xff74df084df2261d,0x41e4df21e11df041,0x74e4df2b3b46463b,0x0aa3df12b07e4df1,0x0b51df91402184df,0x43b1020481f22b14,0x3df0409505df103b,0x4df03b402c3df60b,0x74153dfb71df1484,0x44df74b71df384df,0x2f5dfef2df484df9,0x5a4df07c354df10f,0x1c3db2386df584df,0x584df00f454df62f,0xc44dfd91df17172b,0xc05df664df684df6,0x6a4df67cd44df10f,0x5df3280df52784df,0xdf00fe44df62f1b0,0x969191802df91784,0x692b09790699b097,0x1dfb84df1d8b4df0,0xf465f325df8525c1,0x84dfc11df2ebc11d,0xf95f984dfb84df4a,0x55dff84df68f884d,0xa3dfe45df9c40df5,0xdfeaf155df764df9,0xdfcc4ebc40df4d45,0xdf43c3dfe84dfc40,0xeb2dfd84dfa2ff84,0xf55df3003dfc84df,0x4c3df64f108b05df,0xf75fd45df83294df,0x78f294df47c91c4d,0xf394df9049233b97,0x2c51df075df2203d,0x2dfcc4df612132f0,0x94df042d4df014b0,0x7c09049209023b45,0x206c026694df032f,0x3df6f51dfc05df60,0xe0df794dfb73df6c,0x4df6994dff51df19,0xdf010401195df089,0xdf632f7caa2df295,0x07c3df6062b51b93,0x51019619109a94df,0xf909494df0972691,0xc178b5df1090494d,0x9cf609c3df17060f,0xf0b0fc94df594df0,0x4df07ca14df6a85d,0x7c614df6b85df19a,0x4f1dfe94df9a4df0,0x9b4df7d3df0fb272,0xf041d55df3db2521,0xf0ac3df10102f94d,0x901576df91910a4d,0xf269168d3df91926,0xf15e5df02521d05d,0x4df140bb4df4ad3d,0x16e5df02721cb21a,0xdf040eb4df4bd3df,0xc4df10f6403b42a4,0xa1f141db508f67c0,0x0405d4dfe45df929,0x4df6d4dfe45df929,0xdf2413b0c20c214d,0xdfcd3df039f21e05,0x3df12b60122b11c4,0x2aa4df63a4df2bcc,0xdf97b21413b6c24b,0x051df29a84df4f45,0x3df1013040f3a4df,0x4df2b4df01d4dfdc,0x3df1b31b5b41418a,0xb486df4a4df43b45,0xb50140165df315b6,0xdf5b55a4df1c31c5,0x636a4df39f120e55,0x3b4df2bec3df62b0,0xf2649e0df4646414,0xd20132f640304612,0xdfa65df21726df07,0xf8a4df2c4df41dd3,0xfb65df310305586d,0xd3dfe65df6019a4d,0x062039fdb23c4dfe,0x09154b4df0fc3df6,0x265b4df00d3df106,0x94b65043b6464047,0x1df1686df92b6976,0xdf3786df6919161f,0xc4df0e3df105b346,0x4df22b2d4df464f4,0xdf794df32f13b468,0xb49e0dfcc4df49e0,0x043b0a2df2d94df3,0x1c85df2b03b4322b,0x1b1f2142b2d4df14,0x85df1a21df632f14,0xf76f3d3df1a21dfe,0xf16b4dfa21df694d,0xe0df32fc93df234d,0xf31ed1886df92b19,0xdf19a4df9191c65d,0xe3dff85df106b986,0xc4df64f015c4df01,0x1f0dfba4df784df0,0xf65df674df574df1,0x4df64f095df894df,0xd3df5c3dfdc4df58,0xf18cf1f0df2e3df4,0xc4df1f0df7b4df64,0xf0dff34dfe94df06,0xf05219a4dfd93df1,0xe3df075df218346d,0xdf106c0ba4df00f3,0x5df6d51df0146195,0x1df5d3df6d51df29,0xdf817cba4df67cd5,0x3d4dfd56df034055,0xdf2b4dfdd92c4df4,0xf03864df155df780,0x55df47c303df4c4d,0xfca4df9f0df83833,0xf5257af3b4df6b4d,0x75df2774df83455d,0xb4df94e3df7d4df1,0xb0dfb84df555df47,0x252ea4df9c94df4d,0xdf808d4df4b655df,0xf5c4df0395df3755,0xdf022f2b4df40b4d,0x0564dfc84df7c1b0,0xf495df994df6a2df,0xdf6d3dffc4df1b0d,0x2964df6b4df7c884,0x3c4df7b4df01b0df,0xf7c924df0bf6c4df,0x1022fddfa4df1b4d,0x976df01081d05df2,0xdfcb4df0ad3df62b,0xf01081f05df21ab4,0x4df0bd3df606d76d,0x786dfdb25db4dffb,0x4df000f62f1f55df,0xfd84df00f7e0df0c,0x9a6df34c4df0855d,0x75df2874df8294df,0x0200f984df7e0df2,0x3c4df900f7e0df02,0x16f53f6c4df5c4df,0x4191651969191097,0xc4df1017622b0691,0x4df594df8c4df077,0xdf21915d4df9719c,0xf90db0dfc34df7c4,0x904d4dfc34dfac4d,0x81df1c81df069160,0x4df6bc4df1cc3dfc,0x75df106191972bec,0x4bdc4df7d4df62f3,0xdf1914b6df08d4df,0x0fd31df5b6df6d31,0x93dfdc4dffc4df61,0xdf9619191515191e,0x2955dfe84df905d4,0x1df8d4df7d4df949,0x4df994f0bc4df930,0x63d4df2b02b88ffc,0xf0401d4df2b034df,0x34df02bdb0df8c4d,0x4df04f84dfdb0dfb,0x19d81df0db0df79c,0x919096d4df6d81df,0xdf05e3df10515210,0x6641df90919099d4,0x029490303b292191,0x3b27f5df0a102929,0xdf5120ac554df70f,0x01ac154df70f0be1,0x53f5df6101ac03b2,0x51ac714df106d5df,0x215b520ac70f1db2,0xdfed4df5b8e3df0c,0x9e3df064f106bd86,0x5210a1df1fd4df01,0x3df60a1df16401df,0xac1012610b1ac16e,0xbd4dfac5252e0df0,0xf2e0df20430945df,0xacad4df7e3df0e4d,0x1bfed4df02e0df03,0x4df03207c3a45df8,0x51181dfacdd4dffd,0xe4df670f181df101,0x63560f93df132600,0xf2b1202020520310,0xf1416e4df0175e4d,0x2df1012164dfe11d,0xc7f203b4e11df4ba,0x3df1074140105250,0xe4df040201401065,0x3b23e4df04e11df2,0x98e4df0ba3df1704,0x05259e4df0202020,0xdfbe4df0ae3df601,0xbe3df39f17103ae4,0xb382df1f4df2f4df,0x81f3b43b14031502,0x14c61df10b1fe4df,0xc61df4140b23f4df,0xc61df410162264df,0xf942b030191010b4,0x9030b51df9715f4d,0x3df6f4df9b51df92,112]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[KV,Jb,Ja,Kc,Jc,Jf,Jd],[KV,Jb,Ja,Jc,Jm,Jf,Jd],[KV,Jb,Ja,Jc,Jj,Jd],[KV,Jb,Ja,Jc,Jj,Jd,Je],[VK,Jn,Jb,Ja,Jc,Jd,Je],[Qu,Jn,Jb,Ja,Jc,Jd,Je],[VL,Jb,Ja,Jm,Jf,Jd,Je],[VL,Jb,Ja,Jf,Jd,Je],[0x5f5f0a0a5f5f0a0a,Jb,Ja,Jc,Jf,Jd,Je],[0x5f5f0f0f55550000,Jb,Ja,Jc,Jf,Jd,Je],[0x5f5f50505f5f5050,Jb,Ja,Jf,Jd,Ji,Je],[0x5f5f555500000000,Jb,Ja,Jc,Jf,Jd,Je],[0x5f5f55550f0f0000,Jb,Ja,Jc,Jf,Jd,Je],[XZ,Jb,Ja,Jc,Jf,Jd,Jg],[K0,Jb,Ja,Jc,Jf,Jd,Je],[0x5f5f5f5f5f5f0000,Jb,Ja,Jc,Jf,Jd,Je],[JX,Jb,KA,Ja,Jc,Jf,Jd,Je],[JX,Jb,Qx,Ja,Jc,Jf,Jd,Je],[JX,Jb,Vf,Ja,Jc,Jf,Jd,Je],[JX,Jb,Jr,Jc,Jf,Jd,Je],[JX,Jb,Ja,Jc,Jf,Jd,JR,Je],[JX,Jb,Ja,Jc,Jf,Jd,Ku,Je],[JX,Jb,Ja,Qa,Jf,Jd,Je],[JX,Jb,Ja,JB,Jf,Jd,Je],[JX,Jb,Ja,Jm,Jf,Jd,Je,Jg],[JX,Jb,Ja,Jf,Jd,JE,Ji,Je],[JX,Jb,Ja,Jf,Jd,Kk,Je],[JX,Jb,Ja,Jf,Jd,Ji,Je,Jv],[JX,Jb,Ja,Jf,Jd,Kd,Je],[JX,Jb,Ja,Jf,Ji,Je,Jg],[VM,Ja,Jc,Jm,Jf,Jd,Je],[0xa0a0a0a0f0f0a0a0,Jb,KA,Ja,Jc,Jf,Jd,Je],[KE,Kz,Jb,Ja,Jc,Jf,Jd,Je],[0xa0a0a0a0ffffa0a0,Jb,Ja,Jc,Jf,Jd,Je],[Zj,Ja,Jc,Jm,Jf,Jd,Je],[Xe,Js,Jb,Ja,Jf,Jd,Je],[Jn,Jb,Ja,Jc,Jm,Jd,Je],[Jn,Jb,Ja,Jc,JO,Jd,Je],[Jn,Jb,Ja,Jc,Jd,Vx,Je],[Jn,Jb,Ja,Jc,Jd,Jo,Je],[Jn,Jb,Ja,Jc,Jd,Ji,Je],[Jn,Jb,Ja,Jc,Jd,Je,Q3],[Jn,Jb,Ja,Jc,Jd,Je,Jv],[Jn,Jb,Ja,Jc,Jd,Je,JW],[Jn,Jb,Ja,Jc,Jd,Je,Jg],[Jn,Jb,Ja,Jd,Ji,Je],[Jn,Ja,Jc,Jm,Jd,Je],[JC,Jb,Ja,Jc,Jd,Je],[Xh,Jb,Ja,Jc,Jd,Je],[JK,Jb,Ja,QH,Jc,Jf,Jo,Je],[JK,Jb,Ja,Jc,Kh,Jd,Je],[JK,Jb,Ja,Jc,JG,Jf,Jd,Je],[JK,Jb,Ja,Jc,Jf,JS,Je],[Kz,Jb,Ja,Jc,JD,Jf,Jd,Je],[0xaaaa0a0aaaaa0000,Jb,Ja,Jc,Jf,Jd,J6,Je],[QE,Jb,Ja,Jc,Jf,Jd,Je,Jg],[QE,Ja,Jc,Jf,Jd,Jo,Je],[Xi,Jb,Ja,Jc,Jf,Jd,JS,Je],[Xi,Jb,Ja,Jc,Jf,JS,Je],[J9,Jb,Ja,Jc,Jf,Jd,JE,Je],[J9,Jb,Ja,Jc,Jf,Jd,Je,Jg],[J9,Jb,Ja,Jc,Jf,Ji,Je,Jg],[J9,Jb,Ja,Jj,Jd,Ji,Je],[J9,Ja,Jc,Jm,Jf,Jd,Je],[J9,Ja,Jc,Jf,Jd,Jo,Je],[J9,Ja,Jc,Jf,Jd,Kd,Je],[KS,Jb,Ja,Jc,Jf,Jd,Ji,Je],[KS,Jb,Ja,Jc,Jf,Jd,Je],[Js,Jb,Xj,Ja,Jc,Jf,Jd,Je],[Js,Jb,JU,Ja,Jc,Jf,Jd,Je],[Js,Jb,VO,Ja,Jc,Jf,Jd,Je],[Js,Jb,QG,Jc,Jf,Jd,Je],[Js,Jb,Jr,Jc,Jf,Jd,Je],[Js,Jb,Jr,Jc,Jf,Jd,Jv],[Js,Jb,Ja,VQ,Jc,Jf,Jt,Je],[Js,Jb,Ja,VS,Jc,Jf,Jt,Je],[Js,Jb,Ja,Vj,Jc,Jf,Jd,Jv],[Js,Jb,Ja,Jc,Kh,Jd,Je],[Js,Jb,Ja,Jc,Yd,Jf,Jd,Je],[Js,Jb,Ja,Jc,Jf,Jd,J6,Je],[Js,Jb,Ja,Jc,Jf,Jd,JV,Je],[Js,Jb,Ja,Jc,Jf,Jd,JE],[Js,Jb,Ja,Jc,Jf,Jd,JS,Je],[Js,Jb,Ja,Jc,Jf,Jt,Je,Jg],[Js,Jb,Ja,Jc,Jf,JS,Je],[Js,Jb,Ja,Jc,Jf,Ji,Je,Jg],[Js,Jb,Ja,Jc,Jj,JO,Jd,Je],[Js,Jb,Ja,Jc,Jj,Jd,Je,Jg],[Js,Jb,Ja,JB,Jf,Jd,Je],[Js,Jb,Ja,Jj,Jd,Ji,Je],[Js,Qw,Ja,Jc,Jf,Jd,Je],[Js,QF,Ja,Jc,Jf,Jd,Je],[Js,Qi,Ja,Jc,Jf,Jd,Je],[Js,Jr,Jc,Jf,Jd,Je],[Js,Ja,Jc,Vq,Jf,Jd,Je],[Js,Ja,Jc,QL,Jm,Jf,Jd,Je],[Js,Ja,Jc,Ye,Jf,Jd,Je],[Js,Ja,Jc,VU,Jf,Jd,Je],[Js,Ja,Jc,J0,Jf,Jd,Je,Jv],[Js,Ja,Jc,Jm,Jf,Jd,Jt,Je],[Js,Ja,Jc,Jm,Jf,Jd,Je,Jg],[Js,Ja,Jc,Jm,Jf,Jt,Je],[Js,Ja,Jc,Jm,Jj,Jd,Je],[Js,Ja,Jc,Jf,Jd,Ku,Je],[Js,Ja,Jc,Jf,Jt,Je,Jv],[Js,Ja,Jc,Jj,Jd,Je,Jv],[Vp,Jb,Ja,Kc,Jc,Jf,Jd,Je],[Vp,Ja,Jc,Jm,Jf,Jd,Je],[VN,Ja,Jc,Jf,Jd,Jar,Je],[VN,Ja,Jc,Jf,Jd,Jo,Je],[X2,Ja,Jc,Jm,Jf,Jd,Je],[J5,Jb,Ja,Kc,Jc,Jf,Jd,Je],[J5,Jb,Ja,QI,Jc,Jf,Jd,Je],[J5,Jb,Ja,Jc,Jf,Jt,Je,Jg],[J5,Jb,Ja,Jc,Jf,Jo,Je,Jg],[J5,Jb,Ja,Jc,Jf,Ji,Je,Jg],[J5,Jb,Ja,Jc,Jj,Jd,Je,Jg],[J5,Ja,Jc,Jm,Jf,Jd,Je],[J5,Ja,Jc,Jm,Jf,Jd,Je,Jg],[J5,Ja,Jc,Jf,Jd,Jo,Je],[J5,Ja,Jc,Jf,Jo,Je,Jg],[Jb,Xj,Ja,Jc,Jf,Jd,Je],[Jb,JU,Ja,Jc,Jf,Jd,Je],[Jb,JU,Ja,Jc,Jf,Jd,Jg],[Jb,KA,Ja,Jc,Jj,Jd,Je],[Jb,K3,Ja,Jc,Jf,Jd,Ji,Je],[Jb,K3,Ja,Jc,Jf,Jd,Je],[Jb,0xaaaaafaf00000000,Ja,Jc,Jf,Jd,Je],[Jb,Zu,Ja,Jc,Jf,Jd,Je],[Jb,0xaaaafafa00000000,Ja,Jc,Jf,Jd,Je],[Jb,VO,Ja,Jc,Jf,Jd,Je],[Jb,QF,Ja,Jc,Jf,Jd,Je,Jg],[Jb,Qx,Ja,Jc,Jj,Jd,Je],[Jb,Vf,Ja,Jc,Jj,Jd,Je],[Jb,0xafaf0f0faaaa0000,Ja,Jc,Jf,Jd,Je],[Jb,0xafafaaaa00000000,Ja,Jc,Jf,Jd,Je],[Jb,0xafafaaaa0f0f0000,Ja,Jc,Jf,Jd,Je],[Jb,Vg,Ja,Jc,Jf,Je,Jg],[Jb,Vg,Ja,Jc,Jj,Jd,Je],[Jb,X5,Ja,Jc,Jf,Jd,Jv],[Jb,Qi,Ja,Jc,Jj,Jd,Je],[Jb,0xafafafafafaf0000,Ja,Jc,Jf,Jd,Je],[Jb,0xafafafafafafaaaa,Ja,Jc,Jf,Jd,Je],[Jb,0xc0c0c0c080808080,Jr,Jc,Jf,Jd,Je],[Jb,Kn,Jc,Jm,Jf,Jd,Je],[Jb,Kn,Jc,Jf,Jd,Jo,Je],[Jb,Kn,Jc,Jf,Jd,Ji,Je],[Jb,Kn,Jc,Jf,Jd,Kd,Je],[Jb,Kn,Jc,Jf,Jd,Je],[Jb,Kg,Jc,Jf,Jd,Je],[Jb,QG,Jc,Jf,Jd,Jo,Je],[Jb,Jr,Kc,Jc,Jf,Jd,Je],[Jb,Jr,Vj,Jc,Jf,Jd,Je],[Jb,Jr,Jc,Jm,Jf,Jd,Je],[Jb,Jr,Jc,Jf,Jd,Jo,Je],[Jb,Jr,Jc,Jf,Jd,Ji,Je],[Jb,Jr,Jc,Jf,Jd,Jg],[Jb,Jr,Jc,Jj,Jd,Je],[Jb,Jr,Jc,Jj,Jd,Je,Jv],[Jb,QX,Jc,Jm,Jf,Jd,Je],[Jb,QX,Jc,Jf,Jd,Je],[Jb,Vi,Jc,Jf,Jd,Jo,Je],[Jb,Vi,Jc,Jf,Jd,Je],[Jb,Ja,VQ,Jc,Jf,Jt,Je],[Jb,Ja,0xf0f0a0a0a0a0a0a0,Jc,Jf,Jd,Ku,Je],[Jb,Ja,VS,Jc,Jf,Jt,Je],[Jb,Ja,QH,Jc,Jf,Jd,JR,Je],[Jb,Ja,QH,Jf,Jd,Kd,Je],[Jb,Ja,0xf0f0a0a0ffffaaaa,Jc,Jf,Jd,Je],[Jb,Ja,Kc,Jc,Jf,JO,Jg],[Jb,Ja,Kc,Jc,Jf,Jd,JR],[Jb,Ja,Kc,Jc,Jf,Jd,Km],[Jb,Ja,Kc,Jc,Jf,Jt,Je],[Jb,Ja,Kc,JB,Jf,Jd,Je],[Jb,Ja,Kc,JD,Jf,Jd,Je],[Jb,Ja,Kc,J0,Jf,Jd,Je],[Jb,Ja,Kc,Jf,Jd,Kk,Je],[Jb,Ja,ZP,Jc,Jf,Jd,Km],[Jb,Ja,0xf0f0f0f0aaaaaaaa,Jc,Jf,Jd,Je],[Jb,Ja,QI,Jf,Ji,Je,Jg],[Jb,Ja,Jc,0xf0f0f0f0f0f0fafa,Jf,Jd,Je],[Jb,Ja,Jc,Vq,Jj,Jd,Je],[Jb,Ja,Jc,0xf0f0f0f0ffff0000,Jf,Jd,Je],[Jb,Ja,Jc,Qa,Jj,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1170) (nx := stop_x_6) (decHints stop_P 1920 [0x010410102109b6df,0x64e02df181f8f4df,0x0281f046402e02df,0x040b1b1df41b1df8,0xdf482081f0404025,0x25df858991df8a51,0xdf480a51df815dfc,0xf84cf4dfa51dfaf4,0x5911df4005dfbf4d,0xdf4fa2df425df852,0xdfaf4df45e1df911,0xdf4ff4df911df005,0x803dfdf4df2bfef4,0x2df2653b51653b52,0x1605df65490f210b,0x1011b3430141b31b,0x43b140522b632507,0xbc12df7070363036,0xa44df7b71df43216,0x05df747173043b7b,0x12df716b030298f8,0xdf08654df01b36b7,0x8754df2b023b1f70,0xdf854df0324df210,0xf708b3bb91df0fb0,0xdb5df7c0f7fca44d,0x03df905df78b7170,0x32101018d954df0a,0xb1912df1b8a54df0,0xfbdb7828b54df723,0x1c0cb82c54dfcb02,0x05df1c2db32cb102,0x34fd54df21605dfa,0xb1028e54dfbba3fb,0xfaa0dff54df72dbb,0xf272db5905df805d,0x4df3560df313705d,0xdf716b791df3cd06,0x054df01b7a173584,0x9f58e1df1f70df18,0xdfe55df08f44df03,0xb721cb05df81fe05,0x0a1637fb512df70f,0x5019b1015df0104b,0xfb64df245df2458b,0x2852525a84df445d,0xe0df8b6f025df8bf,0xdf4e0df8625df204,0xdf825df8ee3df045,0xf8254e0df8482645,0x125df86d8585935d,0x11df847e1dfb11df,0x35dfb11df4145dfb,0xf6f135df25253bf6,0x2df6afd25df525df,0x21df820b921df8fa,0xdf4745df84245df9,0xf2525d7f735df921,0x25df725df63f235d,0xdf480df65fa72dfe,0x50f3df2480df2991,0xdf51f335df525252,0x40a11df7b9af2925,0xfa11df005df005df,0xfa35dfa11df4345d,0xb03dff25df2525a5,0xe0df4813dfd25df8,0xf8e0df105dfcc208,0xfb84df745df4445d,0xdfe15df8e0dfb84d,0x5257c2dfb35dfd15,0x25df8c03df035df2,0x5df2520254913dfe,0xf6ba13df28252584,0xfbf4df135df0080d,0xf615df4df4dff25d,0xdf405df205dfd25d,0x3df545df080df305,0x35dfa64df235dffe,0xd4dfe25df2884df0,0xc35df335df080dfa,0x5a24df8c2dfd35df,0x6f6d26f125df8252,0xf28635df2480df82,0xf2480dfef4dfa35d,0x984dfb35df28735d,0x35dfc35df85480df,0xf2835dfe03dff9fd,0xcf4df145df25582d,0x5df545ff4df345df,0xf35df9bf2e35df84,0x2df545df045dfe0f,0x40df30fccf03df85,0x55df415df9c31dfc,0xdfcc49f4df1b2df2,0xdf955dff45df4c40,0xfc64df355df491f3,0xf455df9c40df555d,0xdfb24df9c2df855d,0x5df055df834df655,0xdf84013df952df75,0x55df4ae0df80bae0,0xae0df094df0485db,0xdf3f4df934df05d8,0x5df80c102df621d5,0xc627f4df1ad5df9d,0x5df306df1d06df20,0xdf336df010c038c5,0xdf292920c010c8f4,0xf0136b8d2df08f55,0xf4df038023b34f4d,0xcd4df3b394df1025,0xf010c065df3404ab,0x5df10cca0df3ee4d,0xdf1de4df336df036,0xcee1df0cca0df0f4,0x101020cca0df1310,0xf03465df0c2965df,0xdf010323b102fe4d,0x5df665df2f3df1f4,0xf02052951df30c46,0x51df232951df2f4d,0xa13a0af665df0c29,0x0865df3ce4df2343,0x65df275df4f3df15,0x1502105180df202f,0xf3df375df180df10,0x80df2753dfc51df3,0xe65dfc51df175df1,0x5df02985df0113df,0x74df995df4b206c8,0xb5df475df04b79b1,0x94df06c04b494df4,0x5df017ab5df104b4,0x53df1078b1708beb,0xf01018b594df0608,0x0594df2e4df1fb5d,0x63df5df2575df68b,0x2dfc5df3df5df121,0x4df5d5df121d94df,0xf2002df12575df3e,0xf274df6bd5df8d5d,0xdf026c12146c002d,0x2032063203216df5,0xd16df2bc26df322b,0x2f0273f632031212,0x72f314b0219e4df3,0x4b14be74dfd74df1,0x4df64ff74df373f1,0x6df1775df5f3dfae,0xdfe56df028d0bb39,0xf7c03496df4b2c75,0x04675df775dfbe4d,0xdf0210202e76df02,0x6df282aa6df32361,0x2361df00f084df6a,0x775df29b2361df20,0x4b13b6df014b707f,0xb18b6df314b704b1,0x5df10722b24b19b4,0xdf594df975df0787,0x14b14b1014b72a75,0xf24875df5e4df14b,0xf81df6c16216374d,0x81dfcc4df374df13,0x24b24b92544b214f,0x012c75df2b01024b,0x5df6e4df02d4df2b,0x4df040404023b497,0x0df261267a75df8e,0x12602dfd75df020f,0xab040304042602df,0x06df20a174b04030,0x85df02685df05c1d,0x5c07d5df5016df20,0x3df085df02785df0,0x10a9f023b0132f24,0xdf321694df953df0,0x64f0c74df36b02b3,0x75df485df736f3df,0x615df596df085dff,0xdf485df03ac7c038,0xc1df12bc1df8b385,0xf03404323b36032b,0xc04b031694df143d,0x4df4b6df04b04b76,0x0525f51df01acf11,0x60ecc85df65c73df,0xa85dff85df395df0,0xfb53df214df5b6df,0xd85dfd73df06e85d,0x85df095df495df06,0x314df7b6df1e0dfb,0xf5251e0df08a15df,0x0df402c45df8b45d,0xdf873df514df801e,0xdf0139f381b51765,0xdf414df6595df795,0x5df06510b1250973,0x212102722b22b169,0x520210213a73df21,0x60172f14b14b1216,0xc3f1df9b4b04b64b,0x14b0174df326c4b6,0x585df61a95df6c4b,0x3021510b95df6180,0x025a94df08b15df0,0xdfc15df09c080408,0x55dffb0df0250fb0,0x705702720fb0df0a,0x530b320210ec2020,0xb323031313020ec2,0xb727976830b30283,0x26b03232727307b3,0xb018b17353031317,0xdc0dfa12a070fc77,0xc1abf9a5df283df6,0xa1e83df6dc0df36b,0xa5dfab74df865df2,0xf2682dfa11af5b3e,0x3df6dc0df303b74d,0x292dfaa5df1abf59,0xdfdc0df2244df1bc,0xf73dfdc0df316c53,0xca5dfdc0dfd9f313,0x2af6ba5df3162323,0xd53df071b5df8b01,0x3ab03cb30ab3b5df,0x7071c5df010fc710,0x0fc7575df7b018b1,0x00a5df171001df07,0xb5df18f0df083df1,0x60609b5df16fc10b,0xc0f334df175c5df0,0x905df0c5df08bfc1,0x18b18be53dfaf3df,0xf07078c5df6c5df0,0xfbcf09f3df672c5d,0xdf2c5df7c5df0c5d,0xf8b744df344dfe90,0xdf8bd15dffc7bb5d,0x94df7a75df8b05c5,0xdf02a5dffc9c4dfc,0xfc70e7f78c5df6c5,0xe15df213df7c5df0,0x59c4dfc94df08bfc,0x12a0fc4c5df0fc70,0x109c5df1383df60a,0x036ac5df063df020,0xf0cf3df130f83df6,0x365c021bc5df163d,0xce1df11b83023b34,0xc5df5c661df02135,0x103661df43d94dfe,0x3132d5df102018d3,0x31703027171144df,0x713b9f13130371f0,0xf070471290df0626,0x6df33b343137336d,0xcb0103032734dfb3,0xb1905d2f76df0108,0x886df586dfda3df2,0xb12b4c14df4b12b9,0xf290df062672018b,0x36df0704782f4d5d,0xb0814df701782f73,0x057a403cde94df76,0x2170305d1df7272a,0x787872a0fb71fb01,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[Jb,Ja,Jc,0xf0f0f0f0fffffafa,Jf,Jd,Je],[Jb,Ja,Jc,0xf0f0f5f500000000,Jf,Jd,Je],[Jb,Ja,Jc,VT,Jf,Jd,Je],[Jb,Ja,Jc,0xf0f0fafa00000000,Jf,Jd,Je],[Jb,Ja,Jc,0xf0f0fafa0000aaaa,Jf,Jd,Je],[Jb,Ja,Jc,0xf0f0fafaf0f0f0f0,Jf,Jd,Je],[Jb,Ja,Jc,Qy,Jj,Jd,Je],[Jb,Ja,Jc,0xf0f0fafafafafafa,Jf,Jd,Je],[Jb,Ja,Jc,QJ,Jj,Jd,Je],[Jb,Ja,Jc,Ya,Jj,Jd,Je],[Jb,Ja,Jc,Kh,JO,Jd,Je],[Jb,Ja,Jc,Kh,Jd,Jo,Je],[Jb,Ja,Jc,Kh,Jd,Je,Jv],[Jb,Ja,Jc,Kh,Jd,Je,Jg],[Jb,Ja,Jc,ZR,Jd,Jo,Je],[Jb,Ja,Jc,0xf5f50000f0f00000,JD,Jf,Jd,Je],[Jb,Ja,Jc,QK,JN,Jf,Jd,Je],[Jb,Ja,Jc,0xf5f5555500000000,Jf,Jd,Je],[Jb,Ja,Jc,0xf5f55555f0f00000,Jf,Jd,Je],[Jb,Ja,Jc,Yc,Jf,Jd,Jo,Je],[Jb,Ja,Jc,Yc,Jf,Jd,Je],[Jb,Ja,Jc,K1,JB,Jf,Jd,Je],[Jb,Ja,Jc,K1,Jf,Jd,Je],[Jb,Ja,Jc,0xf5f5f0f055550000,Jf,Jd,Je],[Jb,Ja,Jc,JB,Jf,Je,Jg],[Jb,Ja,Jc,JB,Jj,Jd,Je],[Jb,Ja,Jc,JB,Ql,Jd,Je],[Jb,Ja,Jc,JN,JD,Jf,Jd,Je],[Jb,Ja,Jc,JN,Jf,Jd,JI,Je],[Jb,Ja,Jc,JN,Jf,Jd,Ji,Je],[Jb,Ja,Jc,JN,Jf,Jd,QQ,Je],[Jb,Ja,Jc,JN,Jf,Jd,Je,Ko],[Jb,Ja,Jc,JN,Jf,Jd,Je,JW],[Jb,Ja,Jc,JN,Jf,Jd,Je,Jg],[Jb,Ja,Jc,JN,Jf,Jd,JW],[Jb,Ja,Jc,JN,Jf,Jd,Jg],[Jb,Ja,Jc,JN,Jj,Jd,Je],[Jb,Ja,Jc,JN,Yn,Jd,Je],[Jb,Ja,Jc,Q0,Jf,Jd,Je],[Jb,Ja,Jc,Q0,Jf,Jd,Je,Jv],[Jb,Ja,Jc,JD,Jf,JO,Jd,Je],[Jb,Ja,Jc,JD,Jf,Jd,JV,Je],[Jb,Ja,Jc,JD,Jf,Jd,Jo,Je],[Jb,Ja,Jc,JD,Jf,Jd,Je,Jv],[Jb,Ja,Jc,JD,Jf,Jd,Je,Jg],[Jb,Ja,Jc,JD,Ki,Jd,Je],[Jb,Ja,Jc,JD,Jj,Jd,Je],[Jb,Ja,Jc,JD,Vv,Jd,Je],[Jb,Ja,Jc,KW,Jf,Jd,Je],[Jb,Ja,Jc,KW,Jf,Jd,Je,Jg],[Jb,Ja,Jc,Vk,Jf,Jd,Je],[Jb,Ja,Jc,Vk,Jf,Jd,Je,Jg],[Jb,Ja,Jc,0xfa50fa50fa50fa50,Jm,Jd,Je],[Jb,Ja,Jc,ZU,J0,Jf,Jd,Je],[Jb,Ja,Jc,QL,JG,Jf,Jd,Je],[Jb,Ja,Jc,QL,Jm,Jj,Jd,Je],[Jb,Ja,Jc,QL,Jf,Kd,Je],[Jb,Ja,Jc,0xfafa5050fafa5050,Jf,Jd,Je],[Jb,Ja,Jc,0xfafaaaaa00000000,Jf,Jd,Je],[Jb,Ja,Jc,Yd,Jf,Jd,Je],[Jb,Ja,Jc,Xn,Vl,Jf,Jd,Je],[Jb,Ja,Jc,Xn,Jf,Jd,Je],[Jb,Ja,Jc,0xfafaf0f0aaaa0000,Jf,Jd,Je],[Jb,Ja,Jc,Vl,Jj,Jd,Je],[Jb,Ja,Jc,0xfafaf0f0fafafafa,Jf,Jd,Je],[Jb,Ja,Jc,JG,J0,Jf,Jd,Je],[Jb,Ja,Jc,JG,Jm,Jj,Jd,Je],[Jb,Ja,Jc,JG,Jf,JO,Jd],[Jb,Ja,Jc,JG,Jf,Jd,Ji,Je],[Jb,Ja,Jc,JG,Jf,Jd,JM,Je],[Jb,Ja,Jc,JG,Jf,Jd,Je,JW],[Jb,Ja,Jc,JG,Jf,Jd,Je,Jg],[Jb,Ja,Jc,JG,Jf,Jd,Jv],[Jb,Ja,Jc,JG,Jf,Jd,JW],[Jb,Ja,Jc,JG,Jf,Jd,Q4],[Jb,Ja,Jc,JG,Jf,JM,Je],[Jb,Ja,Jc,JG,Jj,Jd,Je],[Jb,Ja,Jc,Xo,Jf,Jd,Je],[Jb,Ja,Jc,0xfafafafa50505050,Jf,Jd,Je],[Jb,Ja,Jc,VU,Jf,Jd,Je,Jg],[Jb,Ja,Jc,J0,Jf,JO,Jd,Je],[Jb,Ja,Jc,J0,Jf,Jd,Jt,Je],[Jb,Ja,Jc,J0,Jf,Jd,Jo,Je],[Jb,Ja,Jc,J0,Jf,Jd,Je,Jv],[Jb,Ja,Jc,J0,Jf,Jd,Je,Jg],[Jb,Ja,Jc,J0,Jf,Jt,Je],[Jb,Ja,Jc,J0,Jj,Jd,Je],[Jb,Ja,Jc,0xfafafafaf0f0fafa,Jf,Jd,Je],[Jb,Ja,Jc,Qb,Jm,Jf,Jd,Je],[Jb,Ja,Jc,Qb,Jf,Jd,Je],[Jb,Ja,Jc,Qb,Jf,Jd,Je,Jg],[Jb,Ja,Jc,ZW,Jf,Jd,Je,Jg],[Jb,Ja,Jc,VV,Jf,Jd,Je],[Jb,Ja,Jc,VV,Jf,Jd,Je,Jg],[Jb,Ja,Jc,Jm,Jf,Jaf,Je],[Jb,Ja,Jc,Jm,Jf,Jd,JI,Je],[Jb,Ja,Jc,Jm,Jf,Jd,J6,Je],[Jb,Ja,Jc,Jm,Jf,Jd,Jt,Je],[Jb,Ja,Jc,Jm,Jf,Jd,Kl],[Jb,Ja,Jc,Jm,Jf,Jd,JM,Je],[Jb,Ja,Jc,Jm,Jf,Jd,Je,Ko],[Jb,Ja,Jc,Jm,Jf,Jd,Je,Qn],[Jb,Ja,Jc,Jm,Jf,Jd,Je,Km],[Jb,Ja,Jc,Jm,Jf,Jd,Je,JaC],[Jb,Ja,Jc,Jm,Jf,Jd,Km],[Jb,Ja,Jc,Jm,Jf,Jt,Je],[Jb,Ja,Jc,Jm,Jf,Ji,Je,Jg],[Jb,Ja,Jc,Jm,Jf,JM,Je],[Jb,Ja,Jc,Jm,Jj,JO,Jd,Je],[Jb,Ja,Jc,Jm,Jj,Jd,Jo,Je],[Jb,Ja,Jc,Jm,Jj,Jd,Je,Jv],[Jb,Ja,Jc,Jm,Jj,Jd,Je,Jg],[Jb,Ja,Jc,0xfafafafafffffafa,Jf,Jd,Je],[Jb,Ja,Jc,Jf,JO,J6,Je],[Jb,Ja,Jc,Jf,JO,JV,Je],[Jb,Ja,Jc,Jf,JO,Jt,Je],[Jb,Ja,Jc,Jf,JO,JS,Je],[Jb,Ja,Jc,Jf,Jd,Jag,Je],[Jb,Ja,Jc,Jf,Jd,Jah,Je],[Jb,Ja,Jc,Jf,Jd,Vm,JI,Je],[Jb,Ja,Jc,Jf,Jd,Vm,Je],[Jb,Ja,Jc,Jf,Jd,Qm,Je],[Jb,Ja,Jc,Jf,Jd,Vw,Je],[Jb,Ja,Jc,Jf,Jd,JI,Je,Ko],[Jb,Ja,Jc,Jf,Jd,JI,Je,Jv],[Jb,Ja,Jc,Jf,Jd,JI,Je,JW],[Jb,Ja,Jc,Jf,Jd,0xffff0a0affffaaaa,Je],[Jb,Ja,Jc,Jf,Jd,Xu,Jg],[Jb,Ja,Jc,Jf,Jd,0xffff0f0faaaa0a0a,Je],[Jb,Ja,Jc,Jf,Jd,Jaj,Je],[Jb,Ja,Jc,Jf,Jd,Jal,Je],[Jb,Ja,Jc,Jf,Jd,0xffff505050505050,Je],[Jb,Ja,Jc,Jf,Jd,K5,Ji,Je],[Jb,Ja,Jc,Jf,Jd,K5,Jat,Je],[Jb,Ja,Jc,Jf,Jd,K5,Jg],[Jb,Ja,Jc,Jf,Jd,0xffff5555aaaa0000,Je],[Jb,Ja,Jc,Jf,Jd,0xffff5555f0f05050,Je],[Jb,Ja,Jc,Jf,Jd,0xffff5555ffff5050,Je],[Jb,Ja,Jc,Jf,Jd,0xffff5f5fffff0000,Je],[Jb,Ja,Jc,Jf,Jd,Jao,QN,Je],[Jb,Ja,Jc,Jf,Jd,Jao,Je],[Jb,Ja,Jc,Jf,Jd,0xffffa0a0a0a0a0a0,Je],[Jb,Ja,Jc,Jf,Jd,QN,Je,Jv],[Jb,Ja,Jc,Jf,Jd,0xffffa0a0ffffaaaa,Je],[Jb,Ja,Jc,Jf,Jd,JR,Jt,Je],[Jb,Ja,Jc,Jf,Jd,JR,Ji,Je],[Jb,Ja,Jc,Jf,Jd,JR,K6,Je],[Jb,Ja,Jc,Jf,Jd,JR,Jv],[Jb,Ja,Jc,Jf,Jd,JR,Jg],[Jb,Ja,Jc,Jf,Jd,JR,Q5],[Jb,Ja,Jc,Jf,Jd,0xffffaaaa0f0f0a0a,Je],[Jb,Ja,Jc,Jf,Jd,0xffffaaaa55550000,Je],[Jb,Ja,Jc,Jf,Jd,VY,Jo,Je],[Jb,Ja,Jc,Jf,Jd,VY,Je],[Jb,Ja,Jc,Jf,Jd,Jt,Jv],[Jb,Ja,Jc,Jf,Jd,Jar,Je],[Jb,Ja,Jc,Jf,Jd,0xffffaaaaffffa0a0,Je],[Jb,Ja,Jc,Jf,Jd,Jo,Kl],[Jb,Ja,Jc,Jf,Jd,Jo,K6,Je],[Jb,Ja,Jc,Jf,Jd,Jas,Je],[Jb,Ja,Jc,Jf,Jd,0xffffafafaaaaaaaa,Je],[Jb,Ja,Jc,Jf,Jd,0xffffafafffff0000,Je],[Jb,Ja,Jc,Jf,Jd,0xffffafafffffaaaa,Je],[Jb,Ja,Jc,Jf,Jd,JE,Kk,Je],[Jb,Ja,Jc,Jf,Jd,JE,JS,Je],[Jb,Ja,Jc,Jf,Jd,JE,JW],[Jb,Ja,Jc,Jf,Jd,JE,Jg],[Jb,Ja,Jc,Jf,Jd,JE,Vz],[Jb,Ja,Jc,Jf,Jd,0xfffff0f055555050,Je],[Jb,Ja,Jc,Jf,Jd,QP,Ji,Je],[Jb,Ja,Jc,Jf,Jd,QP,Je],[Jb,Ja,Jc,Jf,Jd,Ji,Yr,Je],[Jb,Ja,Jc,Jf,Jd,Ji,Kl],[Jb,Ja,Jc,Jf,Jd,Ji,Kl,Je],[Jb,Ja,Jc,Jf,Jd,Ji,KU,Je],[Jb,Ja,Jc,Jf,Jd,0xfffff0f0fffffafa,Je],[Jb,Ja,Jc,Jf,Jd,Yr,Je],[Jb,Ja,Jc,Jf,Jd,Jat,Je],[Jb,Ja,Jc,Jf,Jd,QQ,Je],[Jb,Ja,Jc,Jf,Jd,Jau,Je],[Jb,Ja,Jc,Jf,Jd,Kl],[Jb,Ja,Jc,Jf,Jd,Kl,Kd],[Jb,Ja,Jc,Jf,Jd,Kl,Je],[Jb,Ja,Jc,Jf,Jd,KU,Je],[Jb,Ja,Jc,Jf,Jd,K6,Je],[Jb,Ja,Jc,Jf,Jd,0xfffffafafafafafa,Je],[Jb,Ja,Jc,Jf,Jd,JM,Je],[Jb,Ja,Jc,Jf,Jd,Jay,Je],[Jb,Ja,Jc,Jf,Jd,Vy,Je],[Jb,Ja,Jc,Jf,Vw,Je],[Jb,Ja,Jc,Jf,JI,Ji,Je],[Jb,Ja,Jc,Jf,JI,Je,Jg],[Jb,Ja,Jc,Jf,J6,Jo,Je],[Jb,Ja,Jc,Jf,J6,Ji,Je],[Jb,Ja,Jc,Jf,Vn,Jo,Je],[Jb,Ja,Jc,Jf,Vn,Je,Jg],[Jb,Ja,Jc,Jf,JV,Jo,Je],[Jb,Ja,Jc,Jf,JV,Ji,Je],[Jb,Ja,Jc,Jf,QN,Je,Jg],[Jb,Ja,Jc,Jf,JR,Jt,Je],[Jb,Ja,Jc,Jf,JR,Jo,Jg],[Jb,Ja,Jc,Jf,JR,Je,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1170) (nx := stop_x_6) (decHints stop_P 1862 [0x35313020a209b6df,0x2033b3523231033b,0x320172f131f52df3,0x4a0323432a010636,0xf30316a12032c23a,0x7834c0a4df08f15d,0xf15c1df02023a208,0xab16ab18187d5c1d,0xb17b12c0ab534df1,0x5e34df17b5b5df17,0x04df6b190df263c1,0xf6b190df12126102,0x5b81818724df824d,0x212c0ab634df3ab6,0x03f5df1208db2329,0xfed5df04de5df141,0x410569063b94dd5d,0xb41ccb1ccb4cb43b,0x76df01c0e5df1013,0xf2b4e5df0cb02027,0xd10513e5df011e5d,0x051cb012e5df020e,0xf0304df1a05df0cb,0xdf7e5df2a4df263d,0x5df1e5df8e5df086,0xb20cb0b421df2a2e,0x2a87e5df203e5df0,0x5df0b205d0b521df,0x14db9188e5df204e,0xee5df411b31b5b49,0xf0205b286df257f1,0xf1015b176df2fe5d,0x043b490b5df402b0,0x914e14df15b84b02,0x0fb13dfb14dfdba2,0xfb0f21ccf9d0df0b,0xdffe5df9d0df0f5d,0x019d0df1f5df2c24,0xd0dff14dfd14df01,0xf286df94910a3df9,0x3df0f5df40301b3d,0xdf18176df13b9131,0x0303b386df9491f5,0xb5df0413df2f5df4,0x6df632089293b497,0x1c0463030780df78,0x03b4298b5df02db0,0x9b0f3082986df9db,0xdb529624dfa29db0,0xa1f29a2a99d2df20,0x029624dfa2a90302,0xf023670df29c5f28,0x20670df463dfed0d,0xf5dfed0df5f5df20,0xd24dfcc2dfa86df4,0x20430ed0df56f5df,0x0df20b0f108b86df,0x5214bfa2a1a3dfed,0x6d5dfd86df204302,0x52db3f5df0b0f308,0x6df023e86df16451,0xdf6af5df406df101,0xa5dfa2a1b3252e35,0x2629f5df1fa3df69,0x010ec14b12b010c6,0xdf0ecdf5df04b66c,0x1ff5df012b00cf86,0x00c010c030c020ed,0xf5df00c200c8a2a2,0x06df0096df10a12f,0x4dff35df526a3dff,0x7a3df716df0252bc,0x6df2b12b26c941df,0x3196df6d16df1260,0x08a3dfaaf1f4f020,0xdf296df1617f16c1,0x1df616c160390c36,0xdf9b5df1f31df1f3,0x24b62d36df612706,0xca3df4a3df506dfa,0x6ea3df19c5dfa2a6,0x6df372f172f106df,0x3df506df806df1f0,0xc04b17f293df108a,0x3a4df706df025df6,0xf196df6c4096df4b,0xe66df3806df0296d,0xf05f606df285a3df,0x6df260631df6631d,0xb10381dfa06df6b0,0x0685df64b0314b24,0x396df151d06df038,0x4b4db303024b4132,0x4b44bab5df4db102,0x32496df6cdb04b12,0x1df2861dfadb04b0,0xdf5df41fc5df2486,0x24b24ba2a2db0103,0x16a2a4b03024b24b,0x83dfff0df1210620,0xfff0df310870df14,0xf2020870df61563d,0xdf116dfff0df316d,0xf216df05183dfe24,0xf0df138016160172,0x380785df612a3dff,0x043b4a2a51016df0,0x807d5df596df2013,0x820a12adb016df03,0x1b41b2420106df16,0x1bf5df036b021ab3,0xfa12a13030406212,0xe5f9f5df583df6b9,0x1af5df683df5b621,0x1b5df926213870df,0x26217b0206df4024,0x0126210c06df2801,0x210d06df20306df4,0x16df0406df180126,0x2f02df62f02dfa10,0xf81df260e06df640,0xc9f2f81dfcc4df12,0xfdc4df1213ef5df4,0x6df036b696dfd41d,0xdf885df13172f111,0x16df1ef3df72fec4,0x16df783df1201df7,0x52045df6393df132,0x06dfe3f0ae2df21b,0xf0ab380b25245df6,0x2bb5df445df9416d,0x516df27b0706df40,0xf0e4dffc4df545df,0x16df03c41df5696d,0xb016520a2616dfa3,0xf012b3c92df70712,0x010a7f6726dfd56d,0xdfc83df0132e56df,0xf2b12b77d012b2b2,0xf1015b363602f56d,0xf2b12b3031b3983d,0x131041313202066d,0x75df1cdcf1b4f0df,0x166df4f0df0d4dfb,0x6df1b5883df1b21b,0x127f3143b3430122,0x26df41b402b5df30,0xdf301b0916df31b3,0x31b426df41b40cb5,0x3b343a16df20301b,0x0717b0fb3616b014,0x25303132763df07b,0xb626df167d2b1bb0,0x21303b96df16bb2b,0x6526404060636317,0x216b5b7632020204,0xb303fb316b05b303,0xb12dfbb1377d2b1b,0x371cb12dfbb1b27d,0x1c31c75db5df5bbb,0x96df38308d143430,0xaf21d96df017210c,0x30266df44f013154,0x060310ecf5b10410,0x30ab0ea2df10344f,0x3df0425214040ab0,0x366df02963df0209,0x0bc2df2040403125,0x3040340403040204,0x96df1193df6b9f36,0xb0363202db2d5dfe,0xb5b167b01767063a,0x3174c5b05b363016,0xdf7bbf96df125101,0xf037bba2a0302e26,0xdf303071f32603fc,0xff92df0371fa2792,0xdf70a6df0202e92d,0xf021212b63df0036,0x1a6df136df07466d,0xb32a6dfa2a020303,0x303a6df02f313af5,0x965df02f210203af,0xf21b4a6df04a5df1,0xb42b027a2a10536d,0x021a2a3031202142,0x30321c63df5b0132,0x821df1013a23015b,0x821df16d63dfb9f2,0xf3162323566dfb9f,0xdf325b562df6636d,0x3df1b9f3821dfaa5,0x2b1821df01e5f369,0x6df13132102666df,0x2df16736df1310b3,0xdf1d01df1d01df56,0x101766dfd01df5a5,0x16df936df1651012,0xdf320215a6dfa2ad,0xfa1202b9f24afa36,0x6df1602820206a5d,0x01c55dfe63df5bd1,0x2df31353201df363,0xf31303b9f762df86,0x16df12c101ab7a5d,0x83f35206a6dfa2ad,0xe1df4de1df102b9f,0x7f5b143b23233b4d,0xf5b021b37a6dfa22,0x4a4df426df019f77,0x7d0df143133b5b32,0x38a6dfa2a1430313,0x310325b526df1270,0x6df73616b5b604df,0x704df31036376b62,0xa6dfbb0df3129f5b,0xa4df706b5b103539,0x66df2b12b76b7325,0x13030d83df132328,0x36df966df2b10313,176095498]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[Jb,Ja,Jc,Jf,Xv,Jo,Je],[Jb,Ja,Jc,Jf,Ku,Je,Jg],[Jb,Ja,Jc,Jf,Jt,Jo,Je],[Jb,Ja,Jc,Jf,Jt,Ji,Je],[Jb,Ja,Jc,Jf,Jt,Vy,Je],[Jb,Ja,Jc,Jf,Jt,Je,Jv],[Jb,Ja,Jc,Jf,Jt,Je,JW],[Jb,Ja,Jc,Jf,Jt,Je,Jg],[Jb,Ja,Jc,Jf,Jt,Jv],[Jb,Ja,Jc,Jf,Jo,JS,Je],[Jb,Ja,Jc,Jf,Jo,Je,V0],[Jb,Ja,Jc,Jf,Jo,Je,Km],[Jb,Ja,Jc,Jf,Jo,Km],[Jb,Ja,Jc,Jf,Jo,Jv,Jg],[Jb,Ja,Jc,Jf,JE,JS,Ji,Je],[Jb,Ja,Jc,Jf,JE,JS,Je],[Jb,Ja,Jc,Jf,JE,Ji,Je,Jg],[Jb,Ja,Jc,Jf,JE,Ji,Jg],[Jb,Ja,Jc,Jf,JE,Je,Jg],[Jb,Ja,Jc,Jf,JE,Jg],[Jb,Ja,Jc,Jf,QO,Ji,Je],[Jb,Ja,Jc,Jf,Kk,Je,Jg],[Jb,Ja,Jc,Jf,JS,Jay,Je],[Jb,Ja,Jc,Jf,JS,Je,Jv],[Jb,Ja,Jc,Jf,JS,Je,Jg],[Jb,Ja,Jc,Jf,Ji,Jv,Jg],[Jb,Ja,Jc,Jf,JM,Je],[Jb,Ja,Jc,Jf,Kd,Je,Jg],[Jb,Ja,Jc,Yi,Jd,Je,Jv],[Jb,Ja,Jc,Ki,Jd,JV,Je],[Jb,Ja,Jc,Qz,Jd,Je],[Jb,Ja,Jc,Qz,Jd,Je,Jg],[Jb,Ja,Jc,KH,Jd,Jo,Je],[Jb,Ja,Jc,KH,Jd,Je],[Jb,Ja,Jc,K4,Jd,Je],[Jb,Ja,Jc,K4,Jd,Je,Jv],[Jb,Ja,Jc,JH,Jd,Je],[Jb,Ja,Jc,JH,Jd,Je,Jg],[Jb,Ja,Jc,Jj,JO,Je,Jg],[Jb,Ja,Jc,Jj,Jd,Xt,Je],[Jb,Ja,Jc,Jj,Jd,JI,Je],[Jb,Ja,Jc,Jj,Jd,J6,Je],[Jb,Ja,Jc,Jj,Jd,K5,Je],[Jb,Ja,Jc,Jj,Jd,JV,Je],[Jb,Ja,Jc,Jj,Jd,JR,Jo,Je],[Jb,Ja,Jc,Jj,Jd,JR,Je],[Jb,Ja,Jc,Jj,Jd,Ku,Je],[Jb,Ja,Jc,Jj,Jd,Jt,Je],[Jb,Ja,Jc,Jj,Jd,Jo,Je,Jv],[Jb,Ja,Jc,Jj,Jd,Jo,Je,JW],[Jb,Ja,Jc,Jj,Jd,JE,Ji,Je],[Jb,Ja,Jc,Jj,Jd,JE,Je],[Jb,Ja,Jc,Jj,Jd,Kk,Je],[Jb,Ja,Jc,Jj,Jd,Ji,Je,Jv],[Jb,Ja,Jc,Jj,Jd,Kd,Je],[Jb,Ja,Jc,Jj,Jd,Je,V0],[Jb,Ja,Jc,Jj,Jd,Je,Ko],[Jb,Ja,Jc,Jj,Jd,Je,Qn],[Jb,Ja,Jc,Jj,Jd,Je,Q2],[Jb,Ja,Jc,Jj,Jd,Je,Km],[Jb,Ja,Jc,Jj,Jd,Je,Q4],[Jb,Ja,Jc,Jj,Jd,Je,Q5],[Jb,Ja,Jc,Jj,Jd,Je,Vz],[Jb,Ja,Jc,Jj,Jd,Km],[Jb,Ja,Jc,Jj,Jd,Jv,Jg],[Jb,Ja,Jc,Jj,Jt,Je],[Jb,Ja,Jc,Jj,Jo,Je,Jg],[Jb,Ja,Jc,Jj,Ji,Je,Jg],[Jb,Ja,Qa,Jj,Jd,Je],[Jb,Ja,Qy,Jf,Jd,Ji,Je],[Jb,Ja,K1,JB,Jf,Jd,Je],[Jb,Ja,JB,Jm,Jf,Jd,Je],[Jb,Ja,JB,Jf,Jd,Kd,Je],[Jb,Ja,JB,Jf,Je,Jg],[Jb,Ja,JB,Jj,Jd,Je],[Jb,Ja,JB,Ql,Jd,Je],[Jb,Ja,JD,Jm,Jf,Jd,Je],[Jb,Ja,JD,Jf,Jd,Ji,Je],[Jb,Ja,Vl,Jj,Jd,Je],[Jb,Ja,J0,Jj,Jd,Je],[Jb,Ja,Jm,Jj,Jd,Ji,Je],[Jb,Ja,Jm,Jj,Jd,Je,JW],[Jb,Ja,Jj,Jd,Jo,Ji,Je],[Jb,Ja,Jj,Jd,JE,Ji,Je],[Jb,Ja,Jj,Jd,Kk,Je],[Jb,Ja,Jj,Jd,Ji,Kd,Je],[Jb,Ja,Jj,Jd,Ji,Je,Jv],[Jb,Ja,Jj,Jd,Ji,Je,JW],[Jb,Ja,Jj,Jd,Ji,Je,Jg],[Jb,Ja,Jj,Jd,Ji,Je,Vz],[Jb,Ja,Jj,Ji,Je,Jg],[Qw,Ja,Jc,Jf,Jd,Jo,Je],[Qw,Ja,Jc,Jf,Jd,Jas,Je],[KA,Ja,Jc,Jm,Jf,Jd,Je],[QF,Ja,Jc,Jf,Jd,Jo,Je],[Vg,Ja,Jc,Jm,Jf,Jd,Je],[Qi,Ja,Jc,Jm,Jf,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1170) (nx := stop_x_6) (decHints stop_P 1303 [0xba1df1ba1df9b6df,0x4df100d5df1a66df,0x10134df1b66df01d,0xb325b143b3143060,0xdf120355b3aa6df5,0xdf5b325bbaf02c26,0xdf183f3423b23ba6,0x14321df2baf02d26,0x014eceb5df02d4df,0x26df10143b402032,0xbb26df2db1202038,0x03b0310232f24f05,0x321df2d4df401034,0xdf2ec5df3b4fb5df,0x43b43b205d5df1a2,0xbed131397f0926df,0x014012641435f13a,0xdf0b43b1df404101,0xb40b204d5df211d5,0xc5df01010a26df40,0xf010434df1c66df0,0xbb3ca6df00b1321d,0xda6df171f307d2b1,0x3df5b804df310daf,0x65df574df536df27,0xdf05b0ea6df5b314,0xfc92df0107173992,0xdf71fdf3df135c0d,0xdf674df936df1373,0x6df71f5c0df10f75,0x3df71f30e26df1d6,0x92df892dfa92df3a,0x65df7d0b904dfbbd,0x7fa6df0bbb592df5,0x4df71473df0a04df,0x1fe26df70b6df08a,0x1ab8a5df3cb31307,0x1735f236df12c1ed,0xf107bed07b1c5df0,0xf9a4df016b03f26d,0x371f36bed031085d,0x64f1573df0f04df7,0x36df1b6df02c5df7,0xef3df1372f136df0,0x3185df673df201df,0xdf72faa4dfd36df1,0xf1c36df3e66df201,0xb636df1493df201d,0x5df31762df862df5,0x6b36df3736df2bba,0xb1df3c5df01bb1df,0x5d34df17b1076dfb,0x0dfe51df6e51df46,0xdf201652346df678,0x01df0ff3df16b6b0,0xf446df6b6b0df165,0x46df6b724df1276d,0x0285df6101610105,0x46df824df376df01,0x4306b61044df06b6,0xfd46df37f34dc383,0x3416df4e80dfc72d,0xca4dfe46df4838dc,0x101df3101dfe80df,0xf46dfec2df796df3,0x6df846df838a34df,0x0df383043dfa4f05,0x364df1d7516df4d9,0xdfea4df040456df4,0xdf556df01d1dfd90,0x56df070fc2df7896,0xa4df04041dbe2df6,0x41d70d90df4c5dfe,0x04df616df3370df0,0x33df756df4515df0,0xdf0a56df30464dfd,0x4df956df675dfd64,0xd1df370dffa4df0b,0x2df996dfb56df300,0x6df80d307f24df0d,0x3df615dfebf38385,0x4df385df1b4df0e3,0x08ebf06ba96df3dd,0xb4df0b66df8125df,0x856df0830b6df072,0xf3ab4304304323df,0xdf47f3ab1bab7a6d,0x4df36b225df30066,0x8a6df30474df32e6,0xdf4621df78c6b06b,0x25255bfb96df0621,0x3780df325df30304,0xa6df303ac20f64df,0xf304d56df3780df9,0x303838dd46dfe96d,0xf0828d725dffe0df,0xf0fe0df3b4df266d,0xdfd96df25f7fc96d,0xf408d323a2df55a6,0x966df3c62df0866d,0x8825df3e0dfc62df,0xf3d4dfc75df645df,0x946df825250b3e0d,0xf4308db66dfa46df,0xdf6bfaa6df30221d,0x6df4b46df34256a6,0xf745df308d15f3e5,0x456df7be46df5c5d,0x3080266df3c66df8,0xbb30366dff46df52,0xf925dfbb203fb252,0xfbb774df766df234,0x77d0bb8f96dfbb34,0x0bb8bb2a3d66df73,0x207b6c5df2bb7bb2,0xdf32a466df7556df,0xf3ab80fab25b5ca5,0x87f0566df666df93,0x3b5df04040470402,0x08a25df04ed07b05,0xd06b9d4df024b4df,0x5b4df08b25df06be,0x6df047040870ac02,0x205ac5df09020425,0xfe25dfa8f0807b0b,0xf315bc5df0ac6d0d,0x06d0dfc56df06d0d,0xdf42b1df06b0b202,0x5df0356df470b2b1,0x07c0c66df6f0df03,0xdf1b6df077c5df02,0x221df08956df06f0,0x5fba6df33b221df4,0x3866dfc46df42325,0x66df0a9f235df15f,0xdf3a9f30326b4dfc,0x0df83c9f966dfa56,0xdf014df696df6bfa,0x07b4df7974df3335,0x66df7b56df36b357,0x8435df2011df76bd,0x2878011df9b4df02,0xdf01081010630636,0x76df020876df2f76,0x118f682020a1cba6,0xf682020da5dfa13a,0xa05df020b76df118,0xb4df773df0304df1,0x421df676df186dfd,0xdfeb4df028535df2,0x6df820776df0b421,0x028535df2521df08,0x76df0b521dffb4df,0xd81df2a186df8208,0xdf9202025a2a2b62,0x1df44b1df15af986,0xbc0df820f86df84b,0x6df2e86df4bc0df4,0xb096df7bfdd2df6a,0xa3f496df396df424,0x50ba7d4df2a613df,0x0196df242f5f3202,0xf2c3fa25f696df52,0xf28f20a8d4df845d,0x5c13df2bc0df296d,0x96df383028735df3,0xa0df30c96df38387,0xf4a6df234f835dfe,0xdf5034fea0df874d,0xa6df3bb272df8ca6,0xf3020272dfea6dfd,0xc4df02935df8311d,0x96df0b6df8311df2,0x520b25ea5df32a0f,0xa6df45f372dff5f3,0xdf02492df02a6df3,0xdf000f02aa0dfb35,0xf896df0aa0df58c5,0x0a6df1b6df07aa0d,0xdf028202fbf05203,0x4df323c4df038c35,0x20387cd996df08ed,0x0df020fbf37520ba,0xf3665dfd35dfcdfa,0xf1b6df0775dfa74d,0xdf485df6c4df5c4d,0xfa96dfcdfa0dffd4,0x053caf0ea6dfda6d,0xb6df10ab03063835,0xf2b6df063ab03632,0x1b081df15151081d,0x313065b6187b6df1,79279753749]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1396 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[43690,Jb,Ja,Jc,Jf,Jd,Je],[168430090,Jb,Ja,Jc,Jf,Jd,Je],[Ka,Jy,Jb,Ja,Jc,Jf,Jd,Je],[Ka,Jl,Jb,Ja,Jc,Jd,Je],[Ka,JA,Jb,Ja,Jc,Jf,Jd,Je],[Ka,Kt,Jb,Ja,Jc,Jf,Jd,Je],[Ka,Jh,Jb,Ja,Jc,Jf,Jd],[Ka,Jh,Jb,Ja,Jc,Jf,Jd,Je],[Ka,Jh,Ja,Jc,Jf,Jd,Je],[Ka,Js,Ja,Jc,Jf,Jd,Je],[Ka,Jb,Ja,Kc,Jc,Jf,Jd,Je],[Ka,Jb,Ja,0xf0f0f0f050505050,Jc,Jf,Jd,Je],[Ka,Jb,Ja,Jc,Vq,Jf,Jd,Je],[Ka,Jb,Ja,Jc,Jm,Jf,Jd,Je],[Ka,Jb,Ja,Jc,Jf,Jd,Jo,Je],[Ka,Jb,Ja,Jc,Jf,Jd,Ji,Je],[Ka,Jb,Ja,Jc,Jf,Jd,Jv],[Ka,Jb,Ja,Jc,Jj,Jd,Je],[Qd,Jx,Jb,Ja,Jc,Jf,Jd,Je],[Qd,JA,Jb,Ja,Jf,Jd,Je],[Qd,Jh,Jb,Ja,Jc,Jf,Jd,Je],[Qd,Js,Jb,Ja,Jc,Jf,Jd,Je],[Qd,Jb,Ja,Jc,Jf,Jd,Jo,Je],[KF,Jb,Ja,Jc,Jm,Jf,Jd,Je],[KF,Jb,Ja,Jc,Jf,Jd,Je],[Jp,Jq,Jb,Ja,Jc,Jf,Je],[Jp,Jl,Jb,Ja,Jc,Jd,Je],[Jp,Jk,Jb,Ja,Jc,Jf,Jd,Je],[Jp,JA,Jb,Ja,Jc,Jf,Jd,Je],[Jp,Kt,Jb,Ja,Jc,Jf,Jd,Je],[Jp,Jh,Jb,Ja,Jc,Jf,Jd,Je],[Jp,JX,Jb,Ja,Jc,Jf,Jd,Je],[Jp,Js,Jb,Ja,Jc,Jf,Jd,Je],[Jp,Jb,Ja,Kc,Jc,Jf,Jd,Je],[Jp,Jb,Ja,Jc,Jm,Jf,Jd,Je],[Jp,Jb,Ja,Jc,Jf,Jo,Je],[Jp,Jb,Ja,Jc,Jf,Ji,Je],[Jp,Jb,Ja,Jc,Jj,Jd,Je],[KL,Jb,Ja,Jc,Jf,Jd,Jo,Je],[KL,Jb,Ja,Jc,Jf,Jd,Je],[JY,Jb,Ja,Jc,Jf,Jd,Ji,Je],[JY,Jb,Ja,Jc,Jf,Jd,Je],[Qo,Jb,Ja,Jc,Jf,Jd,Ji,Je],[Qo,Jb,Ja,Jc,Jf,Jd,Je],[KN,Jq,Jb,Ja,Jc,Jf,Jd,Je],[KN,JA,Jb,Ja,Jc,Jf,Jd,Je],[KN,Jb,Ja,Jc,Jf,Jd,Ji,Je],[KN,Jb,Ja,Jc,Jf,Jd,Je],[Yw,Jb,Ja,Jc,Jf,Jd,Jo,Je],[Ke,Jq,Jb,Ja,Jc,Jf,Jd,Je],[Ke,Jh,Jb,Ja,Jc,Jf,Jd,Je],[Ke,Jb,Ja,Jc,Jf,Jd,Jo,Je],[Ke,Jb,Ja,Jc,Jf,Jd,Je],[YA,Jq,Jb,Ja,Jc,Jf,Jd,Je],[YA,Jb,Ja,Jc,Jf,Jd,Je],[Jx,Jy,Jb,Ja,Jc,Jf,Jd,Je],[Jx,Jq,Jb,Ja,Jc,Jf,Jd,Je],[Jx,Jl,Jb,Ja,Jc,Jd,Je],[Jx,JA,Jb,Ja,Jc,Jf,Jd,Je],[Jx,Kt,Jb,Ja,Jc,Jf,Jd,Je],[Jx,JQ,Jb,Ja,Jc,Jf,Je],[Jx,Jh,Jb,Ja,Jc,Jf,Jd,Je],[Jx,Jb,Ja,0xf0f05050f0f05050,Jc,Jf,Jd,Je],[Jx,Jb,Ja,Kc,Jc,Jf,Jd,Je],[Jx,Jb,Ja,Jc,Qy,Jf,Jd,Je],[Jx,Jb,Ja,Jc,Jm,Jf,Jd,Je],[Jx,Jb,Ja,Jc,Jf,Jd,K5,Je],[Jx,Jb,Ja,Jc,Jf,Jd,Jo,Je],[Jx,Jb,Ja,Jc,Jf,Jd,Ji,Je],[Jx,Jb,Ja,Jc,Jf,Jd,Je,V0],[Jx,Jb,Ja,Jc,Jf,Jd,Je,Jv]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1396) (nx := stop_x_7) (decHints stop_P 1524 [0x0505c66df04b97df,0x0df02a1df040400b,0x50303df4d04040d7,0x09b07047212074b0,0x1df4090f4d30f04d,0x89a3df45c93df407,0x71dffd4071df01d4,0x104d20071dfa2f40,0x21702079c4df1020,0x12074713275e4df1,0xfba5dfe15df47270,0x4d9f216a1df0655d,0x0f203b46a1df463b,0x72109010ca5df163,0x040a2f1074140204,0xfea5dff15df02014,0xf04c1f07b1f1385d,0x710404616df0ecd0,0x794f0104710a66df,0x4040204dd70df710,0x2f207204d0616df1,0xf121eb6df2902df4,0x10402902df14902d,0x707df1434301092f,0x11df040217040140,0x17df24f17df2020f,0x40f02720b6f20208,0x1df40404050461df,0x8167df45d66df416,0x61dfd0f4161df1d4,0xf6047090f7b6f201,0xc406d2df6040bd2d,0xc03b344bf3920df2,0xdf694df03032c032,0xdf025df050901ac4,0x835df40f75df1fa5,0x90eb0cc145df9bd0,0x5df090e0f909e0f0,0xc40216df1136dfcf,0x03b4b4ff5df4bec6,0xc04be0fa0fa4f04b,0x40597df104be0f06,0xdce46df3bc0526df,0x7df35f07df3080f3,0x303ab03cb30ab060,0x5df0df42f151b2f0,0xf0df9d162941df12,0x1e2fdf0dfb4f171d,0x050f10d2f1012d1f,0x0d70df040506c6f1,0x0f03fc2f0e2f1705,0xf1701fe1fccff2ff,0xf593df821ff1f011,0x84b0df393df48c3d,0x84b0df00d85d93df,0x4f31f6fb4b0df37f,0xd4f84b0df60d6f8c,0x04df1bf1f833f0fb,0xdf334df1b4074df4,0x54df21bab0df4864,0xb0df7550df1b51b5,0x2df53f1b823f1b6a,0x67ab0df47f0e4f27,0xf43f41ff6f31f1b7,0xff9f63f1b51fab0d,0x6e4f0721bc4df711,0x07133f0fb01f0107,0xdf7676fb07e4df65,0x72df6412df787cf0,0x01b5df6137676703,0x62df6096f69545df,0xf043f60e1f60867c,0x9d5dffb1c2aff52d,0xec5df728c5df751c,0xf873f70fb1b71cfb,0xf767472df1c7412d,0x7f1c71cf4ffb412d,0x021236dfdf5df071,0x62df0e4f5af704b2,0x41f862df06672df5,0xf4af762df0601d6f,0x2fe66df7226df13a,0x73af1fb0852df678,0xf797df6077af0708,0xf606525cf0df326d,0x850dfdb6df600e6d,0x0df862df676cf0df,0xf6860a3f25f61bcf,0x40b16015f93f6035,0x90dfc60dfa37df0b,0xdf1c4f0bf6f1f4f7,0x5f183fc72df0b790,0xe6f0b100af952df3,0xdf0b50be1f572df1,0x7f7b70df250dfe47,0xfd4f0bf9f63fa3f1,0x07fe9f35fa72df27,0xbb70df2af04af1af,0xf57f0b7b3fd72df0,0x4436df801f13f06a,0xe77dff66df8da0df,0x51f25f7da0df0d85,0xf0762dfc72df05f8,0xd72df0bda0dff52d,0x10b1010121f87b3f,0xf17baf0101044f04,0x377f0109af10682d,0x05076df0400b8af0,0xaaf382df0582df17,0x05202536df02fc3f,0xdf492df086f0500b,0x2df592dfe82df192,0xfa92df0287f45f89,0x2992df070207c92d,0x0500b04636dfcaf0,0x82df0092df792df7,0xa2292dfdaf692dff,0xf02bce27df3f77df,0xdfa3a2df242ab17d,0x5f4a2dfe9f5b35a2,0x9f4b60df4531df44,0xf4531df027df4045,0xb31b423233b4531d,0xb09f1053df301531,0x178c02b203197f02,0xbeaf02aa2df3a32f,0x20137df5b05b21a2,0x3f5b3ea2dfa2a86f,0x6df242caf0275f11,0xf38c0fd0df455f83,0x86f75f1b50dfaa2d,0xdf13065f8c2fd0df,0xf97f0203a7f8cfd0,0xcd1dfdc3897df101,0xf3ab65b1bc237df3,0x31412c1cd1df0b2d,0x307cf2b153df306d,0x19645df2b03112f0,0xdf2bb55df16eb1cc,0xdf95f69c1bf13bb2,0xb7f2b6b2df62bab2,0x30b3dc308b2df2b6,0xdf69c136310437df,0x2c0df08afd3f15b2,0xbf9c555f276df351,0xfd3f179f95f39c50,0xaf9c85f132c0df44,0x103c7f9c2c0df16f,0xcf5b319c1e1f12f0,0x91df0310343f8f08,0x60df4ec45576df4e,0x33b4e91df4e91df2,0x5b02c4354f32c020,0x308f63dbf0306f2c,0x0b9b5b5bf030b434,0x0430ba5f5b30b32c,0x302f8f0305b389c6,0xdf4036317c2df034,0xdf4dc45e93df4090,0xdf4090dfca3dfab3,0x9c2df484090dffc2,0x22c22c22c28090df,0xc4df2427c2dfe7f8,0x012a61df584df24c,0xa61df3032a61df21,0x7263be4df602db02,0xdf0b43232033b436,0xf1df40b40b1045b5,0x4649f1df02010b4a,0x3b43239f1df64046,0xf3643b69c2df4646,0x3b432367342cb60d,0x2c4476df35306203,0x102cbf1df3263101,0x20b4d2df3bf1df43,0x626262c4b60df203,0xd02df603232b60df,0x4d02df12619a6df2,0x2df640b2d02df626,0x0406464260df600d,0x430263264260df64,0x7f163140b30b6410,0xc255b5f77df3060f,0x025b4f6df025642b,0x32b5f0b3bc2df242,0x47df64640206bf0b,0x20304064260df644,0x0647f6df60464640,0x0304920dfec2df04,17330]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[Jx,Jb,Ja,Jc,Jf,Jd,Je,JW],[Jx,Jb,Ja,Jc,Jf,Jd,Je,Jg],[Jx,Jb,Ja,Jc,Jf,Jo,Je],[Jx,Jb,Ja,Jc,Jj,Jd,Je],[YC,Jb,Ja,Jc,Jf,Jd,Je],[0x0000f0f000000000,Jq,Jb,Ja,Jc,Jf,Jd,Je],[Jy,Jq,Jb,Ja,Jc,Jf,Jd,Je],[Jy,Jk,Jb,Ja,Jf,Jd,Je],[Jy,Jh,Jb,Ja,Jc,Jf,Jd,Je],[Jy,Js,Jb,Ja,Jc,Jf,Jd,Je],[Jy,Jb,Ja,Jc,Jf,Jd,Jo,Je],[Jy,Jb,Ja,Jc,Jf,Jd,Je,Jv],[Jy,Jb,Ja,Jc,Jf,Jd,Je,Jg],[Jy,Jb,Ja,Jj,Jd,Je],[J4,Jb,Ja,Jc,Jm,Jf,Jd,Je],[J4,Jb,Ja,Jc,Jf,Jd,Je],[Jq,Jl,Jb,Ja,Jc,Jd,Je],[Jq,Jk,Jb,Ja,Jc,Jf,Jd,Je],[Jq,JA,Jb,Ja,Jc,Jf,Jd,Je],[Jq,Kt,Jb,Ja,Jc,Jf,Jd,Je],[Jq,Jh,Jb,Ja,Jc,Jf,Jd],[Jq,Jh,Jb,Ja,Jc,Jf,Jd,Je],[Jq,JX,Jb,Ja,Jc,Jf,Jd,Je],[Jq,Js,Jb,Ja,Jc,Jf,Jd,Je],[Jq,Jb,Ja,Kc,Jc,Jf,Jd,Je],[Jq,Jb,Ja,Jc,Jm,Jf,Jd,Je],[Jq,Jb,Ja,Jc,Jf,Jd,Jo,Je],[Jq,Jb,Ja,Jc,Jf,Jd,Ji,Je],[Jq,Jb,Ja,Jc,Jf,Jd,Jv],[Jq,Jb,Ja,Jc,Jf,Je,Jg],[Jq,Jb,Ja,Jc,Jj,Jd,Je],[Qp,Jb,Ja,Jc,Jf,Jd,Je],[Qe,Jb,Ja,Jc,Jf,Jd,Je],[JF,Jk,Jb,Ja,Jc,Jd,Je],[Jl,Jk,Jb,Ja,Jc,Jd,Je],[Jl,Ju,Jb,Ja,Jc,Jd,Je],[Jl,JA,Jb,Ja,Jc,Jd,Je],[Jl,JQ,Jb,Ja,Jc,Jd,Je],[Jl,Jh,Jb,Ja,Jc,Jd,Je],[Jl,JK,Jb,Ja,Jc,Jd,Je],[Jl,Js,Jb,Ja,Jc,Jd,Je],[Jl,Jb,Ja,Jc,Jm,Jd,Je],[Jl,Jb,Ja,Jc,JO,Jd,Je],[Jl,Jb,Ja,Jc,Jd,Jo,Je],[Jl,Jb,Ja,Jc,Jd,Ji,Je],[Jl,Jb,Ja,Jc,Jd,Je,Jv],[Jl,Jb,Ja,Jc,Jd,Je,JW],[Jl,Jb,Ja,Jc,Jd,Je,Jg],[KC,Jb,Ja,Jc,Jm,Jd,Je],[KO,Jb,Ja,Jc,Jd,Jo,Je],[XH,Jb,Ja,Jc,Jd,Je,Jv],[Kp,Jb,Ja,Jc,Jd,Je,Jg],[YS,Jb,Ja,Jc,Jm,Jf,Jd,Je],[KD,JA,Jb,Ja,Jc,Jf,Jd,Je],[KD,Jh,Jb,Ja,Jc,Jf,Jd,Je],[KD,Jb,Ja,Jc,Jm,Jf,Jd,Je],[KD,Jb,Ja,Jc,Jf,Jd,Je],[Vb,JA,Jb,Ja,Jc,Jf,Jd,Je],[Vb,Jb,Ja,Jc,Jf,Jd,Je],[Jk,Ju,Jb,Ja,Jc,Jf,Jd,Je],[Jk,JA,Jb,Ja,Jc,Jf,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1396) (nx := stop_x_7) (decHints stop_P 1772 [0x6df06042020b97df,0x0b0a61df0202028f,0x30c60df5b38c2df0,0xf5b79f30436f6df0,0xcc2df36040260be7,0xdf447df40b40400b,0x33b4fa1df10b4fa1,0xdf4ce0df8143b232,0x7df177df4dc45676,0xbce0df484ce0df46,0x38384232a5fb5f33,0x40b5776df4551df0,0xf404551df260df10,0xc102010b4551dfc5,0xc43df19cf306d318,0xdf138c304c031010,0x43df0304c06d3343,0xc07bf305b050303c,0x500e2df4cd5f0304,0x5660df434df504df,0xb1b9be3f1b51e1df,0x9b51e1df5e5f28f9,0x8bff5fabf9b1b18f,0xf97bfae2df1b59bf,0x9905df17b5df125d,0xcc9335df49085df1,0x90101160df97a1df,0x07a1dfef2df1f2df,0xdf9bf8bf94bf3f03,0x038f930f0f3f97a1,0x6dfef5df4bd5fbbf,0x4b44b316df14b4a3,0x06c4b010125f1df4,0x3f0bee2df14f348f,0x5f1dfabf4b9b4b9f,0x2df6c4bf3f0cbf6c,0xf5df43897df1307f,0x9f3abbcab30bdc30,0x030bab0b18f31015,0xfbe2df5bab068fab,0x30bf2df0b3ab7a1d,0x6df707b0701d7414,0xdf090cbf7b0f5f0f,0xdf07b0003df7b9f2,0x1e2df00b07b0bce2,0xf700dfe5dfb36df3,0xdf305fe6df70250d,0xbf036b0ae2df3b50,0x06b078f6b04f58fb,0x500b6b7a1dfde2df,0xa5f68f84f2df589f,0x38f90f003df7f2df,0x2554f60e2df78f85,0x3654f9d61a41df06,0xf6213df54f913df6,0x6a41df2b13df313d,0x3df113dfa8f013df,0x4f062c5643150fa1,0x1df2c43b60df32c5,0x030698f3bca8f3a4,0x6713df354f5e6df6,0xfa41df313df213df,0xf613dfe13df6f03d,0xfa41df54f92f813d,0xfbf413dff13df3b8,0x63c13df6a41dfebf,0x793df1416de03df3,0xa3df04cf80df4faf,0xf0b0d36f04c65f10,0xf80df743df6df80d,0xf7c2df10423df14c,0x23df4cf80df0cf1c,0x41f1f836f0810106,0xf4016f22f1704df0,0xf525460df85f634d,0xf31b550dfc8f691d,0xd323df691df1460d,0xf156f0e23df10306,0x91df313460df843d,0xdf2cfc23df423df6,0x460df46fb23df923,0xf233df691df133df,0x0508c011fc8f1b7b,0xb053df01010202b1,0xf1014c0333df2b12,0xc36d3174c310cd2d,0x225df0b131313139,0x6f0102b406041041,0x833df1e60df096f6,0x0031dfc33df633df,0x60df0733dfa33df6,0xf923dff33df1d8fe,0xe60df60cf031df46,0x5f3cf6d33df031df,0x1010106040409c1d,0x01031df6d13943df,0xdf0b23df12b153df,0xf3034c66f0101e33,0xbb34c32ac5df303b,0xd433df304c460df3,0x3043df1303812df6,0x8f143df4c812df31,0x102b0209c104073d,0xf18cf013a43df102,0x14cf0c23df10e60d,0x06d310104c8c1050,0x1bf0df130319cf01,0x0df1055f1098f152,0xf33df131bf0df185,0x106cf1460dfbf0df,0x60161e03df31016d,0x109c1040c60df130,0x30207cf136d10310,0x8c204c250df02050,0x8f623df5b233df30,0x5b3653df833cf01e,0xcf1143df0409f030,0xdf5cf0e60df1cf02,0xc8f130597f12f453,0x6df04376f66f36f0,0x34cb80df40c7f3d3,0xd76f06d5a7f976df,0x133df6cf3b80df80,0x3df4cf030243df6d,0x80dfd33dfe33df45,0xf00e2df653df39cb,0x021f876f386d333d,0xdf63fa2df0509c04,0x53dfacf853df0953,0x08c052bf041e2dfb,0x53df0d53dfe53df3,0x4fbcf063df8c2dfc,0x454654df5d24df48,0x545ecffcf48963df,0x63df763df5463df4,0x584f323df23fdcf5,0xf48aa3df454654df,0x29f45452a3dfbb3d,0x1f273df24f373df5,0x54893df850423df3,0x5f93dfcb3df889f8,0x8c5473df85856028,0xdf5419f993df2425,0x2ba3df873df82a73,0xf5121258773df65f,0xdf833f973df1a73d,0xc5f4df82f0df0251,0xc3df1a3df82f0dfd,0x0df693dfdb3df857,0x82f0df184814142f,0xf151df1f73df8101,0x5dfcc3a0dfeb325d,0x93a0df1d983df184,0x1919f13a3df283df,0xa0df48fafda3df68,0x3df629f4783df143,0xf4983df649c2df88,0xf96383df93a0dfa2,0x6683df583df1483d,0xae5df4471df40cf1,0x3df854a3df4471df,0x83dfe83df2c3dfeb,0xc8471df484471dfd,0x506df42d0df40200,0x3df456a3df42d0df,0xeb4083df84c3df0b,0x193df093df42d0df,0x26c26c2d0df293df,0x53cd6ff83df16c21,0xf165450e1df4a6df,0xf686545783df093d,0x5a3df18f03df9b3d,0x7a3df19fc2ffb3df,0xdfa76df80d0df016,0x4fa3df824f17d0d0,0x1856b3df80d0df18,0xa0df8a3df0b6d810,0x4a0df10bb76dfdc4,0xdf193df184841414,0x81b3dfab4a0df883,0xf573dfab9b3df1ab,0xb3df8412b3df673d,0xfea3df1c4f5c3df3,0xf50bfaf382df0c3d,0x281b3df2373df589,0xdf183df249b3df24,0xb3df8585383df7b3,0xdf623dfd4f6c3df8,0xdf1c3df25b3df4b3,0xb0df065ff82dfe82,0xfeb657dfc76df1d8,0xf1293df464148b0d,0x8b0df983dfeb983d,0xb3df7ba93dfb93df,0xdf5fb3df07b10107,0xcf3c3df0b73dfc73,0x4853df680c3df081,0x483df0202b3df250,0x5a83df24fb3df042,0x3df080a73dfa73df,0x570df05c53df081c,0x57df957dfd76df0d,0x3df7a3df6b570df8,0xe7f5c3df3b3df027,0xf3c3dff83dff73df,0x04493df683df583d,0xb83dfc83df40c3df,0xc3df8b3df6b570df,0xb973df06b473df06,0x3dfe73df51c3df06,0x6f6d36f08a3df8d7,0x3df165453c53c583,0x3df686545ec3dffc,0xdf0d3df18013df2d,0x1d3dfdc3dfd2f3d3,0xdccc0df0b251df16,0x413cc0df10be76df,0xdf153cc0df184841,0x1bd3df9d3df35cd3,0x3df1e6f8ed3df314,0xf5b2df9afdd3dfad,0x464140c0f1d08b0d,0x3df05052e3df0cc0,0x7e3df300b0d00d1e,0x5e3df8e3df03e3df,0xdf059e3df6e3df04,0xc187dfa997df24e3,0x2820a12a163c252b,0x0b4dfa741113df60,0xa4df102a4df28c25,0xf3dfafe3df8f3df1,0xd2b185df151a2b62,0x2b255df16eb1cc1b,0xdf10f3df917f3df2,0x2bde3df62b63c5f3,0x87dfaa97df6ee3df,0xf63ca12a163c5206,0x3dfc6f1f3df1dc3d,0x7f3df23c0df99f8f,0xf6023c54f3df3cbd,0xdf1f3df1055f6e6d,0x1619f3c23c0df040,0x29266f3df3c3c0df,0x73c13f3df63c2921,0xba4df3a4df1b4dfa,0x04df0a4df1f94df0,0xa2bff3df004dfa42,0x6df449f4c01df42b,0x1df69f40bd27dfae,0x4b24b3b4c01df4c0,0xe4f104df1424b212,0x50251b42360df21b,0x2b74df02e74df1b2,0xdf1b660dfa4964df,0x804dfdb5b34df944,0xa60df242904df1b2,0x4a4df258c253c204,0x20a4df128a4df020,0xb51b344dfa4a64df,353573555709]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[Jk,Kt,Jb,Ja,Jf,Jd,Je],[Jk,JQ,Jb,Ja,Jc,Jf,Jd,Je],[Jk,Jh,Jb,Ja,Jc,Jf,Jd,Je],[Jk,Jh,Ja,Jc,Jf,Jd,Je],[Jk,Js,Ja,Jc,Jf,Jd,Je],[Jk,Jb,Ja,Jc,QK,Jf,Jd,Je],[Jk,Jb,Ja,Jc,JN,Jf,Jd,Je],[Jk,Jb,Ja,Jc,Jm,Jf,Jd,Je],[Jk,Jb,Ja,Jc,Jf,JO,Jd,Je],[Jk,Jb,Ja,Jc,Jf,Jd,JI,Je],[Jk,Jb,Ja,Jc,Jf,Jd,Jo,Je],[Jk,Jb,Ja,Jc,Jf,Jd,Ji,Je],[Jk,Jb,Ja,Jc,Jf,Jd,Je,Ko],[Jk,Jb,Ja,Jc,Jf,Jd,Je,Jv],[Jk,Jb,Ja,Jc,Jf,Jd,Je,JW],[Jk,Jb,Ja,Jc,Jf,Jd,Je,Jg],[Jk,Jb,Ja,Jc,Jj,Jd,Je],[Jk,Jb,Ja,Jm,Jf,Jd,Je],[Jk,Jb,Ja,Jf,Jd,Ji,Je],[VH,Jb,Ja,Jc,Jf,Jd,Je],[YZ,Jb,Ja,Jc,Jf,Jd,Je],[Y4,JA,Jb,Ja,Jc,Jf,Jd,Je],[Ju,JA,Jb,Ja,Jc,Jf,Jd,Je],[Ju,Jh,Jb,Ja,Jc,Jf,Jd,Je],[Ju,Js,Jb,Ja,Jc,Jf,Jd,Je],[Ju,Jb,Ja,Jc,Jm,Jf,Jd,Je],[Ju,Jb,Ja,Jc,Jf,Je,Jg],[Ju,Jb,Ja,Jc,Jj,Jd,Je],[XN,Jb,Ja,Jc,Jf,Je],[J7,Jb,Ja,Jc,Jf,Jd,Jo,Je],[J7,Jb,Ja,Jc,Jf,Jd,Je],[JA,JQ,Jb,Ja,Jc,Jf,Jd,Je],[JA,Jh,Jb,Ja,Jc,Jf,Jd,Je],[JA,VM,Jb,Ja,Jc,Jf,Jd,Je],[JA,JK,Jb,Ja,Jc,Jf,Jd,Je],[JA,Js,Jb,Ja,Jc,Jf,Jd,Je],[JA,Jb,Qi,Ja,Jc,Jf,Jd,Je],[JA,Jb,Ja,VR,Jc,Jf,Jd,Je],[JA,Jb,Ja,Jc,Jm,Jf,Jd,Je],[JA,Jb,Ja,Jc,Jf,JO,Jd,Je],[JA,Jb,Ja,Jc,Jf,Jd,J6,Je],[JA,Jb,Ja,Jc,Jf,Jd,Jo,Je],[JA,Jb,Ja,Jc,Jf,Jd,Ji,Je],[JA,Jb,Ja,Jc,Jf,Jd,Je,Jv],[JA,Jb,Ja,Jc,Jf,Jd,Je,JW],[JA,Jb,Ja,Jc,Jf,Jd,Je,Jg],[JA,Jb,Ja,Jc,Jj,Jd,Je],[JA,Jb,Ja,Jf,Jd,Je,JW],[Ky,Jb,Ja,Jc,Jf,Jd,Je],[Ky,Jb,Ja,Jc,Jf,Jd,Je,Jv],[KP,Jb,Ja,Jc,Jf,Jd,Je],[KP,Jb,Ja,Jc,Jf,Jd,Je,Jg],[Y7,Jb,Ja,Jc,Jf,Jd,Je],[J8,Jb,Jc,Jf,Jd,Je],[Zc,Jh,Jb,Ja,Jc,Jf,Jd,Je],[Kt,JQ,Jb,Ja,Jc,Jf,Jd,Je],[Kt,Jh,Jb,Ja,Jc,Jf,Jd,Je],[Kt,JK,Jb,Ja,Jc,Jf,Jd,Je],[Kt,Js,Jb,Ja,Jc,Jf,Jd,Je],[Kt,Jb,Ja,Jc,Jf,JO,Jd,Je],[Kt,Jb,Ja,Jc,Jf,Jd,Jo,Je],[Kt,Jb,Ja,Jc,Jf,Jd,Je,Jv],[Kt,Jb,Ja,Jc,Jf,Jd,Je,Jg],[Xa,Js,Jb,Ja,Jc,Jf,Jd,Je],[KR,Jh,Jb,Ja,Jc,Jf,Jd,Je],[JQ,Jh,Jb,Ja,Jc,Jf,Jd,Je],[JQ,JX,Jb,Ja,Jc,Jf,Jd,Je],[JQ,Js,Jb,Ja,Jc,Jf,Jd,Je],[JQ,Jb,Ja,Kc,Jc,Jf,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1396) (nx := stop_x_7) (decHints stop_P 1886 [0x5454fb5df54b97df,0xb41b04df654d54df,0x1b1d71dfcb0c5df1,0xbd71df41b1011b84,0xf1b3b451b854df21,0xb4d71df534dfa44d,0xdf1b4d04df3b1b4c,0x1f6c5df425df4e04,0x755df4cc4051df16,0x52561f4024df1010,0x1f285f444df1b3b4,0x1df9624df914df46,0x04dfd14df29f3b05,0x14df051df4024dfd,0xdf923df414df8bf5,0x61f525dfc24df214,0xf940df624df914df,0xfb14df4463df051d,0x14df040f14df614d,0xfde3df814df961f7,0xdfc04df424df051d,0x1f4314df6b2dfc14,0x14df9524df051df6,0xdf804df9bf724dfe,0x4df051dfa04df124,0xf43f324df224dfa1,0x45d0df45446fb23d,0x1f4545d0df40442f,0x34df24b3b45d0df6,0xdf424b24b2abf4b1,0xc23df41f034dff24,0x841b59f1b46431df,0xb4431df086df041b,0x1b25431df614df4c,0x1b21b4251b5854df,0xfb44df1b3b5754df,0xdf169f9c34df604d,0xfecf484ff86dfeb0,0x9ff86df086dfc86d,0x4df461f714df4946,0x54df3b4252569f71,0xf844df1b3b42e5f9,0x556fd34df6a0df22,0xd6df26fc6df253c2,0xb4591df914df2514,0x21b584f252125253,0xfbbe2ff34df213df,0xf1b8563df1b14d0d,0x11b41b29e6df244d,0x4f1bbb1bb4d0df10,0xdff24df1b2644df2,0x21b354df4d0dfa14,0x0df1b51b5064df1b,0xdf459f3044df1b46,0x1b963df4b41dffc6,0x3459fc86dfbe6df4,0x4df23b459fb14df4,0x54df25e3f564dfb5,0xdf43b2e3f5464dfc,0xc44df144df53f054,0x40b41331df22f67f,0x486df386df4030dc,0x4df41b434331df10,0xfe54df3b4331dfd1,0x3b2515464df12518,0xdf544dff6f154df4,0x50b2585f582dfd44,0x2bc21b0b2e27df32,0xf2425d86df020b24,0xf764df5e14df014d,0x21e1df252525891d,0x2df744df63f254df,0x404d6df4eb0df709,0xff86df40be6dffcf,0xf474eb0df69ff86d,0xb0df61ff14dff14d,0xdf3b4734df834dfe,0xdf43b2525228f164,0xfc44df1be23dfe44,0x1d40418f0df4753d,0x796df41010ce6df4,0x4df4748f0df696df,0xf8f0df61f024df02,0x64df3b4934dfa34d,0xf44df43b2525f5f2,0x2953dfd44df1b2cf,0x6df2020de6df250a,0x5bd204024296df09,0x25a824df24124df2,0xf550df6bd53df21b,0xcfc41df850dfa54d,0xff27df3054df00dd,0xfe44df104df0c34d,0xf4396df196dfd34d,0x34df020c44df304d,0x550df0a6df1a6dfe,0xc41dfb04dfa54df3,0xfe04df154df273df,0xdf414dff44df034d,0xdf234df4324df224,0x4dfb24df924dfd44,0x41df454df550dfa2,0x664df364df254dfc,0xdf2525904dfae2df,0x044df1b53e3dfc41,0xf451bc8f460dfc8f,0x48267df4584f841d,0xdf4945496df277df,0xdf764df5524dfd24,0x133df51f454df354,0x4df45591df4591df,0x464df643b591df62,0xf51a54df641313df,0x9f763df891df660d,0x1b2564dfb54df1b8,0x854df464df2754df,0x0df954df164dfa0b,0x4df2373df891df66,0xf464dfe24df21be5,0xdf134df114dff04d,0x0df724df514df264,0xf364df1b5891df66,0x54df233dff9f664d,0x6df450b45192dfaf,0xe64df4569f4040ee,0x50b5852dff64df15,0xdf4045186df6040b,0xb4dfa28c050b5474,0xb774df0a2e94df02,0xf0a28c0070df20a2,0x74df0a2e94df9a4d,0xf684c5df6052db5f,0x265df0160df08e4d,0x84df6056525745df,0x974df0804df60600,0x240046df2874df09,0x02184df020f11df0,0xd5df997df202db02,0xf6b60df202bc20aa,0xf602506a62a15d6d,0xd74df60c74df413d,0x4df30250df146df0,0x4df473df0904dfd7,0x4246df805284df87,0x876df377df889f85,0x85974df028a74df5,0x84df50b5284df0b5,0xdc30b3145384df04,0x573df801df130153,0xf0b2df494df31b32,0xf952df9d3df3801d,0x1b0b252682dfe84d,0xfbc494df2360dfab,0x59f31b5b63df801d,0xf30203784df21b42,0xf294df2360df176d,0x32673df801dfc84d,0x0dfd84dff84df21b,0x4df3194df801df36,0xb801df232be2df39,0xf1030af1b094df31,0xdf01010174df1c5d,0x05050fa4df2019f4,0x3c1cb1794df0108c,0x825df185df194251,0xdf22b10855df102b,0x5a4df18c151510b4,0xa94df2ba04df12b0,0x3df24799f994df19,0x01df17272b01dffe,0xdf2072b01df1212b,0x2020c020cf3dfe36,0xa0202b94dfaa4df0,0xb4416df24b3c2524,0xb4df22b10706df22,0xdf0ca4df6a4df251,0xdf204df12122b894,0x299f1627299f48f3,0x76ff3df7210578c7,0xf0217eaf020b50df,0xdfa97df27071773d,0x70df23c2b024a6d5,0x058c1a1560d6df2d,0x1510f2f1a4dfebf1,0xf012b1e6df01bb8c,0x015052b4df02da4d,0xb31df2f3df7004df,0x70aa2df32774df02,0xf71721873dfb31df,0x10721df10157b31d,0xf784df10b1037df3,0x21df066df55f217d,0x51ea4df721df1017,0x21a61df518c13121,0xb78c200b2137df3a,0x2f127523b4df5250,0xa66df701292df023,0x20508c075d94df01,0x4df5054b4df07250,0xf797f3103f3df710,0x94df01973df0e66d,0xdf2420508c071029,0x24b4df546f3df446,0xdf587a7f2367df78,0xf7794dfea4df2c94,0xf4b4df3b4df5a94d,0xdf0502333df7da4d,0xdf7b3c299f252a73,0x05c63df541df0a60,0x0520fa2df21f6df7,0x4df0c4df2a60df7b,0x4df2b73df541df9b,0xfab4df0cb4df20eb,0xdf541dfa60dfbb4d,0xce2df71c4df20fb4,0x01d7c0f7140207b0,0xb4df02c73df0107b,0xa60dfdb4dfbb4dfa,0x1e3df0541df07b07,0xdf49f3df646df242,0x05d63df511df0070,0xf6b05208c2b50df3,0x0d73df511df2070d,0xdf070df2c4df0203,0xdf6c4df35c4df511,0xf3df3304df020de2,0xdf05797f300d30ba,0xc4df323c4df03e73,0xdf0511df077c4df4,0x5050b5df3df044e3,0x45622df505dc4df0,0xf5d4df1d4df4d4df,0xf3d4df7d4df52d4d,0x13c1433df73f6d4d,0x65df6eb1cc9985df,0xf92b045df1f35df7,0x6919169b0df18d4d,0x60cb8cb10cba6f10,0xd4df5d1cb10af4df,0xb6cb1cb129b0df1e,0xdf93c19a70df151c,0x365df16eb1cc9940,0xdf1fd4df919045df,0x9a6df691919269b0,0x202df2063b4202df,0xad4df12cd4df760c,0x42feb6df262202df,0xdf324b101203b44b,0x14124b9d4df62dd4,0xbb3f6df1bb0bb8bb,0xc3136bb1bb1bb160,0xcab0b237df380f3d,0x4df1ab631310babb,0xf71d712c19b0dfc8,0x17b07b346df106c0,0x17bbd4df7171799f,0xdf767b9b0df9b4df,0x37df34d1df0d3850,0xdf546df36b06b703,0x3132616b4d1dfb04,0x49f4b61736b4d1df,0x04b203b44b442f4b,0x4df23e4df344b201,0x44b2744b92e4df1e,0x945df0095df19c12,0xb0cc0e25df9b75df,0x4dffe4df1e35df0e,0xdf62b0f4df0108ee,0xf1ce4dfde4df0c04,0xfa45df019c10d50d,0xeb0cc0d25df9c75d,0xf4df1e35df465df0,0x606bf4df01081cb6,0x1f4df2f4df0d04df,0xf5d1ccb3486df41c,0x049c5df71c3bfc5d,0x1011c0cb81d4dfcb,0xf4df1ccb434cb1cb,0xb0016df20707df13,0x7f4df103b4bd5df4,0x1404141cf4df01cb,0xf5d050786dfcb014,0x0108cb310ed0566d,7702705375]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[JQ,Jb,Ja,Jc,Jm,Jf,Jd,Je],[JQ,Jb,Ja,Jc,Jf,Je,Jg],[JQ,Jb,Ja,Jc,Jj,Jd,Je],[Kv,Js,Jb,Ja,Jc,Jf,Jd,Je],[Kv,Js,Jb,Ja,Jc,Jf,Je],[Kv,Jb,Ja,Jc,Jf,Je],[J2,Jb,Ja,Jc,Jf,Jd,Ji,Je],[J2,Jb,Ja,Jc,Jf,Jd,Je],[Jh,JX,Jb,Ja,Jc,Jf,Jd,Je],[Jh,KE,Jb,Ja,Jc,Jf,Jd,Je],[Jh,JK,Jb,Ja,Jc,Jf,Jd,Je],[Jh,Kz,Jb,Ja,Jc,Jf,Jd,Je],[Jh,Js,Jb,Ja,Jc,Jf,Jd],[Jh,Js,Jb,Ja,Jc,Jf,Jd,Je],[Jh,Jb,Ja,VQ,Jc,Jf,Jd,Je],[Jh,Jb,Ja,Kc,Jc,Jf,Jd,Je],[Jh,Jb,Ja,Jc,JD,Jf,Jd,Je],[Jh,Jb,Ja,Jc,Jm,Jf,Jd,Je],[Jh,Jb,Ja,Jc,Jf,JO,Jd,Je],[Jh,Jb,Ja,Jc,Jf,Jd,JV,Je],[Jh,Jb,Ja,Jc,Jf,Jd,Jo,Je],[Jh,Jb,Ja,Jc,Jf,Jd,Ji,Je],[Jh,Jb,Ja,Jc,Jf,Jd,Je,Jv],[Jh,Jb,Ja,Jc,Jf,Jd,Je,JW],[Jh,Jb,Ja,Jc,Jf,Jd,Je,Jg],[Jh,Jb,Ja,Jc,Jf,Jd,Jg],[Jh,Jb,Ja,Jc,Ki,Jd,Je],[Jh,Jb,Ja,Jc,Jj,Jd,Je],[Jh,Ja,Jc,Jm,Jf,Jd,Je],[Jh,Ja,Jc,Jf,Jd,Je,Jv],[Vd,Jb,Ja,Jc,Jf,Jd,Je],[Vd,Jb,Ja,Jc,Jf,Jd,Je,JW],[JT,Jb,Ja,Jc,Jf,Jd,Je],[JT,Jb,Ja,Jc,Jf,Jd,Je,Jg],[KV,Jb,Ja,Jc,Jf,Jd],[KV,Jb,Ja,Jc,Jf,Jd,Je],[XZ,Jb,Ja,Jc,Jf,Jd,Je],[JX,Jb,Ja,Jc,Jf,JO,Jd,Je],[JX,Jb,Ja,Jc,Jf,Jd,Jo,Je],[JX,Jb,Ja,Jc,Jf,Jd,Je,Jv],[JX,Jb,Ja,Jc,Jf,Jd,Je,Jg],[JX,Jb,Ja,Jm,Jf,Jd,Je],[JX,Jb,Ja,Jf,Jd,Ji,Je],[VM,Jb,Ja,Jc,Jf,Jd,Je],[Zj,Jb,Ja,Jc,Jf,Jd,Je],[Xe,Jb,Ja,Jf,Jd,Je],[Jn,Jb,Ja,Jc,Jd,Je],[JK,Jb,Ja,Kc,Jc,Jf,Jd,Je],[JK,Jb,Ja,Jc,Jm,Jf,Jd,Je],[JK,Jb,Ja,Jc,Jf,Jo,Je],[JK,Jb,Ja,Jc,Jj,Jd,Je],[0xaaaa0000aaaaaaaa,Jb,Ja,Jc,Jf,Jd,Je],[QE,Jb,Ja,Jc,Jf,Jd,Je],[J9,Jb,Ja,Jc,Jf,Jd,Ji,Je],[J9,Jb,Ja,Jc,Jf,Jd,Je],[Js,Jb,Ja,VQ,Jc,Jf,Jd,Je],[Js,Jb,Ja,Kc,Jc,Jf,Jd,Je],[Js,Jb,Ja,Jc,J0,Jf,Jd,Je],[Js,Jb,Ja,Jc,Jm,Jf,Jd,Je],[Js,Jb,Ja,Jc,Jf,JO,Jd,Je],[Js,Jb,Ja,Jc,Jf,Jd,Jt,Je],[Js,Jb,Ja,Jc,Jf,Jd,Jo,Je],[Js,Jb,Ja,Jc,Jf,Jd,Ji,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1396) (nx := stop_x_7) (decHints stop_P 1898 [0x7df21141df1b97df,0x1515101bc1cb5118,0xdf16cb1141df123c,0x018108f4df11b141,0xdf0c60df01613df6,0xdf13f4df387df886,0x041f4dff73df0e04,0xdf8be0dfdc8ef4df,0x5df850b5487df986,0xe0dfc36df477df8e,0x44f4df8cb8f4df4b,0xb0bbe0df2f4df048,0xec0ef4df8794df0c,0xe4df405df404b204,0x04105df04705df01,0x05df40ee2df20404,0x80df0005df204ec7,0xf4df2e4df505df4d,0xdf40205df4d80dff,0xd80df0b1013b4d80,0x3df0b9d4df605df4,0x0bd80dfff4df0408,0x894df0305df805df,0x741df52520b2a6f2,0xf2a6f20c05df4250,0x3a2dfc15df23114d,0x5dfcb26915df2a6f,0xcc15df87f2107f41,0x020b815df2cba6fb,0x15df741df215dfcb,0x102cb5201741df56,0x6f736df1010d05df,0x04dfa15df215df2a,0x183df741df014dff,0xfa6f1bc2dfb15df6,0x212cb26715df741d,0xdf315df6741df2cb,0x6df4b45df11af515,0x461f41c31c3b9769,0xdf4eb4cc2d4df9bd,0xdf94749191010955,0xbd9bdd8f625df725,0xdfc31df0f3df9197,0x4b925df8d5df3ee4,0xf9bd961f9f75df19,0x55df9c31dfcc0d4d,0x1dfc25df9191010a,0x5df9d9f7925df9c3,0xdf6633dfa25df1b2,0x55df04040c2607f6,0x646225df565df090,0xdfde5df6079f643b,0xdf060ab2df6088d5,0xf6225df096f69155,0xf135df235df0314d,0xb735df4561df733d,0x55df463b4925df22,0x35df4561df965dfc,0x04f3f263b4561df6,0xb0806df13b44b22b,0x5dfd55df19355df2,0x35df0414ff4df0a6,0x35df64e0f2142b47,0x09df3df286df6015,0x769474df785df606,0xc4df665df0eb0cc9,0xdf9193c169f1909d,0x85df12b030ed1666,0xf1eb1cc919e64df9,0x1384df0c65dff55d,0x96df585df345df19,0xf3df218d4df91bdb,0xfd96dfd45dfa1f97,0xdfbb2df996dffe4d,0x95df485df1bd2de5,0x61f685df04814df3,0xf2283dfa1f1814df,0xfe45df1bdb1f585d,0x5df11f2dfd75dfa1,0x88f165df0a1fccf4,0x0df833dfc45df101,0x2b01951687df2194,0x0df26301df51513c,0xf624df914df19194,0x635df1783df6301d,0x301df455df4940df,0x2b603f255df16cc1,0x260df1081bb896df,0xdf62b2e6df0109c1,0x75df0c5f095dfa14,0xdf0e60df69e55df3,0xdf63996df679f555,0x5f0f4df6971df757,0x14df679f806df609,0x865df6475df79f0c,0x6f6a33df169165df,0x3a96df1b21df0469,0x00b437df680f1dc1,0x4df6b21df10b19c1,0x5dfb21df0883dfd1,0x6cc1ebd84df19157,0xf0aafb55dfb65df1,0x787df2d75df5160d,0x1df5f65df05b25df,0xdf537df3865df0c2,0xd05dfc05df10b135,0x55f21327df2165df,0xfbf5dfaf5df435df,0xdfa85df725df160d,0x1df724dfe14df514,0xf02021414383dfc2,0xdfc21df675df160d,0x5df9c21df0909e75,0x3cf2afe65df39f06,0x01d17b96df102b01,0x983df60024df1704,0x5dfbd245df735df0,0x6cc0ebab4df09077,0xf205075dfdb52504,0xfb85df136df0a35d,0xf010402483df124d,0xdfc96df30109875d,0xf0100d175df0b3f3,0x36dfc35df535df12,0x583df224dfc85df2,0x975df01040535df1,0xf09994df345df39f,0xf555df0cc0eb2c4d,0xa25dfc45df696f66,0xce4df0901df275df,0x35dfd35df08b2df6,0xf6625df96f336dfb,0xdf324df414dfd85d,0xdfb65df6683df901,0xf96f6404935df1f4,0xf065df0a75df901d,0x45df874dfbbfe65d,0x5e3df901df3c4df4,0xd195df166fe60df0,0x96dfd45df9ac0df1,0x7df681eb95f3df1d,0xdf14ac0df481bf75,0x46cceb9424df4e85,0xcac0dfc1f4195df6,0xdf96f65df9674dfc,0x75df175df6cc1075,0x95df775dfc33df12,0xdfe45df9470df1d2,0xfcc6f3dfee3dfe96,0xf8de4df7e5df035d,0xfc7fb7f567df475d,0x455df4470df4235d,0x5dfcc9524dff85df,0x5df2f4df575df4f2,0xb470dfd0f295df77,0xf38fe75df675df9e,0xcca94df875df974d,0xfa75df975df375df,0xdfd33dfe33dff52d,0x91395df485df9940,0xdf5f75df101c25df,0xf635df16e85df301,0xf61f914df940df42,0xf9f85df301df624d,0x01df1b85df96a85d,0xf10885df16ec3df3,0xfc85df6301df10b4,0x85df10f33df1d85d,0xdeb735df195df075,0xb4df295df285df01,0xdf93c2bd29a70dfb,0x60641df5795df641,0xf420eb102bf9f6df,0xf824df995df2a70d,0x0df1026a83df641d,0x0920895df641dfa7,0x0202020420520201,0xdfe95df51d50df01,0xf5b95df9f3df12a6,0x0501df51a5df501d,0xdf410eb109c179f6,0xdf5a5df1a95dfd50,0x3df501dfa24df924,0x101cc2df7a5df6b8,0x03a5df501dfd50df,0x6df3010104ff95df,0x0d2a5df0baf3df3a,0xc95df096f612f010,0x83dfb24df6a5df04,0xf0c95df68a5df01c,0xdfd95df0a5df4a5d,0x046e3df0501df4c4,0xfbf3dfae4df225df,0xbad4df9b5df4ec0d,0x5df0bec0dfd83df0,0x14cf3df050eb04ab,0x225df04e83df0b14,0x4b94df8b5dfbb5df,0x1af6df70154eb101,0x141455e1df5073bf,0x3df15c5df7151414,0x3d4dfbb07d1bbb04,0xbdf6df1cbba12df8,0xa12dfbb1bb1011cb,0xdf1cbb1cdc5df27d,0xc41c7377d1cbb2d5,0xdf380f3dc4d4df3b,0xd5df31c4313100c5,0xcc5dff4f3ab3bab4,0xc0f71d5d4df70437,0x4716c5df70ef6df4,0xb3d5df7bbc5df747,0x0df7371c143df743,0x2df0d6d4df306b55,0xc5df7030637df361,0xd5df7c5df36b06b5,0xf73f4df36b612df0,0x5d5dfa95df32625d,0x5df474c736b612df,0xdf653b549fb5dfeb,0x0d5df651713df4d5,0x89f7d4df5660df51,0x325991df2c5df505,0x5df215df4d5df21c,0x5d5df31c5725df3d,0x492df1d5df317f1c,0xf454d70df4b01df4,0xf4b01df54040ff6d,0xb4b01df825df6d5d,0x3a1df01714727273,0x5df6040b54b60df4,0xf40ad5df43a1df3c,0xb50b502030b43a1d,0xf505d25df0bd5df0,0xed5df454e1df680d,0xfdb5df1e5dfcb5df,0xf6e5dfcd5df4680d,0x4f4dffd5df45d24d,0x5680dff25df2e5df,0xf4f2df5e5df0e5df,0xdfc94df3e5dfa74d,0x243df05f4e5dfdd5,0x6df00c0ea6df0c03,0x010c062628b5df36,0x00c2ce5df00c040c,0x6df6be4df23d1df2,0x1df9b5df18d6df6d,0xf64023d1df62643d,0xb5df4b5df420be5d,0x1df10647df547df5,0xb201219e5df0b40b,0xffa6df4b61df4140,0x977df577df85887d,0x4b61dfab5dfbb5df,0x048200c0bb61df48,0x04040400b050b6df,0xdf4040459f450b45,0x5335df0f5df456b5,0x0df3343dffe5df1b,0xf02a6f2052025296,0x3e24df2960df2b5d,0xdf2960df249f5df2,0x27f5f5df0c21c6f5,0x60df4592df23f5df,0x5df4040454540b49,0x5df7f5df4960df3b,0x20c20c3b4960df8f,0x8f4f5df1c420c20c,0xb402ba6df606df0e,0x0106b56df206df04,0xb606c04b402816df,0x0df14b04b03b4b44,0x31766df4b14b4104,0xf12b305df01466df,0x13b4b44b14b4916d,0x484df0c06dfa06df,0xf24b449f23af14b2,0xdf405df5c6df1c6d,0x2f24249f355df505,0x08b12449fa16df44,0x4df242f201b03df2,0x5df69d6df1d6df5e,0xdf2391df4b442f60,0xf242f635df121093,0xc6df2b813df104c9,0x6df0104144f10bb0,0x4f16dff24df12b3e,0xf4ec014b2e06df01,0x5df4705df0431c6d,0x04b16dfecc55dfd5,0xb48f2206df3b4ec4,0xdfb06df143b24b24,0x2c6df1ea1df10562,0x414100b1c37df313,0x14b14ea1df1193df,0x7df32f11df0143b2,0xf24c27df2420b2d3,0xf2f11df160dfd15d,0x16df2f11df20134d,0xafd06df25f1df201,0x02692df02906df14]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[Js,Jb,Ja,Jc,Jf,Jd,Je,Jv],[Js,Jb,Ja,Jc,Jf,Jd,Je,JW],[Js,Jb,Ja,Jc,Jf,Jd,Je,Jg],[Js,Jb,Ja,Jc,Jf,Jd,Jv],[Js,Jb,Ja,Jc,Jf,Jt,Je],[Js,Jb,Ja,Jc,Jj,Jd,Je],[Js,Ja,Jc,Jm,Jf,Jd,Je],[Js,Ja,Jc,Jf,Jd,Je,Jv],[Vp,Jb,Ja,Jc,Jf,Jd,Je],[VN,Jb,Ja,Jc,Jf,Jd,Je],[VN,Ja,Jc,Jf,Jd,Je],[X2,Jb,Ja,Jc,Jf,Jd,Je],[X2,Jb,Ja,Jc,Jf,Jd,Je,JW],[J5,Jb,Ja,Jc,Jf,Jd,Je],[J5,Jb,Ja,Jc,Jf,Jd,Je,Jg],[Jb,Qw,Ja,Jc,Jf,Jd,Je],[Jb,KA,Ja,Jc,Jf,Jd,Je],[Jb,QF,Ja,Jc,Jf,Jd,Je],[Jb,Qx,Ja,Jc,Jf,Jd,Je],[Jb,Vf,Ja,Jc,Jf,Jd,Je],[Jb,Vg,Ja,Jc,Jf,Jd,Je],[Jb,X5,Ja,Jc,Jf,Jd,Je],[Jb,Qi,Ja,Jc,Jf,Jd,Je],[Jb,QG,Jc,Jf,Jd,Je],[Jb,Jr,Jc,Jf,Jd,Je],[Jb,Jr,Jc,Jf,Jd,Je,Jv],[Jb,Ja,QH,Jc,Jf,Jd,Jo,Je],[Jb,Ja,Kc,Jc,Jf,JO,Jd,Je],[Jb,Ja,Kc,Jc,Jf,Jd,Jo,Je],[Jb,Ja,Kc,Jc,Jf,Jd,Je,Jv],[Jb,Ja,Kc,Jc,Jf,Jd,Je,Jg],[Jb,Ja,Kc,Jf,Jd,Je,JW],[Jb,Ja,Vj,Jc,Jf,Jd,Je,Jv],[Jb,Ja,QI,Jc,Jf,Jd,Je,Jg],[Jb,Ja,Jc,Vq,Jf,Jd,Je],[Jb,Ja,Jc,Qa,Jf,Jd,Je],[Jb,Ja,Jc,Qy,Jf,Jd,Je],[Jb,Ja,Jc,QJ,Jf,Jd,Je],[Jb,Ja,Jc,Ya,Jf,Jd,Je],[Jb,Ja,Jc,Kh,Jd,Je],[Jb,Ja,Jc,JB,Jf,Jd,Je],[Jb,Ja,Jc,JN,Jf,Jd,Je],[Jb,Ja,Jc,JD,Jf,Jd,Je],[Jb,Ja,Jc,QL,Jm,Jf,Jd,Je],[Jb,Ja,Jc,Ye,Jf,Jd,Je],[Jb,Ja,Jc,Vl,Jf,Jd,Je],[Jb,Ja,Jc,JG,Jm,Jf,Jd,Je],[Jb,Ja,Jc,JG,Jf,Jd,Je],[Jb,Ja,Jc,VU,Jf,Jd,Je],[Jb,Ja,Jc,J0,Jf,Jd,Je],[Jb,Ja,Jc,Jm,Jf,JO,Jd,Je],[Jb,Ja,Jc,Jm,Jf,Jd,Jo,Je],[Jb,Ja,Jc,Jm,Jf,Jd,Ji,Je],[Jb,Ja,Jc,Jm,Jf,Jd,Kd,Je],[Jb,Ja,Jc,Jm,Jf,Jd,Je,Jv],[Jb,Ja,Jc,Jm,Jf,Jd,Je,JW],[Jb,Ja,Jc,Jm,Jf,Jd,Je,Q4],[Jb,Ja,Jc,Jm,Jf,Jd,Je,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1396) (nx := stop_x_7) (decHints stop_P 1659 [0xf0173c6df10b97df,0x074140ca5df1f37d,0xdf0735df10293df1,0x43b204b2014ec006,0xfa5df202047df020,0xc6df301020202020,0x47dfb06df0104df4,0xf00b5df96f535df1,0xdf034dfc16df1b5d,0xdf0102535df01f83,0x03b0204bd06dff06,0x5df247dfa07df404,0x61df735dfba5dfda,0xdfcbf203b4106df4,0x6df4ec4043b20406,0xf40b705df3e4df5c,0x16df4ec965dfa65d,0x306df3b4ec026dfd,0xf143ba4f211b2df2,0x42b0df4562dfb06d,0x67df45987df6c6df,0xfeb4805df8b77df9,0xf126dfe16df42b0d,0x4b116df24b3b2b0d,0x6df424b24b27f2df,0xf4cf762dff06dfe0,0xe4df4e4df1524b42,0x105dfd16dfb16df6,0xf940df635df205df,0x24be16df391df442,0x3df391df24b2124b,0x010913df1716dffc,0x62dfc16df1391df2,0xf026df07a16df108,0xdfea5dfaa5df735d,0x1dfcb4df126df516,0xb4040b457c6df435,0x93df326df4351dfe,0x6df0b4351df40203,0xdf459c1df50b2022,0xdf5eb4eb0df40b07,0xdf4040526df459c1,0x6df459c1df505835,0xa1df05835df04042,0x540c07df45449f42,0x40626df42a1dfeb4,0x04b04b203b42a1df,0x202020a70df20202,0x45cc6df4451df020,0xfeb40b404ec4540b,0x0f26dfd26df4451d,0xdf58f203b4451df4,0x04dfdc6df3020726,0xf926df00de63df03,0x95df96f935df147d,0x34dfe26df0d50dfc,0x036dfa26df493df2,0xfc26dfc95df935df,0x0403b02826dfb26d,0xdf597df605441df5,0x75df10216df106d2,0xff07df605441df5f,0x0df05eb104108d2d,0x4df797df18c5df59,0xdf593df0b864df33,0x7d5df590df1018c3,0x64dfc64df0e6df15,0x10410b59c3df0b5d,0x01436df0b590dfeb,0x65dd1df434df50b1,0xdf316df108f897df,0x65dd1df434df5085,0x936df10154f6bc10,0xb36df65905df1010,0x34df19c5df09c041,0xdf05e35df693df05,0x9cc36df0d80df174,0x3df0634df1ac5df0,0xdf0500b374df0579,0xdf997df20e0dfd36,0x0e0df1893df0b964,0xf0bab360df2bc2ab,0xf10f36df20b5ac3d,0x246df0b0e0df8e4d,0x99f242146df0b201,0x12125a02df53c202,0xdf7025045df346df,0xc171507cd2df2117,0xfa97df299f8f3df3,0x16993df341dfa64d,0x27b99f185df416df,0xdf341df7ba60df20,0x17df602341df5bc3,0xf7b0201520dd2df2,0x2726446df341df99,0x6df056f1df517167,0x5145dfff5df4bfe4,0xfc4dfec4dfe50df0,0xf934df156dfbc5df,0x6df0a93dfc0fbd4d,0x16df006dfec2df25,0x746df285df245df5,0x0f0cc3dfc0f574df,0xf2df356df0556dfc,0x456dfd94dff46df9,0xb93df0a34df175cf,0x5285df245df106df,0xdb4df056df656df0,0x1df14132e3df0c0f,0xfdc3cb39e5dfab10,0xdf3101360df3101d,0x83f3ab101dfabf56,0x6f108bb1037e56df,0xf0bb14e6df010bb8,0x313166df01bb866d,0xb347df380f3dc3cb,0x594df15b27df1ab0,0x02f266df12c1ed13,0xf0101d7bf46df010,0x07bed09c4df7157d,0x036b0f64dffb6df3,0x700d31726df345df,0xbed0bc4df7257df0,0xf05050501166df06,0x406df7b01414ac4d,0xf7b01d7b056df090,0x307b1d1df707a60d,0xf036b0b64dfbc6df,0xd3d95df826df445d,0xf6b257df070d1df0,0xd1df3b66df07070d,0x244d414d70df06b0,0x10c93df5d1df4d45,0x70df385df616df12,0x0720d66df5d1df4d,0x7f17df205d1df201,0x90df05204d0203df,0xdf24554dfec5df2a,0x93df0b0e4df740e6,0xf0ba90df545df02d,0xb0b20fbe77dff66d,0x42c464b60df0520f,0x6e93dfbd1df2c452,0xfbd1df4b60df6262,0x23206ff77df3676d,0x0254f3bc22cbd1df,0x584df20302376df3,0x34df1303636bd1df,0x5dff93df8e4df04b,0x94df876df08c0574,0x0a3df9e4df04205e,0x0b654df5976df08c,0xfc2dfb76dfae5df5,0xdc76df506df5f4df,0xd76dfa76df845dff,0xdf2f50df743df37f,0x4df854df187dffc5,0xdf0ba6f252bc25ed,0xbf50dfa45df021a3,0x6dfcb487df986df0,0xa86df0bfa4df2056,0xf20686df586df0b5,0x1469f886df0b174d,0x2a3df84feb140194,0x86df969f14141414,0x9496df84f3c19bdb,0xf096dfb74dfd86df,0x6df84f0a4df1296d,0x7dfe86df0184f559,0x84f40ef3df16f122,0xdf47f396df196df1,0xfd4df687df2bd843,0xdfa1fa70df252025,0xdf6f4dfa96df23a3,0xa1f7f3df3c2bdb96,0x2df9787df29e96df,0xb4df292666df92ef,0x6dfa1f5f96dfa1f0,0xdf703df327df20f7,0x290269fb86df0803,0xdfc96df896dfa1f4,0x0c6ef0df943dfc62,0xb2525ef0df716df6,0x6df654f627a6df61,0xdf08a6df6860617d,0x16df10b50b5166a6,0x6df10b50b5785df8,0x41a0df0df3df10aa,0xa3df0b0c45240c42,0xf0b1a0df055df024,0xf0b200c887dffa6d,0xcf3df20da6dfca6d,0x15142f14b1040df0,0xdf1521040df885df,0xd6df10122b6dff34,0x41dfce3df6bd6df3,0x13df6a6df0d3df19,0x40df61f3dfab6dfa,0x4b01514f34df14b0,0x1be5df5a3df941df,0xf255df8b6df0d2df,0x4b49f1b6df4b040d,0xdf4bcb6df941df41,0x6df6b6dfc74df4b6,0xf01941df1a4df19b,0xdfa27dfbb6df5b6d,0xe3dfae3df98f1457,0x941df3c1f3df10bb,0x5f93f7b6df3b6df1,0xf916df1659d1df51,0xdf60659d1df5985d,0x1040df10a03dfb27,0x9f1fb6df653c1010,0xd1df4b45244b4244,0xf4df2c6df26a3df7,0xf449f355df3c6df7,0x4b987df6c6df7d1d,0xf24b2766df4b24b2,0x205a6df7d1df1b4d,0xdf026fc03dfc27df,0xf3c24b02040df1b6,0xaf4c6df0c6df7d1d,0xf1bb1731dfa43df5,0x0152cd6df11b731d,0x0223df927df10181,0x603b6df1c13df601,0x41df1631241df161,0x1515dd6df1331df2,0x60b1dc10b294df12,0x3c102abbc25e13df,0xf7f5df2a1d02df51,0x5660dfaa85dfa15d,0xdf320b250b2a87df,0x6df0142bc20b2f13,0xdfa1a3fad6df524b,0x846dfa1a15df2792,0x680f294df464df25,0xc10a8f8a6df2d3df,0x92df2d6df154f523,0xdf940df171001dfd,0xdf001df156df1001,0xf121515ed6df18f0,0x08b6df161d100c4d,0x13c13c0df17b0251,0xf626dfb85df2a165,0x205021b87dfa995d,0xf209b6df6b6dffbf,0xf2623c0df2040149,0xdfa995df12a5e53d,0xd3df600c4df25756,0xc23c0df20ab6df13,0xf1163dfec6df6523,0xfa54df30d5df850d,0x6c16df17a3dfa31d,0xe26df2d85dfc85df,0x5df6a5df121d26df,0x54df550df850df5a,0xad6dfa31dffd6dfa,0xdfa31df2525d74df,0xf01557df3100d1d3,0xdf8c6df3f3df7b6d,0x3df29d029c6dfac6,0xe3dfa31df9f3dfaf,102110807]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[Jb,Ja,Jc,Jm,Jj,Jd,Je],[Jb,Ja,Jc,Jf,JO,Je,Jg],[Jb,Ja,Jc,Jf,Jd,Xt,Je],[Jb,Ja,Jc,Jf,Jd,0xffff0000fffff0f0,Je],[Jb,Ja,Jc,Jf,Jd,JI,Je],[Jb,Ja,Jc,Jf,Jd,Xu,Je],[Jb,Ja,Jc,Jf,Jd,J6,Je],[Jb,Ja,Jc,Jf,Jd,Vn,Je],[Jb,Ja,Jc,Jf,Jd,K5,Je],[Jb,Ja,Jc,Jf,Jd,JV,Je],[Jb,Ja,Jc,Jf,Jd,QN,Je],[Jb,Ja,Jc,Jf,Jd,JR,Jo,Je],[Jb,Ja,Jc,Jf,Jd,JR,Je],[Jb,Ja,Jc,Jf,Jd,Ku,Je],[Jb,Ja,Jc,Jf,Jd,Jt,Je],[Jb,Ja,Jc,Jf,Jd,Jo,Ji,Je],[Jb,Ja,Jc,Jf,Jd,Jo,Kd,Je],[Jb,Ja,Jc,Jf,Jd,Jo,Je,Jv],[Jb,Ja,Jc,Jf,Jd,Jo,Je,JW],[Jb,Ja,Jc,Jf,Jd,Jo,Je,Jg],[Jb,Ja,Jc,Jf,Jd,Jo,Je,Q5],[Jb,Ja,Jc,Jf,Jd,JE,Ji,Je],[Jb,Ja,Jc,Jf,Jd,JE,Je],[Jb,Ja,Jc,Jf,Jd,Kk,Je],[Jb,Ja,Jc,Jf,Jd,JS,Je],[Jb,Ja,Jc,Jf,Jd,Ji,Kd,Je],[Jb,Ja,Jc,Jf,Jd,Ji,Je,Jv],[Jb,Ja,Jc,Jf,Jd,Ji,Je,JW],[Jb,Ja,Jc,Jf,Jd,Ji,Je,Jg],[Jb,Ja,Jc,Jf,Jd,Ji,Je,Vz],[Jb,Ja,Jc,Jf,Jd,Kd,Je],[Jb,Ja,Jc,Jf,Jd,Je,V0],[Jb,Ja,Jc,Jf,Jd,Je,0xffffffff0000f0f0],[Jb,Ja,Jc,Jf,Jd,Je,Ko],[Jb,Ja,Jc,Jf,Jd,Je,Qn],[Jb,Ja,Jc,Jf,Jd,Je,JaA],[Jb,Ja,Jc,Jf,Jd,Je,Q2],[Jb,Ja,Jc,Jf,Jd,Je,0xffffffffa0a0a0a0],[Jb,Ja,Jc,Jf,Jd,Je,Km],[Jb,Ja,Jc,Jf,Jd,Je,JaB],[Jb,Ja,Jc,Jf,Jd,Je,Q4],[Jb,Ja,Jc,Jf,Jd,Je,Q5],[Jb,Ja,Jc,Jf,Jd,Je,Vz],[Jb,Ja,Jc,Jf,Jd,Km],[Jb,Ja,Jc,Jf,Jd,Jv,Jg],[Jb,Ja,Jc,Jf,Jt,Je],[Jb,Ja,Jc,Jf,Jo,Je,Jg],[Jb,Ja,Jc,Jf,JS,Je],[Jb,Ja,Jc,Jf,Ji,Je,Jg],[Jb,Ja,Jc,Jj,JO,Jd,Je],[Jb,Ja,Jc,Jj,Jd,Jo,Je],[Jb,Ja,Jc,Jj,Jd,Ji,Je],[Jb,Ja,Jc,Jj,Jd,Je,Jv],[Jb,Ja,Jc,Jj,Jd,Je,JW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1396) (nx := stop_x_7) (decHints stop_P 1536 [0x5dfcd5df545b97df,0x6df8f4dfdd6df26e,0x85df455dfed6dfe1,0xdfb87dfa87df545f,0x077df287a6df5841,0xdf2b6df8b8fb13df,0xff0fd1f677df2cb6,0xffd6dfcd6df56f3d,0xdf0044df1706cf25,0x7df555dfb37df8a3,0x3ccf166dff47df06,0xf040b049a3df0341,0x05f17df167df655d,0x59f0504f07df0505,0xa3dfb41df3fc6df4,0xdf41b40b341b434a,0xb41df59f755dfce6,0xe74dfe27df3267df,0x6df3360df3abbc30,0xd3dfb41df4a4dfde,0xf27df31b4b41df54,0x6df7e6df3272df1b,0x1df516f3082df08e,0x4017df145bf1052f,0x10b50df705905df1,0xdf5c43dffe6df08c,0xdf344df0d6df3b50,0x0037df30ba3dfb31,0x17df34ee5df9f4df,0x06dfb05dfa05df42,0x31dfb50df855df07,0x74df137df3367dfb,0xb31df7070df36b0f,0x0aa2df8c3055d3df,0xf53057053df1e6df,0x237df65302dfd54d,0x2a6f242bc20af4df,0x72df6337df365626,0x2df206022f6df633,0xdb1df1414260dfcd,0xf1464eb1406ca3df,0xf6467dfdb1df260d,0x7df5f6df5dbf4f6d,0x1df10584df1d7f12,0xf6df09c1079f60db,0xf444df6379f4f8f6,0xf437df6da3df971d,0x6dfd50df6430bf4d,0x567df971df79f080,0x7df35084df537df3,0xf5a4df0684df3532,0x2e6df095f9c3971d,0x1df30260df6153df,0x341c43457e1df5e9,0x955dfef6df41c40b,0x472df1c637df31c5,0x82df0cf6dfbf6df3,0xdf44f10144f3bf31,0xf1e07df3a91df667,0x1a91df3e84dfe56d,0x0b10c37df13ad3df,0x7df10837df13f7f1,0xdf1cc5df44fd3f50,0xf10ea3dfa91df544,0x5df307df100b14f7,0x0767dfa91df44fb5,0x07df51bf2df107df,0x84df13b2df827df2,0xa91df1b2f0266df7,0xdf0737dfec007df0,0x937df407df041572,0xdf9cd3f17cf572df,0x0b644df1dc5df690,0x095dff16df1fa3df,0x56df867df0b690df,0xdf884df5927df15c,0x0b56d3df0b101984,0x4ec9c1044f1b37df,0x340b3dfc9f31d6df,0x0b34cf4df04c37df,0x5dfd55dfa07df040,0x6df3967dfc9fecc5,0x5184df14fd37dfb5,0xdf0a84df35c27df3,0xf04057d3dfc9f6a4,0xcf672df147df3e6d,0xdf39c3044f007df8,0xdf34021b3df0be54,0xc87df8b15df318f5,0x0b5b530b394df353,0x30107dfab43bc353,0x946df3b15df65b01,0x80f494dff56df3bc,0x13df6dc10bcd3df1,0x60f92dfd07df151e,0x70a67dfbc256df01,0x1d1eb4df03f84df1,0x60b747df04dc00b0,0x9c100b1307df0acf,0x67df0104022b3df0,0x3df0721df032525b,0x907df807df0205bd,0x0460b33b3df2bf01,0x0d307a5df31f26df,0x3407df030b3dc00b,0xdf07a5df609c30ec,0x00bdd3df103bc956,0x9c1507df0acf63dc,0xdff54df1d5df86f0,0xdfe17df24b3dfe21,0xf24a2df13f5dfc05,0x87dfe21dfc67df86,0xe21df20250bb0bbd,0xf3bb57f0b847df50,0xf02057fb47dfa47d,0xf1bb86f75f12717d,0x105b3dfe21df744d,0x05df14727df146bf,0x21df86f40f906dfd,0xfbb0bb86f0d67dfe,0xf1517df0100b317d,0xdf5417df0e21df32,0xf617df0bb6af0947,0x109f6afd47dfc47d,0x2d5df2b90df8c75f,0xf2426b3df0b064df,0x55df0e05df24927d,0x7dfe67df0bb90dfe,0x2b4df20866dfbbe8,0x086f317dff47df0b,0xdf3ce5df05ed58c2,0xdfdf4df04d2df347,0xf05df4b27df341f5,0xf55df0a06df015df,0xf7af257df4e6df05,0x2a8c3086f417df9c,0xa46df3c15df9f5df,0x0b394df26f87df25,0x214a72dff13df352,0x0c17dfd17df892df,0x64df3d5df020a2df,0x60df0214147b3df2,0xdf0f67df5356df01,0x1c4df02050507097,0x917df357df07500b,0xdf52fa2df02a17df,0x02bcf00b05250197,0x4df38c200b2517df,0x34f5df038b3df036,0x5df32065df0315df,0x4df35307297df0f9,0x617df030b7500b6c,0xf3397dfa208c3053,0xf0bcf37500b06c4d,0x4d5df2bc08c2717d,0x6f69b3df80f464df,0xdfb46dfbc1c15dfa,0x60df3077df80fc46,0x3df80f2321494df3,0x7df31a8f54f315fd,0x27df527df135f655,0xdf01a2df10427df6,0x3df07464055f2e92,0xdf0eb0404447dfab,0x0405055b4df05177,0xf074d6df405495df,0x6df0eb050504bb3d,0x058a4df277df05d4,0xd6df30500b0a60df,0x65dfcb3df0944df5,0x4df377df595df042,0x020500b070df059a,0x05a70df04365df05,0x5dfdb3df0a44df17,0x5477df0d50df0446,0xeb040405056b4df0,0xeb3df0b76d6df405,0xeb04565df04547df,0xaa4df366df577df0,0x5050b50eb7b4df05,0x205695df04665df0,0x56df0a70dffb3df0,0x0b0a60df677df058,0x4df13263df00b050,0xdf0d50df0c3df0d4,0xc4df05777df05a56,0xf041c3df020500b8,0xb0070df877df9a5d,0xf8d6df4fc0df0500,0x647df2c3df0bcd4d,0xdf0bfc0df565df04,0x0b8b4df0966df977,0xdf0f44df6700e3df,0xdf04096f747df3c3,0x00b357dfa77df456,0xc9fdd4df9d6df4ec,0xcf4dfc37df44c3df,0xfa65df247dff37df,0xdfb77dfc9fec965d,0x4df2b2dfe37dfd56,0xfa0f047df466dfb8,0xdf737df8d3dfca4d,0x0dfeb2df672df147,0xdfa01df154df13c6,0xfb65df747df105c3,0x5df140036df4a26d,0x77dfa01dfc60df8a,0xf310094df557df3c,0xf18e3dfed3dfa01d,0x312f77f937df837d,0xf140ec147dfc37df,0x7df2f5df5ed50b12,0x06df115df6a2df05,0xdfc65df94f157dfc,0xba2df7af257df947,0xad6df5d5df3250df,0xf881df664df254df,0xf557df35f5df6c3d,0xf0d06df515df415d,0x26dfe65df39f357d,0x881df250df0a5dfb,0x6df570497dfd77df,0xf881df7c4df350b6,0xdfb47dfa47df9e3d,0xf3992df0d47dfc47,0x0b97f350257df597,0x54dfcd6dfbb6c0df,0xdf84867dfdd5df83,0x0b6c0df375df0e06,0xbb8585e87dfe67df,0xf067df86d8da4df0,0x5dfdc3dd6df40a0d,0x75dfa67df48484fd,0xfc87df380f0a0df5,0x194df35077df3568,0x57dfdcea4dfb67df,0xf8c77df384b57dfa,0xf767df667df3c72d,0xdf5c7fc3fbaf777d,0x8320e5df764dfa87,0xf715df24077df242,0x97df585675dff67d,0xdf8d77df383b4df1,0xdfd67dfc67df3d72,0xdfa7fdafa92df877,0xe5df1d7ed6df4e90,0xdf126df40a67df42,0xfeb775df295df775,0xdf656dfe90df295d,0x97dff67df7c0f556,0x5677df0570003df0,0x7dfd57df1dfb4df7,0xf08453dfa77df0c5,0x7df54b53df08777d,0x020b67df23e5dfb8,0xf24677df042875df,0xf4b4df197df5895d,0xdf08877df0804b4d,20579]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[Jb,Ja,Jc,Jj,Jd,Je,Jg],[Jb,Ja,JB,Jf,Jd,Je],[Jb,Ja,Jj,Jd,Ji,Je],[Qw,Ja,Jc,Jf,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1396) (nx := stop_x_7) (decHints stop_P 102 [0xfd6df3c70dfb97df,0xdf304e5df0d454df,0xdff06dfef4df0c77,0x6dfa75df975dfa77,0xf4a5df4777df04c2,0xf3501dfc70df3a5d,0x8f497df297dfd77d,0x35877df057284df7,0x57dff57df0d5c4df,0x76f6d76f0067df8e,0x287dffc5dff50df8,0xc3df0b815df854df,0x50dfc75df0016df7,0xdf0087df587df0bf,0xf380df0b387df274,0xb5fc87df85e5df89,0xf5a2dff87df6f5df,0x6f097df116df915d,0x8589f380dfe75dfb,0x3dfb3f497df297df,0x92df397dfd87df65,0xdf05441df5ea2dfc,0x5df216df9d2df697,1527]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 380 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[Ka,Jb,Ja,Jc,Jf,Jd,Je],[Qd,Jb,Ja,Jc,Jf,Jd,Je],[Jp,Jb,Ja,Jc,Jf,Jd,Je],[Jx,Jb,Ja,Jc,Jf,Jd,Je],[Jy,Jb,Ja,Jc,Jf,Jd,Je],[Jq,Jb,Ja,Jc,Jf,Jd,Je],[Jl,Jb,Ja,Jc,Jd,Je],[Jk,Jb,Ja,Jc,Jf,Jd,Je],[Ju,Jb,Ja,Jc,Jf,Jd,Je],[JA,Jb,Ja,Jc,Jf,Jd,Je],[Kt,Jb,Ja,Jc,Jf,Jd,Je],[JQ,Jb,Ja,Jc,Jf,Jd,Je],[Jh,Jb,Ja,Jc,Jf,Jd,Je],[JX,Jb,Ja,Jc,Jf,Jd,Je],[JK,Jb,Ja,Jc,Jf,Jd,Je],[Js,Jb,Ja,Jc,Jf,Jd,Je],[Jb,Ja,VQ,Jc,Jf,Jd,Je],[Jb,Ja,Kc,Jc,Jf,Jd,Je],[Jb,Ja,Jc,Jm,Jf,Jd,Je],[Jb,Ja,Jc,Jf,JO,Jd,Je],[Jb,Ja,Jc,Jf,Jd,Jo,Je],[Jb,Ja,Jc,Jf,Jd,Ji,Je],[Jb,Ja,Jc,Jf,Jd,Je,Jv],[Jb,Ja,Jc,Jf,Jd,Je,JW],[Jb,Ja,Jc,Jf,Jd,Je,Jg],[Jb,Ja,Jc,Jj,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 380) (nx := stop_x_8) (decHints stop_P 1007 [0x0df350dffd43a3df,0x30f0153dfb6f50e7,0x3df00b08d1df594f,0xfe50dfa0f00b9db6,0x8d1dfd9fe0f4e70d,0xfa0f0fd40a4f492f,0x1dfe70dfd0fb1fc1,0xf40f90fb2f050f8d,0x3df2a3dfe33df5a2,0x0f5cf5920df3cf83,0xf50bc63df5112df6,0xff2f05112df5270d,0xf0b0d2f5c6fe2fc2,0x0ba80df733dff33d,0xa80dfa50df0b58cf,0x0f0b01fe9f23ff1f,0xa80dfe1f011f31ff,0xb13f021f33fd6f0b,0x762df54920dfd1f0,0x1df5562df41f49cf,0xaf4f40dfa3f37fed,0x83f9d883dfc62df1,0x5f862df4920df24f,0x3f37f0bf4fed1df0,0x920df3af15f427fa,0x2af47f0b25fed1df,0xd1df17fc2f93f4af,0x43df5f52df5af0be,0xf5cf1df60f423df0,0xfe63df983df5b40d,0xf6af0b5cf1df572d,0x672df90f7af57f2a,0xdfa72df0b50b35f5,0xf243df01af07f472,0x60df323df73f852d,0x1f53f76f05372df0,0xa50dfc3f0fc1df55,0x67faaf9af060df0b,0x2f0b3ffc1df182df,0xdfbaf582dff52df0,0xfc1df060df8af382,0x82df472df77f045f,0x1f0bc3f00b082df6,0x653df60f390dfebd,0x092df792df5390df,0x87ff4f992df592df,0x492df92fdaf692df,0x192dfa92df5390df,0xf892df292dfc92df,0xf760dfb3ff0fd92d,0x91df950dfd3f2b2d,0xf0b484f60ff82dfc,0x0b2df41f4d63dffa,0x0fa83df85feaf40b,0x760df853df1b2df3,0xdfba2dfd3f2b2df5,0x7f5b2df4092dfc91,0xdfa7f8b2dffa2df9,0x2dfc91df760dfea2,0x572df95f6b2df5bb,0xc91dfaa2dfb7f75f,0x67fe9fab2df3b2df,0xc0dfc13df343df0b,0xfb83df0bb40df0b4,0x75f3bf54c0df453d,0xdfc7f02bf192df0b,0x1bf050b5a5f0b4c0,0xfc2dfeaf65f0bd7f,0x2df6a2df3a2df4cf,0xf08f150dfb13dfcc,0xb0bfac1df270dfc5,0x2df51ff6f19f6bf0,0xa2df5bf5150df50d,0xdf4bf292dfac1dfa,0xdfec2dfe7f17f4d2,0x150dfbc2dfa2f6d2,0xbfb5f59d2dfac1df,0xfac1dfd2fc5f08f1,0x5082df13f8d2dff7,0xf50e1df60f5950df,0x2dfe8fc83df50b29,0x5f18fabf50e1dfba,0x9bfd9f28fe5f8bf0,0x0b182df01ff5fe3f,0x53df0bf90dff40df,0xb60f0bfbf50a3df7,0xf143dfd83df0beb0,0xf97fbbfde2dff90d,0x0ee2df27f87f0b8b,0xf38f0bf90dfce2df,0x88f0b1f2dfe7f0f3,0x2dfc50dfe50df26f,0x2df953df003df51e,0xdfeb9f2df6a2df4a,0xf0bbe2dfeb60fa03,0x3f952df273df303d,0x50df14f06fbf2df7,0x03df78f58fc50df3,0xdfeb9bfea2dfa7fc,0xe2df3af22fdbf492,0xc1f26f88f14f06fc,0x3dfebc50dfd0fb1f,0xf672df16fef2dfb0,0x2dfc6f703df68fc7,0xf98f803df203dfbc,0x760df58af382dfe1,0xf60f0e2df5920df5,0x3df50b373df54e1d,0xe1df913df413dfe8,0x3dfde2df613df454,0xdfebfa13df558f71,0x920df0b9aff1f813,0xf0b5c53df0b3b0df,0xdf313df493dff83d,0xbabfa8f43b0df213,0xdfdbf04b8f592df0,0x0f13df223df0b3b0,0x350dfe70dffd44bf,0xeaf4063df923df54,0xdf0b4ad1df5ae2df,0x3df773df333dfc23,0x0b4f2df04f1af469,0x350dfeb14f06fcbf,0xfe5ffa2dfd8f46f4,0x2df56f4692dfad1d,0xd633df233df2cfee,0xd1df350df14f06ff,0x7fe23df1cf433dfa,0x2dfe2fc8f36f2bf5,0xf11f133dfb23dfec,0x50b12fb53df5582d,0x560f5ef2df01cf0b,0x50b5d5f093df0beb,0x5012dfeb2dfbcf50,0x6ff3f4af6cff13df,0xf60f68f40fc43df3,0xb893df183df5012d,0x7cf5150df57c2df0,0x682df21ff8fa43df,0x2b2df913df5950df,0xa8f792df841dfd3f,0x46fbbf862df263df,0xdf78fe0f563dfd8f,0x0df2b2df950dfc03,0x5963df841dfd3f76,0x41df5bfdcf3bfccf,0x0bacf3c60fe92df8,0xfc72df783df463df,0x53dfd53df55fd72d,0x4f03f193df763dfe,0x841df6a2df5a2dfb,0xdfaaf23fecf163df,0x3b2df163dfebf9a0,0xf673df892df0be3f,0xf203df0b23df272d,0x083dfa93df0b9a0d,0xdf0bf7f0a43df0b5,0x3dff40dffcf0b060,0xf18f5b2df263df61,0x7fb8f0b992df251d,0xfa4fa73df56fa3f3,0x93df251dff40df22,0x943df6af873df0bb,0xdff9f783df973df5,0xb73df6cf9c2df8c2,0x2df251df4d2dff2f,0x0df37f251df60ff9,0x93dfc73df0ba3f92,0x73df473df02f31f7,0x4fc4f293dfd73df5,0x3df5b40df73f0afd,0x1df95f6b2dfccfa1,0x7f873df0ba92df7c,0xdf283df623df0cf4,0xf2df48f41f43f783,0x6fb2f383dfe23df7,0xc93df7c1dfb40df1,0x83df50b50b51a3df,0x83df0b57c1dfb5f4,0x73df77f33f993df5,0x393df683dff73dfe,0x50df51f63fe4fe6f,0x8b2df563df713dfe,0x73df0daf151df28f,0x33df233df2cf15fa,0xfeb88f26f88fa0f6,0x43df843dfe50df26,0x83df0d93df151df7,0x9f6d2dfc43df7af3,0xdfcd2df5193df050,0x60f0a2df151dfbd2,0x93df00bbaf593df0,0xfa0fe70dfcaf00b2,0x6e1dfb7fdcf5270d,0x8f93fb73df0c92df,0xdfa33df66f703dfc,0xe03dff03df30f193,0x5e93df6e1df270df,0xc5f08f7cf50483df,0x6e1dfc5f150df08f,0x82df00b393df00b0,0xfecf813dfa50df5e,0x92df491dff5fab2d,0xf5af793dfc73df0d,0xdf593df133df1f2d,0xc33dfd33df98f803,0x13df113df9d293df,0xf93df491dfa50df0,0xa72df993df583df0,0x053df8d2dff8fd7f,0xdd2df7bf5393df05,0xf0b60f1a2df491df,0x0bc3f060dfc3f0fc,0xbb2df963df5c80df,0x3df223dfe13df60f,0x3df433df38f25fb9,0xbc80dfb03df50fd9,0xf35f1a3dfc93df5e,0xf60f9d2dfe93dfa5,0x045fd6ff93dfa93d]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 26 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Jb,Ja,Jc,Jf,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 26) (nx := stop_x_9) (decHints stop_P 31 [0x1fc2fe0f970dff0f,0xfa4fb1f2e1df40fc,0x9df2fb2f94f92fc6,0xd1f2e1df970dfb6f,0xf50fd0fa2fe2fa0f,0x90fb4fd2ffd30f03,3487]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 4921379170791520504
def wit : Circuit := ⟨[⟨.and, [1,5]⟩,⟨.not, [0]⟩,⟨.and, [7,6]⟩,⟨.and, [6,4]⟩,⟨.and, [0,1]⟩,⟨.or, [10,9]⟩,⟨.or, [11,2]⟩,⟨.or, [2,3]⟩,⟨.or, [4,5]⟩,⟨.and, [13,14]⟩,⟨.not, [15]⟩,⟨.or, [8,16]⟩,⟨.and, [17,12]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 20) (p2 := 54) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130075__k13

theorem PEqualNP.Outside.V_meta_130075__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4921379170791520504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4921379170791520504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130075__k13.upper, PEqualNP.Outside.V_meta_130075__k13.lower⟩
