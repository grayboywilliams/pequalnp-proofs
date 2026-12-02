import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130696__k13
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
def Ja : Nat := 0xffffffff00000000
def Jb : Nat := 0xf0f0f0f0f0f0f0f0
def Jc : Nat := 0xff00ff00ff00ff00
def Jd : Nat := 0xcccccccccccccccc
def Je : Nat := 0xaaaaaaaaaaaaaaaa
def Jf : Nat := 0xaa00aa00aa00aa00
def Jg : Nat := 0xffff0000ffff0000
def Jh : Nat := 0x3333333300000000
def Ji : Nat := 0xffffccccffffcccc
def Jj : Nat := 0xffffcccc00000000
def Jk : Nat := 0xcc00cc00cc00cc00
def Jl : Nat := 0xff00ff0000000000
def Jm : Nat := 0x55ff55ff00000000
def Jn : Nat := 0x50f050f050f050f0
def Jo : Nat := 0xf0f0f0f000000000
def Jp : Nat := 0x33ff33ff00000000
def Jq : Nat := 4042322160
def Jr : Nat := 0xa000a000f0f0f0f0
def Js : Nat := 0xcccccccc00000000
def Jt : Nat := 0x3333000033330000
def Ju : Nat := 0xcc00cc00ff00ff00
def Jv : Nat := 0xffff000000000000
def Jw : Nat := 0xf000f000f000f000
def Jx : Nat := 0xa000a000a000a000
def Jy : Nat := 0x0f0f0f0f00000000
def Jz : Nat := 0x55ff000055ff0000
def JA : Nat := 0xeecceecceecceecc
def JB : Nat := 0x55ff44cc55ff44cc
def JC : Nat := 0x0000ffff00000000
def JD : Nat := 0x3030303030303030
def JE : Nat := 0xa0a0a0a0a0a0a0a0
def JF : Nat := 0x2222222222222222
def JG : Nat := 0xfffffffff0f0f0f0
def JH : Nat := 0xf5fff5fff0f0f0f0
def JI : Nat := 0xffffeeccaa00aa00
def JJ : Nat := 0x0000333300000000
def JK : Nat := 0xffffffffaa00aa00
def JL : Nat := 0x00003030f0f0f0f0
def JM : Nat := 0xcfcfcfcf00000000
def JN : Nat := 0xaa00aa0000000000
def JO : Nat := 0xddffccccddffcccc
def JP : Nat := 0xffffaa00ffffaa00
def JQ : Nat := 0xffffcccccccccccc
def JR : Nat := 0xaaaaaaaa00000000
def JS : Nat := 0x5500550055005500
def JT : Nat := 0xfaf0faf0faf0faf0
def JU : Nat := 0xcf00cf00cf00cf00
def JV : Nat := 0x0000f0f00000f0f0
def JW : Nat := 0x0a0a0a0a0a0a0a0a
def JX : Nat := 0x55ff44cc00000000
def JY : Nat := 0x0fff0fff00000000
def JZ : Nat := 0x30303030f0f0f0f0
def J0 : Nat := 0x55ff55ff50f050f0
def J1 : Nat := 0xf000f00000000000
def J2 : Nat := 0xfcfcfcfcfcfcfcfc
def J3 : Nat := 0xff00ff00f000f000
def J4 : Nat := 0x3333333330303030
def J5 : Nat := 0xcecccecccecccecc
def J6 : Nat := 0x0a000a000a000a00
def J7 : Nat := 0x3333000000000000
def J8 : Nat := 0xf500f500f500f500
def J9 : Nat := 0xccccccccfcfcfcfc
def Ka : Nat := 0x3300330033003300
def Kb : Nat := 0x00f000f0f0f0f0f0
def Kc : Nat := 0xffffaa00aa00aa00
def Kd : Nat := 0xff00cc0000000000
def Ke : Nat := 0xce00ce00ce00ce00
def Kf : Nat := 0xddffcccc00000000
def Kg : Nat := 0x0000ff000000ff00
def Kh : Nat := 0x1133113300000000
def Ki : Nat := 0x30f030f000f000f0
def Kj : Nat := 0xaa00aa00a000a000
def Kk : Nat := 0xaa00bb33aa00aa00
def Kl : Nat := 0x5fff5fff00000000
def Km : Nat := 0xcececececececece
def Kn : Nat := 0xeecceecc00000000
def Ko : Nat := 0x0f000f000f000f00
def Kp : Nat := 0x33ff00cc00000000
def Kq : Nat := 0x8888888888888888
def Kr : Nat := 0xaf0faf0f00000000
def Ks : Nat := 0xfc00fc00fc00fc00
def Kt : Nat := 0xff000000ff000000
def Ku : Nat := 0x2200220022002200
def Kv : Nat := 0x22222222aaaaaaaa
def Kw : Nat := 0x3333333322002200
def Kx : Nat := 0xaa00ffff00000000
def Ky : Nat := 0xaa00ffffaa00aa00
def Kz : Nat := 0xcccccccceeeeeeee
def KA : Nat := 0xf0f0f0f050f050f0
def KB : Nat := 0xff00ff000f000f00
def KC : Nat := 2863311530
def KD : Nat := 0x0000aaaa0000aaaa
def KE : Nat := 0x0aaa0aaa0aaa0aaa
def KF : Nat := 0x3030303000000000
def KG : Nat := 0x30f030f000000000
def KH : Nat := 0x5fff5fff50f050f0
def KI : Nat := 0xcc00cc00ee00ee00
def KJ : Nat := 0xffffa0a0ffffa0a0
def KK : Nat := 0xffffcccc0f0f0c0c
def KL : Nat := 0x3300330000000000
def KM : Nat := 0xc0c0c0c0f0f0f0f0
def KN : Nat := 0xee00ee00aa00aa00
def KO : Nat := 0xf000f000ff00ff00
def KP : Nat := 0xffffffffcccccccc
def KQ : Nat := 0x00002222aaaaaaaa
def KR : Nat := 0x00003300ff00ff00
def KS : Nat := 0x000055ff00000000
def KT : Nat := 0x30ff30ff00000000
def KU : Nat := 0x50f050f0f0f0f0f0
def KV : Nat := 0x55ff000000000000
def KW : Nat := 0xaf0faf0faa00aa00
def KX : Nat := 0xcc00cc00cf00cf00
def KY : Nat := 0xcc00cc00fc00fc00
def KZ : Nat := 0xcc00cc00fcf0fcf0
def K0 : Nat := 0xcccccccceecceecc
def K1 : Nat := 0xff005500ff005500
def K2 : Nat := 0xff00ff0055005500
def K3 : Nat := 0xffffaa0000000000
def K4 : Nat := 0x0000a0a00000a0a0
def K5 : Nat := 0x00aa00aa00aa00aa
def K6 : Nat := 0x00aa00aaaaaaaaaa
def K7 : Nat := 0x2200333300000000
def K8 : Nat := 0x31ff31ff00000000
def K9 : Nat := 0x33ff33ff30f030f0
def Qa : Nat := 0x50f050f000000000
def Qb : Nat := 0xaa00aa00faf0faf0
def Qc : Nat := 0xaa00bb3300000000
def Qd : Nat := 0xc0c0c0c0c0c0c0c0
def Qe : Nat := 0xcf00cf0000000000
def Qf : Nat := 0xfaf0faf0aa00aa00
def Qg : Nat := 0xfcfcfcfcf0f0f0f0
def Qh : Nat := 0xff00fc00f000f000
def Qi : Nat := 0xff00ffaaff00ffaa
def Qj : Nat := 0xfffffcfcf0f0f0f0
def Qk : Nat := 2852170240
def Ql : Nat := 0x030f030f00000000
def Qm : Nat := 0x0c0c0c0c0c0c0c0c
def Qn : Nat := 0x1133000011330000
def Qo : Nat := 0x11ff11ff00000000
def Qp : Nat := 0x30f030f030f030f0
def Qq : Nat := 0x33ff000000000000
def Qr : Nat := 0x33ff33ff22002200
def Qs : Nat := 0x50505050f0f0f0f0
def Qt : Nat := 0x55ff44cc44cc44cc
def Qu : Nat := 0x55ff44ccffffcccc
def Qv : Nat := 0xaaaa0000aaaa0000
def Qw : Nat := 0xbb33bb33aa00aa00
def Qx : Nat := 0xcc00cc00c000c000
def Qy : Nat := 0xccccccccffccffcc
def Qz : Nat := 0xcf00cf00ff00ff00
def QA : Nat := 0xe000e000f0f0f0f0
def QB : Nat := 0xeeccffff00000000
def QC : Nat := 0xffffff00ffffff00
def QD : Nat := 4278255360
def QE : Nat := 0x00002200aa00aa00
def QF : Nat := 0x0000ffaa0000ffaa
def QG : Nat := 0x00ff000000ff0000
def QH : Nat := 0x2020202020202020
def QI : Nat := 0x2200220000000000
def QJ : Nat := 0xaa00a800a000a000
def QK : Nat := 0xaaaaaaaaa0a0a0a0
def QL : Nat := 0xddffcccccccccccc
def QN : Nat := 0xeccceccceccceccc
def QO : Nat := 0xf0f0f0f050505050
def QP : Nat := 0xf0f0f0f0a000a000
def QQ : Nat := 0xf0f0f0f0faf0faf0
def QR : Nat := 0xf5fff5ff00000000
def QS : Nat := 0xfcfcfcfc00000000
def QT : Nat := 0xff00ff00aa00aa00
def QU : Nat := 0xff00ff00cc00cc00
def QV : Nat := 0xffffceccffffcecc
def QW : Nat := 0x0000333300003030
def QX : Nat := 0x0a000a00faf0faf0
def QY : Nat := 0x2222222200000000
def QZ : Nat := 0x3333220022002200
def Q0 : Nat := 0x33ff000000ff0000
def Q1 : Nat := 0x55005500ff00ff00
def Q2 : Nat := 0x5fff4ccc5fff4ccc
def Q3 : Nat := 0x7700770077007700
def Q4 : Nat := 0x88888888aaaaaaaa
def Q5 : Nat := 0xa2a2a2a2a2a2a2a2
def Q6 : Nat := 0xaaaa888800000000
def Q7 : Nat := 0xbb33aa00aa00aa00
def Q8 : Nat := 0xccffccccccffcccc
def Q9 : Nat := 0xcfcfcfcfcccccccc
def Va : Nat := 0xddffddff00000000
def Vb : Nat := 0xf0f00000f0f00000
def Vc : Nat := 0xf5f5f5f500000000
def Vd : Nat := 0xfaf0faf000000000
def Ve : Nat := 0xfcccfcccfcccfccc
def Vf : Nat := 0xff00cf000f000f00
def Vg : Nat := 0xffaaffaaffaaffaa
def Vh : Nat := 0xfff0fff0f0f0f0f0
def Vi : Nat := 0xffffcc00cc00cc00
def Vj : Nat := 0xffffccccf0f0c0c0
def Vk : Nat := 0xffffccccffffeeee
def Vl : Nat := 0xffffccccfffffcfc
def Vm : Nat := 0xffffeecceecceecc
def Vn : Nat := 0x00f030f0f0f0f0f0
def Vo : Nat := 0x0a0a2a2aaaaaaaaa
def Vp : Nat := 0x0f000f0000000000
def Vq : Nat := 0x0f00ff000f00ff00
def Vr : Nat := 0x0f0f00000f0f0000
def Vs : Nat := 0x22cc22cc22cc22cc
def Vt : Nat := 0x3000300030003000
def Vu : Nat := 0x31333133f0f0f0f0
def Vv : Nat := 0x3333202033332020
def Vw : Nat := 0x33ff22cc22002200
def Vx : Nat := 0x5050505050505050
def Vy : Nat := 0x5050f0f05050f0f0
def Vz : Nat := 0x55ff54fc50f050f0
def VA : Nat := 0x5fff4ccc0f0f0c0c
def VB : Nat := 0x7070707070707070
def VC : Nat := 0xaaaa00aaaaaa00aa
def VD : Nat := 0xaaaa0a0aaaaa0a0a
def VE : Nat := 0xaaaaa8a8a0a0a0a0
def VF : Nat := 0xcccccccc0c0c0c0c
def VG : Nat := 0xccccffff00000000
def VH : Nat := 0xcfcccfcccfcccfcc
def VI : Nat := 0xdd00dd00ff00ff00
def VJ : Nat := 0xdd33dd3300000000
def VK : Nat := 0xecccecccfcfcfcfc
def VL : Nat := 0xee00ee00ff00ff00
def VM : Nat := 0xeecceecccccccccc
def VN : Nat := 0xf0f0c0c000000000
def VO : Nat := 0xf1fff1fff0f0f0f0
def VP : Nat := 0xf333f333f000f000
def VQ : Nat := 0xf3f3f3f3f0f0f0f0
def VR : Nat := 0xf5ffc4ccf5ffc4cc
def VS : Nat := 0xf8f8f8f8f8f8f8f8
def VT : Nat := 0xff30ff3030303030
def VU : Nat := 0xffccffcccccccccc
def VV : Nat := 0xffffcccc55554444
def VW : Nat := 0xffffccccaa008800
def VX : Nat := 0xffffccccffff0000
def VY : Nat := 0xffffcecc00000000
def VZ : Nat := 0xffffeccca000a000
def V0 : Nat := 0xffffeeccaf0fae0c
def V1 : Nat := 0xffffffff30303030
def V2 : Nat := 0xfffffffff000f000
def V3 : Nat := 4026593280
def V4 : Nat := 0x00003000f000f000
def V5 : Nat := 0x00aaffaa00aaffaa
def V6 : Nat := 0x00cc00cc0ccc0ccc
def V7 : Nat := 0x00f0f0f000f0f0f0
def V8 : Nat := 0x00fc00fcfcfcfcfc
def V9 : Nat := 0x0303030300000000
def Xa : Nat := 0x03ff03ff00000000
def Xb : Nat := 0x0a0a0a0aaaaaaaaa
def Xc : Nat := 0x0aff0aff00000000
def Xd : Nat := 0x0f000f00ff00ff00
def Xe : Nat := 0x1133113350f050f0
def Xf : Nat := 0x1fff1fff00000000
def Xg : Nat := 0x20002000f0f0f0f0
def Xh : Nat := 0x2222000022220000
def Xi : Nat := 0x2a2a2a2a2a2a2a2a
def Xj : Nat := 0x3322332233223322
def Xk : Nat := 0x3333000003030000
def Xl : Nat := 0x3333000030300000
def Xm : Nat := 0x3333220000000000
def Xn : Nat := 0x3333222233332222
def Xo : Nat := 0x3333303030303030
def Xp : Nat := 0x33ff00cc00ff00cc
def Xq : Nat := 0x33ff30fc30f030f0
def Xr : Nat := 0x54fc54fc54fc54fc
def Xs : Nat := 0x55ff44cc50f040c0
def Xt : Nat := 0x55ff55ff44cc44cc
def Xu : Nat := 0x5f005f000f000f00
def Xv : Nat := 0x5fff00000f0f0000
def Xw : Nat := 0x70f070f050f050f0
def Xx : Nat := 0x88008800aa00aa00
def Xy : Nat := 0x8a8a8a8a8a8a8a8a
def Xz : Nat := 0xa0a0a0a000000000
def XA : Nat := 0xaa00ff00aa00ff00
def XB : Nat := 0xaaaaaaaa00aa00aa
def XC : Nat := 0xaaaaaaaa0a0a0a0a
def XD : Nat := 0xba30ba30ba30ba30
def XE : Nat := 0xc000c000f000f000
def XF : Nat := 0xcc00cf00cf00cf00
def XG : Nat := 0xcc00fc30fcf0fcf0
def XH : Nat := 0xcc00ff33ff00ff00
def XI : Nat := 0xccccffffcccccccc
def XJ : Nat := 0xce00ce000f000f00
def XK : Nat := 0xcececece00000000
def XL : Nat := 0xcf00cf00cc00cc00
def XM : Nat := 0xddccddccddccddcc
def XN : Nat := 0xdf00df00df00df00
def XO : Nat := 0xdfffcccccfcfcccc
def XP : Nat := 0xe0c0e0c0f0f0f0f0
def XQ : Nat := 0xee00ee00cc00cc00
def XR : Nat := 0xee00ee00ee00ee00
def XS : Nat := 0xeeeeeeeecccccccc
def XT : Nat := 0xeeeeeeeeeeeeeeee
def XU : Nat := 0xf000f0f0f000f0f0
def XV : Nat := 0xf0f0f0f000f000f0
def XW : Nat := 0xf0f0f0f0c0c0c0c0
def XX : Nat := 0xf0fff0ff00000000
def XY : Nat := 0xf500f50000000000
def XZ : Nat := 0xf5ffe4cca000a000
def X0 : Nat := 0xfc00fc0000000000
def X1 : Nat := 0xfc00fc00cc00cc00
def X2 : Nat := 0xfc00fc00ff00ff00
def X3 : Nat := 0xfcfcfcfccccccccc
def X4 : Nat := 0xfdffeccca000a000
def X5 : Nat := 0xff00cc00cc00cc00
def X6 : Nat := 0xff33cc00cc00cc00
def X7 : Nat := 0xff33ff33cc00cc00
def X8 : Nat := 0xffff00aaffff00aa
def X9 : Nat := 0xffffa000fffff0f0
def Ya : Nat := 0xffffaaaaffffaaaa
def Yb : Nat := 0xffffcc00ffffff00
def Yc : Nat := 0xffffcccc00ff00cc
def Yd : Nat := 0xffffcccc55ff44cc
def Ye : Nat := 0xffffccccccffcccc
def Yf : Nat := 0xffffccccffffeecc
def Yg : Nat := 0xffffcecc0a000a00
def Yh : Nat := 0xfffffcccf000f000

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
def s0_d_2 : List (List Nat) := [[Je,Jd,Jb]]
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
def s1_d_2 : List (List Nat) := [[Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x87a287a287a287a2
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (43520,3,[1,2],true) := mkSlice (w := 9) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_3 : SliceProp true s2_R s2_T (52224,3,[0,2],true) := mkSlice (w := 10) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(3855,3,[3,0,1],false),(13107,3,[0,3,2],false),(43520,3,[1,2],true),(52224,3,[0,2],true)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_s_0,s2_s_1,s2_s_2,s2_s_3,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,5,7,8,9,10,15],[0,2,3,4,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,32,128,256,512,1024,32768]
def s2_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 4 4 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[1,0,2,3,4,5,6,7,8,9,10,11,12,13,14]]
def s2_d_3 : List (List Nat) := [[Q3,Kq,0x88aa88aa88aa88aa,Jb],[Q3,Je,Jb,VS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [20]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 2 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[JW,Je,Jd,Jb,J8],[Xi,Je,Jd,Jb,Jc],[0x3f003f003f003f00,Je,Jd,Jb],[VB,Kq,Je,Jb,Jc],[Q3,Kq,Je,Jb],[Q3,Je,Jd,Jb],[Kq,Je,Jb,VS,Jc],[Q5,Je,Jd,Jb,Jc],[Je,Jd,Jb,J8],[Je,Jd,Jb,VS,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 2) (nx := s2_x_3) (decHints s2_P 17 [0x2152020254020216,1]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 10 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[JW,Je,Jd,Jb,Jc],[Qm,Je,Jd,Jb,Jc],[Ko,Je,Jd,Jb,Jc],[JF,Je,Jb,Jc],[Kq,Je,Jd,Jb,Jc],[Kq,Je,Jb,Jc],[JE,Je,Jd,Jb,Jc],[Je,Qd,Jd,Jb,Jc],[Je,Jd,Jw,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 10) (nx := s2_x_4) (decHints s2_P 72 [0x0b12131b4120233b,0x1010301301030203,0xa202021902132b20,0x0251213120213817,0x0000313010260203]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 9 = s2_d_5.length := rfl
def s2_d_6 : List (List Nat) := [[Je,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 9) (nx := s2_x_5) (decHints s2_P 13 [0x61b500b4a170982b]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_x_6 := toC16 s2_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_6 : 1 = s2_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)

def s3_T : Nat := 0x87a2f7a287a2f7a2
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(4294901760,7,[0,1,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,5,7,8,9,10,12,13,14,15,17,21,23,24,25,26,31],[0,2,3,4,6,11,16,18,19,20,22,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,32,128,256,512,1024,4096,8192,16384,32768,131072,2097152,8388608,16777216,33554432,67108864,2147483648]
def s3_QM : List Nat := [1,4,8,16,64,2048,65536,262144,524288,1048576,4194304,134217728,268435456,536870912,1073741824]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1]]
def s3_d_7 : List (List Nat) := [[Je,Jd,Jb,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_7 : LevelN true s3_T 7 s3_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [1]) s3_cfg (LevelN_nil true s3_T 6) rfl rfl (by decide +kernel)
def s3_x_7 := toC16 s3_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_7 : 1 = s3_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 8 := lowSearch s3_B s3_l_7 (by decide +kernel)

def s4_T : Nat := 0x8387c0c48387c0c4
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (16711935,7,[1,0,2,4],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(16711935,7,[1,0,2,4],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,6,7,14,15,16,17,18,23,24,25,31],[0,1,3,4,5,8,9,10,11,12,13,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,64,128,16384,32768,65536,131072,262144,8388608,16777216,33554432,2147483648]
def s4_QM : List Nat := [1,2,8,16,32,256,512,1024,2048,4096,8192,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1]]
def s4_d_7 : List (List Nat) := [[Je,Jd,Jb,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_7 : LevelN true s4_T 7 s4_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [1]) s4_cfg (LevelN_nil true s4_T 6) rfl rfl (by decide +kernel)
def s4_x_7 := toC16 s4_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_7 : 1 = s4_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 8 := lowSearch s4_B s4_l_7 (by decide +kernel)

def s5_T : Nat := 0x1818181818181818
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16]
def s5_QM : List Nat := [1,2,4,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 (ofL [65]) (ofL [4095]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14,15]]
def s5_d_2 : List (List Nat) := [[JW,Vx,Jd],[Qm,JD,Je],[Xi,Jd,Jb],[0x3232323232323232,Je,Jb],[0x4c4c4c4c4c4c4c4c,Je,Jb],[0x5454545454545454,Jd,Jb],[Kq,XT,Jb],[0xa8a8a8a8a8a8a8a8,Jd,Jb],[Je,0xb0b0b0b0b0b0b0b0,Jd],[Je,0xc8c8c8c8c8c8c8c8,Jb],[Je,Jd,0xd0d0d0d0d0d0d0d0],[Je,Jd,0xf2f2f2f2f2f2f2f2],[Je,Jd,0xf4f4f4f4f4f4f4f4],[Je,0xecececececececec,Jb],[Jd,0xeaeaeaeaeaeaeaea,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 15 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[JW,Je,Jd,Jb],[Qm,Je,Jd,Jb],[JF,Je,Jd,Jb],[JD,Je,Jd,Jb],[0x4444444444444444,Je,Jd,Jb],[Vx,Je,Jd,Jb],[Kq,Je,Jd,Jb],[JE,Je,Jd,Jb],[Je,Qd,Jd,Jb],[Je,Jd,XT,Jb],[Je,Jd,Jb,0xfafafafafafafafa],[Je,Jd,Jb,J2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 15) (nx := s5_x_2) (decHints s5_P 19 [0x52b2081b1a0b104b,1732846395]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 12 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[Je,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 12) (nx := s5_x_3) (decHints s5_P 13 [0x0410b860a753921b]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 1 = s5_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 0x07a207a207a207a2
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (52428,5,[0,2,3],false) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(52428,5,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,32,128,256,512,1024]
def s6_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1]]
def s6_d_5 : List (List Nat) := [[Je,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [1]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 1 = s6_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 0x8ad88ad88ad88ad8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (13107,5,[0,3,2],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
def s7_Z : List SliceD := [(13107,5,[0,3,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,6,7,9,11,15],[0,1,2,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16,64,128,512,2048,32768]
def s7_QM : List Nat := [1,2,4,32,256,1024,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1]]
def s7_d_5 : List (List Nat) := [[Je,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [1]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 0xacacacacacacacac
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,128]
def s8_QM : List Nat := [1,2,16,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[Je,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_2 : 1 = s8_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 0x88aadf8a88aadf8a
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (858993459,6,[0,2,4,3],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (808464432,5,[0,4,3],false) := mkSlice (w := 4) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (13107,3,[3,0,2],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (61680,3,[1,3,0],false) := mkSlice (w := 4) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (50529027,3,[0,3,4],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_6 : SliceProp true s9_R s9_T (572662306,3,[3,2,4],true) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_7 : SliceProp true s9_R s9_T (4026593280,3,[4,0,1],true) := mkSlice (w := 12) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(858993459,6,[0,2,4,3],false),(4042322160,6,[0,1,3,4],false),(808464432,5,[0,4,3],false),(13107,3,[3,0,2],false),(61680,3,[1,3,0],false),(50529027,3,[0,3,4],false),(572662306,3,[3,2,4],true),(4026593280,3,[4,0,1],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,s9_s_1,s9_s_2,s9_s_3,s9_s_4,s9_s_5,s9_s_6,s9_s_7,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(4,[]),(2,[]),(7,[]),(5,[]),(3,[]),(0,[(3,2,3)]),(1,[(2,0,3),(3,4,2)]),(0,[(0,0,1),(1,4,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(2,1,2),(3,2,3)]),(1,[(2,2,3)]),(0,[(1,2,3)]),(0,[(2,0,3)]),(1,[(2,0,3)]),(0,[(2,1,2),(3,4,0)]),(0,[(2,0,2),(1,4,3)]),(0,[(2,0,2),(3,4,3)]),(1,[(0,0,2)]),(0,[(0,0,1),(2,0,3)]),(1,[(1,0,3)]),(1,[(1,0,3),(2,4,1)]),(1,[(3,0,2)]),(1,[(3,0,2),(1,4,1)]),(1,[(0,0,2),(1,4,3)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,7,8,9,10,11,12,14,15,17,19,21,23,27,31],[0,2,4,5,6,13,16,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,128,256,512,1024,2048,4096,16384,32768,131072,524288,2097152,8388608,134217728,2147483648]
def s9_QM : List Nat := [1,4,16,32,64,8192,65536,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 26 26 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,3,2,4,5,29,7,28,30,27,31,32,15,26,34],[38,41,6,9,10,35,36,37,39,40,42,50,8,11,14,16],[19,33,43,44,45,46,47,48,51,55,56,57,59,60,61,67],[69,77,79,82,85,12,21,49,53,54,63,64,65,66,68,73],[74,75,76,78,80,13,17,18,20,23,52,58,62,70,71,72],[81,83,84,86,95,22,24,25,87,88,89,90,91,92,93,94],[96,97,98,99,100,101,102,103,104,105,106,107,108,109]]
def s9_d_3 : List (List Nat) := [[JV,V5,Je,Jd],[0x3320202033202020,Je,Jc,Jg],[0x3333203033332030,Je,Jc,Jg],[Je,Jd,0xff00a0a0ff00a0a0,Jc],[Je,Jd,Qi,KJ],[Je,Q8,Jc,KJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 6 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[0x0000202000002020,JF,Je,Jc,Jg],[K4,Kg,Je,Jd,Jc],[K4,JF,Je,Jc,Jg],[K4,Je,Jd,Kt,Jc],[K4,Je,Jd,K1,Jg],[K4,Je,Jd,Qi,Jg],[KD,Je,Jd,Jc,KJ],[0x0000f0a00000f0a0,QF,Je,Jd,Jc],[JV,Kg,K5,Je,Jd],[JV,Kg,JF,Je,Jc],[JV,Kg,Jf,Je,Jd],[JV,QF,Je,Jd,Jc],[JV,JF,Je,Kt,Jc],[JV,Xj,Je,Jc,Jg],[JV,Xn,Je,Jc,Jg],[JV,JS,Je,Jd,Kt],[JV,Je,Jd,Kt,Vg],[JV,Je,Jd,K1,Jg],[JV,Je,Jd,Jc,X8],[JV,Je,Jd,Qi,Jg],[JV,Je,XM,Jc,Jg],[Kg,Vy,Je,Jd,Jc],[Kg,VD,Je,Jd,Jc],[0x0000ffa00000ffa0,JE,Je,Jd,Jc],[QF,Je,Jd,Jb,Kt],[V5,Je,Jd,Jb,Jg],[0x00f0a0f000f0a0f0,Je,Jd,K1,Jg],[V7,JF,Je,Jc,Jg],[QG,Je,Jd,Jc,KJ],[QH,Ku,Je,Jc,Jg],[QH,Xh,Je,Jc,Jg],[0x2200222222002222,Je,Jb,Jc,Jg],[0x2222020222220202,JF,Je,Jc,Jg],[JF,Vy,Je,Jc,Jg],[JF,VC,Jb,Jc,Jg],[JF,VD,Je,Jc,Jg],[JF,Je,0xd0d0f0f0d0d0f0f0,Jc,Jg],[JF,Je,XU,Jc,Jg],[JF,Je,Jb,K1,Jg],[JF,Je,Jb,0xff00dd00ff00dd00,Jg],[JF,Je,Jb,0xff00ff22ff00ff22,Jg],[JF,Je,Jb,Qi,Jg],[JF,Je,Jc,Jg,0xffff2020ffff2020],[JF,Je,Jc,Jg,KJ],[0x3320332033203320,JE,Je,Jc,Jg],[Vv,JE,Je,Jc,Jg],[Vv,Je,Jc,Jg],[Vv,Je,Jc,Jg,KJ],[JS,Je,Q8,Jb,Jg],[0x55ff550055ff5500,Je,Jd,Jb,Jg],[JE,VC,Jd,Jc,Jg],[JE,Je,Jd,K1,Jg],[JE,Je,Jd,Jc,0xffa00000ffa00000],[JE,Je,Jd,Qi,Jg],[JE,Je,Q8,Jc,Jg],[0xa0ffa0a0a0ffa0a0,Je,Jd,Jc,Jg],[Qv,Je,Jd,Jc,KJ],[Je,Jd,Jc,0xffa0a0a0ffa0a0a0,Jg],[Je,Jd,Jc,Jg,0xffffa0f0ffffa0f0],[Je,Jd,Jc,KJ,QC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 6) (nx := s9_x_3) (decHints s9_P 19 [0x60b0e3b997264c1b,0x000008a0b9343d0f]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 60 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[0x0000222200002222,JF,Je,Jb,Jc,Jg],[K4,KD,Je,Jd,Jc,Jg],[K4,Je,Jd,Jc,Jg],[0x0000aa000000aa00,Je,Jd,Jb,Jc,Jg],[KD,JV,Je,Jd,Jc,Jg],[KD,Kg,Je,Jd,Jb,Jc],[KD,JF,Je,Jb,Jc,Jg],[KD,JE,Je,Jd,Jc,Jg],[KD,Je,Jd,Jb,Kt,Jc],[KD,Je,Jd,Jb,K1,Jg],[KD,Je,Jd,Jb,Qi,Jg],[JV,Kg,Je,Jd,Jc],[JV,Kg,Je,Jd,Jc,Jg],[JV,K5,Je,Jd,Jc,Jg],[JV,JF,Je,Jc,Jg],[JV,JS,Je,Jd,Jc,Jg],[JV,Jf,Je,Jd,Jc,Jg],[JV,Je,Jd,Kt,Jc],[JV,Je,Jd,Jc,Vg,Jg],[JV,Je,Jd,Jc,Jg,Ya],[JV,Je,Jd,Jc,Jg,QC],[Kg,K5,Je,Jd,Jb,Jg],[Kg,JF,Je,Jb,Jc,Jg],[Kg,JE,Je,Jd,Jc,Jg],[Kg,Jf,Je,Jd,Jb,Jg],[Kg,Qv,Je,Jd,Jb,Jc],[QF,Je,Jd,Jb,Jc],[QF,Je,Jd,Jb,Jc,Jg],[0x0022002200220022,JF,Je,Jb,Jc,Jg],[K5,JF,Je,Jb,Jc,Jg],[K5,JE,Je,Jd,Jc,Jg],[0x00aaaaaa00aaaaaa,Je,Jd,Jb,Jc,Jg],[V7,Je,Jd,Jc,Jg],[QG,JF,Je,Jb,Jc,Jg],[QG,JS,Je,Jd,Jb,Jg],[QG,JE,Je,Jd,Jc,Jg],[QH,JF,Je,Jc,Jg],[Ku,JF,Je,Jb,Jc,Jg],[Xh,JF,Je,Jb,Jc,Jg],[JF,JE,Je,Jc,Jg],[JF,Jf,Je,Jb,Jc,Jg],[JF,Qv,Je,Jb,Jc,Jg],[JF,Je,Jb,Kt,Jc,Jg],[JF,Je,Jb,Jc,Jg,QC],[Xj,Je,Jb,Jc,Jg],[Xn,Je,Jb,Jc,Jg],[Vy,Je,Jd,Jc,Jg],[JS,Je,Jd,Jb,Kt,Jg],[0x5500ff005500ff00,Je,Jd,Jb,Jc,Jg],[0x5f005f005f005f00,JE,Je,Jd,Jc,Jg],[0x5f5f00005f5f0000,JE,Je,Jd,Jc,Jg],[JE,Jf,Je,Jd,Jc,Jg],[JE,Qv,Je,Jd,Jc,Jg],[JE,Je,Jd,Kt,Jc,Jg],[JE,Je,Jd,Jc,0xffa0ffa0ffa0ffa0,Jg],[JE,Je,Jd,Jc,Jg,KJ],[JE,Je,Jd,Jc,Jg,QC],[0xa0a0f0f0a0a0f0f0,Je,Jd,Jc,Jg],[0xa0f0a0f0a0f0a0f0,Je,Jd,Jc,Jg],[Jf,Je,Jd,Jb,Jg,QC],[0xaa00aaaaaa00aaaa,Je,Jd,Jb,Jc,Jg],[XA,Je,Jd,Jb,Jc,Jg],[XA,Je,Jd,Jb,Jg],[VC,Je,Jd,Jb,Jc,Jg],[VD,Je,Jd,Jc,Jg],[0xaaaaaa00aaaaaa00,Je,Jd,Jb,Jc,Jg],[Je,Jd,XU,Jc,Jg],[Je,Jd,0xf0a0f0a0f0a0f0a0,Jc,Jg],[Je,Jd,0xf0f0a0a0f0f0a0a0,Jc,Jg],[Je,Jd,Jb,Kt,Vg,Jg],[Je,Jd,Jb,K1,Jc,Jg],[Je,Jd,Jb,K1,Jg],[Je,Jd,Jb,0xff00aa00ff00aa00,Jc,Jg],[Je,Jd,Jb,Jc,0xffaa0000ffaa0000],[Je,Jd,Jb,Jc,Jg,X8],[Je,Jd,Jb,Jc,Jg,0xffff5500ffff5500],[Je,Jd,Jb,Jc,Jg,JP],[Je,Jd,Jb,Qi,Jg],[Je,Jd,Jb,0xff55ff00ff55ff00,Jg],[Je,Jd,Jc,Jg,KJ],[Je,Q8,Jb,Jc,Jg],[Je,XM,Jb,Jc,Jg],[Je,0xddddccccddddcccc,Jb,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 60) (nx := s9_x_4) (decHints s9_P 240 [0x1b110f20f33b581f,0xc9c147a6841c490b,0x6d7d2400f4d38a07,0x12ccca170b27961b,0xf3b4b8c14bbbab2c,0x6bac41ab5b33d801,0x42c6bfb5b51516bb,0xceb2c2bcb1fbdb31,0xbcbba70fab2d04bd,0x0f9b0ccb2400c26c,0xffd30d0dd514574d,0xf3ed90f451f50f60,0x38bec3cfc0ec3b30,0x205bdd1d85dfc11f,0xbc1d54c4eba1f0db,0xf21f661f8d4bd6b7,0x471f0109d31fcd80,0x470f2d50240d60f0,0x251fd4cc13d4c14c,0xf40cdcfb2b1c0420,0xcf0f7c0f76d00fc0,0xd4db0fc1f748c107,0x8d5d1c109c2b0f27,0x4ed9d41f40f1c31b,0x1f012550f290f0d5,68299]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 83 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[KD,Je,Jd,Jb,Jc,Jg],[JV,Je,Jd,Jc,Jg],[Kg,Je,Jd,Jb,Jc,Jg],[K5,Je,Jd,Jb,Jc,Jg],[QG,Je,Jd,Jb,Jc,Jg],[JF,Je,Jb,Jc,Jg],[JS,Je,Jd,Jb,Jc,Jg],[0x5555000055550000,Je,Jd,Jb,Jc,Jg],[JE,Je,Jd,Jc,Jg],[Jf,Je,Jd,Jb,Jc,Jg],[Qv,Je,Jd,Jb,Jc,Jg],[Je,Jd,Jb,Kt,Jc,Jg],[Je,Jd,Jb,Jc,Vg,Jg],[Je,Jd,Jb,Jc,Jg,Ya],[Je,Jd,Jb,Jc,Jg,QC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 83) (nx := s9_x_5) (decHints s9_P 277 [0x2f2bb682ba8b123f,0x6c1b8b062f52fabc,0x840b4b92b8b1012b,0xfbeb31414302f141,0xac7c1399c16bdb8c,0xb21ad7bf1f06cb5b,0xb0bdcbc0cadcdcc7,0x23c5c2121cb5bad7,0x23c202fcec3c192f,0x2353f2f581f0bcdb,0xf31252d23d1d522f,0x10f33b00fed0fd11,0x30feb31b4dec020f,0x40e0f303f01dcc5d,0x0f0201a2f09b071f,0x130313f02d40f6be,0x50e1fd1f1d2f261f,0xf8e2f51f60f90f43,0x6c80ffc06d10f370,0x105c9b23dcd8d7d3,0x0205c6d20f9b6b2f,0x1352b10c9dfb5c9b,0x50180f4d550f241f,0x0f91f0d017d30fdc,0x127b7c01f1314b54,0x8c2332f221f03020,0x301f0fdd082f191f,0x2fbd42f09cbd31f0,0x9d28d5da0f08b207,0x027b21ac2a0f012f]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_6 : 15 = s9_d_6.length := rfl
def s9_d_7 : List (List Nat) := [[Je,Jd,Jb,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 15) (nx := s9_x_6) (decHints s9_P 17 [0xbb1b65bab4b0b36b,0x00098ebcba6c3bdb]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_7 : 1 = s9_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 0x0780078007800780
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (52428,5,[0,2,3],false) := mkSlice (w := 2) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceD := [(52428,5,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[7,8,9,10],[0,1,2,3,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [128,256,512,1024]
def s10_QM : List Nat := [1,2,4,8,16,32,64,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 4095 4 12 4096 (ofL [68736258049]) (ofL [281474976710655]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1]]
def s10_d_5 : List (List Nat) := [[Je,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 1 = s10_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 0x838fc080838fc080
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1431655765,6,[1,3,2,4],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (3435973836,6,[2,0,4,3],false) := mkSlice (w := 2) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (1145324612,5,[2,3,4],false) := mkSlice (w := 2) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (1426085120,5,[1,2,4],false) := mkSlice (w := 8) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (13369548,3,[0,4,2],false) := mkSlice (w := 2) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (2852126720,3,[1,2],true) := mkSlice (w := 25) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(1431655765,6,[1,3,2,4],false),(3435973836,6,[2,0,4,3],false),(1145324612,5,[2,3,4],false),(1426085120,5,[1,2,4],false),(13369548,3,[0,4,2],false),(2852126720,3,[1,2],true)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,s11_s_1,s11_s_2,s11_s_3,s11_s_4,s11_s_5,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(2,[]),(1,[(3,0,2)]),(1,[(0,0,2)]),(4,[]),(3,[]),(0,[(3,2,3)]),(0,[(0,2,3),(3,4,1)]),(0,[(0,2,3)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[7,14,15,16,17,18,19,23,24,25,31],[0,1,2,3,4,5,6,8,9,10,11,12,13,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [128,16384,32768,65536,131072,262144,524288,8388608,16777216,33554432,2147483648]
def s11_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,2048,4096,8192,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 9 9 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,9,11,1,2,10,3,5,6,12,4,7,8]]
def s11_d_4 : List (List Nat) := [[Vq,Vr,Je,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 1 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[Vq,Je,Jd,Vb,Jb,Jg],[Vq,Je,Jd,Jb,Jg],[Vr,Je,Jd,Vb,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 1) (nx := s11_x_4) (decHints s11_P 8 [4564164981]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 3 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[Vr,Je,Jd,Jb,Jc,Jg],[Vx,Jd,Jb,Jc,Jg],[Je,Jd,Vb,Jb,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 3) (nx := s11_x_5) (decHints s11_P 25 [0x0303024084204809,147388236214]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 3 = s11_d_6.length := rfl
def s11_d_7 : List (List Nat) := [[Je,Jd,Jb,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 3) (nx := s11_x_6) (decHints s11_P 7 [16938297]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_7 : 1 = s11_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 8 := lowSearch s11_B s11_l_7 (by decide +kernel)

def s12_T : Nat := 0x00acffcc00acffcc
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,17,21),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (16711680,3,[0,1,2],false) := mkSlice (w := 16) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (168430090,3,[1,3,4],false) := mkSlice (w := 1) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (538976288,3,[3,4],false) := mkSlice (w := 5) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(16711680,3,[0,1,2],false),(168430090,3,[1,3,4],false),(538976288,3,[3,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_s_0,s12_s_1,s12_s_2,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,18,19,21,23],[0,1,4,5,16,17,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,8388608]
def s12_QM : List Nat := [1,2,16,32,65536,131072,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 3 3 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,0,2,3,4,5,6,7,8]]
def s12_d_5 : List (List Nat) := [[K5,Jd,Jb,Jc,Jg],[0x00f000f000f000f0,Je,Jd,Jc,Jg],[Qv,Jd,Jb,Jc,Jg],[Je,Jd,Vb,Jc,Jg],[Je,Jb,Jc,0xffccffccffccffcc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 19 [0x1020202010102013,16]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 5 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[Je,Jd,Jb,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 5) (nx := s12_x_5) (decHints s12_P 8 [105337624]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_6 : 1 = s12_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 0x88bbf0f088bbf0f0
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,18,19),(1,16,18),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (4042260480,3,[3,1,0],true) := mkSlice (w := 20) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(3422604288,3,[0,2,4],false),(4042260480,3,[3,1,0],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_s_0,s13_s_1,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[4,5,6,7,12,13,14,15,16,17,19,20,21,23,27,31],[0,1,2,3,8,9,10,11,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [16,32,64,128,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,134217728,2147483648]
def s13_QM : List Nat := [1,2,4,8,256,512,1024,2048,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 2 2 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2]]
def s13_d_5 : List (List Nat) := [[Je,Jd,Jb,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 5 [4114]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 1 = s13_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 0x3cec3cec3cec3cec
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (20560,3,[1,3],false) := mkSlice (w := 4) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (43520,3,[1,2],false) := mkSlice (w := 9) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceD := [(20560,3,[1,3],false),(43520,3,[1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_s_0,s14_s_1,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def s14_QM : List Nat := [1,2,16,256,512,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2]]
def s14_d_5 : List (List Nat) := [[Je,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 7 [1052690]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 1 = s14_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def stop_T : Nat := 0xce00df3350f050f0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,12,13),(1,32,34),(2,0,4),(3,5,13),(4,32,48),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,8,[5,1,3,2,0],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829382473034410,8,[1,5,3,4,2],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18374966859414961920,8,[5,1,4,2,0],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446462603027742720,8,[1,3,5,0,2],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446744069414584320,7,[2,4,0,1,3],true) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (187647121205930,7,[5,1,3,2],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148914691236517205,6,[3,1,2,4,5],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (11574427654092267680,6,[4,3,5,1],true) := mkSlice (w := 5) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (2459528347070365696,5,[3,5,2],false) := mkSlice (w := 17) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3674937296789962752,5,[0,5,2],false) := mkSlice (w := 24) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (730144440490,3,[2,5,1],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (37529424241186,3,[5,2,3],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (56075093029632,3,[5,2,0],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (75058848482372,3,[3,2,5],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4785147619639313,3,[2,5,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (9570295239278626,3,[2,5,4],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (361700864106168320,3,[4,1,3],true) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1224997790627664128,3,[2,5,4],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (2459565875921944576,3,[2,4,3],true) := mkSlice (w := 33) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3674993371027341312,3,[2,4,0],true) := mkSlice (w := 40) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4919056694140731392,3,[3,2,5],false) := mkSlice (w := 18) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (5787213825698693120,3,[4,1,3],true) := mkSlice (w := 36) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (6124895494649937920,3,[1,2,5],false) := mkSlice (w := 24) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (17293822573129236480,3,[0,5,1],true) := mkSlice (w := 28) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (141287244202112,3,[3,5],true) := mkSlice (w := 7) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (176609055211520,3,[1,3],true) := mkSlice (w := 37) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (9259400836029612032,3,[3,5],true) := mkSlice (w := 23) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,8,[5,1,3,2,0],false),(12297829382473034410,8,[1,5,3,4,2],false),(18374966859414961920,8,[5,1,4,2,0],false),(18446462603027742720,8,[1,3,5,0,2],false),(18446744069414584320,7,[2,4,0,1,3],true),(187647121205930,7,[5,1,3,2],false),(6148914691236517205,6,[3,1,2,4,5],false),(11574427654092267680,6,[4,3,5,1],true),(2459528347070365696,5,[3,5,2],false),(3674937296789962752,5,[0,5,2],false),(730144440490,3,[2,5,1],false),(37529424241186,3,[5,2,3],false),(56075093029632,3,[5,2,0],false),(75058848482372,3,[3,2,5],false),(4785147619639313,3,[2,5,4],false),(9570295239278626,3,[2,5,4],false),(361700864106168320,3,[4,1,3],true),(1224997790627664128,3,[2,5,4],false),(2459565875921944576,3,[2,4,3],true),(3674993371027341312,3,[2,4,0],true),(4919056694140731392,3,[3,2,5],false),(5787213825698693120,3,[4,1,3],true),(6124895494649937920,3,[1,2,5],false),(17293822573129236480,3,[0,5,1],true),(141287244202112,3,[3,5],true),(176609055211520,3,[1,3],true),(9259400836029612032,3,[3,5],true)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,stop_s_24,stop_s_25,stop_s_26,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(24,[]),(25,[]),(9,[]),(16,[]),(14,[]),(19,[]),(8,[]),(20,[]),(7,[]),(5,[]),(9,[(3,0,1)]),(6,[]),(9,[(0,1,2)]),(9,[(3,0,1),(3,3,2)]),(4,[]),(9,[(2,1,2)]),(4,[(0,2,4)]),(12,[]),(9,[(3,0,2)]),(5,[(2,0,1)]),(26,[]),(9,[(1,0,1)]),(5,[(0,0,2)]),(4,[(1,1,3)]),(21,[]),(23,[]),(2,[(2,0,1)]),(10,[]),(18,[]),(9,[(0,0,1)]),(4,[(0,0,4)]),(5,[(2,0,2),(3,4,3)]),(4,[(2,0,3)]),(9,[(3,1,2)]),(5,[(0,2,3)]),(5,[(2,0,2)]),(2,[]),(2,[(0,0,3)]),(3,[(3,0,2)]),(5,[(0,0,1)]),(3,[]),(5,[(3,2,3)]),(9,[(3,0,1),(1,3,2)]),(2,[(3,0,3)]),(2,[(2,0,3)]),(9,[(1,0,2)]),(17,[]),(3,[(0,2,4)]),(2,[(2,0,1),(0,5,2)]),(2,[(2,0,4),(3,5,3)]),(11,[]),(2,[(2,0,4)]),(8,[(0,1,2)]),(5,[(0,1,2),(3,4,0)]),(5,[(0,1,2)]),(13,[]),(2,[(0,0,2)]),(2,[(2,3,4)]),(3,[(3,2,4)]),(4,[(2,2,3)]),(2,[(2,0,1),(2,2,4)]),(2,[(2,0,1),(0,0,3)]),(2,[(0,0,4)]),(9,[(0,1,2),(1,3,0)]),(2,[(3,3,4)]),(15,[]),(2,[(3,0,4)]),(2,[(2,0,4),(1,5,3)]),(2,[(2,0,1),(2,5,4)]),(8,[(1,0,1)]),(2,[(1,0,3)]),(2,[(2,0,1),(0,5,3)]),(2,[(3,0,3),(1,5,1)]),(2,[(2,0,1),(2,0,4)]),(2,[(2,2,4)]),(2,[(2,3,4),(2,2,4)]),(2,[(2,0,1),(0,5,4)]),(2,[(2,0,1),(0,0,2)]),(2,[(2,0,1),(2,0,4),(3,6,3)]),(2,[(3,0,4),(1,5,1)]),(2,[(0,3,4)]),(2,[(1,0,3),(2,5,1)]),(2,[(1,3,4)]),(2,[(3,0,3),(3,3,4)]),(2,[(2,0,1),(2,2,4),(2,5,6)]),(5,[(2,1,2)]),(8,[(3,0,2)]),(2,[(2,0,1),(2,5,3)]),(2,[(2,2,4),(3,5,0)]),(2,[(3,0,4),(3,5,3)]),(2,[(1,0,3),(2,5,4)]),(2,[(2,0,1),(3,3,4)]),(22,[]),(2,[(3,3,4),(1,5,1)]),(5,[(0,0,1),(3,4,3)]),(8,[(3,0,1)]),(2,[(0,0,2),(1,5,4)]),(2,[(0,0,3),(0,0,2)]),(2,[(2,0,3),(2,0,1)]),(2,[(1,0,3),(0,5,4)]),(8,[(3,0,1),(3,3,2)]),(2,[(1,0,4)]),(9,[(1,1,2),(2,3,0)]),(2,[(2,3,4),(2,0,4)]),(2,[(2,0,1),(2,3,4)]),(2,[(2,2,4),(0,3,4)]),(9,[(0,0,2),(3,3,1)]),(2,[(1,0,4),(2,5,1)]),(2,[(3,0,3),(3,3,4),(1,6,1)]),(2,[(0,0,2),(1,5,4),(3,1,6)]),(0,[(0,0,1),(3,5,3),(3,6,0)]),(2,[(2,0,1),(0,5,2),(1,6,4)]),(1,[(1,0,3),(2,5,2),(3,6,1)]),(2,[(2,0,4),(0,0,2)]),(2,[(2,0,4),(0,5,2)]),(2,[(2,0,4),(0,0,2),(1,6,4)]),(2,[(3,0,3),(1,5,4)]),(2,[(0,0,2),(2,0,4),(3,6,3)]),(2,[(2,0,4),(3,5,3),(3,6,2)]),(2,[(3,0,4),(1,5,3)]),(2,[(1,0,4),(0,5,3)]),(2,[(0,0,4),(3,5,3)]),(2,[(2,2,4),(3,0,3)]),(2,[(2,2,4),(0,0,3)]),(2,[(2,2,4),(2,0,4)]),(2,[(2,2,4),(2,0,4),(3,6,3)]),(2,[(2,2,4),(1,0,4)]),(9,[(1,1,2)]),(2,[(2,3,4),(0,0,2)]),(2,[(2,3,4),(2,0,3)]),(2,[(2,3,4),(0,0,4)]),(2,[(2,3,4),(2,2,4),(0,0,3)]),(2,[(2,3,4),(2,2,4),(3,6,0)]),(2,[(2,0,3),(1,5,4)]),(2,[(2,3,4),(3,5,0)]),(2,[(1,3,4),(0,5,0)]),(2,[(0,0,3),(1,5,4)]),(2,[(0,0,3),(1,3,4),(3,5,6)]),(2,[(0,0,3),(1,3,4)]),(2,[(2,3,4),(0,0,3)]),(2,[(0,3,4),(1,0,3)]),(2,[(0,3,4),(1,0,3),(2,6,4)]),(2,[(0,3,4),(1,0,3),(3,5,6)]),(2,[(3,0,3),(2,2,4),(0,3,4)]),(2,[(0,0,3),(2,5,4)]),(9,[(0,0,2)]),(2,[(3,3,4),(3,5,0)]),(2,[(3,0,3),(0,3,4)]),(2,[(2,0,4),(0,3,4)]),(2,[(0,3,4),(3,5,0)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,7,12,14,20,21,22,23,28,30,32,33,36,37,40,41,42,43,44,46,47,57,58,59,62,63],[0,1,2,3,8,9,10,11,13,15,16,17,18,19,24,25,26,27,29,31,34,35,38,39,45,48,49,50,51,52,53,54,55,56,60,61])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,64,128,4096,16384,1048576,2097152,4194304,8388608,268435456,1073741824,4294967296,8589934592,68719476736,137438953472,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,70368744177664,140737488355328,144115188075855872,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,256,512,1024,2048,8192,32768,65536,131072,262144,524288,16777216,33554432,67108864,134217728,536870912,2147483648,17179869184,34359738368,274877906944,549755813888,35184372088832,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,1152921504606846976,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 150 150 68719476735 28 36 68719476736 (ofL [68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,3,5,4,7,6,8,20,11,10,9,12,15,16],[14,17,24,25,27,18,19,28,33,23,13,21,22,29,26,37],[92,35,31,127,32,34,55,39,38,48,41,65,30,46,36,52],[62,42,44,50,145,40,43,49,54,47,66,152,163,45,159,165],[166,167,171,56,151,155,160,161,168,169,299,51,150,156,158,162],[170,176,256,271,53,59,64,153,157,164,188,253,267,154,228,234],[251,268,274,80,172,184,187,191,192,195,222,224,225,243,246,265],[270,275,276,281,282,285,288,289,297,369,57,69,70,72,79,175],[178,183,190,196,215,221,226,229,245,269,273,278,286,359,58,173],[177,180,185,186,194,197,200,204,217,218,223,230,236,237,238,240],[242,244,249,250,254,255,277,279,283,284,287,290,291,292,301,356],[368,382,404,479,521,77,174,179,181,182,189,193,198,199,208,211],[213,216,219,227,232,235,241,257,261,263,266,293,294,298,315,345],[353,355,370,383,400,420,430,437,438,439,441,454,461,473,475,476],[478,529,68,202,207,209,210,212,220,247,248,252,258,259,264,272],[280,295,300,304,306,308,310,311,312,314,318,319,333,338,346,348],[350,360,372,373,378,381,384,394,397,399,421]]
def stop_d_3 : List (List Nat) := [[Xe,XJ,Jg,Ja],[K8,Jf,Jb,VY],[Jh,Jr,Kk,Jl],[0x33ff20cc20002000,Jf,Jb,Ja],[0x33ff22cc230f220c,Jf,Jb,Ja],[Jp,Jn,Kf,Jb],[Jp,Vz,Jb,Jj],[Jp,Jx,Kf,Jb],[Jp,Jr,Jf,Jj],[Jp,QJ,Jb,Jj],[Jp,Jf,QA,Jj],[Jp,Jf,VO,Jj],[Jp,Jf,JH,Jj],[JB,KH,Jk,Ja],[KH,Jf,Jk,Jj],[Jr,Kk,Ju,Ja],[Jf,VJ,QB,Jb],[Jk,Jb,XZ,Ja],[Jk,Jb,X4,Ja],[Jk,JH,JI,Ja],[Jd,JH,Jl,JI],[Ke,Jb,JI,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 22 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[Jq,JB,Jx,Jk,Ja],[Jq,Jx,Jk,JO,Ja],[Jq,Jf,Ke,Ji,Ja],[Jq,Jf,Ke,QV,Ja],[QE,Kp,Jf,Jb,Ja],[QE,Jp,Jf,Jb,Jj],[JL,Jy,Jf,Jk,Jj],[JL,Kp,Jf,Jb,Ja],[JL,Jp,Jf,Jb,Jj],[JJ,Jh,Jr,Jf,Jl],[JJ,Jr,Jf,Ju,Ja],[Ql,Jp,Jf,Jb,Jj],[J6,Jp,Jf,Jb,Jj],[J6,Jk,Jb,JI,Ja],[QX,Jf,Jk,Ji,Ja],[Jy,Kp,Jf,Jb,Jj],[Jy,Jp,Jf,Jb,Jj],[Jy,Jn,JB,Jk,Ja],[Jy,Jn,Jf,Jk,Jj],[Qn,Jf,VJ,Jb,Ja],[Xe,Vu,Jc,Jg,Ja],[0x11ff00cc00000000,Jp,Jf,Jb,Ja],[Qo,Jp,Jf,Jb,Jj],[Xf,Js,QA,KN,Jg],[QI,Kp,Jf,Jb,Ja],[QI,Jp,Jf,Jb,Jj],[K7,Jp,Jf,Jb,Ja],[0x22cc22cc00000000,Qq,Jf,Jb,Ja],[Vs,Jf,QB,Jb,Ja],[KG,Kp,Jf,Jb,Ja],[KG,Jp,Jf,Jb,Jj],[Ki,Xp,Jf,Jb,Ja],[Ki,Jf,XH,Jb,Ja],[Vu,Jf,XJ,Jg,Ja],[K8,Jf,Jb,Ji,Ja],[K8,Jf,Jb,QV,Ja],[J7,Jh,Jr,Jf,Jl],[Jt,Jh,Jr,Jf,Jl],[Jh,JX,Jf,Jb,Jl],[Jh,Jm,Kk,Jb,Jl],[Jh,Jm,Q7,Jb,Jl],[Jh,Jr,Jf,Jl,Ji],[Jh,Jr,Jf,Jc,Jj],[Jh,Jr,Kk,Jc,Ja],[Jh,Jr,Je,Jc,Jj],[Jh,Jf,Kf,Jb,Jl],[Jh,Jf,Jb,Kd,JI],[Jh,Jf,Jb,Vf,Jj],[Jh,Jf,Jb,Jl,JI],[Jh,Je,Jb,Jl,JI],[J4,Jf,Jb,Kd,Jj],[Qq,Jp,Jf,Kn,Jb],[Kp,Jf,Jb,Jj,JG],[Vw,Jf,Jb,Jj,Ja],[Vw,Jf,Jb,JI,Ja],[Vw,Jf,Jb,Ja],[0x33ff22cc22cc22cc,Jf,Jb,Ja],[Xq,Jf,Jb,Jj,Ja],[Jp,Jn,JB,Jb,Ja],[Jp,Jn,Jf,Jb,Jj],[Jp,Jn,JO,Jb,Ja],[Jp,JX,Jf,Jb,Ja],[Jp,Qt,Jf,Jb,Ja],[Jp,JB,Jx,Jb,Ja],[Jp,Qu,Jf,Jb,Ja],[Jp,Jm,Jf,Jb,Jj],[Jp,Q2,Jf,Jb,Ja],[Jp,Jx,Jf,Jb,Jj],[Jp,Jx,JO,Jb,Ja],[Jp,Jr,Jf,Ji,Ja],[Jp,JN,Jf,Jb,Jj],[Jp,Jf,Qc,Jb,Ja],[Jp,Jf,Kr,Jb,Ji],[Jp,Jf,Kf,Jb],[Jp,Jf,Kf,Jb,Ja],[Jp,Jf,QA,Ji,Ja],[Jp,Jf,Kn,Jb,Jv],[Jp,Jf,JA,QB,Jb],[Jp,Jf,Jo,Jb,Jj],[Jp,Jf,Jb,VR,Ja],[Jp,Jf,Jb,JT,Jj],[Jp,Jf,Jb,Jj,JI],[Jp,Jf,Jb,Jj,Qj],[Jp,Jf,Jb,JI,Ja],[Jp,Jf,Jb,Vm,Ja],[Jp,Jf,VO,Ji,Ja],[Jp,Jf,JH,Ji,Ja],[Jp,VE,Jb,Jc,Jj],[Jp,Je,Jb,Qh,Jj],[Qr,JB,Jf,Jb,Ja],[Qr,Jf,JO,Jb,Ja],[K9,JB,Jf,Jb,Ja],[K9,Jf,Jb,Jj],[Jn,JX,Jk,Jb,Ja],[Jn,Qt,Jk,Jb,Ja],[Jn,JB,Jk,Jo,Ja],[Jn,JB,Ju,Jb,Ja],[Jn,Qu,Jk,Jb,Ja],[Jn,Qc,Jk,Jb,Ja],[Jn,Kk,Ju,Jb,Ja],[Jn,Jk,Kf,Jb,Ja],[Jn,Jk,JO,Jo,Ja],[KV,Jr,Jf,Jd,0xff33ff3300000000],[JX,Jx,Jk,Jb,Ja],[JX,Jr,Jf,Jk,Ja],[JX,Jf,Jk,JH,Ja],[JX,Jf,Ju,Jb,Ja],[JX,Jf,Jd,JH,Jl],[Xs,J0,Jk,Jb,Ja],[JB,J0,Jk,Jb,Ja],[JB,KH,Jd,Jc,Ja],[JB,Jx,Jk,Ja,JG],[JB,Jr,Jf,Jk,Ja],[JB,Jf,Jk,JH,Ja],[JB,Jf,KZ,Jb,Ja],[JB,KW,Jk,Jb,Ja],[Vz,Jk,Jb,Jj,Ja],[Jm,Jf,Ju,Jb,Jj],[Jm,Kk,Ju,Jb,Ja],[Jm,Jk,Jb,JI,Ja],[Jm,Jd,Jb,Jl,JI],[J0,Jx,Jk,Ji,Ja],[VA,Jr,Jf,Jk,Ja],[Kl,Jf,Jk,Jb,Jj],[KH,Jf,Jk,Ji,Ja],[KH,Jf,Jd,Jc,Jj],[Jx,Jf,Jk,Jj,JG],[Jx,Jk,Kf,Jb,Ja],[Jr,Jf,Jk,QL,Ja],[Jr,Jf,Jk,JO,Ja],[Jr,Jf,Jk,XO,Ja],[Jr,Jf,Jk,Jj,Ja],[Jr,Jf,Jk,JQ,Ja],[Jr,Jf,Ju,Ji,Ja],[QJ,Qx,Jb,Jj,Ja],[QJ,Jk,Jb,Jj,Ja],[JN,Jk,Jb,JI,Ja],[Jf,Kr,Jk,Jb,Jj],[Jf,Jk,Jb,Yg,Ja],[Jf,Jk,Jb,VZ,Ja],[Jf,Jk,Jb,V0,Ja],[Jf,Jk,JH,Jj,Ja],[Jf,KZ,JO,Jb,Ja],[Jf,Ju,Kf,Jb,Ja],[Jf,Ju,0xee00ff33ff00ff00,Jb,Ja],[Jf,Ju,Jb,JI,Ja],[Jf,XF,Jb,Jj,Ja],[Jf,XG,Jb,Jj,Ja],[Jf,Jd,JH,Jl,Jj],[Jf,Ke,Jb,Jj,Ja],[Jf,Ke,Jb,VY,Ja],[Kk,Ju,VL,Jb,Ja],[Jk,Jb,JT,JI,Ja],[Jd,Jb,XZ,Jc,Ja],[Jd,Jb,X4,Jc,Ja],[Jd,JH,Jc,JI,Ja],[J5,Jb,Jc,JI,Ja],[Km,Jb,Jc,JI,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 22) (nx := stop_x_3) (decHints stop_P 78 [0x70f40f00f8c0c92f,0x11f050fe1f10f60f,0xf50f3b6bb0fc0f2c,0xb00f40f00f90f011,0x31fd1f31f41fa0fd,0xf30f2b0fa0fd1f6b,0x0f30f30f41fc0f21,0x10f51ffbe0f60f0a,0x51fe0f40f021f10f,0x1fd1fd0f0ee1f10f,0xe0f22fc1f30f30f3,0x0f70f70f51f0b41f,0x0f51fe0fd0f60f09,28919]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 158 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[Jq,J6,Jf,Jk,Ji,Ja],[Jq,Jz,Jx,Jk,Jd,Ja],[Jq,JB,Jx,Jd,Jc,Ja],[Jq,JB,JE,Jd,Jc,Ja],[Jq,JB,Jf,Jk,Jb,Ja],[Jq,Jx,Jf,Jk,Ji,Ja],[Jq,Jx,Jd,JO,Jc,Ja],[Jq,Jf,Jk,J5,Jg,Ja],[Jq,Jf,Jk,JO,Jb,Ja],[Jq,Jf,Jk,QN,Jg,Ja],[Jq,Jf,Jd,Ke,Jg,Ja],[Jq,Jf,Jd,J8,Ji,Ja],[Jq,Jf,Ke,J5,Jg,Ja],[Jq,Jf,J5,Jc,Ji,Ja],[Jq,Jf,J5,Jc,QV,Ja],[Jq,Jf,Km,Jc,Ji,Ja],[Jq,Je,Ke,Jc,Ji,Ja],[QE,Jf,Jk,Jb,Jj,Ja],[KQ,Km,Jb,Jc,Jj,Ja],[V4,Jh,Je,Jb,Jc,Jj],[JL,Jy,Jf,Jd,Jc,Jj],[JL,Jy,Je,Jk,Jc,Jj],[JL,Jy,Je,Js,Jc,Jj],[JL,Jy,Je,VF,Jc,Jj],[JL,0x0f0f3f3ff0f0f0f0,Je,Jd,Jc,Jj],[JL,JY,Je,Jd,Jc,Jj],[JL,Jh,Jf,Jb,Jc,Jj],[JL,Jh,Je,Jw,Jc,Jj],[JL,Jh,Je,Jo,Jc,Jj],[JL,0x33333333f0f0f0f0,Je,Jb,Jc,Jj],[JL,Kp,Je,Jb,Jc,Ja],[JL,Jp,Je,Jb,Jc,Jj],[JL,Jf,Jk,Jb,Jj,Ja],[JL,Je,Jd,JM,Jc,Jj],[JL,Je,Km,Jc,Jj,Ja],[KR,Jh,Je,Jb,Jl,Jj],[KR,J4,Je,Jb,Jc,Jj],[JJ,Ki,Jf,Ju,Jb,Ja],[JJ,Jh,Jm,Jf,Jb,Jl],[JJ,Jh,Jr,Jf,Jc,Ja],[JJ,Jh,Jr,Je,Jc,Ja],[JJ,Jh,Jf,Jo,Jb,Jl],[JJ,Jn,Jf,Ju,Jb,Ja],[JJ,Jm,Jf,Ju,Jb,Ja],[JJ,Jf,Ju,VL,Jb,Ja],[JJ,Jf,Ju,Jo,Jb,Ja],[JJ,Je,Ju,Jo,Jb,Jl],[QW,Jf,KX,Jb,Ja],[KS,Jm,Jd,Jb,Jl,QT],[KS,Jr,Jf,Jd,Jl],[JC,Jr,Jf,Jd,Jl],[0x00cc00cc00cc00cc,KV,Jr,Jf,Jd,Ja],[Vn,Jy,Je,Jd,Jc,Jj],[Vn,Jh,Je,Jb,Jc,Jj],[Ql,Jp,Jf,Jb,Ji,Ja],[Ql,Jp,Je,Jb,Jc,Jj],[J6,Jp,Jf,Jb,Ji,Ja],[J6,Jf,Jk,Jb,Jj,Ja],[J6,Jd,Jb,Jc,JI,Ja],[QX,Jf,Jk,Jd,Jg,Ja],[QX,Jf,Jd,Jc,Ji,Ja],[JW,Jd,Jb,Jc,JI,Ja],[Vo,Jh,Jb,Jc,Jj],[Vo,Jh,Jb,Jc,Jj,Ja],[Jy,Kp,Je,Jb,Jc,Jj],[Jy,Jp,Jf,Jb,Ji,Ja],[Jy,Jp,Je,Jb,Jc,Jj],[Jy,Jn,JB,Jd,Jc,Ja],[Jy,Jn,Jf,Jk,Ji,Ja],[Jy,Jn,Jf,Jd,Jc,Jj],[Jy,JB,Jf,Jk,Jb,Ja],[Jy,Jf,Jk,Jb,Jj],[Jy,Jf,Jk,Jb,Jj,Ja],[Jy,Jf,Jd,Jb,Kd,Jj],[Jy,Jf,Jd,Jb,Jl,Jj],[JY,Jh,Je,Jb,Jc,Jj],[Qn,Vs,Jf,Jb,Ja],[Qn,Jp,Jf,JA,Jb,Ja],[Kh,Jr,Jf,Jk,Jg,Ja],[Kh,Jr,Jf,Jd,Jl,Jg],[Qo,Jp,Jf,Jb,Ji,Ja],[Qo,Js,QA,KN,Jg,Ja],[Xf,Js,KN,Jb,Jg],[QI,Jp,Jf,Jb,Ji,Ja],[K7,Jh,Jf,Jb,Jl,Ja],[K7,Jf,Jk,Jb,Ja],[K7,Jf,Ju,Jb,Ja],[K7,Jf,Jd,Jb,Jl,Ja],[0x220033ff00000000,Jp,Jf,Jd,Jb,Ja],[KG,Kp,Je,Jb,Jc,Ja],[KG,Jp,Jf,Jb,Ji,Ja],[KG,Jp,Je,Jb,Jc,Jj],[Ki,Xp,Je,Jb,Jc,Ja],[Ki,Jf,Ju,Jb,Ji,Ja],[Ki,Je,XH,Jb,Jc,Ja],[Vu,Jf,Jc,Jg,Ja],[K8,Jf,Jd,Jb,Jg,Ja],[K8,Jf,J5,Jb,Jg,Ja],[K8,Je,Jb,Jc,Ji,Ja],[J7,Jh,Jm,Jf,Jb,Jl],[J7,Jh,Jr,Jf,Jc,Ja],[Jt,Jh,Jm,Jf,Jb,Jl],[Jt,Jh,Jr,Jf,Jc,Ja],[Jt,Jn,Jm,Jd,Jb,Jl],[Jt,Jm,Jr,Jf,Jd,Jl],[Jt,Jm,Jf,Jd,JH,Jl],[Jt,J0,Jx,Jd,Jc,Ja],[Jt,KH,Jf,Jd,Jc,Ja],[Jt,Jr,Jf,Jd,Jl,Ja],[Xm,Jh,Jf,Jb,Jl,Ja],[QZ,Jf,Jb,Jc,Jj,Ja],[QZ,Jf,Jb,Jc,JI,Ja],[QZ,Je,Jb,Jc,JI,Ja],[Xo,Jf,Jb,Jc,Jj,Ja],[Jh,Jn,JB,Jb,Jc,Ja],[Jh,Jn,Jf,Jb,Jc,Jj],[Jh,Jn,Kk,Jb,Jc,Ja],[Jh,JX,Jf,Jb,Jc,Ja],[Jh,JX,Je,Jb,Jc,Ja],[Jh,JB,Jf,Jb,Jl,Ja],[Jh,Jm,Jf,Jb,Jl,Ji],[Jh,Jm,Jf,Jb,Jc,Jj],[Jh,Jm,Kk,Jb,Jc,Ja],[Jh,Jm,Je,Jb,Jc,Jj],[Jh,Jm,Q7,Jb,Jc,Ja],[Jh,Jr,Jf,Jk,Jg,Ja],[Jh,Jr,Jf,Ju,Jg,Ja],[Jh,Jr,Jf,Jd,Jl,Jg],[Jh,Jr,Jf,Jl,Jg],[Jh,Jr,Jf,Jc,Ji,Ja],[Jh,Jr,Je,Jc,Ji,Ja],[Jh,Jf,Kk,Jb,Jl,Ja],[Jh,Jf,Je,Jb,Jl,Jj],[Jh,Jf,Q7,Jb,Jl,Ja],[Jh,Jf,Ju,Jb,Jj],[Jh,Jf,Kf,Jb,Jc],[Jh,Jf,Kf,Jb,Jc,Ja],[Jh,Jf,JO,Jb,Jl,Ja],[Jh,Jf,Jo,Jb,Jl,Ji],[Jh,Jf,Jo,Jb,Jc,Jj],[Jh,Jf,Jb,Kd,Jj],[Jh,Jf,Jb,Kd,Jj,Ja],[Jh,Jf,Jb,Jl,Jj],[Jh,Jf,Jb,Jc,Jj,JI],[Jh,Jf,Jb,Jc,JI,Ja],[Jh,Jf,Jb,X6,Ja],[Jh,Kk,Je,Jb,Jl,Ja],[Jh,Je,J1,Jb,Jc,Jj],[Jh,Je,Jw,Jb,Kd,Jj],[Jh,Je,Jw,Jb,Jl,Jj],[Jh,Je,Jb,Vf,Jc,Jj],[Jh,Je,Jb,Jc,Jj,JI],[Jh,Je,Jb,Jc,Jj,Yh],[Jh,Je,Jb,Jc,JI,Ja],[J4,Jf,Jb,Jc,Jj],[J4,Je,Jb,Kd,Jc,Jj],[Qq,Jp,Jf,JA,Jb,Ja],[Kp,Jf,Jb,Jj,Ja],[Kp,Je,Jb,Jc,Jj,JG],[Xq,Je,Jb,Jc,Jj,Ja],[Jp,Jn,Jz,Jd,Jb,Ja],[Jp,Jn,Jf,Jb,Ji,Ja],[Jp,Jz,Jx,Jd,Jb,Ja],[Jp,Jz,Jf,JA,Jb,Ja],[Jp,JB,Jf,Jb,Ja],[Jp,Jm,Jf,Jb,Ji,Ja],[Jp,Jx,Jf,Jb,Ji,Ja],[Jp,Jr,Jf,Jd,Jg,Ja],[Jp,JN,Jf,Jb,Ji,Ja],[Jp,Jf,Kx,Jd,Jb,Ja],[Jp,Jf,Kr,Jd,Jb,Jg],[Jp,Jf,0xbbffaa00aa00aa00,Jd,Jb,Ja],[Jp,Jf,Jd,QA,Jg,Ja],[Jp,Jf,Jd,Jb,Kc,Ja],[Jp,Jf,Jd,VO,Jg,Ja],[Jp,Jf,Jd,JH,Jg,Ja],[Jp,Jf,J5,Jb,Jg,Ja],[Jp,Jf,JO,Jb,Ja],[Jp,Jf,QN,Jb,Jg,Ja],[Jp,Jf,Kn,Jb,Jg],[Jp,Jf,Kn,Jb,Jg,Ja],[Jp,Jf,VM,Jb,Jg,Ja],[Jp,Jf,JA,Jb,Jv,Ja],[Jp,Jf,Jo,Jb,Ji,Ja],[Jp,Jf,Jb,JT,Ji,Ja],[Jp,Jf,Jb,Jj],[Jp,Jf,Jb,Jj,Ja],[Jp,Jf,Jb,JQ,Ja],[Jp,Je,Jo,Jb,Jc,Jj],[Jp,Je,Jb,Jc,Jj,Qj],[Qr,Jz,Jf,Jd,Jb,Ja],[Qr,Jf,JA,Jb,Jg,Ja],[Qr,Jf,Jb,Ji,Ja],[K9,Jf,Jb,Ji,Ja],[K9,Je,Jb,Jc,Jj],[Qa,Jf,Jk,Jb,Ji,Ja],[Jn,Jz,Jk,Jd,Jo,Ja],[Jn,Jz,Jd,Ks,Ja],[Jn,JX,Jd,Jb,Jc,Ja],[Jn,Qt,Jd,Jb,Jc,Ja],[Jn,JB,Jf,Jk,Jb,Ja],[Jn,JB,Jk,Jb,Ja],[Jn,JB,Jd,Jo,Jc,Ja],[Jn,JB,Jd,Jb,Jl,Ja],[Jn,Qu,Jd,Jb,Jc,Ja],[Jn,Jm,Jk,Jb,Ji,Ja],[Jn,Jm,Jd,Jb,Jl,Ji],[Jn,JN,Jk,Jb,Ji,Ja],[Jn,Jf,Jk,JO,Jb,Ja],[Jn,Jf,Jk,Jo,Ji,Ja],[Jn,Jf,Jk,Jb,Jj,Ja],[Jn,Jf,Jk,Jb,JQ,Ja],[Jn,Jf,Ju,Jb,Ji,Ja],[Jn,Qc,Jd,Jb,Jc,Ja],[Jn,Kx,Jk,Jd,Jb,Ja],[Jn,Jk,JO,Jb,Ja],[Jn,Jd,Kf,Jb,Jc,Ja],[Jn,Jd,JO,Jo,Jc,Ja],[Jn,Jd,JO,Jb,Jl,Ja],[Jn,JU,JA,Jg,Ja],[KU,Jf,Jk,Jb,Ji,Ja],[KV,Jr,Jf,Jk,Jd,Ja],[Jz,KH,Jd,Jc,Ja],[Jz,Jr,Jf,Jk,Jd,Ja],[Jz,Jf,KZ,Jd,Jb,Ja],[0x55ff000055ff50f0,Jr,Jd,Jc,Ja],[JX,Jm,Jf,Jk,Jb,Ja],[JX,Jm,Jf,Jd,Jb,Jl],[JX,Jx,Jd,Jb,Jc,Ja],[JX,Jr,Jf,Jd,Jc,Ja],[JX,Jr,Je,Jd,Jc,Ja],[JX,JE,Jd,Jb,Jc,Ja],[JX,Jf,Jk,Jb,Ja],[JX,Jf,Jd,Jb,Jl,Ja],[JX,Jf,Jd,JH,Jc,Ja],[JX,Je,Jd,JH,Jc,Ja],[Qt,Jf,Jk,Jb,Ja],[Qt,Jf,Jd,Jb,Jl,Ja],[Xs,J0,Jd,Jb,Jc,Ja],[JB,Jm,Jf,Jk,Jb,Ja],[JB,J0,Jd,Jb,Jc,Ja],[JB,Jx,Jk,Jb,Ja],[JB,Jx,Jd,Jc,Ja,JG],[JB,Jr,Jf,Jd,Jc,Ja],[JB,Jr,Je,Jd,Jc,Ja],[JB,Jf,Jk,Jo,Jb,Ja],[JB,Jf,Jk,Jb,JT,Ja],[JB,Jf,Jk,Jb,Ja,JK],[JB,Jf,Jk,Jb,Ja,JG],[JB,Jf,Ju,Jb,Ja],[JB,Jf,Jd,JH,Jc,Ja],[JB,KW,Jd,Jb,Jc,Ja],[Qu,Jf,Jk,Jb,Ja],[Vz,Jd,Jb,Jc,Jj,Ja],[Jm,Jx,Jk,Jb,Ji,Ja],[Jm,Jr,Jf,Jk,Ji,Ja],[Jm,Jr,Jf,Jd,Jl,Ji],[Jm,Jr,Jd,Jl,QT,Jg],[Jm,Jf,Jk,QL,Jb,Ja],[Jm,Jf,Jk,JO,Jb,Ja],[Jm,Jf,Jk,Jb,Jj,Ja],[Jm,Jf,Jk,Jb,JQ,Ja],[Jm,Jf,Jk,JH,Ji,Ja],[Jm,Jf,Ju,Jb,Ji,Ja],[Jm,Jf,Jd,QL,Jb,Jl],[Jm,Jf,Jd,Jb,Jl,Jj],[Jm,Jf,Jd,Jb,Jl,JQ],[Jm,Jf,Jd,JH,Jl,Ji],[Jm,Ky,Jd,Jb,Jl],[Jm,Jk,Jd,Jb,Kc,Ja],[Jm,Jd,Jb,Jl,Kc],[Jm,Jd,Jb,Jc,JI,Ja],[Jm,Jd,JH,Jl,QT,Jg],[J0,Jx,Jk,Jd,Jg,Ja],[J0,Jx,Jd,Jc,Ji,Ja],[J0,Jf,Jk,Jb,Ji,Ja],[J0,Jk,Jb,Ji,Ja],[J0,Jd,JU,Jg,Ja],[Xu,Jr,Jf,Jd,Ji,Ja],[Xv,Jr,Jf,Jk,Jd,Ja],[VA,Jr,Jf,Jd,Jc,Ja],[VA,Jr,Je,Jd,Jc,Ja],[Q2,Jf,Jk,Jb,Ja],[Kl,Jf,Jk,Jb,Ji,Ja],[Kl,Jf,Jd,Jb,Jc,Jj],[Kl,Je,Jd,Jb,Jc,Jj],[KH,Jf,Jk,Jd,Jg,Ja],[KH,Jf,Jd,Jc,Ji,Ja],[Jx,Jf,Jk,Jb,Jj,Ja],[Jx,Jf,Jk,Ji,Ja,JG],[Jx,Jf,Jd,Jc,Jj,JG],[Jx,Jk,JO,Jb,Ja],[Jx,Jd,Kf,Jb,Jc,Ja],[Jr,Jf,Jk,Jd,Jv,Ja],[Jr,Jf,Jk,VK,Jg,Ja],[Jr,Jf,Jk,JA,Jg,Ja],[Jr,Jf,Jk,Jb,Ji,Ja],[Jr,Jf,Jk,Ji,Ja],[Jr,Jf,Ju,Jd,Jg,Ja],[Jr,Jf,Jd,QL,Jc,Ja],[Jr,Jf,Jd,JO,Jc,Ja],[Jr,Jf,Jd,XO,Jc,Ja],[Jr,Jf,Jd,0xec00ec00fc00fc00,Jg,Ja],[Jr,Jf,Jd,0xec00ec00fcf0fcf0,Jg,Ja],[Jr,Jf,Jd,Jl,Ji,Ja],[Jr,Jf,Jd,Jc,Jj,Ja],[Jr,Jf,Jd,Jc,JQ,Ja],[Jr,Ky,Jd,Jc,Ja],[Jr,Je,Jd,Jc,Jj,Ja],[0xa000f5fff0f0f0f0,Jf,Jd,Jc,Ja],[QJ,Jd,Jb,Qh,Jj,Ja],[QJ,Jd,Jb,Jc,Jj,Ja],[JN,Jf,Jk,Jb,Jj,Ja],[JN,Jd,Jb,Jc,JI,Ja],[Kj,Qx,Jb,Ji,Ja],[Kj,Jk,Jb,Ji,Ja],[Jf,Qb,Jk,Jb,Ji,Ja],[Jf,Qc,Jk,Jb,Ja],[Jf,Qc,Jd,Jb,Jl,Ja],[Jf,Kk,Ju,Jb,Ja],[Jf,Kr,Jk,Jb,Ji,Ja],[Jf,Kr,Jd,Jb,Jc,Jj],[Jf,KW,Jk,Jb,Ji,Ja],[Jf,Jk,Kf,Jb,Ja],[Jf,Jk,JO,Jo,Jb,Ja],[Jf,Jk,JO,Jb,Ja,JK],[Jf,Jk,Kn,Jb,Jv,Ja],[Jf,Jk,JA,QB,Jb,Ja],[Jf,Jk,Jo,Jb,Jj,Ja],[Jf,Jk,Jo,Jb,JQ,Ja],[Jf,Jk,Jo,JT,Ji,Ja],[Jf,Jk,KA,Jb,Ji,Ja],[Jf,Jk,KA,Ji,Ja],[Jf,Jk,QP,Jb,Ji,Ja],[Jf,Jk,Jb,VR,Ja],[Jf,Jk,Jb,QR,Ji,Ja],[Jf,Jk,Jb,Vd,Ji,Ja],[Jf,Jk,Jb,Qf,Ji,Ja],[Jf,Jk,Jb,JT,Jj,Ja],[Jf,Jk,Jb,Jj,JI,Ja],[Jf,Jk,Jb,Jj,Qj,Ja],[Jf,Jk,Jb,Jj,JG],[Jf,Jk,Jb,KK,Ja],[Jf,Jk,Jb,Yd,Ja],[Jf,Jk,Jb,VW,Ja],[Jf,Jk,Jb,Vj,Ja],[Jf,Jk,Jb,JI,Ja],[Jf,Jk,Jb,Vm,Ja],[Jf,Jk,QQ,Ji,Ja],[Jf,Jk,JH,Ji,Ja],[Jf,KX,Jb,Ji,Ja],[Jf,KI,Jb,Ji,Ja],[Jf,KI,Jb,Yf,Ja],[Jf,KI,Jb,Vk,Ja],[Jf,KY,Jb,Ji,Ja],[Jf,KY,Jb,Vl,Ja],[Jf,KZ,JA,Jb,Jg,Ja],[Jf,KZ,Jb,Ji,Ja],[Jf,Ju,JO,Jb,Ja],[Jf,Ju,Jo,Jb,Ji,Ja],[Jf,Ju,Jb,Jj,Ja],[Jf,Ju,Jb,JQ,Ja],[Jf,Ju,Jb,Ye,Ja],[Jf,Jd,Kf,Jb,Jl,Ja],[Jf,Jd,Jb,J8,Jj,Ja],[Jf,Jd,Jb,Kd,Jj,JG],[Jf,Jd,Jb,Kd,JI,Ja],[Jf,Jd,Jb,Vf,Jj,Ja],[Jf,Jd,Jb,0xff00ee00aa00aa00,JI,Ja],[Jf,Jd,Jb,Qh,Jj,Ja],[Jf,Jd,Jb,Jl,JI,Ja],[Jf,Jd,Jb,Jl,Vm,Ja],[Jf,Jd,Jb,Jc,Yg,Ja],[Jf,Jd,Jb,Jc,VZ,Ja],[Jf,Jd,Jb,Jc,V0,Ja],[Jf,Jd,0xf5ffa000f0f0f0f0,Jc,Ja],[Jf,Jd,JH,Jl,Ji,Ja],[Jf,Jd,JH,Jc,Jj,Ja],[Jf,0xcccceecceecceecc,Jb,Jc,Jj,Ja],[Jf,Ke,Jb,Ji,Ja],[Jf,Ke,Jb,QV,Ja],[Jf,J5,Jb,Jc,Jj,Ja],[Jf,J5,Jb,Jc,VY,Ja],[Jf,Km,Jb,Jc,Jj,Ja],[Jf,0xdd33cc00dd33cc00,JA,Jb,Ja],[Jf,VJ,JA,Jb,Jg,Ja],[Jf,Kf,JA,Jb,Jc,Ja],[0xaaaaa888a000a000,Jd,Jb,Jc,Jj,Ja],[VE,Jk,Jb,Jc,Jj,Ja],[JR,Jd,Jb,Jc,JI,Ja],[Je,Kr,Jd,Jb,Jc,Jj],[Je,Qx,Jb,Qh,Jj,Ja],[Je,Jk,Jb,Qh,Jj,Ja],[Je,XF,Jb,Jc,Jj,Ja],[Je,XG,Jb,Jc,Jj,Ja],[Je,Jd,Jw,Kd,Jj,JG],[Je,Jd,Jb,Jl,JI,Ja],[Je,Jd,Jb,Jc,VZ,Ja],[Je,Jd,Jb,Jc,V0,Ja],[Je,Ke,Jb,Jc,Jj,Ja],[Jk,JA,Jb,Qf,Jg,Ja],[Js,QA,KN,Jg,Ja],[Jd,Kn,Jb,Jc,Kc,Ja],[Jd,JA,QB,Jb,Jc,JK],[Jd,JA,Jb,Jl,Kc,Ja],[Jd,Jb,JT,Jc,JI,Ja],[Jd,JH,Jc,Kc,Ja],[J5,Jb,Jc,Kc,Ja],[JO,JA,Jb,Jc,Ja,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 158) (nx := stop_x_4) (decHints stop_P 894 [0x611f90f00fe1fabf,0x90f11ffb11f3bf6b,0xc1f00f90f6b0227f,0xf0c100f00fc1f00f,0xf8c21f21f01a0f22,0x1fd1fd3f31fd1fa5,0x30ff7ff1fe7f21f3,0xf95f30fb0fd2f08f,0xfb0f012f62f71f76,0xb3fb3fb404619f37,0xc0f2b490bffb313f,0x0f41fc4f2a2f4c0f,0x9bf041f10f6bb3ff,0xdfe1fe1f10ff21df,0xf50f50f40f26b331,0xd0f60f72f60f401d,0x03b60f543fd0f63f,0x3b21f040f3bd0f02,0x2e0f5c54f03b050f,0x0f13fa8ffb6d588f,0xdf45f10fb192f2c7,0x44fb7f0b91f25a60,0x61f2c06b2c02ce2f,0x61f61f2c09f19f02,0xf65fc7fc7f3b2c0b,0xd51f3e7fd7fd7f65,0x575fa2f306d164f6,0x285ffb85f74f2a2f,0x0bb2ffb0b2ffbb2f,0x33f821df0c04f0c7,0xfc2ff1ff1f71f76f,0x08f62f2d2f012ff1,0xfb0ffb74f95f0f7f,0xf85ffbe40dfb2fc2,0x795fd2fc2fd6f330,0x026274f28ff1ff7f,0x2fe2f09f6b06b072,0x2f1f18f026b84f7e,0x5f02018f6bf2084f,0xb5f8cb5f28f0602a,0x22f6b9c0df55f42f,0xaf8afdb40f8afd1f,0xaaf38ff2f4abbaf9,0xf2450df70f59de5f,0x8f16f38f58fa4f48,0xd5f58f68f94f48f7,0xfdaf6d0df2cfb78f,0xfb13f0c42f1f2f61,0x5216f6da8f0c42f1,0xbafe5f261f6b70f1,0x0df5261ff5f03f6b,0xb4f42fb4f2c52c9c,0x65f92f444f06f32f,0xaaf41f06fd5f2c0f,0x31f98fa0f7e0df6b,0x94f4daf48f9e0df2,0x32fcaf42f750f32f,0x4546f0c36f26f98f,0xfcbb8f8c4fe0df0c,0x23f1552ffb56f456,0xfaf23f6ab5ab566f,0xafd4f60fd4f38fab,0xf4d4f5abeaf23f0e,0x3f66fd0faaf23ff6,0xf0bafab0ab50faf3,0x303ab52f86f52f86,0x7fc6f1019005f905,0x6fa6fe4f61460df2,0x002ff21dfc8f53f9,0x23f02f66b0c6b96f,0xffb131dff1f48f0b,0xaf66f9b60b0c8fa6,0xf601dfe8f66b1bfc,0x8f58f5ab5602f52b,0x01dfd8f401df11fd,0x6bfe0df0b6abd4f6,0x671f5b8f22bfd8f6,0xf52c6b43fe8f233f,0x6f02f0f8f6d0dfea,0x6f06b105f06b1fb9,0x94fe4f06b83f17fc,0x1fd6f0a6ffb6b93f,0x013c8f53f29f12f7,0x81f053fe4f131df3,0xf81f2bf81f06b81f,0xbf5bf43cb660df1b,0x0df6bfb68f566b04,0x01df72f0f4ff4fa6,0xf4f46bc3f63f72f4,0xfd8f72f73fd5f02f,0x050573f63f173f81,0x6f8bf90f0b6fe5f5,0x1df4bffb6bfb93fb,0x6f05fd6f83f78f60,0x93fd2f83fc2f5bfc,0xf1095f3fb1460df1,0xaf15f0b0a3f8b0e6,0xf66bfb40540515fd,0xf637fa4f2c6b2cfa,0xff2f271f19f62f76,0xb6f6b0c143ff6ff6,0x0b152f0f5f03f86f,0xf088f5c54fb4f46f,0x0c4f6b04645e1f32,0x21dff30df6ba2f6d,0xdfbc0df0c6b006fe,0x098f9aff8fa3f7e0,0xf0db56f08af8c73f,0x046b0c4652046b07,0xf6b10fe21df0c46b,0xfdc0dfc5f0ce4f15,0xf0cec0df00c69e0d,0xf016f6de8f040542,0x0540540540540517,0x0546b43bfdb40464,0x12f471f6bf009f75,0xb5f40e2f0b262602,0xc00c6ba5f84f0cdb,0x07fc3fb3f18f53f0,0x7f131df29f6d3913,0xf0a2f50505129f01,0x1f075f50505f0f00,0x7bf9bff0f9bf7bfc,0xf055c9b2f0f331df,0x6fe6f26fa3f615e0,0xbd3f821df36fa3f3,0xb1fbf30dff0f28fd,0x0e21df101fb45f1f,85570305]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 409 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[Qk,Jf,Jk,Jb,Ji,Ja],[Jq,J6,Jf,Jk,Jd,Jg,Ja],[Jq,J6,Jf,Jd,Jc,Ji,Ja],[Jq,JW,Jf,Jd,Jc,Ji,Ja],[Jq,KE,Je,Jd,Jc,Ji,Ja],[Jq,JY,Jt,Je,Jd,Jw,Jc],[Jq,Jt,Jx,Jf,Jd,Jc,Ja],[Jq,Jz,Jx,Jd,Jc,Ja],[Jq,Jz,Jf,Jk,Jd,Jb,Ja],[Jq,JB,Jf,Jd,Jb,Jc,Ja],[Jq,JB,Je,Jd,Jb,Jc,Ja],[Jq,Jx,Jf,Jk,Jd,Jg,Ja],[Jq,Jx,Jf,Jd,Jc,Ji,Ja],[Jq,Jx,Je,Jd,Jc,Ji,Ja],[Jq,Jx,Jd,JA,Jc,Jg,Ja],[Jq,Jx,Jd,J8,Jc,Jg,Ja],[Jq,JE,Jf,Jd,Jc,Ji,Ja],[Jq,Jf,Jk,JA,Jb,Jg,Ja],[Jq,Jf,Jk,Jb,Ji,Ja],[Jq,Jf,Jd,J5,Jc,Jg,Ja],[Jq,Jf,Jd,Km,Jc,Jg,Ja],[Jq,Jf,Jd,JU,Jg,Ja],[Jq,Jf,Jd,JO,Jb,Jc,Ja],[Jq,Jf,Jd,QN,Jc,Jg,Ja],[Jq,Jf,Jd,J8,Jg,Ja],[Jq,Jf,Jd,Ks,Jg,Ja],[Jq,Jf,J5,Jc,Jg,Ja],[Jq,Je,Jd,Ke,Jc,Jg,Ja],[Jq,Je,Jd,XN,Jc,Jg,Ja],[Jq,Je,Jd,J8,Jc,Ji,Ja],[Jq,Je,Km,Jc,Ji,Ja],[0x00002020a0a0a0a0,Je,Jd,Jb,Jc,Jj,Ja],[QE,Jf,Jd,Jb,Jc,Jj,Ja],[QE,Je,Jd,Jb,Jc,Jj,Ja],[KQ,JW,Jd,Jb,Jc,Jj,Ja],[KQ,Ka,Je,Jb,Jc,Jj,Ja],[KQ,Jh,Je,Jb,Jc,Jj],[KQ,Jh,Je,Jb,Jc,Jj,Ja],[KQ,Jf,Jd,Jb,Jc,Jj,Ja],[KQ,JR,Jd,Jb,Jc,Jj,Ja],[V4,Je,Jd,Jb,Jc,Jj,Ja],[0x00003030f000f030,Je,Jd,Jb,Jc,Yc,Ja],[JL,JW,Je,Jd,Jc,Jj,Ja],[JL,Ko,Je,Jd,Jc,Jj,Ja],[JL,Jy,Je,Jd,Jc,Jj],[JL,Jy,Je,Jd,Jc,Jj,Ja],[JL,JD,Je,Jd,Jc,Jj,Ja],[JL,Ka,Je,Jb,Jc,Jj,Ja],[JL,Jh,Je,Jb,Jc,Jj],[JL,Jh,Je,Jb,Jc,Jj,Ja],[JL,JS,Jd,Jb,Jc,Jj,Ja],[JL,JE,Je,Jd,Jc,Jj,Ja],[JL,Jf,Jd,Jb,Jc,Jj,Ja],[JL,Je,Jk,Jb,Jc,Jj,Ja],[JL,Je,Js,Jb,Jc,Jj,Ja],[JL,Je,VF,Jb,Jc,Jj,Ja],[JL,Je,Jd,Jw,Jc,Jj,Ja],[JL,Je,Jd,Jo,Jc,Jj,Ja],[JL,Je,Jd,J2,Jc,Jj,Ja],[0x00003030fcfcfcfc,Je,Jd,Jb,Jc,Jj,Ja],[0x000030f030f030f0,Je,Jd,Jb,Jc,Vi,Ja],[KR,Jy,Je,Jd,Jb,Jc,Jj],[KR,Jh,Je,Jb,Jc,Jj],[KR,Jh,Je,Jb,Jc,Jj,Ja],[KR,Je,Jd,Jb,Jl,Jj,Ja],[KR,Je,Jd,Jb,Jc,Jj,JG],[JJ,JY,Jh,Je,Jb,Jc,Ja],[JJ,Ki,Je,Ju,Jb,Jc,Ja],[JJ,Jh,Jn,Jf,Jb,Jc,Ja],[JJ,Jh,Jm,Jf,Jb,Jc,Ja],[JJ,Jh,Jm,Je,Jb,Jc,Ja],[JJ,Jh,Jf,Je,Jb,Jl,Ja],[JJ,Jh,Jf,Ju,Jb,Ja],[JJ,Jh,Jf,Jo,Jb,Jc,Ja],[JJ,Jh,Jf,Jb,Jl,Ja],[JJ,Jh,Je,J1,Jb,Jc,Ja],[JJ,Jh,Je,Jw,Jb,Jl,Ja],[JJ,Jh,Je,Jo,Jb,Jl,Jc],[JJ,Jf,Je,Ju,Jb,Ja],[JJ,Jf,Ju,Jb,Ja],[JJ,Je,Ju,Jo,Jb,Jc,Ja],[JJ,Je,Ju,Jb,Jl,Ja],[0x0000333300002200,Kw,Jf,Jb,Jc,Ja],[QW,J4,Jf,Jb,Jc,Ja],[QW,Je,KX,Jb,Jc,Ja],[KS,Jm,Jf,Jd,Jb,Jl],[KS,Jr,Jf,Jd,Jc,Ja],[KS,Jr,Je,Jd,Jc,Ja],[KS,Jf,Jd,JH,Jc,Ja],[0x000055ff000050f0,J0,Jd,Jb,Jc,Ja],[JC,Jh,Jf,Ju,Jb,Ja],[JC,Jm,Jf,Jd,Jb,Jl],[JC,Jr,Jf,Jd,Jc,Ja],[JC,Jr,Je,Jd,Jc,Ja],[JC,Jf,Jd,Jo,Jb,Jl],[JC,Jf,Jd,Jb,J8,Ja],[JC,Jf,Jd,JH,Jc,Ja],[JC,Jf,J5,Jb,Jc,Ja],[V6,Kj,Jd,Jb,Jg,Ja],[0x00cc00cceecceecc,Jf,Jd,Jb,Jg,Ja],[Vn,Je,Jd,Jb,Jc,Jj,Ja],[V8,Jf,Jd,Jb,Jg,Ja],[Ql,Jp,Jf,Jd,Jb,Jg,Ja],[Ql,Jp,Je,Jb,Jc,Ji,Ja],[Xa,Jf,Jd,Jb,Jg,Ja],[J6,Jp,Jf,Jd,Jb,Jg,Ja],[J6,Jf,Jk,Jb,Ji,Ja],[J6,Jf,Jd,Jb,Jc,Jj,Ja],[J6,Jd,Jb,Jc,Kc,Ja],[QX,Jf,Jd,Jc,Jg,Ja],[0x0a00ffff0a000a00,Jf,Jd,Jb,Jc,Ja],[JW,Jf,Jd,Jb,Jc,Jj,Ja],[Vo,Jd,Jb,Jc,Jj,Ja],[KE,Je,Jd,Jb,Jc,Jj,Ja],[Xc,Jf,Jd,Jb,Jg,Ja],[Jy,Kv,Js,Jb,Jc,Jv],[Jy,JZ,Je,Js,Jc,Jv],[Jy,Jt,Jn,Jf,Jd,Jc,Ja],[Jy,Jp,Jf,Jd,Jb,Jg,Ja],[Jy,Jp,Je,Jb,Jc,Ji,Ja],[Jy,Jn,Jz,Jd,Jc,Ja],[Jy,Jn,Jf,Jk,Jd,Jg,Ja],[Jy,Jn,Jf,Jd,Jc,Ji,Ja],[Jy,JB,Jf,Jd,Jb,Jc,Ja],[Jy,Jf,Jk,Jb,Ji,Ja],[Jy,Jf,Js,Jb,Jc,Jv],[Jy,Jf,Jd,Jb,Jl,Ji,Ja],[Jy,Jf,Jd,Jb,Jc,Jj],[Jy,Jf,Jd,Jb,Jc,Jj,Ja],[Jy,Je,Jk,Jb,Jc,Jj],[Jy,Je,Jk,Jb,Jc,Jj,Ja],[Jy,Je,Js,Jb,Jc,Jj],[Jy,Je,Jd,Jb,Kd,Jc,Jj],[Jy,Je,Jd,Jb,Jl,Jc,Jj],[0x0ff00ff0f0f0f0f0,Je,Jd,Jc,Jg,Ja],[JY,Jh,Je,Jb,Jc,Ji,Ja],[JY,Je,Js,Jb,Jc,Jv],[JY,Je,Jd,Jb,Jc,Jj],[JY,Je,Jd,Jb,Jc,Jj,Ja],[JY,Je,Jd,Jb,Jc,JQ,Ja],[0x0fff0ffff000f000,Je,Jd,Jb,Jc,Jg],[0x10f010f050f050f0,Js,KN,Jb,Jg,Ja],[Qn,Jf,Jk,JA,Jb,Ja],[Qn,Jd,JA,Jb,Jc,Ja,JK],[Kh,Jh,Jf,Jb,Jl,Jg,Ja],[Kh,Jm,Jf,Jk,Jb,Jg,Ja],[Kh,Jm,Jf,Jd,Jb,Jl,Jg],[Kh,Jr,Jf,Jd,Jc,Jg,Ja],[Kh,Jr,Je,Jd,Jc,Jg,Ja],[Kh,Jf,Jk,Jb,Jg,Ja],[Kh,Jf,Ju,Jb,Jg,Ja],[Kh,Jf,Jd,Jb,Jl,Jg,Ja],[Qo,Jp,Jf,Jd,Jb,Jg,Ja],[Qo,Jf,Jd,JA,Jb,Jg,Ja],[Qo,Js,KN,Jb,Jg,Ja],[Xg,Jf,Jd,Jc,Jg,Ja],[Xg,Je,Jd,Jc,Jg,Ja],[QI,Jp,Jf,Jd,Jb,Jg,Ja],[Ku,Jd,Jb,Jl,Jg,JK],[Ku,Jd,Jb,Jc,Kc,Ja],[K7,Jh,Jf,Jb,Jc,Ja],[K7,Jf,Jd,Jb,Jc,Ja],[Kv,J7,Jh,Jb,Jc,Ja],[Vs,Jf,JA,Jb,Jg,Ja],[JD,Jn,Jz,Jd,Jc,Ja],[JD,Jn,JA,Jc,Jg,Ja],[JD,J0,Jd,Jc,Jg,Ja],[JD,Je,Jd,Jc,KK,Ja],[JZ,J7,Jh,Je,Jc,Ja],[JZ,Jh,Je,JM,Jc,Jg],[JZ,Je,Js,JM,Jc,Jv],[JZ,Je,Jd,JM,Jc,Jv],[KG,Qq,Je,Jd,Jb,Jc,Ja],[KG,Jp,Jf,Jd,Jb,Jg,Ja],[KG,Jp,Je,Jb,Jc,Ji,Ja],[Ki,Jh,Jf,Ju,Jb,Jg,Ja],[Ki,Jf,Ju,Jd,Jb,Jg,Ja],[Ki,Je,Ju,Jb,Jc,Ji,Ja],[Qp,Je,Jd,J3,Jg,Ja],[KT,Jf,Jd,JU,Jb,Jg,Ja],[KT,Jf,Jd,Jb,Jg,Ja],[KT,Je,Jd,JM,Jb,Jc,Jg],[KT,Je,Jd,Jb,Jc,Jv,Ja],[KT,Je,Jd,Jb,Jc,Jg,V1],[0x3133000031330000,Jf,J5,Jb,Jc,Ja],[0x3133313300000000,Jf,Jb,Jc,Jg,Ja],[K8,Je,Jd,Jb,Jc,Jg,Ja],[KL,Jf,Jb,Jl,Ji,Ja],[KL,Je,Jb,Jc,Jj,Ja],[Ka,JR,Je,Jb,Jc,Jj,Ja],[Ka,Je,Jo,Jb,Jc,Jj,Ja],[Ka,Je,Jb,Jc,KK,Ja],[Ka,Je,Jb,Jc,VV,Ja],[J7,Jh,Jn,Jf,Jb,Jc,Ja],[J7,Jh,Jm,Jf,Jb,Jc,Ja],[J7,Jh,Jf,Jk,Jb,Ja],[J7,Jh,Jf,Ju,Jb,Ja],[J7,Jh,Jf,Jb,Jl,Ja],[J7,Jf,Ju,Jd,Jb,Ja],[Xk,Jf,J9,Jb,Jc,Ja],[0x3333000011330000,Jf,K0,Jb,Jc,Ja],[0x3333000022000000,Kw,Jf,Jb,Jc,Ja],[Xl,J4,Jf,Jb,Jc,Ja],[Jt,Jh,Jn,Jf,Jb,Jc,Ja],[Jt,Jh,Jm,Jf,Jb,Jc,Ja],[Jt,Jh,Jf,Ju,Jb,Ja],[Jt,Jh,Jf,Jb,Jl,Ja],[Jt,Kw,Jf,Jb,Jc,Ja],[Jt,J4,Jf,Jb,Jc,Ja],[Jt,Qa,Jf,Jd,Jb,Jc,Ja],[Jt,Jn,Jm,Jd,Jb,Jc,Ja],[Jt,Jn,JN,Jd,Jb,Jc,Ja],[Jt,Jn,Jf,Jd,Jo,Jc,Ja],[Jt,Jn,Jf,Jd,Jb,Jl,Ja],[Jt,KU,Jf,Jd,Jb,Jc,Ja],[Jt,Jm,Jx,Jd,Jb,Jc,Ja],[Jt,Jm,Jr,Jf,Jd,Jc,Ja],[Jt,Jm,Jf,Jd,Jb,Jl],[Jt,Jm,Jf,Jd,Jb,Jl,Ja],[Jt,Jm,Jf,Jd,JH,Jc,Ja],[Jt,J0,Jf,Jd,Jb,Jc,Ja],[Jt,J0,Jd,Jb,Jc,Ja],[Jt,Kl,Jf,Jd,Jb,Jc,Ja],[Jt,Jx,Jf,Jd,Jc,Ja,JG],[Jt,Jr,Jf,Jd,Jb,Jc,Ja],[Jt,Jr,Jf,Jd,Jc,Ja],[Jt,Kj,Jd,Jb,J3,Ja],[Jt,Kj,Jd,Jb,Jc,Ja],[Jt,Jf,Qb,Jd,Jb,Jc,Ja],[Jt,Jf,Kr,Jd,Jb,Jc,Ja],[Jt,Jf,KW,Jd,Jb,Jc,Ja],[Jt,Jf,Jd,KA,Jc,Ja],[Jt,Jf,Jd,Jb,Jl,JK],[Jt,Jf,Jd,Jb,KB,Ja],[Jt,Jf,Jd,Jb,J3,Ja],[Jt,Jf,Jd,QQ,Jc,Ja],[Jt,Jf,Jd,JH,Jc,Ja],[Jt,Jf,K0,Jb,Jc,Ja],[Jt,Jf,J9,Jb,Jc,Ja],[Jt,Jf,J5,Jb,Jc,Ja],[Xm,Jh,Jf,Jb,Jc,Ja],[QZ,Jf,Jd,Jb,Jc,Ja],[Xo,Je,Jb,Jc,Jj,Ja],[Jh,Q0,Jf,Ju,Jb,Ja],[Jh,Jn,Jz,Jb,Jc,Ja],[Jh,Jn,Jf,Jk,Jb,Jg,Ja],[Jh,Jn,Jf,Ju,Jb,Jg,Ja],[Jh,Jn,Jf,Jb,Jc,Ji,Ja],[Jh,0x51f351f350f050f0,Jb,Jc,Jg,Ja],[Jh,JS,Jb,Jc,Jj],[Jh,JS,Jb,Jc,Jj,Ja],[Jh,Jz,Jx,Jb,Jc,Ja],[Jh,Jz,Jf,Jk,Jb,Ja],[Jh,Jz,Jf,Ju,Jb,Ja],[Jh,Jz,Jf,Jd,Jb,Jl,Ja],[Jh,Jz,Jf,Jb,Jl,Ja],[Jh,JB,Jf,Jb,Jc,Ja],[Jh,JB,Je,Jb,Jc,Ja],[Jh,Jm,Jf,Jk,Jb,Jg,Ja],[Jh,Jm,Jf,Ju,Jb,Jg,Ja],[Jh,Jm,Jf,Jd,Jb,Jl,Jg],[Jh,Jm,Jf,Jb,Jl,Jg],[Jh,Jm,Jf,Jb,Jc,Ji,Ja],[Jh,Jm,Je,Jb,Jc,Ji,Ja],[Jh,Xw,Jf,Jc,Jg,Ja],[Jh,Xw,Je,Jc,Jg,Ja],[Jh,Jx,Jb,J8,Jc,Jg,Ja],[Jh,Jr,Jf,Jd,Jc,Jg,Ja],[Jh,Jr,Jf,Jc,Jg,Ja],[Jh,Jr,Je,Jd,Jc,Jg,Ja],[Jh,Jr,Je,Jc,Jg,Ja],[Jh,0xa200a200a000a000,Jb,Jc,Jg,Ja],[Jh,0xa222a222a000a000,Jb,Jc,Jg,Ja],[Jh,Jf,Kk,Jb,Jc,Ja],[Jh,Jf,Kx,Jb,Jc,Ja],[Jh,Jf,Ky,Jb,Jc,Ja],[Jh,Jf,Je,Jb,Jl,Ji,Ja],[Jh,Jf,Je,Jb,Jc,Jj],[Jh,Jf,Je,Jb,Jc,Jj,Ja],[Jh,Jf,Q7,Jb,Jc,Ja],[Jh,Jf,Jk,Jo,Jb,Jg,Ja],[Jh,Jf,Jk,Jb,Jv,Ja],[Jh,Jf,Ju,VL,Jb,Jg,Ja],[Jh,Jf,Ju,Jo,Jb,Jg,Ja],[Jh,Jf,Ju,Jb,Jv,Ja],[Jh,Jf,Ju,Jb,JP,Ja],[Jh,Jf,Ju,Jb,Yb,Ja],[Jh,Jf,Ju,Jb,Ji,Ja],[Jh,Jf,Jd,Jo,Jb,Jl,Jg],[Jh,Jf,JU,Jb,Jg,Ja],[Jh,Jf,Qz,Jb,Jg,Ja],[Jh,Jf,JM,Jb,Jc,Jg],[Jh,Jf,VI,Jb,Jg,Ja],[Jh,Jf,JO,Jb,Jc,Ja],[Jh,Jf,Va,Jb,Jc,Jg],[Jh,Jf,XP,Jc,Jg,Ja],[Jh,Jf,Kn,Jb,Jc,Jg],[Jh,Jf,Kn,Jb,Jc,Jg,Ja],[Jh,Jf,JA,Jb,Jl,Jg,Ja],[Jh,Jf,Jo,Jb,Jl,Jg],[Jh,Jf,Jo,Jb,Jc,Ji,Ja],[Jh,Jf,Jb,J8,Jg,Ja],[Jh,Jf,Jb,Ks,Jg,Ja],[Jh,Jf,Jb,X2,Jg,Ja],[Jh,Jf,Jb,QS,Jc,Jg],[Jh,Jf,Jb,Jl,JP,Ja],[Jh,Jf,Jb,Jl,Ji,Ja],[Jh,Jf,Jb,Jc,K3,Ja],[Jh,Jf,Jb,Jc,Kc,Ja],[Jh,Jf,Jb,Jc,Jj],[Jh,Jf,Jb,Jc,Jj,Ja],[Jh,Jf,Jb,Jc,JQ,Ja],[Jh,Jf,Jb,X7,Jg,Ja],[Jh,Jf,0xf1f3f1f3f0f0f0f0,Jc,Jg,Ja],[Jh,Jf,JH,Jc,Jg,Ja],[Jh,Jf,0xf8f0f8f0faf0faf0,Jc,Jg,Ja],[Jh,Kk,Je,Jb,Jc,Ja],[Jh,Q6,Je,Jb,Jc,Jj],[Jh,Q6,Je,Jb,Jc,Jj,Ja],[Jh,JR,Je,Jb,Jc,Jj],[Jh,Je,Ju,Jo,Jb,Jl,Jg],[Jh,Je,Ju,Jb,Jc,Jj],[Jh,Je,Qe,JM,Jb,Jc,Jg],[Jh,Je,Qe,Jb,Jc,Jg,Ja],[Jh,Je,Qz,Jb,Jl,Jg,Ja],[Jh,Je,JM,Jb,Jl,Jc,Jg],[Jh,Je,J1,Jb,Jc,Ji,Ja],[Jh,Je,Jw,Jb,Jl,Ji,Ja],[Jh,Je,Jw,Jb,Jc,Jj],[Jh,Je,Jw,Jb,Jc,Jj,Ja],[Jh,Je,VN,Jb,Jc,Jj],[Jh,Je,VN,Jb,Jc,Jj,Ja],[Jh,Je,Jo,Jb,Jl,Jc,Ji],[Jh,Je,Jo,Jb,Jc,Jj],[Jh,Je,Jb,Kd,Jc,Jj],[Jh,Je,Jb,Kd,Jc,Jj,Ja],[Jh,Je,Jb,Jl,Jc,Jj],[Jh,Je,Jb,Jc,X6,Ja],[Jh,Je,Jb,Jc,Vi,Ja],[Kw,Jz,Jf,Jb,Jc,Ja],[Kw,Jf,Jk,Jb,Jg,Ja],[Kw,Jf,0xcc00cc00dd00dd00,Jb,Jg,Ja],[Kw,Jf,Jb,Jc,JP,Ja],[Kw,Jf,Jb,Jc,Ji,Ja],[J4,Jz,Jf,Jb,Jc,Ja],[J4,Jf,Jk,Jb,Jg,Ja],[J4,Jf,KX,Jb,Jg,Ja],[J4,Jf,Jb,Jc,JP,Ja],[J4,Jf,Jb,Jc,Ji,Ja],[J4,Je,Jb,Jc,Jj],[Qq,Jp,Jf,Jd,Jb,Ja],[Q0,Jf,Ju,Jd,Jb,Ja],[Kp,Je,Jb,Jc,Jj,Ja],[Jp,Jn,Jf,Jd,Jb,Jg,Ja],[Jp,Jz,Jf,Jd,Jb,Ja],[Jp,Jm,Jf,Jd,Jb,Jg,Ja],[Jp,Jx,Jf,Jd,Jb,Jg,Ja],[Jp,JN,Jf,Jd,Jb,Jg,Ja],[Jp,Jf,Jd,Jo,Jb,Jg,Ja],[Jp,Jf,Jd,Jb,JT,Jg,Ja],[Jp,Jf,Jd,Jb,Jv,Ja],[Jp,Jf,JA,Jb,Jg,Ja],[Jp,Jf,Jb,Ji,Ja],[Jp,Je,Jo,Jb,Jc,Ji,Ja],[Jp,Je,Jb,Jc,Jj],[Jp,Je,Jb,Jc,Jj,Ja],[Jp,Je,Jb,Jc,JQ,Ja],[Qr,Jf,Jd,Jb,Jg,Ja],[K9,Jf,Jd,Jb,Jg,Ja],[K9,Je,Jb,Jc,Ji,Ja],[0x3b333b330a000a00,Jf,Jb,Jc,Jg,Ja],[Qs,Jf,Jd,Jb,Jc,Ji,Ja],[0x50507070f0f0f0f0,Je,Jd,Jb,Jc,Jj,Ja],[Qa,Jf,Jk,Jd,Jb,Jg,Ja],[Qa,Jf,Jd,Jb,Jc,Ji,Ja],[Qa,Je,Jd,Jb,Jc,Ji,Ja],[Jn,Jz,Jf,Jk,Jd,Jb,Ja],[Jn,Jz,Jk,Jd,Jb,Ja],[Jn,Jz,Js,Jb,Jc,Ja],[Jn,Jz,Jd,Jo,Jc,Ja],[Jn,Jz,Jd,Jb,Jl,Ja],[Jn,Jz,Jd,J2,Jc,Ja],[Jn,JB,Jf,Jd,Jb,Jc,Ja],[Jn,JB,Je,Jd,Jb,Jc,Ja],[Jn,JB,Jd,Jb,Jc,Ja],[Jn,Jm,Jk,Jd,Jb,Jg,Ja],[Jn,Jm,Jd,Jb,Jl,Jg],[Jn,Jm,Jd,Jb,Jc,Ji,Ja],[Jn,JN,Jk,Jd,Jb,Jg,Ja],[Jn,JN,Jd,Jb,Jc,Ji,Ja],[Jn,Jf,Jk,Jd,Jo,Jg,Ja],[Jn,Jf,Jk,Jd,Jb,Jv,Ja],[Jn,Jf,Jk,JA,Jb,Jg,Ja],[Jn,Jf,Jk,Jb,Ji,Ja],[Jn,Jf,Ju,Jd,Jb,Jg,Ja],[Jn,Jf,Jd,JU,Jg,Ja],[Jn,Jf,Jd,JO,Jb,Jc,Ja],[Jn,Jf,Jd,Jo,Jc,Ji,Ja],[Jn,Jf,Jd,Jb,Jl,Ji,Ja],[Jn,Jf,Jd,Jb,Jc,Jj,Ja],[Jn,Jf,Jd,Jb,Jc,JQ,Ja],[Jn,Jf,Jd,Ks,Jg,Ja],[Jn,Kx,Jd,Jb,Jc,Ja],[Jn,Ky,Jd,Jb,Jc,Ja],[Jn,JR,Jd,Jb,Jc,Ji,Ja],[Jn,Je,Jd,Jo,Jc,Ji,Ja],[Jn,Je,Jd,Jb,Jl,Ji,Ja],[Jn,Je,Jd,Jb,Jc,Jj,Ja],[Jn,Jd,JO,Jb,Jc,Ja],[Jn,Jd,Kn,Jb,Jc,Jg,Ja],[Jn,Jd,JA,Jo,Jc,Jg,Ja],[Jn,Jd,JA,Jb,Jl,Jg,Ja],[KU,Jf,Jk,Jd,Jb,Jg,Ja],[KU,Jf,Jd,Jb,Jc,Ji,Ja],[KU,Je,Jd,Jb,Jc,Ji,Ja],[Xr,Jz,Jd,Jb,Jc,Ja],[JS,Jd,Jb,Jc,KK,Ja],[Q1,Jf,Jd,Jb,Ji,Ja],[0x55f055f050f050f0,Jd,Jb,Jl,Jg,Ja],[KV,Jm,Jf,Jk,Jd,Jb,Ja],[KV,Jm,Jf,Jd,Jb,Jl],[KV,Jr,Jf,Jd,Jc,Ja],[KV,Jf,Jd,JH,Jc,Ja],[0x55ff000050f00000,J0,Jd,Jb,Jc,Ja],[Jz,Jm,Jf,Jk,Jd,Jb,Ja],[Jz,Jm,Jf,Jd,Jb,Jl],[Jz,J0,Jd,Jb,Jc,Ja],[Jz,Jx,Jk,Jd,Jb,Ja],[Jz,Jx,Js,Jb,Jc,Ja],[Jz,Jx,Jd,Jb,Jl,Ja],[Jz,Jx,Jd,Jc,Ja,JG],[Jz,Jr,Jf,Jd,Jc,Ja],[Jz,Jf,Jk,Jd,Jo,Jb,Ja],[Jz,Jf,Jk,Jd,Jb,Ja,JK],[Jz,Jf,Jk,JA,Jb,Ja],[Jz,Jf,Ju,Jd,Jb,Ja],[Jz,Jf,Js,Jb,Jl,Ja],[Jz,Jf,Jd,JU,Jb,Ja],[Jz,Jf,Jd,Jb,Ks,Ja],[Jz,Jf,Jd,Jb,Jl,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 409) (nx := stop_x_5) (decHints stop_P 2136 [0xdf0525f1df5f22df,0x622e1df1e1df52f1,0xfaafcb6450cde1df,0x0f10fbaf11fd1fb0,0x131fb0c0f40f11fc,0x61f80df90f3121f3,0x690f31f20671df6b,0x206b622f00f5266b,0xba0f90f30f1fbc1f,0xbc1f01fba0f00f0f,0xdf4db02502af1dfc,0xdb2b42bf1df462d1,0xb11fa0f0ce1df6b4,0xfc60dfd1f40422fd,0x2043b0f40fb0f110,0xf3130f31f21f56b0,0x60df41f30347b1c0,0x0c0f350fb0f1e1fc,0x2012df01050f40f1,0x0f6b60c0660f0c8d,0xd608d608d260610d,0x21e0f8c06068dcc8,0x70f51f45fb7fa2f0,0xc7f0264f0292f92f,0xf61f07bfe0f6b0eb,0xf8c10254f0406b55,0x2df51f61fe7f502d,0x2070fd7f65fe7f02,0x4f55f0245f0292f0,0x0f60613b020254f4,0x85f1075f75f26b0e,0x3ff8fb2f66f13fdb,0x08f81f4bf12fd2f4,0xcbf4f62ff1f2f7f0,0x6cb93f821df74f02,0xfc3f72026e6f40ec,0x0227f4283f1c2fe2,0x84ff0fd3fc2ff1f4,0x2cb0cb2cb0cb6c2f,0x5f4ef1df2ec5d1df,0xb2f008f46d2f0609,0xb24284fe2f04e2f2,0xf8bf4646746284fc,0xb9ba5f4cb04046a5,0xf3228f30b2a1df30,0x1df3fbbc1df3fb18,0x8f3fb3460df3fb9c,0x02df91fb37c3fb12,0x4627b3937b03913d,0x0b2a1df3130b7260,0xb9c1df313432b5f3,0xfbb5f3fb3460df3f,0x9091236432b1fb13,0x8c04525454019361,0xf2b41db08afbc0df,0x21dc0dfc5f2b3bc5,0x641df33f418b7b8b,0x2026af5ec0df91f2,0x05055e1df44e1df0,0x2df9af11f0ec0df5,0x8fa02df202df6b31,0x01ac9bd22df09af3,0x1baf980dfaaf3031,0xf202df512df21616,0x020caf58f6b10748,0xf3b037b3b032d52d,0x7b68f94f3b94f0c8,0xf04b1df3019307cf,0xdf78fe5fd5fc9fe5,0x08d1dfdafd5f5191,0xf3bdafe5f02b03b6,0x33b4a4ff2f3b4094,0x78f02003f3b03b30,0x2f3bf5f51f0a4f3b,0xfa4f3b0203b03f0f,0x68f3bf2f70f06d0d,0x0f5f3b92f03b03b0,0xb4013f4003f3b8af,0x3f3b44f8b13b4013,0xb150ab150ab18b41,0xdd1df0612df2021a,0x2dfe22df088fb4f5,0x0b40b52123151292,0x0b9b0b37b4632f05,0xf32ffb7cfb6dc4f4,0xbc5200b6fb136dc4,0x6520c40df607af0b,0x0b421231607af0b0,0x91f241df441df7af,0xdf10b5106f0b142c,0x0b10b50b722df7e0,0x1df0b303fb303151,0xb0459e0df0b91fb4,0x450dfa3f15f63039,0xb6450df42f02c16f,0x26f450dfa8f2c060,0x205b4f0712df5476,0x303e3f50360350ab,0x043ba1df660df030,0xb03be60df03b0204,0xf3b2b46f3b13b033,0x23fb2fb8f46ffe0d,0x3532b15db456f23f,0xf21930105163032b,0x5046b3b0245faf33,0xf286f072f0b0ab04,0x2626240266bf2676,0x26276f1421d6f240,0x41641626ff1df29b,0xf0bf10b0ab146146,0x12ec72624202ec52,0xf1fb146146252f12,0x96ffb1fb7c502f02,0x9b96fa6f159b0b9b,0x52f51bf10b9b202f,0xf0660dfa6f1fb6d0,0x0df0471f1660df71,0xb1271fc8f051fba6,0xfb1fb7cfb7cfb7cf,0xc24164159b1bf0bf,0x4159b4549b461617,0x6106d06d4164159b,0x7026261051641641,0x00cd60df9b2622bf,0xe8f8c1f12df00c9b,0x7b37b0404bc2bc20,0x3bfa61dfd2f0ab13,0x402020204907b43f,0x0df20602a8f61310,0x30df20606216f6c3,0xf42f121f6f226f1c,0x12f6ecf56232c30d,0x06062f651e4f23bf,0x508f400b63f010b4,0x9b0b4f50df273f01,0x40df452f53fb6f0b,0x43205f3f1f76f0b9,0x3f12f2c6f0d91df3,0xf662f5bf12cb81f5,0x7c0c1dffb04605f4,0x0bfc6fe40df63ffb,0x86f73fe40dfb6ffb,0x5f3e40df313fbf7f,0xfb74f1fb15bffb10,0x1df2640941e40df3,0x3f12f4bf60f8f65d,0x693fcb1361303628,0x8d06060206b37f60,0x6f4f1662ff21dfcb,0xf272f600c6293f04,0x04bc2bc2bf60dfd6,0x4bc2be2f02095f94,0x246bc20620264bc2,0xfcb2ec0462026409,0x030630361b3f2be6,0xfa3f15f0cf1df263,0x505030fb030302f6,0x5124145602c50214,0xdf43c2f12bd30df4,0xb07b030c3fb3fdf1,0x42323172bf212b67,0xf42b3f53f4e4f202,0x206300cbc237bc27,0xb26b09f643f06e6f,0xf1df2cb07f261f06,0xc3f81f4612f19f0e,0xff1df20227f417f0,0x043107b104642461,0x821df062062f6203,0x60126108d606b062,0x320e6f2040284f60,0x020f0fd3f43433b0,0xf55f02e0fe21df6b,0xb02f0f13f4d3f229,0x3f58f06b16b0caf6,0x8d254f01d3f4c3fb,0x6b29fbc0df007f6b,0x27f493f04640b17f,0xbf2075f24f0f0d3f,0xf50df4bc24610c06,0x604f07030264bc74,0xf08b04bc24618c04,0x4f1df430264bc5a5,0xdf8bf08bf404618c,0x91f141df85f8c131,0x9b49bf2ec1151df2,0x331df27140002df2,0x4126d0dfabf65f8d,0x91fabcbfbbf041df,0xdf291f2c30df136f,0xf2931df0cf91f741,0xf7af21c30dfbbfdb,0x9f0b91fd31df541d,0xdfdbf91f2841df13,0xbf91f2b41df15c31,0x120fe41df2b1cf5f,0xf291f341dfc41df4,0x5c40df242151df91,0x88f931df29bf57af,0xdf7af941dfa41df5,0x46f06f49e0df2c41,0x41dfc31df2ec2c5f,0x4fbfebfcbfec0dfe,0x51df794f41cf239f,0x4b8f2cf1cff41df0,0x6b27f41df27dc0df,0x051df274d7f351df,0x151df27268f2cfcb,0xdf451df0c551df41,0x4751df08c0404651,0x851df4751df8b08c,0x1df49f49ffb0cb19,0x1dfd61df096ab066,0xb7bab3cf0bbfabc6,0xcf01f61df7b3ab1a,0xb3157f37b3380df3,0x1b51df51605ab13a,0x06ab6650df55cf05,0xff51dfb61df4cfab,0x01059fd5f061df3b,0x0502f47f37b4369f,0xdf561df47f69f4cf,0x25f3cf85561df261,0xfab5ab8bab961df0,0xab0505ab6d1df449,0x69f561dff51df5cf,0x1df06cfe5f25fcbf,0xdf5ab0363e3f03a6,0x7f59f25f061df661,0xf6cf4cf7d1df4ab4,0x1961dfd51df78f43,0x101b7b67bb51df05,0x167b3480dfc61df3,0x150c12df47b3ab10,0xdf5e61df0d61dfab,0x1316103ab57f0f61,0xc8d06b106079f79f,0x1891df3a1df64515,0xfa9f9b0b371df00b,0x2df37c9b30b3e91d,0x37c37c1c1df37cd0,0x22df309c0df371df,0x3037b9303bc1df0c,0x9b8cf021991df601,0x613037b93532350b,0x5190f0dbf506f9f0,0x192d312d3515ab51,0x37c2c1dffb307cf3,0xfad1df3d70df8cf1,0x0451df210b63af3c,0xcf1df06931df5602,0xbc30321232120206,0x002d15151b51df06]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[Jz,Jf,Jd,Jb,KB,Ja],[Jz,Jf,Jd,Jb,QU,Ja],[Jz,Jf,Jd,Jb,J3,Ja],[Jz,Jf,Jd,JH,Jc,Ja],[Jz,Jf,J9,Jb,Jc,Ja],[Jz,KW,Jd,Jb,Jc,Ja],[Jz,Jd,JA,Jb,Jc,Ja,JK],[0x55ff00005fff0000,Kj,Jd,Jb,J3,Ja],[0x55ff0000f5fff0f0,Jf,Jd,Jb,Jc,Ja],[JX,Jm,Jf,Jd,Jb,Jc,Ja],[JX,Jm,Je,Jd,Jb,Jc,Ja],[JX,Jf,Je,Jd,Jb,Jc,Ja],[JX,Jf,Jd,Jb,Jc,Ja],[JX,Je,Jd,Jb,Jc,Ja],[Qt,Jf,Jd,Jb,Jc,Ja],[JB,Jm,Jf,Jd,Jb,Jc,Ja],[JB,Jm,Je,Jd,Jb,Jc,Ja],[JB,Jx,Jd,Jb,Jc,Ja],[JB,JE,Jd,Jb,Jc,Ja],[JB,Jf,Jk,Jb,Ja],[JB,Jf,Jd,Jo,Jb,Jc,Ja],[JB,Jf,Jd,Jb,JT,Jc,Ja],[JB,Jf,Jd,Jb,Jl,Ja],[JB,Jf,Jd,Jb,Jc,Ja,JK],[JB,Jf,Jd,Jb,Jc,Ja,JG],[JB,Je,Jd,Jo,Jb,Jc,Ja],[JB,Je,Jd,Jb,Jc,Ja,JK],[Qu,Jf,Jd,Jb,Jc,Ja],[Qu,Je,Jd,Jb,Jc,Ja],[Jm,Jx,Jk,Jd,Jb,Jg,Ja],[Jm,Jx,Jd,Jb,Jl,Jg],[Jm,Jx,Jd,Jb,Jc,Ji,Ja],[Jm,Jr,Jf,Jk,Jd,Jg,Ja],[Jm,Jr,Jf,Jd,Jl,Jg],[Jm,Jr,Jf,Jd,Jc,Ji,Ja],[Jm,Jr,Je,Jd,Jc,Ji,Ja],[Jm,JE,Jd,Jb,Jc,Ji,Ja],[Jm,Jf,Kx,Jd,Jb,Jc],[Jm,Jf,Jk,Jd,Jb,Jv,Ja],[Jm,Jf,Jk,Jd,JH,Jg,Ja],[Jm,Jf,Jk,JA,Jb,Jg,Ja],[Jm,Jf,Jk,Jb,Ji,Ja],[Jm,Jf,Ju,Jd,Jb,Jg,Ja],[Jm,Jf,Js,Jb,Jl,Jg],[Jm,Jf,Jd,QL,Jb,Jc,Ja],[Jm,Jf,Jd,JO,Jb,Jc,Ja],[Jm,Jf,Jd,Jb,Jl,Jv],[Jm,Jf,Jd,Jb,Jl,JP],[Jm,Jf,Jd,Jb,Jl,Ji],[Jm,Jf,Jd,Jb,Jl,Ji,Ja],[Jm,Jf,Jd,Jb,Jc,K3],[Jm,Jf,Jd,Jb,Jc,Jj,Ja],[Jm,Jf,Jd,Jb,Jc,JQ,Ja],[Jm,Jf,Jd,JH,Jl,Jg],[Jm,Jf,Jd,JH,Jc,Ji,Ja],[Jm,Ky,Jd,Jb,Jc,Ja],[Jm,Je,Jd,Jb,Jc,K3],[Jm,Je,Jd,Jb,Jc,Jj,Ja],[Jm,Je,Jd,JH,Jc,Ji,Ja],[Jm,Jd,Jb,Jl,QT,Jg],[Jm,Jd,Jb,Jc,Kc,Ja],[J0,Jx,Jd,Jc,Jg,Ja],[J0,Jf,Jk,Jd,Jb,Jg,Ja],[J0,Jf,Jd,Jb,Jc,Ji,Ja],[J0,Jk,Jd,Jb,Jg,Ja],[J0,Jd,Jb,Jc,JP,Ja],[J0,Jd,Jb,Jc,Ji,Ja],[Xu,Jr,Jf,Jd,Jg,Ja],[Xv,Jr,Jf,Jd,Jc,Ja],[Q2,Jf,Jd,Jb,Jc,Ja],[Q2,Je,Jd,Jb,Jc,Ja],[Kl,Jf,Jk,Jd,Jb,Jg,Ja],[Kl,Jf,Js,Jb,Jc,Jg],[Kl,Jf,Jd,Jb,Jl,Jg],[Kl,Jf,Jd,Jb,Jc,Ji,Ja],[Kl,Je,Js,Jb,Jc,Jg],[Kl,Je,Jd,Jb,Jc,Ji,Ja],[KH,Jf,Jd,Jc,Jg,Ja],[Jx,Jf,Jk,Jd,Jg,Ja,JG],[Jx,Jf,Jk,Jb,Ji,Ja],[Jx,Jf,Jd,Jb,Jc,Jj,Ja],[Jx,Jf,Jd,Jc,Ji,Ja,JG],[Jx,Kx,Jd,Jb,Jc,Ja],[Jx,Ky,Jd,Jb,Jc,Ja],[Jx,Je,Jd,Jb,Jc,Jj,Ja],[Jx,Jd,JO,Jb,Jc,Ja],[Jr,Jf,Je,Jd,Jc,Ji,Ja],[Jr,Jf,Jk,Jd,Jb,Jg,Ja],[Jr,Jf,Jk,Jd,Jg,Ja],[Jr,Jf,Js,Jc,Jg,Ja],[Jr,Jf,Jd,VK,Jc,Jg,Ja],[Jr,Jf,Jd,JA,Jc,Jg,Ja],[Jr,Jf,Jd,Jb,Jc,Ji,Ja],[Jr,Jf,Jd,Jl,Jg,Ja],[Jr,Jf,Jd,Jc,Jv,Ja],[Jr,Jf,Jd,Jc,X9,Ja],[Jr,Jf,Jd,Jc,JP,Ja],[Jr,Jf,Jd,Jc,Ji,Ja],[Jr,Je,Js,Jc,Jg,Ja],[Jr,Je,Jd,VK,Jc,Jg,Ja],[Jr,Je,Jd,JA,Jc,Jg,Ja],[Jr,Je,Jd,Jb,Jc,Ji,Ja],[Jr,Je,Jd,Jc,X9,Ja],[Jr,Je,Jd,Jc,JP,Ja],[Jr,Je,Jd,Jc,Ji,Ja],[0xa000ffffa000a000,Jf,Jd,Jb,Jc,Ja],[JE,Jf,Jd,Jb,Jc,Jj,Ja],[JE,Q6,Jd,Jb,Jc,Jj,Ja],[JN,Jf,Jk,Jb,Ji,Ja],[JN,Jf,Jd,Jb,Jc,Jj,Ja],[JN,Ky,Jd,Jb,Jc,Ja],[JN,Je,Jd,Jb,Jc,Jj,Ja],[JN,Jd,Jb,Jc,Kc,Ja],[Kj,Qx,Jd,Jb,Jg,Ja],[Kj,Jk,Jd,Jb,Jg,Ja],[Kj,Jd,Jb,J3,0xffffaa00ffffa000,Ja],[Kj,Jd,Jb,J3,Ji,Ja],[Kj,Jd,Jb,Jc,Ji,Ja],[Jf,Qb,Jk,Jd,Jb,Jg,Ja],[Jf,Qb,Jd,Jb,Jc,Ji,Ja],[Jf,Qc,Jd,Jb,Jc,Ja],[Jf,Kx,Jk,Jd,Jb,Ja],[Jf,Kx,Js,Jb,Jc,Ja],[Jf,Kx,Jd,Jb,Jl,Ja],[Jf,Kx,Jd,Jb,Jc,JK],[Jf,0xaa00ffff8800cccc,Jd,Jb,Jc,Ja],[Jf,0xaa00ffffa000f0f0,Jd,Jb,Jc,Ja],[Jf,Ky,Jd,Jb,Jl,Ja],[Jf,JR,Jd,Jb,Jc,Jj,Ja],[Jf,Je,Ju,Jb,Ji,Ja],[Jf,Je,Jd,Jb,Jl,Jj,Ja],[Jf,Je,Jd,Jb,Jc,KK,Ja],[Jf,Je,Jd,Jb,Jc,VW,Ja],[Jf,Je,Jd,Jb,Jc,JI,Ja],[Jf,Kr,Jk,Jd,Jb,Jg,Ja],[Jf,Kr,Jd,Jb,Jc,Ji,Ja],[Jf,KW,Jk,Jd,Jb,Jg,Ja],[Jf,KW,Jd,Jb,Jc,Ji,Ja],[Jf,Qw,Jk,Jb,Jg,Ja],[Jf,Qw,Ju,Jb,Jg,Ja],[Jf,Jk,Jd,Jo,Jb,Jv,Ja],[Jf,Jk,Jd,Jo,JT,Jg,Ja],[Jf,Jk,Jd,KA,Jb,Jg,Ja],[Jf,Jk,Jd,KA,Jg,Ja],[Jf,Jk,Jd,QP,Jb,Jg,Ja],[Jf,Jk,Jd,Jb,QR,Jg,Ja],[Jf,Jk,Jd,Jb,Vd,Jg,Ja],[Jf,Jk,Jd,Jb,Qf,Jg,Ja],[Jf,Jk,Jd,Jb,Kc,Ja],[Jf,Jk,Jd,QQ,Jg,Ja],[Jf,Jk,Jd,JH,Jg,Ja],[Jf,Jk,K0,Jb,Jg,Ja],[Jf,Jk,J9,Jb,Jg,Ja],[Jf,Jk,J5,Jb,Jg,Ja],[Jf,Jk,JO,Jb,Ja],[Jf,Jk,QN,Jb,Jg,Ja],[Jf,Jk,Kn,Jb,Jg,Ja],[Jf,Jk,VM,Jb,Jg,Ja],[Jf,Jk,JA,Jo,Jb,Jg,Ja],[Jf,Jk,JA,Jb,Jv,Ja],[Jf,Jk,JA,Jb,Jg,Ja,JK],[Jf,Jk,Jo,Jb,Ji,Ja],[Jf,Jk,Jb,JT,Ji,Ja],[Jf,Jk,Jb,Jj,Ja],[Jf,Jk,Jb,JQ,Ja],[Jf,Jk,Jb,Ji,Ja,JK],[Jf,Jk,Jb,Ji,Ja,JG],[Jf,KX,Jd,Jb,Jg,Ja],[Jf,KI,Jd,Jb,Jg,Ja],[Jf,KI,K0,Jb,Jg,Ja],[Jf,KI,Kz,Jb,Jg,Ja],[Jf,KY,Jd,Jb,Jg,Ja],[Jf,KY,J9,Jb,Jg,Ja],[Jf,KZ,Jd,Jb,Jg,Ja],[Jf,Ju,Jd,Jo,Jb,Jg,Ja],[Jf,Ju,Jd,Jb,Jv,Ja],[Jf,Ju,JA,Jb,Jg,Ja],[Jf,Ju,Jb,Ji,Ja],[Jf,Js,Jb,J8,Jg,Ja],[Jf,Js,Jb,Jc,Kc,Ja],[Jf,Js,JH,Jc,Jg,Ja],[Jf,Jd,Ke,Jb,Jg,Ja],[Jf,Jd,Qe,Jb,Jg,Ja],[Jf,Jd,XL,Jb,Jg,Ja],[Jf,Jd,JU,Jb,Jv,Ja],[Jf,Jd,JU,JT,Jg,Ja],[Jf,Jd,JU,Jg,Ja,JG],[Jf,Jd,Qz,Jb,Jg,Ja],[Jf,Jd,JM,Jb,Jc,Jv],[Jf,Jd,Kf,Jb,Jc,Ja],[Jf,Jd,JO,Jo,Jb,Jc,Ja],[Jf,Jd,JO,Jb,Jl,Ja],[Jf,Jd,JO,Jb,Jc,Ja,JK],[Jf,Jd,Va,Jb,Jl,Jg],[Jf,Jd,XP,Jc,Jg,Ja],[Jf,Jd,XQ,Jb,Jg,Ja],[Jf,Jd,Kn,Jb,Jc,Jv,Ja],[Jf,Jd,JA,QB,Jb,Jc,Ja],[Jf,Jd,JA,Jb,Jl,Jv,Ja],[Jf,Jd,0xeeccffffcccccccc,Jb,Jc,Ja],[Jf,Jd,Jo,Jb,Jl,Ji,Ja],[Jf,Jd,Jo,Jb,Jc,Jj,Ja],[Jf,Jd,Jo,Jb,Jc,JQ,Ja],[Jf,Jd,Jo,JT,Jc,Ji,Ja],[Jf,Jd,QO,Jb,Jc,Ji,Ja],[Jf,Jd,KA,Jb,Jc,Ji,Ja],[Jf,Jd,KA,Jc,Ji,Ja],[Jf,Jd,QP,Jb,Jc,Ji,Ja],[Jf,Jd,Jb,XY,Jg,Ja],[Jf,Jd,Jb,J8,Ji,Ja],[Jf,Jd,Jb,Vc,Jc,Ji,Ja],[Jf,Jd,Jb,VR,Jc,Ja],[Jf,Jd,Jb,QR,Jl,Jg],[Jf,Jd,Jb,QR,Jc,Ji,Ja],[Jf,Jd,Jb,Vd,Jc,Ji,Ja],[Jf,Jd,Jb,Qf,Jc,Ji,Ja],[Jf,Jd,Jb,JT,Jl,Ji,Ja],[Jf,Jd,Jb,JT,Jc,Jj,Ja],[Jf,Jd,Jb,X0,Jg,Ja],[Jf,Jd,Jb,X1,Jg,Ja],[Jf,Jd,Jb,Ks,Jv,Ja],[Jf,Jd,Jb,Kd,Jj,Ja],[Jf,Jd,Jb,X5,JQ,Ja],[Jf,Jd,Jb,Jl,K3,Ja],[Jf,Jd,Jb,Jl,Kc,Ja],[Jf,Jd,Jb,Jl,JP,JK],[Jf,Jd,Jb,Jl,Jj,Ja],[Jf,Jd,Jb,Jl,JQ,Ja],[Jf,Jd,Jb,Jl,Ji,JK],[Jf,Jd,Jb,KB,JP,Ja],[Jf,Jd,Jb,KB,Ji,Ja],[Jf,Jd,Jb,K2,Ji,Ja],[Jf,Jd,Jb,J3,JP,Ja],[Jf,Jd,Jb,J3,Ji,Ja],[Jf,Jd,Jb,Jc,0xffff0a000a000a00,Ja],[Jf,Jd,Jb,Jc,0xffff220022002200,Ja],[Jf,Jd,Jb,Jc,0xffffa000a000a000,Ja],[Jf,Jd,Jb,Jc,K3,JK],[Jf,Jd,Jb,Jc,0xffffaa000f0f0a00,Ja],[Jf,Jd,Jb,Jc,0xffffaa00f0f0a000,Ja],[Jf,Jd,Jb,Jc,Jj,JI,Ja],[Jf,Jd,Jb,Jc,Jj,Qj,Ja],[Jf,Jd,Jb,Jc,Jj,JG],[Jf,Jd,Jb,Jc,KK,Ja],[Jf,Jd,Jb,Jc,VV,Ja],[Jf,Jd,Jb,Jc,Yd,Ja],[Jf,Jd,Jb,Jc,VW,Ja],[Jf,Jd,Jb,Jc,Vj,Ja],[Jf,Jd,Jb,Jc,JI,Ja],[Jf,Jd,Jb,Jc,Vm,Ja],[Jf,Jd,Jb,VT,Jg,Ja],[Jf,Jd,QQ,Jc,Ji,Ja],[Jf,Jd,JH,Jl,Jg,Ja],[Jf,Jd,JH,Jc,Jv,Ja],[Jf,Jd,JH,Jc,JP,Ja],[Jf,Jd,JH,Jc,Ji,Ja],[Jf,K0,Jb,Jc,Ji,Ja],[Jf,K0,Jb,Jc,Yf,Ja],[Jf,Kz,Jb,Jc,Ji,Ja],[Jf,Kz,Jb,Jc,Vk,Ja],[Jf,J9,Jb,Jc,JP,Ja],[Jf,J9,Jb,Jc,Ji,Ja],[Jf,J9,Jb,Jc,Vl,Ja],[Jf,Ke,J5,Jb,Jg,Ja],[Jf,0xcecccecc00000000,Jb,Jc,Jg,Ja],[Jf,0xcecccecc0a000a00,Jb,Jc,Jg,Ja],[Jf,J5,Jb,Jl,Jg,Ja],[Jf,J5,Jb,Jc,Jv,Ja],[Jf,J5,Jb,Jc,Ji,Ja],[Jf,J5,Jb,Jc,QV,Ja],[Jf,Km,Jb,Jc,Ji,Ja],[Jf,JU,JA,Jb,Jg,Ja],[Jf,JO,JA,Jb,Jc,Ja],[Qb,Je,Jd,Jb,Jc,Ji,Ja],[Qc,Je,Jd,Jb,Jc,Ja],[0xaa22aa22a222a222,Jd,Jb,J3,Jg,Ja],[0xaaaa8a8a0a0a0a0a,Je,Jd,Jb,Jc,Jj,Ja],[VE,Jd,Jb,Jc,Jj,Ja],[QK,Jk,Jb,Jc,Ji,Ja],[Je,Kr,Jd,Jb,Jc,Ji,Ja],[Je,Qx,Jb,J3,Ji,Ja],[Je,Jk,Jo,Jb,Jc,Jj,Ja],[Je,Jk,Jo,Jb,Jc,JQ,Ja],[Je,Jk,Jb,J3,Ji,Ja],[Je,Jk,Jb,Jc,Jj,Qj,Ja],[Je,Jk,Jb,Jc,Jj,JG],[Je,Jk,Jb,Jc,KK,Ja],[Je,Jk,Jb,Jc,Vj,Ja],[Je,KX,Jb,Jc,Ji,Ja],[Je,KI,Jb,Jc,Ji,Ja],[Je,KI,Jb,Jc,Vk,Ja],[Je,KY,Jb,Jc,Ji,Ja],[Je,KY,Jb,Jc,Vl,Ja],[Je,KZ,Jb,Jc,Ji,Ja],[Je,Ju,Jo,Jb,Jc,Ji,Ja],[Je,Ju,Jb,Jl,Ji,Ja],[Je,Ju,Jb,Jc,Jj,Ja],[Je,Ju,Jb,Jc,JQ,Ja],[Je,Ju,Jb,Jc,Ye,Ja],[Je,Js,JM,Jb,Jc,Jv],[Je,Jd,Qe,JM,Jb,Jc,Jv],[Je,Jd,JM,Jb,Jl,Jc,Jv],[Je,Jd,JM,Jb,Jc,Jj],[Je,Jd,JM,Jb,Jc,Jj,Ja],[Je,Jd,J1,Jb,Jc,Jj,Ja],[Je,Jd,J1,Jb,Jc,JQ,Ja],[Je,Jd,Jw,Jb,Kd,Jj,Ja],[Je,Jd,Jw,Jb,Jl,Jj,Ja],[Je,Jd,Jw,Jb,Jl,JQ,Ja],[Je,Jd,Jw,Jb,Jc,KK,Ja],[Je,Jd,Jw,Jc,Jj,Qj,Ja],[Je,Jd,Jw,Jc,Jj,JG],[Je,Jd,KO,Jb,Jc,Jj,Ja],[Je,Jd,Jo,Jb,Jc,Vi,Ja],[Je,Jd,Jb,J8,Jc,Jj,Ja],[Je,Jd,Jb,Kd,Jc,Jj,JG],[Je,Jd,Jb,Vf,Jc,Jj,Ja],[Je,Jd,Jb,Qh,Jc,Jj,Ja],[Je,Jd,Jb,Qh,Jj,Ja],[Je,Jd,Jb,Jl,JP,JK],[Je,Jd,Jb,Jc,K3,JK],[Je,Jd,Jb,Jc,Jj,0xffffcece0a0a0a0a,Ja],[Je,Jd,Jb,Jc,Jj,0xffffcfcc0f000f00,Ja],[Je,Jd,Jb,Jc,Jj,JI,Ja],[Je,Jd,Jb,Jc,Jj,Yh,Ja],[Je,Jd,Jb,Jc,JI,Ja],[Je,Jd,J2,Jc,KK,Ja],[Je,0xccccffccffccffcc,Jb,Jc,Jj,Ja],[Je,Ke,Jb,Jc,Ji,Ja],[Je,XK,Jb,Jc,Ji,Ja],[Je,Km,Jb,Jc,Jj,Ja],[Js,0xe000e000a000a000,KN,Jb,Jg,Ja],[Js,0xee00ee0000000000,KN,Jb,Jg,Ja],[Jd,XR,JA,Jb,Jg,Ja,JK],[Jd,JA,KA,Jb,Jc,Jg,Ja],[Jd,JA,KA,Jc,Jg,Ja],[Jd,JA,QP,Jb,Jc,Jg,Ja],[Jd,JA,Jb,Qf,Jc,Jg,Ja],[Jd,JA,Jb,Jl,Jg,JK],[Jd,JA,Jb,Jc,Kc,Ja],[Jd,Jb,Qf,Jc,JP,Ja],[Jd,Jb,JT,Jc,Kc,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 409) (nx := stop_x_5) (decHints stop_P 1889 [0x5106bc32151f22df,0x1039106bc3039303,0x615c1039512e22df,0xb8db71dfbcffcf61,0xdf0b6971df871df6,0x0c6b8d0cc71df181,0x67f6b8d4cf9cf66b,0x2f0b8dacf689f12f,0x81df0bd51df60b06,0x1df99f66b381df62,0xcf066b5581df2098,0xdf6781df5ab9cf6c,0x050acf62d500f881,0x667f6b66b66b2c1f,0xf781df623d1df66b,0xfdcff51df5cfc81d,0x1dfb81dfebf2581d,0x1df061dfdaf22fe8,0xdf89f72c81dfabb8,0x0b5ce4f5259f54d1,0x1df881df66b56dcf,0xb00b5c562e81df68,0x56291df261df52c6,0xcf05377f0160d66b,0x1df32ffb7c0577f9,0xfb3fbc4f3591df37,0x6f691df791df328f,0x591dfb71dffb7c09,0xcf1c71dffb0691df,0xf2bb1df02161313a,0x0fb06d1b91df3a1d,0x50bdb1df0c91df6d,0xf1df0c91df49f0b4,0xfb1dfeb1df591df3,0x9f77f567f0b871df,0x9f0b4545581df0b6,0xdf0b0c1df0a91df3,0xb00b530b32351d91,0xdf891df0b1c1df06,0x1df22c1df06b0e91,0xdfa9f9b30b9b3599,0xf1a1df459b3230a1,0xb47f50b971df691d,0xf0b489f0afe02df0,0x50df9b323f91df53,0xcf06b7c1dff02dff,0xdff91df81fa91dff,0x30a1dfb91df0b8c1,0xa6f1a1df6a1df38b,0x1dfc91dfbcf8b0fb,0xf50df619c1df361a,0xf029bbc2a1df30b1,0x1dffbf4f8b6bac1d,0x9b3791df6a1df018,0xf36cc22df304518f,0xa9f39b3370df3a1d,0xfd80df7a1df3039b,0x1df49020371f8a1d,0xa1df06b9a1df097a,0x1df049a1df681df8,0x93034aa1df8b497a,0xdf481df8a1df0393,0x3fb31404aa1df660,0x7c3c1df37c1ca1df,0xc6b03da1df670df3,0x1655c6b560b1df55,0x31b1dfa60df0fb02,0xb1df06b0fb53232d,0x0df6bfb532b1df51,0xf37cf03933b1dfa6,0x3c8fc9fe80df4b1d,0xb5e9f7a1df4b1df0,0x51b1df40b1df69da,0x31df9d77f781df60,0xb02df0d9fa0fe9fc,0xf6d9f9cf2b1df46b,0x1df881dfc9f08b1d,0x1606038b1dfe9f8a,0xdf16b322df160616,0xab1df0f9f50503b1,0x01ccf460df2d521f,0xdffb5c1dfeb1df02,0xbdb1df7cda1dfcb1,0x3ffb1dfd31df8cff,0xdf3fb31fb3bb1df6,0xb1df7cfb4c1dfcb1,0xb3eb1df6b027cfbd,0xfb05fb6f31bf0aff,0xdfbb1df31b5f3fb3,0x7c37c37c8c1df570,0xfb3fb7c3771dffb3,0x81dffb7cb9fca1df,0xc1df0afc6ffb1df9,0x01460df31fb1fb37,0xfa1dffb3fb3fb36b,0x03619d06ac1df5bf,0x1df62c79f0507acf,0xbf2c64561df50b29,0xdffc1df0b1ec1dff,0xbc31bc0b16316ec1,0x8b4640d1df8b49b3,0x00d1df539541d1df,0xb0145401d1df5454,0xd1df6b0fb2d1df0f,0x1df2c0b6b61df5c2,0xc61df65c4d1df63d,0x2c60cf2ca8f05c2c,0x12c26f132c6b2c31,0x3121061302c3615c,0x2dfcb5c17122a1df,0x22dfcb0cb0cb56b1,0xf8d0c8d422df93f2,0xd1df6d1df041df04,0x91df8d1df07d1df6,0x647af424648d1df1,0xf1aaf0e1df87f424,0x42e1df5c45151e1d,0x5e1df033f23e1df1,0x30df622df16e1df2,0x1dfbc0bcdd7e1dff,0x1f1df9b341df0c3a,0xd042f1df8b46bc0c,0xdf0541df6d08b096,0x424642466d06d3f1,0x2dd9d1f052641df5,0x5d61df661df0f9f5,0xf2550df2991df3af,0x8f06b02af6b0741d,0x2841df531fad1dfa,0x41dfa41df5630f05,0x2b41df52c4af0529,0xdf209b2b622df605,0xdf0c4af1f1df0c41,0xdf49f7e1df605551,0x1cfb81df2b25f0e1,0x0ab052b5af0402b4,0xdf0e41df20fc81df,0x28e1df046e1df0e1,0x6b6cf9af8e1dfd9f,0x67f60f0f1df9e1df,0x31df2a91df4ec1df,0x1df6bf41df051df3,0x2fbe1df45afe7fae,0x1df6961df062a4ff,0xdf2b91df4281df1f,0x20487f0151df2550,0xf4240c40b45dcf0c,0xdf46b403e1df651d,0x5e81df0e9f50cee1,0xaa1df9a1df1d1df4,0x1df404751df08c40,0x1df8c542fe1df0be,0xc4645f1df5c4604f,0x7f1df5c4646f1df5,0xdfdb4608f1dfdb54,0x71dfdbaf1df149f1,0xcdf1df4bf1dfdb46,0x52052594ff1df02b,0x91df45ecf2a61df0,0x04df1df2ec223f0d,0xd30c310c15ef1df2,0xb50516dd4f16d316,0x56b0f033f5056af8,0xdf309639b3030353,0x12df033b30364ba1,0x61dfab1df6b0c0b8,0xdf0a3f15f2af6b0e,0x5ad1dff61df0b102,0x102df6bf6f52157f,0x250b03afe22df26f,0x1651930fb3235343,0x2df0b104af822df2,0xf46550dfdd1df092,0xb1021c97f49ba22d,0xdf87f0c3f5afb3f2,0xf451e1df4dbaf0e1,0x3153e1df45412e1d,0x2df8b5c0f0502515,0x4e1df6b6054d0220,0xdf02153536b506b0,0x0df6e1df506b55e1,0xfb22df20f7e1dff3,0x107b07b541508e1d,0x7f17f6b26b402df7,0x06bdd62f5f302df0,0xa9f313a22df23232,0x3130c39b39b97f0c,0xdf489f802df73535,0xf0203f27f4142f91,0x9b20a1df4381df97,0x549b25359b414524,0x4540253954546254,0x13bc3ac0300c309b,0xf6b399b3bc163bc3,0xdf09f401df0c9e1d,0x1df391df1af27402,0x1df02702df0e8fae,0xdf8b8bf0be1df48b,0x1df6bc02df0db302,0x5c466b75c46b04ce,0xdf6b0c146de1df6b,0x0fe1df6b046b4ee1,0x6b04f38fb22df0c4,0xf0f1df0cfcffc1df,0x0802df602df19fd8,0xc97f00c01f1df9b6,0x6d345402f1df5430,0xc22df0318b1e02df,0xf1df6d99f03918b3,0xf5f02df8be02df03,0x206f1df5406b5f1d,0x7f1df5475f1df545,0x4db8f1df46136947,0xaf5054db9f1df461,0x35641f05212df8be,0x2df9b35315353515,0x0f0506af58b510d2,0x12df58b312df5c51,0xb412df5c5e1f0502,0xdf8b540f0506af58,0xf05c3030e3f32512,0x25051b812df6e22d,0x62c070df60b66bfb,0x1df501a12df1af04,0x00d1df5c12df401d,0x1df587f3b2cf5af4,0xfa12dfae1dfcb01d,0x2e12df0351df531d,0x0851dfabfbe1df40,0xbcb04ce1df6bcbdb,0x5404f1df54fe1df6,0x5407f1df5405f1df,0xb09f1df4cb08f1df,0x5df1df46bbf1df4c,0x1df40402ef1df4cb,0xb03b40002df540ff,0x3b03b03b030309c3,0x29f3bd3f403b64f0,0x8b08b4f0f2122df0,0x8b0db122df8b1402,0xdf04302df0202df2,0x0502dfdb122df131,0x2df02702df1af7bf,0x1d12df0cc1df8be1,0x202613515150d8b0,0x12df8d37f00c04f0,0x0c48f04f1e21df09,0xf601df0cb12df04f,0x04222df0c04ff21d,0xbfaf2d06af50206b,0xdf10505522df50f8,0xa2f10522dfd0f512,0x1598f1519dab5050,0x10c51512c1512c15,0x2622df1461653135,0x0c00c34543f30df1,0xca22df822dfbc1b0,0xb19b1031b1f30df0,17]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 782 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[Qk,Jt,Jf,Jd,Jb,Jc,Ja],[Qk,Jf,Jk,Jd,Jb,Jg,Ja],[Qk,Jf,Jd,Jb,Jc,Ji,Ja],[Qk,Jd,JA,Jb,Jc,Jg,Ja],[KC,Ka,Je,Jb,Jc,Ji,Ja],[KC,Jf,Jd,Jb,Jc,Ji,Ja],[KC,Jd,JA,Jb,Jc,Jg,Ja],[V3,JY,Je,Jd,Jb,Jc,Jg],[Jq,J6,Jf,Jd,Jc,Jg,Ja],[Jq,JW,Jf,Jd,Jc,Jg,Ja],[Jq,JW,Je,Jd,Jc,Ji,Ja],[Jq,KE,Je,Jd,Jc,Jg,Ja],[Jq,Ko,Je,Jd,Jc,Ji,Ja],[Jq,JY,Je,Jd,Jw,Jc,Jg],[Jq,JY,Je,Jd,Jb,Jc,Jg],[Jq,QH,Je,Jd,Jc,Jg,Ja],[Jq,JF,JE,Jd,Jc,Jg,Ja],[Jq,Vt,Je,Jd,Jc,Jg,Ja],[Jq,JD,Jt,Je,Jd,Jc,Ja],[Jq,JD,JS,Jd,Jc,Jg,Ja],[Jq,JD,Jf,Jd,Jc,Jg,Ja],[Jq,JD,Je,Jd,JU,Jc,Jg,Ja],[Jq,JD,Je,Jd,JM,Jc,Jg],[Jq,JD,Je,Jd,Jc,Ji,Ja],[Jq,Qp,Je,Jd,Jc,Jg,Ja],[Jq,Ka,Je,Jb,Jc,Ji,Ja],[Jq,Jt,Jf,Jd,Jb,Jc,Ja],[Jq,Jt,Je,Jd,Jw,Jc,Ja],[Jq,JS,Jd,Jb,Jc,Ji,Ja],[Jq,Jz,Jf,Jd,Jb,Jc,Ja],[Jq,VB,Je,Jd,Jc,Jg,Ja],[Jq,Xy,Je,Jd,Jc,Jg,Ja],[Jq,Jx,Jf,Jd,Jc,Jg,Ja],[Jq,Jx,Je,Jd,Jc,Jg,Ja],[Jq,JE,Jf,Jd,Jc,Jg,Ja],[Jq,JE,Je,Jd,Jc,Ji,Ja],[Jq,Jf,Je,Jd,Jb,Jc,Ji,Ja],[Jq,Jf,Jk,Jd,Jb,Jg,Ja],[Jq,Jf,Jd,JA,Jb,Jc,Jg,Ja],[Jq,Jf,Jd,Jb,Jc,JP,Ja],[Jq,Jf,Jd,Jb,Jc,Ji,Ja],[Jq,Jf,Jd,J2,Jc,Jg,Ja],[Jq,Je,Jk,Jb,Jc,Ji,Ja],[Jq,Je,Jd,Km,Jc,Jg,Ja],[Jq,Je,Jd,JU,Jb,Jc,Jg,Ja],[Jq,Je,Jd,JU,Jc,Jg,Ja],[Jq,Je,Jd,VH,Jc,Jg,Ja],[Jq,Je,Jd,JM,Jb,Jc,Jg],[Jq,Je,Jd,Jw,Jb,Jc,Ji,Ja],[Jq,Je,Jd,Jw,Ve,Jc,Jg,Ja],[Jq,Je,Jd,Jw,Jc,Ji,Ja],[Jq,Je,Jd,J8,Jc,Jg,Ja],[Jq,Je,Jd,Ks,Jc,Jg,Ja],[Jq,Je,Jd,Ve,Jc,Jg,Ja],[Jq,Je,Jd,J2,Jc,Ji,Ja],[KQ,Je,Jd,Jb,Jc,Jj,Ja],[JL,Je,Jd,Jb,Jc,Jj,Ja],[KR,Je,Jd,Jb,Jc,Jj,Ja],[JJ,KL,Je,Jb,Jc,Ja],[JJ,Jh,JS,Jb,Jc,Ja],[JJ,Jh,Jf,Je,Jb,Jc,Ja],[JJ,Jh,Jf,Jb,Jc,Ja],[JJ,Jh,JR,Je,Jb,Jc,Ja],[JJ,Jh,Je,Ju,Jb,Jc,Ja],[JJ,Jh,Je,Jw,Jb,Jc,Ja],[JJ,Jh,Je,Jo,Jb,Jc,Ja],[JJ,Jh,Je,Jb,Jl,Jc,Ja],[JJ,Je,Ju,Jb,Jc,Ja],[QW,J4,Je,Jb,Jc,Ja],[KS,Jm,Jf,Jd,Jb,Jc,Ja],[KS,Jm,Je,Jd,Jb,Jc,Ja],[JC,K6,Je,Jd,Jb,Jc,Ja],[JC,Kb,Je,Jd,Jb,Jc,Ja],[JC,J6,Jf,Jd,Jb,Jc,Ja],[JC,JW,Jf,Jd,Jb,Jc,Ja],[JC,KE,Je,Jd,Jb,Jc,Ja],[JC,Jy,Jf,Jd,Jb,Jc,Ja],[JC,JY,Je,Jd,Jb,Jc,Ja],[JC,Jh,JS,Jb,Jc,Ja],[JC,Jh,Jf,Je,Jb,Jc,Ja],[JC,Jh,Jf,Jb,Jc,Ja],[JC,Jh,Je,Ju,Jb,Jc,Ja],[JC,Jh,Je,Jw,Jb,Jc,Ja],[JC,Jn,Jf,Jd,Jb,Jc,Ja],[JC,Jn,Je,Jd,Jb,Jc,Ja],[JC,Jm,Jf,Jd,Jb,Jc,Ja],[JC,Jm,Je,Jd,Jb,Jc,Ja],[JC,Jx,Jf,Jd,Jb,Jc,Ja],[JC,Jx,Je,Jd,Jb,Jc,Ja],[JC,JE,Jf,Jd,Jb,Jc,Ja],[JC,JN,Jf,Jd,Jb,Jc,Ja],[JC,JN,Je,Jd,Jb,Jl,Jc,Ja],[JC,JN,Je,Jd,Jb,Jc,Ja],[JC,Jf,JR,Jd,Jb,Jc,Ja],[JC,Jf,Je,Jd,Jb,Jl,Ja],[JC,Jf,Jd,Jo,Jb,Jc,Ja],[JC,Jf,Jd,Jb,JT,Jc,Ja],[JC,Jf,Jd,Jb,Jl,Ja],[JC,Je,Jd,JM,Jb,Jc,Ja],[JC,Je,Jd,J1,Jb,Jl,Jc,Ja],[JC,Je,Jd,J1,Jb,Jc,Ja],[JC,Je,Jd,Jw,Jb,Jl,Ja],[JC,Je,Jd,KO,Jb,Jc,Ja],[JC,Je,Jd,Jo,Jb,Jl,Jc],[JC,Je,Jd,Jb,J8,Jc,Ja],[K6,Jh,Je,Jb,Jc,Jg,Ja],[K6,Jf,Jd,Jb,Jl,Jg,Ja],[K6,Je,Js,Jb,Jc,Jg,Ja],[K6,Je,Jd,Jb,Jc,Ji,Ja],[V6,Je,Jd,Jb,J3,Jg,Ja],[0x00f000f030f030f0,Je,Jd,Jb,Jc,Jg,Ja],[0x00f000f0a0f0a0f0,Je,Jd,Jb,Jc,Jg,Ja],[Kb,JW,Je,Jd,Jc,Jg,Ja],[Kb,Vp,Je,Jd,Jc,Jg,Ja],[Kb,Jy,Je,Jd,Jc,Jg,Ja],[Kb,JD,Je,Jd,Jc,Jg,Ja],[Kb,Jt,Je,Jd,Jb,Jc,Ja],[Kb,Jh,Je,Jb,Jc,Jg,Ja],[Kb,JE,Je,Jd,Jc,Jg,Ja],[Kb,Jf,Jd,Jb,Jl,Jg,Ja],[Kb,Je,Js,Jb,Jc,Jg,Ja],[Kb,Je,Jd,J1,Jc,Jg,Ja],[Kb,Je,Jd,Jw,Jl,Jg,Ja],[Kb,Je,Jd,Jo,Jc,Jg,Ja],[Kb,Je,Jd,Jb,Jc,Jv,Ja],[Kb,Je,Jd,Jb,Jc,Ji,Ja],[Kb,Je,Jd,J2,Jc,Jg,Ja],[V8,Je,Jd,Jb,Jc,Jg,Ja],[V9,Jh,Jf,Jb,Jc,Jg,Ja],[Ql,Jp,Je,Jd,Jb,Jc,Jg,Ja],[Xa,Je,Jd,Jb,Jc,Jg,Ja],[J6,Jt,Jf,Jd,Jb,Jc,Ja],[J6,Jh,Jf,Jb,Jc,Jg,Ja],[J6,Jf,Jk,Jd,Jb,Jg,Ja],[J6,Jf,Js,Jb,Jc,Jg,Ja],[J6,Jf,Jd,Jb,Jl,Jg,Ja],[J6,Jf,Jd,Jb,Jc,Jv,Ja],[J6,Jf,Jd,Jb,Jc,Ji,Ja],[JW,Jh,Jf,Jb,Jc,Jg,Ja],[JW,Jf,Js,Jb,Jc,Jg,Ja],[JW,Jf,Jd,Jb,Jl,Jg,Ja],[JW,Jf,Jd,Jb,Jc,Ji,Ja],[JW,Je,Jd,Jb,Jc,Jj,Ja],[Xb,Je,Jd,Jb,Jc,Ji,Ja],[KE,Jh,Je,Jb,Jc,Jg,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1506 [0x381df51b5254a3df,0x51611cacf181df12,0x525e2df526f2df54,0xd2dfcd2df53e2df0,0xb11f5c45154dd52d,0x5943df052e43df5c,0x2533dfc13dfb13df,0x54111f450c343df6,0x30cd93dfc93df524,0x1df7505040246165,0x052053df52404565,0xf62533df526a13df,0x04245467451b243d,0x351d8b07f3407434,0x7f350df61fe0f2bf,0x3100f350df90f31b,0xfcb31b7f350df51f,0x0c1fcbc7f65f01c1,0xb3140422f13803cb,0x0df38b18b153a0f8,0x030cb03054f313e5,0x0db1424240db0423,0x37b432410db14241,0x3013402430370fdb,0x0dbd31df04db09c0,0x40243db35324dbcb,0x0404db551df04db0,0x481df469cf11b424,0x421f141db89f4212,0x1db0a0f1db1db421,0x2df14db632df01db,0x12121252df031b65,0xd1f3192f31e42df5,0x0df7b3a70df31f31,0x310301db7b0db0e5,0x138e1f3145f3cd30,0xf41f390dfc0f3d1f,0xcd10f1313037c321,0xcb0150fcb1391313,0xdf10cb50f0cb10f0,0x0f1d2df052605f53,0xc2dfcbc1f50fb0f1,0x26e2df42bf2df464,0xfdb60f10dd4db2b4,0x04d0fdb431f90fc0,0x60f3e1f0252d0504,0xb323253dfdb31db1,0x13c33df9b3333dfd,0xf465c2df43db7bdb,0x433df4db2b42353d,0x00f41f0143df6b42,0x7b4db404d0f30fdb,0xcb44f41db31db7b2,0xdf6b4db2b42373df,0x1fcb04d0fdbcbc63,0x2b01055f65f1cb05,0x404070f4343030db,0x52b5030130304140,0x10f424020383df8b,0x0f14db48b404122f,0xdb1c7f0b7f350df4,0x93df01240404144f,0x8d0d7fcc6b4db044,0xf8df1fa2f78d264f,0xfd7f085fb2f75ff7,0x4f6b2dc0df01263d,0xf9c0df35f0a83df7,0xdf84f38fb5f8afd2,0xf0c5f10c5fa5fbc0,0x06b08fec0df18f28,0xb64f95fe2f09af6b,0x6b26b074f2593df6,0xd0df48f94fcaf58f,0x99f0402022cf00b6,0xf02d1df640202ecf,0x16032f2ba1dfca1d,0x2bb2a4f046020daf,0x6bc1dfcc1df7a1df,0xf46e5f06c4ff2f20,0xdf1003f204f5f278,0x0ec0161260cb05d1,0x40f2f20207d1dfcb,0x8f13f12025af87f0,0x03e1df102b4f4126,0x288f1213ff5f106f,0x467e0df426e1dfeb,0x4b4f013f03f4a4f0,0x20cb673df2ec288f,0x06f2d5f0cbc4f32f,0x3f1dfeb07e0df204,0x0b6c49e0df0242f0,0x0b082df30b582df3,0xdf30b30b716f36f3,0xdf30b1a8f30b3f50,0x0b30b26f3930b682,0xf14141db434360b3,0x4f8b2eaf6062401d,0x393d4f8b6217193d,0x13b3932933b13936,0x219a7f98b1311d3b,0xdf2bb21212612129,0x24b1346f2964b9a1,0x24946f2942ec924b,0xab922df3ab312191,0x3ab313ab3ab6ab7b,0xc0b131316ab1ab7b,0x3f30b30b582df316,0x3f50df3130b756f3,0x10b10b7c0bb8f30b,0x27b2df60b13123f3,0x13931ab69b1a2df6,0x9d92371316091363,0xb2df62c1b6161301,0x1213615c3132c4bc,0x71312c32c1c4b40b,0x323132161236124b,0x2b1232b32b121714,0x2df218b1393966f1,0xb2b8f4b14b324bdc,0xb91303b4b66f1434,0x132b12b43b139c93,0xb1933b1d1435b323,0x147b2b8b166f2b12,0xd41419d4f8b18b10,0x29b05c410d431c30,0x9163df5041460d05,0x412d04041faf4cb0,0x411d45e6f1415153,0x41341db141434241,0x3121543513153141,0x5131432b43141414,0xb046051414143043,0x14141414db54db5d,0x1df750df020652f4,0x0df2b197b00af15c,0xb3b102f0bf3b0475,0xb5215196f8b18b28,0x05161ac02581df51,0x0df0f41df802df61,0x9303bb3233c1dfb5,0x027e2df02303df51,0x6f505fd2df40dd52,0x3df5690f0571f8ba,0x51cc32003df51275,0xdf54b12853df5153,0x223df34b51c32e13,0x0ac02953df035315,0x5101bf9b31b833df,0xf02f13df8b2a53df,0x1f58b5323df4123d,0x320c8f2d500f0507,0x93013c1dfb50df02,0x215371003df57321,0x531531ce13df51c5,0x13df8b2c53df5201,0x05075c8b5023df4f,0x2893df0d8f2d5c1f,0x16bf83df0883df20,0xc1d2f0cc07a2fd8f,0x01615c05c0504d05,19]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[KE,Je,Js,Jb,Jc,Jg,Ja],[KE,Je,Jd,Jb,Jl,Jg,Ja],[KE,Je,Jd,Jb,Jc,Ji,Ja],[Xc,Je,Jd,Jb,Jc,Jg,Ja],[Vp,Jf,Jd,Jb,Jl,Jg,Ja],[Ko,Je,Jd,Jb,Jc,Jj,Ja],[Xd,Je,Jd,Jb,Jc,Ji,Ja],[0x0f0f0c0c00000000,Je,Jd,Jb,Jc,Jj,Ja],[Jy,Kv,Js,Jb,Jc,Jg,Ja],[Jy,Kv,Jd,Jb,Jc,Jg,Ja],[Jy,JZ,Je,Js,Jc,Jg,Ja],[Jy,JZ,Je,Jd,Jc,Jg,Ja],[Jy,Jt,Jf,Jd,Jb,Jc,Ja],[Jy,Jh,Jf,Jb,Jc,Jg,Ja],[Jy,Jp,Je,Jd,Jb,Jc,Jg,Ja],[Jy,Jn,Jf,Jd,Jc,Jg,Ja],[Jy,Jz,Jf,Jd,Jb,Jc,Ja],[Jy,Jf,Jk,Jd,Jb,Jg,Ja],[Jy,Jf,Js,Jb,Jc,Jg,Ja],[Jy,Jf,Jd,Jb,Jl,Jg,Ja],[Jy,Jf,Jd,Jb,Jc,Jv,Ja],[Jy,Jf,Jd,Jb,Jc,JP,Ja],[Jy,Jf,Jd,Jb,Jc,Ji,Ja],[Jy,Je,Jk,Jb,Jc,Ji,Ja],[Jy,Je,Js,Jb,Jc,Jv],[Jy,Je,Js,Jb,Jc,VX,Ja],[Jy,Je,Js,Jb,Jc,Ji,Ja],[Jy,Je,Jd,Jb,Jl,Jc,Ji,Ja],[Jy,Je,Jd,Jb,Jc,Jj],[Jy,Je,Jd,Jb,Jc,Jj,Ja],[JY,Jt,Je,Jd,Jw,Jb,Jc,Ja],[JY,Jt,Je,Jd,Jb,Jc,Ja],[JY,Jh,Je,Jd,Jb,Jc,Jg,Ja],[JY,Jh,Je,Jb,Jc,Jg,Ja],[JY,Je,Js,Jb,Jc,Jg,Ja],[JY,Je,Jd,J1,Jb,Jc,Jg],[JY,Je,Jd,Jw,Jb,Jl,Jg],[JY,Je,Jd,Jo,Jb,Jc,Jg],[JY,Je,Jd,Jb,Jc,Jv,Ja],[JY,Je,Jd,Jb,Jc,Ji,Ja],[0x0fff0fff0ccc0ccc,Je,Jd,Jb,Jc,Jg,Ja],[0x1030103010301030,Jf,Jd,Jb,Jc,Jg,Ja],[Qn,Jf,Jd,JA,Jb,Jc,Ja],[Kh,Jh,Jf,Jb,Jc,Jg,Ja],[Kh,Jm,Jf,Jd,Jb,Jc,Jg,Ja],[Kh,Jm,Je,Jd,Jb,Jc,Jg,Ja],[Kh,Jf,Jd,Jb,Jc,Jg,Ja],[QI,Jh,Jf,Jb,Jc,Jg,Ja],[Ku,Jh,Jf,Jb,Jc,Jg,Ja],[Ku,Jn,Jd,Jb,Jc,Jg,Ja],[Ku,Jf,Jd,Jb,Jl,Jg,Ja],[Ku,Jf,Jd,Jb,Jc,Jv,Ja],[Ku,Jd,Jb,Jc,Jg,Ja,JK],[QY,Jh,Jf,Jb,Jc,Jg,Ja],[QY,Jh,Je,Jb,Jl,Jc,Jg,Ja],[JF,Jh,Jf,Jb,Jc,Jg,Ja],[JF,Jh,Je,Jb,Jl,Jc,Jg,Ja],[JF,Jn,Jd,Jb,Jc,Jg,Ja],[JF,Jf,Jd,Jb,Jl,Jg,Ja],[JF,Jd,QO,Jb,Jc,Jg,Ja],[JF,Jd,Jb,K2,Jc,Jg,Ja],[Kv,Jh,Jb,Jc,Jg,Ja],[Kv,Js,Jo,Jb,Jc,Jg,Ja],[Kv,Js,Jb,Jc,Jv,Ja],[Kv,Jd,Jo,Jb,Jc,Jg,Ja],[Kv,Jd,Jb,Jc,Jv,Ja],[0x22aa22aa00aa00aa,Jh,Je,Jb,Jc,Jg,Ja],[0x2a2a2a2aaaaaaaaa,Jd,Jo,Jb,Jc,Jg,Ja],[0x30003000ff00ff00,Je,Jd,Jb,Jc,Jg,Ja],[KF,JZ,Je,Js,Jc,Jg,Ja],[KF,JZ,Je,Jd,Jc,Jg,Ja],[KF,Jh,Jf,Jb,Jc,Jg,Ja],[KF,Jh,Je,Jb,Jl,Jc,Jg,Ja],[KF,Jf,Jd,Jb,Jc,Jg,Ja],[KF,Je,Js,Jb,Jc,Jg,Ja],[KF,Je,Jd,Jb,Jl,Jc,Jg,Ja],[JD,KT,Je,Jd,Jb,Jc,Jg,Ja],[JD,Jh,Jf,Jb,Jc,Jg,Ja],[JD,Jh,Je,Jb,Jl,Jc,Jg,Ja],[JD,Qs,Je,Jd,Jc,Jg,Ja],[JD,Jn,Jf,Jd,Jc,Jg,Ja],[JD,Jn,Je,Jd,Jc,Jg,Ja],[JD,Jz,Jf,Jd,Jb,Jc,Ja],[JD,Jf,Jd,JU,Jb,Jg,Ja],[JD,Jf,Jd,Jb,Jl,Jg,Ja],[JD,Jf,Jd,Jb,Jc,Jv,Ja],[JD,Jf,Jd,JT,Jc,Jg,Ja],[JD,Jf,Jd,Jc,Jg,Ja,JG],[JD,Jf,JA,Jb,Jc,Jg,Ja],[JD,Je,Js,Jb,Jc,Jv,Ja],[JD,Je,Jd,Qe,Jb,Jc,Jg,Ja],[JD,Je,Jd,Jb,Jl,Jc,Jv,Ja],[JD,Je,Jd,Jb,KB,Jc,Jg,Ja],[JD,Je,Jd,Jb,0xff00ff0030003000,Jc,Jg,Ja],[JD,Je,Jd,Jb,K2,Jc,Jg,Ja],[JD,Je,Jd,Jb,Jc,VT,Jg,Ja],[JD,Je,Jd,Jb,Jc,Jj,Ja],[0x30303030babababa,Je,Jd,Jb,Jc,Jg,Ja],[JZ,Jh,Je,Jb,Jc,Jg,Ja],[JZ,Jh,Je,Jc,Jg,Ja],[JZ,Je,Js,JM,Jc,Jg,Ja],[JZ,Je,Js,Jo,Jc,Jg,Ja],[JZ,Je,Js,Jb,Jc,Jv,Ja],[JZ,Je,Js,Jc,Jv,Ja],[JZ,Je,Jd,JM,Jc,Jg,Ja],[JZ,Je,Jd,Jo,Jc,Jg,Ja],[JZ,Je,Jd,Jb,Jc,Jv,Ja],[JZ,Je,Jd,Jc,Jv,Ja],[JZ,Je,Qg,Jc,Jg,Ja],[JZ,Je,J2,Jc,Jg,Ja],[0x30303030ff30ff30,Je,Jd,Jb,Jc,Jg,Ja],[KG,Jp,Je,Jd,Jb,Jc,Jg,Ja],[KG,Je,Jd,Jb,Jc,Jg,Ja],[Ki,Jh,Je,Ju,Jb,Jc,Jg,Ja],[Ki,Jh,Je,Jb,Jc,Jg,Ja],[Ki,Je,Ju,Jd,Jb,Jc,Jg,Ja],[Ki,Je,Jd,Jb,Jc,Jg,Ja],[Qp,Jh,Je,Jb,Jc,Jg,Ja],[Qp,Je,Jd,Jb,Jc,Jv,Ja],[Qp,Je,Jd,Jc,Jg,Ja,JG],[KT,Je,Jd,JU,Jb,Jc,Jg,Ja],[KT,Je,Jd,Jb,Jc,Jg,Ja],[0x3230323032303230,Jf,Jd,Jb,Jc,Jg,Ja],[KL,Jf,Jd,Jb,Jl,Jg,Ja],[KL,Je,Jb,Jl,Jc,Ji,Ja],[KL,Je,Jb,Jc,Ji,Ja],[Ka,JR,Je,Jb,Jc,Ji,Ja],[Ka,Je,Jo,Jb,Jc,Ji,Ja],[Ka,Je,Jb,Jc,Jj,Ja],[Ka,Je,Jb,Jc,JQ,Ja],[J7,Jh,Jf,Jd,Jb,Jc,Ja],[J7,Jh,Jf,Jb,Jc,Ja],[J7,Jh,Je,Jk,Jb,Jc,Ja],[J7,Jh,Je,Ju,Jb,Jc,Ja],[J7,Jh,Je,Js,Jb,Jc],[J7,Jh,Je,Js,Jb,Jc,Ja],[J7,Jh,Je,Jw,Jb,Jc,Ja],[J7,Jh,Je,Jb,Jl,Jc,Ja],[J7,Je,Ju,Jd,Jb,Jc,Ja],[0x3333000000330000,Je,Qy,Jb,Jc,Ja],[Xk,Je,J9,Jb,Jc,Ja],[Xl,J4,Je,Jb,Jc,Ja],[Jt,Jh,Jf,Jb,Jc,Ja],[Jt,Jh,Je,Ju,Jb,Jc,Ja],[Jt,Jh,Je,Jw,Jb,Jc,Ja],[Jt,Jh,Je,Jb,Jl,Jc,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1380 [0x5315135310d4a3df,0x508b0d18b78b08b1,0x28b2d0e8f8b522f0,0xc9b451513bf8b18b,0xb093df0207b54154,0x2b150408f0201216,0xb306b06bed6b0151,0x13b0343f13b33b33,0x8f303b313b13b33b,0x06c71df1033b13bf,0xf32112f03b03b13b,0x3b0302b19301260d,0x3938b92df3e4f62f,0x4bf180df81f353f0,0x320a352df367b12f,0x3b66d2df01053f39,0x62f3b081f93b02b0,0xb13b33b33b04072f,0xd3137b63f13b3033,0x033b3173f3b329b7,0x3b9363f1030329b2,0xb8b3b67d2df03903,0xb4072f3bf4f4bf02,0xb8b3b0b6f05f73f3,0x5bf040e4f72f3b02,0x8f63f43f973dfc6f,0x13b13b43b83f13bf,0x013b13b43b83f13b,0x6f403b73f52b83f1,0x95f83fc6fb6f020d,0x683df6b048f3b93f,0x3f10eb05bf05f1ed,0xf518c3bd6f1e2f08,0xb13b13b53b43b1a0,0x203b1a3f3b1402b3,0x0df133b68f143123,0x513b33b311d3b126,0x8b1d5358b35315f1,0x13bc3f1312302151,0x3b53b40508b9b15f,0x30f6fb3f3b48ba3f,0xf0230ab3ab702030,0x09f0313df60be53d,0x62501521b027f206,0x0bb02db1dffc1df0,0x0eb1dffb1df620bb,0xf19f4090b07bf7af,0x450b6c0b37b4607a,0x1df6bf0b00bd3f03,0x30b050b10b37b182,0x0702013df08629f0,0xf0f0b34090b50b1b,0xdfc40df06037f7af,0x56cb1df3bb323ab1,0xb1df3bb327064b30,0x7bfc3650df03026c,0x1c32754b327b3035,0xbf30532f03df34b5,0x31b933df0703532a,0xcb430303531df9b0,0xf0232040abf43243,0x30567bbab1dfc40d,0x673720217300dcb2,0x7bab0300d7401302,0x1c327575317b3015,0x425313014d035323,0xda1f73dbf2072743,0xfcc2a1f7231232b4,0x2732b12b4d243fa1,0xdcb3cb0cb212a1f7,0x133b9b43b32b12b4,0x69c032b132b3132b,0xf308b1df740df020,0xfad1df2af23030f9,0x3903df2b0203433a,0xb32b02b32b41302b,0x3b41df1cfdb04353,0x030f9f3e9f20264b,0x5123433af2af4013,0x43122df56abcb3cb,0x3502363ebf6839f6,0x3b42df2026306ab4,0xf43130323ebf06bc,0x43232403df53843d,0xdf34b0603df20232,0x03df5063bc230a03,0x303803df8c030937,0xd53df20a324c31df,0x73df31230339f063,0xdf19b408c3412029,0x04354543db043b73,0xeb06b01204353054,0x20212c73dfd73df0,0x210315239c0484f0,0x9c2719c209c21010,0x3b319c23fbf270cf,0x33b33b0cf33b13b3,0x12b12b4d32b041df,0x02127973df31232b,0xf213f8f19ce50df2,0x29c72041df9ce50d,0xdf303b0cf33b13b3,0x0232b12b12b30141,0xf21e50df10143012,0x29c72141df9ce50d,0x33b133b121212123,0x341df4d241df433b,0xd5f032b32b4441df,0x0df30304093541df,0x1df02b5641df0374,0x3203740df2b30474,0x4703930303073270,0x05941dfdb841df42,0xfa41df2b352b42b3,0x203c41df2b43740d,0x9b52315309320f70,0xf52573df424151df,0xf20202042454151d,0x1df0450502d02d2c,0x48b2b42b02b04d35,0x6b202cf212451df0,0xf06b204351df75f0,0x202020204451dfa5,0xec064cf420621af6,0x062da1dfbb24249f,0xf16751df0623cfec,0x02b51dfec1ec851d,0x24049fec047e1df2,0x010dc20403cfec04,0x020dbf20212eb027,0x2121ec1020402fbf,0xdf0241b51df41421,0x10409b4cfeccb773,0xeb10d51df1eb10ec,0x062bb2ec061df141,0x261df1659f0669f2,0x9f204202ec47f212,0x42ec212121020406,68452129]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Jt,J4,Je,Jb,Jc,Ja],[Jt,Jn,Jf,Jd,Jb,Jc,Ja],[Jt,Jm,Jf,Jd,Jb,Jc,Ja],[Jt,Jx,Jf,Jd,Jb,Jc,Ja],[Jt,JN,Jf,Jd,Jb,Jc,Ja],[Jt,Jf,Jd,Jo,Jb,Jc,Ja],[Jt,Jf,Jd,Jb,JT,Jc,Ja],[Jt,Jf,Jd,Jb,Jl,Ja],[Jt,Jf,Jd,Jb,Jc,Ja,JK],[Jt,Jf,Jd,Jb,Jc,Ja,JG],[Jt,QK,Jd,Jb,Jc,Ja],[Jt,Je,Jd,JM,Jb,Jc,Ja],[Jt,Je,Jd,J1,Jb,Jc,Ja],[Jt,Je,Jd,Jw,Jb,Jl,Ja],[Jt,Je,Jd,Jw,Jc,Ja,JG],[Jt,Je,Jd,KO,Jb,Jc,Ja],[Jt,Je,Jd,Jb,KB,Jc,Ja],[Jt,Je,Jd,Jb,J3,Jc,Ja],[Jt,Je,Jd,Jb,J3,Ja],[Jt,Je,J9,Jb,Jc,Ja],[Jt,Je,Qy,Jb,Jc,Ja],[Jt,Je,VH,Jb,Jc,Ja],[Jh,Q0,Je,Ju,Jb,Jc,Ja],[Jh,Jn,Jf,Jd,Jb,Jc,Jg,Ja],[Jh,Jn,Jf,Jb,Jc,Jg,Ja],[Jh,Jn,Je,Jb,Jc,Jg,Ja],[Jh,JS,Jb,Jc,Ji,Ja],[Jh,Jz,Jf,Jd,Jb,Jc,Ja],[Jh,Jz,Jf,Jb,Jc,Ja],[Jh,Jm,Jf,Jd,Jb,Jc,Jg,Ja],[Jh,Jm,Jf,Jb,Jc,Jg,Ja],[Jh,Jm,Je,Jd,Jb,Jc,Jg,Ja],[Jh,Jm,Je,Jb,Jc,Jg,Ja],[Jh,Xx,Jf,Jb,Jc,Jg,Ja],[Jh,Xx,Je,Jb,Jc,Jg,Ja],[Jh,Q4,Jf,Jb,Jc,Jg,Ja],[Jh,Q4,JR,Jb,Jc,Jg,Ja],[Jh,Jx,Jf,Jb,Jc,Jg,Ja],[Jh,Jx,Je,Jb,Jc,Jg,Ja],[Jh,JE,Jf,Jb,Jc,Jg,Ja],[Jh,0xa2a2a2a2a0a0a0a0,Jb,Jc,Jg,Ja],[Jh,Q5,Jb,Jc,Jg,Ja],[Jh,JN,Jf,Jb,Jc,Jg,Ja],[Jh,JN,Je,Jb,Jl,Jc,Jg,Ja],[Jh,JN,Je,Jb,Jc,Jg,Ja],[Jh,Jf,JR,Jb,Jc,Jg,Ja],[Jh,Jf,Je,Ju,Jb,Jg,Ja],[Jh,Jf,Je,Jd,Jb,Jl,Jg,Ja],[Jh,Jf,Je,Jb,Jl,Jg,Ja],[Jh,Jf,Je,Jb,Jc,JP,Ja],[Jh,Jf,Je,Jb,Jc,Ji,Ja],[Jh,Jf,Qw,Jb,Jc,Jg,Ja],[Jh,Jf,KM,Jb,Jc,Jg,Ja],[Jh,Jf,Jk,Jb,Jg,Ja],[Jh,Jf,Ju,Jd,Jb,Jg,Ja],[Jh,Jf,Ju,Jb,Jg,Ja],[Jh,Jf,Jd,Jo,Jb,Jc,Jg,Ja],[Jh,Jf,Jd,Jb,Jl,Jg,Ja],[Jh,Jf,Jd,Jb,Jc,Jv,Ja],[Jh,Jf,JA,Jb,Jc,Jg,Ja],[Jh,Jf,Jo,Jb,Jc,Jg,Ja],[Jh,Jf,Jb,VQ,Jc,Jg,Ja],[Jh,Jf,Jb,JT,Jc,Jg,Ja],[Jh,Jf,Jb,J2,Jc,Jg,Ja],[Jh,Jf,Jb,Jl,Jg,Ja],[Jh,Jf,Jb,Jc,Jv,Ja],[Jh,Jf,Jb,Jc,JP,Ja],[Jh,Jf,Jb,Jc,Ji,Ja],[Jh,JR,Je,Jb,Jc,Ji,Ja],[Jh,Je,Qw,Jb,Jc,Jg,Ja],[Jh,Je,XE,Jb,Jc,Jg,Ja],[Jh,Je,KM,Jw,Jc,Jg,Ja],[Jh,Je,KM,Jo,Jc,Jg,Ja],[Jh,Je,Jk,Jo,Jb,Jc,Jg,Ja],[Jh,Je,Jk,Jb,Jc,Jv,Ja],[Jh,Je,Ju,Jo,Jb,Jc,Jg,Ja],[Jh,Je,Ju,Jb,Jl,Jg,Ja],[Jh,Je,Ju,Jb,Jc,Jv,Ja],[Jh,Je,Ju,Jb,Jc,Yb,Ja],[Jh,Je,Ju,Jb,Jc,Ji,Ja],[Jh,Je,Js,Jo,Jb,Jc,Jg],[Jh,Je,Js,Jb,Jc,Jv],[Jh,Je,Jd,J1,Jb,Jc,Jg,Ja],[Jh,Je,Jd,Jw,Jb,Jl,Jg,Ja],[Jh,Je,Jd,Jo,Jb,Jl,Jc,Jg],[Jh,Je,Jd,Jb,Jc,Jj],[Jh,Je,Jd,Jb,Jc,Jj,Ja],[Jh,Je,VG,Jb,Jc],[Jh,Je,VG,Jb,Jc,Ja],[Jh,Je,XI,Jb,Jc,Ja],[Jh,Je,JU,Jb,Jc,Jg,Ja],[Jh,Je,Qz,Jb,Jc,Jg,Ja],[Jh,Je,JM,Jb,Jc,Jg],[Jh,Je,JM,Jb,Jc,Jg,Ja],[Jh,Je,VI,Jb,Jc,Jg,Ja],[Jh,Je,J1,Jb,Jl,Jc,Jg,Ja],[Jh,Je,J1,Jb,Jc,Jg,Ja],[Jh,Je,Jw,Jb,VP,Jc,Jg,Ja],[Jh,Je,Jw,Jb,Jl,Jg,Ja],[Jh,Je,Jw,Jb,Jc,Jv,Ja],[Jh,Je,Jw,Jb,Jc,Ji,Ja],[Jh,Je,Jw,VQ,Jc,Jg,Ja],[Jh,Je,KO,Jb,Jc,Jg,Ja],[Jh,Je,Jo,Jb,Jl,Jc,Jg],[Jh,Je,Jo,Jb,Jc,Ji,Ja],[Jh,Je,Jb,0xf300f300f000f000,Jc,Jg,Ja],[Jh,Je,Jb,VP,Jc,Jg,Ja],[Jh,Je,Jb,J8,Jc,Jg,Ja],[Jh,Je,Jb,Ks,Jc,Jg,Ja],[Jh,Je,Jb,X2,Jc,Jg,Ja],[Jh,Je,Jb,QS,Jc,Jg],[Jh,Je,Jb,Jl,Jc,Ji,Ja],[Jh,Je,Jb,Jc,X7,Jg,Ja],[Jh,Je,Jb,Jc,Jj],[Jh,Je,Jb,Jc,Jj,Ja],[Jh,Je,Jb,Jc,JQ,Ja],[Jh,Je,Qg,Jc,Jg,Ja],[Kw,Jf,Je,Jb,Jc,Jg,Ja],[Kw,Jf,Jd,Jb,Jc,Jg,Ja],[Kw,Jf,Jb,Jc,Jg,Ja],[0x3333333330003000,Je,Jw,Jb,Jc,Jg,Ja],[J4,Jf,Jd,Jb,Jc,Jg,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1423 [0xab661df14104a3df,0x5fab6ab0abfcabfc,0x61df05050b71df12,0x2fa61df59fab6cf9,0x6c0b6c0b6cb61df1,0x81df1e3f25f0b10b,0x771df671dfe61df2,0x151516cfd61df50b,0xdf61df57f261df0b,0xf150ab59d6ac5ac9,0x1f8cf6d61df5057c,0x1df152c61c2c9d52,0xc5651961df50b5c6,0x61df25f1512b12b2,0xab051020f12b12ba,0x521c21c2120f1510,0x7f67f1511cb61df1,0x10c14547f2f61df5,0xf10c40b1510c1b14,0x108c10c767f4561d,0xf971df4508cf8c1b,0x41661df42371df79,0x1010971df10dbbcf,0x541515163b03b13b,0x3b1418c140515121,0x189f54db153b0db4,0xb10bcf40971df414,0x81df1eb10871df1e,0xb2ec1021021eb104,0x7b040981dfeccb2c,0x20abfc022dfab604,0xfdcf860dfb81df60,0xf860df6047b0ab59,0x7babe5f751dfc81d,0x3ccf0397b20860df,0x03860df13062307b,0x6bbecf99f2027ec2,0x1df0942df2020cbf,0x291dfc30df06bbbb,0x0df06bbfbb77f212,0x38a1dfbb2391dfc3,0x30df1230ccf191df,0x72df0b400b591dfc,0x2021a1df0200b6c8,0xfc91df940df891df,0xdf430a91df0b261d,0x78f851df991df940,0x4b02a1df0d1df30b,0xdf3940df31323bb3,0xf0200b1cb400bb91,0x4300b1d91df23a1d,0x1a9f314b0bdaf1cb,0xd1df361940df1323,0x4604bb3239e91df1,0x02304340f91df940,0x2393604016304bb2,0x09303191df693bb3,0xfcf1019302303013,0x1313bb3231361210,0x23cb364b4940df12,0xf2cb6123034b6131,0x4212313cb0cb0932,0x7313421aa1df2131,0x036121431312a4f1,0x602ecfc2df203723,0x6bb20d91df1791df,0xdfca1dfaa1df2bb4,0x4034609d2df46ba1,0xb3240930424bb402,0xc1df2f0f8d2df64b,0xb81df960bb249f0e,0x3c2891df46291df2,0xf026fa1df294b9f2,0x269fc9f04742624c,0x23cf027bf9d2df64,0xbb0b1df420c4ff2f,0xdf3b1df6c81df960,0x2541df0991df4391,0xf03c2981df04b1df,0x46f642b1df041b1d,0x9f012b1cf2df2b41,0x9f2b12c1dfd30dfb,0xdf21c4231337f43d,0xa91df477f20230c1,0x47f8c1df23c24231,0xcdf2df2020bcd9f4,0xbb2fa1dfa7f0bc0b,0x20ef2df20a6421af,0xfb1df0bb02bb0409,0x16020c1df01eb1df,0xbf5f11b1dfd30df4,0xc1df1d30df123032,0xb409e81dffcf7b01,0x04b012303030124b,0x40af7b4c1df2127b,0x2b51df123c31319f,0x17c1df214b32103f,0xf143b91df4b591df,0xf0bc4b21214b1c1d,0x1dfbb32bb2b1dfa7,0x1df29624bbb123ac,0xf2327bbb3681df3b,0xfc9f2069c1df7c1d,0x1df2dcf062ecff2d,0x42c1df2c91df4669,0xc1dfcc1df8c1df20,0xfcb0160126105cbb,0x94cb90402cb05d1d,0x2b40403043403040,0xdfa7f742b0931b9f,0x06f248e1df020fa1,0xd1df12b09311b1df,0x1df423cb7e0df246,0x40202b1dfa7f026d,0x40cb094b1df29240,0xdf404ec040c9f202,0xb12b02b4d02b07d1,0x2b143b0dc7270192,0xdd1df214514af020,0x012e1dfd9f2b1d21,0x020202020eb02027,0x202102020740eb21,0xf0e9f20201721021,0xdf059043740df12a,0x40df2af08b1df740,0x90740dfad1df0437,0xb033b8d1df0cff9f,0xaf19c032af230303,0x1dfc40df0cb903b3,0x204260df13cb04ab,0x202031413513f140,0x121d1435b32b4f14,0x0202ec20121a7f10,0xdd1df2412a3f44af,0x40750df4645af87f,0xd30df2bd30df4130,0xdfd30df88f16d1df,0x3df0147b27b211c1,0xf10124af2c1df147,0xcf4043e1df102e1d,0x0406a1dfcb03140f,0xdfb50df0a1df1049,0xf1014c1df21013c1,0x210af015c1df750d,0x4aa1df0462573df4,0xf4dd1df04af8c1df,0xf206e1df42122e1d,0xdc7d1df20490ec1d,0xcf72bc1dfba1df02,0xdf025af85f3d1dfe,0x0caf24e1df18f0e1,0xa1df021673df42cf,0x4d1df99f02cc1dfc,0x0287f75d1dfebb2f,0x03e1dfeb28f1e1df,0x6e1dfeb58f25e1df,0xdc041af02773df02,0x4f20614190c01210,0xfb60df09650c1b40,0x4561dfde1df0ae1d,0x1df0be1dfb60df06,0xfce1df6934b98ff5,0x0df104b0c1439e1d,0xc1b5f2df42063115,0xfe1df150df0964b8,0x00004661df2f1df0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[J4,Jf,Jb,Jc,Jg,Ja],[J4,Je,Jk,Jb,Jc,Jg,Ja],[J4,Je,KX,Jb,Jc,Jg,Ja],[J4,Je,Jb,Jc,Ji,Ja],[Qq,Jp,Je,Jd,Jb,Jc,Ja],[Q0,Je,Ju,Jd,Jb,Jc,Ja],[Jp,Jf,Jd,Jb,Jg,Ja],[Jp,Je,Jd,Jo,Jb,Jc,Jg,Ja],[Jp,Je,Jd,Jb,Jc,Jv,Ja],[Jp,Je,Jb,Jc,Ji,Ja],[K9,Je,Jd,Jb,Jc,Jg,Ja],[Qs,Jf,Jd,Jb,Jc,Jg,Ja],[Qs,Je,Jd,Jw,Jc,Jg,Ja],[Qs,Je,Jd,Jb,Jc,Ji,Ja],[Qa,Jf,Jd,Jb,Jc,Jg,Ja],[Qa,Je,Jd,Jb,Jc,Jg,Ja],[Jn,Jz,Jf,Jd,Jb,Jc,Ja],[Jn,Jz,Jd,Jb,Jc,Ja],[Jn,Jm,Jd,Jb,Jc,Jg,Ja],[Jn,JN,Jd,Jb,Jc,Jg,Ja],[Jn,Jf,Je,Jd,Jb,Jc,Ji,Ja],[Jn,Jf,Jk,Jd,Jb,Jg,Ja],[Jn,Jf,Js,Jb,Jc,Jg,Ja],[Jn,Jf,Jd,JA,Jb,Jc,Jg,Ja],[Jn,Jf,Jd,Jo,Jc,Jg,Ja],[Jn,Jf,Jd,Jb,Jl,Jg,Ja],[Jn,Jf,Jd,Jb,Jc,Jv,Ja],[Jn,Jf,Jd,Jb,Jc,JP,Ja],[Jn,Jf,Jd,Jb,Jc,Ji,Ja],[Jn,Jf,Jd,J2,Jc,Jg,Ja],[Jn,JR,Jd,Jb,Jc,Jg,Ja],[Jn,Je,Js,Jb,Jc,Jg,Ja],[Jn,Je,Jd,Jo,Jc,Jg,Ja],[Jn,Je,Jd,Jb,Jl,Jg,Ja],[Jn,Je,Jd,Jb,Jc,JP,Ja],[Jn,Je,Jd,Jb,Jc,Ji,Ja],[Jn,Jd,JA,Jb,Jc,Jg,Ja],[KU,Jf,Jd,Jb,Jc,Jg,Ja],[KU,Je,Jd,Jb,Jl,Jc,Jg,Ja],[KU,Je,Jd,Jb,Jc,Jg,Ja],[Xr,Jf,Jd,Jb,Jc,Jg,Ja],[JS,Jd,JM,Jb,Jc,Jg,Ja],[JS,Jd,Jo,Jb,Jc,Ji,Ja],[JS,Jd,Jb,Jc,Jj,Ja],[JS,J9,Jb,Jc,Jg,Ja],[Q1,Jf,Jd,Jb,Jg,Ja],[Q1,Je,Jd,Jb,Jc,Ji,Ja],[KV,Jm,Jf,Jd,Jb,Jc,Ja],[Jz,Jm,Jf,Jd,Jb,Jc,Ja],[Jz,Jx,Jd,Jb,Jc,Ja],[Jz,Jf,Jk,Jd,Jb,Ja],[Jz,Jf,Js,Jb,Jc,Ja],[Jz,Jf,Jd,JA,Jb,Jc,Ja],[Jz,Jf,Jd,Jo,Jb,Jc,Ja],[Jz,Jf,Jd,Jb,JT,Jc,Ja],[Jz,Jf,Jd,Jb,J2,Jc,Ja],[Jz,Jf,Jd,Jb,Jl,Ja],[Jz,Jf,Jd,Jb,Jc,Ja,JK],[Jz,Jf,Jd,Jb,Jc,Ja,KP],[Jz,Jf,Jd,Jb,Jc,Ja,JG],[JB,Jf,Je,Jd,Jb,Jc,Ja],[JB,Jf,Jd,Jb,Jc,Ja],[JB,Je,Jd,Jb,Jc,Ja],[Jm,Jx,Jd,Jb,Jc,Jg,Ja],[Jm,Jr,Jf,Jd,Jc,Jg,Ja],[Jm,Jr,Je,Jd,Jc,Jg,Ja],[Jm,JE,Jd,Jb,Jc,Jg,Ja],[Jm,Jf,Je,Jd,Jb,Jl,Jg],[Jm,Jf,Je,Jd,Jb,Jc,Ji,Ja],[Jm,Jf,Jk,Jd,Jb,Jg,Ja],[Jm,Jf,Js,Jb,Jc,Jg,Ja],[Jm,Jf,Jd,JA,Jb,Jc,Jg,Ja],[Jm,Jf,Jd,Jb,Jl,Jg],[Jm,Jf,Jd,Jb,Jl,Jg,Ja],[Jm,Jf,Jd,Jb,Jc,Jv,Ja],[Jm,Jf,Jd,Jb,Jc,JP,Ja],[Jm,Jf,Jd,Jb,Jc,Ji,Ja],[Jm,Jf,Jd,JH,Jc,Jg,Ja],[Jm,Je,Js,Jb,Jc,Jg,Ja],[Jm,Je,Jd,JA,Jb,Jc,Jg,Ja],[Jm,Je,Jd,Jb,Jc,JP,Ja],[Jm,Je,Jd,Jb,Jc,Ji,Ja],[Jm,Je,Jd,JH,Jc,Jg,Ja],[Xt,Jf,Jd,Jb,Jc,Jg,Ja],[Xt,Je,Jd,Jb,Jc,Jg,Ja],[J0,Jf,Jd,Jb,Jc,Jg,Ja],[J0,Jd,Jb,Jc,Jg,Ja],[Kl,Jf,Jd,Jb,Jc,Jg,Ja],[Kl,Je,Jd,Jb,Jc,Jg,Ja],[0x8f8f8f8f00000000,Je,Jd,Jb,Jc,Jg,Ja],[Jx,Jf,Jk,Jd,Jb,Jg,Ja],[Jx,Jf,Js,Jb,Jc,Jg,Ja],[Jx,Jf,Jd,Jb,Jl,Jg,Ja],[Jx,Jf,Jd,Jb,Jc,Jv,Ja],[Jx,Jf,Jd,Jb,Jc,Ji,Ja],[Jx,Jf,Jd,Jc,Jg,Ja,JG],[Jx,Je,Js,Jb,Jc,Jg,Ja],[Jx,Je,Jd,Jb,Jl,Jg,Ja],[Jx,Je,Jd,Jb,Jc,Ji,Ja],[Jx,Jd,JA,Jb,Jc,Jg,Ja],[Jx,Jd,Jb,J8,Jc,Jg,Ja],[Jr,Jf,Je,Jd,Jc,Jg,Ja],[Jr,Jf,Jd,Jb,Jc,Jg,Ja],[Jr,Jf,Jd,Jc,Jg,Ja],[Jr,Je,Jd,Jb,Jc,Jg,Ja],[Jr,Je,Jd,Jc,Jg,Ja],[Xz,Je,Jd,Jb,Jc,Ji,Ja],[JE,Jf,Js,Jb,Jc,Jg,Ja],[JE,Jf,Jd,Jb,Jl,Jg,Ja],[JE,Jf,Jd,Jb,Jc,Ji,Ja],[JE,JR,Jd,Jb,Jc,Ji,Ja],[JE,Je,Jd,Jb,Jc,Jj,Ja],[Q5,Jd,Jb,Jc,Jv,Ja],[JN,Jf,Jk,Jd,Jb,Jg,Ja],[JN,Jf,Js,Jb,Jc,Jg,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1853 [0xf1df150df864a3df,0x684b9e0df061df00,0xb8b84bee1df1f1df,0x09fe1df150df0244,0x1df150dfcb42f8b4,0x1df02e63df04090f,0x791f23f1dfeb042f,0x2740241dfec402df,0x73dfcb9b2cb4f1df,0x31df409b5f1dfec8,0x1df3c246ce21df13,0xf1df4f1df20bf434,0xdfa6fdf1dfaf1dff,0xdf4bf1df8f1df7f1,0xf1df23c002df29f1,0xb0403ef1df262f4c,0x3a7f7102dfcf1df2,0x02df91fef1df2740,0x02f441dfcb91f424,0x02df27002df27ec2,0x202df302df2e4f41,0x2df602df8ccb90cb,0xb051970df7b03470,0x15451a35197fcb37,0x021510cb97f05210,0xf317b20090dfcd7b,0x5fc02df090dfb02d,0xd02df131cd7b0232,0xdfab3b40df7b03fc,0xf37b03aab03fc222,0x03fc7b3b40dfe02d,0xe22dffc3b40dfaab,0xdfebf312df0822df,0x1012dfabf02dfb40,0x53f6af1b40dfccf0,0x07b383212dfb40df,0x0df712df37bfc303,0x0df7b36cf912df76,0x80df307b812df376,0x80dfa12df37bfc32,0x8b7b3961dfb12df2,0xb0650df5512df050,0x84d2df4b02dfab5a,0xab9505e12dfab8ab,0xfa12dff02dfe02df,0xdff12df7f1df712d,0xd12df81fc12dfb81,0x650df3ab3ab7bab1,0x20f7b3ab3012df13,0xcab8e12df30abaab,0xb6af138032df3a3f,0x22dfb80dfc12df37,0xc4537b27b3a61df3,0x12df131132df7b21,0x422dfab3812df7b2,0xc07b03ab7b3b61df,0xf37bfc3080df303f,0xfc622df080dfd12d,0xa3ab3ab6ab9ab7b3,0xab6ab03ab7bab3fc,0x050505d2df4c02df,0x12df612df412dfab,0xdfdcff12df912dfb,0x522df422df4bf322,0x7b67b312df686150,0x22df31317b722df5,0xb3ab1317bab13fca,0x2351b22df01313a7,0x3ab131c22df31313,0xb3aba650df3ab6ab,0xd02df06ab8b3ab9a,0xfca22dfab0563df1,0xbc22df0b22df50ab,0x9f045ab07bd22dfa,0xf50f22dffc080ab3,0x3ab0ab132df0032d,0x37b17b20970df7b0,0xf332df970df232df,0xf17b031317b3c61d,0x686351432df6970d,0xb07b67b532df697b,0x12b12b10403b0103,0x16becf99f212cc27,0x1212104b02040b5f,0xf0d12c12c732df1a,0x82df36c0b15c732d,0x0b372df36ca72dfa,0x36c1b32dfc32df30,0x39b3270df932df31,0x6cb72df0b6ca32df,0xdf152df302372df3,0xdfe32df3136c1542,0xacaacf32df353c70,0x0a0fca0a2df3a2df,0x242df5142df960df,0x2df1960df191df01,0x2342df960dfd1f44,0x27c2dfdd8e2df2dd,0x02df0142df5842df,0x32df742df6f02dfe,0x42df291df8f1df2e,0xf328c2dfcc231f06,0x2bb27b1012df242d,0x0e53df25ca42df21,0x0842df236452df06,0x1c03df2b2501521b,0x0df642df01206af3,0xb23030fc303123b7,0x532df6a312df7b67,0x03df1c21c42df210,0x2df3342df59c2dfd,0xf32dfd42df311c21,0xf77f3a42df525231,0x1e03df0c2131591d,0x1a452df211bac2df,0x12121e70df742df3,0x15d42df159e1df10,0xc2df01b16e70df1b,0x92f42df021bb023b,0x0442df3cc2df01b1,0x1df02010042df3a3,0x0df02052df0513ee,0x5512df0952df60a7,0x570d57e52df862df,0x0df66b66b2562757,0xf5c6b6a52df6b255,0x362dff52df626c2d,0x62df67612df412df,0x91df162df2d52df5,0x4f30f662df262df6,0x52df6b606b462dff,0x62df7063df5c6b6b,0x2df791df2550df20,0xac30383012b0f076,0x2df490dfb62df313,0x8c62df353d61dfd6,0xdf7c3cd7cd3f3fb3,0x2df37c316ffb3b32,0xd3e61df072dfcde6,0xf3fbcd7c0f62df3c,0xf3cd326ffb37c129,0x1313103cd37c172d,0x459b30d3235272df,0xf952df0b4a2df00b,0xb45f50df56c5e52d,0xff0f6bf0b6c0b6c0,0xf4e2df9572dfb02d,0xdf6a2df5a2dfe62d,0xb672df6c50bdd932,0xe32df712dfb62df0,0x772df9f1df0b4545,0xdf30b1472df891df,0x0bcc30b77a2df203,0x972df3530b3130b3,0xdf2029a2df00b434,0xdf354b56c0b6c672,0x01ff62df382df821,0xdf53a8f0ba32df9b,0xb982df5812df3c62,0x7b3f32dfd72df9b4,0xb3f61dfe72df0b53,0x3df37f349b0b9b37,0x3231c301fba2dfa4,0x357ff72df0b4b34b,0xbb91dfa91df972df,0x2b8f30bc72df39b0,0xb6c1ca2dfb43df30,0x72df3a82df6c3130,0x9b36c282df170df4,0x43df30b36cc72df3,0x6c30b6c0b7ea2dfc,0xdf30bd72df3530b3,0x482dfc02df0b4082,0xaa2df072dfd43df0,0xdf752df0b6cfa2df,0x6c912dfd62df5a52,0x2df0b4545d52df0b,0x72dff72dfc91df77,0xdf1cd306d1182dfe,0x336f93c32df03340,0x82df340df572df31,0x382df3340df3e3f4,0x13130b10b2df310b,0xb2df00b430c1510b,0x30b6c0d1f50df0b2,0x0b30b7c0b5b2df39,0xf0b4682df30b30b3,0xf172df0882dfd02d,0x852df0b6b2df3b2d,0xc0b6c272df5b52df,0xf1782dfd91df0b46,0xf139317c306d340d,0x30b7361340df882d,0x31904b3630360b1b,0x1b383340df302101,0xdf938b82df340323,0x2df37b042df03f82,0x379fd82dfa50dfc8,0x32df0b82df84047b,0xfc31df87bfe0df9d,0xf092df0e82dfa50d,0x8b4b0a50df4b371d,0xb3590df1cd30234b,0x590df592df313231,0x5692df357cf892df,0x132317c302792df3,0x3b15992df15a92df,0xab529e2df5085103,0x0585592df45dd59d,0x1df9db62df142df6,0x0fc92dfbcd92dfaf,0xf34b5cc39d1ab56c,0x353242df1515692d,0xdf34b51c32314b35,0x2df3342df9b15792,0xf9b0fcbc3537b5c6,0xc3ac9b0bc31ba33d,0x392df69d0ab637bb,0xff52df5c05892df4,0x92df6d92df9dd62d,0xdf30e92df5c541ff,0x82df3442df039b92,0xf92dfc80dfc92dfb,0x92df1519d39d38cf,0x1531513135b35139,0x0da92df1492df605,0xa2df5c510f09d05c,0x1f05ac5805340952,0x8b0a1df585602d5e,0xdf38b9b8b58b540f,0x5b2df7c3460df2b2,0x460df37cfb7c37c3,0x3231232037c4a2df,0xfcd5a2df37b3131b,0xfb3cd7b671dfaa2d,0x192dfcdfb8a2df7b,0x3292df7cda2dffb3,0xea2dffb7cfb9a2df,0xb6a2dfcd3542df7c,0x7a2df771dffa2dff,0x2dfcd2a1df1a1df3,0x356ffb3ca2df7cba,0x2df313cd123cd320,0xdfb1b2df37ccd13b,0xcd460df34b2df7cc,0xb2dffb6b2df7ccd1,0x3f7ccda9f3a1df30,0x3712359d15c05052,0x09d1531514351517,0x2df062df5c04509d,0xb2df5c550f09d727,0x2df715c050450eb8,0x2df0ebd7f16b022a,0x0df0cc0719b2df8b,0x51113df51029cb9c,0x52c232df952be2df,0xf2c64a12df50b5dd,0xc1356bcab2dfbf1d,0x0000351532c3cc32]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[JN,Jf,Jd,Jb,Jl,Jg,Ja],[JN,Jf,Jd,Jb,Jc,Jv,Ja],[JN,Jf,Jd,Jb,Jc,Ji,Ja],[JN,Je,Js,Jb,Jc,Jg,Ja],[JN,Je,Jd,Jb,Jc,Ji,Ja],[JN,Jd,Jb,K2,Jc,Jg,Ja],[Kj,Jd,Jb,J3,Jc,Jg,Ja],[Kj,Jd,Jb,J3,Jg,Ja],[Kj,Jd,Jb,Jc,Jg,Ja],[Jf,Qb,Jd,Jb,Jc,Jg,Ja],[Jf,Kx,Jd,Jb,Jc,Ja],[Jf,Ky,Je,Jd,Jb,Jc,Ja],[Jf,Ky,Jd,Jb,Jc,Ja],[Jf,JR,Js,Jb,Jc,Jg,Ja],[Jf,JR,Jd,Jb,Jl,Jg,Ja],[Jf,JR,Jd,Jb,Jc,Ji,Ja],[Jf,Je,Ju,Jd,Jb,Jg,Ja],[Jf,Je,Js,Jb,Jl,Jg,Ja],[Jf,Je,Jd,JU,Jb,Jg,Ja],[Jf,Je,Jd,Jo,Jb,Jc,Ji,Ja],[Jf,Je,Jd,Jb,Jl,Jg,JK],[Jf,Je,Jd,Jb,Jl,JP,Ja],[Jf,Je,Jd,Jb,Jl,Ji,Ja],[Jf,Je,Jd,Jb,KB,Jg,Ja],[Jf,Je,Jd,Jb,QU,Jg,Ja],[Jf,Je,Jd,Jb,Jc,K3,Ja],[Jf,Je,Jd,Jb,Jc,Jj,Ja],[Jf,Je,Jd,Jb,Jc,Ji,Ja,JK],[Jf,Je,J9,Jb,Jc,Jg,Ja],[Jf,Kr,Jd,Jb,Jc,Jg,Ja],[Jf,KW,Jd,Jb,Jc,Jg,Ja],[Jf,XD,Jd,Jb,Jc,Jg,Ja],[Jf,Qw,Jd,Jb,Jc,Jg,Ja],[Jf,KM,Jd,Jb,Jc,Jg,Ja],[Jf,Jk,Jd,Jo,Jb,Jg,Ja],[Jf,Jk,Jd,Jb,JT,Jg,Ja],[Jf,Jk,Jd,Jb,Jv,Ja],[Jf,Jk,Jd,Jb,Jg,Ja,JK],[Jf,Jk,Jd,Jb,Jg,Ja,JG],[Jf,Jk,JA,Jb,Jg,Ja],[Jf,Jk,Jb,Ji,Ja],[Jf,Ju,Jd,Jb,Jg,Ja],[Jf,Js,Jo,Jb,Jc,Jg,Ja],[Jf,Js,Jb,JT,Jc,Jg,Ja],[Jf,Js,Jb,Jl,Jg,Ja],[Jf,Js,Jb,Jc,Jv,Ja],[Jf,Jd,K0,Jb,Jc,Jg,Ja],[Jf,Jd,Kz,Jb,Jc,Jg,Ja],[Jf,Jd,J9,Jb,Jc,Jg,Ja],[Jf,Jd,J5,Jb,Jc,Jg,Ja],[Jf,Jd,Km,Jb,Jc,Jg,Ja],[Jf,Jd,JU,Jb,Jg,Ja],[Jf,Jd,JM,Jb,Jc,Jg,Ja],[Jf,Jd,Q9,Jb,Jc,Jg,Ja],[Jf,Jd,0xd0f0d0f0d0f0d0f0,Jb,Jc,Jg,Ja],[Jf,Jd,0xdcfcdcfcdcfcdcfc,Jb,Jc,Jg,Ja],[Jf,Jd,JO,Jb,Jc,Ja],[Jf,Jd,Va,Jb,Jc,Jg,Ja],[Jf,Jd,0xddffddffcccccccc,Jb,Jc,Jg,Ja],[Jf,Jd,0xe0c0e0c0e0c0e0c0,Jb,Jc,Jg,Ja],[Jf,Jd,QN,Jb,Jc,Jg,Ja],[Jf,Jd,XR,JA,Jb,Jg,Ja],[Jf,Jd,Kn,Jb,Jc,Jg,Ja],[Jf,Jd,VM,Jb,Jc,Jg,Ja],[Jf,Jd,JA,Jo,Jb,Jc,Jg,Ja],[Jf,Jd,JA,Jb,Jl,Jg,Ja],[Jf,Jd,JA,Jb,Jc,Jv,Ja],[Jf,Jd,JA,Jb,Jc,Jg,Ja,JK],[Jf,Jd,XS,Jb,Jc,Jg,Ja],[Jf,Jd,J1,Jb,Jl,Jg,Ja],[Jf,Jd,Jo,Jb,Jl,Jg,Ja],[Jf,Jd,Jo,Jb,Jc,Jv,Ja],[Jf,Jd,Jo,Jb,Jc,JP,Ja],[Jf,Jd,Jo,Jb,Jc,Ji,Ja],[Jf,Jd,Jo,JT,Jc,Jg,Ja],[Jf,Jd,QO,Jb,Jc,Jg,Ja],[Jf,Jd,KA,Jb,Jc,Jg,Ja],[Jf,Jd,KA,Jc,Jg,Ja],[Jf,Jd,QP,Jb,Jc,Jg,Ja],[Jf,Jd,XW,Jb,Jc,Jg,Ja],[Jf,Jd,Jb,J8,Jg,Ja],[Jf,Jd,Jb,Vc,Jc,Jg,Ja],[Jf,Jd,Jb,QR,Jc,Jg,Ja],[Jf,Jd,Jb,Vd,Jc,Jg,Ja],[Jf,Jd,Jb,Qf,Jc,Jg,Ja],[Jf,Jd,Jb,JT,Jl,Jg,Ja],[Jf,Jd,Jb,JT,Jc,Jv,Ja],[Jf,Jd,Jb,JT,Jc,JP,Ja],[Jf,Jd,Jb,JT,Jc,Ji,Ja],[Jf,Jd,Jb,Ks,Jg,Ja],[Jf,Jd,Jb,QS,Jc,Jg,Ja],[Jf,Jd,Jb,X3,Jc,Jg,Ja],[Jf,Jd,Jb,J2,Jl,Jg,Ja],[Jf,Jd,Jb,J2,Jc,Jv,Ja],[Jf,Jd,Jb,Jl,QT,Jg,Ja],[Jf,Jd,Jb,Jl,VU,Jg,Ja],[Jf,Jd,Jb,Jl,Vh,Jg,Ja],[Jf,Jd,Jb,Jl,Jv,Ja],[Jf,Jd,Jb,Jl,Jg,JK],[Jf,Jd,Jb,Jl,JP,Ja],[Jf,Jd,Jb,Jl,Ji,Ja],[Jf,Jd,Jb,KB,Jg,Ja],[Jf,Jd,Jb,K2,Jg,Ja],[Jf,Jd,Jb,QU,Jg,Ja],[Jf,Jd,Jb,J3,Jg,Ja],[Jf,Jd,Jb,Jc,K3,Ja],[Jf,Jd,Jb,Jc,Kc,Ja],[Jf,Jd,Jb,Jc,JP,Ja,JK],[Jf,Jd,Jb,Jc,JP,Ja,JG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1662 [0xf51c2301f354a3df,0x313bc4b53531c301,0x63bc1eb2df9b31c2,0xdf62732df5332df0,0x2c5c4b12df50b962,0x35bb2df2c56ab2df,0x432df15150d5312c,0x2c40d50ba62df62c,0x49b0434514db2df6,0x1c2df9b854b8b48b,0xaffb2df504b552df,0xb84b871df2c2df0f,0xc2df360df0a854b8,0xb84b971df3c2df00,0x23123cd3203134b8,0x470df4c2df37b1b3,0x626217b39cf5c2df,0x2df31822df30a2df,0xcbf513df6372dfac,0x850df3131b850df1,0xdf618c2df2c7c2df,0xdf850df1850df8a1,0xf3216123206129c2,0xcb2df31922df1a2d,0xf21b11b5c12582df,0x12c4bdc2df219a1d,0x123531c34b512373,0xf051a22df52c1515,0xf2c562c7732df597,0xc2df2cb0cb50ec2d,0x315151214323120f,0x22dfd02df1530305,0xf9b54d505762df0b,0x1c35151430d1d83d,0x532327532d83df31,0x0d51c5150c22df53,0xdfaa1df2521c4520,0x19351430d35b30d2,0xe83df311c3210150,0x23bc39b7232682df,0x2df6bd22df02a2df,0xf64f393df193df3d,0xf1db2dfb52df952d,0xb72d8f8b2df7782d,0x0cc274ec2dff1f76,0xd2df8dba1dfca1df,0xf4510b5862df0c20,0x140192d2dfdb5004,0xf320680df307b130,0xdf5d2df680df4d2d,0x207b352df0393b71,0xdf580df6d2df3208,0x2360307bc71df7d2,0x4064b460636320f9,0x38d2df4350c1b402,0xf14141b3db024f30,0x02df1e2df52bce2d,0x2df2bc12dfbd2dfb,0x4b9ffe2dfcf1df64,0x20f02bad2df0402b,0xdfdf1df20f09ab05,0x040e2dfbd2df00f2,0x12df09bde2df2dd9,0x472df49b2e2dfddd,0xdf22f2dfddef1df2,0x141204ad2dfddfa1,0x0b45742dfee2df0c,0x43f2df0c502df424,0x4040ed2dfae1df42,0x4509c92df4050cdd,0xce82dfc82df0c2df,0xf0244f2df602df08,0xf95248cdd904fe1d,0xee2df6842df2e12d,0xff1df931df2672df,0x0f950ae2df527f20,0xfde2df260fce2dff,0x12df71f0f2dfd92d,0x3f2dfab2df162dff,0x2df002df772df11f,0x2df72fd0f4f2dffe,0x2df95ef2df20751f,0xc872df45942df202,0xf5f1df2641df9523,0xf294cf2df23cff2d,0xf1232b12b32bdf2d,0x32120f1320f30320,0x972df4ba42df214b,0x3dfcc324b21434b2,0xb63f4bcc24b24b10,0xf05e2df34f0524b6,0xf34f04b381dfe43d,0x4f7054b1b5256f2d,0xf34f04b053dfbb53,0xf24f0964bbb76f2d,0x481df353dfdb6e2d,0x09541b49f2dfdb01,0xa53df07e2dfd50df,0x3dfd50df015581df,0x2d5e0f0151b52530,0xd50df0c53df70960,0x02d551f0150303df,0x703df3075d53df27,0xe9f23b42df2122df,0x41df941df3403df5,0x03df270f803df30a,0xb32f9f33b13b3036,0x3ba03df303403df3,0xb7b0ab3503df3b30,0xf27bab77b0ab7b3a,0x222df03a2df5e53d,0xb72dfe03df5e22df,0x270bb1df8e2df21b,0xf2cbf06b0b03df6b,0x23d03df292f0c03d,0x38cb1df30b30b303,0x3500b1b30b7131df,0xb1b30b73030f03df,0xdf53531b39d057b0,0x45f0151b59d809e2,0x202b93df602602d5,0x151b520f21df50b0,0x532c54f22df52520,0x0eb1dffb1dfae2df,0x3df2c501b52c1c53,0x2c0be2df53409521,0x602c502c1b5113df,0xce2df3032dff93df,0xf450132df512b101,0xd310c1df52350a3d,0x37f151c5276f51c2,0x1a3dfbc0bc413df2,0x3df021b0de2df234,0x413df01213df1b74,0x0ee2df5452df0c32,0xc0519602501510c1,0x3417d9b351113df2,0xfd9f1613df2b3135,0x0366f12b314c1c1d,0x3df160dfad2df013,0xa2a3df31160df181,0xf523df532b7b2b13,0xb0322df913dfc02d,0x2c1dffe2df262df2,0x3df613df2b0402b4,0xa80dfbd2df030371,0x13030132bf1913df,0x31950df1a13df4d0,0xcd2df313131c93df,0x950df1b13df950df,0x0dfd93dfa1950df1,0x2df950df3134ba95,0x0df4bacfc13df6dd,0x1313e93df4b5c195,0xd13df870dfed2df0,0x0a12302b31870df1,0x3df5f13dfac52525,0xf9bb7f83c1df0100,0x3d4fac3bf8b1e13d,0xf171023df4d01230,0x2123031e13df290d,0x0dffd2dff41df101,0xdf1340df1323df29,0x39b231b3e13df290,0xdf0e2df0130223df,0xf1780df1423df780,0x0122a3df1313f93d,0x1523df880df1e2df,0xdf20f3137b1880df,0xdf03038b14351623,0xb7b93913123033a3,0xf20f362df0ab0538,0x23df913df8b00f2d,0x82723df623df8b44,0xdf27bc42df2722df,0xb1823df9b44f84c1,0xb12b7ba23df296f8,0x23df2b120af12b12,0x7b923df2b102b7b8,0x2f41823df5141232,0xa23df2107b07b215,0x4543982df4511c41,0x143454b0c4b1c49b,0x414832df7b4b7b42,0x1c4b32413df3147d,0x2312c72df4be23df,0x41434b133df1c424,0x3df9b3abf0a3df52,0x3134b01f3d42dff2,0x1434b67f233df0c5,0x7b1c375324bfd40c,0x7c1df2d72dff23df,0xdf5d23df232537b3,0x62df2057422df623,0x2dff72df233df454,0x5458c1df151df2e7,0x033df273f4613df2,0x42df333df9b14b35,0x433dfdb525db313e,0x313a4b9b1434b89f,0x434b533df1c52525,0xf42df294b324b5c1,0x9b854b9b1434b24b,0x58c04b052df633df,0xb8b84bbcf733df02,0xdf7b1b9b1b9b7324,0xb39c1df2082dfb33,0xa3dfbcd23df27b37,0xb1bf3a3df3531df1,0xf37ba82dfeb2df31,0x743dfbc2e2df060d,0xfbc3103df0c781df,0xf7b37b3060dfac1d,0x10c329be23df060d,0xdf35ce1df30c30c3,0x1bb33df30c735f23,0x9f82df3a3030c1b3,0x3df8b31f1df8b8c3,0x000032d33df93263]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[Jf,Jd,Jb,Jc,Jj,Ja],[Jf,Jd,Jb,Jc,JQ,Ja],[Jf,Jd,Jb,Jc,Ji,Ja,JK],[Jf,Jd,Jb,Jc,Ji,Ja,JG],[Jf,Jd,QQ,Jc,Jg,Ja],[Jf,Jd,JH,Jc,Jg,Ja],[Jf,K0,Jb,Jc,Jg,Ja],[Jf,Kz,Jb,Jc,Jg,Ja],[Jf,J9,Jb,Jc,Jg,Ja],[Jf,J5,Jb,Jc,Jg,Ja],[Qb,Je,Jd,Jb,Jc,Jg,Ja],[Ky,Je,Jd,Jb,Jc,Ja],[0xaaa0aaa0a0a0a0a0,Jd,Jb,Jl,Jc,Jg,Ja],[Q6,Je,Jd,Jb,Jc,Jj,Ja],[JR,Je,Jd,Jb,Jc,Jj,Ja],[XB,Je,Jd,Jb,Jc,Ji,Ja],[XC,Je,Jd,Jb,Jc,Ji,Ja],[0xaaaaaaaaa000a000,Jd,Jw,Jb,Jc,Jg,Ja],[QK,Jk,Jd,Jb,Jc,Jg,Ja],[QK,Jd,Jb,Jc,Ji,Ja],[Je,0xaf00af000f000f00,Jd,Jb,Jc,Jg,Ja],[Je,Kr,Jd,Jb,Jc,Jg,Ja],[Je,XD,Jd,Jb,Jc,Jg,Ja],[Je,Qw,Jd,Jb,Jc,Jg,Ja],[Je,XE,Jd,Jb,Jc,Jg,Ja],[Je,0xc000c000f0f0f0f0,Jd,Jb,Jc,Jg,Ja],[Je,KM,Js,Jb,Jc,Jg,Ja],[Je,KM,Jd,Jw,Jc,Jg,Ja],[Je,KM,Jd,Jo,Jc,Jg,Ja],[Je,Qx,Jd,Jb,J3,Jg,Ja],[Je,Jk,Jd,Jo,Jb,Jc,Jv,Ja],[Je,Jk,Jd,Jb,J3,Jg,Ja],[Je,Jk,J9,Jb,Jc,Jg,Ja],[Je,Jk,Jo,Jb,Jc,Ji,Ja],[Je,Jk,Jb,Jc,Jj,Ja],[Je,Jk,Jb,Jc,JQ,Ja],[Je,Jk,Jb,Jc,Ji,Ja,JG],[Je,KX,Jd,Jb,Jc,Jg,Ja],[Je,KI,Jd,Jb,Jc,Jg,Ja],[Je,KI,Kz,Jb,Jc,Jg,Ja],[Je,KY,Jd,Jb,Jc,Jg,Ja],[Je,KY,J9,Jb,Jc,Jg,Ja],[Je,KZ,Jd,Jb,Jc,Jg,Ja],[Je,Ju,Jd,Jo,Jb,Jc,Jg,Ja],[Je,Ju,Jd,Jb,Jl,Jg,Ja],[Je,Ju,Jd,Jb,Jc,Jv,Ja],[Je,Ju,Jb,Jc,Ji,Ja],[Je,Js,JM,Jb,Jc,Jg,Ja],[Je,Js,Q9,Jb,Jc,Jg,Ja],[Je,Js,J1,Jb,Jc,Jg,Ja],[Je,Js,Jw,Jb,Jl,Jg,Ja],[Je,Js,Jw,Jb,Jc,Jv,Ja],[Je,Js,KO,Jb,Jc,Jg,Ja],[Je,Js,Jo,Jb,Jc,VX,Ja],[Je,Js,Jo,Jb,Jc,Ji,Ja],[Je,Js,Jb,J8,Jc,Jg,Ja],[Je,Js,Jb,Jc,Jj,Ja],[Je,Js,Jb,Jc,JQ,Ja],[Je,Js,Qg,Jc,Jv,Ja],[Je,Jd,Ke,Jb,Jc,Jg,Ja],[Je,Jd,XK,Jb,Jc,Jg,Ja],[Je,Jd,Qe,JM,Jb,Jc,Jg,Ja],[Je,Jd,Qe,Jb,Jc,Jg,Ja],[Je,Jd,XL,Jb,Jc,Jg,Ja],[Je,Jd,JU,JM,Jb,Jc,Jg,Ja],[Je,Jd,JU,Jw,Jb,Jg,Ja],[Je,Jd,JU,Jo,Jb,Jc,Jg,Ja],[Je,Jd,JU,Jb,Jc,Jv,Ja],[Je,Jd,JU,Jb,Jc,Jg,Ja,V1],[Je,Jd,JU,Jb,Jc,Jg,Ja,0xffffffffcf00cf00],[Je,Jd,JU,Jc,Jg,Ja,JG],[Je,Jd,Qz,Jo,Jb,Jc,Jg,Ja],[Je,Jd,Qz,Jb,Jc,Jg,Ja],[Je,Jd,0xcf0fcf0f00000000,Jb,Jc,Jg,Ja],[Je,Jd,0xcf0fcf0fcc00cc00,Jb,Jc,Jg,Ja],[Je,Jd,0xcfcccfcc00000000,Jb,Jc,Jg,Ja],[Je,Jd,JM,Jo,Jb,Jc,Jg],[Je,Jd,JM,Jb,Jl,Jc,Jg,Ja],[Je,Jd,JM,Jb,Jc,Jv],[Je,Jd,JM,Jb,Jc,Jv,Ja],[Je,Jd,JM,Jb,Jc,Jg,Ja],[Je,Jd,JM,Jb,Jc,Ji,Ja],[Je,Jd,Q9,Jb,Jl,Jc,Jg,Ja],[Je,Jd,0xcfffcfff00000000,Jb,Jc,Jg,Ja],[Je,Jd,VI,Jb,Jc,Jg,Ja],[Je,Jd,Va,Jb,Jc,Jg,Ja],[Je,Jd,XN,Jb,Jc,Jg,Ja],[Je,Jd,0xdfdfdfdf00000000,Jb,Jc,Jg,Ja],[Je,Jd,XQ,Jb,Jc,Jg,Ja],[Je,Jd,Kn,Jb,Jc,Jg,Ja],[Je,Jd,JA,Jb,Jc,Jg,Ja,JK],[Je,Jd,J1,Jo,Jb,Jc,Ji,Ja],[Je,Jd,J1,Jb,Jc,Jv,Ja],[Je,Jd,J1,Jb,Jc,Jg,V2],[Je,Jd,J1,Jb,Jc,Ji,Ja],[Je,Jd,J1,Jc,Vh,Jg,Ja],[Je,Jd,0xf000f00050005000,Jb,Jc,Jg,Ja],[Je,Jd,0xf000f000c000c000,Jb,Jc,Jg,Ja],[Je,Jd,Jw,Jo,Jb,Jc,Ji,Ja],[Je,Jd,Jw,Jb,Jl,Jv,Ja],[Je,Jd,Jw,Jb,Jl,Jg,V2],[Je,Jd,Jw,Jb,Jl,Ji,Ja],[Je,Jd,Jw,Jb,KB,Jg,Ja],[Je,Jd,Jw,Jb,K2,Jg,Ja],[Je,Jd,Jw,Jb,QU,Jg,Ja],[Je,Jd,Jw,Jb,Jc,Jj,Ja],[Je,Jd,Jw,Jb,Jc,JQ,Ja],[Je,Jd,Jw,Jl,Vh,Jg,Ja],[Je,Jd,Jw,Jc,Ji,Ja,JG],[Je,Jd,0xf000f000faaafaaa,Jb,Jc,Jg,Ja],[Je,Jd,KO,Jb,Jl,Jg,Ja],[Je,Jd,KO,Jb,Jc,Jv,Ja],[Je,Jd,KO,Jb,Jc,Ji,Ja],[Je,Jd,0xf050f05050505050,Jb,Jc,Jg,Ja],[Je,Jd,VN,Jb,Jc,Jj,Ja],[Je,Jd,Jo,Jb,Jl,Jc,Ji,Ja],[Je,Jd,Jo,Jb,Jc,Jj,Ja],[Je,Jd,Jo,Jb,Jc,JQ,Ja],[Je,Jd,XV,Jb,Jc,Ji,Ja],[Je,Jd,QO,Jb,Jc,Ji,Ja],[Je,Jd,Jb,XX,Jc,Ji,Ja],[Je,Jd,Jb,VP,Jc,Jg,Ja],[Je,Jd,Jb,XY,Jc,Jg,Ja],[Je,Jd,Jb,0xf500f50055005500,Jc,Jg,Ja],[Je,Jd,Jb,J8,Jl,Jg,Ja],[Je,Jd,Jb,J8,Jc,Ji,Ja],[Je,Jd,Jb,0xf555f55500000000,Jc,Jg,Ja],[Je,Jd,Jb,Vc,Jc,Ji,Ja],[Je,Jd,Jb,X0,Jc,Jg,Ja],[Je,Jd,Jb,X1,Jc,Jg,Ja],[Je,Jd,Jb,Ks,Jl,Jg,Ja],[Je,Jd,Jb,Ks,Jc,Jv,Ja],[Je,Jd,Jb,0xfcccfccc00000000,Jc,Jg,Ja],[Je,Jd,Jb,QS,Jc,Ji,Ja],[Je,Jd,Jb,J2,Jc,Jj,Ja],[Je,Jd,Jb,Kd,Jc,Jj,Ja],[Je,Jd,Jb,X5,Jc,JQ,Ja],[Je,Jd,Jb,Jl,Jc,Jj,Ja],[Je,Jd,Jb,Jl,Jc,JQ,Ja],[Je,Jd,Jb,KB,Jc,Ji,Ja],[Je,Jd,Jb,K2,Jc,Ji,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1365 [0x723dfe92df24a3df,0xe33df6b7522dfc8f,0x2dfa52dfe7f643df,0xcc1f2df2182df4bb,0x3df6bbc1dfcc1df2,0x043df4713df8aff3,0x33dfb23df2b6f05f,0xdf743df6622df060,0xb2f2df2282df4c52,0xdf204813df01af21,0x62df0c14133dfc23,0xf42413f2df40b455,0x3df40c0d13dfde1d,0x0c443df46b40c723,0xf8b5662df0f92df5,0x8c092dfd82df3c2d,0x42f1df8b8c04f2df,0x0043df48c733df40,0x70df0a850db543df,0x81df943df03e2df7,0xf9086d034b8b84b1,0x40df83152df0c43d,0x1dfd43df6d4e2df3,0xf80d1df01203df28,0xfb43df1a43df340d,0xf07f2df34f0a9a33,0xb5c134f4b5cff43d,0xfbb8f2df34f0a7a4,0x364bbb134f4b153d,0xf04b252df253df69,0x1df453df0af2df24,0x0a8a4bdb124f4bd5,0xb53df0553dfd50df,0x1df01653df5e41df,0x853dfd50df61f8f4,0xc32024beaf953df1,0x131f53df31312317,0x8d4154b10b121210,0x6b9b2df76ba02df0,0xcb03d1df4d1df6b0,0xfec2df1712db2df1,0xfcbe50df351df7f7,0x15c0d15c1cb05d1d,0xdf53135eb0cb6050,0xf04463df8b4090c2,0x15eb0eb463df3c2d,0xf1563df3120217b5,0x50c0400c30303620,0x24f4cb09524f9b40,0xdb05b4cb403db2b4,0x1403030db0403401,0x0841df950fb2df9b,0x31ad2df4663df8b4,0x2df9b863df1783df,0xdf8b40841df9500c,0x24096e2dfdbcb963,0x4102dffe2df2b4d4,0xdf272b763df0402b,0xf302df6f1df271f2,0xbc0dfa63df6b202d,0x6f5bfb63df4763df,0x50df2dd2f2df272c,0x204863df0402df25,0x8c7463df04f2df40,0x3df8b4702df8b8c4,0xd63df0b63df48c96,0x99b5f2df150df0db,0xdf34fcbe63df8b40,0xbf63df5c4099b6f2,0xdf5c4098f2df34fc,0x99b9f2df24fcb073,0x2df24fcb173df040,0x4fcb273dfdb409af,0xb8c04db3dbbf2df2,0xb8b3cf2df4373dfd,0xdf9b40b35473df02,0x09bdf2dfa7f04573,0x2df209b24773df02,0x2741df0cbff2dffc,0x573df204473df2ec,0x103b403b131673df,0x13533b03b13973df,0xf31323151435b353,0x2b12b4d1511d1215,0xdf520d512b12b4d1,0x6b2dc212cc271003,0x12cc20283febc5f1,0x50df012172021020,0x95693df8b5303dfd,0x505955f0051df150,0xb3105250793df151,0x3b4b41df308d1df3,0xb42af403dfa73df5,0x03df53b9b432b9b3,0x43b0233b0432b505,0x431302038cb41df1,0xc41df39b0603df20,0x48c51cf10232049b,0x3df4902b50232025,0x0903df5342b34080,0x33b32b02b9b432b5,0x153b01515303b33b,0x3df433af3b303013,0x1df973dfa03df0b7,0xf1013033ba73df14,0x3df10329b9c0973d,0x3b9033b03b133bb7,0xdfd73df0403b03b0,0x3b0303b0303b3c73,0x023cb0cba043b053,0x900b9bf30300b30b,0xd54f02d1505a1535,0x2dcb032573010139,0x0d50195113df9b10,0x4f00c43902c05015,0x09b148b470501510,0x418b19b3f73df9b2,0xb2b144af2b507f15,0xe6f15412be73df48,0x48b151303130d545,0x18b214319b283df1,0x505dd1df251538b4,0x15135183df2458b1,0x2a2df31303130d53,0x6b05af87f212e8f0,0xb8be73df74f293df,0x483df02f6fb3f8be,0x83df0583df4ec0df,0xdf0202020183df20,0x283df0412c3f4f73,0x408c8b048b1547b2,0x15315583df48c48b,0x48b2b03b01035143,0x7b0da0d683df3b50,0xdf6b601df8d78d31,0x6b06b35f0e1df1e1,0x2b2e1df02b613df0,0x3df012713df12b41,0x3e1dfeb01451df76,0xf09af10ed12e73df,0xf73dfeb863df813d,0xdf0eb502b12b1012,0xb12d0125104d1a13,0x8c0340acb152b102,0x515151e13df51490,0x58b151515151a09b,0xc7f059b02f13df52,0x10da883df8b58b15,0x104d04d023df19b3,0x41823df514d12517,0x9b14121923df519b,0x54052b351a23df21,0x212b102b02b12b90,0xbaaf16b2138f0120,0xf6b16bb23df28d0e,0x3df86f04e1df5e1d,0x6b0b93f983df6b08,0x202020ddc23df202,0x3df20d2df04db2df,0x3df6e1df412cf403,0x0df2d6f4183df0e7,0x9b04133df21c216d,0x5424283df0f73df4,0xb454549b052433df,0xb052533df41c5ebd,1170556233]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[Je,Jd,Jb,J3,Jc,Ji,Ja],[Je,Jd,Jb,J3,Ji,Ja],[Je,Jd,Jb,Jc,0xff0aff0a0a0a0a0a,Jg,Ja],[Je,Jd,Jb,Jc,VT,Jg,Ja],[Je,Jd,Jb,Jc,0xffff0c0c0c0c0c0c,Ja],[Je,Jd,Jb,Jc,JP,Ja,JK],[Je,Jd,Jb,Jc,0xffffc0c0c0c0c0c0,Ja],[Je,Jd,Jb,Jc,Vi,Ja],[Je,Jd,Jb,Jc,Jj,JQ,Ja],[Je,Jd,Jb,Jc,Jj,Qj,Ja],[Je,Jd,Jb,Jc,Jj,KP],[Je,Jd,Jb,Jc,Jj,JG],[Je,Jd,Jb,Jc,Yc,Ja],[Je,Jd,Jb,Jc,KK,Ja],[Je,Jd,Jb,Jc,VV,Ja],[Je,Jd,Jb,Jc,Vj,Ja],[Je,Jd,Qg,Jc,Jv,Ja],[Je,Kz,Jw,Jb,Jc,Jg,Ja],[Je,Kz,Jb,Jc,Ji,Ja],[Je,Kz,Jb,Jc,Vk,Ja],[Je,0xccccccccfcccfccc,Jw,Jb,Jc,Jg,Ja],[Je,J9,Jw,Jb,Jc,Jg,Ja],[Je,J9,Jb,Jc,Ji,Ja],[Je,J9,Jb,Jc,Vl,Ja],[Je,Qy,Jb,Jc,Ji,Ja],[Je,Qy,Jb,Jc,0xffffccccffffffcc,Ja],[Je,Km,Jb,Jc,Ji,Ja],[Js,KN,Jb,Jg,Ja],[Jd,JA,Jb,Jc,Jg,Ja,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 278 [0x3df403c2df54a3df,0x050963df9b08c073,0xb663df2c2df0eb04,0x043843df4315eb0e,0x210c3102948c0434,0xd83df151910c104f,0x1b11be83df10c04f,0x1df2dd202072010c,0x204783dfbaf06b8e,0x63dff33df020cc20,0x81df0201a63df073,0x83df016b483df018,0xeb1035f202c83dfb,0x3df043df020dc020,0xf583df3f1df0ebb6,0x12035f094f8c983d,0x2c2f16b2eb1218d2,0xdf8d4143df1d2df0,0x4d31df493df01632,0xfeb1eb551dfc63df,0x6b0eb35f6b04383d,0xeb1651df243df7eb,0x43df0eb6b166b045,0x51029eb0ebd63df5,0x02f63df053df0313,0xb02073df153df0eb,0xf353df031303135e,0xdf453df0eb02173d,0xeb0702020eb02273,0xfc53df0eb0702020,0x8b1565f793df693d,0x7f1993dfbb893df7,0x2cc8bf1a93dfcc21,0xc4509f0c1b93df43,0x00400a3dfe93df40]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 807 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[Qk,Jf,Jd,Jb,Jc,Jg,Ja],[KC,JF,Jd,Jb,Jc,Jg,Ja],[KC,JD,Je,Jd,Jb,Jc,Jg,Ja],[KC,Ka,Je,Jd,Jb,Jc,Jg,Ja],[KC,Jf,Jd,Jb,Jc,Jg,Ja],[KC,Je,Jd,Jw,Jb,Jc,Jg,Ja],[KC,Je,Jd,Jb,Jc,Ji,Ja],[V3,Je,Jd,Jw,Jb,Jc,Jg,Ja],[Jq,JW,Je,Jd,Jc,Jg,Ja],[Jq,Ko,Je,Jd,Jc,Jg,Ja],[Jq,JF,Je,Jd,Jb,Jc,Jg,Ja],[Jq,JD,Je,Jd,Jb,Jc,Jg,Ja],[Jq,JD,Je,Jd,Jc,Jg,Ja],[Jq,Ka,Je,Jd,Jb,Jc,Jg,Ja],[Jq,Jt,Je,Jd,Jb,Jc,Ja],[Jq,JS,Jd,Jb,Jc,Jg,Ja],[Jq,Kq,Je,Jd,Jb,Jc,Jg,Ja],[Jq,JE,Je,Jd,Jc,Jg,Ja],[Jq,Jf,Je,Jd,Jb,Jc,Jg,Ja],[Jq,Jf,Jd,Jb,Jc,Jg,Ja],[Jq,Je,Qd,Jd,Jb,Jc,Jg,Ja],[Jq,Je,Jk,Jd,Jb,Jc,Jg,Ja],[Jq,Je,Jd,Jw,Jb,Jc,Jg,Ja],[Jq,Je,Jd,Jw,Jc,Jg,Ja],[Jq,Je,Jd,Jb,Jc,Ji,Ja],[Jq,Je,Jd,J2,Jc,Jg,Ja],[QD,JF,Je,Jd,Jb,Jc,Jg,Ja],[QD,JD,Je,Jd,Jb,Jc,Jg,Ja],[QD,Jt,Je,Jd,Jb,Jc,Ja],[QD,Je,Jd,Jb,Jc,Ji,Ja],[JJ,Jh,Je,Jd,Jb,Jc,Ja],[JJ,Jh,Je,Jb,Jc,Ja],[JC,JW,Je,Jd,Jb,Jc,Ja],[JC,Ko,Je,Jd,Jb,Jc,Ja],[JC,Jy,Je,Jd,Jb,Jc,Ja],[JC,JD,Je,Jd,Jb,Jc,Ja],[JC,Jh,Je,Jd,Jb,Jc,Ja],[JC,Jh,Je,Jb,Jc,Ja],[JC,JS,Jd,Jb,Jc,Ja],[JC,JE,Je,Jd,Jb,Jc,Ja],[JC,Jf,Je,Jd,Jb,Jc,Ja],[JC,Jf,Jd,Jb,Jc,Ja],[JC,JR,Je,Jd,Jb,Jc,Ja],[JC,Je,Js,Jb,Jc,Ja],[JC,Je,Jd,Jw,Jb,Jc,Ja],[JC,Je,Jd,Jo,Jb,Jc,Ja],[JC,Je,Jd,Jb,J2,Jc,Ja],[JC,Je,Jd,Jb,Jl,Jc,Ja],[K6,Je,Jd,Jb,Jl,Jc,Jg,Ja],[K6,Je,Jd,Jb,Jc,Jg,Ja],[Kb,Je,Jd,Jb,Jl,Jc,Jg,Ja],[Kb,Je,Jd,Jb,Jc,Jg,Ja],[V9,Jh,Je,Jb,Jc,Jg,Ja],[J6,Jf,Jd,Jb,Jc,Jg,Ja],[JW,Jh,Je,Jb,Jc,Jg,Ja],[JW,Jf,Jd,Jb,Jc,Jg,Ja],[JW,Je,Js,Jb,Jc,Jg,Ja],[JW,Je,Jd,Jb,Jl,Jc,Jg,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 807) (nx := stop_x_7) (decHints stop_P 1217 [0x913df4d2dfadb3df,0xdf2f2dfa713df8a2,0xb1ba2ac03dffd3f2,0xffd3134bafdc1fa4,0x5c1fd4b11f00f690,0x69f261dfa1f2a74b,0x1f7143a1f7a1f7a1,0x21709c0a881df30a,0x50101315407581df,0x4707a02507040152,0xdf5d2dfafd422f70,0xfda21f2dfa8a2a13,0xba721fa1b2ac03df,0xfd4ba0f1bfd73134,0xdf3121b3df54b1b1,0x73df52373df3a083,0xeb1beb313513ac2a,0xa83dfeb0eb2b3df7,0xa3df7eb2f93dfeb2,0x1045eb22f7eba0fe,0x4c54c124b3df5eb7,0x31358bac32973df5,0x30f9c0df08f14d1f,0x4f121b0f0350dfcb,0x01741f1bd1bd11d8,0x0140f09521210a1f,0xb213cb50f3cb0cb4,0x5f409381df21210d,0x29c8143010a5f319,0x0f01d7f40f39c29c,0x3092f9c0e2f70f46,0xd0f45fdbe0f1451f,0xdb04db0db09cdb9c,0x0444fdb04db160f0,0x21cc1df011b121db,0x0f61f1eb9c1df121,0xd121f52df055f14d,0x1bde0f14b11b121b,0x0db1db0db01bd54f,0xf17140135f465f01,0x0dfcba2f50f64f40,0xba1d13df3175f039,0x21212c2df01a4b74,0x34031b323db2df51,0xa2f1313135f3864f,0x4b13185fcb31430f,0x3df6d2df4bafa2df,0x3dfbd4bbd4c4b2b1,0x34f1f381b4b24bb0,0xc7f1f7fdb131fe7f,0xdbb2fbd51f3c2f13,0x4b84b1bd4b61f74f,0x40db1db0db014bdb,0xdf41cb840135f49c,0x2b42333df4db1d33,0x7f341b2f4cbdd4db,0x04d2fdbcb1435f4b,0x14c1bd215b3df014,0x313ac323973df512,0x4e1f314118f31340,0xf313131d21d21d81,0xc0df28f41bdc0f64,0x11d55fb5fdb60f3b,0xb7eb1ddb10f1d1db,0xb2eb6b3df0323dfe,0xeb2e93dfeb2ebede,0xfb0f75f0da3df35f,0xfc5f0154f0474f85,0xf18feb144fd2f445,0xebdbeb0eb41f04b5,0xafc5f1419cc2f121,0x032120101a1f0178,0x591df315cb3cb212,0x1231323032120101,0x21211af211b1710b,0xf2223dfeb0eb2151,0xb2983dfeb0eb8b3d,0xb12eb2121ca3df2e,0xf212df0bbeb0beb0,0xeb20202e02dff02d,0x22dfb22dfdcbb207,0xbaf0d5f58f238f0a,0xdf7ebcafaaf0248f,0xeb68f0eb94f026d0,0x21903f96f129bb72,0x295b91219212980f,0xb9290213bb4f0bf1,0x2bb209c9292faf95,0xb2927295bdc212df,0x0df295bdcbbdc495,0x8f32f1206fc4f17e,0x2132f2121b25b929,0xfe0df171236f9bb7,0x2bbe13df1b2df219,0x3156f6142f3136f6,0xf70b03ffe0df716f,0xf66f21c4f21b4b23,0xf5f33f26f21b2b2d,0xf2a8f4b46f79e0df,0xb7eaf2b4f4bd4f06,0xb212c23f1256f175,0x36f32ac2125b7275,0xf3198f212113f8b1,0x52f211d1288f3186,0x86f12b912d4f1ed1,0x25b2121921002f12,0x66f21a4f456fb8f1,0xf4186f76f5b21eaf,0x210b02f5b52f21f2,0x71f41ca541c19b15,0xdfa0a2a0a41c3143,0x31cafda1cfd1c483,0xa6fc8f41bf1cfd31,0x154515a4f1cfd1fd,0x3e4f4314354121bd,0xb14bf43e8f5181f5,0xf3db0304dba31a4d,0x3bd1db1db1bd4c81,0x131bd601df62f131,0xff8f63fdb43f373f,0xd3bff4f1bd12f453,0x622df120f2f72f1b,0x7d2dfa05f10722df,0x86f2dfb1f82c13df,0x0a88f2dfa4b81b82,0x6f583ff6f0d6fb1f,0xa3fb1f31f893f01e,0x0422df120f5f15f1,0x1f78d2dfab1fb3f1,0xa4b81b6f2dfb1f8b,0x7f1bb1f70a87f2df,0x1f30f8b3f01c3f51,0xdf1217103f1b07fb,0x3df51517c3f17a43,0xf83df52d83df502a,0xb1f1601df5107f51,21]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[JW,Je,Jd,Jb,Jc,Ji,Ja],[Xb,Je,Jd,Jb,Jc,Jg,Ja],[KE,Je,Jd,Jw,Jb,Jc,Jg,Ja],[KE,Je,Jd,Jb,Jc,Jg,Ja],[Qm,Jh,Je,Jb,Jc,Jg,Ja],[Qm,Je,Jd,Jb,Jc,Jv,Ja],[Vp,Je,Jd,Jb,Jl,Jc,Jg,Ja],[Ko,Jt,Je,Jd,Jb,Jc,Ja],[Ko,Jh,Je,Jb,Jc,Jg,Ja],[Ko,Je,Js,Jb,Jc,Jg,Ja],[Ko,Je,Jd,Jb,Jc,Jv,Ja],[Ko,Je,Jd,Jb,Jc,Ji,Ja],[Xd,Je,Jd,Jb,Jc,Jg,Ja],[Jy,Jt,Je,Jd,Jb,Jc,Ja],[Jy,Jh,Je,Jb,Jc,Jg,Ja],[Jy,Jf,Jd,Jb,Jc,Jg,Ja],[Jy,Je,Jk,Jd,Jb,Jc,Jg,Ja],[Jy,Je,Js,Jd,Jb,Jc,Jg,Ja],[Jy,Je,Js,Jb,Jc,Jg,Ja],[Jy,Je,Jd,Jb,Jl,Jc,Jg,Ja],[Jy,Je,Jd,Jb,Jc,Jv,Ja],[Jy,Je,Jd,Jb,Jc,Ji,Ja],[JY,Je,Jd,Jw,Jb,Jc,Jg,Ja],[JY,Je,Jd,Jb,Jc,Jg,Ja],[QH,Je,Jd,Jb,Jc,Jg,Ja],[Ku,Jf,Jd,Jb,Jc,Jg,Ja],[Ku,Je,Jd,Jb,Jc,Jg,Ja],[QY,Jh,Je,Jb,Jc,Jg,Ja],[QY,Je,Jd,Jb,Jc,Jg,Ja],[JF,Jh,Je,Jb,Jc,Jg,Ja],[JF,JE,Jd,Jb,Jc,Jg,Ja],[JF,Jf,Jd,Jb,Jc,Jg,Ja],[JF,Je,Jd,Jw,Jb,Jc,Jg,Ja],[JF,Je,Jd,Jo,Jb,Jc,Jg,Ja],[JF,Je,Jd,Jb,Jl,Jc,Jg,Ja],[Kv,Js,Jb,Jc,Jg,Ja],[Kv,Jd,Jb,Jc,Jg,Ja],[Vt,Je,Jd,Jw,Jb,Jc,Jg,Ja],[Vt,Je,Jd,Jb,Jc,Jg,Ja],[KF,Jh,Je,Jb,Jc,Jg,Ja],[KF,Je,Jd,Jo,Jb,Jc,Jg,Ja],[KF,Je,Jd,Jb,Jc,Jg,Ja],[JD,Jt,Je,Jd,Jb,Jc,Ja],[JD,Jh,Je,Jb,Jc,Jg,Ja],[JD,JS,Jd,Jb,Jc,Jg,Ja],[JD,Jf,Je,Jd,Jb,Jc,Jg,Ja],[JD,Jf,Jd,Jb,Jc,Jg,Ja],[JD,JR,Je,Jd,Jb,Jc,Jg,Ja],[JD,Je,Js,Jb,Jc,Jg,Ja],[JD,Je,Jd,JU,Jb,Jc,Jg,Ja],[JD,Je,Jd,JM,Jb,Jc,Jg,Ja],[JD,Je,Jd,Jw,Jb,Jc,Jg,Ja],[JD,Je,Jd,Jo,Jb,Jc,Jg,Ja],[JD,Je,Jd,Jb,Jl,Jc,Jg,Ja],[JD,Je,Jd,Jb,Jc,Jv,Ja],[JD,Je,Jd,Jb,Jc,Jg,Ja],[JD,Je,Jd,Jb,Jc,Jg,Ja,V1],[JD,Je,Jd,Jb,Jc,Ji,Ja],[JD,Je,Jd,Jc,Jg,Ja,JG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 807) (nx := stop_x_7) (decHints stop_P 1065 [0xf0202ab3df0db3df,0x717f293df0eb093d,0x0127f08b15b0f070,0x151a1ae83df1214d,0x838b358a39b8509f,0x93df9b1aac8250a3,0x6bf5d3facb1f8a81,0x21dfb1fc0f819f01,0x22e1df0bb013fac8,0x2df01b12101bb0dc,0x510211b4a3df023a,0xf0f54c183df9b4c1,0xec1df2157d1e8f41,0x1013c01210212120,0x127b20212121203c,0x20121080f1ac010b,0x00b0212b83df0eb0,0xc14c121017bf241f,0x8c1df12037f14c14,0x12df12010331df10,0xdf8a4c2df8abf10f,0xc81b03b87d4b2bd2,0x31df3b0bbf83b034,0xf3bdbf7d07bcbf0c,0x01931df331dfd31d,0xf39f1ebf7d4b8abf,0x7d43b0d53df3b0b4,0xdf13b09dbf7d02b0,0xdf3b9040fbf3b531,0xb421343df03b0363,0xbf03b03b08bf3b13,0x0401141df3b093b9,0xf743df1212243df1,0x3b131df931dff21d,0x563df0cf101041df,0x1183df517d4c17d4,0x241df03b03bebf7d,0x1205b3b13b13bf41,0x0200cf1039f283df,0xfbfd31df0ed383df,0x3b1241df0eb141df,0xf3023341df441df0,0xb38b38b7d17d1d14,0x1df38b3541df8b38,0x1df3510f33bd1fa4,0xd3b08b033ba31ab4,0x34ca41df313b17d1,0xe41df3b31317d131,0x741df3941df641df,0xf1dc41df13b841df,0xdf02088f1cf17de1,0x40f07a63dfa5b963,0xcd2dfa8a2a902d15,0xa2fd2dfa4ba1ba27,0x1df2b51dfa7851df,0x01ba203cf49f2375,0x290202a0a863df01,0xa1f4cf0707712df0,0x0290c40df1d51df0,0x507a1f0a0cc763df,0xf0207107208902c1,0x07021f51df0a1f5c,0x2d1550f07a0a0707,0x2a74b7a7278a8270,0x5cf2aa1fa8061dfa,0x2873073071b59f23,0x4d103030350d0a53,0x5123013a1014d2b0,0x50d15275057500d1,0x0f51df559f0da51c,0xf247f72721c52303,0x1df2f21dfa1f561d,0xfa1f25f247f72766,0x3453df9b236cf28b,0x63df010203030320,0x2df0290260f02326,0xfe3f512df612df41,0x0df1f61df09ce61d,0xdf2bf23df02b9074,0x9c1010f53df31a53,0x63dfb53df02012b3,0x2b179f09ce3f57f3,0x020274c1df010290,0xb312df03c0802d0f,0xcf02512df612df05,0xf010290218cf09c7,0xf3902e0f0202c52d,0xf2023a07a0a0923d,0x02871df302038b2d,0xdf5c2df3a3030203,0xf39d2df9cf28a051,0x9f2ad2df34b04b57,0x71df27771dfacf38,0x251f67f37cf28739,0xc0a010c71dfb71df,0x101312671df30152,0x27243df31e3f0217,0x020bcf239c120287,0xcf2353df753df00b,0x0371df1181df0209,0x010353df3b01970f,0x03181df230302303,0x03453df2023092f3,0xdf2b02b103030302,0x9c1010f53df31553,0x681df05021515123,0xf5181df0403a3df4,0x03063df179f2153d,0x038cf21b71df2303,0xdf2129c3043f4304,0x05b653df080f0281,0xfc71df163df263df,0xb02821281df09cbc,0x0239c0202363df05,0x10363df30753df49,0x2481df19c29c0210,0x02463df0eb029030,0x53df0781df245f02,0x009c0209c67f09c9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[JZ,Je,Js,Jb,Jc,Jg,Ja],[JZ,Je,Js,Jc,Jg,Ja],[JZ,Je,Jd,Jb,Jc,Jg,Ja],[JZ,Je,Jd,Jc,Jg,Ja],[Qp,Je,Jd,Jb,Jc,Jg,Ja],[KL,Jh,Je,Jb,Jc,Jg,Ja],[KL,Je,Jd,Jb,Jl,Jc,Jg,Ja],[KL,Je,Jd,Jb,Jc,Jg,Ja],[Ka,Jh,Je,Jb,Jc,Jg,Ja],[Ka,JR,Je,Jd,Jb,Jc,Jg,Ja],[Ka,Je,Jd,Jo,Jb,Jc,Jg,Ja],[Ka,Je,Jd,Jb,Jc,Jv,Ja],[Ka,Je,Jb,Jc,Ji,Ja],[J7,Jh,Je,Jd,Jb,Jc,Ja],[J7,Jh,Je,Jb,Jc,Ja],[Jt,Jh,Je,Jd,Jb,Jc,Ja],[Jt,Jh,Je,Jb,Jc,Ja],[Jt,Jf,Jd,Jb,Jc,Ja],[Jt,Je,Js,Jb,Jc,Ja],[Jt,Je,Jd,Jw,Jb,Jc,Ja],[Jt,Je,Jd,Jo,Jb,Jc,Ja],[Jt,Je,Jd,Jb,J2,Jc,Ja],[Jt,Je,Jd,Jb,Jl,Jc,Ja],[Jt,Je,Jd,Jb,Jc,Ja,KP],[Jt,Je,Jd,Jb,Jc,Ja,JG],[0x33330000ffff0000,Je,Js,Jb,Jc,Ja],[Jh,JS,Jd,Jb,Jc,Jg,Ja],[Jh,JS,Jb,Jc,Jg,Ja],[Jh,Kq,Je,Jb,Jc,Jg,Ja],[Jh,Q4,Je,Jb,Jc,Jg,Ja],[Jh,JE,Je,Jb,Jc,Jg,Ja],[Jh,Jf,Je,Jd,Jb,Jc,Jg,Ja],[Jh,Jf,Je,Jb,Jc,Jg,Ja],[Jh,Jf,Jd,Jb,Jc,Jg,Ja],[Jh,Jf,Jb,Jc,Jg,Ja],[Jh,JR,Je,Jd,Jb,Jc,Jg,Ja],[Jh,JR,Je,Jb,Jc,Jg,Ja],[Jh,Je,Qd,Jb,Jc,Jg,Ja],[Jh,Je,KM,Jb,Jc,Jg,Ja],[Jh,Je,Jk,Jb,Jc,Jg,Ja],[Jh,Je,Ju,Jd,Jb,Jc,Jg,Ja],[Jh,Je,Ju,Jb,Jc,Jg,Ja],[Jh,Je,Js,Jb,Jc,Jg],[Jh,Je,Js,Jb,Jc,Jg,Ja],[Jh,Je,Jd,Jw,Jb,Jc,Jg,Ja],[Jh,Je,Jd,Jo,Jb,Jc,Jg,Ja],[Jh,Je,Jd,Jb,Jl,Jc,Jg,Ja],[Jh,Je,Jd,Jb,Jc,Jv,Ja],[Jh,Je,Jd,Jb,Jc,Jg,Ja],[Jh,Je,Jd,Jb,Jc,Ji,Ja],[Jh,Je,Jw,Jb,Jc,Jg,Ja],[Jh,Je,Jo,Jb,Jc,Jg,Ja],[Jh,Je,Jb,VQ,Jc,Jg,Ja],[Jh,Je,Jb,J2,Jc,Jg,Ja],[Jh,Je,Jb,Jl,Jc,Jg,Ja],[Jh,Je,Jb,Jc,Jv,Ja],[Jh,Je,Jb,Jc,Jg,Ja],[Jh,Je,Jb,Jc,Ji,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 807) (nx := stop_x_7) (decHints stop_P 1169 [0xdf31e3f3217db3df,0x1df2391df1727243,0x131df39cc81df198,0xc61df2391df7dcf2,0x1df2ccf72b81df9c,0x727363df310217e8,0x9c99f1981df277f1,0xf277f7191df29bf3,0xf2ccf72ecf9cd61d,0x3131791df327291d,0xf3c91df2327c53df,0x3c0d91df2b7fe91d,0x90403c0238f02020,0xa1df52f33df42415,0x49b254543a1df202,0x5b9040a9f203c020,0x03c0203d02123c20,0x02d10cb02c12c904,0xb12b90fcf704505d,0x6a1df2b02b104c02,0x92120702b0404c40,0x9f2028a1df080f02,0x6a1df222f0fcf20a,0xc22df07a1df244f0,0xa1df0cc1b1df0202,0xa1dfb9f0ecba1df9,0x012df6afbbdc401d,0xda1dfb9fca1dfec0,0xecfa1dfaa1dfbbcc,0x020dc2bbec0b1df1,0xfbbdcbb201020202,0x9fbbd9f20012df6a,0xb21b28b1df12e9fc,0xf83ffb1dfcb1df21,0x1c1dfdb1df1bab1d,0xb1dfc9f2bb1df11f,0xdf331df61f2c1dfe,0x2ac212bb727cc0c1,0x15c1df50e9f212ac,0x1df10b641df541df,0x1df1ed00af255f7c,0x2125c1df12b012eb,0x1df21c21c2121021,0x15c1df58b1df210c,0x00b10b10af21f8f4,0x1b1020bb07271b02,0x1073c1df2c1df020,0xc1df17c1dff9f020,0x727cc21202bc1dfa,0xf203c7bb3c0212bb,0xb3c9040102bb3d1d,0xb3c13c13cbb2aafb,0x012bbdc200b032fb,0xbbdc023af0790402,0xf1904dd1df4af017,0xa23df600e1df1287,0x6b2df2020a47a0a0,0xb28d1df1609202bb,0xf03c70460205cf2b,0x908e1df212bbbe1d,0xbb4cf3af30ef1df6,0xbafbb7e1df3c04af,0xdfbb2d1df3087f62,0xf315e1df6bbdcae1,0xfbb2b3fbb0e1df2a,0x1df3c13cbb4b6e1d,0xf6c2df6a0c4fbb9e,0xf080857f04ba551d,0xffc2dffe1df27c2d,0x51df4f1df21b9a1d,0xb64d1df20d1df967,0xf7cf8f1df26d1df4,0xbc9fcf1df23cee1d,0xf2f1df2941f1df24,0xcfce1df651df3f1d,0x6f1dfe61dfad1df2,0xb0f1df3cde1df05f,0x5af2bb48f2aa1dfb,0x2bb1d1df93f7f1df,0xe1df5d1dfbbbf1df,0xfbb2bb3c7d1df4b3,0x9f1df3cabf4b5f1d,0xa4706f24baf1dfbb,0x6126102171bcb2c0,0xbb5b71df1df07071,0xbbcb0cb0dd1dfbb7,0xe1df125e1df17caf,0x04012bb0dc202706,0xff1dfde1dfd23df9,0x002df0120bb0dc02,0xc0922df2904102df,0x17ee1df3cba1df73,0x3c212bb2dcc91df2,0x20302df294202df2,0xfe1df201b1df2420,0x9f802df03c020920,0xf2ca1df03c02cb2d,0xdfcb03af420d5f58,0x0f1df7e1df3c0961,0xdf891df0ff1dfcb0,0x1df02dc702df2991,0xc94402df03c2bbfc,0xdf94602df0502df3,0x0720da1df205b7e0,0xcb9f2d23dfcb1e3f,0xd22df07247f7bb7c,0xb2bb2dcccf981df2,0xb02a02df5b2997f5,0x084b23df30c83df8,0x2020202ac02e23df,0xb02df021e9fd12df,0x02c02df412741df4,0x3df2bf23df012b19,0x11f1df02b1ed01e3,0xdf0d30df202df012,0x2b02df97f5b01122,0x42479f1515d02df1,0x46f51df121cf33df,0x8cf12f1df28e1df0,0xb1df822df23c2042,0xdf4c02df0b02df48,0x2bb043df42042d02,0xf0a7f302df3f1df0,0x40a02df5b0bbc22d,0x2bbdc3c03c7bb3c9,0x2bb2027bb205b05b,0xe02dff02df0407eb,0xff1df3322dfa12df,0xdf03c002dfe12df0,0xf3087f326d0dffa1,0x912df3020213c019,0xf3c31d13c841df31,0x21098fc12df1b12d,0x02dfd30df0102df1,0x2df5f1df97f94f14,0x1e1df10022df1291,0x2dfe12df6f1df1bb,0xf105b01dc0bb0222,0x722df12522df8f1d,0x23c41f61df4d51df,0x8f20b1df1502df3c,0xf45e1df4e1df1216,0x19f1df9e1df3c1a6,0xc112f4912df812df,0x215b022df1b12df3,0xb602dfa7f05b2121,0x1dfbba02df5b0dcb,0xc5bbb1a7fc12dfaf,0x13c13c02dcbb3c0d,0x3df802df2a9f05b2,0x1dfbe1df02dcbb14,0xebdf1df3d1df02cf,0x0eb122df02d12df7,0x22dfdc2eb822dfdc,10628603]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[J4,Je,Jd,Jb,Jc,Jg,Ja],[J4,Je,Jb,Jc,Jg,Ja],[Jp,Je,Jd,Jb,Jc,Jg,Ja],[0x3f3f3f3f00000000,Je,Jd,Jb,Jc,Jg,Ja],[Qs,Je,Jd,Jb,Jc,Jg,Ja],[Jn,Jf,Je,Jd,Jb,Jc,Jg,Ja],[Jn,Jf,Jd,Jb,Jc,Jg,Ja],[Jn,Je,Jd,Jb,Jc,Jg,Ja],[JS,Js,Jb,Jc,Jg,Ja],[JS,Jd,Jo,Jb,Jc,Jg,Ja],[JS,Jd,Jb,Jc,Jg,Ja,KP],[JS,Jd,Jb,Jc,Ji,Ja],[Q1,Je,Jd,Jb,Jc,Jg,Ja],[Jz,Jf,Jd,Jb,Jc,Ja],[Jm,Jf,Je,Jd,Jb,Jc,Jg,Ja],[Jm,Jf,Jd,Jb,Jc,Jg,Ja],[Jm,Je,Jd,Jb,Jc,Jg,Ja],[VB,Je,Jd,Jb,Jc,Jg,Ja],[0x7777777700000000,Je,Jd,Jb,Jc,Jg,Ja],[Kq,Je,Jd,Jo,Jb,Jc,Jg,Ja],[Q4,Je,Jd,Jb,Jc,Jg,Ja],[Xy,Je,Jd,Jb,Jc,Jg,Ja],[Jx,Jf,Jd,Jb,Jc,Jg,Ja],[Jx,Je,Jd,Jw,Jb,Jc,Jg,Ja],[Jx,Je,Jd,Jb,Jc,Jg,Ja],[Xz,Je,Jd,Jb,Jc,Jg,Ja],[JE,Jf,Jd,Jb,Jc,Jg,Ja],[JE,JR,Jd,Jb,Jc,Jg,Ja],[JE,Je,Js,Jb,Jc,Jg,Ja],[JE,Je,Jd,Jb,Jl,Jc,Jg,Ja],[JE,Je,Jd,Jb,Jc,Ji,Ja],[Q5,Jd,Jb,Jc,Jg,Ja],[JN,Jf,Jd,Jb,Jc,Jg,Ja],[JN,Je,Jd,Jb,Jl,Jc,Jg,Ja],[JN,Je,Jd,Jb,Jc,Jg,Ja],[Jf,JR,Jd,Jb,Jc,Jg,Ja],[Jf,Je,Js,Jb,Jc,Jg,Ja],[Jf,Je,Jd,JA,Jb,Jc,Jg,Ja],[Jf,Je,Jd,Jo,Jb,Jc,Jg,Ja],[Jf,Je,Jd,Jb,Jl,Jg,Ja],[Jf,Je,Jd,Jb,Jc,Jg,Ja,JK],[Jf,Je,Jd,Jb,Jc,Jg,Ja,KP],[Jf,Je,Jd,Jb,Jc,JP,Ja],[Jf,Je,Jd,Jb,Jc,Ji,Ja],[Jf,Jk,Jd,Jb,Jg,Ja],[Jf,Js,Jb,Jc,Jg,Ja],[Jf,Jd,JA,Jb,Jc,Jg,Ja],[Jf,Jd,Jo,Jb,Jc,Jg,Ja],[Jf,Jd,Jb,JT,Jc,Jg,Ja],[Jf,Jd,Jb,J2,Jc,Jg,Ja],[Jf,Jd,Jb,Jl,Jg,Ja],[Jf,Jd,Jb,Jc,Jv,Ja],[Jf,Jd,Jb,Jc,Jg,Ja,JK],[Jf,Jd,Jb,Jc,Jg,Ja,KP],[Jf,Jd,Jb,Jc,Jg,Ja,JG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 807) (nx := stop_x_7) (decHints stop_P 1563 [0x01b833df020db3df,0xf432df232df05b12,0x05bf9f632df0150d,0xdf0532df150df05b,0x90332df85be5f4b1,0x791df691df3c75b0,0x2df2c23dfcbc6f04,0xdf2cb932df271b73,0x31df4a32df23cc32,0x71b0205b0b32df25,0xdf12121012040202,0xfcb671dfe32df723,0xf32df1042df0970d,0x8aab03fc07b0238a,0xfcaab383552dffc3,0xdf650df37bfcf3fa,0x2df7bab87b3fc742,0xfcf3faab051df3dd,0x34b34b142df3fcab,0xf752dfa42df3c2df,0xdfabfc8a8aab851d,0x3442df342dffce42,0x052df8542df642df,0xab842dff3f771df3,0xb942dfab1dff42df,0xb3f3f1d1df0d1df7,0xdff3fbbfb42df7ba,0x0dfab3d42dffcc42,0x3fc0aab0abf3f89e,0x1df8823df31242df,0x1df8152dffcf3f06,0xdfab652dffcf3f87,0xdf8f3f2d1df01252,0x42ffc452dff3f352,0x214c12cc212bb727,0x74b14cd52df14c01,0x1df21b271b120bb0,0x52df254f0d52df3d,0x62df5d1a1210121e,0x2df1b2162df15d10,0xfa2762dfa0b2dfed,0xdf342df962df462d,0x362dfc62dfa1b442,0x562df971dfa62df2,0xd62df662df2a40df,0xfa40df5d1df4d1df,0xfcbfc7fe62df862d,0xf3830236c0b1b62d,0xb282df3236c1892d,0xa1a382df6c301f30,0xf3a4ba6c0b30b36c,0xdf3536c772dff50d,0x1df0e2df30b4b672,0xdf142df32551df35,0x72df383813df8082,0x01f6ca92df992df3,0xc278f0b1b262df6c,0xf272df30ba72dfa6,0xf6ce72df0b6c542d,0x1f37b34ba4ba362d,0x1dff72df0b872df0,0xdf6d1df4b972dfbb,0xdf01f7b0b301f7d1,0x3d72df6cb72dfc72,0xdf030b01f4ba8f0b,0x582df242df30b451,0x2dfb92df472df318,0x2df6ca12daf6c1c9,0xc01f3134b6c01f57,0xdf3182df0b482df6,0x6f6c01f10b2af8d1,0xb072c82df05b0281,0x27bb205b90265f80,0x031ed2b012b90407,0xa7bb2020a05ba123,0x7a01a020a90407a0,0x2e2dfa702d15d7f0,0xfa4ba1ba2a8f3fa2,0xfaca8a8692dfa82d,0x82f383272dfa462d,0xb1df192df9dd82df,0x6382f5af63e82dfc,0x2df82fe7f292df7b,0x0526f63092df9bf8,0xb8a3853ac238f3f5,0xa8a9d0a3839b3539,0xaaca8b82df31aac2,0xf5592dfac82f8aac,0x82f64f887f01392d,0x21a10a36fac492df,0xa8a82fd92df151a1,0x0a0384b8a1b882f7,0x82f70572dfa1ba7a,0xf01e92df50a2df1b,0xf92df82fa2f80e1d,0x51a0a1a18fe0df1b,0x712392df171a2df1,0xa51a51c517e92df1,0x1a51c51492df82f1,0x162f5151f92df82f,0x2df02592df01582f,0x71a2df0a2df0ebd9,0x2a2df02d1575f070,0xfa3a2df282e1df72,0xf5d852dfa8a25e2d,0xdfa01fa1ba2a062d,0xf5d37b3a4ba5d642,0xdb1df8a2df2c4a2d,0x635d3e1df635a2df,0x7a2df1c6a2df5d7b,0x1c25952df1546f63,0x6a2df9ba51c501f5,0x9b5d1c31314e1df5,0xda52dfa0a2a0ab8f,0x4b65d1ca6ca1c2a5,0x2df5aa2df1c5d313,0x1c5d15d5e1df619a,0xa5ba7152dfa5d56f,0x2ce32dfa8a2ae2df,0x5d73131b062df5d1,0xf613b2df55b2df1b,0x1b4b2df5d15d6e1d,0x52df31392df5223f,0x82df319a2df5cc72,0x2df70bc3fe92df71,0xc7b2df232bb74b3b,0x82dfd63df5092a7c,0x5702705050202a22,0x1a32b0320250151b,0xd38352df31242df3,0x1212b8a18a13131e,0xf53c14c19b2df4d0,0x1c4b1c452df3492d,0x72df3ab2df1bb2df,0xf07ff92df59f1c26,0x1c4b4b2df71f6a2d,0xf2cb2df1c5252312,0x19e1df8e1df37b2d,0xd63df366f1c21c13,0x3136c3a5a3df1314,0xfcb71560df4ba141,0xe22df10121211c2d,0x1560df715ab2df15,0x782df60a3093211b,0x2df021bb074ba123,0xb552df39a21b12eb,0xa7a2382df5a3dfa1,0x3ae1df21ba7a70b7,0x92df5fb2dfbb2df2,0x2df2652df742df05,0x2dfaa2df5172dff6,0x82df772dfeb5eb1c,0x2df70b17f0a2df74,0x9b2dfbe1df2a0f5b,0xb0c2dfcb2df285f0,0xc2dfd82dfdc2df21,0xdf562df842dfd6f9,0x872df90fbc2df4a2,0xfee1dfec2df932df,0xfdbfb2fcc2df8c2d,0x6f1d2dfe82dfac2d,0x2df662df27942dfe,0x2df23c2972df4b5a,0xf2d2df2931df4b0d,0x2df9692df52a3d2d,0xdfa762df2752dfa4,0xa72dfc1fcb3df9e2,0xf04f1dfdc2df89f2,0xdf5051df08081e2d,0xdf51b151df21b3e2,0x2551df04b54b04e2,0xf7e2df2f1f96e2df,0xf1a32b6e2df38e2d,0x0f2df142df3aaf2d,0xdf1ee2df2b1b42df,0x57f32103df123862,0xfe2df2b8c2df4c31,0xf1df4b0d2dfeb1df,0x1b12b1b14c5f1df1,0x1ce2df4c84b814c8,0xf8a20f03d4fde2df,0x962df0df2df908f3,0x0df1a1df82acf87b,0xfef2df20f9c2df25,0x7f1df011d2dffb1d,0x50df0f2df8250dfa,0x84b9f2df820f1b02,0xcf2df1bf2df250df,0x52df8a052df8233f,0xdf282877ba62df2b,0xdf8ff2df2c2f88f1,0x03df203df284b003,0xdff82df49f7e2df3,0x6a2dfc42dfa3fbf2,0x03df21c4b1b403df,0xf4b6a2dfb62df1c9,0xf2b72dfc72df803d,0xdf503dfb71df203d,0x2df0c1dfa03df2a1,0xdf9f1df2f1df4b2d,0x1cf0fe4f603dfbe2,0x21cebf4bce2df1c2,0xeaf24b703df1c21c,0x2df092df3cf8e2df,0x13df1bd42df15fcf,0xdf2d72df4b7a2df0,0x80fac2dfc71df303,0xf4b3d2df2413df1b,0xdf1b80faf1df3f1d,0x703df80f39f4bde2,0x51dfcb3df9e2df32,0x62df1113df0c134b,0x60df3134b01f4bac,0x1df513df0cbc2df5,0xff22df4b24b24b1c,0xb4f2df1560df032d,0x1b803df4b560df84,0xb4b1b4b560df1b4b,0x62df2732a24b24b1,0x4b24b2682df4ba3d,0x24b0b85f2df4b23c,0x21b4b24b2d03df4b,0x213df90292df8403,0xdfea2df8a3e62df0,0xdf14f67f982df882,0x4b2c1df613df0cc2,0xf332df232df4b282,0xdf814f4b8b84b814,0x8281b81b4b14fe03,1202]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[Jf,Jd,Jb,Jc,JP,Ja],[Jf,Jd,Jb,Jc,Ji,Ja],[JR,Je,Js,Jb,Jc,Jg,Ja],[JR,Je,Jd,Jw,Jb,Jc,Jg,Ja],[JR,Je,Jd,Jb,Jl,Jc,Jg,Ja],[JR,Je,Jd,Jb,Jc,Ji,Ja],[XB,Je,Jd,Jb,Jc,Jg,Ja],[XC,Je,Jd,Jb,Jc,Jg,Ja],[0xaaaaaaaa88888888,Je,Jd,Jb,Jc,Jg,Ja],[QK,Jd,Jb,Jc,Jg,Ja],[Je,0xc0c0c0c000000000,Jd,Jo,Jb,Jc,Jg,Ja],[Je,Qd,Jd,Jo,Jb,Jc,Jg,Ja],[Je,Qd,Jd,Jb,Jc,Jv,Ja],[Je,KM,Jd,Jb,Jc,Jg,Ja],[Je,Jk,Jd,Jo,Jb,Jc,Jg,Ja],[Je,Jk,Jd,Jb,Jc,Jv,Ja],[Je,Jk,Jd,Jb,Jc,Jg,Ja,JG],[Je,Jk,Jb,Jc,Ji,Ja],[Je,Ju,Jd,Jb,Jc,Jg,Ja],[Je,Js,Jd,Jo,Jb,Jc,Jg,Ja],[Je,Js,Jd,Jb,Jc,Jv,Ja],[Je,Js,Jw,Jb,Jc,Jg,Ja],[Je,Js,Jo,Jb,Jc,Jg,Ja],[Je,Js,Jb,Qg,Jc,Jg,Ja],[Je,Js,Jb,J2,Jc,Jg,Ja],[Je,Js,Jb,Jl,Jc,Jg,Ja],[Je,Js,Jb,Jc,Jv,Ja],[Je,Js,Jb,Jc,Jg,Ja],[Je,Js,Jb,Jc,VX,Ja],[Je,Js,Jb,Jc,Ji,Ja],[Je,Js,Qg,Jc,Jg,Ja],[Je,0xcccccccc00cc00cc,Jb,Jc,Jg,Ja],[Je,VF,Jb,Jc,Jg,Ja],[Je,0xcccccccc44444444,Jb,Jc,Jg,Ja],[Je,0xccccccccc0c0c0c0,Jb,Jc,Jg,Ja],[Je,Jd,Kz,Jb,Jc,Jg,Ja],[Je,Jd,J9,Jb,Jc,Jg,Ja],[Je,Jd,Qy,Jb,Jc,Jg,Ja],[Je,Jd,VG,Jb,Jc,Ja],[Je,Jd,XI,Jb,Jc,Ja],[Je,Jd,Km,Jb,Jc,Jg,Ja],[Je,Jd,JU,Jb,Jc,Jg,Ja],[Je,Jd,VH,Jb,Jc,Jg,Ja],[Je,Jd,JM,Jb,Jc,Jg,Ja],[Je,Jd,Q9,Jb,Jc,Jg,Ja],[Je,Jd,JA,Jb,Jc,Jg,Ja],[Je,Jd,XS,Jb,Jc,Jg,Ja],[Je,Jd,J1,Jw,Jb,Jc,Jg,Ja],[Je,Jd,J1,Jo,Jb,Jc,Jg,Ja],[Je,Jd,J1,Jb,Jl,Jc,Jg,Ja],[Je,Jd,J1,Jb,Jc,Jg,Ja],[Je,Jd,Jw,Jo,Jb,Jc,Jg,Ja],[Je,Jd,Jw,Jb,Ve,Jc,Jg,Ja],[Je,Jd,Jw,Jb,Jl,Jg,Ja],[Je,Jd,Jw,Jb,Jc,Jv,Ja],[Je,Jd,Jw,Jb,Jc,Jg,Ja,KP],[Je,Jd,Jw,Jb,Jc,Jg,Ja,V2],[Je,Jd,Jw,Jb,Jc,Ji,Ja],[Je,Jd,Jw,Jc,Jg,Ja,JG],[Je,Jd,KO,Jb,Jc,Jg,Ja],[Je,Jd,Jo,Jb,Jl,Jc,Jg,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 807) (nx := stop_x_7) (decHints stop_P 1166 [0x42dfdf2dfa2db3df,0xf2e72df113dfa1be,0x7f213dfee2dfbf1d,0xf03df903dfc31dff,0x2dff6fef2df192df,0xdf8a2df072df27f4,0xec2dff72df00f513,0xf613dffe2dfcf1df,0x13dfa03dfd31df74,0xdf17129a2df175b3,0x2df381a31a5173b2,0x15313583aca312f3,0x1c4b2df5a515d15d,0xd92df57eb5b55d15,0x12caa2df6042df10,0x5b2df1a2df7162df,0x102c5df1dffcf7eb,0xd101a123df72c157,0xa102223df15d1a15,0x2ca0323df151a121,0x23dfea2df8101a01,0xc1df623df0360df5,0xa61df315b09085b3,0x2b3101ed2b99f301,0x30101ed2b012b123,0x121b6a3df0202012,0x3df05b7c2df02020,0x23df01db1b0202b2,0x4d904f23dfe23dfd,0x791df32b18c2df2b,0x32df12b12bed2b30,0x2b4202df433df2ba,0xc2df272b133df040,0x7a3dfddd91df217a,0x2633dfddb32df212,0x0204133dfdd302df,0x08b7523df0cc2df4,0x2dfcb0240e91df94,0x32df420733df8cd3,0xdd042233df43b404,0x32df27ec2df2748c,0xbfd2f733df433dfc,0x2df20a50a5533dff,0x3df523ccbfc2df6b,0xdf2b91dfa91df9b2,0xdf23c143df21b832,0x043dff33df294e33,0x9f12b1082b25f4d1,0xbe3f1012b01ed2b9,0xc12b97f101943df2,0xdf20b3df0726cf7c,0x2120ccad291df191,0xf5b05bc43dfccbcf,0x392df3205b02a02d,0x5210b3c21216bf31,0x1d12941df31443df,0x1df1643df543df23,0x81dfe3f120d2df56,0x43df97f1843df2bc,0x0212391df1727124,0x2121277f17271212,0x21c8f419a2df5121,0xf55b212d2df7b2df,0x543df2153f41443d,0xf661dfcc5b0b125b,0xdfdcfd43df123d2d,0x2df5bb43dfcc2e81,0xcc0cf5b12643dfa0,0x727cc25b25b7275b,0x041dfeb843df2dc2,0x3df2dc2727b43df2,0x1b43df2141dfeb94,0xf21d22df391df212,0x75b75b25b721d43d,0x25b7275b75b25b72,0xf05b785b7205b75b,0xbb2b3df034f75d2d,0xb07bb202933df05b,0x024f333df6d2df05,0x3df05bcc1df6b3df,0x3c05b05b1b0202b3,0x1b02011af8b3df20,0x012df6af7275b05b,0x21b212df7202121b,0xf0ab3df78d2df021,0x08f01f43df02e43d,0x2df20a50a5702d15,0x12df205059d2df8b,0x51853df153df5293,0x53df20a1dff91df1,0xf95f953df9553df4,0xc1df2820653df2e2,0x0284f01e53df520e,0x13bad2df30a30a39,0x3102243df3bc52df,0xdf4c1df463df3b01,0x512df612df010243,0xf053df2ecf309c3b,0x03b0b61df33b153d,0x90a5f9cf53df13b3,0xdf263df03b063df1,0xfbd2dffaf903b163,0x363df02253df343d,0xc903b1563df09c01,0xdf01b070221f0203,0x10ae2df120201c63,0x9b1bd513512b63df,0x2ba41df073df39b3,0xb1e63df3132b0313,0x4c1dc41df31f4f32,0x9b14812dfbe2df51,0x4381f53273df517d,0xc1a31a576f9b4c9b,0xf2b313032b052b14,0xf3443df5c1df173d,0xb1bd81f912dfb02d,0x31d14c7da41df312,0xb034c86ff63df14c,0x12b14c1573df0132,0x2020314c1dc41df3,0x501528f8b58b5020,0x1821df492df0d902,0x0af873df2531510d,0xb12dfc02df1543df,0xf3773df19b15b852,0xd14bf3e73df1b41d,0xac52f673df129b31,0x3dfac80f0202180f,0x2c12df01643df2d7,0xf1cf31f63df9bac0,0x73df80f31d1ac080,0x73df05123c021326,0xb73df0212f41df34,0x8b38423df132ac12,0x132df8b0121218b3,0x14f1d8b7d3073df1,0xc114f88b773df18b,0x0d3f8b0592df521a,0xdf520d12df205052,0x41df8beb5eb8b173,0x18ff73df573df02e,0xf8c73df873df2b5f,0xdff73df8c0403814,0xd8b87d1d8b81d7c1,0x03b03b17d81d14f1,0x43df8c1df383df3b,0x4c303b08f12df017,0x3df1183df7d1d17d,0x9f12ce2df4c0bf28,0x2df1683df02b02b7,0x4f414c14c022dfd0,202177063711]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[Je,Jd,Jo,Jb,Jc,Jv,Ja],[Je,Jd,Jo,Jb,Jc,Jg,Ja],[Je,Jd,Jo,Jb,Jc,Ji,Ja],[Je,Jd,XV,Jb,Jc,Jg,Ja],[Je,Jd,0xf0f0f0f030303030,Jb,Jc,Jg,Ja],[Je,Jd,QO,Jb,Jc,Jg,Ja],[Je,Jd,XW,Jb,Jc,Jg,Ja],[Je,Jd,Jb,XX,Jc,Jg,Ja],[Je,Jd,Jb,0xf3f3f3f300000000,Jc,Jg,Ja],[Je,Jd,Jb,J8,Jc,Jg,Ja],[Je,Jd,Jb,Vc,Jc,Jg,Ja],[Je,Jd,Jb,Ks,Jc,Jg,Ja],[Je,Jd,Jb,Ve,Jc,Jg,Ja],[Je,Jd,Jb,QS,Jc,Jg,Ja],[Je,Jd,Jb,X3,Jc,Jg,Ja],[Je,Jd,Jb,J2,Jl,Jc,Jg,Ja],[Je,Jd,Jb,J2,Jc,Jv,Ja],[Je,Jd,Jb,J2,Jc,Ji,Ja],[Je,Jd,Jb,Jl,Jc,VU,Jg,Ja],[Je,Jd,Jb,Jl,Jc,Vh,Jg,Ja],[Je,Jd,Jb,Jl,Jc,Jv,Ja],[Je,Jd,Jb,Jl,Jc,Ji,Ja],[Je,Jd,Jb,KB,Jc,Jg,Ja],[Je,Jd,Jb,K2,Jc,Jg,Ja],[Je,Jd,Jb,QU,Jc,Jg,Ja],[Je,Jd,Jb,J3,Jc,Jg,Ja],[Je,Jd,Jb,J3,Jg,Ja],[Je,Jd,Jb,Jc,VU,Jg,Ja],[Je,Jd,Jb,Jc,Jj,Ja],[Je,Jd,Jb,Jc,JQ,Ja],[Je,Jd,Jb,Jc,Ji,Ja,KP],[Je,Jd,Jb,Jc,Ji,Ja,JG],[Je,Jd,Qg,Jc,Jg,Ja],[Je,Kz,Jb,Jc,Jg,Ja],[Je,J9,Jb,Jc,Jg,Ja],[Je,Qy,Jb,Jc,Jg,Ja],[Js,0xeeeeeeeeaaaaaaaa,Jb,Jc,Jg,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 807) (nx := stop_x_7) (decHints stop_P 706 [0xdf012de2df1db3df,0xf1883df0160df133,0xed4c01214c12f63d,0x09f10d92df1014c1,0xdf02bfe2df9b2df0,0x33df2b02b02b1d52,0x01943df2b16a1df4,0x73dfe63dfeb122df,0xb573df0ed37f12b1,0xd2b1683dfed0eb02,0x4c101214c1783dfe,0x5b7214c14c983df1,0xd0121f2df261df12,0x3df1a83df0950df4,0x05f2df1950df1237,0x4c01214c12473df1,0x8214c14c12b83df1,0x2df8121b12125b12,0x2502586f2dfb1f79,0x43df5093dfacb1f0,0xac9c0df8422df01a,0xfb1f29f2d1d83df5,0x27f2df196facf83d,0x1293df0290df4d01,0xff2df2812d83df17,0x3df528af8522df21,0xdf593df25bf8b139,0xf02bc0df02020693,0x2003df120201793d,0xf101893df2b10121,0x3df12393df12722d,0x03df212493df1010,0x93df5173f4121212,0x0b1593df21b6f413,0x2693df10303df121,0x893df02c5f020201,0x2503df5993df20eb,0x140b525452545405,0x141cf13df1603df4,0x47de73df41273df5,0x80f1c1414f5b41bd,0x042281df121703df,0xb5bd93df1c80f042,0xf80f172f41f63df9,0xc525b1c280f1673d,0x201bf50aa2df0d51,0xf21c45a03dfcb2df,0x3df5822dfa9f3a1d,0x873df20563f40417,0x2eb2241dfeb683df,0xbd1a51a510dc93df,0x1df151b03dfdb2df,0x93dfdb05db05db38,0x3dfbd4c55b9c1dfe,0x9f1c5bdb5b1db197,0xb9bc03dffdba2df6,0x05250525581df155,0x73df55bf93df1cfd,0xc1a73dffd1d8f413,0x2df20a50a505bfd1,0x73df55b21d03dfeb,0xbb73df20401df404,0xfea2dfca2df85b25,0x4f08c08c8e03df14,0xc1df0a3df0233df1,0xf85b0905b09085ba,0x3df2bf0033dfda2d,0x05b09085bbc1df1a,0xf2a2df7902020202,0xdf72313df0c2df27,0x3dfdc0df023dfe52,0x81df993df2cceb12,0xb43df7a1df533df7,0xb43df2cc21b8a3df,0x02dff02dfaa3dfeb,0xc73dfa22dfb22dfe,0xdf9a3df583df7bf2,0xfeb783dfe21dfec0,0xdf341df441dfba3d,0xb2ebc93df9af2a93,0x1df633df20413df1,0x2df0ebc43df21b8a,0xeb883df02d73dfc2,0xf2ebd93df2b93df0,0x20dc020270ad8a3d,0x13df021b0aa3dfeb,0x0eb733df07623df6,0xb0ebf73df632df02,0xb02021a3df0a3dfe,0x0eb2fa3df0ba3dfe,0xb0b3df28d22df782,0x034fa33df0a13dfb,0x4f1b3df5bbb3b3df,0x13df2c2df05bbb13,0xc33df0f52df124fb,0x5b3b1df7b3df024f,0x3c05b09124f5b3df,0x22b1df9b3df03c01,0xbb3df27bb75b213c,46932257]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 328 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[KC,Je,Jd,Jb,Jc,Jg,Ja],[3435973836,Je,Jd,Jb,Jc,Jg,Ja],[Jq,Je,Jd,Jb,Jc,Jg,Ja],[QD,Je,Jd,Jb,Jc,Jg,Ja],[JC,Je,Jd,Jb,Jc,Ja],[JW,Je,Jd,Jb,Jc,Jg,Ja],[Qm,Je,Jd,Jb,Jc,Jg,Ja],[Ko,Je,Jd,Jb,Jc,Jg,Ja],[Jy,Je,Jd,Jb,Jc,Jg,Ja],[JF,Je,Jd,Jb,Jc,Jg,Ja],[JD,Je,Jd,Jb,Jc,Jg,Ja],[Ka,Je,Jd,Jb,Jc,Jg,Ja],[Jt,Je,Jd,Jb,Jc,Ja],[Jh,Je,Jd,Jb,Jc,Jg,Ja],[Jh,Je,Jb,Jc,Jg,Ja],[JS,Jd,Jb,Jc,Jg,Ja],[Kq,Je,Jd,Jb,Jc,Jg,Ja],[JE,Je,Jd,Jb,Jc,Jg,Ja],[Jf,Je,Jd,Jb,Jc,Jg,Ja],[Jf,Jd,Jb,Jc,Jg,Ja],[JR,Je,Jd,Jb,Jc,Jg,Ja],[Je,Qd,Jd,Jb,Jc,Jg,Ja],[Je,Jk,Jd,Jb,Jc,Jg,Ja],[Je,Js,Jd,Jb,Jc,Jg,Ja],[Je,Js,Jb,Jc,Jg,Ja],[Je,Jd,Jw,Jb,Jc,Jg,Ja],[Je,Jd,Jo,Jb,Jc,Jg,Ja],[Je,Jd,Jb,J2,Jc,Jg,Ja],[Je,Jd,Jb,Jl,Jc,Jg,Ja],[Je,Jd,Jb,Jc,Jv,Ja],[Je,Jd,Jb,Jc,Jg,Ja,KP],[Je,Jd,Jb,Jc,Jg,Ja,JG],[Je,Jd,Jb,Jc,Ji,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 328) (nx := stop_x_8) (decHints stop_P 1188 [0xdff91df5b1b5b5af,0xdf5b85bd91df2ad1,0xf1bad0d1df5b2eb1,0xd700f171b5b22f90,0xfda0f5b21f1bc1ff,0x1df28791df75b1b1,0x25b7275b1b5baddb,0x1df381df5b75b75b,0x1df5bc91df23af0a,0x1b5badfc1df5b2ab,0xd0f31f60fb0f50f8,0xf44f51f40f1bde0f,0x5f110fbd70f41fc0,0x45f92f5be1f1b7f3,0x135f15b85b30f1bd,0xf1a1df281df5b75b,0x1df5b85bb91df24a,0x1f121b5bad5b3dcb,0x54fc7f255f1213d6,0x1dfad5b25b213d5b,0x2f74fe7ff7f71b3a,0x4f21b5bd2ff1f72c,0xfb2f85f5b08f75f8,0x5fa2f5be2f64f295,0xb2c1df8282a9f82a,0x7dc0df3c1df85b81,0x1ec0df71b38f0b1f,0x1f19af1b31f8c5f0,0xd2847f71b2e7f1bb,0x8721c1df75b21b8a,0x76a1df858f28caf7,0xc1df85b81b0283d8,0x01d5f94f78f283d0,0xfe5f13d30f82868f,0x2e9f82828a1df864,0xd03ff5fab1df81b8,0x01b4f13fa4fc4f07,0xf17d88f1905b8f2f,0x7242f7898f7a2f32,0x0ffe0df36f75b16f,0x2b0fb8f9246f26f9,0xf0798f071b61f56f,0x0fcfc8f233f0283c,0x05b3bf76f01b021b,0x6f02f07a1df1bf5b,0x282800fa6f0bf729,0xf52f02071f86f43f,0xfc0ff8f401df922b,0x2601df055fd8f241,0xf2833f2742f75f90,0x2c1f73f73d025b72,0x5f210f9b6f63fc6f,0x2e6f2a1df1badbb0,0xf93f07fa3f86fb3f,0x1f17ff6f94f15fd6,0x0716f054fc3fa4fe,0x1df080876f05b49f,0xe81df331df272f98,0xf2bbad65f21b5bf0,0xbf29f0bb26f0bb6b,0xbf05be21df09f027,0x9bf752fcaf041df8,0xfc31dfdcbb63f03c,0xbbf2d6f93fbb441d,0xf02cbf5b25b531df,0xf025b931df295bdb,0x1dfbba8f85f25beb,0x131df8af0cfeaf82,0xfdc83fbbabf3c4bf,0x91df531dfbbfbbd7,0xb3c37ff0fc5fd3f7,0x1dfbb5bf21df19fb,0xfbfbbdcbb68f3cd3,0x141dfbbdcbbf2f5b,0xfdc5b241dfbb3c5b,0xb3d0bf821b3d1bb2,0xff41df1cf2051df1,0xf8e41df1b3d19f09,0x51df287f1f1b3d40,0xb2751df75b21bad6,0xb250f8851df6bf21,0xb82d51df98f82821,0xf51df36f85b5cf81,0x69f082f70061df1b,0xb60f8d3f0159f71b,0x2f7f1b82f1261df1,0xa242fa9a1dfa61df,0xc41dfa41df8d51df,0xf25fa1badf61df1b,0xdf351df5ba5bd61d,0xf51dffe0df1b2551,0x8222f6cf1b2dc0df,0x61df257f1b3d702f,0x1b3df0f29fe61df9,0xc61df3dd0f8b61df,0x9e0df371df274f1b,0x1dfbc0df8cfb51df,0xf2cf1bc71df21bb4,0x51df11f971df561d,0x23de3f96f671df24,0xf7bf9cf79fe6facf,0x71df7cf1b21b3d37,0x1b771df3df5fe0fb,0x175bc2f21b2871df,0x185cfa716faaa1df,0x51df15d25fa941df,0xf175b6cf061df1b1,0x7181df1b73f5d7a6,0xff21dfe21df5b67f,0x2f1b5dbcf1715d89,0x5b21b2ad2e8f727d,0x781df8bf28841df2,0xe3f3d7881df251f8,0xf25b21b2ad81f287,0x1dfccf9bfdcf741d,0x1b7b81df03f70fc8,0x3fe4f22af87266f7,0x71f77f39f21b2ad5,0xdfbbf25ba3f991df,0x799f213f5becf531,0xec0df59f23fdd1df,0x67f1cf7279f961df,0xfa91df391df2cc5b,0xbbf27f891df62f12,0xf191df341df531df,0x4f5b291dfcc2ccd5,0x91dfcc25b591df2b,0xdf4cf46f808f25b6,0x89fac3d48fbafd51,0x4f5c1df0b1df2a0f,0xf15fc9f22bf833fd,0x31dfcbf3b1df191d,0xfb9fba1dfac2ac8d,0xe0df06fd1f5b4b1d,0xd9ffa1df82ac83d7,0xfac1b1df3d45f92f,0x851df95f2ac22b1d,0x1df8aaf175cfb8f1,0x1dfe41df14c7cfb6,0x76ffaf27c1df1268,0x4cccf401df1781df,0xff6f1bb1dfed1b6f,0xf5bfbfdbf291dfec,0xd1bdaf14cb9fca1d,0x5b814cfa1df81b1e,0xf9f14c8b1df1ed18,0xf2e8f82671df8e2f,0x41df0177fb3fac1d,0x821b824c1df44f80,0xf1218c1df285b0af,0x1df56f1c284f9c1d,0x18f25f661df9af26,0xc771dfc61df3d28f,0x8f8c1df21c5bbcf1,0x2ff4f4d1dfbc1dfd,0x5b591dfc3fec1df7,0xfda1df141df931df,0x9c0dfb5f8cc1dfb9,0xc21c1b1df3d6d0df,0x1c21c88f5b8b1df1,0xba5f25b1af1c25b2,0x9c1df881df871df1,0x80fb81df601df58f,0x1df99f6d1df1b05f,0xb1df241dfebf5b69,0x2f5bf9f1be5f80f2,0xdf0ad80f5b1af1b3,0xf5bf41df029cfe61,0xb07f7d1df208481d,0x023b1df341df39f5,0x1d1df5b28fb1df5b,0xad5b25b1b5b1b5b2,0xf81b581dfb71df82,0x8d1df014fc81dff8,0x41dfe91df825b17f,0xb09085bd9f641df5,0xb3d823d1df2d1df5,0x9f75bad8281b81b5,0x51df72acf57f38f6,0x3fac1df21f181df0,0x991df21bc6f2dcf4,0xf441dfc31df7d1df,0xd1dfbb1dfad78fc9,0xc7f2ec1dfc4fb7f8,97640365]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 33 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Je,Jd,Jb,Jc,Jg,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 33) (nx := stop_x_9) (decHints stop_P 51 [0x0f60f30f1b50f64f,0x1f40f1b3de0fd0fa,0xb0f21f55f70f11f5,0xbe7fad1bc0f3d92f,0x90f65fb7f45f41f1,0x1bd1f3d44fe1f10f,0x31f00fd7f61f1bad,0xdc7f1bc1f54f3dad,586863034]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 14844109783307407600
def wit : Circuit := ⟨[⟨.or, [2,5]⟩,⟨.and, [3,5]⟩,⟨.and, [1,7]⟩,⟨.and, [0,3]⟩,⟨.not, [2]⟩,⟨.and, [9,10]⟩,⟨.or, [11,8]⟩,⟨.or, [1,4]⟩,⟨.and, [13,5]⟩,⟨.or, [9,14]⟩,⟨.not, [15]⟩,⟨.or, [12,16]⟩,⟨.and, [17,6]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 48) (p2 := 57) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130696__k13

theorem PEqualNP.Outside.V_meta_130696__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14844109783307407600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14844109783307407600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130696__k13.upper, PEqualNP.Outside.V_meta_130696__k13.lower⟩
