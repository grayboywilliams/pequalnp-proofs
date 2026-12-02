import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130665__k13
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
def Jb : Nat := 0xaaaaaaaaaaaaaaaa
def Jc : Nat := 0xffffffff00000000
def Jd : Nat := 0xcccccccccccccccc
def Je : Nat := 0xf0f0f0f0f0f0f0f0
def Jf : Nat := 0xffff0000ffff0000
def Jg : Nat := 0xffffccccffffcccc
def Jh : Nat := 0xa0a0a0a0a0a0a0a0
def Ji : Nat := 0xffccffcc00000000
def Jj : Nat := 0xffccffccffccffcc
def Jk : Nat := 0xff00ff0000000000
def Jl : Nat := 0x2222222222222222
def Jm : Nat := 0xfcfcfcfcfcfcfcfc
def Jn : Nat := 0xffffcccc00000000
def Jo : Nat := 0x00ff00ff00000000
def Jp : Nat := 0xff00cc00ff00cc00
def Jq : Nat := 0xffffaaaaffffaaaa
def Jr : Nat := 0xffffff00ffffff00
def Js : Nat := 0xffffffccffffffcc
def Jt : Nat := 0x00220022aaaaaaaa
def Ju : Nat := 0xffaaffaaffaaffaa
def Jv : Nat := 0xffffeeeeffffeeee
def Jw : Nat := 0x0000ff000000ff00
def Jx : Nat := 0x00ff00cc00ff00cc
def Jy : Nat := 0x00aa00aa00aa00aa
def Jz : Nat := 0x3333333300000000
def JA : Nat := 0xff22ff22ff22ff22
def JB : Nat := 0x0000330000003300
def JC : Nat := 0x3300330033003300
def JD : Nat := 0xffecffeca0a0a0a0
def JE : Nat := 0x00aa00aaaaaaaaaa
def JF : Nat := 0xaaaa8888aaaa8888
def JG : Nat := 0x0000aaaa0000aaaa
def JH : Nat := 0xffaaffaaaaaaaaaa
def JI : Nat := 0xaaaa0000aaaa0000
def JJ : Nat := 0x00300030f0f0f0f0
def JK : Nat := 0x00200020a0a0a0a0
def JL : Nat := 0x00f000f0f0f0f0f0
def JM : Nat := 0xffeeffeeaaaaaaaa
def JN : Nat := 0xffff00aaffff00aa
def JO : Nat := 0x0000333300000000
def JP : Nat := 0xaaaaaaaa00000000
def JQ : Nat := 0x3322332233223322
def JR : Nat := 0xffffffcc00000000
def JS : Nat := 0x3333330033333300
def JT : Nat := 0xffeeffeeffeeffee
def JU : Nat := 0xffa0ffa0a0a0a0a0
def JV : Nat := 0xffccffcccccccccc
def JW : Nat := 0x0000ffff00000000
def JX : Nat := 0xccccffccccccffcc
def JY : Nat := 0x0000222200002222
def JZ : Nat := 0x3333000033330000
def J0 : Nat := 0x8888888888888888
def J1 : Nat := 0xffaaffaa00000000
def J2 : Nat := 0x00ff33ff00000000
def J3 : Nat := 0xa8a8a8a8a8a8a8a8
def J4 : Nat := 0xff22ff22ffaaffaa
def J5 : Nat := 0x0000ffcc0000ffcc
def J6 : Nat := 0x0022002200220022
def J7 : Nat := 0x00ff00ee00ff00ee
def J8 : Nat := 0x5555444455554444
def J9 : Nat := 0xaa00aa00aa00aa00
def Ka : Nat := 0xffffcceeffffccee
def Kb : Nat := 0x5500550055005500
def Kc : Nat := 0xfcfc0000fcfc0000
def Kd : Nat := 0xffff0022ffffaaaa
def Ke : Nat := 0x3322332222222222
def Kf : Nat := 0x5f005f005f005f00
def Kg : Nat := 0xffffcceeffffeeee
def Kh : Nat := 0x0000fcfc0000fcfc
def Ki : Nat := 0xffaaff88ffaaff88
def Kj : Nat := 0xfffff0f0fffff0f0
def Kk : Nat := 0xffffff0000000000
def Kl : Nat := 4291624908
def Km : Nat := 0x0033003300000000
def Kn : Nat := 0xf000f000f000f000
def Ko : Nat := 0x5f5f4c4c5f5f4c4c
def Kp : Nat := 0xff00cc00ff00ff00
def Kq : Nat := 0xff00ff22ff00ff22
def Kr : Nat := 0xffffccff00000000
def Ks : Nat := 0x00003300ff00ff00
def Kt : Nat := 0x00ff00eeffffeeee
def Ku : Nat := 0x0f0f00000f0f0000
def Kv : Nat := 0x2020202020202020
def Kw : Nat := 0xf0a0f0a0f0a0f0a0
def Kx : Nat := 0xf0f0a0a0f0f0a0a0
def Ky : Nat := 0xff00cc0000000000
def Kz : Nat := 0xff22ff2222222222
def KA : Nat := 0xff55cc44ff55cc44
def KB : Nat := 0xffaaff00ffaaff00
def KC : Nat := 0xffff00aaffffaaaa
def KD : Nat := 0xffff3300ffff3300
def KE : Nat := 0x00a000a0a0a0a0a0
def KF : Nat := 0x00ff000000ff0000
def KG : Nat := 0x00ff00ccffffcccc
def KH : Nat := 0xaa88aa88aa88aa88
def KI : Nat := 0xff00cc00ffffcccc
def KJ : Nat := 0xffddccccffddcccc
def KK : Nat := 0xffff00ffffff0000
def KL : Nat := 1095216660480
def KM : Nat := 0x0000332200003322
def KN : Nat := 0x3333222233332222
def KO : Nat := 0xa0f0a0f0a0f0a0f0
def KP : Nat := 0xeeeeeeeeeeeeeeee
def KQ : Nat := 0xf0a0f0a0a0a0a0a0
def KR : Nat := 0xff00ff3300000000
def KS : Nat := 0xffa0ffa0ffa0ffa0
def KT : Nat := 0xffcccccc00000000
def KU : Nat := 0xffff00ff00000000
def KV : Nat := 0xffffff00ffff0000
def KW : Nat := 0x00fc00fc00fc00fc
def KX : Nat := 0x0303000003030000
def KY : Nat := 0x5555555500000000
def KZ : Nat := 0xa0a0a0a0f0f0f0f0
def K0 : Nat := 0xaa00aa00aaaaaaaa
def K1 : Nat := 0xaa8aaa8a0a0a0a0a
def K2 : Nat := 0xcceecceecceeccee
def K3 : Nat := 0xcceecceeeeeeeeee
def K4 : Nat := 0xdd00dd00dd00dd00
def K5 : Nat := 0xddccddccddccddcc
def K6 : Nat := 0xff55ff44ff55ff44
def K7 : Nat := 0xfff0fff0fff0fff0
def K8 : Nat := 0xffff0022ffff0022
def K9 : Nat := 0x0000ff0000000000
def Qa : Nat := 0x00330000ffffcccc
def Qb : Nat := 0x00330022ffffaaaa
def Qc : Nat := 0x00aa00aa00000000
def Qd : Nat := 0x00ff00aa00ff00aa
def Qe : Nat := 0x00ff22ee00ff22ee
def Qf : Nat := 0x00ff33cc00ff33cc
def Qg : Nat := 0x0a0a0a0a0a0a0a0a
def Qh : Nat := 0x5500770055007700
def Qi : Nat := 0xccccffcc00000000
def Qj : Nat := 0xccffccffcccccccc
def Qk : Nat := 0xeeeecccceeeecccc
def Ql : Nat := 0xf0e0f0e0a0a0a0a0
def Qm : Nat := 0xfafafafafafafafa
def Qn : Nat := 0xff000000ff000000
def Qo : Nat := 0xffa0ffa000000000
def Qp : Nat := 0xffccccccffcccccc
def Qq : Nat := 0xffddccccddddcccc
def Qr : Nat := 0xfffffcfcfffffcfc
def Qs : Nat := 148892199594
def Qt : Nat := 0x00ff00ccffffffcc
def Qu : Nat := 0x5454fcfc5454fcfc
def Qv : Nat := 0x5544554455445544
def Qw : Nat := 0xaaaa00aaaaaa00aa
def Qx : Nat := 0xccccffffcccccccc
def Qy : Nat := 0xffccccccffccffcc
def Qz : Nat := 0xffffa0a0ffffa0a0
def QA : Nat := 0xffffececffffecec
def QB : Nat := 0xffffeeee00000000
def QC : Nat := 730144440490
def QD : Nat := 0x00003322ffaaffaa
def QE : Nat := 0x0000fafa0000fafa
def QF : Nat := 0x00aa22aa00aa22aa
def QG : Nat := 0x00cc33cc00cc33cc
def QH : Nat := 0x0202aaaa0202aaaa
def QI : Nat := 0x20202020f0f0f0f0
def QJ : Nat := 0x2222ff222222ff22
def QK : Nat := 0x3322332200000000
def QL : Nat := 0x3333303033333030
def QN : Nat := 0x55aa55aa55aa55aa
def QO : Nat := 0x5f4c5f4c5f4c5f4c
def QP : Nat := 0x88aa88aa88aa88aa
def QQ : Nat := 0xa0a0b0b0a0a0b0b0
def QR : Nat := 0xa0b0a0b0a0b0a0b0
def QS : Nat := 0xaaaaa8a8aaaaa8a8
def QT : Nat := 0xaaaaaa00aaaaaa00
def QU : Nat := 0xccffccff00000000
def QV : Nat := 0xcfcfcccccfcfcccc
def QW : Nat := 0xdddddddd00000000
def QX : Nat := 0xf0e0f0e0f0e0f0e0
def QY : Nat := 0xf0f0e0e0f0f0e0e0
def QZ : Nat := 0xff00dd00ff00dd00
def Q0 : Nat := 0xff00ff33ff00ff00
def Q1 : Nat := 0xff22cc00ff22cc00
def Q2 : Nat := 0xff22ee22ff22ee22
def Q3 : Nat := 0xff33ff22ff33ff22
def Q4 : Nat := 0xffddcccc55554444
def Q5 : Nat := 0xffddffdd00000000
def Q6 : Nat := 0xffeeffee00220022
def Q7 : Nat := 0xffeeffee00aa00aa
def Q8 : Nat := 0xffff2222ffff2222
def Q9 : Nat := 0xffff88aaffff88aa
def Va : Nat := 4294967244
def Vb : Nat := 0x0000ffcc00000000
def Vc : Nat := 0x00330022ffffeeee
def Vd : Nat := 0x00a000a000a000a0
def Ve : Nat := 0x00ff00cc00000000
def Vf : Nat := 0x0202020202020202
def Vg : Nat := 0x2222222200000000
def Vh : Nat := 0x3030303030303030
def Vi : Nat := 0x3300330000000000
def Vj : Nat := 0x3333330000000000
def Vk : Nat := 0xa000a000a000a000
def Vl : Nat := 0xaa0aaa0a0a0a0a0a
def Vm : Nat := 0xaaaa0202aaaa0202
def Vn : Nat := 0xaaaaa0a0aaaaa0a0
def Vo : Nat := 0xe0e0e0e0e0e0e0e0
def Vp : Nat := 0xeecceecceecceecc
def Vq : Nat := 0xfcfc5454fcfc5454
def Vr : Nat := 0xff00ec00ff00ec00
def Vs : Nat := 0xffaaffaaff00ff00
def Vt : Nat := 0xffff00aaffff0000
def Vu : Nat := 0xffffaaaa00000000
def Vv : Nat := 0xffffaaaaffff0000
def Vw : Nat := 0xffffddccffffddcc
def Vx : Nat := 0xffffecec00000000
def Vy : Nat := 0xffffeeeeaaaaaaaa
def Vz : Nat := 0xffffffccff00ff00
def VA : Nat := 0xffffffccffff0000
def VB : Nat := 0xffffffccffffcccc
def VC : Nat := 219043332096
def VD : Nat := 0x0000330000000000
def VE : Nat := 0x0000cccc0000cccc
def VF : Nat := 0x0000ff220000ff22
def VG : Nat := 0x0022222200222222
def VH : Nat := 0x00330000ffffffcc
def VI : Nat := 0x0055005500000000
def VJ : Nat := 0x00aa008800aa0088
def VK : Nat := 0x00aa33aa00aa33aa
def VL : Nat := 0x00cc00ff00cc00cc
def VM : Nat := 0x00dd00dd00000000
def VN : Nat := 0x00dd00dd00cc00cc
def VO : Nat := 0x00ee00ee00ee00ee
def VP : Nat := 0x0f000f000f000f00
def VQ : Nat := 0x0f0f0c0c0f0f0c0c
def VR : Nat := 0x2233223300000000
def VS : Nat := 0x22ff00cc22ff00cc
def VT : Nat := 0x3320332033203320
def VU : Nat := 0x3322222233222222
def VV : Nat := 0x3322332233003300
def VW : Nat := 0x3333002233330022
def VX : Nat := 0x3333003300000000
def VY : Nat := 0x3333003333330000
def VZ : Nat := 0x3333330033330000
def V0 : Nat := 0x33bb00aa33bb00aa
def V1 : Nat := 0x50705070f0f0f0f0
def V2 : Nat := 0x55005500ff00ff00
def V3 : Nat := 0x5500ff005500ff00
def V4 : Nat := 0x5544554400000000
def V5 : Nat := 0x55554444ffffcccc
def V6 : Nat := 0x55ff44cc55ff44cc
def V7 : Nat := 0x5757000057570000
def V8 : Nat := 0x5f025f025f025f02
def V9 : Nat := 0x5f4c5f4c00000000
def Xa : Nat := 0x5f4e5f4e0a0a0a0a
def Xb : Nat := 0x8a8a88888a8a8888
def Xc : Nat := 0xa000b300a000b300
def Xd : Nat := 0xa0a0a0a000000000
def Xe : Nat := 0xa0a0aaaaa0a0aaaa
def Xf : Nat := 0xa0b0a0b0f0f0f0f0
def Xg : Nat := 0xa0ff80cca0ff80cc
def Xh : Nat := 0xa8a80000a8a80000
def Xi : Nat := 0xa8a8aaaaa8a8aaaa
def Xj : Nat := 0xaa88aa8800000000
def Xk : Nat := 0xaaaa0022aaaaaaaa
def Xl : Nat := 0xaaaaffeeaaaaaaaa
def Xm : Nat := 0xaaffaaff00000000
def Xn : Nat := 0xaaffaaffaaaaaaaa
def Xo : Nat := 0xbbaabbaabbaabbaa
def Xp : Nat := 0xccccccff00000000
def Xq : Nat := 0xccccccffcccccccc
def Xr : Nat := 0xccccffcccccccccc
def Xs : Nat := 0xccddccdd00000000
def Xt : Nat := 0xccffccccccffcccc
def Xu : Nat := 0xccffcceeccffccee
def Xv : Nat := 0xddccddcc00000000
def Xw : Nat := 0xddccddccffccffcc
def Xx : Nat := 0xddddccccddddcccc
def Xy : Nat := 0xddddddddcccccccc
def Xz : Nat := 0xdf8adf8adf8adf8a
def XA : Nat := 0xdfccdfccdfccdfcc
def XB : Nat := 0xecececececececec
def XC : Nat := 0xeeeeeeee00000000
def XD : Nat := 0xf0f00030f0f0f0f0
def XE : Nat := 0xf3f3f0f0f3f3f0f0
def XF : Nat := 0xf888f888f888f888
def XG : Nat := 0xf8f8f8f8f8f8f8f8
def XH : Nat := 0xfafaf0f0fafaf0f0
def XI : Nat := 0xff000000ff00ff00
def XJ : Nat := 0xff00aa00ff00aa00
def XK : Nat := 0xff00ee00ff00ee00
def XL : Nat := 0xff00ff0055005500
def XM : Nat := 0xff00ffffff00ff00
def XN : Nat := 0xff02ff025f0a5f0a
def XO : Nat := 0xff0aff0aff0aff0a
def XP : Nat := 0xff20ff20ff20ff20
def XQ : Nat := 0xff22cc22ff22cc22
def XR : Nat := 0xff22ff2200000000
def XS : Nat := 0xff22ff22ff00ff00
def XT : Nat := 0xff55000055550000
def XU : Nat := 0xff550000ff550000
def XV : Nat := 0xff55ff5500000000
def XW : Nat := 0xffa0cc80ffa0cc80
def XX : Nat := 0xffaaeeaaffaaeeaa
def XY : Nat := 0xffaaff8800000000
def XZ : Nat := 0xffcceecc00000000
def X0 : Nat := 0xffcceeccffcceecc
def X1 : Nat := 0xffccffee00002222
def X2 : Nat := 0xffcfaa8a0f0f0a0a
def X3 : Nat := 0xffdd000055550000
def X4 : Nat := 0xffdfccce5f5f4e4e
def X5 : Nat := 0xffeeffee00000000
def X6 : Nat := 0xfffcfffcfffcfffc
def X7 : Nat := 0xffff0030fffff0f0
def X8 : Nat := 0xffff00a0ffff00a0
def X9 : Nat := 0xffff00eeffff00ee
def Ya : Nat := 0xffff0a0affff0a0a
def Yb : Nat := 0xffffaa00ffffaa00
def Yc : Nat := 0xffffccccffffffcc
def Yd : Nat := 0xffffccffffffcccc
def Ye : Nat := 0xffffeecc00000000
def Yf : Nat := 0xffffeeccffffeecc
def Yg : Nat := 0xffffff22ffffff22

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
def s0_d_2 : List (List Nat) := [[Jb,Jd,Je]]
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
def s1_d_2 : List (List Nat) := [[Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x1bb01bb01bb01bb0
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (34952,3,[2,3],false) := mkSlice (w := 3) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(61680,3,[3,1,0],true),(65280,3,[2,1,0],true),(34952,3,[2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_s_0,s2_s_1,s2_s_2,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[4,5,7,8,9,11,12],[0,1,2,3,6,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [16,32,128,256,512,2048,4096]
def s2_QM : List Nat := [1,2,4,8,64,1024,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 3 3 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[1,3,0,2,4]]
def s2_d_4 : List (List Nat) := [[Jb,Jd,Kn,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [1]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 1 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[Jb,Jd,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 1) (nx := s2_x_4) (decHints s2_P 5 [196900]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 1 = s2_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 0x078a078a078a078a
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (3084,3,[0,3],false) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceD := [(43690,3,[3,2,1],true),(3084,3,[0,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,s3_s_1,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,128,256,512,1024]
def s3_QM : List Nat := [1,4,16,32,64,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 2 2 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,1,3,4,5]]
def s3_d_3 : List (List Nat) := [[Jy,J0,Je,Ja],[J0,Jb,XG,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[Jy,Jb,Jd,Je,Ja],[J0,Jb,Je,Ja],[J9,Jb,Jd,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 6 [1191956]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 3 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[Jb,Jd,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 3) (nx := s3_x_4) (decHints s3_P 7 [1196805]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 1 = s3_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 0x03dc03dc03dc03dc
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (2570,3,[1,3],false) := mkSlice (w := 1) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (4369,3,[2,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(2570,3,[1,3],false),(4369,3,[2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,s4_s_1,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,64,128,256,512]
def s4_QM : List Nat := [1,2,32,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2]]
def s4_d_5 : List (List Nat) := [[Jb,Jd,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 5 [65794]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 1 = s4_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 0x88fa88fa88fa88fa
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s5_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[Jb,Jd,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 1 = s5_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 0x025788fc025788fc
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (252645135,6,[0,3,1,4],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (858993459,6,[4,0,3,2],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (2863311530,6,[3,1,2,4],false) := mkSlice (w := 1) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (65535,4,[1,0,2,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (202116108,3,[4,3,0],true) := mkSlice (w := 2) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (252641280,3,[1,3,0],true) := mkSlice (w := 16) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_6 : SliceProp true s6_R s6_T (858980352,3,[2,3,0],true) := mkSlice (w := 16) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_7 : SliceProp true s6_R s6_T (3233857728,3,[4,3,0],true) := mkSlice (w := 6) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_8 : SliceProp true s6_R s6_T (655370,3,[1,4],false) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_9 : SliceProp true s6_R s6_T (2228258,3,[2,4],false) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_10 : SliceProp true s6_R s6_T (167774720,3,[1,4],false) := mkSlice (w := 9) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(252645135,6,[0,3,1,4],false),(858993459,6,[4,0,3,2],false),(2863311530,6,[3,1,2,4],false),(65535,4,[1,0,2,3],false),(202116108,3,[4,3,0],true),(252641280,3,[1,3,0],true),(858980352,3,[2,3,0],true),(3233857728,3,[4,3,0],true),(655370,3,[1,4],false),(2228258,3,[2,4],false),(167774720,3,[1,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,s6_s_2,s6_s_3,s6_s_4,s6_s_5,s6_s_6,s6_s_7,s6_s_8,s6_s_9,s6_s_10,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(10,[]),(7,[]),(6,[]),(3,[]),(5,[]),(0,[]),(1,[(0,0,1)]),(1,[]),(8,[]),(2,[]),(1,[(0,0,1),(1,4,2)]),(1,[(0,0,3)]),(1,[(2,0,3)]),(0,[(0,2,3)]),(4,[]),(1,[(2,0,3),(0,0,1)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,4,5,6,7,11,15,16,17,18,20,22,25],[0,1,8,9,10,12,13,14,19,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,16,32,64,128,2048,32768,65536,131072,262144,1048576,4194304,33554432]
def s6_QM : List Nat := [1,2,256,512,1024,4096,8192,16384,524288,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 17 17 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,1,3,5,4,9,7,6,8,15,11,17,18,13,22],[37,12,30,35,45,10,19,20,21,23,24,39,44,14,25,26],[32,33,42,43,47,49,54,27,34,36,40,41,48,50,53,71],[28,29,31,46,51,52,57,58,59,16,38,55,65,69,70,72],[73,74,77,78,79,95,100,104,56,60,61,62,63,64,68,75],[76,83,84,85,89,90,91,92,93,97,98,102,103,105,106,114],[66,67,80,81,82,86,87,88,94,96,99,101,107,111,112,113],[115,116,118,119,120,108,109,110,117,121]]
def s6_d_3 : List (List Nat) := [[JF,Jm,0xffa8ff88ffa8ff88,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[Kh,Jl,J3,Ja,Jf],[Kh,V7,Jb,Jd,Ja],[Kh,J3,Jb,Ja,Jg],[VJ,JF,Jm,Ja,Jf],[KW,JF,Jm,Ja,Jf],[KW,Jb,Kc,Ja,Jg],[KF,JF,Jm,Ja,Jf],[Jx,JF,Jm,Ja,Jf],[QH,Jb,Je,Ja,Jg],[QH,Jb,Jm,Ja,Jg],[KX,Qu,Jb,Jd,Ja],[0x0303cccc0303cccc,Jb,Kc,Jm,Ja],[Ku,Qu,Jb,Jd,Ja],[QL,JI,Jb,Jm,Ja],[0x5454747454547474,JF,Jm,Ja,Jf],[Qu,Jb,Jm,Ja,Jg],[Qh,JF,Je,Jm,Jf],[Qh,JF,Jm,Jf],[Qh,JF,Jm,Jf,Jg],[Xb,Jb,Jm,Ja,Jf],[Xh,Jb,Jm,Ja,Jg],[0xa8a88888a8a88888,JF,Jm,Ja,Jf],[J3,JI,Jd,Ja,Kj],[J3,JI,Jd,Ja,Qr],[J3,JI,Je,Ja,Jg],[J3,JI,Jm,Ja,Jg],[J3,JF,Jm,Ja,Jf],[JI,Jb,QV,Jm,Ja],[JI,Jb,Jm,KB,Jg],[Vm,Jb,Jm,Ja,Jg],[JF,Jb,Jm,Ki,Jf],[JF,Je,Jm,Ki,Jf],[JF,Kc,Jm,Ja,Jf],[JF,Jm,Ja,Ki,Jf],[JF,Jm,Ki,Jf],[JF,Jm,Ki,Jf,Jg],[Jb,Qk,Jm,KB,Jf],[Jb,Vq,Jm,Ja,Jg],[Jb,Jm,Ja,0xff03cc00ff03cc00,Jf],[Jb,Jm,Ja,0xfffc3300fffc3300,Jf],[Jb,Jm,KB,Jf,Jg],[Jb,Jm,Ki,Jf,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 1) (nx := s6_x_3) (decHints s6_P 17 [0x61b0600b06030b2b,721154]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 42 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[JY,Jb,Jm,Ja,Jf],[JG,KX,Jb,Jd,Je,Ja],[JG,KX,Jb,Jd,Jm,Ja],[JG,Ku,Jb,Jd,Jm,Ja],[JG,Jb,Jm,Ja,Jg],[Kh,Vf,Jb,Jd,Ja,Jf],[Kh,Qg,Jb,Jd,Ja,Jf],[Kh,Jl,Jb,Je,Ja,Jf],[Kh,Jl,Jb,Jm,Ja,Jf],[Kh,JC,Jb,Jm,Ja,Jf],[Kh,J3,Jb,Jd,Ja,Jf],[Kh,Jb,Jm,Ja,Jg],[VJ,JF,Jd,Je,Ja,Jf],[KW,KX,Jb,Jd,Ja,Jf],[KW,JC,Jb,Jm,Jf],[KW,Jb,Jd,Kc,Ja,Jf],[KW,Jb,Jm,Ja,Jf,Jg],[KF,JF,Jd,Je,Ja,Jf],[KF,Jb,Jm,Ja,Jf,Jg],[Jx,JF,Jd,Je,Ja,Jf],[Jx,Jb,Jm,Ja,Jf,Jg],[0x00ff00fc00ff00fc,Jb,Jd,Jm,Jf],[0x00ffff0000ffff00,Jb,Jd,Je,Jf],[QH,Jb,Jd,Je,Ja,Jf],[QH,Jb,Jd,Jm,Ja,Jf],[KX,JI,Jb,Jd,Jm,Ja],[Ku,JI,Jb,Jd,Jm,Ja],[VQ,JI,Jb,Jd,Je,Ja],[Jl,J3,Jm,Ja,Jf],[Jl,Jb,Kc,Jm,Ja,Jf],[JC,Jb,Kc,Jm,Ja,Jf],[QL,JI,Jb,Jd,Je,Ja],[QL,Jb,Jm,Ja,Jf],[JS,Jb,Jm,Ja,Jf],[Qu,Jb,Jd,Je,Ja,Jf],[Qu,Jb,Jd,Jm,Ja,Jf],[Qh,JF,Jd,Je,Jf],[Qh,JF,Jd,Je,Jf,Jg],[J8,Jm,Ja,Jf,Jg],[V7,Jb,Jd,Jm,Ja,Jf],[Xb,Jb,Jd,Je,Ja,Jf],[Xe,Jb,Jd,Jm,Ja,Jf],[Xh,Jb,Jd,Jm,Ja,Jf],[J3,JI,Jd,Je,Ja,Jf],[J3,JI,Jd,Jm,Ja,Jf],[J3,Jb,Jd,Ja,Jf,Kj],[J3,Jb,Jd,Ja,Jf,Qr],[J3,Jb,Je,Ja,Jf,Jg],[J3,Jb,Jm,Ja,Jf,Jg],[Xi,Jb,Jd,Je,Ja,Jf],[Xi,Jb,Jd,Jm,Ja,Jf],[0xaaa8aaa8aaa8aaa8,Jd,Jm,Ja,Jf],[JI,Jb,Jd,QV,Je,Ja],[JI,Jb,Jd,Je,XE,Ja],[JI,Jb,Jd,Je,Ja,Qr],[JI,Jb,Jd,Je,KB,Jg],[JI,Jb,Jd,Jm,Ja,Kj],[JI,Jb,Jd,Jm,Ja,Qr],[JI,Jb,Jd,Jm,KB,Jf],[JI,Jb,Qk,Jm,Ja,Jf],[JI,Jb,Je,Jm,Ja,Jg],[JI,Jb,Jm,Ja,Jf,Jg],[JI,Jb,Jm,Ja,Jg],[Vm,Jb,Jd,Je,Ja,Jf],[Vm,Jb,Jd,Jm,Ja,Jf],[JF,Jb,Jd,Je,Ki,Jf],[JF,Jb,Je,Jm,Ja,Jf],[JF,Jb,Jm,Ja,Jf],[JF,Jb,Jm,Ja,Jf,Jg],[JF,Jd,Je,Ja,Ki,Jf],[JF,Jd,Je,Ki,Jf],[JF,Jd,Je,Ki,Jf,Jg],[JF,Je,Jm,Ja,Jf],[JF,Jm,Ja,Jf],[JF,Jm,Ja,Jf,Jg],[Vn,Jb,Jd,Jm,Ja,Jf],[QS,Jb,Jd,Je,Ja,Jf],[QS,Jb,Jd,Jm,Ja,Jf],[QS,Jd,Je,Ja,Jf],[QS,Jd,Jm,Ja,Jf],[QT,Jd,Jm,Ja,Jf],[Jb,Jd,Qk,Je,KB,Jf],[Jb,Jd,Je,Vq,Ja,Jf],[Jb,Jd,Je,KB,Jf,Jg],[Jb,Jd,Je,Ki,Jf,Jg],[Jb,Jd,0xfc00fcfcfc00fcfc,Jm,Ja,Jf],[Jb,Jd,Kc,Ja,K7,Jf],[Jb,Jd,Kc,Ja,X6,Jf],[Jb,Jd,Vq,Jm,Ja,Jf],[Jb,Jd,0xfcfcfc00fcfcfc00,Jm,Ja,Jf],[Jb,Jd,Jm,0xfdfd0000fdfd0000,Ja,Jf],[Jb,Jd,Jm,Ja,0xff030000ff030000,Jf],[Jb,Jd,Jm,Ja,0xfffc0000fffc0000,Jf],[Jb,Jd,Jm,0xff02ff02ff02ff02,Jf],[Jb,Jd,Jm,XO,Jf],[Jb,Jd,Jm,KB,Jf],[Jb,Xt,Jm,Ja,Jf],[Jb,QV,Jm,Ja,Jf],[Jb,Qk,Jm,Ja,Jf],[Jb,Je,Kc,Ja,Jg],[Jb,Kc,0xfcfcccccfcfccccc,Jm,Ja,Jf],[Jb,Kc,Jm,Ja,Jf,Jg],[Jb,Kc,Jm,Ja,Jg],[Jb,Jm,Ja,Jf,KD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 42) (nx := s6_x_4) (decHints s6_P 291 [0xb01b31bc304671dd,0x1cb0bbb18d3bb1b2,0x4bdb00f14b232c02,0xc23c32fbfbebeb02,0x10ed6d1c0edcc1c4,0xb31317b2cd0f201b,0xc00bcc5c016d0217,0x1ec02b210178bdc6,0x7c0130c0d015b020,0x235b0d502fc10cfc,0x31c0ed0121bb8c7c,0x7b2fc7b0c39b00b2,0xbd0d5703d9b0b03d,0x2077c09b5c5b3730,0xc024149c68d30206,0xb2d037cd037018c9,0x16c1da14ad09d1d0,0xccb9d2d07d1fd404,0xadeb3013acdb107d,0x1313131fb301078b,0xbd00b043d0b32413,0x2106102bc41cd00b,0xc4ec2010bd201201,0x14541313c5017101,0x4b15d314c5b33bac,207888]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 104 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[0x00000a0a00000a0a,Jb,Jd,Je,Ja,Jf],[JY,Jb,Jd,Je,Ja,Jf],[JG,Ku,Jb,Jd,Je,Ja],[JG,Vh,Jb,Jd,Ja,Jf],[JG,JZ,Jb,Jd,Je,Ja],[JG,JI,Jd,Je,Ja,Jf],[JG,Jb,Jd,Je,Jm,Ja,Jf],[JG,Jb,Jd,Je,Ja,Jg],[JG,Jb,Jd,Je,Ja,Kj],[JG,Jb,Jd,Jm,Ja,Jf],[Kh,Jb,Jd,Je,Jm,Ja,Jf],[Kh,Jb,Jd,Je,Ja,Jf],[Kh,Jb,Jd,Jm,Ja,Jf],[Jw,KF,Jb,Jd,Je,Jf],[KW,Jb,Jd,Jm,Ja,Jf],[KF,Jb,Jd,Je,Ja,Jf,Jg],[KF,Jb,Jd,Jm,Ja,Jf],[Jx,Jb,Jd,Je,Ja,Jf,Jg],[Vf,Jb,Jd,Je,Ja,Jf],[Vf,Jb,Jd,Jm,Ja,Jf],[KX,Jb,Jd,Je,Ja,Jf],[KX,Jb,Jd,Jm,Ja,Jf],[0x0a0a00000a0a0000,Jb,Jd,Je,Ja,Jf],[Qg,Jb,Jd,Jm,Ja,Jf],[Qg,Jb,Jd,Ja,Jf,Kj],[Ku,JI,Jb,Jd,Je,Ja],[Ku,Jb,Jd,Jm,Ja,Jf],[Ku,Jb,Jd,Ja,K7,Jf],[Ku,Jb,Jd,Ja,Jf,Kj],[VQ,Jb,Jd,Je,Ja,Jf],[0x2222000022220000,Jb,Jd,Je,Ja,Jf],[Jl,Jb,Je,Jm,Ja,Jf],[Jl,Jb,Je,Ja,Jf,Jg],[Jl,Jb,Jm,Ja,Jf],[Vh,JI,Jb,Jd,Ja,Jf],[JC,Jb,Jm,Ja,Jf],[JZ,JI,Jb,Jd,Je,Ja],[JZ,Jb,Je,Ja,Jf,Jg],[QL,Jb,Jd,Je,Ja,Jf],[JS,Jb,Jd,Je,Ja,Jf],[V3,JI,Jb,Jd,Je,Jf],[V3,Jb,Jd,Je,Jf],[J8,Jd,Je,Ja,Jf,Jg],[0x8888aaaa8888aaaa,Jb,Jd,Je,Ja,Jf],[Xe,Jb,Jd,Je,Ja,Jf],[J3,Jb,Jd,Je,Jm,Ja,Jf],[J3,Jb,Jd,Je,Ja,Jf],[J3,Jb,Jd,Jm,Ja,Jf],[J9,JI,Jd,Je,Ja,Jf],[JI,Jb,Jd,Qk,Je,Ja,Jf],[JI,Jb,Jd,Je,XH,Ja,Jf],[JI,Jb,Jd,Je,Jm,Ja,Jf],[JI,Jb,Jd,Je,Ja,Jf,Jg],[JI,Jb,Jd,Je,Ja,Jf,Kj],[JI,Jb,Jd,Je,Ja,Jg],[JI,Jb,Jd,Je,Ja,Kj],[JI,Jb,Jd,Je,KB,Jf],[JI,Jb,Jd,Jm,Ja,Jf],[JF,Jb,Jd,Je,Ja,Jf],[JF,Jb,Jd,Je,Ja,Jf,Jg],[JF,Jd,Je,Ja,Jf],[JF,Jd,Je,Ja,Jf,Jg],[Vn,Jb,Jd,Je,Ja,Jf],[Vn,Jb,Jd,Je,Ja,Jf,Kj],[QT,Jd,Je,Ja,Jf],[Jb,Jd,0xcccceeeecccceeee,Je,Ja,Jf],[Jb,Jd,0xccff0000ccff0000,Je,Ja,Jf],[Jb,Jd,Xt,Je,Ja,Jf],[Jb,Jd,QV,Je,Ja,Jf],[Jb,Jd,Qk,Je,Ja,Jf],[Jb,Jd,Je,0xf0f0fafaf0f0fafa,Ja,Jf],[Jb,Jd,Je,XE,Ja,Jf],[Jb,Jd,Je,0xf500f500f500f500,Jf],[Jb,Jd,Je,XH,Ja,Jf],[Jb,Jd,Je,Kc,Jm,Ja,Jf],[Jb,Jd,Je,Kc,Ja,Jf],[Jb,Jd,Je,Qn,Jf,Jr],[Jb,Jd,Je,Ja,Jf,KD],[Jb,Jd,Je,Ja,Jf,Qr],[Jb,Jd,Je,XO,Jf],[Jb,Jd,Je,KB,Jf],[Jb,Jd,0xf0f0fff0f0f0fff0,Ja,Jf],[Jb,Jd,Kc,Jm,Ja,Jf],[Jb,Jd,Jm,Ja,K7,Jf],[Jb,Jd,Jm,Ja,X6,Jf],[Jb,Jd,Jm,Ja,Jf,Kj],[Jb,Jd,Jm,Ja,Jf,Qr],[Jb,Jd,Jm,Ja,Jf,Jr],[Jb,Je,Jm,Ja,Jf,Jg],[Jb,Jm,Ja,Jf,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 104) (nx := s6_x_5) (decHints s6_P 912 [0x21b4017162321e3f,0xb303040203cb22b4,0x4f2f132124253502,0x040db4030402bcb3,0xf11b303243032323,0x46b20bbdb3603022,0xb4fb30240372f231,0x06b3230482f0313e,0x15d4c344bcc3c302,0x02a3f32082030c23,0x8bdc027b5c026c7d,0x08b26302f1243f02,0x12531020215bec02,0x013f31c3f0120a10,0x502152f04b101601,0x2f162f013a153b2b,0x13bbb7c13b6b1024,0x201521621437b13b,0xeb1012123123f010,0x454220f521012514,0x1042f1cd218c2ed5,0x231246cb8c13b620,0xa012352341321621,0x50213a141c13b420,0xfb10121201010121,0x8d9b1b0801210513,0xf0803027420203c1,0x530f0504c19c7d93,0x0301350431050530,0xd1023ac131d1a321,0x1706060506050232,0x310130213101000f,0x053501210242cd52,0x0201201f21fe0f01,0x02f0f019b0d0f3dd,0x05202302cc11f10f,0x01256257551f7f1f,0x0f2e0f7029d15212,0x2730b0f54d8c50f7,0x740f05035362580f,0x301c4d590f70f070,0x5251d4d50f236252,0x241f520b020f1f52,0x1dd53f051f32540f,0x23f0f0733f41f0ad,0x12137c60f90f80f0,0xf61f0370140292f6,0x781f03713003f171,0x073d6db2fa2f0414,0xdc3040410a1f91f7,0x3017b1f107bcc2f1,0x41212c1f323231ec,0x43f106013023e1f2,0x2f1420f0bd13b010,0x1053f13704142044,0x05330f01a1a24120,0x13120a02c2512032,0x6b63f46b2c6bfc05,0x00c2530102512f2c,0xfd1f34d1a36093f6,0x2321210101a010a0,0x5b0f033f2101023f,0xd3f80d0dd8d6b602,0x0383f73f9c6b2c6b,0x101626135cc0f102,0x1016031f23612f17,0x0f01f1323b3f2c0f,0x101015ac146c1f35,0xe2fd2f360f11f132,0x101013ac14131010,0xf2d20420e1f2fd32,0x470f21fa14020132,0x3f5124041091f61f,0x90f80f0110f01216,0xa1fb1f71f81f0db3,0x83f73f6c100f01b1,0xb0108b30121815d3,5]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_6 : 90 = s6_d_6.length := rfl
def s6_d_7 : List (List Nat) := [[JG,Jb,Jd,Je,Ja,Jf],[Jw,Jb,Jd,Je,Ja,Jf],[Jy,Jb,Jd,Je,Ja,Jf],[KF,Jb,Jd,Je,Ja,Jf],[Qg,Jb,Jd,Je,Ja,Jf],[VP,Jb,Jd,Je,Ja,Jf],[Ku,Jb,Jd,Je,Ja,Jf],[Jl,Jb,Jd,Je,Ja,Jf],[Vh,Jb,Jd,Ja,Jf],[JC,Jb,Jd,Je,Ja,Jf],[JZ,Jb,Jd,Je,Ja,Jf],[J9,Jb,Jd,Je,Ja,Jf],[JI,Jb,Jd,Je,Ja,Jf],[Jb,Jd,Je,Jm,Ja,Jf],[Jb,Jd,Je,Qn,Ja,Jf],[Jb,Jd,Je,Ja,Jj,Jf],[Jb,Jd,Je,Ja,K7,Jf],[Jb,Jd,Je,Ja,Jf,Jg],[Jb,Jd,Je,Ja,Jf,Kj],[Jb,Jd,Je,Ja,Jf,Jr],[Jb,Jd,Jm,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 90) (nx := s6_x_6) (decHints s6_P 416 [0x202b92f304bab13f,0xeb04bab6261bb2f4,0xb3c42dbfb30cb24c,0x040208f1f602020b,0x6c262071f202027b,0x1fe2f8b207b255c0,0x600d21010fc1b0c9,0x13bf0f420c120202,0x213b6269b805b81f,0x1451268c85bb47c5,0xb9c8b0272459b1c8,0x089801212ac2d1d2,0x1fd2f6020209cb9d,0xce0f309c169ad606,0x2123025bc2f1219b,0x10bc95db33d501a0,0x010f20260535350a,0x09c5a2f52f04bab2,0xf50f260c5a1f62f2,0x04b10fab7cdbd6e1,0x54d20f09d260f31f,0x92027c540f30f23d,0xb111f01f0fc1081d,0x822f96989eb31f28,0xb1f0208c02f80b0f,0x0205b5dcca0f1c1f,0xb0f202020d1f2602,0xac92621c61010620,0xf51f0fb34d20f014,0xabdd02b170f80f41,0x40410bcbc32f22f9,0x2105c308d12a0f12,0xf30f20d831302dc0,0x21b190f72f23c340,0xf10a0f10312302f8,0x2f26262369b9b800,0xd1fd0f203c0f2ab8,0x84c60fec021f2d96,0xff2f7d03f032fad9,0x000006cc0ffd6d12]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
def s6_x_7 := toC16 s6_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_7 : 21 = s6_d_7.length := rfl
def s6_d_8 : List (List Nat) := [[Jb,Jd,Je,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_8 : LevelN true s6_T 8 s6_d_8 := levelStep_fast (nl := 21) (nx := s6_x_7) (decHints s6_P 30 [0xbb5ddbab8fbab9fd,0xc5c93c85b7b91b6d,0x7deb8b4b6c8ccdc4,13315052]) s6_cfg s6_l_7 s6_n_7 rfl (by decide +kernel)
def s6_x_8 := toC16 s6_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_8 : 1 = s6_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 9 := lowSearch s6_B s6_l_8 (by decide +kernel)

def s7_T : Nat := 0x98f098f098f098f0
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (61440,3,[0,1],true) := mkSlice (w := 12) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(43690,3,[1,2,3],false),(52428,3,[0,2,3],false),(61440,3,[0,1],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,s7_s_2,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,6,7,11,12,15],[0,1,2,3,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,64,128,2048,4096,32768]
def s7_QM : List Nat := [1,2,4,8,256,512,1024,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,3,0,2,4]]
def s7_d_4 : List (List Nat) := [[J0,Jb,Jd,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [1]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 1 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[Jb,Jd,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 1) (nx := s7_x_4) (decHints s7_P 5 [143380]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 0x2e2e2e2e2e2e2e2e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32]
def s8_QM : List Nat := [1,16,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[Jb,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_2 : 1 = s8_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 0x07f7f72207f7f722
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,11,15),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (2863311530,6,[3,4,1,2],true) := mkSlice (w := 1) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (983055,3,[4,0,1],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (2852170240,3,[4,1,2],true) := mkSlice (w := 9) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (2863267840,3,[3,1,2],true) := mkSlice (w := 17) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (269488144,3,[3,4],false) := mkSlice (w := 4) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_6 : SliceProp true s9_R s9_T (2155905152,3,[3,4],false) := mkSlice (w := 7) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(2863311530,6,[3,4,1,2],true),(3855,3,[3,0,1],false),(983055,3,[4,0,1],false),(2852170240,3,[4,1,2],true),(2863267840,3,[3,1,2],true),(269488144,3,[3,4],false),(2155905152,3,[3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,s9_s_1,s9_s_2,s9_s_3,s9_s_4,s9_s_5,s9_s_6,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(2,[]),(4,[]),(5,[]),(1,[]),(3,[]),(0,[(0,0,1)]),(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,5,8,9,10,12,13,14,15,16,17,18,20,21,22,23,24,25,26],[0,2,3,4,6,7,11,19,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,32,256,512,1024,4096,8192,16384,32768,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864]
def s9_QM : List Nat := [1,4,8,16,64,128,2048,524288,134217728,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 8 8 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,4,5,8,9,10,6,7,11,12,13,14,15],[16]]
def s9_d_5 : List (List Nat) := [[Jb,Jd,0xf0f0f000f0f0f000,Ja,Jf],[Jb,Jd,Je,Qn,Jr]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 8 [555819302]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 2 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[0x0000f0f00000f0f0,Jb,Jd,Je,Ja,Jf],[Jw,Jb,Jd,Je,Ja,Jf],[0x00f000f000f000f0,Jb,Jd,Je,Ja,Jf],[KF,Jb,Jd,Je,Ja,Jf],[Jb,Jd,Kn,Je,Ja,Jf],[Jb,Jd,0xf0f00000f0f00000,Je,Ja,Jf],[Jb,Jd,Je,Qn,Ja,Jf],[Jb,Jd,Je,Ja,Jf,Jr]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 2) (nx := s9_x_5) (decHints s9_P 69 [0x4102121302102108,0x0302145124305405,0x0191041303040413,0x0206214023274513,83745]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_6 : 8 = s9_d_6.length := rfl
def s9_d_7 : List (List Nat) := [[Jb,Jd,Je,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 8) (nx := s9_x_6) (decHints s9_P 18 [0x2b81b03030303a5b,192197558]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_7 : 1 = s9_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 0x07f207f207f207f2
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (4369,3,[2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (17476,3,[2,3],false) := mkSlice (w := 2) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(3855,3,[3,0,1],false),(4369,3,[2,3],false),(17476,3,[2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,s10_s_1,s10_s_2,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,16,32,64,128,256,512,1024]
def s10_QM : List Nat := [1,4,8,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 3 3 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,3,2,4,5,6]]
def s10_d_4 : List (List Nat) := [[VP,Jb,Jd,Je,Ja],[Jb,Jd,Je,Ja,K7],[Jd,Je,Qm,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 4 [258]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[Jb,Jd,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 7 [37950726]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 1 = s10_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 0x07778afa07778afa
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3435973836,6,[2,3,0,4],false) := mkSlice (w := 2) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (286331153,3,[4,2,3],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (2694881440,3,[4,3,1],true) := mkSlice (w := 5) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (786444,3,[0,4],false) := mkSlice (w := 2) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (201329664,3,[0,4],false) := mkSlice (w := 10) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(3435973836,6,[2,3,0,4],false),(4278255360,6,[0,1,2,4],false),(13107,3,[0,2,3],false),(286331153,3,[4,2,3],false),(2694881440,3,[4,3,1],true),(786444,3,[0,4],false),(201329664,3,[0,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,s11_s_1,s11_s_2,s11_s_3,s11_s_4,s11_s_5,s11_s_6,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(4,[]),(2,[]),(6,[]),(3,[]),(0,[]),(1,[(0,0,1)]),(1,[(2,0,3)]),(1,[(0,0,3)]),(1,[]),(1,[(2,0,3),(0,0,1)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,9,11,15,16,17,18,20,21,22,24,25,26],[0,2,8,10,12,13,14,19,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,64,128,512,2048,32768,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864]
def s11_QM : List Nat := [1,4,256,1024,4096,8192,16384,524288,8388608,134217728,268435456,536870912,1073741824,2147483648]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 11 11 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,0,2,4,3,11,12,13,15,6,14,16,17,7,9,19],[20,5,8,18,21,22,26,27,10,23,24,25,28,29]]
def s11_d_3 : List (List Nat) := [[QE,J0,Kn,Jf],[J0,XF,Qm,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [21]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[JG,J0,Kn,Je,Jf],[QE,J0,Je,Ja,Jf],[QE,Jb,Jd,Kn,Jf],[J0,Jb,Je,XF,Jf],[J0,Kn,Qm,Jf],[J0,Je,Ja,Jf,Ya]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 9 [21581878535]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 6 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[JG,J0,Je,Ja,Jf],[JG,Jb,Jd,Kn,Je,Jf],[QE,Jb,Jd,Je,Ja,Jf],[Qg,J0,Je,Ja,Jf],[0x7070707070707070,J0,Jb,Ja,Jf],[0x7700770077007700,J0,Jb,Je,Jf],[J0,Jb,Kn,Je,Jf],[J0,Jb,XG,Ja,Jf],[J0,Je,Qm,Ja,Jf],[J0,Je,Ja,Jf,Jq],[0x8888cccc8888cccc,Jb,Je,Ja,Jf],[JI,Jb,Jd,Kn,Je,Jf],[Jb,0xc8c8c8c8c8c8c8c8,Je,Ja,Jf],[Jb,0xcccc8888cccc8888,Je,Ja,Jf],[Jb,0xccccc0c0ccccc0c0,Je,Ja,Jf],[Jb,Jd,Kn,Qm,Jf],[Jb,Jd,Kn,Jf,Kj],[Jb,Jd,Je,Ja,Jf,Ya]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 6) (nx := s11_x_4) (decHints s11_P 65 [0x13760510db52011b,0x8010a121242100b3,0x2608431402021015,0x0170108102010230,45313]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 18 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[JG,Jb,Jd,Je,Ja,Jf],[Qg,Jb,Jd,Je,Ja,Jf],[Ku,Jb,Jd,Je,Ja,Jf],[0x5555000055550000,Jb,Jd,Je,Ja,Jf],[J0,Jb,Je,Ja,Jf],[JI,Jb,Jd,Je,Ja,Jf],[Jb,Jd,Kn,Je,Jf],[Jb,Jd,Je,Qm,Ja,Jf],[Jb,Jd,Je,Ja,Jf,Jq],[Jb,Jd,Je,Ja,Jf,Kj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 18) (nx := s11_x_5) (decHints s11_P 121 [0x302b625302b4032c,0x12101420a321c014,0x8b0102031409b210,0x35b029a4b020b984,0x07b403901011b905,0x60abbb1b107bab23,0xb131eb0134b10cb1,0x1fb030205b27024b,0x0cb10c0102b01010,65]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 10 = s11_d_6.length := rfl
def s11_d_7 : List (List Nat) := [[Jb,Jd,Je,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 10) (nx := s11_x_6) (decHints s11_P 18 [0x54b0b3b68b486b9b,0x0003b75b41b3b6ba]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_7 : 1 = s11_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 8 := lowSearch s11_B s11_l_7 (by decide +kernel)

def s12_T : Nat := 0x000ff7f2000ff7f2
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (252645135,6,[0,1,4,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (1114129,3,[2,4],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (8913032,3,[2,4],false) := mkSlice (w := 3) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (16843009,3,[3,4],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (67372036,3,[3,4],false) := mkSlice (w := 2) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(252645135,6,[0,1,4,3],false),(3435973836,6,[0,2,3,4],false),(3855,3,[3,0,1],false),(1114129,3,[2,4],false),(8913032,3,[2,4],false),(16843009,3,[3,4],false),(67372036,3,[3,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_s_0,s12_s_1,s12_s_2,s12_s_3,s12_s_4,s12_s_5,s12_s_6,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(5,[]),(2,[]),(0,[]),(0,[(1,2,3)]),(0,[(1,0,2)]),(1,[]),(6,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19],[0,2,3,11,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,16,32,64,128,256,512,1024,4096,8192,16384,32768,65536,131072,262144,524288]
def s12_QM : List Nat := [1,4,8,2048,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 9 9 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,0,2,3,9,4,5,6,7,10,8,11,12,13,14,15]]
def s12_d_5 : List (List Nat) := [[VE,Je,Ja,Jf,Jq]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 4 [8244]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 1 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[JG,Jd,Je,Ja,Jf],[VE,Jb,Je,Ja,Jf],[KF,Jb,Jd,Je,Ja,Jf],[J0,Jb,Je,Ja,Jf],[Jb,Jd,Je,Ja,Jf,Jr],[Jd,Je,Ja,Jf,Jq]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 1) (nx := s12_x_5) (decHints s12_P 42 [0x310101420212a029,0x1061010202010310,70666097430]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_6 : 6 = s12_d_6.length := rfl
def s12_d_7 : List (List Nat) := [[Jb,Jd,Je,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 6) (nx := s12_x_6) (decHints s12_P 17 [0x9850413b0151b84b,731925]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_x_7 := toC16 s12_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_7 : 1 = s12_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 0x88fafffa88fafffa
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (50529027,3,[0,3,4],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (1145324612,3,[2,3,4],false) := mkSlice (w := 2) s13_B s8_B s8_L (by decide +kernel)
def s13_Z : List SliceD := [(4294901760,4,[0,1,2,3],false),(50529027,3,[0,3,4],false),(1145324612,3,[2,3,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_s_0,s13_s_1,s13_s_2,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,27,31],[0,2,16,18,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,134217728,2147483648]
def s13_QM : List Nat := [1,4,65536,262144,16777216,33554432,67108864,268435456,536870912,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 3 3 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[3,0,1,2,4,5]]
def s13_d_3 : List (List Nat) := [[Jb,Jd,Qn,K7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[Jb,Jd,Je,Qn,Ja],[Jb,Jd,Ja,K7,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 3 [4]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 2 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[Jb,Jd,Je,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 2) (nx := s13_x_4) (decHints s13_P 9 [12922851861]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 1 = s13_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def stop_T : Nat := 0x00df33ce5f5f5f4e
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,0,16),(5,7,39)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,9,[5,1,4,0,3],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (281470681808895,8,[0,2,5,1,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348814741910323,8,[3,5,0,2,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,8,[0,2,1,4,3],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (71777214294589695,6,[1,5,4,0,2],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (187647121205930,6,[1,3,2,5],true) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (264913582878960,6,[5,0,1,3],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3472328296227680304,6,[3,5,0,4],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3689348813882916864,6,[0,2,3,4],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (17361641477096079360,6,[0,1,4,3],false) := mkSlice (w := 36) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (67555025218437360,4,[1,5,4,0],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (255,3,[1,0,2],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (13107,3,[3,0,2],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (3342387,3,[4,0,2],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (150117696964744,3,[3,2,5],true) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (186916976765440,3,[1,2,5],true) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (211930866303168,3,[3,0,5],true) := mkSlice (w := 6) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (263882790727680,3,[1,0,5],true) := mkSlice (w := 12) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (14355442855575552,3,[4,0,2],false) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (2449995581255328256,3,[4,2,5],true) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (2459565875921944576,3,[4,2,3],true) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (3458817291183992832,3,[4,0,5],true) := mkSlice (w := 12) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (9838113388281462784,3,[3,2,5],true) := mkSlice (w := 19) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (13889101254044418048,3,[3,0,5],true) := mkSlice (w := 22) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (5519032975360,3,[1,3],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (176609055211520,3,[1,3],false) := mkSlice (w := 37) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (72340172821233664,3,[3,4],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1157442765139738624,3,[3,4],false) := mkSlice (w := 36) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,9,[5,1,4,0,3],false),(281470681808895,8,[0,2,5,1,3],false),(3689348814741910323,8,[3,5,0,2,4],false),(18446744069414584320,8,[0,2,1,4,3],false),(71777214294589695,6,[1,5,4,0,2],false),(187647121205930,6,[1,3,2,5],true),(264913582878960,6,[5,0,1,3],false),(3472328296227680304,6,[3,5,0,4],false),(3689348813882916864,6,[0,2,3,4],false),(17361641477096079360,6,[0,1,4,3],false),(67555025218437360,4,[1,5,4,0],false),(255,3,[1,0,2],false),(13107,3,[3,0,2],false),(3342387,3,[4,0,2],false),(150117696964744,3,[3,2,5],true),(186916976765440,3,[1,2,5],true),(211930866303168,3,[3,0,5],true),(263882790727680,3,[1,0,5],true),(14355442855575552,3,[4,0,2],false),(2449995581255328256,3,[4,2,5],true),(2459565875921944576,3,[4,2,3],true),(3458817291183992832,3,[4,0,5],true),(9838113388281462784,3,[3,2,5],true),(13889101254044418048,3,[3,0,5],true),(5519032975360,3,[1,3],false),(176609055211520,3,[1,3],false),(72340172821233664,3,[3,4],false),(1157442765139738624,3,[3,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,stop_s_24,stop_s_25,stop_s_26,stop_s_27,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(26,[]),(22,[]),(25,[]),(13,[]),(19,[]),(12,[]),(24,[]),(5,[]),(8,[]),(4,[]),(17,[]),(7,[]),(27,[]),(11,[]),(18,[]),(0,[(1,1,2),(1,1,4),(0,6,0)]),(15,[]),(23,[]),(4,[(0,3,4)]),(8,[(1,2,3)]),(1,[]),(1,[(1,3,4)]),(0,[(0,0,4)]),(2,[]),(3,[(1,3,4)]),(2,[(0,2,3)]),(2,[(0,0,1)]),(1,[(2,2,4)]),(0,[(1,1,2),(0,5,4)]),(2,[(1,0,4)]),(8,[(3,2,3)]),(8,[(1,0,2)]),(2,[(2,0,4)]),(1,[(1,3,4),(0,5,2)]),(0,[(1,1,2),(1,1,4),(0,6,0),(1,3,7)]),(3,[]),(5,[(0,0,1)]),(21,[]),(2,[(0,2,3),(0,0,1)]),(0,[(2,0,4)]),(4,[(0,3,4),(1,2,3)]),(4,[(1,2,3)]),(2,[(0,2,3),(1,0,2)]),(2,[(0,0,1),(3,5,2)]),(2,[(1,0,2)]),(1,[(0,2,4)]),(1,[(3,3,4)]),(2,[(3,0,4)]),(6,[]),(2,[(0,0,1),(1,0,2)]),(2,[(0,2,3),(0,0,1),(1,0,2)]),(2,[(0,0,1),(3,5,3)]),(0,[(1,1,2)]),(2,[(0,0,4)]),(0,[(1,1,4),(0,5,0),(1,3,6)]),(0,[(1,1,4),(0,5,0)]),(3,[(0,0,1)]),(0,[(1,1,2),(1,5,4),(0,6,0)]),(0,[(1,1,4),(1,1,2)]),(1,[(2,2,3)]),(2,[(2,0,2)]),(2,[(0,2,3),(1,2,4)]),(2,[(1,2,4)]),(1,[(2,3,4)]),(0,[(2,3,4),(1,5,2)]),(1,[(0,2,3)]),(3,[(2,0,4)]),(2,[(0,2,3),(0,0,1),(1,5,6)]),(3,[(3,3,4)]),(0,[(1,1,4)]),(2,[(0,0,1),(1,5,2)]),(0,[(0,0,4),(1,5,3)]),(0,[(1,1,2),(2,5,4)]),(2,[(0,2,3),(0,0,4)]),(0,[(1,2,4)]),(0,[(2,3,4)]),(2,[(1,0,2),(0,5,1)]),(0,[(3,1,4)]),(14,[]),(3,[(1,0,4)]),(0,[(3,2,4)]),(0,[(1,1,4),(1,1,2),(0,6,4)]),(2,[(0,2,3),(2,0,4)]),(0,[]),(1,[(0,3,4),(1,3,4)]),(0,[(1,1,2),(1,5,4)]),(0,[(1,1,2),(1,1,4),(0,6,0),(2,3,7)]),(1,[(0,3,4)]),(2,[(2,0,4),(0,0,1)]),(2,[(1,2,4),(0,5,1)]),(7,[(0,0,1)]),(0,[(0,0,4),(3,5,3)]),(0,[(1,1,2),(0,5,0)]),(0,[(1,1,2),(0,0,4),(1,6,3)]),(0,[(1,1,2),(3,5,4)]),(2,[(1,0,4),(0,5,1)]),(0,[(0,3,4)]),(2,[(0,0,1),(1,0,4)]),(0,[(3,1,2)]),(0,[(0,0,4),(1,1,2)]),(0,[(1,1,4),(0,5,0),(2,3,6)]),(2,[(2,0,4),(0,2,3),(0,0,1)]),(0,[(0,0,4),(1,1,4),(1,1,2)]),(0,[(3,1,3),(1,1,2),(0,6,4)]),(0,[(3,1,3),(1,1,2)]),(0,[(1,3,4)]),(0,[(3,1,3)]),(10,[]),(0,[(2,0,4),(0,0,4)]),(0,[(0,0,4),(1,2,4)]),(0,[(3,2,4),(1,1,2)]),(0,[(1,1,2),(1,2,4)]),(0,[(0,0,4),(1,1,4)]),(2,[(3,2,4)]),(20,[]),(0,[(3,3,4)]),(0,[(0,0,3),(0,0,4)]),(2,[(1,0,2),(0,0,1),(0,2,3),(1,7,6)]),(0,[(2,0,2)]),(0,[(1,1,2),(2,0,4),(3,6,5)]),(0,[(0,0,4),(1,1,2),(0,6,0)]),(0,[(1,1,2),(0,0,4),(3,6,5)]),(0,[(1,1,2),(2,5,4),(3,6,0)]),(0,[(0,0,4),(1,1,2),(1,6,4)]),(0,[(1,1,2),(0,5,4),(3,6,0)]),(0,[(2,0,4),(1,1,2),(3,6,4)]),(0,[(1,1,2),(3,5,4),(3,6,0)]),(3,[(2,1,4)]),(2,[(2,0,2),(0,0,1)]),(0,[(0,0,4),(1,5,2)]),(0,[(1,2,4),(0,5,0)]),(0,[(3,1,2),(0,0,4)]),(0,[(1,1,2),(3,5,0)]),(0,[(2,0,4),(1,1,2)]),(0,[(1,1,2),(0,0,4),(1,6,1)]),(0,[(2,0,1),(1,1,2)]),(0,[(0,0,4),(1,5,1)]),(0,[(0,0,3)]),(2,[(0,2,3),(1,0,2),(2,6,4)]),(0,[(1,3,4),(0,5,0)]),(0,[(1,1,2),(3,1,3),(1,6,4)]),(0,[(3,1,3),(1,5,4)]),(9,[]),(0,[(1,1,2),(3,5,0),(3,6,4)]),(0,[(1,1,2),(0,5,0),(2,4,6)]),(0,[(1,1,2),(2,5,4),(0,5,0)]),(0,[(1,1,2),(3,5,0),(2,5,4)]),(0,[(1,1,2),(0,5,0),(1,5,4)]),(0,[(0,0,4),(1,1,2),(0,6,0),(1,6,4)]),(0,[(1,1,2),(0,5,4),(0,6,0)]),(0,[(1,1,2),(0,5,4),(1,1,6)]),(0,[(0,0,4),(1,1,2),(3,6,4)]),(0,[(0,0,4),(1,5,3),(1,1,4)]),(0,[(2,0,1),(1,1,2),(2,6,4)]),(0,[(1,1,4),(1,1,2),(0,6,0)]),(0,[(0,0,4),(1,1,4),(1,1,2),(0,7,0)]),(0,[(0,0,4),(1,5,3),(1,1,4),(1,1,2)]),(0,[(1,1,4),(1,1,2),(0,6,4),(3,7,0)]),(16,[]),(3,[(2,1,4),(1,0,4)]),(0,[(3,2,4),(0,0,4)]),(0,[(3,2,4),(1,2,4)]),(0,[(1,2,4),(2,5,1)]),(0,[(2,0,1)]),(0,[(1,1,2),(3,2,4),(1,6,1)]),(0,[(1,1,2),(1,2,4),(2,6,1)]),(0,[(2,0,1),(1,1,2),(0,6,0)]),(0,[(1,1,2),(2,5,3),(0,5,4)]),(0,[(1,1,2),(1,5,3)]),(0,[(3,1,4),(0,0,4)]),(0,[(3,2,4),(1,5,1)]),(0,[(3,1,4),(1,5,2)]),(0,[(1,1,4),(2,5,2)]),(0,[(1,1,4),(1,1,2),(2,6,4)]),(0,[(3,1,4),(1,1,4)]),(0,[(3,2,3)]),(0,[(1,1,2),(0,5,4),(1,5,3)]),(0,[(1,1,2),(2,5,3)]),(0,[(3,3,4),(1,1,2)]),(0,[(1,2,3)]),(0,[(1,3,4),(1,1,2)]),(0,[(3,1,3),(1,1,2),(2,6,4)]),(2,[(2,0,2),(1,5,4)]),(2,[(1,0,2),(2,5,4)]),(0,[(1,1,3)]),(0,[(2,0,2),(2,5,4)]),(0,[(2,0,2),(3,5,3)]),(0,[(2,0,4),(2,5,1)]),(0,[(3,2,4),(1,5,1),(0,6,0)]),(0,[(2,0,2),(1,2,4)]),(0,[(0,0,4),(1,2,4),(2,6,1)]),(0,[(2,0,2),(1,1,2)]),(0,[(3,2,4),(2,0,4),(1,1,2)]),(0,[(3,2,4),(0,0,4),(1,1,2)]),(0,[(1,1,2),(3,2,4),(3,6,0)]),(0,[(1,1,2),(1,2,4),(0,6,0)]),(0,[(1,2,4),(1,1,2),(0,6,0)]),(0,[(0,0,4),(1,2,4),(1,1,2),(0,7,0)]),(0,[(0,0,4),(1,1,2),(1,2,4)]),(0,[(2,0,4),(2,5,1),(1,1,2)]),(0,[(0,0,4),(1,1,2),(3,2,4),(1,7,1)]),(0,[(1,1,2),(3,2,4),(1,6,1),(0,7,0)]),(0,[(0,0,4),(1,1,2),(1,2,4),(2,7,1)]),(0,[(2,0,1),(1,1,2),(2,6,4),(0,6,0)]),(0,[(2,0,1),(1,1,2),(0,6,4)]),(0,[(1,1,2),(2,5,3),(3,6,4)]),(0,[(1,1,2),(1,5,3),(0,4,6)]),(0,[(0,0,4),(3,1,4),(1,6,2)]),(0,[(2,0,2),(1,1,2),(2,6,4)]),(0,[(0,0,4),(1,1,4),(2,6,2)]),(0,[(0,0,4),(3,2,4),(1,6,1)]),(0,[(1,1,2),(1,1,4),(0,6,0),(0,5,0)]),(0,[(1,1,2),(1,1,4),(0,6,0),(3,7,5)]),(0,[(1,1,2),(1,1,4),(0,6,0),(0,7,5)]),(0,[(1,1,4),(1,1,2),(2,0,4),(3,7,6)]),(0,[(1,1,4),(1,1,2),(0,0,4),(3,7,6)]),(0,[(1,1,4),(1,1,2),(2,6,4),(0,6,0)]),(0,[(1,1,4),(1,1,2),(2,6,4),(3,7,0)]),(2,[(3,0,4),(3,5,1)]),(0,[(1,1,4),(1,1,2),(0,6,4),(0,5,0)]),(0,[(1,1,4),(1,1,2),(0,6,4),(0,7,0)]),(0,[(1,1,4),(1,1,2),(0,6,4),(3,7,5)]),(2,[(0,0,1),(2,0,2),(1,6,4)]),(2,[(0,0,1),(1,0,2),(2,6,4)]),(0,[(1,1,2),(1,3,4),(2,6,1)]),(0,[(1,3,4),(2,5,1)]),(0,[(0,3,4),(1,3,4)]),(0,[(2,0,4),(1,5,2)]),(0,[(3,2,4),(2,0,4)]),(0,[(3,2,4),(0,5,0)]),(0,[(3,2,4),(3,5,0)]),(0,[(2,0,4),(1,2,4)]),(0,[(2,0,4),(3,1,2)]),(0,[(1,1,2),(3,5,4),(2,5,3)]),(0,[(1,1,2),(1,5,3),(0,6,0)]),(0,[(2,0,4),(3,1,4)]),(0,[(0,0,4),(2,5,1)]),(0,[(3,1,4),(3,5,0)]),(0,[(2,0,4),(1,5,1)]),(0,[(1,1,4),(2,5,0)]),(0,[(2,0,4),(1,1,4)]),(0,[(2,0,1),(1,1,4)]),(0,[(1,1,4),(1,1,2),(2,5,0)]),(0,[(2,0,4),(1,1,4),(1,1,2)]),(0,[(1,1,2),(2,5,3),(1,1,4),(0,7,0)]),(0,[(1,1,4),(1,1,2),(2,6,3),(0,6,4)]),(0,[(1,1,4),(1,1,2),(2,6,3)]),(0,[(1,1,4),(2,5,3),(0,5,0)]),(0,[(1,1,2),(1,1,4),(2,6,3),(0,6,0)]),(0,[(1,1,4),(1,1,2),(2,5,3)]),(0,[(1,1,4),(2,5,3)]),(0,[(2,2,3),(1,1,2),(0,6,4)]),(2,[(0,2,3),(0,0,1),(1,0,2),(2,7,4)]),(0,[(3,3,4),(1,1,4),(0,6,0)]),(0,[(3,3,4),(1,1,2),(1,1,4),(0,7,0)]),(0,[(3,3,4),(1,1,4),(1,1,2)]),(0,[(3,3,4),(1,1,4)]),(0,[(2,0,3)]),(0,[(3,2,4),(1,2,3)]),(0,[(1,2,3),(1,1,2),(0,6,4)]),(0,[(1,2,3),(1,1,2)]),(0,[(2,3,4),(3,3,4)]),(0,[(1,1,2),(1,3,4),(0,6,0)]),(0,[(0,1,3),(1,1,2),(0,6,4)]),(0,[(2,2,3),(1,5,1),(1,1,2),(0,7,4)]),(0,[(1,1,2),(3,1,3),(0,5,4),(1,6,7)]),(0,[(3,1,3),(1,1,2),(2,6,3)]),(0,[(3,1,3),(3,5,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,6,8,9,10,11,12,14,16,17,18,19,20,22,24,25,26,27,28,30,33,34,35,38,39,40,41,44,45,48,49,50,51,52,54,55],[0,4,5,7,13,15,21,23,29,31,32,36,37,42,43,46,47,53,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,64,256,512,1024,2048,4096,16384,65536,131072,262144,524288,1048576,4194304,16777216,33554432,67108864,134217728,268435456,1073741824,8589934592,17179869184,34359738368,274877906944,549755813888,1099511627776,2199023255552,17592186044416,35184372088832,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,18014398509481984,36028797018963968]
def stop_QM : List Nat := [1,16,32,128,8192,32768,2097152,8388608,536870912,2147483648,4294967296,68719476736,137438953472,4398046511104,8796093022208,70368744177664,140737488355328,9007199254740992,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 268 268 67108863 38 26 67108864 (ofL [4503599694479361,17592186306560,68719477760,18014398777917444,70368745226240,274877911040,72057595111669776,281474980904960,1099511644160,288230380446679104,1125899923619840,4398046576640,17179869440,4503599694479361,17592186306560,68719477760,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,268435455]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,3,4,6,5,7,8,9,10,13,16,17,14,12],[18,19,37,15,30,36,21,114,31,78,11,32,24,40,27,46],[26,41,20,33,29,42,45,276,25,43,44,28,38,49,79,34],[50,23,47,54,274,277,310,35,53,283,287,323,56,60,63,66],[68,273,332,51,61,279,281,288,290,312,314,321,341,57,59,158],[269,278,289,292,293,298,300,302,313,322,324,331,339,377,62,268],[270,280,286,296,305,306,320,409,438,449,502,536,22,64,271,275],[285,297,303,308,325,327,333,338,343,365,371,413,425,427,472,55],[65,71,82,86,272,282,291,295,299,311,318,319,328,330,334,336],[340,342,358,366,423,443,465,467,494,495,500,528,544,39,72,73],[87,284,301,304,317,335,347,350,360,372,382,391,397,402,410,416],[434,447,451,464,468,476,498,503,519,521,523,526,533,539,558,561],[75,91,95,294,307,309,315,316,326,329,337,344,346,353,355,356],[385,390,398,399,403,412,414,419,422,424,428,431,435,441,442,444],[445,446,448,450,454,460,466,471,480,485,492,493,499,501,504,505],[508,522,530,535,538,541,547,571,587,593,67,70,107,345,351,352],[354,357,361,374,378,379,384,387,395,406,418]]
def stop_d_3 : List (List Nat) := [[Qb,Ja,JD,Jg],[Vc,Ja,JD,Jg],[Kt,Jh,Jj,Jn],[Ja,Ji,X4,Kd],[Ja,Ji,X4,Kg],[Ja,Ji,JD,Ka],[Ja,Ji,JD,Kg],[Kq,Ji,JD,Jg],[XN,J4,Ji,Jg],[J4,Ji,JD,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [21551]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 10 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[JY,Ja,Ji,JD,Jg],[JB,Kt,Jh,Jd,Jc],[Ks,J7,Jh,Jd,Jc],[QD,Jh,Jd,Jk,Jg],[JG,Ja,Ji,JD,Jg],[JK,Ja,J4,Ji,Jg],[JK,Ja,Ju,Ji,Jg],[JK,Ja,Ji,Jj,Kg],[JK,Ja,Ji,JM,Jg],[JK,Ja,Ji,JT,Jg],[JK,Ja,Ji,Jf,Kg],[JK,Ja,Ji,Kd,Jg],[JK,Ja,Ji,Kd,Kg],[JK,Ja,Ji,Jq,Jg],[JK,Ja,Ji,Jg,Kg],[JK,Ja,Ji,Jg,Jv],[JK,Ja,Ji,Kg],[JK,J4,Ji,Jj,Jg],[JK,J4,Ji,Jf,Jg],[JK,J4,Ji,Jg],[J6,Ja,Ji,JD,Jg],[Jt,Ja,Ji,JD,Jg],[Jt,Ja,Jj,JD,Jg],[Jt,Ja,JD,Jf,Jg],[Jt,Ja,JD,Jg],[Qb,Jh,Ja,Ji,Jg],[Qb,Jd,Ja,JD,Jf],[Vc,Jh,Ja,Ji,Jg],[Jy,Ja,Ji,JD,Jg],[QG,Jh,Jp,Jv,Jc],[J7,Jz,Jh,Ja,Jn],[J7,Jh,Jj,Jn,Jc],[Kt,Jh,Jd,Ja,Jn],[Kt,Jh,Jj,Jg,Jc],[Kt,Jb,Je,Jj,Jn],[Qe,Jh,Jp,Jj,Jc],[J2,Jh,Jj,Jq,Jc],[J2,Jh,Jj,Jv,Jc],[Jl,Jh,Jk,Jn,Js],[JQ,Jh,Jk,Jn,Jg],[Xa,Jh,Ja,Ji,Jg],[0xa020b322a020b322,Jh,Ja,Jg,Jc],[Jh,Ky,Jj,Jv,Jc],[Jh,Vr,JA,Jg,Jc],[Jh,Jk,JA,Jn,Jg],[Jh,Jk,Jj,Jq,Jn],[Jh,Jk,Jj,Jn,Jv],[Jh,Ja,XQ,Jg,Jc],[Jh,Ja,JA,Jg,Vx],[Jh,Ja,KT,Ji,Jv],[Jh,Ja,Ji,X1,Jg],[Jh,Ja,Ji,Q6,Jg],[Jh,Ja,Ji,Q7,Jg],[Jh,Ja,Ji,Jn,Jv],[Jh,Ja,Ji,Ka],[Jh,Ja,Ji,Kg],[Jh,Kq,Ji,Jg],[K1,Ja,Ji,JM,Jg],[Jb,Ja,Ji,X2,Jg],[Jb,Ja,Ji,0xffcfeece0f0f0e0e,Jg],[Jb,Ja,Ji,0xffecececa0a0a0a0,Jg],[Jb,Ja,Ji,JD,Jg],[Jd,Ja,Ji,0xffdf00025f5f0a0a,Kd],[Jd,Ja,Ji,JD,K8],[Jd,Ja,Ji,JD,Kd],[Jd,Ja,Ji,JD,JN],[Jd,XN,J4,Ji,Jf],[Jd,J4,Ji,JD,Jf],[K2,Ja,Ji,JD,Jf],[K3,Ja,Ji,JD,Jf],[Jk,JA,JU,Jg,Jc],[Ja,Kz,JU,Jg,Jc],[Ja,JA,JU,Jg,Jc],[Ja,Ju,Ji,JD,Jg],[Ja,Ji,JD,JT,Jg],[Ja,Ji,JD,Jq,Jg],[Ja,Ji,JD,Jg,Jv]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 10) (nx := stop_x_3) (decHints stop_P 48 [0xf9d0533f0443f61f,0x0f570df5adcc0594,0x1f0442f42f0409d6,0x060f501e52f60f55,0x0f9d60f05043f19d,0x51f42f9d60fadcc6]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 77 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[Qs,Jl,Je,Ja,Jg,JR],[Qs,Jh,Jd,Ja,Jf,JR],[Qs,Jh,Jd,Ja,Jg,JR],[JY,Jh,Ja,Ji,Jg],[JB,Jy,Jh,Ja,KJ,Jc],[JB,Kt,Jb,Jd,Je,Jc],[JB,Jo,Jl,Jh,Jg,Jc],[JB,Jl,Ko,Jh,Ja,Jc],[JB,Jl,Jh,Jk,Jg,Jc],[JB,Jh,Jd,Jk,Jv,Jc],[JB,Jh,Ja,JA,Jg,Jc],[Ks,J7,Jb,Jd,Je,Jc],[Ks,Jl,Jh,Ja,Jg,Jc],[Ks,Jh,Jd,Ja,Jv,Jc],[KM,Jo,Jh,Jd,Jg,Jc],[KM,Jh,Jd,Jk,Jg,Jc],[KM,Jh,Ja,JA,Jg,Jc],[QD,Jh,Jd,Ja,Jg,Jc],[QD,Jb,Jd,Je,Jk,Jg],[JO,Jx,Jl,Jh,Ja,Jc],[JO,J7,Jh,Jd,Ja,Jc],[JO,Jh,Ja,JA,Jg,Jc],[JG,Jh,Ja,Ji,Jg],[JG,Jd,Ja,Ji,JD,Jf],[J5,Jh,Jd,Jk,Jq,Jc],[JK,Jt,Ja,Ji,Jj,Jg],[JK,Jt,Ja,Ji,Jf,Jg],[JK,Jt,Ja,Ji,Jg],[JK,Jb,Ja,Ji,Jj,Jg],[JK,Jb,Ja,Ji,Jf,Jg],[JK,Jb,Ja,Ji,Jg],[JK,Jd,Ja,J4,Ji,Jf],[JK,Jd,Ja,Ju,Ji,Jf],[JK,Jd,Ja,Ji,Jj,Kd],[JK,Jd,Ja,Ji,JM,Jf],[JK,Jd,Ja,Ji,JT,Jf],[JK,Jd,Ja,Ji,Jf,Kd],[JK,Jd,Ja,Ji,Jf,Jq],[JK,Jd,Ja,Ji,Kd],[JK,Jd,J4,Ji,Jj,Jf],[JK,Jd,J4,Ji,Jf],[JK,K3,Ja,Ji,Jj,Jf],[JK,K3,Ja,Ji,Jf],[J6,Jh,Jp,Ja,Jg,Jc],[J6,Jh,Ja,Ji,Jg],[J6,Jd,Ja,Ji,JD,Jf],[Jt,JJ,Ja,Ji,Jg],[Jt,Qa,Je,Ja,Jj,Jg],[Jt,Jh,Ja,Ji,Jj,Jg],[Jt,Jh,Ja,Ji,Jf,Jg],[Jt,Jh,Ja,Ji,Jg],[Jt,Jd,Ja,Ji,JD,Jf],[Jt,Jd,Ja,Jj,JD,Jf],[Jt,Jd,Ja,JD,Jf],[Jt,Je,XL,Ji,Jg],[Jt,Je,Ja,J4,Ji,Jg],[Jt,Je,Ja,Ju,Ji,Jg],[Jt,Je,Ja,KT,Jg],[Jt,Je,Ja,Ji,Jj,Q4],[Jt,Je,Ja,Ji,Jj,Qq],[Jt,Je,Ja,Ji,Jj,Kg],[Jt,Je,Ja,Ji,Q4],[Jt,Je,Ja,Ji,Qq],[Jt,Je,Ja,Ji,JM,Jg],[Jt,Je,Ja,Ji,JT,Jg],[Jt,Je,Ja,Ji,Jf,Kg],[Jt,Je,Ja,Ji,Kd,Jg],[Jt,Je,Ja,Ji,Kd,Kg],[Jt,Je,Ja,Ji,Jq,Jg],[Jt,Je,Ja,Ji,Jg,Kg],[Jt,Je,Ja,Ji,Jg,Jv],[Jt,Je,Ja,Ji,Jg,Js],[Jt,Je,Ja,Ji,Kg],[Jt,Je,Ja,JM,Jg],[Jt,Je,Ja,Jn,Jg],[Jt,Je,Ja,Jg,Js,Jc],[Jt,Je,J4,Ji,Jj,Jg],[Jt,Je,J4,Ji,Jf,Jg],[Jt,Je,J4,Ji,Jg],[VG,Jh,Jp,Ja,Jg,Jc],[0x00222222aaaaaaaa,Je,Ja,Ji,Jg],[JJ,Qa,Jb,Ja,Jj,Jg],[JJ,Jb,Ja,Ju,Ji,Jg],[JJ,Jb,Ja,KT,Jg],[JJ,Jb,Ja,Ji,JM,Jg],[JJ,Jb,Ja,Ji,JT,Jg],[JJ,Jb,Ja,Ji,X7,Jg],[JJ,Jb,Ja,Ji,Jq,Jg],[JJ,Jb,Ja,Ji,Jg,0xffffccfcfffffcfc],[JJ,Jb,Ja,Ji,Jg,Jv],[JJ,Jb,Ja,Ji,Jg,Js],[JJ,Jb,Ja,Jn,Jg],[JJ,Jb,Ja,Jg,Js,Jc],[JJ,Ja,Ji,JM,Jg],[JJ,Ja,JM,Jg,Jc],[0x00303030f0f0f0f0,Jb,Ja,Ji,Jg],[Qa,Jh,Jb,Ja,Ji,Jg],[VH,Jb,Je,Ja,Ji,Jg],[Qb,Jh,Jd,Ja,Ji,Jf],[Qb,Jb,Je,Ja,Ji,Jg],[Vc,Jb,Je,Ja,Ji,Jg],[0x0088338800883388,Jb,Je,Ja,KA,Jc],[Jy,Jh,Jp,Ja,KJ,Jc],[Jy,Jh,Jp,Jj,Jg,Jc],[Jy,Jh,Ja,Ji,Jg],[Jy,Jd,Ja,Ji,JD,Jf],[JE,Je,Ja,0xffddcccc00000000,Qq],[JE,Je,Ja,Qq,0xffddffccffddffcc,Jc],[QF,Jh,Jp,Jj,Jg,Jc],[VK,Jh,Jd,Ja,Jg,Jc],[QG,Jh,Jb,Jp,Jg,Jc],[QG,Jb,Je,Jp,Jv,Jc],[JL,Ke,Ja,JH,Jg,Jc],[Jx,Jl,Jh,Ja,Jn,Jc],[Jx,Jz,Jh,Jb,Ja,Jn],[Jx,Jh,Jb,Jj,Jn,Jc],[KG,Jl,Jh,Ja,Jg,Jc],[KG,Jh,Jb,Jj,Jg,Jc],[Qt,JS,Jb,Je,Jg,Jc],[Qt,Jb,Jd,Je,Jn,Js],[J7,Kv,Jh,Ja,Jg,Jc],[J7,Jz,Jh,Ja,Jg,Jc],[J7,Jz,Jb,Je,Ja,Jn],[J7,Jh,Jd,Ja,Jn,Jc],[J7,Jh,Jj,Jg,Jc],[J7,Jb,Je,Jj,Jn,Jc],[Kt,Jh,Jd,Ja,Jg,Jc],[Kt,Jb,Jd,Je,Ja,Jn],[Kt,Jb,Je,Jj,Jg,Jc],[Jo,JQ,Jh,Jg,Jc],[Jo,Jh,JA,Jg,Jc],[Qe,Jh,Jd,Jp,Ja,Jc],[Qe,Jh,Jd,Ja,Jg,Jc],[Qe,Jb,Je,Jp,Jj,Jc],[Qf,Jb,Je,Jj,Jc],[J2,Jl,Jh,Ja,Jg,Jc],[J2,Jh,Jb,Jj,Jf,Jc],[J2,Jh,Jb,Jj,Jg,Jc],[J2,Jh,Jd,Ja,Jq,Jc],[J2,Jh,Jd,Ja,Jv,Jc],[J2,Jb,Je,Jj,Jq,Jc],[J2,Jb,Je,Jj,Jv,Jc],[Kv,Jh,Jp,Ja,Jv,Jc],[QI,Jb,Jk,Ja,Jg],[Jl,VS,Jh,Ja,Jg,Jc],[Jl,Ko,Jh,Jp,Ja,Jc],[Jl,Xc,Jh,Ja,Jg,Jc],[Jl,Jh,Xg,Ja,Jg,Jc],[Jl,Jh,Ky,Ja,Jg,Jc],[Jl,Jh,Jp,Ja,QA,Jc],[Jl,Jh,Kp,Ja,Jg,Jc],[Jl,Jh,KI,Ja,Jg,Jc],[Jl,Jh,Vr,Ja,Jg,Jc],[Jl,Jh,Jk,Ja,Jn,Jg],[Jl,Jh,Jk,Jg,Js,Jc],[Jl,Jh,Ja,KR,Jg,Jc],[Jl,Jh,Ja,Q1,Jg,Jc],[Jl,Jh,Ja,XW,Jg,Jc],[Jl,Jh,Ja,Qo,Jg],[Jl,Jh,Ja,Jn,Js,Jc],[Jl,Jh,Ja,Jg,Kr,Jc],[Jl,Jh,Ja,Jg,Vx],[Jl,Jh,Ja,Jg,JR],[Jl,Jh,Ja,Jg,JR,Jc],[Jl,Jb,Je,Jk,Jn,Js],[Jl,Jk,Ja,JU,Jg,Jc],[Jl,Ja,JU,Jg,Jc],[QJ,Jh,Ja,Jg,Jc],[VU,Jh,Jp,Ja,Jg,Jc],[Ke,Jh,Jk,Ja,Jg,Jc],[Ke,Jh,Jk,Jj,Jf,Jc],[Ke,KQ,Jk,Ja,Jg,Jc],[Ke,KQ,Jk,Jj,Jf,Jc],[JQ,Jh,Jp,Ja,Jg,Jc],[JQ,Jh,Jk,Ja,Jg,Jc],[JQ,Jh,Jk,JV,Jf,Jc],[JQ,Jh,Jk,Jj,Jf,Jc],[JQ,Jh,Jk,Jg,Jc],[JQ,Jh,Ja,Jn,Jg,Jc],[JQ,Jb,Je,Jk,Jn,Jg],[KN,Jh,Jp,Ja,Jg,Jc],[JS,Jh,Jb,Jk,Jg,Jc],[Jz,Jh,Jp,Ja,Jv,Jc],[Jz,Jh,Ja,Jn,Jv],[Jz,Jb,Je,Ja,K6,Jn],[V1,Jb,Ja,Ji,Jg],[Kf,Jh,Jb,Ja,Ji,Jg],[Kf,Jh,Ja,JA,Jg,Jc],[V8,Jh,Ja,JA,Jg,Jc],[V9,Jh,Jb,Ja,Ji,Jg],[QO,Jh,Jb,Ja,Ji,Jg],[Xa,Jh,Jd,Ja,Ji,Jf],[Ko,Jh,Jb,Jp,Jj,Jc],[Ko,Jh,Jb,Ja,Ji,Jg],[Ko,Jh,Ja,JA,Jg,Jc],[0xa080b380a080b380,Jh,Jb,Ja,Jg,Jc],[Jh,Jb,Jd,Jk,Jn,Jr],[Jh,Jb,Jd,Jk,Jn,Js],[Jh,Jb,Qi,Ja,Jg,Jc],[Jh,Jb,JX,Jk,Jg,Jc],[Jh,Jb,Ky,Jj,Jg,Jc],[Jh,Jb,Jp,Ja,Ji,Jg],[Jh,Jb,KI,Jj,Jg,Jc],[Jh,Jb,Jk,Jj,Jf,Jn],[Jh,Jb,Jk,Jj,Jn,Jg],[Jh,Jb,Ja,0xff20ec20ff20ec20,Jg,Jc],[Jh,Jb,Ja,KT,Ji,Jg],[Jh,Jb,Ja,Ji,JD,Jg],[Jh,Jb,Ja,Ji,Jn,Jg],[Jh,Jb,KR,Jj,Jg,Jc],[Jh,Jd,Qi,Ja,Jq,Jc],[Jh,Jd,JX,Jk,Jq,Jc],[Jh,Jd,Ky,Ja,Jv,Jc],[Jh,Jd,Jp,Ja,Ka,Jc],[Jh,Jd,Kp,Ja,Jv,Jc],[Jh,Jd,Jk,Ja,Jq,Jn],[Jh,Jd,Jk,Ja,Jn,Jv],[Jh,Jd,Jk,Ju,Jn,Jg],[Jh,Jd,Ja,Qo,JN],[Jh,Jd,Ja,Ji,Q6,Jf],[Jh,Jd,Ja,Ji,Q7,Jf],[Jh,Jd,Ja,Ji,K8],[Jh,Jd,Ja,Ji,Kd],[Jh,Jd,Ja,Ji,JN],[Jh,Jd,Ja,Jq,Kr,Jc],[Jh,Jd,Ja,Kr,Jv,Jc],[Jh,K2,Ja,Ji,Jf],[Jh,K3,Ja,Ji,Jf],[Jh,Xz,Ja,Jg,Jc],[Jh,Jp,Ja,Q2,Jg,Jc],[Jh,Jp,Ja,JA,Jg,Jc],[Jh,Jp,Jj,Jq,Jc],[Jh,Jp,Jj,Jv,Jc],[Jh,Jk,Ja,Kz,Jg,Jc],[Jh,Jk,Ja,JA,Jg,Jc],[Jh,Jk,JA,Jg,Jc],[Jh,Jk,JH,Jj,Jg,Jc],[Jh,Jk,Ju,JV,Jg,Jc],[Jh,Jk,Ju,Jj,Jg,Jc],[Jh,Jk,Jj,JT,Jg,Jc],[Jh,Jk,Jj,Jq,Jg,Jc],[Jh,Jk,Jj,Jg,Jv,Jc],[Jh,Ja,Q1,JA,Jg,Jc],[Jh,Ja,Q2,Jg,Jc],[Jh,Ja,Kz,Jg,Jc],[Jh,Ja,JA,Jn,Jg,Jc],[Jh,Ja,JA,Jg,QA,Jc],[Jh,Ja,Q3,Jg,Jc],[Jh,Ja,Ju,Ji,Jg],[Jh,Ja,Ju,Ji,Jg,Jc],[Jh,Ja,Ji,JM,Jg],[Jh,Ja,Ji,JM,Jg,Jc],[Jh,Ja,Ji,JT,Jg],[Jh,Ja,Ji,JT,Jg,Jc],[Jh,Ja,Ji,Jq,Jg],[Jh,Ja,Ji,Jq,Jg,Jc],[Jh,Ja,Ji,Jg,Jv],[Jh,Ja,Ji,Jg,Jv,Jc],[Jh,Ja,Jj,Jq,Jn,Jc],[Jh,Ja,Jj,Jn,Jv,Jc],[Jh,Ja,Jj,Ka,Jc],[Jh,Ja,KJ,Ka,Jc],[Jh,Kq,Jj,Jg,Jc],[KZ,Jb,Ja,Ji,Jg],[QQ,Jb,Ja,Ji,Jg],[QR,Jb,Ja,Ji,Jg],[Xf,Jb,Ja,Ji,Jg],[KO,Jb,Ja,Ji,Jg],[K1,Jb,Ja,Ji,Jj,Jg],[K1,Jb,Ja,Ji,Jf,Jg],[K1,Jb,Ja,Ji,Jg],[K1,Jd,Ja,Ji,JM,Jf],[Xk,Je,Ja,Ji,Jg],[0xaaaa88aaaaaaaaaa,Je,Ja,Ji,Jg],[Jb,Jd,Je,Kp,K6,Jc],[Jb,Jd,Ja,Ji,X2,Jf],[Jb,Jd,Ja,Ji,JD,Jf],[Jb,Kw,Ja,Ji,Jg],[Jb,Ql,Ja,Ji,Jg],[Jb,QX,Ja,Ji,Jg],[Jb,XD,Ja,Ji,Jg],[Jb,Kx,Ja,Ji,Jg],[Jb,0xf0f0c0f0f0f0f0f0,Ja,Ji,Jg],[Jb,QY,Ja,Ji,Jg],[Jb,Je,Ky,Jj,Jv,Jc],[Jb,Je,Jp,Ji,Js],[Jb,Je,Kp,Ji,Jg],[Jb,Je,QZ,Ji,Jg],[Jb,Je,Jk,JA,Jn,Jg],[Jb,Je,Jk,Jj,Jq,Jn],[Jb,Je,Jk,Jj,Jn,Jv],[Jb,Je,Ja,0xff22cc00ff22ff22,Jg,Jc],[Jb,Je,Ja,XQ,Jg,Jc],[Jb,Je,Ja,KA,Ji],[Jb,Je,Ja,KT,Ji,Jv],[Jb,Je,Ja,KT,Yc],[Jb,Je,Ja,XZ,Jg],[Jb,Je,Ja,Ji,Jj,Q4],[Jb,Je,Ja,Ji,X1,Jg],[Jb,Je,Ja,Ji,Q4],[Jb,Je,Ja,Ji,Q6,Jg],[Jb,Je,Ja,Ji,Q7,Jg],[Jb,Je,Ja,Ji,Jn,Jv],[Jb,Je,Ja,Ji,Ka],[Jb,Je,Ja,Ji,Kg],[Jb,Je,Kq,Ji,Jg],[Jb,Jk,JU,Jj,Jg,Jc],[Jb,Ja,JU,JV,Jg,Jc],[Jb,Ja,JU,Jj,Jg,Jc],[Jb,Ja,Ji,Jj,JD,Jg],[Jb,Ja,Ji,JD,Jf,Jg],[Jb,Ja,Ji,JD,Jg],[Jb,Ja,Ji,JD,Jg,Jc],[Jb,Ja,Jj,JD,Jg,Jc],[0xaaaabbaaaaaaaaaa,Je,Ja,Ji,Jg],[Xl,Je,Ja,Ji,Jg],[Jd,Jk,JA,JU,Jf,Jc],[Jd,Ja,Kz,JU,Jf,Jc],[Jd,Ja,JA,JU,Jf,Jc],[Jd,Ja,JU,JN,Jc],[Jd,Ja,JU,KC,Jc],[Jd,Ja,Ju,Ji,JD,Jf],[Jd,Ja,Ji,JD,JT,Jf],[Jd,Ja,Ji,JD,Jf,Jq],[KQ,Jk,JH,Jj,Jg,Jc],[Ql,Ja,Ji,JM,Jg],[Ql,Ja,Ji,JM,Jg,Jc],[Je,Ja,Ji,0xffeeeeeeaaaaaaaa,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 77) (nx := stop_x_4) (decHints stop_P 747 [0xf1f1f401414132cf,0x1f42451fab042ff4,0xf0df252f052fb8f5,0x094f11b033f33f1c,0x43f0ad53fd0f494f,0xf71f61fa0f72fb4f,0x566fa4fccfd60f81,0x5edcc9de8fb0f0ad,0xa0fadcc043f9d60f,0xf62f25f70fb0f61f,0xfd72fa6f35f53f66,0x1b8f66f61ff8f43f,0x5f0c0fe1f05f15d0,0x030c0f02f2570df4,0x0b4f1a0d0f15d363,0x81f71f000f10105d,0xd0f71f70fa6ff8f5,0x60f53030381fb4f0,0x5351584f039d4b03,0xcc604b10560643f0,0x4b0ad4b04b61db4d,0xb0662f4b06a0f61f,0x54b06a4f4b06b0f4,0x6166f053654b06ed,0xb363514b3054b04b,0x04b043fd72f053f3,0x35a50df09d301045,0x8bad084f93fcc635,0x65a3f0ed5d8fb0f0,0x4d0606cc4d036353,0x3525145040130303,0x091f13a91f88f041,0x48b14152b5c4f13a,0x3f45f82f0e1f1b2f,0x63f100b00b0182fb,0x1fa1f04040b2063f,0xf1d4f452fa1fd4fa,0xfb1fb1f51f476fd4,0x3fabcb42c1f76fc1,0x2f86f92f86f73f17,0x6030801df92f86f9,0xe4f0414040240424,0xa2f240a2fa2f1e0f,0xc3f012fa2f240c8f,0x402010202045255f,0x298f98f098f40245,0x83f0104d01630a1f,0x101bd0a2f2a8fa01,0xf501515ff0f0d1f4,0xbd1401f010104d96,0xf2b1ff0f02d1f510,0x2fb2f05f02033f98,0xb3f00f1070fe1f10,0x8f0e1fa045fe1f10,0x6f2c12c41f000f1f,0xbd73f63f15f0df18,0x40c3f455f012f92f,0xbdd1f2c5d05d0e0f,0xc8fe4fe0f4f0f76f,0x015d9d11f4ef0df5,0x4f483fcc4d045d01,0x5d18f0dfad65f018,0xab0fd3f045d01010,0x44f0dfed09f591f1,0x2c101f515c4f196f,0x001f2f0fd4fbdd1f,0x03f1f0104e1f0101,0x5093f8b03018b306,0xdd8f104b104b193f,0x0a01e8f04040a018,0x31bd02b01302b013,0xfe0f04b131313131,0x096f6b8fc1ff0fd1,0x105f0601f4f03535,0xb1e1f0501f01b2f0,0xf1f02b02b0100f04,0x5fd0ffbf0fbf04b1,0x11f94fd3fb4fc0f6,0xf4d81f71f04d082f,0xc3f3131e8f042f09,0x11f522c02055f12f,0x01cc4d88fd3f65f0,1053441]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 328 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[Kl,Jx,Jb,Je,Jj,Jg],[Kl,Jh,Jb,Ja,Jj,Jg],[Kl,Jb,Je,Jp,Jj,Jf],[Kl,Jb,Je,Jp,Jj,Jg],[Kl,Jb,Je,Ja,Qp,Jg],[Va,JS,Jb,Je,Ja,Jg],[Qs,Jb,Jd,Je,Ja,Jf,JR],[Qs,Jb,Jd,Je,Ja,Jg,JR],[JY,Jx,Jh,Jd,Ja,Jf,Jc],[JY,Jx,Jh,Jd,Ja,Jg,Jc],[JY,Jh,Jd,Jp,Ja,Jf,Jc],[JY,Jh,Jd,Jp,Ja,Jg,Jc],[JY,Jh,Ja,Jj,Jg,Jc],[JY,Jb,Je,Ja,Ji,Jg],[VD,Jb,Je,Ja,Ji,Jg],[JB,Jy,Jh,Jd,Ja,Jg,Jc],[JB,Jy,Jb,Je,Ja,KJ,Jc],[JB,Jx,Jb,Je,Jj,Jc],[JB,Jo,Jl,Jb,Je,Jg,Jc],[JB,Jo,Jh,Jb,Jd,Jf,Jc],[JB,Jo,Jh,Jb,Jd,Jg,Jc],[JB,Jl,Jh,Ja,Jg,Jc],[JB,Jl,Jb,Je,Jk,Jg,Jc],[JB,Ko,Jh,Jb,Jd,Ja,Jc],[JB,Jh,Jb,Jd,Jk,Jg,Jc],[JB,Jh,Jd,Ja,Jq,Jc],[JB,Jh,Jd,Ja,Jv,Jc],[JB,Jb,Jd,Je,Jk,Jv,Jc],[JB,Jb,Jd,Je,Ja,KA,Jc],[JB,Jb,Je,Ja,JA,Jg,Jc],[JB,Jb,Je,Ja,Ji,Jg],[Ks,Jl,Jb,Je,Ja,Jg,Jc],[Ks,J8,Jb,Jd,Je,Ja,Jc],[Ks,Jh,Jb,Jd,Ja,Jg,Jc],[Ks,Jb,Jd,Je,Ja,Jv,Jc],[KM,Jo,Jb,Jd,Je,Jg,Jc],[KM,Jh,Jd,Ja,Jg,Jc],[KM,Jb,Jd,Je,Jk,Jg,Jc],[KM,Jb,Je,Ja,JA,Jg,Jc],[QD,Jb,Jd,Je,Ja,Jg,Jc],[JO,Jx,Jl,Jb,Je,Ja,Jc],[JO,Jx,Jh,Jb,Jd,Ja,Jc],[JO,Jx,Jb,Je,Jj,Jc],[JO,J7,Jb,Jd,Je,Ja,Jc],[JO,Jl,Jh,Ja,Jg,Jc],[JO,Jh,Jd,Ja,Jq,Jc],[JO,Jh,Jd,Ja,Jv,Jc],[JO,Jb,Jd,Je,Ja,K6,Jc],[JO,Jb,Je,Ja,JA,Jg,Jc],[JO,Jb,Je,Ja,Ji,Jg],[JG,Jx,Jh,Jd,Ja,Jg,Jc],[JG,Jh,Jd,Jp,Ja,Jg,Jc],[JG,Jh,Jd,Ja,Ji,Jf],[JG,Jh,Ja,Jj,Jg,Jc],[JG,Jb,Je,Ja,Ji,Jg],[K9,Jh,Jd,Ja,Jq,Jc],[Jw,Jy,Jh,Jd,Ja,Jg,Jc],[Jw,Qd,Jh,Jd,Ja,Jc],[Jw,Jo,Jh,Jb,Jd,Jg,Jc],[Jw,Jo,Jh,Jd,Jq,Jc],[Jw,Jl,Jh,Ja,Jg,Jc],[Jw,KN,Jh,Jd,Ja,Jc],[Jw,Jh,Jb,Jd,Jk,Jg,Jc],[Jw,Jh,Jd,Jk,Jq,Jc],[Jw,Jh,Jd,Ja,JN,Jc],[Jw,Jh,Jd,Ja,Q8,Jc],[Jw,Jb,Jd,Je,Ja,KA,Jc],[Jw,Jb,Je,Ja,Ji,Jg],[VF,Jh,Jd,Ja,Jf,Jc],[Vb,Jb,Je,Ja,Ji,Jg],[J5,Jh,Jb,Jd,Jk,Jf,Jc],[J5,Jh,Jd,Ja,Jq,Jc],[J5,Jb,Jd,Je,Jk,Jq,Jc],[J5,Jb,Je,Ja,Ji,Jg],[JW,Jx,Jh,Jb,Jd,Ja,Jc],[JW,Jb,Je,Ja,Ji,Jg],[JK,Jt,Jd,Ja,Ji,Jj,Jf],[JK,Jt,Jd,Ja,Ji,Jf],[JK,Jb,Jd,Ja,Ji,Jj,Jf],[JK,Jb,Jd,Ja,Ji,Jf],[J6,Jh,Jd,Ja,Ji,Jf],[J6,Jh,Ja,Jj,Jg,Jc],[J6,Jh,Ja,Jg,Jc],[J6,Jb,Je,Jp,Ja,Jg,Jc],[J6,Jb,Je,Ja,Ji,Jg],[Jt,JJ,Jd,Ja,Ji,Jf],[Jt,Jh,Jd,Ja,Ji,Jj,Jf],[Jt,Jh,Jd,Ja,Ji,Jf],[Jt,Jb,Je,Ja,Ji,Jj,Jg],[Jt,Jb,Je,Ja,Ji,Jf,Jg],[Jt,Jb,Je,Ja,Ji,Jg],[Jt,Jd,Je,XL,Ji,Jf],[Jt,Jd,Je,Ja,J4,Ji,Jf],[Jt,Jd,Je,Ja,Ju,Ji,Jf],[Jt,Jd,Je,Ja,Ji,Jj,X3],[Jt,Jd,Je,Ja,Ji,Jj,Kd],[Jt,Jd,Je,Ja,Ji,X3],[Jt,Jd,Je,Ja,Ji,JM,Jf],[Jt,Jd,Je,Ja,Ji,JT,Jf],[Jt,Jd,Je,Ja,Ji,Jf,Kd],[Jt,Jd,Je,Ja,Ji,Jf,Jq],[Jt,Jd,Je,Ja,Ji,Jf,Js],[Jt,Jd,Je,Ja,Ji,Kd],[Jt,Jd,Je,Ja,JM,Jf],[Jt,Jd,Je,Ja,Jf,Js,Jc],[Jt,Jd,Je,J4,Ji,Jj,Jf],[Jt,Jd,Je,J4,Ji,Jf],[Jt,K3,Je,Ja,Ji,Jj,Jf],[Jt,K3,Je,Ja,Ji,Jf],[Jt,Je,Ja,Ji,Jj,Jf,Jg],[Jt,Je,Ja,Ji,Jj,Jg],[Jt,Je,Ja,Ji,Jf,Jg],[Jt,Je,Ja,Ji,Jg],[Jt,Je,Ja,Ji,Jg,Jc],[Jt,Je,Ja,Jj,Jf,Jg,Jc],[Jt,Je,Ja,Jj,Jg,Jc],[Jt,Je,Ja,Jg,Jc],[VG,Jb,Je,Jp,Ja,Jg,Jc],[JJ,Jb,Jd,Ja,Ju,Ji,Jf],[JJ,Jb,Jd,Ja,Ji,JM,Jf],[JJ,Jb,Jd,Ja,Ji,JT,Jf],[JJ,Jb,Jd,Ja,Ji,Jf,X7],[JJ,Jb,Jd,Ja,Ji,Jf,Jq],[JJ,Jb,Jd,Ja,Ji,Jf,Js],[JJ,Jb,Jd,Ja,Jf,Js,Jc],[JJ,Jb,0xccfcccfcfcfcfcfc,Ja,Ji,Jj,Jf],[JJ,Jb,Ja,Ji,Jj,Jf,Jg],[JJ,Jb,Ja,Ji,Jj,Jg],[JJ,Jb,Ja,Ji,Jf,Jg],[JJ,Jb,Ja,Ji,Jg],[JJ,Jb,Ja,Ji,Jg,Jc],[JJ,Jb,Ja,Jj,Jf,Jg,Jc],[JJ,Jb,Ja,Jj,Jg,Jc],[JJ,Jb,Ja,Jg,Jc],[JJ,Jd,Ja,Ji,JM,Jf],[JJ,Jd,Ja,JM,Jf,Jc],[Qa,Jb,Je,Ja,Ji,Jj,Jg],[Qa,Jb,Je,Ja,Ji,Jg],[Qa,Jb,Je,Ja,Jj,Jg,Jc],[VH,Jb,Jd,Je,Ja,Ji,Jf],[Qb,Jb,Jd,Je,Ja,Ji,Jf],[Km,Jh,Jb,Ja,Jg,Jc],[Km,Jb,Je,Ja,Ji,Jg],[KE,Jd,Jk,Ja,KC,Jc],[KE,Jd,Jk,Ju,Jf,Jc],[KE,Jd,Ja,JH,Jf,Jc],[KE,Jd,Ja,Ju,Jf,Jc],[KE,Jd,Ja,KC,Jc],[Jy,Jh,Jd,Jp,Ja,Jg,Jc],[Jy,Jh,Jd,Ja,Qo,Jf],[Jy,Jh,Jd,Ja,Ji,Jf],[Jy,Jh,Ja,Jj,Jg,Jc],[Jy,Jh,Ja,KJ,Jc],[Jy,Jb,Je,Jp,Ja,KJ,Jc],[Jy,Jb,Je,Jp,Jj,Jg,Jc],[Jy,Jb,Je,Ja,Ji,Jg],[Jy,Jd,Ja,JU,Jf,Jc],[JE,Jd,Je,Ja,J1,Jf],[JE,Jd,Je,Ja,Jf,Jn],[JE,Jd,Je,Ja,Jf,Js,Jc],[JE,Jd,Je,Ja,Jn,Jg],[JE,Jd,Je,Ja,Jg,Jr,Jc],[JE,Jd,Je,Ja,Jg,Js,Jc],[JE,Jd,Ja,JU,Jf,Jc],[JE,Je,Jk,Ja,Qq,Jc],[JE,Je,Jk,Jj,Jg,Jc],[JE,Je,Ja,JV,Jg,Jc],[JE,Je,Ja,Jj,Jf,Jg,Jc],[JE,Je,Ja,Jj,Jg,Jc],[JE,Je,Ja,Qq,Jc],[QF,Jh,Jd,Jp,Ja,Jg,Jc],[QF,Jb,Je,Jp,Jj,Jg,Jc],[VK,Jb,Jd,Je,Ja,Jg,Jc],[VL,Jb,Je,Ja,Jg,Jc],[QG,Jb,Je,Jp,Jg,Jc],[VM,Jb,Je,Ja,Jg,Jc],[VN,Jb,Je,Ja,Jg,Jc],[JL,Ke,Jd,Ja,JH,Jf,Jc],[JL,JZ,Jd,Ja,JH,Jc],[JL,Jb,Jd,Ja,J1,Jf],[JL,Jb,Jd,Ja,Jf,Jn],[JL,Jb,Jd,Ja,Jf,Js,Jc],[JL,Jb,Jd,Ja,Jn,Jg],[JL,Jb,Jd,Ja,Jg,Jr,Jc],[JL,Jb,Jd,Ja,Jg,Js,Jc],[JL,Jb,Jk,Jj,Jg,Jc],[JL,Jb,Ja,JV,Jg,Jc],[JL,Jb,Ja,Jj,Jf,Jg,Jc],[JL,Jb,Ja,Jj,Jg,Jc],[JL,Jd,Ja,J1,JH,Jf],[JL,Jd,Ja,JH,Jg,Jc],[Qd,Jh,Jd,Ja,Jg,Jc],[Ve,Jb,Je,Jj,Jg,Jc],[Jx,Kv,Jh,Jb,Ja,Jg,Jc],[Jx,Jl,Jh,Ja,Jf,Jg,Jc],[Jx,Jl,Jh,Ja,Jg,Jc],[Jx,Jl,Jb,Je,Ja,Jn,Jc],[Jx,JS,Jb,Je,Jg,Jc],[Jx,Jz,Jh,Jb,Ja,Jf,Jc],[Jx,Jz,Jh,Jb,Ja,Jg,Jc],[Jx,Jz,Jb,Je,Ja,Jn],[Jx,Jh,Jb,Jd,Ja,Jn,Jc],[Jx,Jh,Jb,Jj,Jg,Jc],[Jx,Jb,JX,Je,Jg,Jc],[Jx,Jb,Je,Jp,Jj,Jc],[Jx,Jb,Je,Ja,Ji,Jg],[Jx,Jb,Je,Qp,Jj,Jc],[Jx,Jb,Je,Ji,Jj,Jg],[Jx,Jb,Je,Jj,Jn,Jc],[KG,Jl,Jb,Je,Ja,Jg,Jc],[KG,Jh,Jb,Jd,Ja,Jf,Jc],[KG,Jh,Jb,Jd,Ja,Jg,Jc],[KG,Jb,Je,Ja,Jj,Jg,Jc],[KG,Jb,Je,Jj,Jg,Jc],[Qt,Jb,Jd,Je,Jf,Jr,Jc],[Qt,Jb,Jd,Je,Jf,Js,Jc],[Qt,Jb,Jd,Je,Jg,Js,Jc],[J7,Jz,Jb,Je,Ja,Jg,Jc],[J7,Jh,Jd,Ja,Jg,Jc],[J7,Jb,Jd,Je,Ja,Jn,Jc],[J7,Jb,Je,Jj,Jg,Jc],[Kt,Jb,Jd,Je,Ja,Jg,Jc],[Jo,Jl,Jh,Ja,Jg,Jc],[Jo,JQ,Jh,Jd,Jf,Jc],[Jo,JQ,Jb,Je,Jg,Jc],[Jo,JS,Jb,Je,Jg,Jc],[Jo,Jh,Jb,Jj,Jg,Jc],[Jo,Jh,Jd,Jk,Ju,Jf],[Jo,Jh,Jd,Ja,JN,Jc],[Jo,Jh,Jd,JA,Jf,Jc],[Jo,Jh,Jd,Ju,Jg,Jc],[Jo,Jb,Jd,Je,Jg,Vw,Jc],[Jo,Jb,JX,Je,Jg,Jc],[Jo,Jb,K5,Je,Jg,Jc],[Jo,Jb,Je,Jk,Jj,Jg],[Jo,Jb,Je,Ja,Ji,Jg],[Jo,Jb,Je,JA,Jg,Jc],[Jo,Jb,Je,Ji,Jj,Jg],[Qe,Jb,Jd,Je,Jp,Ja,Jc],[Qe,Jb,Jd,Je,Ja,Jg,Jc],[Qf,Jb,Jd,Je,Ja,Jf,Jc],[Qf,Jb,Jd,Je,Ja,Jg,Jc],[Qf,Jb,Jd,Je,Ja,Jc],[Qf,Jb,Jd,Je,Jf,Jc],[Qf,Jb,Jd,Je,Jg,Jc],[J2,Jl,Jb,Je,Ja,Jg,Jc],[J2,Jh,Jb,Jd,Ja,Jf,Jc],[J2,Jh,Jb,Jd,Ja,Jg,Jc],[J2,Jb,Jd,Je,Ja,Jq,Jc],[J2,Jb,Jd,Je,Ja,Jv,Jc],[J2,Jb,Je,Jj,Jf,Jc],[J2,Jb,Je,Jj,Jg,Jc],[Kv,Ko,Jb,Ja,Jg,Jc],[Kv,Jh,Jb,Jp,Ja,Jg,Jc],[Kv,Jh,Ja,Ju,Jg,Jc],[Kv,Jh,Ja,Jg,Jv,Jc],[QI,Jb,Jd,Jk,Ja,Jf],[QI,Jb,Ja,Jg,Jc],[Vg,Jb,Je,Ja,Jn,Jg],[Jl,VS,Jb,Je,Ja,Jg,Jc],[Jl,Kf,Jh,Ja,Jg,Jc],[Jl,Ko,Jh,Ja,Jg,Jc],[Jl,Jh,Jb,Jp,Ja,Jg,Jc],[Jl,Jh,Jd,Ja,Qo,Jf],[Jl,Jh,K4,Ja,Jg,Jc],[Jl,Jh,Xx,Ja,Jg,Jc],[Jl,Jh,Jp,Ja,Jf,Jg,Jc],[Jl,Jh,Jp,Ja,Jg,Jc],[Jl,Jh,Jk,Ja,Jg,Jc],[Jl,Jh,Ja,JA,Jg,Jc],[Jl,Jh,Ja,KS,Jg,Jc],[Jl,Jh,Ja,Jn,Jg,Jc],[Jl,Jh,Ja,Jg,QA,Jc],[Jl,Jh,Ja,Jg,Jr,Jc],[Jl,Jh,Ja,Jg,Js,Jc],[Jl,QQ,Ja,Jg,Jc],[Jl,Jb,Je,Ky,Ja,Jg,Jc],[Jl,Jb,Je,Kp,Ja,Jg,Jc],[Jl,Jb,Je,KI,Ja,Jg,Jc],[Jl,Jb,Je,Jk,Ja,Jn,Jg],[Jl,Jb,Je,Jk,Jg,Js,Jc],[Jl,Jb,Je,Ja,KR,Jg,Jc],[Jl,Jb,Je,Ja,Q1,Jg,Jc],[Jl,Jb,Je,Ja,Jn,Js,Jc],[Jl,Jb,Je,Ja,Jg,Kr,Jc],[Jl,Jb,Je,Ja,Jg,JR],[Jl,Jb,Je,Ja,Jg,JR,Jc],[Jl,Jd,Jk,Ja,JU,Jf,Jc],[Jl,Jd,Ja,JU,Jf,Jc],[Jl,Je,Jk,Ja,JH,Jg,Jc],[Jl,Je,Ja,Jn,Jg,Vy,Jc],[QJ,Jh,Jd,Ja,Jf,Jc],[QJ,Jb,Je,Ja,Jg,Jc],[VR,Jb,Je,Ja,Jg,Jc],[JC,Jh,Jd,Jk,Jf,Jq,Jc],[JC,Jh,Jd,Ja,JN,Jc],[JC,Jh,Jd,Ja,Q9,Jc],[VT,Jh,Jb,Ja,Jg,Jc],[VU,Jb,Je,Jp,Ja,Jg,Jc],[QK,Jb,Je,Ja,J1,Jg],[QK,Jb,Je,Ja,Jg,Jc],[Ke,Jh,Jd,Jk,Ja,Jf,Jc],[Ke,Jb,Je,Jk,Ja,Jg,Jc],[Ke,Jb,Je,Jk,Jj,Jf,Jc],[Ke,Jd,KQ,Jk,Ja,Jf,Jc],[Ke,Je,Jk,Ja,JH,Jg,Jc],[Ke,Je,Jk,JH,Jj,Jf,Jc],[VV,Jb,Je,Ja,Jg,Jc],[JQ,Jh,Jd,Jk,Ja,Jf,Jc],[JQ,Jh,Jd,Jk,Jf,Jc],[JQ,Jh,Ja,Jj,Jf,Jc],[JQ,Jh,Ja,Jg,Jc],[JQ,Jb,Je,Jp,Ja,Jg,Jc],[JQ,Jb,Je,Jk,Ja,Jg,Jc],[JQ,Jb,Je,Jk,JV,Jf,Jc],[JQ,Jb,Je,Jk,Jj,Jf,Jc],[JQ,Jb,Je,Jk,Jg,Jc],[JQ,Jb,Je,Ja,Jn,Jg,Jc],[VW,Jh,Jd,Ja,Jc],[VX,Jb,Je,Ja,Jg,Jc],[VY,Jb,Je,Ja,Jg,Jc],[0x3333222200000000,Jb,Je,Ja,Jg,QB],[KN,Jh,Ja,Jg,Jc],[KN,Jb,Je,Jp,Ja,Jg,Jc],[Vj,Jb,Je,Ja,Jg,JR],[Vj,Jb,Je,Ja,Jg,Jc],[VZ,Jb,Je,Ja,Jg,Jc],[JS,Jh,Jb,Jd,Jk,Jf,Jc],[JS,Jh,Jb,Ja,Jg,Jc],[JS,Jb,JX,Je,Ja,Jc],[JS,Jb,Je,Jp,Jg,Jc],[JS,Jb,Je,Jk,Jg,Js,Jc],[JS,Jb,Je,Jk,Jg,Jc],[JS,Jb,Je,Ja,Jg,JR],[Jz,J8,Jb,Je,Ja,Jn],[Jz,Jh,Jb,Jp,Ja,Jg,Jc],[Jz,Jh,Jb,Ja,Jn,Jg],[Jz,Jh,Ja,Ju,Jg,Jc],[Jz,Jh,Ja,Jq,Jg,Jc],[Jz,Jh,Ja,Jg,Jv,Jc],[Jz,Jb,Je,Jp,Ja,Jv,Jc],[Jz,Jb,Je,Ja,K6,Jg,Jc],[Jz,Jb,Je,Ja,J1,Jg],[Jz,Jb,Je,Ja,Jn,Jv],[Jz,Jb,Je,Ja,Jn,Js],[Jz,Jb,Je,Ja,Jg,Kr],[Jz,Jb,Je,Ja,Jg,QB],[Jz,Jb,Je,Ja,Jg,JR],[V0,Jh,Jd,Ja,Jc],[V1,Jb,Jd,Ja,Ji,Jf],[Kb,Jb,Je,Ja,Ji,Jg],[V4,Jb,Je,Ja,Ji,Jg],[Qv,Jb,Je,Ja,Ji,Jg],[J8,Jb,Jd,Je,Kp,Ja,Jc],[J8,Jb,Je,Jp,Jj,Jc],[J8,Jb,Je,Ja,Ji,Jg],[J8,Jb,Je,Ja,Jj,Jn,Jc],[V5,Jb,Je,Ja,Jj,Jg,Jc],[KY,Jb,Je,Ja,Ji,Jg],[0x5555666655556666,Jd,Je,Ja,Jg,Jc],[0x5566556655665566,Jd,Je,Ja,Jf,Jc],[QN,Jd,Je,Ja,JN,Jc],[QN,Jd,Je,Ja,Jg,Jc],[Kf,Jh,Jb,Jd,Ja,Ji,Jf],[Kf,Jh,Jb,Ja,Jj,Jg,Jc],[Kf,Jh,Jd,Ja,JA,Jf,Jc],[Kf,Jh,Jd,Ja,JN,Jc],[V8,Jh,Jd,Ja,JA,Jf,Jc],[V9,Jh,Jb,Jd,Ja,Ji,Jf],[QO,Jh,Jb,Jd,Ja,Ji,Jf],[QO,Jh,Jb,Ja,Jj,Jg,Jc],[Ko,Jh,Jb,Jd,Jp,Ja,Jc],[Ko,Jh,Jb,Ja,Jj,Jg,Jc],[0x5fa05fa05fa05fa0,Jb,Jd,Ja,Jf,Jc],[0x5faa5faa5faa5faa,Jh,Jd,Ja,Jf,Jc],[Xc,Jh,Jb,Jd,Ja,Jg,Jc],[Jh,Xg,Jb,Jd,Ja,Jg,Jc],[Jh,Jb,Jd,Qi,Ja,Jf,Jc],[Jh,Jb,Jd,JX,Jk,Jf,Jc],[Jh,Jb,Jd,Ky,Ja,Jg,Jc],[Jh,Jb,Jd,Jp,Ja,Qz,Jc],[Jh,Jb,Jd,Jp,Ja,QA,Jc],[Jh,Jb,Jd,Kp,Ja,Jg,Jc],[Jh,Jb,Jd,KI,Ja,Jf,Jc],[Jh,Jb,Jd,KI,Ja,Jg,Jc],[Jh,Jb,Jd,Vr,Ja,Jg,Jc],[Jh,Jb,Jd,Jk,Ja,Jf,Jn],[Jh,Jb,Jd,Jk,Ja,Jn,Jg],[Jh,Jb,Jd,Jk,Jf,KD,Jc],[Jh,Jb,Jd,Jk,Jf,Js,Jc],[Jh,Jb,Jd,Jk,Jg,Jr,Jc],[Jh,Jb,Jd,Jk,Jg,Js,Jc],[Jh,Jb,Jd,Ja,KR,Jf,Jc],[Jh,Jb,Jd,Ja,KR,Jg,Jc],[Jh,Jb,Jd,Ja,XW,Jg,Jc],[Jh,Jb,Jd,Ja,Qo,Jg],[Jh,Jb,Jd,Ja,Ji,JD,Jf],[Jh,Jb,Jd,Ja,Jf,Kr,Jc],[Jh,Jb,Jd,Ja,Jf,JR],[Jh,Jb,Jd,Ja,Jf,JR,Jc],[Jh,Jb,Jd,Ja,KU,Jg,Jc],[Jh,Jb,Jd,Ja,Jn,Jr,Jc],[Jh,Jb,Jd,Ja,Jn,Js,Jc],[Jh,Jb,Jd,Ja,Jg,Kr,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 328) (nx := stop_x_5) (decHints stop_P 2169 [0x08b0149b49b452df,0x56ba213131310404,0x42f613451feb1341,0x4101b091df0ab52f,0x01217bf401014ab1,0xf30d32df433f0101,0x33f0430632dfb22d,0x8babf642df102b01,0x131a22df3622df2b,0x7f4194fab1a22f13,0x02017149d1b9d432,0x43f161ff9f0146f1,0x3f103bcc629dcc14,0x1b560dfadccc5f24,0xb142c441ffaf102c,0x149e0df140bf101a,0x032df0ba60fadad4,0xb0236313132b161f,0xf62f01010b3b62f0,0x0df4a4f2a0fb0fb0,0xa80df1a80df121a8,0x6fd0dfed2a4fed41,0x1fd672f53f16a66f,0x01fcf410c0f136fd,0x15cb1012c2fd171f,0x12dfc0fcb102e1df,0x171ff22dfcb0410e,0x02313132a22df32b,0xb4f11b010ab0ab1b,0x010101b21ad0f1b0,0x1d0f0eb01b01bd0f,0x1a22c52102c102b0,0x5a521b4251b21542,0x254540a515a511af,0xcfd1df560df25c5f,0x5152c152c22c4522,0x541a3132b1b51541,0xb8bc12df742df151,0x0df81f2613422df2,0xf81f414a1b10a456,0xa232b131341f1b81,0xf073f98fa8fb2f61,0xd4fbd01f05f91f76,0xf88fa2f86fc1f83f,0x1fb1f16f82f73fc4,0x05dd5fa1f63f92fc,0x0d1f9e1df127e1df,0x0101006f1ac0e0f1,0x32df041e4f0ace0f,0xf832df12d0ae4f60,0xf60304b1e0f08ccb,0x5f0c8fb2f15d10f0,0x05f0ae1df10105de,0x313a82ff4f96f01f,0x0f0184fc8f532df1,0x96f6eb10ba63f037,0x08ba1f0645f0184f,0xdf60c32df101802d,0x03f1f084ff4f0732,0x504b6c3f0311f02f,0x00fd4fe1f0b03030,0xa3f4b0f1f3b1f4b0,0xf31025f60615f76f,0x4b04b02f61db4dc1,0x35f686f4b070f73f,0x4b045f692f4bb3f0,0xa6f4b61a2f05612f,0xd3f011feb14b055f,0x04383f009f98f3b6,0x15f3a8f04b19f2cf,0x306055fb3f4b1bd0,0x01309f84f91f612f,0x0ec84fd8f15f370f,0x84f88f612fb8f306,0x4fb3f635f010b2cf,0x9f00f0c4f84f60b8,0x8f04d11f02fe1f31,0xecf0f84fe8f655ff,0x304b30593f612f30,0xd3f3ec603063d3f6,0x5f0ec6d3f3030ec6,0xfa50df0b1fb6f646,0xf4cf08b28fc1f0c6,0xdf92f5cf029f8b73,0x06d6f5675f39ff12,0x0df03f82f675f306,0x80f3029f38b0a3a5,0x63f675fd51df3060,0xb039f65cf0a912df,0x30a50df9bfa1f050,0xf4cf3c6f0649f08b,0x080f66cf03f0f07c,0x1df304b53cf675f3,0x0f603063d6f630a6,0x6d6f30308b6d6f38,0xf6c1f8d761df080f,0x13403a61df68d07c,0x4b10326d51dfb8f3,0xdf686160df64d0df,0xd0df56564d0dfc61,0x51412610b6b63564,0xdf85f13a01352e3f,0xc03104b1a8b10f61,0x252c52c505c42df2,0x01cf201cf25b01cf,0xf451e1df1e4f5052,0x5f0246e1df2020f3,0x1df0be1df8e1dfad,0xf006f104fbe6fa57,0x12df02e6f04504f3,0x71df1094f4271df1,0x03932df40f3f6142,0x4b4e6f048f60cbf1,0x303501020dbf55b0,0x0c42df55b030b036,0x4b300b604b2025b2,0xb03ec6036ec50360,0x54b6f8cf06771df0,0xfab871df61871df0,0xcfdd0df9cf320222,0x71df0aba40604b6a,0x3030b0363030202c,0x0f603680f503603b,0x71df3d50df032038,0x3b5454504515606c,0xf4024146f27b0143,0xfdd71df1495f0446,0xf0cb169bd71df3cb,0x23f6fbc0df9b31f6,0x414f6ff71dfd71df,0xf71df1da0dfdd1df,0x4863463646a43413,0x0dff71df63616161,0xcf9b638d0df9b38d,0x639b59fbcf20151b,0xd0df9b67d0df59f3,0xccf4281df649b637,0x40454269f581df06,0xdf42881df42481df,0xdf07f5c0f07f1581,0xdf2b134a0f69f981,0x81df4b50981df881,0x140dcf60f4c81dfa,0x2409d4079fa04c9f,0xd1df4617f0417f20,0x25b41cf5b4040406,0xf202479f5042a0a0,0xa46468041b6a4f17,0x3a3468cb79f04646,0x1df10191dfab89f6,0x1327f7b40ba61a09,0xdfecf99f63b62b16,0x1df791df99f10491,0xf791df891dfecf59,0x1dfd90df491df3c2,0xd90df591df63b689,0xdf101012063b6c2f,0x37f01ab09d1df701,0x0df1410100f1df14,0xdf137f0a01df2003,0x343b91df50302481,0xc20a9f613b91df04,0xf91df12047c1df0a,0x9f42ec1df090f202,0x010ab443f04f010b,0xbac4aa1df202a0ab,0x1b0404040a9f140c,0x0ff1df1f1df41202,0xdf2020e4fb7f4b6f,0x499f047f4104f1a1,0x7ff2f002df2bf041,0xbcf147f57f1b1dfc,0xb405a1df40ccd9f4,0x4f020acb1e9f0401,0x7f102dfaa1df0411,0x1dfd71df24f62f44,0x1df20202df10105a,0xa1df01044a1df11a,0x9f414210451515ad,0x040ea1df0af24f1d,0x023b0147f6040416,0xf0c9f60cbfcf0b04,0xb1df105a1df6c22d,0x040b1df6b2d9f420,0x4fe9f0b1b9b095f4,0x413bf9f60b1df6b2,0xaf342f4ea1df2b16,0x842df0942df6b010,0x57f202a42df1b1df,0xb1af1cb56023db04,0x4022c03cb31af50c,0x04057b02c0140a01,0x56140db24b1dfab4,0x5b1dfd2f010203cb,0xbd2f3023b05b1df4,0x027b1df8b1df0103,0x7b1dfc71df23db04,0x102053b8b1df33b0,0xa5f0242023af4af4,0xac1ac4afa2145af2,0xf412af210240cb70,0x0106af17f405af3a,0x4023b03af402afab,0x4b5af2453b4afa5f,0x67fdb06af1267f40,0x2df56cb13a130a05,0xc2b7af105417af30,0x7b0e2f2135135138,0xdf610b4e2f17b415,0xc0dfe2f0b6b0b281,0xdf26414166b66b6a,0x101018af010164c1,0x1521010210f6f77f,0x77f2581df8af1010,0x3032db4c1df608af,0x6102b1069f177f02,0x70166b1603b13b13,0xf0df18b105c1df60,0xf018b14d13138bfe,0x318f018b1613612d,0x0df61e12df00b131,0x412df018b1616145,0x60b1600b61606164,0xb131304312df08b1,0x019af010b7b1b062,0x2054502c7c1df9af,0xf019c1df08d8c1df,0x4f4abac1df01ac1d,0xaf0fc1df101aaf50,0x010212045dc1df2a,0xf010f91df25b9f41,0xc5ffd1df2bafed1d,0x0daf5147f02560df,0xfcf1401a1df1497f,0xc9f11b40102e1df5,0x104a1df6d1df4140,0x7f1caf03e1df2010,0x14e1dfeaf5a1df08,0xf4e2f2542b5f434f,0x5f2b5f4e2f2d9f87,0x1df42014f4dd1df9,0x1df2b104d21b02aa,0x7f21b551f1afafbd,0x10bff9f0b5f124f8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[Jh,Jb,Jd,Ja,Jg,Vx],[Jh,Jb,Jd,Ja,Jg,Kk,Jc],[Jh,Jb,Jd,Ja,Jg,JR],[Jh,Jb,Jd,Ja,Jg,JR,Jc],[Jh,Jb,JX,Ja,Jg,Jc],[Jh,Jb,XA,Ja,Jg,Jc],[Jh,Jb,Jp,Ja,Qp,Jg,Jc],[Jh,Jb,Jp,Ja,Jj,Jg,Jc],[Jh,Jb,Jp,Jj,Jf,Jc],[Jh,Jb,Jp,Jj,Jg,Jc],[Jh,Jb,Jk,Ja,JV,Jg,Jc],[Jh,Jb,Jk,Ja,Jj,Jg,Jc],[Jh,Jb,Jk,Jj,Jf,Jg,Jc],[Jh,Jb,Jk,Jj,Jg,Jc],[Jh,Jb,Ja,XP,Jg,Jc],[Jh,Jb,Ja,JA,Jg,Jc],[Jh,Jb,Ja,Ji,Jj,Jg],[Jh,Jb,Ja,Ji,Jj,Jg,Jc],[Jh,Jb,Ja,Ji,Jf,Jg],[Jh,Jb,Ja,Ji,Jf,Jg,Jc],[Jh,Jb,Ja,Ji,Jg],[Jh,Jb,Ja,Ji,Jg,Jc],[Jh,Jb,Ja,JV,Jg,Jc],[Jh,Jb,Ja,Jj,Jf,Jn,Jc],[Jh,Jb,Ja,Jj,Jn,Jg,Jc],[Jh,Jd,JX,Ja,Jq,Jc],[Jh,Jd,Xu,Ja,Jf,Jc],[Jh,Jd,Xz,Ja,Jf,Jc],[Jh,Jd,Jp,Ja,XX,Jg,Jc],[Jh,Jd,Jp,Ja,Ju,Jg,Jc],[Jh,Jd,Jp,Ja,Jq,Jg,Jc],[Jh,Jd,Jp,Ja,Jq,Jc],[Jh,Jd,Jp,Ja,Jg,Jv,Jc],[Jh,Jd,Jp,Ja,Jv,Jc],[Jh,Jd,Jk,Ja,Kz,Jf,Jc],[Jh,Jd,Jk,Ja,JA,Jf,Jc],[Jh,Jd,Jk,Ja,JH,Jg,Jc],[Jh,Jd,Jk,Ja,Ju,Jg,Jc],[Jh,Jd,Jk,Ja,JN,Jc],[Jh,Jd,Jk,Ja,KC,Jc],[Jh,Jd,Jk,Ja,Jq,Jg,Jc],[Jh,Jd,Jk,Ja,Jg,Jv,Jc],[Jh,Jd,Jk,JA,Jf,Jc],[Jh,Jd,Jk,JH,Jj,Jf,Jc],[Jh,Jd,Jk,Ju,JV,Jf,Jc],[Jh,Jd,Jk,Ju,Jj,Jf,Jc],[Jh,Jd,Jk,Ju,Jg,Jc],[Jh,Jd,Jk,Jj,JT,Jf,Jc],[Jh,Jd,Jk,Jj,Jf,Jq,Jc],[Jh,Jd,Ja,Kq,Jf,Jg,Jc],[Jh,Jd,Ja,Kq,Jf,Jc],[Jh,Jd,Ja,Kq,Jg,Jc],[Jh,Jd,Ja,Kz,Jf,Jc],[Jh,Jd,Ja,Q3,Jf,Jc],[Jh,Jd,Ja,KS,JN,Jc],[Jh,Jd,Ja,Ju,Ji,Jf],[Jh,Jd,Ja,Ju,Ji,Jf,Jc],[Jh,Jd,Ja,Ju,X8,Jc],[Jh,Jd,Ja,Ju,Jn,Jg,Jc],[Jh,Jd,Ja,Ji,JM,Jf],[Jh,Jd,Ja,Ji,JM,Jf,Jc],[Jh,Jd,Ja,Ji,JT,Jf],[Jh,Jd,Ja,Ji,JT,Jf,Jc],[Jh,Jd,Ja,Ji,Jf,Jq],[Jh,Jd,Ja,Ji,Jf,Jq,Jc],[Jh,Jd,Ja,Jj,K8,Jc],[Jh,Jd,Ja,Jj,JN,Jc],[Jh,Jd,Ja,Jf,Ka,Jc],[Jh,Jd,Ja,Jf,Yg,Jc],[Jh,Jd,Ja,K8,Jc],[Jh,Jd,Ja,JN,Jg,Jc],[Jh,Jd,Ja,JN,Ka,Jc],[Jh,Jd,Ja,JN,Jr,Jc],[Jh,Jd,Ja,KC,Jc],[Jh,Jd,Ja,X9,Jc],[Jh,Jd,Ja,KU,Jq,Jc],[Jh,Jd,Ja,KK,Jq,Jc],[Jh,Jd,Ja,Q9,Jc],[Jh,Jd,Ja,Jq,Jn,Jg,Jc],[Jh,Jd,Ja,Jq,Jn,Jc],[Jh,Jd,Ja,Jn,Jg,Vy,Jc],[Jh,Jd,Ja,Jn,Jg,Jv,Jc],[Jh,Jd,Ja,Jn,Jv,Jc],[Jh,Jd,Ja,Jg,Ka,Jc],[Jh,Jd,Ja,Ka,Jc],[Jh,K2,Ja,Jj,Jf,Jc],[Jh,Ja,JA,Jf,Jg,Jc],[Jh,Ja,JA,Jg,Jc],[Jh,Ja,Ju,Jj,Jg,Jc],[Jh,Ja,Jj,JT,Jg,Jc],[Jh,Ja,Jj,Jq,Jg,Jc],[Jh,Ja,Jj,Jg,Jv,Jc],[KZ,Jb,Jd,Ja,Ji,Jf],[KZ,Jb,Ja,Jj,Jg,Jc],[QQ,Jb,Ja,Jj,Jg,Jc],[QR,Jb,Jd,Ja,Ji,Jf],[QR,Jb,Ja,Jj,Jg,Jc],[Xf,Jb,Jd,Ja,Ji,Jf],[KO,Jb,Jd,Ja,Ji,Jf],[KO,Jb,Ja,Jj,Jg,Jc],[J9,Jb,Je,Ja,Ji,Jg],[K0,Jd,Je,Ja,J1,Jf],[Vl,Jd,Ja,JH,Jf,Jc],[0xaa55aa55aaaaaaaa,Jd,Je,Ja,Jf,Jc],[Xj,Jb,Je,Ja,Ji,Jg],[KH,Jb,Je,Ja,Ji,Jg],[KH,Je,Ja,Ju,Jg,Jc],[0xaa88bb88aa88bb88,Jb,Je,Ja,Jg,Jc],[K1,Jb,Jd,Ja,Ji,Jj,Jf],[K1,Jb,Jd,Ja,Ji,Jf],[Xk,Jd,Je,Ja,Ji,Jf],[JF,Jb,Je,Ja,Ji,Jg],[JP,Jb,Je,Jk,Jj,Jg],[JP,Jb,Je,Ja,Ji,Jg],[Jb,Jd,Qi,Je,Ja,Jq,Jc],[Jb,Jd,JX,Je,Jk,Jq,Jc],[Jb,Jd,0xf0a0e0a0f0a0e0a0,Jp,Ja,Jg,Jc],[Jb,Jd,Kw,Jp,Ja,Jg,Jc],[Jb,Jd,Kw,Ja,Ji,Jf],[Jb,Jd,Ql,Ja,Ji,Jf],[Jb,Jd,QX,Ja,Ji,Jf],[Jb,Jd,XD,Ja,Ji,Jf],[Jb,Jd,Kx,Jp,Ja,Jg,Jc],[Jb,Jd,Kx,Ja,Ji,Jf],[Jb,Jd,QY,Jp,Ja,Jg,Jc],[Jb,Jd,Je,Ky,Ja,Jv,Jc],[Jb,Jd,Je,Jp,Ja,Ka,Jc],[Jb,Jd,Je,Jp,K6,Jc],[Jb,Jd,Je,Kp,Ja,Jv,Jc],[Jb,Jd,Je,Jk,Ja,Jq,Jn],[Jb,Jd,Je,Jk,Ja,Jn,Jv],[Jb,Jd,Je,Jk,Ju,Jn,Jg],[Jb,Jd,Je,Jk,Jn,Jr],[Jb,Jd,Je,Jk,Jn,Js],[Jb,Jd,Je,Jk,Jg,Vw,Jc],[Jb,Jd,Je,Ja,K6,Jn,Jc],[Jb,Jd,Je,Ja,XY,Jf],[Jb,Jd,Je,Ja,XY,Jg],[Jb,Jd,Je,Ja,J1,Vt],[Jb,Jd,Je,Ja,XZ,Jf],[Jb,Jd,Je,Ja,Ji,Q6,Jf],[Jb,Jd,Je,Ja,Ji,Q7,Jf],[Jb,Jd,Je,Ja,Ji,K8],[Jb,Jd,Je,Ja,Ji,Kd],[Jb,Jd,Je,Ja,Ji,JN],[Jb,Jd,Je,Ja,Jf,Ye],[Jb,Jd,Je,Ja,Jq,Kr,Jc],[Jb,Jd,Je,Ja,Jg,Ye],[Jb,Jd,Je,Ja,Kr,Jv,Jc],[Jb,Jd,Jk,Ja,JU,Jg,Jc],[Jb,Jd,Jk,JU,Jj,Jf,Jc],[Jb,Jd,Ja,JU,JV,Jf,Jc],[Jb,Jd,Ja,JU,Jj,Jf,Jc],[Jb,Jd,Ja,JU,Jg,Jc],[Jb,Jd,Ja,Ji,Jj,JD,Jf],[Jb,Jd,Ja,Ji,JD,Jf],[Jb,Jd,Ja,Ji,JD,Jf,Jc],[Jb,Jd,Ja,Jj,JD,Jf,Jc],[Jb,Xp,Je,Ja,Jg,Jc],[Jb,Xq,Je,Ja,Jg,Jc],[Jb,Qi,Je,Ja,Jg,Jc],[Jb,Xr,Je,Ja,Jg,Jc],[Jb,JX,Je,Jp,Jg,Jc],[Jb,JX,Je,Jk,Jg,Jc],[Jb,Qx,Je,Ja,Jn,Jg],[Jb,Xs,Je,Ja,Jg,Jc],[Jb,K2,Je,Ja,Ji,Jf],[Jb,K3,Je,Ja,Ji,Jf],[Jb,Xv,Je,Ja,Jg,Jc],[Jb,K5,Je,Jk,Jg,Jc],[Jb,Xw,Je,Ja,Jg,Jc],[Jb,QW,Je,Jk,Ja,Jg],[Jb,Kw,Ja,Jj,Jg,Jc],[Jb,QX,Ja,Jj,Jg,Jc],[Jb,Kx,Ja,Jj,Jg,Jc],[Jb,QY,Ja,Jj,Jg,Jc],[Jb,Je,Ky,Jj,Jg,Jc],[Jb,Je,Jp,Ja,Q2,Jg,Jc],[Jb,Je,Jp,Ja,JA,Jg,Jc],[Jb,Je,Jp,Ja,Ji,Jg],[Jb,Je,Jp,Ji,Jj,Jf],[Jb,Je,Jp,Ji,Jj,Jg],[Jb,Je,Jp,Jj,Jq,Jc],[Jb,Je,Jp,Jj,Jv,Jc],[Jb,Je,Jp,Jj,Js,Jc],[Jb,Je,Kp,Jj,Jg,Jc],[Jb,Je,KI,Jj,Jf,Jc],[Jb,Je,KI,Jj,Jg,Jc],[Jb,Je,QZ,Jj,Jg,Jc],[Jb,Je,XK,Jj,Jg,Jc],[Jb,Je,Jk,Ja,Kz,Jg,Jc],[Jb,Je,Jk,Ja,JA,Jg,Jc],[Jb,Je,Jk,JA,Jg,Jc],[Jb,Je,Jk,JH,Jj,Jg,Jc],[Jb,Je,Jk,Ju,JV,Jg,Jc],[Jb,Je,Jk,Ju,Jj,Jg,Jc],[Jb,Je,Jk,Jj,JT,Jg,Jc],[Jb,Je,Jk,Jj,Jf,Jn],[Jb,Je,Jk,Jj,Jq,Jg,Jc],[Jb,Je,Jk,Jj,Jn,Jg],[Jb,Je,Jk,Jj,Jg,Jv,Jc],[Jb,Je,Jk,Jj,Jg,Jr,Jc],[Jb,Je,Jk,Jj,Jg,Js,Jc],[Jb,Je,Ja,Q1,JA,Jg,Jc],[Jb,Je,Ja,Q2,Jg,Jc],[Jb,Je,Ja,XR,Jg,Jc],[Jb,Je,Ja,Kz,Jg,Jc],[Jb,Je,Ja,XS,Jg,Jc],[Jb,Je,Ja,JA,Jn,Jg,Jc],[Jb,Je,Ja,Q3,Jg,Jc],[Jb,Je,Ja,KA,Jj,Jg,Jc],[Jb,Je,Ja,KA,Jj,Jc],[Jb,Je,Ja,KA,KJ,Jc],[Jb,Je,Ja,J1,Jj,Jg],[Jb,Je,Ja,Ju,Ji,Jg],[Jb,Je,Ja,Ju,Ji,Jg,Jc],[Jb,Je,Ja,KT,Qy,Jf],[Jb,Je,Ja,KT,Ji,Jg],[Jb,Je,Ja,Qp,Ji,Jg],[Jb,Je,Ja,Qy,Jg,Jc],[Jb,Je,Ja,Qy,Yc,Jc],[Jb,Je,Ja,X0,Jg,Jc],[Jb,Je,Ja,Ji,JM,Jg],[Jb,Je,Ja,Ji,JM,Jg,Jc],[Jb,Je,Ja,Ji,JT,Jg],[Jb,Je,Ja,Ji,JT,Jg,Jc],[Jb,Je,Ja,Ji,Jq,Jg],[Jb,Je,Ja,Ji,Jq,Jg,Jc],[Jb,Je,Ja,Ji,Jn,Jg],[Jb,Je,Ja,Ji,Jg,Jv],[Jb,Je,Ja,Ji,Jg,Jv,Jc],[Jb,Je,Ja,Ji,Jg,Jr],[Jb,Je,Ja,Ji,Jg,VA],[Jb,Je,Ja,Ji,Jg,VB],[Jb,Je,Ja,Ji,Jg,Js],[Jb,Je,Ja,Ji,Jg,Js,Jc],[Jb,Je,Ja,JV,Jn,Jg],[Jb,Je,Ja,Jj,Q5,Jg],[Jb,Je,Ja,Jj,X5,Jg],[Jb,Je,Ja,Jj,Jq,Jn,Jc],[Jb,Je,Ja,Jj,Jn,Jv,Jc],[Jb,Je,Ja,Jj,Jg,QB],[Jb,Je,Ja,Jj,Jg,JR],[Jb,Je,Ja,Jj,Ka,Jc],[Jb,Je,Ja,KJ,Ka,Jc],[Jb,Je,Ja,Q5,Jg],[Jb,Je,Kq,Jj,Jg,Jc],[Jb,Je,KR,Jj,Jg,Jc],[Jb,Je,Q0,Jj,Jg,Jc],[Xl,Jd,Je,Ja,Ji,Jf],[Jd,KQ,Jk,Ja,JH,Jg,Jc],[Jd,KQ,Jk,JH,Jj,Jf,Jc],[Jd,Ql,Ja,Ji,JM,Jf],[Jd,Ql,Ja,Ji,JM,Jf,Jc],[Jd,Je,Ja,JH,KC,Jc],[Je,Jk,JH,Jj,Jg,Jc],[Je,Ja,JH,JV,Jg,Jc],[Je,Ja,JH,Jj,Jg,Jc],[Je,Ja,Ji,Jj,JM,Jg],[Je,Ja,Ji,JM,Jf,Jg],[Je,Ja,Ji,JM,Jg],[Je,Ja,Ji,JM,Jg,Jc],[Je,Ja,Jj,JM,Jg,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 328) (nx := stop_x_5) (decHints stop_P 1652 [0x1010da1df12452df,0xea1df142b4101520,0x4100af141b52f17b,0x5fbaf11b2ba010a1,0xabb6f520201021bc,0xf474f4e4ff3f1014,0x5b1bf15b1b1a5d1d,0xaaf12b1491df5b1b,0xf97f49cff5f871df,0x4bf010f32df1591d,0x4af1df010042df1d,0x32df0caf5b05bf1d,0x7fdf1dfbf1df3bfe,0x40a0a34f01d459f9,0x40404040a04ab010,0x4082f142dfacbab0,0xe0f802dfc8fac1df,0x7f010542df1011d1,0x063f242dfa1041de,0x11b1d0f6bf96f1b1,0xaf408b101bf7f01b,0xfa1f342dfbd1df09,0x402df4dc1df19c1d,0xf1f4f0602df10e6f,0x15d1df01d33fc02d,0x2df0c61df1ad1df4,0xdd02dfd7f502df44,0x02b01010a7f42401,0x0caf5b08f18b102b,0xf71df497ff02df01,0xdf01b141aa7f234f,0x404545fd1df1bed1,0x4b1df1410f1df505,0xf10ab22f2af10ab0,0x1bf4abbf0df4157a,0xdf7af101ecf2c42c,0xf4ab7a0df37f4091,0x1dfdaf489f18aff5,0xa42df2bf0942df79,0x5b1df3bf41024f2f,0x403afaf1df5d1025,0xf2c0a52c50dbf2c0,0x10252c52c505c42d,0xe1df2c22c5455bf0,0x1daf45df1df01023,0x2df4e1df2ada81df,0xbfd2f4540c7f5084,0x4af5d05d4bfa5f03,0xaf24bf0cb02af1df,0xdf4afeafed2405d5,0x281f45bf05d04bf1,0x10105027bf42501a,0xcb302dfa4002df50,0xf0df6e1df04502c5,0x0402dfb1fd42df1d,0x1045d502df02105d,0xf8d253feaf16af45,0x210602df1bc1dfc1,0xf0df73fe42dfd7f0,0x7f02105d802df147,0xa92ff42df045d14e,0x1f7f5285f11b6bf1,0xe1df01006f1011b5,0x501be1df01006f19,0x12c450150cb54541,0x50545412c4150104,0x01502421b5212070,0x03e1df2c5cb08f21,0xf02df21015015012,0x07fb0fdaf77fcb20,0x1df050102104e1df,0x11e1df0506f0411e,0xa5a5d5f01006f104,0x08c1dfac7c1df450,0x1f4b7fec1df202df,0xf1df79f40c7ff2f6,0xdf71f102dfcb66fe,0xdf104af1df101ff0,0x019f0df0402df502,0x02dfe7f104bf1df1,0x124545bf1bf14a08,0x46f0df008f6bff7f,0x2df1df881df4f5f1,0x2dfc02dfd02df151,0x12df0160312df6f0,0x318f13412df01613,0xb0612df618f01014,0x138bf0101438bf10,0xf08b3ec3202013b4,0x3043130630635c1d,0x12df028f8b003f31,0x1404bc12df139bf9,0xf606306306306016,0x101014fd1df0ed1d,0x222df1040122dfa0,0x22df60bbfa01016f,0x1010522df2b01014,0x101e1df822df5daf,0xf616450df4ab7bab,0xd22df53e1df12e1d,0xaf2dcf38f04e1df2,0xc0df87f272f67f0e,0xdfb5f0b1df323235,0xcf30b3490df23490,0x1df0b03ed0df23bc,0x2df65014010b064c,0x2832df1017e1df43,0x1df0932df18e1df0,0x01ae1df0cbfa019e,0x1be1df4b0c32df2b,0x0bf101bfaf0cbfa0,0xfbff32df2021b1df,0x2fbfe32df20e32df,0x42df020fbff32df0,0x42df020257f0fbf0,0x2dfd1fe42dfb2f20,0x0571dfd42dffbf14,0xf42df8d01f05f08d,0x342df242dffbfb4f,0xf542df02442df020,0xfbaf0303510b5416,0x6318c0163b039c0d,0x8c0df3b38c0dfc5f,0xcbfa01d5f0604b26,0x30c32df2bec1e5f0,0x481010303b30604b,0xf010103463b91df0,0xf0101bbf0101122d,0x97f722df0101522d,0x0df3b822df6cd0df,0xb7f401f1df39b3cd,0x1010bd0df5d1df41,0x922df6343bd0df43,0x0df613922df13131,0x11bf2b922df13485,0xf5f2b1891df6c16c,0x2f822df191dfacf1,0x1922df61327f13ac,0xdf3b1b1a22df3b13,0x103b43b46d0df6d1,0xb3b02bf464b22df3,0xc7f040a3b0f2f404,0xf3bf0c22df404bdb,0x4bf034b03b30c90d,0x660df03b0af1df2d,0x2d4b03bbf1df2d03,0xd22df6b90dfcaf03,0xd22df036c4b05bf3,0xdf638f03b90df34f,0x22df4bdf1df03b90,0x9b363b38fc81df38,0xdf901df4ef1df036,0x60dbcb0b03b60ff1,0xf6060db404002df0,0xf56c22dfdb04102d,0x171df4606316302d,0x8603b1040bab48f0,0x22dfaf1f4402dfa1,0xdf102d12dc6fa8b1,0x03042d04b03b0502,0xdfad1df332df1351,0x1df30352df3105d0,0xd0df232df93f65c5,0x13163cf35b61df35,0x2df0b1323232632b,0xdf4d1432df610133,0xcf4d11f02f134602,0xd7f1ec44d222df14,0xdfa1034b013b304d,0x8bbbf29fa70f1802,0x2d4b010e7f10102d,0x2b45f46bf2b10304,0x1df1348b522df39f,0xfa7f10354b0f7ff6,0x2df60165f3033d0d,0x033d0df761df30a3,0xcf2bc3f1c02df2b1,0x31232df48b722df6,0x2df05071df432df1,0x0b1031a32df54bd0,0x60b162b610b6a0ba,0xfa12f16132b62b61,0x1e3f34922df63675,0x2b103236d6fd3f12,0x08f18b3613108010,0x2dff02df0d22df6c,0xa32df238f981df82,0x8c62b1432df36510,0x12dfcbf010106f03,0x0167bf0413021641,0x39d0dfdd1dfd32df,0x613169b609d0df9b,0xb1df052df41742df,0x104052df8b1df027,0x252df101c1f8debf,0x60c90df052df3102,0xf161310cf140163b,0x0b11b6131614d30c,0x41343ebf7cf4d161,0x1df34d1611fec02f,0x363b6034d252dfa6,1364324]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 667 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[Kl,J5,Jb,Jd,Je,Ja,Jf],[Kl,JC,Jb,Je,Ja,Jj,Jf],[Kl,Jh,Jb,Jd,Ja,Jj,Jf],[Kl,Jb,Jd,Je,Ja,Jf,Js],[Kl,Jb,Je,Ja,Jj,Jf,Jg],[Kl,Jb,Je,Ja,Jj,Jg],[Va,Jb,Jd,Je,Ja,Jf,Js],[Va,Jb,Jd,Je,Ja,Jg,Js],[VC,Jb,Jd,Je,Ja,Jf,Jc],[VC,Jb,Jd,Je,Ja,Jg,Jc],[QC,Jh,Jd,Ja,Jf,Jr,Jc],[QC,Jh,Jd,Ja,Jf,Jc],[KL,Jh,Jb,Jd,Ja,Jf,Jc],[KL,Jb,Jd,Je,Ja,Jf,Kk],[KL,Jb,Jd,Je,Ja,KK,Jc],[KL,Jb,Jd,Je,Ja,Jg,Jc],[JY,Jx,Jb,Jd,Je,Ja,Jf,Jc],[JY,Jx,Jb,Jd,Je,Ja,Jg,Jc],[JY,J8,Jd,Je,Ja,Jg,Jc],[JY,Jh,Jd,Ja,Jf,Jg,Jc],[JY,Jh,Jd,Ja,Jf,Jc],[JY,Jh,Jd,Ja,Jg,Jc],[JY,Jb,Jd,Je,Jp,Ja,Jf,Jc],[JY,Jb,Jd,Je,Jp,Ja,Jg,Jc],[JY,Jb,Je,Ja,Jj,Jg,Jc],[VD,Jb,Jd,Je,Ja,Jg,Jc],[JB,Jy,Jb,Jd,Je,Ja,Jg,Jc],[JB,Jx,Jb,Jd,Je,Ja,Jf,Jc],[JB,Jx,Jb,Jd,Je,Ja,Jg,Jc],[JB,Jx,Jb,Jd,Je,Ja,Jc],[JB,Jx,Jb,Jd,Je,Jf,Jc],[JB,Jx,Jb,Jd,Je,Jg,Jc],[JB,Jo,Jb,Jd,Je,Jf,Jc],[JB,Jo,Jb,Jd,Je,Jg,Jc],[JB,Jl,Jb,Je,Ja,Jg,Jc],[JB,JS,Jb,Jd,Je,Ja,Jc],[JB,Jz,Jb,Je,Ja,Jg,Jc],[JB,J8,Jb,Jd,Je,Ja,Jc],[JB,Jh,Jb,Jd,Ja,Jf,Jc],[JB,Jh,Jb,Jd,Ja,Jg,Jc],[JB,Jb,Jd,Je,Jp,Jg,Jc],[JB,Jb,Jd,Je,Jk,Jg,Jc],[JB,Jb,Jd,Je,Ja,Jq,Jc],[JB,Jb,Jd,Je,Ja,Jv,Jc],[JB,Jb,Jd,Je,Ja,Js,Jc],[JB,Jb,JX,Je,Ja,Jg,Jc],[JB,Jb,Je,Ja,Jj,Jg,Jc],[Ks,Jb,Jd,Je,Ja,Jf,Jg,Jc],[Ks,Jb,Jd,Je,Ja,Jg,Jc],[KM,Jb,Jd,Je,Ja,Jg,Jc],[JO,Jx,Jb,Jd,Je,Ja,Jc],[JO,Jl,Jb,Je,Ja,Jg,Jc],[JO,J8,Jb,Jd,Je,Ja,Jc],[JO,Jh,Jb,Jd,Ja,Jf,Jc],[JO,Jh,Jb,Jd,Ja,Jg,Jc],[JO,Jb,Jd,Je,Ja,Jf,Jn],[JO,Jb,Jd,Je,Ja,Jq,Jc],[JO,Jb,Jd,Je,Ja,Jn,Jg],[JO,Jb,Jd,Je,Ja,Jv,Jc],[JO,Jb,Jd,Je,Ja,Jr,Jc],[JO,Jb,Jd,Je,Ja,Js,Jc],[JO,Jb,Qx,Je,Ja,Jg,Jc],[JO,Jb,Je,Ja,Jj,Jf,Jc],[JO,Jb,Je,Ja,Jj,Jg,Jc],[JG,Jx,Jb,Jd,Je,Ja,Jg,Jc],[JG,Jo,Jh,Jd,Ja,Jf,Jc],[JG,JC,Jh,Jd,Ja,Jf,Jc],[JG,Jh,Jd,Jk,Ja,Jf,Jc],[JG,Jh,Jd,Ja,Jj,Jf,Jc],[JG,Jh,Jd,Ja,Qz,Jc],[JG,Jh,Jd,Ja,Jg,Jc],[JG,Jb,Jd,Je,Jp,Ja,Jg,Jc],[JG,Jb,Jd,Je,Ja,Ji,Jf],[JG,Jb,Je,Ja,Jj,Jg,Jc],[0x0000ccff00000000,Jb,Jd,Je,Ja,Jf,Jc],[0x0000ccff0000cccc,Jb,Jd,Je,Ja,Jf,Jc],[K9,Jh,Jb,Jd,Ja,Jf,Jc],[K9,Jb,Jd,Je,Ja,Jq,Jc],[K9,Jb,Jd,Je,Ja,Jg,Jc],[Jw,Jy,Jh,Jd,Ja,Jf,Jc],[Jw,Jy,Jb,Jd,Je,Ja,Jg,Jc],[Jw,Qd,Jb,Jd,Je,Ja,Jc],[Jw,Jx,Jb,Jd,Je,Ja,Jg,Jc],[Jw,Jx,Jb,Jd,Je,Ja,Jc],[Jw,Jx,Jb,Jd,Je,Jg,Jc],[Jw,Jo,Jh,Jb,Jd,Jf,Jc],[Jw,Jo,Jb,Jd,Je,Jq,Jc],[Jw,Jo,Jb,Jd,Je,Jg,Jc],[Jw,Jo,Jb,Jd,Je,Jr,Jc],[Jw,Jl,Jh,Jd,Ja,Jf,Jc],[Jw,Jl,Jb,Je,Ja,Jg,Jc],[Jw,KN,Jb,Jd,Je,Ja,Jc],[Jw,JS,Jb,Jd,Je,Ja,Jc],[Jw,Jz,Jb,Je,Ja,Jg,Jc],[Jw,Jh,Qw,Jd,Ja,Jf,Jc],[Jw,Jh,Jb,Jd,Jk,Jf,Jc],[Jw,Jh,Jb,Jd,Ja,Qz,Jc],[Jw,Jh,Jb,Jd,Ja,Jg,Jc],[Jw,Jh,Jb,Jd,Ja,Jr,Jc],[Jw,Jh,Jd,Ja,Jq,Jc],[Jw,Qw,Jd,Je,Ja,Jq,Jc],[Jw,JP,Jb,Jd,Je,Jk,Jf],[Jw,Jb,Jd,Je,Jp,Jg,Jc],[Jw,Jb,Jd,Je,Jk,Jq,Jc],[Jw,Jb,Jd,Je,Jk,Jg,Jc],[Jw,Jb,Jd,Je,Ja,Ji,Jf],[Jw,Jb,Jd,Je,Ja,JN,Jc],[Jw,Jb,Jd,Je,Ja,Q8,Jc],[Jw,Jb,Jd,Je,Ja,Vv,Jc],[Jw,Jb,Jd,Je,Ja,Js,Jc],[Jw,Jb,JX,Je,Ja,Jg,Jc],[Jw,Jb,Je,Ja,Jj,Jg,Jc],[VF,Jb,Jd,Je,Ja,Jf,Jc],[Vb,Jb,Jd,Je,Ja,Ji,Jf],[Vb,Jb,Jd,Je,Ja,Jf,Jc],[0x0000ffcc0000cccc,Jb,Jd,Je,Ja,Jf,Jc],[J5,Jo,Jb,Jd,Je,Jf,Jc],[J5,Jz,Jb,Je,Ja,Jf,Jc],[J5,Jh,Jb,Jd,Ja,Jf,Jc],[J5,Jb,Jd,Je,Jk,Jf,Jc],[J5,Jb,Jd,Je,Ja,Ji,Jf],[J5,Jb,Jd,Je,Ja,Jq,Jc],[J5,Jb,Jd,Je,Ja,Jr,Jc],[J5,Jb,Jd,Je,Ja,Js,Jc],[J5,Jb,Je,Ja,Jj,Jg,Jc],[JW,Jx,Jb,Jd,Je,Ja,Jc],[JW,JS,Jb,Jd,Je,Ja,Jc],[JW,Jh,Jb,Jd,Ja,Jg,Jc],[JW,Jh,Jb,Jd,Ja,Jr,Jc],[JW,Jh,Jd,Ja,Jq,Jc],[JW,Jb,Jd,Je,Ja,Ji,Jf],[JW,Jb,Jd,Je,Ja,KD,Jc],[JW,Jb,Jd,Je,Ja,Jn,Jg],[JW,Jb,Jd,Je,Ja,Kk,Jr],[JW,Jb,Jd,Je,Ja,Js,Jc],[JW,Jb,Je,Ja,Jj,Jg,Jc],[J6,Qv,Jd,Je,Ja,Jf,Jc],[J6,Jh,Jd,Ja,Jj,Jf,Jc],[J6,Jh,Jd,Ja,Jf,Jc],[J6,Jb,Jd,Je,Ja,Ji,Jf],[J6,Jb,Je,Ja,Jj,Jg,Jc],[J6,Jb,Je,Ja,Jg,Jc],[Jt,Jb,Jd,Je,Ja,Ji,Jj,Jf],[Jt,Jb,Jd,Je,Ja,Ji,Jf],[Jt,Jd,Je,Ja,Ji,Jj,Jf],[Jt,Jd,Je,Ja,Ji,Jf],[Jt,Jd,Je,Ja,Ji,Jf,Jc],[Jt,Jd,Je,Ja,Jj,Jf,Jc],[Jt,Jd,Je,Ja,Jf,Jc],[JJ,Jb,Jd,Ja,Ji,Jj,Jf],[JJ,Jb,Jd,Ja,Ji,Jf],[JJ,Jb,Jd,Ja,Ji,Jf,Jc],[JJ,Jb,Jd,Ja,Jj,Jf,Jc],[JJ,Jb,Jd,Ja,Jf,Jc],[Km,Jo,Jb,Je,Ja,Jg,Jc],[Km,Jh,Jb,Jd,Ja,Jf,Jc],[Km,Jb,Jd,Je,Ja,Ji,Jf],[Km,Jb,Qj,Je,Ja,Jf,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 667) (nx := stop_x_6) (decHints stop_P 1623 [0x1d01031b2137a3df,0x8c6b51f1b41b0240,0xa23252f1a188b8a1,0x010451f2f0df88b8,0x42f4133f302f0df1,0x21f6ba18c6b294f1,0x8ca19b1460f2b7b1,0x261421f17bf33df1,0x051514528e2df521,0x212a145145023f02,0xb6143017bf33df13,0xad2b01bbf1dfcc0a,0x01d2df2610372df7,0xcc61feb15010290f,0xd2df0707072d2df0,0x40ad1a0f0562f073,0x402b01a0f4ab161f,0x7121c53df30693df,0x73b0f01010162f04,0xb16301fb143df103,0x82f13a8b1df13b62,0x3adf1df13a35bfed,0x7b43ef1df4313a61,0xf6131ff1df61353f,0x1b362b16caf1002d,0xf5f3234d70dffd0b,0x0df4d70dfc0f72f6,0x2b4b2b72b01716d7,0xc63f2b3822df01dd,0x0f1413b171f2b134,0xf1034552df3072fd,0xb1562df3b0162bdb,0x0df44c16163134c3,0xd105b25b0206149e,0x15beb12b992df010,0x171020fd5b74f91f,0xf92df010d4a2df10,0x8fed71fb4f174f2b,0x0f81f14174f174f8,0xdf3262b10d243dfc,0x0df81fd0f3630343,0xdf6790df3bc4f679,0x106c16790df3b850,0xb146c491f2b233df,0x1488f2b433df101a,0xb137b136b3c4f414,0x2b13a243df32b013,0x13471dd2b131310c,0x01a1f0b1353f132b,0xf83bb301060b0101,0xf76fd4f30343090d,0x0df3b3b1fc1f090d,0x02b763090df0b309,0x0df2b186f2b13013,0x73f92f417b0df17b,0x90dfa8f83f36133b,0x2df41072b271bd32,0x06e0f031fc8f0112,0xb31f2d62df1283f1,0xf101515b4101b8fc,0x1a82df4120eb10d1,0x8f1010f0f101e0f0,0x1d1f0106c131035a,0x62b1730443df15cb,0xcb1f0f210023df13,0x2b136b3131393e4f,0x443df213282160b3,0xf32b1310b2191236,0xb73df12953df893d,0x202896f31bd63513,0x21b01b01b20f4f1b,0x20201b0101b04021,0x01021b01b21b2020,0x070207b2f01001f1,0xf105f0201f090f07,0xba1005fab04ab0f4,0xf2b01b2f01b01b01,0x0f2b01f0eb21b0e1,0x67b467b1e1f01013,0x0f15b52121525231,0x735100f5106c15b0,0x1201fb18143df103,0xa5ba05213b62b130,0x5f1a254f1f70f515,0x3abb93f51542f1f3,0x16caf1eb343bba3a,0xa3f521b0fd1b262b,0x5f324a3f51b4ad8f,0x0b3520c0dfd8f56f,0x1b54274f5f22df14,0x032df5a515f1b3f5,0x40a5152b15f57a51,0x4552df34ce8f51b5,0xb353b0122bdbf103,0x172b55b1252b6313,0x25b7682df5b2570f,0x25f02f25b525b51b,0x15215211b5b560df,0x04a2df1017025175,0xf1252bc92df01012,0x14174f1b2b7f1f15,0xb4742a1b12d8f25f,0xf791f9b2df152145,0xe2df1b200f123f70,0x742030df2c45214b,0x202f2c93f7124e8f,0xf32352532352a3f4,0x313df6c62b10243d,0x26c526c4526c02f5,0xf25f536b37343df3,0x850df653b3231c0d,0x13132b1b61c0df3b,0x5415170f5a10ba6f,0x13136b3135351b3f,0xa4310b35131a013b,0x1a6f0b131a13130f,0x3df993df15145f5a,0xf1313913df2b8be0,0x2610b01210320bf8,0x1eb61b63a316341f,0x1274f0a21b203eb3,0xb74f12f1beb1a1b0,0xd0dfc3f632c3f1be,0xb3b3850df3b55f61,0xb311f13431341f81,0xf41412f2b1b101be,0xb13136b31313bb55,0xf3bbb31a13eba1b3,0x6b30d0df65f01311,0x2015212412031213,0x125155b1065f1201,0x252101000fd1f212,0x30bd3f131a232b15,0x030443df10b6b139,0x60b136b30b1362b1,0xd3f365131232b121,0x1ac5f2df0a472df1,0x10d51df101e2df12,0x505e2df5acc51df0,0x23df02d643df0c6f,0xc51df08ce23df12c,0xb393df1fc04cfa01,0x03d51dfd83df081b,0x93df070fc4cf0101,0x19f7b10413cfc6f5,0xf01460df5cfa1313,0x6f08743df049f385,0xf23df101802d08bb,0x7cf0460df39f08c0,0x6071df03f3fe3f03,0xf3771df075f6cf4b,0xf013571df460df09,0x22fa61dfb61df385,0x71df30ec460df9cf,0xf460df871dfec0b1,0xf761df38cfd6f02c,0x1dff61df08df3fe3,0xdfacfecc61df0b27,0x0b0ec29f460dfc71,0x0b04bd71df0b0db0,0xc460dff71dff6f30,0x0ecbcf50ec6e6f3e,0xdf3981dfc03df19f,0x0481df344f0a3a50,0x7f3080fdcfa81df3,0xa50dfd03dfb6f060,0x1df00b581df08b30,0xf0329f027fccf328,0xb017fc81df80f669,0x00b79f6099f304b0,0x1df380f091df89f3,0x80f191df5080f688,0x01d140346a4c7f60,0x13237f6104bc2f1a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Km,Jb,Je,Ja,Jj,Jg,Jc],[Km,Jb,Je,Ja,Jf,Jg,Jc],[Km,Jb,Je,Ja,Jg,Jc],[VI,K0,Jd,Je,Ja,Jf,Jc],[Vd,Kf,Jb,Jd,Ja,Jf,Jc],[Vd,Jh,Jd,Ja,Ju,Jf,Jc],[KE,JE,Jd,Jk,Ja,Jf,Jc],[KE,JE,Jd,Ja,Jf,Jc],[KE,Jb,Jd,Jk,Ja,Jf,Jc],[KE,Jb,Jd,Ja,Jf,Jc],[0x00a000a0f0f0f0f0,Jb,Jd,Ja,Jf,Jc],[Qc,JE,Jd,Je,Jk,Ja,Jf],[Qc,Jb,Jd,Je,Jk,Ja,Jf],[Qc,Jb,Jd,Je,Ja,J1,Jf],[Qc,Xn,Jd,Je,Ja,Jf,Jc],[Jy,Jo,Jh,Jd,Ja,Jf,Jc],[Jy,JC,Jh,Jd,Ja,Jf,Jc],[Jy,JZ,Jh,Jd,Ja,Jc],[Jy,Kb,Jd,Je,Ja,JN,Jc],[Jy,Kb,Jd,Je,Ja,Jg,Jc],[Jy,QN,Jd,Je,Ja,Jf,Jc],[Jy,Kf,Jh,Jd,Ja,Jf,Jc],[Jy,Kf,Jh,Jd,Jf,Jc],[Jy,Jh,Jd,Jk,Ja,Jf,Jc],[Jy,Jh,Jd,Ja,XU,Jc],[Jy,Jh,Jd,Ja,KS,Jf,Jc],[Jy,Jh,Jd,Ja,Jj,Jf,Jc],[Jy,Jh,Jd,Ja,Jf,Jg,Jc],[Jy,Jh,Jd,Ja,Jf,Jr,Jc],[Jy,Jh,Jd,Ja,JN,Jc],[Jy,Jh,Jd,Ja,Jg,Jc],[Jy,Jh,Jd,KS,Jf,Jc],[Jy,KO,Jd,Ja,Jf,Jc],[Jy,Jb,Jd,Je,Jp,Ja,Jg,Jc],[Jy,Jb,Jd,Je,Ja,Ji,Jf],[Jy,Jb,Je,Ja,Jj,Jg,Jc],[Jy,Jb,Je,Ja,KJ,Jc],[JE,JL,Jd,Ja,Jf,Jc],[JE,JZ,Jd,Je,Jk,Ja,Jc],[JE,JZ,Jd,Je,Ja,Jc],[JE,Jh,Jd,Jk,Ja,Jf,Jc],[JE,Jh,Jd,Ja,Jf,Jc],[JE,JP,Jd,Je,Jk,Ja,Jf],[JE,Jd,Je,Jk,Ja,XT,Jc],[JE,Jd,Je,Jk,Ja,KC,Jc],[JE,Jd,Je,Jk,Ja,Jg,Jc],[JE,Jd,Je,Jk,Ju,Jf,Jc],[JE,Jd,Je,Jk,Jj,Jf,Jc],[JE,Jd,Je,Jk,Jf,Jr,Jc],[JE,Jd,Je,Ja,XT,Jc],[JE,Jd,Je,Ja,JH,Jf,Jc],[JE,Jd,Je,Ja,Ju,Jf,Jc],[JE,Jd,Je,Ja,JV,Jf,Jc],[JE,Jd,Je,Ja,Jj,Jf,Jc],[JE,Jd,Je,Ja,Jf,Jg,Jc],[JE,Jd,Je,Ja,Jf,KV,Jc],[JE,Jd,Je,Ja,Jf,Jr,Jc],[JE,Jd,Je,Ja,KC,Jc],[JE,Jd,Je,Ja,Jg,Jc],[JE,Jd,Je,Ju,Jf,Jc],[QF,Jb,Jd,Je,Jp,Ja,Jg,Jc],[VL,Jb,Jd,Je,Ja,Jf,Jc],[VM,Jb,Jd,Je,Ja,Jf,Jc],[VN,Jb,Jd,Je,Ja,Jf,Jc],[VO,Jh,Jd,Ja,Jf,Jc],[0x00f000f000000000,JL,Jb,Jd,Jk,Ja,Jf],[JL,JZ,Jb,Jd,Jk,Ja,Jc],[JL,JZ,Jb,Jd,Ja,Jc],[JL,JP,Jb,Jd,Jk,Ja,Jf],[JL,Jb,Jd,Jk,Ja,Jg,Jc],[JL,Jb,Jd,Jk,Ju,Jf,Jc],[JL,Jb,Jd,Jk,Jj,Jf,Jc],[JL,Jb,Jd,Jk,Jf,Jr,Jc],[JL,Jb,Jd,Ja,JH,Jf,Jc],[JL,Jb,Jd,Ja,Ju,Jf,Jc],[JL,Jb,Jd,Ja,JV,Jf,Jc],[JL,Jb,Jd,Ja,Jj,Jf,Jc],[JL,Jb,Jd,Ja,Jf,Jg,Jc],[JL,Jb,Jd,Ja,Jf,KV,Jc],[JL,Jb,Jd,Ja,Jf,Jr,Jc],[JL,Jb,Jd,Ja,Jg,Jc],[JL,Jd,Ja,JH,Jf,Jc],[Qd,Jh,Jd,Ja,Jf,Jc],[Qd,Jb,Jd,Je,Ja,Jg,Jc],[Ve,Jb,Jd,Je,Ja,Jf,Jc],[Ve,Jb,Jd,Je,Ja,Jg,Jc],[Jx,Jl,Jb,Je,Ja,Jf,Jg,Jc],[Jx,Jl,Jb,Je,Ja,Jg,Jc],[Jx,Jz,Jb,Je,Ja,Jf,Jc],[Jx,Jz,Jb,Je,Ja,Jg,Jc],[Jx,Jh,Jb,Jd,Ja,Jf,Jg,Jc],[Jx,Jh,Jb,Jd,Ja,Jf,Jc],[Jx,Jh,Jb,Jd,Ja,Jg,Jc],[Jx,Jb,Jd,Je,Jp,Ja,Jc],[Jx,Jb,Jd,Je,Ja,Jn,Jc],[Jx,Jb,Jd,Je,Jf,Js,Jc],[Jx,Jb,Jd,Je,Jg,Jr,Jc],[Jx,Jb,Jd,Je,Jg,Js,Jc],[Jx,Jb,Je,Ja,Jj,Jg,Jc],[Jx,Jb,Je,Jj,Jf,Jg,Jc],[Jx,Jb,Je,Jj,Jg,Jc],[KG,Jb,Jd,Je,Ja,Jf,Jc],[KG,Jb,Jd,Je,Ja,Jg,Jc],[J7,Jb,Jd,Je,Ja,Jg,Jc],[Jo,Jl,Jh,Jd,Ja,Jf,Jc],[Jo,Jl,Jb,Je,Ja,Jg,Jc],[Jo,JC,Jh,Jb,Jd,Jf,Jc],[Jo,JC,Jb,Je,Jj,Jf,Jc],[Jo,JQ,Jb,Jd,Je,Jf,Jc],[Jo,JZ,Jh,Jb,Jd,Ja,Jc],[Jo,JZ,Jb,Jd,Je,Jk,Ja],[Jo,JS,Jb,Jd,Je,Jf,Jc],[Jo,Kb,Jb,Jd,Je,Jg,Jc],[Jo,Jh,Jb,Jd,Jk,Ja,Jf],[Jo,Jh,Jb,Jd,Ja,Jf,Jg,Jc],[Jo,Jh,Jb,Jd,Ja,Jg,Jc],[Jo,Jh,Jb,Jd,Jj,Jf,Jc],[Jo,Jh,Jb,Jd,Jf,Jr,Jc],[Jo,Jh,Jd,KP,Ja,Jf,Jc],[Jo,Jh,Jd,Ja,Ju,Jf,Jc],[Jo,Jh,Jd,Ja,Jf,Jq,Jc],[Jo,Jh,Jd,Ju,Jf,Jc],[Jo,0xa0f0a0f0a0a0a0a0,Jb,Jd,Ja,Jf,Jc],[Jo,KO,Jb,Jd,Ja,Jf,Jc],[Jo,K0,Jd,Je,Ju,Jf,Jc],[Jo,Jb,Jd,JX,Je,Jf,Jc],[Jo,Jb,Jd,K4,Je,Jf,Jc],[Jo,Jb,Jd,K5,Je,Jf,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 667) (nx := stop_x_6) (decHints stop_P 1191 [0x62b18b10fb17a3df,0x8a18b12a23037f31,0x8b37f3712104b010,0x7c0df814c2f7c0df,0x503df0703df48413,0xf20fb40454182df2,0xb020501df25b9d2d,0xa9f5b004f5b00af5,0x9f05b55b50b91df5,0xf5b064f50f91df5b,0x5b55b505a9f5b004,0x014f300b0505b9f0,0x03df00b043d00b03,0x703df1b0a23df235,0xc0a0a00f1dfa2043,0x5b4240332df145ba,0x0a0520862df70a02,0x30672df45a572df7,0x82df20572df77b0b,0x250205ba72df5202,0x0e9f5b6c2df52020,0xdf5023f5205b55b5,0xf2026d2df57424a1,0xdf10245f2df01a1d,0x5fcf0a0c9fa402e2,0xa03e2df106e2df51,0xf74545b45bf1f450,0xf0a070545a458e2d,0x9f4f2df3f2df07c6,0x0902020ed447f05c,0x547f6e13df13cf35,0xd23dfa8643dfd9f4,0xa04fcf08c033dfa3,0x0393df140fc4095f,0xb03c9f373df273df,0xdf0295f0450d9fa3,0xf074a1df473df493,0x4b60db5066f45a1d,0x5b7c2df5200b0530,0x2df5205b55b500af,0xdf652514f303509e,0x6cb91df00b54b0b1,0x056c56c54b5e93df,0xc51b1df3057f30db,0x4b04b9a9f03604be,0xbec1b1df69030292,0xdf5050b565253604,0xe93df203204f05b1,0x9b9f014f2424b070,0xc6057f69014f24b0,0x24f34b1df1af090e,0x353da1df51af0ec2,0xdf59565aa1df624f,0x1df50b50b24f0da1,0xdf3054b1df054bf9,0x59f324b9f9f06ea1,0x27b27b1df05d2f64,0xdba5f1bcb54b2af6,0x0ae2df70ac04af65,0x306025030e80df07,0x3e80df00b05356af,0xc1df304b0603067f,0x0f55c1df309af30a,0x29030902a9f03608,0x080f5c1df6903b30,0xdf04f00b65652536,0x20f90df29064f603,0xf203013f2b9f067f,0xf3080f609af69067,0x80f2e2f8c1df7c1d,0xe2f35377f57c1df0,0xbe2f077f59657af6,0x64c1df3058c1df00,0xf23564f04f098af0,0x1df296afac1df65a,0xf52ab2df5f90df9c,0xb5193fbc1df54523,0xb5454bc1df53b407,0x67b2a9b461b607b1,0x1df627d636aaf7b4,0x45b0df430f4061ec,0x45b0df522df9b4dd,0x49b6fc1df5b0df46,0xfbaf69b1083f87f1,0xdf4b109b240b990d,0xdfc5f69b69b61990,0xf46f20197f636990,0x02011bccf4f4ec1d,0x4a492df01b045424,0x7402065f1bbaf41b,0x92df040d42401b04,0xadfc1dfdc1df47b5,0xd1df1c5f41b6d1df,0xf330f37b40d4a8f5,0x5d1df87f69b36234,0x7f3190df9b3190df,0x761eb460439b97fa,0x5f1466b614b5f146,0x6a43037d9ca4614b,0x430f49b653f1434f,0x46a16dda349d1df6,0xdfaaf6dd34f6840a,0xb616d1dfda0df793,0x53fad1df1da0df19,0xda7f642f9bbd1df6,0xf69b16970df9b51b,0x70df9b6970dfed1d,0x970df3269b016369,0xffd1dfdd1df69b16,0xdaf6970df9b6970d,0x7b54046369b1e1df,0x7b16e1df7b430340,0x7e1df1eaf428e1df,0xf501f1df45450e4f,0xdf1407a5f404ae1d,0xe1df03c3bf404222,0xfd427b04272f406a,0xf20be1df240b3040,0x3460604201b024fa,0xbfcb40bf64640b1b,0xf1b5b425ba051bf2,0xb82df142121b04e5,0x40fdd8f41b020425,0xae1df04c82df1c2f,0x2c0f402d5f40b7f4,0x0d5f1b41b240401b,0x0421b4245401b01b,0xe5f2a42a421b201b,0x24a3f2424ce2df24,0x1b0b7fbe1dfe5f24,0x342043421b01b020,0xf2435042af5f691b,43]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Jo,Jb,Jd,Vo,Ja,Jf,Jc],[Jo,Jb,Jd,Kw,Ja,Jf,Jc],[Jo,Jb,Jd,0xf0a0f0a0f0f0f0f0,Ja,Jf,Jc],[Jo,Jb,Jd,Kx,Ja,Jf,Jc],[Jo,Jb,Jd,Je,Jk,Ja,Jg],[Jo,Jb,Jd,Je,Jk,Ju,Jf],[Jo,Jb,Jd,Je,Jk,Jj,Jf],[Jo,Jb,Jd,Je,Jk,Jf,Jr],[Jo,Jb,Jd,Je,Ja,XV,Jf],[Jo,Jb,Jd,Je,Ja,J1,Jf],[Jo,Jb,Jd,Je,Ja,Ji,Jf],[Jo,Jb,Jd,Je,Ja,Jf,Kk],[Jo,Jb,Jd,Je,Ja,Vt,Jc],[Jo,Jb,Jd,Je,Ja,JN,Jc],[Jo,Jb,Jd,Je,JA,Jf,Jc],[Jo,Jb,Jd,Je,Ju,Jg,Jc],[Jo,Jb,Jd,Je,Ji,Jj,Jf],[Jo,Jb,Jd,Je,Jf,KD,Jc],[Jo,Jb,Jd,Je,Jf,Kk,Jr],[Jo,Jb,Jd,Je,Jf,Js,Jc],[Jo,Jb,Jd,Je,KK,Jr,Jc],[Jo,Jb,Jd,Je,Jg,Jr,Jc],[Jo,Jb,Jd,Je,Jg,Js,Jc],[Jo,Jb,Qj,Je,Jj,Jf,Jc],[Jo,Jb,Je,Ja,Jj,Jg,Jc],[Jo,Jb,Je,Jj,Jf,Jg,Jc],[Jo,Jb,Je,Jj,Jg,Jc],[J2,Jb,Jd,Je,Ja,Jf,Jc],[J2,Jb,Jd,Je,Ja,Jg,Jc],[Kv,Jh,Jb,Ja,Jg,Jc],[Kv,Jh,Jd,Ja,Ju,Jf,Jc],[QI,Jb,Jd,Ja,Jf,Jc],[Vg,Jb,Je,Ja,Jg,Jc],[Jl,J8,Je,Ja,Jg,Jc],[Jl,Kf,Jh,Jd,Ja,Jf,Jc],[Jl,Jh,Jb,Ja,Jg,Jc],[Jl,Jh,Jd,K4,Ja,Jf,Jc],[Jl,Jh,Jd,Jk,Ja,Jf,Jc],[Jl,Jh,Jd,Ja,JA,Jf,Jc],[Jl,Jh,Jd,Ja,KS,Jf,Jc],[Jl,Jh,Jd,Ja,Jf,Jr,Jc],[Jl,Jh,XB,Ja,Jf,Jc],[Jl,Jh,Ja,Jf,Jg,Jc],[Jl,Jh,Ja,Jg,Jc],[Jl,JF,Je,Ja,Jg,Jc],[Jl,Jb,K4,Je,Ja,Jg,Jc],[Jl,Jb,Xx,Je,Ja,Jg,Jc],[Jl,Jb,Je,Jp,Ja,Jf,Jg,Jc],[Jl,Jb,Je,Jp,Ja,Jg,Jc],[Jl,Jb,Je,Jk,Ja,Jg,Jc],[Jl,Jb,Je,Ja,JA,Jg,Jc],[Jl,Jb,Je,Ja,Jn,Jg,Jc],[Jl,Jb,Je,Ja,Jg,Jr,Jc],[Jl,Jb,Je,Ja,Jg,Js,Jc],[Jl,Jd,Je,Jk,Ja,JH,Jf,Jc],[QJ,Jb,Jd,Je,Ja,Jf,Jc],[VR,Jb,Jd,Je,Ja,Jf,Jc],[0x22ff22ff00000000,Jb,Jd,Je,Ja,Jf,Jc],[0x22ff22ff22222222,Jb,Jd,Je,Ja,Jf,Jc],[Vi,Jh,Jb,Jd,Ja,Jf,Jc],[Vi,Jb,Je,Ja,Ji,Jj,Jf],[JC,QP,Jh,Jd,Ja,Jf,Jc],[JC,Jh,Jb,Jd,Jk,Jf,Jc],[JC,Jh,Jb,Ja,Jj,Jf,Jc],[JC,Jh,Xo,Jd,Ja,Jf,Jc],[JC,Jh,Jd,Ja,Ju,Jf,Jc],[JC,Jh,Jd,Ja,Jf,Jq,Jc],[JC,KZ,Jb,Jd,Ja,Jf,Jc],[JC,JP,Jb,Jd,Je,Jk,Jf],[JC,Jb,0xb0a0b0a0b0a0b0a0,Jd,Ja,Jf,Jc],[JC,Jb,Jd,Kw,Ja,Jf,Jc],[JC,Jb,Jd,Kx,Ja,Jf,Jc],[JC,Jb,Jd,Je,Jk,Jf,Jq,Jc],[JC,Jb,Jd,Je,Ja,J1,Jf],[JC,Jb,Jd,Je,Ja,JN,Jc],[JC,Jb,Jd,Je,Ja,Q9,Jc],[JC,Jb,Je,Ja,Ji,Jj,Jf],[0x3300333333003300,Jb,Jd,Je,Ja,Jf,Jc],[VT,Jh,Jb,Jd,Ja,Jf,Jc],[QK,Jb,Jd,Je,Ja,J1,Jf],[QK,Jb,Jd,Je,Ja,Jf,Jc],[Ke,Jb,Jd,Je,Jk,Ja,Jf,Jc],[Ke,Jd,Je,Jk,Ja,JH,Jf,Jc],[VV,Jb,Jd,Je,Ja,Jf,Jc],[JQ,Jh,Jd,Ja,Jf,Jc],[JQ,Jb,Jd,Je,Jk,Ja,Jf,Jc],[JQ,Jb,Jd,Je,Jk,Jf,Jc],[JQ,Jb,Je,Ja,Jj,Jf,Jc],[JQ,Jb,Je,Ja,Jg,Jc],[JZ,Jh,Jb,Jd,Jk,Ja,Jc],[JZ,JP,Jb,Jd,Je,Jk,Ja],[JZ,Jd,Je,Jk,Ja,JH,Jc],[VW,Jb,Jd,Je,Ja,Jc],[VX,Jb,Jd,Je,Ja,Jf,Jc],[VY,Jb,Jd,Je,Ja,Jf,Jc],[KN,Jh,Jd,Ja,Jf,Jc],[KN,Jb,Je,Ja,Jg,Jc],[Vj,Jb,Jd,Je,Ja,Jf,Jc],[VZ,Jb,Jd,Je,Ja,Jf,Jc],[JS,Jh,Jb,Jd,Ja,Jf,Jc],[JS,Jb,Jd,Je,Jk,Jf,Jc],[JS,Jb,Je,Ja,Jj,Jf,Jc],[JS,Jb,Je,Ja,Jf,Js,Jc],[JS,Jb,Je,Ja,Jg,Jr,Jc],[JS,Jb,Je,Ja,Jg,Js,Jc],[JS,Jb,Je,Ja,Jg,Jc],[Jz,Kb,Jb,Je,Ja,Jg,Jc],[Jz,J8,Jb,Je,Ja,Jg,Jc],[Jz,Jh,Jb,Ja,Jj,Jf,Jc],[Jz,Jh,Jb,Ja,Jf,Jg,Jc],[Jz,Jh,Jb,Ja,Jg,Jc],[Jz,Jh,Jd,Ja,Ju,Jf,Jc],[Jz,Jh,Jd,Ja,Jf,Jq,Jc],[Jz,Jh,KP,Ja,Jf,Jc],[Jz,Jb,Jd,Je,Ja,J1,Jf],[Jz,Jb,JX,Je,Ja,Jf,Jc],[Jz,Jb,K5,Je,Ja,Jf,Jc],[Jz,Jb,Je,Jp,Ja,Jg,Jc],[Jz,Jb,Je,Ja,Ju,Jg,Jc],[Jz,Jb,Je,Ja,Ji,Jj,Jf],[Jz,Jb,Je,Ja,Jf,Jn,Jg],[Jz,Jb,Je,Ja,Jf,Js,Jc],[Jz,Jb,Je,Ja,Jq,Jg,Jc],[Jz,Jb,Je,Ja,Jn,Jg],[Jz,Jb,Je,Ja,Jg,Jv,Jc],[Jz,Jb,Je,Ja,Jg,Jr,Jc],[Jz,Jb,Je,Ja,Jg,Js,Jc],[V0,Jb,Jd,Je,Ja,Jc],[0x50f050f0f0f0f0f0,Jb,Jd,Ja,Jf,Jc],[Kb,Jb,Jd,Je,Jk,Jg,Jc],[Kb,Jb,Jd,Je,Ja,Ji,Jf],[Kb,Jb,Je,Ja,Jj,Jg,Jc],[V2,Jb,Jd,Je,Ja,Jg,Jc],[Qh,Jb,Jd,Je,Ja,Jg,Jc],[V4,Jb,Jd,Je,Ja,Ji,Jf],[Qv,Jb,Jd,Je,Ja,Ji,Jf],[Qv,Jb,Je,Ja,Jj,Jg,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 667) (nx := stop_x_6) (decHints stop_P 1412 [0x0a0a01b01b07a3df,0x3460a801b01b062a,0xf23d0a346f2f37b4,0x923487b1b92949e5,0x400b46427b1bf2f6,0xb31b3d7b503df1b3,0x42a4c7f0b31b8a81,0xb2a0f1df0a434603,0x0483bfa1f1df040c,0x48a73ffaf20b7f24,0xb40b4604bf60b1b3,0x60b40b0430b46040,0x66b6436b0bf45467,0x1b3b436b0bf4a7b4,0x0df43b1383f0df48,0x6c7f84f2f363433f,0x83f0df48a1ba53df,0x0df8f2fb53dfaaf6,0x3f0df840404d5f3f,0x70df3b104bf84343,0x2dfc70df202df0bc,0x3b100b602df30b40,0xf102df63b2031f30,0xf6502dfc70df302d,0xfb63b636d7f3c70d,0x6bf802df07ea2df0,0x5b40dc1df1e7ff7f,0x50106bf125bb2df1,0x7f63dfc02dfd02df,0x1df732f108f06130,0x104f12df074b74a0,0xac2060616a01df20,0xdf06f50202972df0,0x7bf0707070707fa2,0x52412df504ac4541,0xf3c2df4d2df2c2df,0x50c22dfb22dfac2d,0x2df505404545403f,0xdf549bf5025ac491,0xabf154e2df11b312,0xfabf6f2df5051514,0x505ec1df1612df15,0x2dfc6f7f2df912df,0x2df06f9bf18f0741,0xfe12df8bf112dfc1,0xfae1df03ffc1df71,0xb0fc4061607e0f28,0x2df1404412df040c,0x8f0170df0240cbf0,0x612dfab1b0404061,0x153df40760df317d,0xf253df459f0c63df,0x760df7bf356f463c,0x60df3b64610108bf,0x0414102df016f417,0xff53dfe63dfe53df,0xf03fb43df0bc063d,0x116f04b80607d22d,0x40d0f422df4dd1df,0x4912df0401b40bbf,0x4f073df041622df0,0x738f28f08f054f05,0x22dfd4f416f08060,0x0b5741010bbf87f7,0x1014151515abf2b1,0x6b7101e12df2b417,0x722df1422df4142b,0xcb0410922dfa22df,0x1f22df5402d22df4,0x56048f160cb032df,0x0105b025b0214543,0x02132b31815b2b5b,0xb25b0432df15b014,0x05b040092df5b1d5,0xb410405b0232df5b,0xb2b401402045b1bf,0xcf401042045b42b5,0x7b291f1242145b41,0xbeb232df441f4015,0x3060b023fb0b1b02,0x5b4217b01b014030,0x0232df26c01b0104,0xdf01043137b2034b,0x6c432df017b0a332,0x240240b2a3a315c0,0x23132db532df2014,0x32df61010cb732df,0xbf4b13b0932df408,0xf413db1db0a32dfc,0x2df5af2d32dfe32d,0xf32df1a00b23b0c3,0x240ac2cb70ac2020,0xf70342df7242dfac,0xbe1df40142df042d,0xdf4b13b0042df402,0xf2420240542df742,0x842df2642df0142d,0x3b2242dfa410404b,0x70fc0e0df7742dfa,0x0df7543df832dfcb,0x0e0df1db7342df0e,0x42df542df41442df,0x20210942dffaf408,0x04b2325640402020,0x0a052423026af326,0x0aebdbf13a1a42df,0x5d2df5256c42df16,0x73dfe8fe42df590f,0x1f42df57e42df501,0x2bebf10b10b2b154,0x24203252df61600b,0x1b2b7b2b4010407b,0x21eb352df4452df1,0xdf352df0bb70df0b,0x0b6b852df66b6eb0,0x141a0b4101a0b410,0x7b4101410b40b2b4,0xf0b10b752dfb5f41,0xdf010160f6b1952d,0xdfebf0b4c9c4c5a0,0xb14452df5a0dfe33,0x652df0b5a0df16b0,0xb0bf852df0bb5f41,0x210fbcb348f202b6,0x62df104b6031f103,0x05b1a52df0162531,0x10121b2101210101,0xbbafeb1520e52df5,0x2dfd52df07c2f01c,0x52df0c5f1b52dff5,0x5d52df120102041c,0x2df2010d1f170412,0x30db202051290fe5,0xb310b0262df13060,0x3cc0df3b3200b236,0x0dfb52df63b31f30,0xcc0df062df6010cc,0x0832df10db5639b3,0x2df014b03d52df05,0xeb50b32b3180b126,0x21eb61eb6b0b00b1,0x34b01e52df01b054,0xf86a0df808f2b051,0x1013010c52df6a0d,0x36a0dfa52df362df,0xdf051097f6462df1,0xf131062df4b01f52,0xb18662df362df2ea,0x6b10b162b14ebf16,0xdf316132b16bebf1,0xdf070762df6b1462,0x3df28943dfcb5862,0xb10302080df23062,0xb313203dfdf0df18,0x303df01fb1a62df0,0xf02a62df32310431,0x0bb123530612a43d,0x3df018b18d60b301,0xf018b1b62df61310,0xb13c62df1313ff2d,0x0431020f003df01f,53198402097]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[J8,Jb,Jd,Je,Jp,Ja,Jc],[J8,Jb,Jd,Je,Ja,Jn,Jc],[J8,Jb,Je,Ja,Jj,Jg,Jc],[V5,Jb,Jd,Je,Ja,Jg,Jc],[KY,Jb,Jd,Je,Ja,Ji,Jf],[KY,Jb,Je,Ja,Jj,Jg,Jc],[QN,Jd,Je,Ja,Jf,Jc],[V6,Jb,Jd,Je,Ja,Jf,Jc],[V6,Jb,Jd,Je,Ja,Jg,Jc],[Kf,Jh,Jb,Jd,Ja,Jj,Jf,Jc],[Kf,Jh,Jb,Jd,Ja,Jg,Jc],[QO,Jh,Jb,Jd,Ja,Jj,Jf,Jc],[Ko,Jh,Jb,Jd,Ja,Jg,Jc],[QP,Jh,Jd,Ja,Jf,Jc],[0x88aa88aaaaaaaaaa,Jd,Je,Ja,Jf,Jc],[Vk,Jh,Jd,Ja,Ju,Jf,Jc],[Vk,Jb,Jd,Ja,KS,Jf,Jc],[Xd,Jh,Jb,Jd,Jk,Ja,Jf],[Jh,Qw,Jd,Ja,Jf,Jc],[Jh,JP,Jb,Jd,Jk,Ja,Jf],[Jh,Jb,Jd,JX,Ja,Jf,Jc],[Jh,Jb,Jd,QU,Ja,Jf,Jc],[Jh,Jb,Jd,Qj,Ja,Jf,Jc],[Jh,Jb,Jd,K4,Ja,Jf,Jc],[Jh,Jb,Jd,0xdf00df00df00df00,Ja,Jf,Jc],[Jh,Jb,Jd,XA,Ja,Jf,Jc],[Jh,Jb,Jd,Jp,Ja,Jf,Jg,Jc],[Jh,Jb,Jd,Jp,Ja,Jf,Jc],[Jh,Jb,Jd,Jp,Ja,Jg,Jc],[Jh,Jb,Jd,Jk,Ja,JV,Jf,Jc],[Jh,Jb,Jd,Jk,Ja,Jj,Jf,Jc],[Jh,Jb,Jd,Jk,Ja,Jf,Jg,Jc],[Jh,Jb,Jd,Jk,Ja,Jf,KV,Jc],[Jh,Jb,Jd,Jk,Ja,Jf,Jr,Jc],[Jh,Jb,Jd,Jk,Ja,Jg,Jc],[Jh,Jb,Jd,Jk,Jj,Jf,Jc],[Jh,Jb,Jd,Jk,Jf,Jr,Jc],[Jh,Jb,Jd,Ja,XP,Jf,Jc],[Jh,Jb,Jd,Ja,JA,Jf,Jc],[Jh,Jb,Jd,Ja,Qo,Jf],[Jh,Jb,Jd,Ja,KS,Jg,Jc],[Jh,Jb,Jd,Ja,Ji,Jj,Jf],[Jh,Jb,Jd,Ja,Ji,Jj,Jf,Jc],[Jh,Jb,Jd,Ja,Ji,Jf],[Jh,Jb,Jd,Ja,Ji,Jf,Jc],[Jh,Jb,Jd,Ja,JV,Jf,Jc],[Jh,Jb,Jd,Ja,Jf,KU,Jc],[Jh,Jb,Jd,Ja,Jf,KK,Jc],[Jh,Jb,Jd,Ja,Jf,KD,Jc],[Jh,Jb,Jd,Ja,Jf,Jn,Jg,Jc],[Jh,Jb,Jd,Ja,Jf,Jn,Jc],[Jh,Jb,Jd,Ja,Jf,Kk,Jr,Jc],[Jh,Jb,Jd,Ja,Jf,Kk,Jc],[Jh,Jb,Jd,Ja,Jf,KV,Jc],[Jh,Jb,Jd,Ja,Jf,Js,Jc],[Jh,Jb,Jd,Ja,X8,Jc],[Jh,Jb,Jd,Ja,JN,Jc],[Jh,Jb,Jd,Ja,Qz,Jg,Jc],[Jh,Jb,Jd,Ja,Jn,Jg,Jc],[Jh,Jb,Jd,Ja,Jg,QA,Jc],[Jh,Jb,Jd,Ja,Jg,Jr,Jc],[Jh,Jb,Jd,Ja,Jg,Js,Jc],[Jh,Jb,Ja,Jj,Jf,Jg,Jc],[Jh,Jb,Ja,Jj,Jg,Jc],[Jh,Jd,K2,Ja,Jf,Jc],[Jh,Jd,KP,Jk,Ja,Jf,Jc],[Jh,Jd,Jk,Ja,JH,Jf,Jc],[Jh,Jd,Jk,Ja,Ju,Jf,Jc],[Jh,Jd,Jk,Ja,Jf,Jq,Jc],[Jh,Jd,Jk,Ju,Jf,Jc],[Jh,Jd,Ja,JA,Jf,Jc],[Jh,Jd,Ja,Ju,Jj,Jf,Jc],[Jh,Jd,Ja,Ju,Jg,Jc],[Jh,Jd,Ja,Jj,JT,Jf,Jc],[Jh,Jd,Ja,Jj,Jf,Jq,Jc],[Jh,Jd,Ja,Jf,JN,Jc],[Jh,Jd,Ja,Jf,Q8,Jc],[Jh,Jd,Ja,JN,Jc],[Jh,Jd,Ja,Jq,Jg,Jc],[Jh,Jd,Ja,Jg,Jv,Jc],[KZ,Jb,Jd,Ja,Jj,Jf,Jc],[KZ,Jb,Jd,Ja,Jg,Jc],[QQ,Jb,Jd,Ja,Jg,Jc],[QR,Jb,Jd,Ja,Jj,Jf,Jc],[KO,Jb,Jd,Ja,Jj,Jf,Jc],[KO,Jb,Jd,Ja,Jg,Jc],[J9,Jb,Jd,Je,Ja,Ji,Jf],[J9,Jb,Je,Ja,Jj,Jg,Jc],[J9,Jd,Je,Ja,Ju,Jg,Jc],[K0,Jb,Jd,Je,Jk,Ja,Jf],[K0,Jd,Je,Ja,Ju,Jf,Jc],[0xaa00bb00aa00bb00,Jb,Jd,Je,Ja,Jg,Jc],[Vl,Jb,Jd,Jk,Ja,Jf,Jc],[Vl,Jb,Jd,Ja,Jf,Jc],[Xj,Jb,Jd,Je,Ja,Ji,Jf],[KH,Jb,Jd,Je,Ja,Ji,Jf],[KH,Jb,Je,Ja,Jj,Jg,Jc],[KH,Jb,Je,Ja,Jg,Jc],[KH,Jd,Je,Ja,Ju,Jf,Jc],[KH,Jd,Je,Ja,JT,Jf,Jc],[0xaaaa00aaaaaaaaaa,Jd,Je,Ja,Jf,Jc],[JF,Jb,Je,Ja,Jj,Jg,Jc],[JF,Jd,Je,Ja,Jq,Jg,Jc],[JF,Jd,Je,Ja,Jg,Jv,Jc],[JP,Jb,Jd,Je,Jk,Ja,Jg],[JP,Jb,Jd,Je,Jk,Jj,Jf],[JP,Jb,Jd,Je,Jk,Jf,Jr],[JP,Jb,Jd,Je,Ja,Ji,Jf],[JP,Jb,Jd,Je,Ja,Jf,Jn],[JP,Jb,Jd,Je,Ja,Jf,Kk],[JP,Jb,Jd,Je,Ja,Jf,Js,Jc],[JP,Jb,Jd,Je,Ja,Jn,Jg],[JP,Jb,Jd,Je,Ja,Jg,Jr,Jc],[JP,Jb,Jd,Je,Ja,Jg,Js,Jc],[JP,Jb,Je,Ja,Jj,Jf,Jg,Jc],[JP,Jb,Je,Ja,Jj,Jg,Jc],[JP,Jd,Je,Jk,Ja,JH,Jf],[Jb,0xaaaabbbb00000000,Jd,Je,Ja,Jg,Jc],[Jb,0xaaff88ccaaff88cc,Jd,Je,Ja,Jg,Jc],[Jb,Xm,Jd,Je,Ja,Jg,Jc],[Jb,0xc0f0c0f0f0f0f0f0,Jd,Ja,Jf,Jc],[Jb,Jd,Xp,Je,Ja,Jf,Jc],[Jb,Jd,Xq,Je,Ja,Jf,Jc],[Jb,Jd,Qi,Je,Ja,Jf,Jc],[Jb,Jd,Xr,Je,Ja,Jf,Jc],[Jb,Jd,JX,Je,Jk,Jf,Jc],[Jb,Jd,JX,Je,Ja,Jq,Jc],[Jb,Jd,JX,Je,Ja,Jr,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 667) (nx := stop_x_6) (decHints stop_P 1632 [0x3df40656fab7a3df,0xe62df4ab7a0df6f1,0xcb8723df254f2616,0x1f6a52df05072df0,0x1bb4ef2df01fb10b,0xe62df145130b03df,0x072df1f62df61246,0x632172df03b42572,0xdf61304cf2df08b0,0x0a03df2df0fb1272,0xb01b024272df3601,0x00b0a4b672df77b0,0x0201301b04050404,0x0dfac2772df872df,0x482df125a2df022b,0x12872df020206f02,0xf2d72dfe72df0210,0x82df420721b0df90,0x02112df01802df03,0x4ff72df05082df02,0x25b09050de2df52b,0x25ba201cf5b282df,0x25e80df4204182df,0x23f0202052020240,0x0a20520202425250,0xb9b2df1b012eb121,0xdf01b174f4a2df15,0xb14040682df1b582,0xab040ab01017b04e,0x1010205055b025b0,0xf0612df205a2df10,0xab1061fab05feb2d,0xab882df20200d140,0xb2dfab5b05bab46f,0x5b46f8a2df1b46ff,0xf0dab4202df05b40,0xdf982df2020e7f46,0xdf708bf7bf46ff72,0x47fdb2df4d2f0cb2,0xdf7a0f1c2df0c2df,0x9a2df7a2df46f6a2,0x82df41b52df46fab,0x0733df414302df07,0xaa2df5b52cc2df01,0x2df010833df1d01d,0x1d404ba2df5b52dc,0xf010208c2df20152,0x1df15b2121d2ca2d,0xb192df25f292dfed,0x5b21525152e82df5,0xdf045b2152525152,0x4c2df03f933df533,0xc2dfec2df5c2df07,0xba2df6b2dfaa2df9,0xf1782df01d2da2df,0xf4081f392df4fd1d,0xfbc2df633df0f82d,0xf1d5b0d2df02fc2d,0x192df40da2dfca2d,0xdf5252525201dc3f,0xb24352df192df292,0x2df505240455b425,0xfa2df501bac404ea,0x2df241a1df312df2,0x024b0df09bf42079,0x1692df0532df201b,0x19fa33dfa792df04,0xd2df5cf1bd72df10,0x01d0b2df14c51dfd,0xf1ed2df010d33df1,0xf408b1041d141b2d,0xfb33df892df0772d,0x2df41d1b1c72dfb6,0x39f0bd2df10fcf7d,0x2b2df1db2ffd2df1,0x33df01b11b04b2df,0xf02cd2df8d2df02c,0x1d5b2df3b2df0e2d,0x01021010101b11b0,0x1b52044f106b2df1,0x521b01c92dfbe2df,0xeb102b21bce2df1a,0xb1eb092df401217b,0x0152010ee2df510e,0xf0fe2df2020110f1,0x45b45b2d92df7b2d,0x21011b52510e82df,0x2410101a2df52525,0x0a2125b152515124,0x192df1b140121421,0xdf010a92dfb92df1,0x505723f701b059d2,0x4150102401df0152,0xfad2df28f01882df,0x2f2df1f2df070f2d,0x82dfc52df028b2df,0xf5d1dfe92df76f47,0xc12df1201010f82d,0x2df05018a0df02b0,0xa2df0104d82df198,0x40172babf42152b0,0x292df4141452df42,0xb101a2dfd92df101,0x0171e12df4210142,0x2df4141452df41b2,0x2df3a2dfe92df139,0xaf2df151b10a102a,0xca2df8a2df11b01f,0x2df3b2dfeb21b21b,0x2df40fb7b2df102b,0x082df1e72df01087,0xf2df10c9f8f2df40,0xbf2df1c6fd51df09,0x419a2df7a2df062f,0x0da2dfba2df6d1df,0x2df1b2df2171d5f4,0x51f04b2df5b2df0b,0xf2df0108b2dfc2f4,0x4154f2df3e2df025,0x5b2424202021d020,0xf2bc2df5b010204f,0x025b2044c2df932d,0xdf010102b9f5b242,0x5c2df042df25bdc2,0x0105e5f2425b4204,0x8c2df232df0d2df1,0x22c24500f22c2452,0xbcc2df0a9f24502f,0x025dec2df142df25,0x2dfac972df40e5f2,0x7f2df6f2dfac52b7,0xdfa0ac2df3c2dfa0,0xdf5cb45f4e2df1f1,0xf242df1ac2101001,0xf102dc2df4148f2d,0x6bfac127d2df8d2d,0xdfac21072b0df240,0xd52dfac342df78f2,0x2df5c2df41db2df0,0xad2df86f7b7f40ec,0x242df4af0df21010,0x04fc2df0149f2df1,0x21012dd2dfed2df1,0xd2df414af2df1b4a,0xf0e2df15a212f120,0x2df51a0511b2fd2d,0x0f8e2df3e2df506e,0x04e2dfb3f590f527,0xe2df05a72df6d2df,0x4f2df7e2df332df2,0xc2df570f70a42df5,0x030df240520f1df6,0x42df5af2df90f210,0xfbc1df7e52df90fe,0xdf491f1fb2dfeb2d,0xfee2df2090f408c2,0x40f7f90fd1f1fe2d,0xdf90f271b0df2102,0x90fe42df790f2bf2,0x11c2df0c2dff52df,0x09c2df6e1df7488f,0xf0f12f2df1f2df04,0xcf2df010df2df107,0xf12df041302df2df,0x024041602ef2df07,0x14ff2df010003df1,0xf07203df010303df,0x0b040b041302303d,0x53041020f30403df,0x672df4403df32343,0x5353b0483b040b40,0xc0df83bb4503df24,0x060b3dc0df73013d,0xcf50603df1cf013f,0x8b3460df3501cf51,0x0803df600b962df0,0x431804b903df1313,0xdf0208903df01010,0x1a03dfa010413a03,0x10403409042472df,0x502b5f03df016510,0x3081650372df2b60,0x0606013df3030637,0x560013df60b23023,0x3df6062300b62652,0x621352356b302011,0x21532303067308f0,0x10360b21016b360b,0x72df2b3010300b6a,0x113df32013df3601,0x031f2823232320b0,0x6160402072353063,0xb4503530648f0203,0xdf610b067be33df0,0x03023106b3b7bf33,0x213dfcb0df582df1,0x910b00b032043df6,0x2df230192b143df6,0x63b313df62d0df68,0x3036b3850df343df,0x01b1419b2df2b13b,0xf0b3313df1b213df,13215946029]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[Jb,Jd,JX,Je,Ja,Js,Jc],[Jb,Jd,Qx,Je,Ja,Jr,Jc],[Jb,Jd,Xs,Je,Ja,Jf,Jc],[Jb,Jd,Xu,Je,Ja,Jf,Jc],[Jb,Jd,Xv,Je,Ja,Jf,Jc],[Jb,Jd,K5,Je,Jk,Jf,Jc],[Jb,Jd,Xw,Je,Ja,Jf,Jc],[Jb,Jd,0xdddddd00dddddd00,Je,Ja,Jf,Jc],[Jb,Jd,QW,Je,Jk,Ja,Jf],[Jb,Jd,Vo,Jk,Ja,Jf,Jc],[Jb,Jd,XC,Je,Jk,Ja,Jf],[Jb,Jd,KQ,Jk,Ja,Jf,Jc],[Jb,Jd,Kw,Jk,Ja,Jf,Jc],[Jb,Jd,Kw,Ja,Jj,Jf,Jc],[Jb,Jd,Kw,Ja,Jg,Jc],[Jb,Jd,QX,Ja,Jj,Jf,Jc],[Jb,Jd,0xf0f000f0f0f0f0f0,Ja,Jf,Jc],[Jb,Jd,Kx,Jk,Ja,Jf,Jc],[Jb,Jd,Kx,Ja,Jj,Jf,Jc],[Jb,Jd,Kx,Ja,Jg,Jc],[Jb,Jd,QY,Ja,Jg,Jc],[Jb,Jd,Je,XI,Ja,Jg,Jc],[Jb,Jd,Je,XJ,Ja,Jg,Jc],[Jb,Jd,Je,Ky,Ja,Jg,Jc],[Jb,Jd,Je,Jp,Ja,XX,Jg,Jc],[Jb,Jd,Je,Jp,Ja,Ju,Jg,Jc],[Jb,Jd,Je,Jp,Ja,Jf,Js,Jc],[Jb,Jd,Je,Jp,Ja,Jq,Jg,Jc],[Jb,Jd,Je,Jp,Ja,Jq,Jc],[Jb,Jd,Je,Jp,Ja,Jg,Jv,Jc],[Jb,Jd,Je,Jp,Ja,Jg,Jr,Jc],[Jb,Jd,Je,Jp,Ja,Jg,Js,Jc],[Jb,Jd,Je,Jp,Ja,Jv,Jc],[Jb,Jd,Je,Jp,Ja,Js,Jc],[Jb,Jd,Je,Jp,Jf,Js,Jc],[Jb,Jd,Je,Jp,Jg,Jr,Jc],[Jb,Jd,Je,Jp,Jg,Js,Jc],[Jb,Jd,Je,Kp,Ja,Jf,Jg,Jc],[Jb,Jd,Je,Kp,Ja,Jg,Jc],[Jb,Jd,Je,KI,Ja,Jf,Jc],[Jb,Jd,Je,KI,Ja,Jg,Jc],[Jb,Jd,Je,QZ,Ja,Jf,Jg,Jc],[Jb,Jd,Je,QZ,Ja,Jg,Jc],[Jb,Jd,Je,XK,Ja,Jg,Jc],[Jb,Jd,Je,Jk,Ja,Kz,Jf,Jc],[Jb,Jd,Je,Jk,Ja,JA,Jf,Jc],[Jb,Jd,Je,Jk,Ja,J1,Jf],[Jb,Jd,Je,Jk,Ja,JH,Jg,Jc],[Jb,Jd,Je,Jk,Ja,Vs,Jf],[Jb,Jd,Je,Jk,Ja,Ju,Jg,Jc],[Jb,Jd,Je,Jk,Ja,Jf,Vu],[Jb,Jd,Je,Jk,Ja,Jf,Jn],[Jb,Jd,Je,Jk,Ja,Jf,Js,Jc],[Jb,Jd,Je,Jk,Ja,JN,Jc],[Jb,Jd,Je,Jk,Ja,KC,Jc],[Jb,Jd,Je,Jk,Ja,Jq,Jg,Jc],[Jb,Jd,Je,Jk,Ja,Jn,Jg],[Jb,Jd,Je,Jk,Ja,Jg,Jv,Jc],[Jb,Jd,Je,Jk,Ja,Jg,Jr,Jc],[Jb,Jd,Je,Jk,Ja,Jg,Js,Jc],[Jb,Jd,Je,Jk,JA,Jf,Jc],[Jb,Jd,Je,Jk,JH,Jj,Jf,Jc],[Jb,Jd,Je,Jk,Ju,JV,Jf,Jc],[Jb,Jd,Je,Jk,Ju,Jj,Jf,Jc],[Jb,Jd,Je,Jk,Ju,Jg,Jc],[Jb,Jd,Je,Jk,Jj,JT,Jf,Jc],[Jb,Jd,Je,Jk,Jj,Jf,Jq,Jc],[Jb,Jd,Je,Jk,Jj,Jf,Jr,Jc],[Jb,Jd,Je,Jk,Jj,Jf,Js,Jc],[Jb,Jd,Je,Jk,Jf,KD,Jc],[Jb,Jd,Je,Jk,Jf,Jr,Js,Jc],[Jb,Jd,Je,Jk,Jf,Js,Jc],[Jb,Jd,Je,Jk,Jg,Jr,Jc],[Jb,Jd,Je,Jk,Jg,Js,Jc],[Jb,Jd,Je,Ja,Kq,Jf,Jg,Jc],[Jb,Jd,Je,Ja,Kq,Jf,Jc],[Jb,Jd,Je,Ja,Kq,Jg,Jc],[Jb,Jd,Je,Ja,KR,Jf,Jc],[Jb,Jd,Je,Ja,KR,Jg,Jc],[Jb,Jd,Je,Ja,Q0,Jf,Jg,Jc],[Jb,Jd,Je,Ja,Q0,Jf,Jc],[Jb,Jd,Je,Ja,Q0,Jg,Jc],[Jb,Jd,Je,Ja,XM,Jg,Jc],[Jb,Jd,Je,Ja,XR,Jf,Jc],[Jb,Jd,Je,Ja,Kz,Jf,Jc],[Jb,Jd,Je,Ja,XS,Jf,Jc],[Jb,Jd,Je,Ja,Q3,Jf,Jc],[Jb,Jd,Je,Ja,KA,Jf,Jc],[Jb,Jd,Je,Ja,KA,Jg,Jc],[Jb,Jd,Je,Ja,KA,Jc],[Jb,Jd,Je,Ja,K6,Jg,Jc],[Jb,Jd,Je,Ja,0xffaacc88ffaacc88,Jg,Jc],[Jb,Jd,Je,Ja,0xffaaff00ffaaffaa,Jf,Jc],[Jb,Jd,Je,Ja,Ki,Jf,Jc],[Jb,Jd,Je,Ja,Ki,Jg,Jc],[Jb,Jd,Je,Ja,J1,Jj,Jf],[Jb,Jd,Je,Ja,J1,Jg],[Jb,Jd,Je,Ja,J1,Jg,Jc],[Jb,Jd,Je,Ja,Vs,Jg,Jc],[Jb,Jd,Je,Ja,Ju,Ji,Jf],[Jb,Jd,Je,Ja,Ju,Ji,Jf,Jc],[Jb,Jd,Je,Ja,Ju,Jn,Jg,Jc],[Jb,Jd,Je,Ja,Qy,Jf,Jc],[Jb,Jd,Je,Ja,X0,Jf,Jc],[Jb,Jd,Je,Ja,Ji,JM,Jf],[Jb,Jd,Je,Ja,Ji,JM,Jf,Jc],[Jb,Jd,Je,Ja,Ji,JT,Jf],[Jb,Jd,Je,Ja,Ji,JT,Jf,Jc],[Jb,Jd,Je,Ja,Ji,Jf,Jq],[Jb,Jd,Je,Ja,Ji,Jf,Jq,Jc],[Jb,Jd,Je,Ja,Ji,Jf,Jr],[Jb,Jd,Je,Ja,Ji,Jf,VA],[Jb,Jd,Je,Ja,Ji,Jf,Js],[Jb,Jd,Je,Ja,Ji,Jf,Js,Jc],[Jb,Jd,Je,Ja,Jj,Q5,Jf],[Jb,Jd,Je,Ja,Jj,X5,Jf],[Jb,Jd,Je,Ja,Jj,Jf,JR],[Jb,Jd,Je,Ja,Jj,K8,Jc],[Jb,Jd,Je,Ja,Jj,JN,Jc],[Jb,Jd,Je,Ja,Q5,Jf],[Jb,Jd,Je,Ja,Jf,0xffff003300000000,Jc],[Jb,Jd,Je,Ja,Jf,0xffff0033ffff0000,Jc],[Jb,Jd,Je,Ja,Jf,0xffff330000000000,Jc],[Jb,Jd,Je,Ja,Jf,0xffff3300ffff0000,Jc],[Jb,Jd,Je,Ja,Jf,Jn,Js,Jc],[Jb,Jd,Je,Ja,Jf,Jg,JR],[Jb,Jd,Je,Ja,Jf,Jg,Vz,Jc],[Jb,Jd,Je,Ja,Jf,Ka,Jc],[Jb,Jd,Je,Ja,Jf,Kr,Jc],[Jb,Jd,Je,Ja,Jf,0xffffccffcccccccc,Jc],[Jb,Jd,Je,Ja,Jf,0xffffccffffff0000,Jc],[Jb,Jd,Je,Ja,Jf,Yd,Jc],[Jb,Jd,Je,Ja,Jf,0xffffdd00ffffdd00,Jc],[Jb,Jd,Je,Ja,Jf,Yf,Jc],[Jb,Jd,Je,Ja,Jf,Kk,Js,Jc],[Jb,Jd,Je,Ja,Jf,Jr,JR],[Jb,Jd,Je,Ja,Jf,Yg,Jc],[Jb,Jd,Je,Ja,Jf,JR],[Jb,Jd,Je,Ja,Jf,JR,Js],[Jb,Jd,Je,Ja,Jf,JR,Js,Jc],[Jb,Jd,Je,Ja,Jf,JR,Jc],[Jb,Jd,Je,Ja,Jf,0xffffffcccccccccc,Jc],[Jb,Jd,Je,Ja,Jf,Vz,Jc],[Jb,Jd,Je,Ja,Jf,VA,Jc],[Jb,Jd,Je,Ja,Jf,VB,Jc],[Jb,Jd,Je,Ja,K8,Jc],[Jb,Jd,Je,Ja,Vt,Jc],[Jb,Jd,Je,Ja,JN,Jg,Jc],[Jb,Jd,Je,Ja,JN,Ka,Jc],[Jb,Jd,Je,Ja,JN,Jr,Jc],[Jb,Jd,Je,Ja,KC,Jc],[Jb,Jd,Je,Ja,X9,Jc],[Jb,Jd,Je,Ja,KU,Jq,Jc],[Jb,Jd,Je,Ja,KU,Jg,Jc],[Jb,Jd,Je,Ja,KU,Jr,Jc],[Jb,Jd,Je,Ja,KK,Jq,Jc],[Jb,Jd,Je,Ja,KK,Jg,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 667) (nx := stop_x_6) (decHints stop_P 1479 [0x36b3552df417a3df,0x543df60b020b13b1,0x150454ab2df50b02,0x2302602843df6025,0x902420080df943df,0x0b2b5210a43df1cb,0xbc02dfb43df50482,0x4f00b20242452020,0x202425b564f05206,0xdf010c43df1425b5,0x1513df02c43df613,0x813df010d43df104,0x10e43df142452029,0x3df02e43dfb13df0,0x13df02f43df041a1,0x03230b73df32041c,0x403530d73df35342,0x10590df782df16f3,0x0df3bd13df603073,0xdf0b053df3037359,0xf639b3590df03590,0x3df632df3141cb2d,0x01db2df3b3400d41,0xdf0d513df442df31,0xf3b65bf1a3b348b1,0xdff42df310abeb2d,0x301df4315030da13,0x46c653df4abfb2df,0x10ab0c2df402df6c,0xf1df0dc13dff42df,0x414c0b6130f3b31b,0x3b61df1df0b61413,0x0dfab1c2df0b0df4,0x1062df753df4ab0b,0x502dfd13df4af1df,0xf4343853df4bb37b,0x450df62b1463ef1d,0x1eb6ff1df1641f0b,0x36162b652df0b62b,0x6652df1450df62b1,0x20b10136002df161,0xdf122df3b319b39b,0x23df1010f80dfa82,0x73df3f80dfd62df0,0x3f80df0b953df30b,0x0dfb82df3b313430,0xfa53df3b26401077,0xdf3b64603b06770d,0x010770dfc82df222,0x53df3b0676770df4,0x3b6463b06770df6b,0xdf3073014ab15101,0x701046b0df305c53,0x3df30d73df3ec0df,0xdf13403ec0df0bd5,0x404be53df3b042c2,0x40af53df3b03c2df,0x30b267f323214f32,0x0d50df4c2dfd22df,0x2df163df0cf13b32,0x2df03232034b02a3,0xdf363df2d13b015c,0x0b23520344b02542,0x1df303870dfe82df,0x563df306123df2aa,0x423df0b8c607af30,0xdf0639b1e2fa24f4,0xdf0a56c54b76c6c2,0x6c54b5e93df6c7c2,0x3df41018c2df56c5,0x6c26c5134b024566,0xff82dfbbf123df83,0x0323dff9f303870d,0x83df3870df6223df,0x0df8af3068763dfc,0xdf523df63621f387,0x0245863df01019c2,0xf9e1df231d13df4b,0xbda1df103223dfc4,0x32377f2b0b963df6,0xba63df6bea1df134,0xf03439b34c1df7b0,0x04b063df50dbac2d,0xdb0890dfbc2df454,0x34b04163dfcbf3b3,0x263df642dfcc2df0,0x2df3b0dc2df2d02d,0x22d034b04363df74,0xdf2263df030ec2df,0xf092f244b022d842,0x742df3bfc2df323d,0xdf0302d4b04463df,0x255f4b04663df0d2,0x63df2630b963df03,0x92df036b639b40ba,0x0b6b66b626fc0df0,0x0df192df2632e1df,0xb6160df0b6b626b7,0x2df56b63b3e1df66,0x0b656b6266c0df29,0x6266b6160df852df,0x92df422df423df63,0xb70df6b626b70df3,0x160df852df752df6,0x523df634e1df66b6,0xf06ab121a1d2df6b,0x93df43d2df052d2d,0x492df04130105026,0xa70df9b3010a70df,0x0df592df522df30b,0xdf3a70df9b3010a7,0xf0bad0df0b9b2793,0x39b21a69b69ba70d,0x2893df7b40b7b1b0,0xb3212329b37b0b9b,0x0b0d63df5db3db09,0x63df5db4db4d2df0,0xfa45d2dff63df50e,0x463ab0aba545173d,0x3430576273df035f,0x473df373df082f46,0x104bb7b7082f4607,0x64f13df6162df7b2,0x1b8f723df3061404,0x0101216416167616,0xf016014c174823df,0x86573dfa3a31923d,0x40df601df1db7a02,0x01df2732df573dfc,0x32df2030db376136,0xa063262df2c40df8,0xdfa107413f32df20,0x3df673dfa7cf47d2,0xdf102d281dfa8b61,0xd04b0773df3b08d2,0xdfdb0ad2df103042,0x8f23323df4b01942,0x35103b73df232039,0xd1b23df51bd73df5,0xff3fe3f134bd2df8,0xd713df1ccf8de73d,0x3b308dcd2df1ec48,0xdfa1034b02f73df1,0xdf083df2b85f4dd2,0xdf102d8b813df481,0xb02b183df43b0ed2,0xbfd2df2b103042d8,0x69f283df2b071df1,0x91df1311b8bb13df,0x4b0383df4b0e2df8,0xdf10b10311b51312,0x3df62b610b10b783,0x3df2b171df40b188,0xf12791df1a607fa8,0x6881dfab83df0be6,0x1083d83dfa310323,0x10b12183e83df2b3,0xdf036b8c313293df,0x23df010393df11e2,0xf010393df12e2dfe,0x6a1aeb593df5033d,0x360b1610b41f0beb,0x78f8c78f2b1033b1,0x02b43460b616141f,0xdf0213415013e2df,0x3b6233dfe70df992,0x41f3b10be70df3b3,0x3b41f3b10b16163b,0x33df011b010b2b56,0xf50b2b1b230360b1,0x2df21f1cb57b4e2d,0x0b21f78f9d131ba9,0x16b360b6b36141f4,0xf36b301021fb92df,0x0ba478f131310b21,0x32b0b18c0b2b138c,0xdf50a5e2df068c61,0xe2df0416c75016e2,0x8e2df5416c415017,0x054b9e2df51517b7,0x521be2df207ae2df,0x3b02c0dfc92df51b,0x63b2c0dfdbf60352,0x254ce2df50b9231b,0x03b2bc42df6062b1,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[Jb,Jd,Je,Ja,KK,Jr,Jc],[Jb,Jd,Je,Ja,Q9,Jc],[Jb,Jd,Je,Ja,Yb,Jg,Jc],[Jb,Jd,Je,Ja,Vu,Jg,Jc],[Jb,Jd,Je,Ja,Vv,Jg,Jc],[Jb,Jd,Je,Ja,Jq,Jn,Jg,Jc],[Jb,Jd,Je,Ja,Jq,Jn,Jc],[Jb,Jd,Je,Ja,Jn,Jg,Vy,Jc],[Jb,Jd,Je,Ja,Jn,Jg,Jv,Jc],[Jb,Jd,Je,Ja,Jn,Jg,Jr,Jc],[Jb,Jd,Je,Ja,Jn,Jg,Js,Jc],[Jb,Jd,Je,Ja,Jn,Jv,Jc],[Jb,Jd,Je,Ja,Jn,Jr,Jc],[Jb,Jd,Je,Ja,Jn,Js,Jc],[Jb,Jd,Je,Ja,Jg,Ka,Jc],[Jb,Jd,Je,Ja,Jg,Kr,Jc],[Jb,Jd,Je,Ja,Jg,Yd,Jc],[Jb,Jd,Je,Ja,Jg,Vw,Jc],[Jb,Jd,Je,Ja,Jg,Yf,Jc],[Jb,Jd,Je,Ja,Jg,QB],[Jb,Jd,Je,Ja,Jg,QB,Jc],[Jb,Jd,Je,Ja,Jg,0xffffeeeeffffcccc,Jc],[Jb,Jd,Je,Ja,Jg,Kk,Jr,Jc],[Jb,Jd,Je,Ja,Jg,Kk,Jc],[Jb,Jd,Je,Ja,Jg,KV,Jc],[Jb,Jd,Je,Ja,Jg,JR],[Jb,Jd,Je,Ja,Jg,JR,Js],[Jb,Jd,Je,Ja,Jg,JR,Js,Jc],[Jb,Jd,Je,Ja,Jg,JR,Jc],[Jb,Jd,Je,Ja,Jg,Vz,Jc],[Jb,Jd,Je,Ja,Jg,VB,Jc],[Jb,Jd,Je,Ja,Ka,Jc],[Jb,Jd,Jk,Ja,JU,Jf,Jc],[Jb,Jd,Ja,JU,Jf,Jc],[Jb,JX,Je,Ja,Jg,Jc],[Jb,Qx,Je,Ja,Jg,Jc],[Jb,K2,Je,Ja,Jj,Jf,Jc],[Jb,QU,Je,Ja,Jj,Jf,Jc],[Jb,Qj,Je,Ja,Jj,Jf,Jc],[Jb,K5,Je,Ja,Jg,Jc],[Jb,QW,Je,Ja,Jg,Jc],[Jb,Xy,Je,Ja,Jg,Jc],[Jb,Vp,Je,Ja,Jf,Jg,Jc],[Jb,Vp,Je,Ja,Jg,Jc],[Jb,Je,Jp,Ja,Qp,Jg,Jc],[Jb,Je,Jp,Ja,Jj,Jf,Jg,Jc],[Jb,Je,Jp,Ja,Jj,Jg,Jc],[Jb,Je,Jp,Jj,Jf,Jg,Jc],[Jb,Je,Jp,Jj,Jf,Jc],[Jb,Je,Jp,Jj,Jg,Jc],[Jb,Je,Jk,Ja,JV,Jg,Jc],[Jb,Je,Jk,Ja,Jj,Jf,Jg,Jc],[Jb,Je,Jk,Ja,Jj,Jg,Jc],[Jb,Je,Jk,Jj,Jf,Jg,Jc],[Jb,Je,Jk,Jj,Jg,Jc],[Jb,Je,Ja,JA,Jf,Jg,Jc],[Jb,Je,Ja,JA,Jg,Jc],[Jb,Je,Ja,Ju,Jj,Jg,Jc],[Jb,Je,Ja,Qp,Jj,Jg,Jc],[Jb,Je,Ja,Qy,Jf,Jc],[Jb,Je,Ja,Ji,Jj,Jf,Jg],[Jb,Je,Ja,Ji,Jj,Jf,Jg,Jc],[Jb,Je,Ja,Ji,Jj,Jg],[Jb,Je,Ja,Ji,Jj,Jg,Jc],[Jb,Je,Ja,Ji,Jf,Jg],[Jb,Je,Ja,Ji,Jf,Jg,Jc],[Jb,Je,Ja,Ji,Jg],[Jb,Je,Ja,Ji,Jg,Jc],[Jb,Je,Ja,JV,Jf,Jg,Jc],[Jb,Je,Ja,JV,Jg,Jc],[Jb,Je,Ja,Jj,JT,Jg,Jc],[Jb,Je,Ja,Jj,Jf,KD,Jc],[Jb,Je,Ja,Jj,Jf,Jn,Jg,Jc],[Jb,Je,Ja,Jj,Jf,Jn,Jc],[Jb,Je,Ja,Jj,Jq,Jg,Jc],[Jb,Je,Ja,Jj,Jn,Jg,Jc],[Jb,Je,Ja,Jj,Jg,Jv,Jc],[Jb,Je,Ja,Jj,Jg,Jr,Jc],[Jb,Je,Ja,Jj,Jg,Js,Jc],[Jd,KQ,Jk,Ja,JH,Jf,Jc],[Jd,Je,Jk,Ja,J1,JH,Jf],[Jd,Je,Jk,Ja,JH,Jg,Jc],[Jd,Je,Jk,JH,Jj,Jf,Jc],[Jd,Je,Jk,JH,Jf,Jr,Jc],[Jd,Je,Ja,JH,JV,Jf,Jc],[Jd,Je,Ja,JH,Jj,Jf,Jc],[Jd,Je,Ja,JH,Jf,KV,Jc],[Jd,Je,Ja,JH,Jg,Jc],[Jd,Je,Ja,Ji,Jj,JM,Jf],[Jd,Je,Ja,Ji,JM,Jf],[Jd,Je,Ja,Ji,JM,Jf,Jc],[Jd,Je,Ja,Jj,JM,Jf,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 667) (nx := stop_x_6) (decHints stop_P 1344 [0xe2df00b00b17a3df,0x30950df50304545d,0xee2df65341501cb6,0xdffe2df21034b015,0x20123df6c524bf83,0x0150260f2df38f10,0x4b015cb1f2df034b,0x10b16b33b160b031,0x93df062f2df033b6,0xfd13df2362df4b50,0x0210223df7e1dfc1,0xb36b324c0dfd92df,0xf722df6b423df0b6,0x0df6b32390dfe92d,0x3636b462df30b339,0x3f2df06b33b523df,0x3071341e13df0501,0xfe70dff92df822df,0x3e70df3b33b6433d,0x70df562dfdbf3b06,0xb2bc42df62b13b3e,0x6b0df26b0df2b163,0x1031bf623df6132b,0xf7333df01040502b,0xf2193df950dfae0d,0x13ae0dfd42df950d,0xdf0950df50230134,0x076130501cb63662,0xc0df1a2df510360b,0x78febf6356b30103,0x2df62b1633c0df0b,0x22df78f606132b25,0x43f13142a2df21f9,0x78f8c293df78f21f,0x7b16341321f052df,0x16b3613952df2b41,0xdfa22df36b36140b,0x21f16b301021f3a2,0xf0b78febf0b6b0b3,0x36ba7b46321f762d,0xb1321f34367b0b4c,0x621f6132b252df62,0x3df05393df4f2df0,0x0af5bb22df2041e1,0x33df5b733df025b2,0xb25b20fbf2533df6,0x833df0e9fc22df25,0x0df10101933df25b,0xdf13b311b4a2df4a,0xf043df30cbb0c4a0,0xfa1243df34a0dfdb,0x22b3bf5f343df3ca,0xf0443df2613272af,0x10393df1243b5f2d,0x733b049014643df0,0x8f843df37020f020,0xbf943df341302b44,0x54fa5fd02df08102,0x7c4afb43df043430,0x3020801b51b04130,0x513690df6a2df041,0x0f303690dfab59f3,0x6eb1ebdd0c63dd63,0xf13010150df7a2df,0x40c3150df43cf3d9,0xf36334f63853df13,0x50df616162b1353d,0x0df653df198a2df1,0xf90c9150df13b345,0x3b853df450df602d,0xdf150df652f453df,0xf753df7b1df139a2,0xaf3150df13b3e62d,0xf053df37d34f60c3,0xf3b450df853df1d7,0x0dfaa2df633f553d,0xf57f300a3df31068,0x9af3680df830263d,0x165c2365c60680df,0xdf3a1307c1dfa1af,0x60dfba2df3636963,0x4b1df301a3df3106,0x3660df83030363df,0xdaf130660df8c1df,0x835c2f2f36a63df3,0x663df6660dfca2df,0x3df6960660df6860,0x0df563df686363a6,0x3df163df0da2df66,0x03463df061b1dff9,0x60df8013df6863df,0x1df053df605c1df6,0x85c6a63df38f2f1e,0x06a5a6f2df5763df,0x7f2dfc80dffa2df5,0x4dbcb0404fc40fc0,0xf63f4253df0c80df,0xdf3bf40063dff53d,0xfcb30fa2f456fb63,0x1c8f073dfa5fd63d,0xfa3ba03df48f2dfa,0xfc4363df10fbc43d,0x773df181573df310,0x1df6303dd2b673df,0x4fa73df323bb31ad,0xf1873dfc73df2929,0x453df1a6a81dfa22,0x1fa83df18c0ba138,0x3a13689faf6f18c1,0xb2df8b38a86b83df,0xf9cf49f2a3df1340,0x62df4cf083df903d,0x1553df385cdcf8bc,0xdf491df138bd1df4,0x2df8ca1fa83dfa73,0xdf306a3df3108b1b,0xf38b1830183dff71,0xf14bf35c688b091d,0x1837f386b83df3ec,0x3a3df161b2b2df8b,0xe1f283df8cacf6cf,0x83df8c0bc81df8b1,0x8f883df8c616a6f7,0xf056068b3b2df86f,0x670b8b560686383d,0xdf4b2df8bd3f688c,0xa62df95f673df403,0xf4a3dfe73df803df,0x03dfb62dfc71df75,0x7ff62dfb0f583dff,0x1fa83df353df85c1,0x983df973df9d1dfa,0x05b2df8b591dfa4f,0xa3dff73df03773df,0x683df03bcfd71df5,0x9f8b272df8113df6,0x5c6b83df38191df7,0xdf37f82654f3c7f8,0x23216162b196f483,0x106b2df680df68b1,0x6138680df8101010,0xdfa1c83df85c2173,0x10fbd43dfa3b19f2,0x3df183df104463df,0x86349481e83df308,0xf83dfa90df7b2df1,0x563df393a90df80b,0x43df2b4af2df2b18,0x4663df653df14fbe,0x283df383df1bb515,0x0df8b2dff83df103,0x072df093df3010a9,0x6aaf053df3a90df8,0x232354f763df3a7f,0xf2df2b1010483df3,0x3df14fbf43df2b1b,0x3df8e1dfd53df475,0x683df15d73df1286,0x193df3093df583df,0x1217963df491a181,0xf1a1039c4783df0b,0x1bb4a63df7d4853d,0xf313a83dfb83df42,0xb93df5b01481293d,0xf5b24a93dfc32df2,0xf323242025b20204,0x50df2314f2329c1d,0xff93df3db0a3df3d,0x3d50df0b0cf2d32d,0x0d50dfa93dfac1df,0xdf69e32df63b3626,0x90dfb93df30cff93,0x20b526db63b32308,0xf131010b0a3df10b,0x90df141a3df1db0c,0xdf21926db0cf1618,0x0dfdb71a3dfdbd50,0x46734134d50df7d5,0x13db1618d32a3df1,0xf8d4a3df3a3df0cf,0xfece3f1b3c93df27,0x99f38d5a3df616f3,0x10b63b6038dd93df,0xdb8d1648d0b6a3df,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 800 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[Kl,Jb,Jd,Je,Ja,Jj,Jf],[QC,Jb,Jd,Je,Ja,Jf,Jr,Jc],[QC,Jb,Jd,Je,Ja,Jf,Jc],[KL,JW,Jb,Jd,Je,Ja,Jf,Jc],[KL,Jo,Jb,Jd,Je,Ja,Jf,Jc],[KL,Jb,Jd,Je,Ja,Jf,Jr,Jc],[KL,Jb,Jd,Je,Ja,Jf,Jc],[JY,Jb,Jd,Je,Ja,Jf,Jg,Jc],[JY,Jb,Jd,Je,Ja,Jf,Jc],[JY,Jb,Jd,Je,Ja,Jg,Jc],[JB,Jb,Jd,Je,Ja,Jf,Jg,Jc],[JB,Jb,Jd,Je,Ja,Jf,Jc],[JB,Jb,Jd,Je,Ja,Jg,Jc],[JO,JW,Jb,Jd,Je,Ja,Jf,Jc],[JO,Jb,Jd,Je,Ja,Jf,Jg,Jc],[JO,Jb,Jd,Je,Ja,Jf,Jc],[JO,Jb,Jd,Je,Ja,Jg,Jc],[0x0000a0a00000a0a0,Jh,Jb,Jd,Ja,Jf,Jc],[0x0000aa000000aa00,Jb,Jd,Je,Ja,Jf,Jc],[0x0000aaaa00000000,Jb,Jd,Je,Ja,Jf,Jc],[JG,Jo,Jb,Jd,Je,Ja,Jf,Jc],[JG,JC,Jb,Jd,Je,Ja,Jf,Jc],[JG,Jh,Jd,Ja,Jf,Jc],[JG,Jb,Jd,Je,Jk,Ja,Jf,Jc],[JG,Jb,Jd,Je,Ja,Jj,Jf,Jc],[JG,Jb,Jd,Je,Ja,Jg,Jc],[K9,JW,Jb,Jd,Je,Ja,Jf,Jc],[K9,Jb,Jd,Je,Ja,Jf,Jc],[Jw,Jy,Jb,Jd,Je,Ja,Jf,Jc],[Jw,Jo,Jb,Jd,Je,Ja,Jf,Jc],[Jw,Jo,Jb,Jd,Je,Jf,Jc],[Jw,Jl,Jb,Jd,Je,Ja,Jf,Jc],[Jw,Jz,Jb,Jd,Je,Ja,Jf,Jc],[Jw,Jh,Jb,Jd,Ja,Jf,Jc],[Jw,Qw,Jb,Jd,Je,Ja,Jf,Jc],[Jw,JP,Jb,Jd,Je,Ja,Jf,Jc],[Jw,Jb,Jd,JX,Je,Ja,Jf,Jc],[Jw,Jb,Jd,Je,Jk,Jf,Jc],[Jw,Jb,Jd,Je,Ja,Jj,Jf,Jc],[Jw,Jb,Jd,Je,Ja,Jf,KU,Jc],[Jw,Jb,Jd,Je,Ja,Jq,Jc],[Jw,Jb,Jd,Je,Ja,Jg,Jc],[Jw,Jb,Jd,Je,Ja,Jr,Jc],[J5,Jb,Jd,Je,Ja,Jj,Jf,Jc],[J5,Jb,Jd,Je,Ja,Jf,Jc],[JW,JC,Jb,Jd,Je,Ja,Jf,Jc],[JW,Jh,Jb,Jd,Ja,Jf,Jc],[JW,Jb,Jd,Je,Ja,Jj,Jf,Jc],[JW,Jb,Jd,Je,Ja,Jq,Jc],[JW,Jb,Jd,Je,Ja,Jg,Jc],[JW,Jb,Jd,Je,Ja,Jr,Jc],[J6,Jb,Jd,Je,Ja,Jj,Jf,Jc],[J6,Jb,Jd,Je,Ja,Jf,Jc],[Km,Jo,Jb,Jd,Je,Ja,Jf,Jc],[Km,Jb,Jd,Je,Ja,Jj,Jf,Jc],[Km,Jb,Jd,Je,Ja,Jf,Jc],[VI,Jo,Jb,Jd,Je,Ja,Jf,Jc],[Vd,Jh,Jb,Jd,Ja,Jf,Jc],[Qc,Jo,Jb,Jd,Je,Ja,Jf,Jc],[Qc,Jb,Jd,Je,Ja,Jf,Jc],[Jy,Jo,Jb,Jd,Je,Ja,Jf,Jc],[Jy,JC,Jb,Jd,Je,Ja,Jf,Jc],[Jy,JZ,Jb,Jd,Je,Ja,Jc],[Jy,Kb,Jd,Je,Ja,Jf,Jc],[Jy,Jh,Jb,Jd,Ja,Jf,Jc],[Jy,Jh,Jd,Ja,Jf,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 800) (nx := stop_x_7) (decHints stop_P 1357 [0x2ffe0df85c8c24df,0x51f51f8121021045,0xf12a0fe0df60f94f,0x28c3df522b542f33,0x3f02051517b761f5,0xf39b0df1915a0f02,0xf62a42122b2bc150,0x343a4f3c7b1b532d,0x1b0b00d3df122b1b,0xf16b5251cb0f0b2b,0xf3c29b0df0ccd23d,0x62f9b0df1b0f1ca4,0x0b9b0df6ed3c7b24,0x32fc53dfd73df026,0xfd0feb1502b7fd02,0x070c0f59e73df066,0x1f07d53dff73df07,0x53f1b4f0581f72f7,0xbb19c16e50dfbb10,0x141f0c4c0c2b1601,0x3b36a1fc4f19134c,0xe50dfbb9092913b3,0x50df13b3df9099c9,0x92b13b3bd4c9a2fe,0x1010bb1f9e50df0c,0xf2f3dfd1f0c01717,0x9ce0f10d83f3e50d,0xf0cfd3df301091f3,0xf88f1398fe50dfc1,0x0ce50df13b392fe4,0x3e50df86f0c4cf0f,0xd4f63f82fe0f183f,0x10328eb3b76fa8f3,0xdf2b21232032154f,0x1f82b160853df283,0x520800f616141f83,0x9cc383df391480df,0x301001f480df00f8,0xf480df25f8f1f31f,0xe8f80717108a3f31,0xdf91f3480df3f3df,0x5f93f8953dfad483,0xd8f1010e1f480df0,0x31f02f8480df0b2f,0x8f4f615f13480df8,0x05202020030df93f,0x0202502020707907,0x2101b0b3f21b0242,0x35f04c01b0eb4090,0x20a0fc0f7fa0df01,0x3f735f45f07f8f20,0x029020b3f2a6f70c,0x1b01b21b54b5a6f2,0x1f10a45f04210215,0x32f07070755f0101,0x12f0211f07c3f080,0x1c3521521c1070f1,0x3df09792121213c1,0x095e0df0f23df971,0xe0df13c91c9343df,0xbc92b22cfbc909f5,0xa9a05295e0df619f,0xdf53b6f578cfa315,0xb3a3b13a31b54c51,0x22df3525a949fa31,0xb1b50f1c49fab1f7,0x0df352393c4e0df3,0x4e0df25cf3c29f4e,0xb59162df15339f3c,0x771df740ba2b5422,0x90a91575f16cf535,0xb2b8d92df782df10,0x50b7cf10b10b2b10,0x74f5c2dfa61df752,0xf185f70a2f7c2df1,0x5030df1e2df1b209,0xf72c61df75b1b521,0x5b1b5bf61dfb6f6c,0xf5b85f71274fe3f7,0x5a179229f1b2b61d,0xdf53a61df578cfa1,0xf732153235251071,0xc91b171df0b3871d,0xb9cf10c13233dfa0,0x033df92313722fa0,0xa0df3523950f1c97,0xf50ff3fbc9b61df0,0xfe6fbc90a0df171d,0x9290a0df950f850d,0x91b01dda90c1b50f,0xdf322fbb3a0bacf1,0x0dc3dfa31b50f571,0x70b93c2a3b1b50f9,0xf7bd133df2b071df,0xc3df1b22cf123f8c,0x42b7f61df201df7b,0x27201df124761df7,0x5cf42f3f6cd51df7,0x2f3df9cf0c017012,0x0c9c22f10c7e60df,0xf0ccc3df301019f3,0x51df13e3fe60df75,0x0ce60df13b372b7c,0xf3e60df7cf0c7acf,0xcf3cfc6f22f1271d,0x33df933b39fe6f34,0x5f1a0df1dc3df972,0x6f22f7b13b37a748,0x1b0b49f971a0df3d,0x81df10c1b012a9a8,0xf481df307fbb3138,0xca0df0c012121042,0xeb010f6f307fbb0c,0xb281dfca0dfba3df,0x9f0c13b3bb581df1,0xccf3b69fbbca0df5,0xb1265f12196bbbcf,0x8313289f0b2b10b2,0xf52562f09f01f202,0x1c81df2dcf101017,0x2cc12f6f325f2bfb,0x7fbb31399f10b130,0x82cff1f231279f32,0x20705252101017f2,0xf19f3fb0df3f3df8,0x15878843dfed583d,0xf2021010dcffb0df,0x3fb0df8299f8fb0d,0x091df8981df627f1,0x92129a3f433df2b2,0xc81dfdb0df171c91,0xf27f132b2520b513,0xdf1c2db0df6ba81d,0xdf121fc4f3df0191,0x1df5a3df081bb8a3,0x0891df10491df359,0x74c3df5fc791df01,0x8c2f5ecfaa3df080,0xa14f81b432df6024,0x0fb6f3df1d9f0b43,0x8182b4aa1df145c1,0x0df14f8021210e9f,0xf32ccca3df1210bb,0x81b95fbb0df15ce9,0xf400bbb0dff9f24f,0x4332df2c22df0326,0x0060df0462ada1df,0x1df07ae2df5960df,0x2df63d025050afea,0x8b1df0232df33c63,0x75c3df53d064d2f6,0x732df53d028d2f50,0x0a07a232df040f3c,0x72df140fc0a032af,0xb3af029427b04c04,0x5f505209a2df7093,0xaf709b2df6af707a,0x77b201bac1df0754,0x0df00b501df4b5af,0x58f5070be2df7096,0x7c1df57ecf3f2df0,0x8afa0f003dfef2df,0x57af67f9c1df77f0,0xdf5c1df3af4c1df0,0xfb6f9af50a5f58c1,176098]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[Jy,J9,Jd,Je,Ja,Jf,Jc],[Jy,Jb,Jd,Je,Jk,Ja,Jf,Jc],[Jy,Jb,Jd,Je,Ja,XU,Jc],[Jy,Jb,Jd,Je,Ja,Jj,Jf,Jc],[Jy,Jb,Jd,Je,Ja,Jf,Jg,Jc],[Jy,Jb,Jd,Je,Ja,Jf,Jr,Jc],[Jy,Jb,Jd,Je,Ja,JN,Jc],[Jy,Jb,Jd,Je,Ja,Jg,Jc],[JE,Jb,Jd,Je,Jk,Ja,Jf,Jc],[JE,Jb,Jd,Je,Ja,Jf,Jc],[JE,Jd,Je,Jk,Ja,Jf,Jc],[JE,Jd,Je,Ja,Jf,Jc],[VO,Jb,Jd,Je,Ja,Jf,Jc],[JL,Jb,Jd,Jk,Ja,Jf,Jc],[JL,Jb,Jd,Ja,Jf,Jc],[Qd,Jb,Jd,Je,Ja,Jf,Jc],[Jx,Jb,Jd,Je,Ja,Jf,Jg,Jc],[Jx,Jb,Jd,Je,Ja,Jf,Jc],[Jx,Jb,Jd,Je,Ja,Jg,Jc],[Jo,Jl,Jb,Jd,Je,Ja,Jf,Jc],[Jo,JC,Jb,Jd,Je,Ja,Jf,Jc],[Jo,JC,Jb,Jd,Je,Jf,Jc],[Jo,JZ,Jb,Jd,Je,Ja,Jc],[Jo,Kb,Jb,Jd,Je,Ja,Jf,Jc],[Jo,Kb,Jb,Jd,Je,Jf,Jc],[Jo,Jh,Jb,Jd,Ja,Jf,Jc],[Jo,J9,Jb,Jd,Je,Ja,Jf,Jc],[Jo,K0,Jb,Jd,Je,Ja,Jf,Jc],[Jo,Jb,Xn,Jd,Je,Ja,Jf,Jc],[Jo,Jb,Jd,Qj,Je,Ja,Jf,Jc],[Jo,Jb,Jd,KP,Je,Ja,Jf,Jc],[Jo,Jb,Jd,Je,Jk,Ja,Jf],[Jo,Jb,Jd,Je,Ja,Ju,Jf,Jc],[Jo,Jb,Jd,Je,Ja,Jj,Jf,Jc],[Jo,Jb,Jd,Je,Ja,Jf,KK,Jc],[Jo,Jb,Jd,Je,Ja,Jf,Jq,Jc],[Jo,Jb,Jd,Je,Ja,Jf,Jg,Jc],[Jo,Jb,Jd,Je,Ja,Jf,Jr,Jc],[Jo,Jb,Jd,Je,Ja,Jg,Jc],[Jo,Jb,Jd,Je,Ju,Jf,Jc],[Jo,Jb,Jd,Je,Jj,Jf,Jc],[Jo,Jb,Jd,Je,Jf,Jr,Jc],[Kv,Jh,Jb,Jd,Ja,Jf,Jc],[0x2200220022002200,Jb,Jd,Je,Ja,Jf,Jc],[Vg,Jb,Jd,Je,Ja,Jf,Jc],[Jl,Jh,Jb,Jd,Ja,Jf,Jc],[Jl,Jh,Jd,Ja,Jf,Jc],[Jl,Jb,Jd,K4,Je,Ja,Jf,Jc],[Jl,Jb,Jd,Je,Jk,Ja,Jf,Jc],[Jl,Jb,Jd,Je,Ja,JA,Jf,Jc],[Jl,Jb,Jd,Je,Ja,Jf,Jr,Jc],[Jl,Jb,Je,Ja,Jf,Jg,Jc],[Jl,Jb,Je,Ja,Jg,Jc],[Vi,Jb,Jd,Je,Ja,Jf,Jc],[JC,KY,Jb,Jd,Je,Ja,Jf,Jc],[JC,QP,Jb,Jd,Je,Ja,Jf,Jc],[JC,Jh,Jb,Jd,Ja,Jf,Jc],[JC,JP,Jb,Jd,Je,Ja,Jf,Jc],[JC,Jb,Xo,Jd,Je,Ja,Jf,Jc],[JC,Jb,Jd,QU,Je,Ja,Jf,Jc],[JC,Jb,Jd,Je,Jk,Jf,Jc],[JC,Jb,Jd,Je,Ja,Ju,Jf,Jc],[JC,Jb,Jd,Je,Ja,Jf,KD,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 800) (nx := stop_x_7) (decHints stop_P 1316 [0xa0501df0907c24df,0x08d2f0bc863df520,0x5954b40f03079e2f,0xdf5078af023f5209,0x80fc0a84f3df0ec1,0x034c1df0bb9a3dfa,0xaf0a0dc1dfa43b73,0x10706c3df570515a,0x1df0a83df602b3df,0x949c51df450a075c,0x049af58c3df77b54,0xf7c1df070545a457,0xed3df07c2f080a4a,0xfc83dfb83dffe3df,0xdf05dc1df5af8c1d,0x9268f57f088f4bc1,0xaf08d2f0bc963df5,0xf534f90a7f9068fb,0xf1af095954b40f97,0x5f079c3df540f268,0x059eafdd1df068fc,0x97a7f968f0b1df05,0xdf5d1df6d1df534f,0xf90ed1df3040f5b1,0x40fec87fcaf69d1d,0x1df968ffc1df968f,0x690ad1df940f951e,0xd1df40f68f1b1df0,0x0bd1df3e1df5eafd,0x54e1dfdaf09fd1df,0xf52e1df968f4bb5f,0x1df0ac3df70fc040,0x913ff03df57f07ae,0xdf1bf9013fbe1df5,0x50f1dffc1df90bf1,0xdf902bf9f70dfd5f,0x0df80ffafe5f61f1,0x7f9f70df953bf9f7,0x13f013df1af0690b,0xc7f09f2f059f5f05,0xf54bf900bf5af1df,0x3f5250633df5f70d,0x51dfdf1df545bf52,0x30f7d136f830f01d,0x36f402df002df696,0xfa136f66f4670f46,0x64636f630f7dd02d,0x4fe7f644cfc6f6bf,0x36f7d0424240a1fc,0xf1df430f7dbbe7f4,0x2df36f4083df69be,0x202df7d1b9b61b50,0x30f49b63cf30f36f,0xf7d04747404981df,0x7f69cf7f436f9b30,0x83df69bff1df40dd,0x602df36f102df7d1,0xf7d36f49b653f464,0x02df7d30f08fc02d,0xf82ff7f4d7f636f3,0x4f802df69b6d4f63,0x3b08e1df462df40f,0x822df832df404507,0xdf484312df57bf05,0x8f40bbe0df40bbe0,0x96be0df84890b7b1,0xcbf0b7b18f802324,0x40412dfbe0df8b1f,0xf85203c8be0df840,0xdf43c83c03f88e0d,0x03f8a820208bf8e0,0x522df0326f45b240,0x22df2923b2049242,0xf9c2df4020209bf9,0x262f2e2df1b2fb95,0x6f0202026f28f10f,0xaf0bbf122df27bf1,0xe12df4b3f222df22,0xbf2abfc12df412df,0xf10f29ff12df1b08,0xf4021b35201b0228,0x4528c03df045da1d,0x58b1df23b43622df,0xf422df23b243b23b,0xb14f8a843b428426,0x68ee0df8142df467,0xa22df16f01b02023,0x3dfd2f4042a2026f,0x0df4a8c60df838c0,0x0df1bf22df928fc6,0x903f38f6032df9c6,0x40fad03df4248f9a,0x2df7b23122df2a3d,0x32dff22df2a26fb2,0x80f0df6f3df81b83,0x8242dfa18f381b3a,0x1b432df8a032df8a,0xa3b1b62a4f63ca3b,0xdf54240b50fe32df,0xdf24222df2452ec3,0x015425cf1b26fd22,0xdfc3df63c0224f68,0xfcc6b3dfef1df67e,0x2580dfc12df5a53d,0x8342dfa652026040,0xf32df643580df83c,0x1f63d32df6439f63,0x91c0d3df3c7b1b8b,0x48f49f0b3c7e0df4,0x9f80737401c532df,0xff1df60580dff9fd,0x838fb53dfad0e3df,0xdf4abf580df312df,0x580df040409bf932,0xdf83c442df242df8,0x8476f3042df43580,0xf23d07b622df238f,0x32df612dfbbff22d,0x8a80f0df142df849,0x4e12df0f0df032df,0xdf342df18f81b242,0xcfd32dfa0f0df442,0xf3c7e0df4a32df8b,0xf7e0df448f1ce32d,0xf3c7e0df2525f12d,0xb912dfd32df4f32d,0x2df1c49f3c7e0df6,0xbc2df8d2df52fbc3,0xf0742df505842df0,0xf5059883df090520,0xac2df9d2df52a42d,0x60dfd42df5070707,0xcf9f2df052df575a,0xdcc0fff2dfe42dfe,0xdcc42dfebf5352df,0x252df5552df452df,0xb0fc47bff42df6cf,0xf0752df5e42df05c,0x063df09783dff53d,0xdfb33df0859f63df,0x52df5807062dff42,0x52df0594045454bb,0xb3df1542bc52df50,0x52df52b5a33df40b,0x4df51514e52df2b2,0xdf57452df5757c70,0x02df1952df75fe52,0xc52df0860df85050,0xf07752dfc2f804df,0xf3dfa42df07c852d,0x552df860dfd42df8,0xdbf707652df07070,0x2dfa52df860df780,0x5b52df102dfc1ff5,0x97905fd52df312df,0xf59ce0df891c2df0,0x0df892ea3df9b23d,0xe0df89019562dfce,0x0fb10b0427b020bc,0x0109021310bd62df,0xb762df04c572df19,0x17a62df102124093,0xdfdc0c2df762df02,0x12a2f3e2df121962,0x40df8c2df40562df,0x2df4dc0eb105b40d,0xc035fc62df13afb6,0x62df5b415b962dfd,0x124010eb412df408,0x62df300b00b00b02,0xba62df7b4017b09e,0x940314fbf62df7b3,0x890bde0df25f3df4,0x98929490b8de0df4,0x9a0df892873df9fb,0x2df6272df09862df,0x021899a0df9898e6,0xf7b3b4b62df7b401,0x372df31490fb072d,0x4c9ba0df714df481,11711499]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[JC,Jb,Jd,Je,Ja,Jf,Jq,Jc],[JC,Jb,Jd,Je,Ja,Jf,Jr,Jc],[JC,Jb,Je,Ja,Jj,Jf,Jc],[JQ,Jb,Jd,Je,Ja,Jf,Jc],[JZ,Jh,Jb,Jd,Ja,Jc],[JZ,J9,Jb,Jd,Je,Ja,Jc],[JZ,JP,Jb,Jd,Je,Ja,Jc],[JZ,Jb,Jd,Je,Jk,Ja,Jc],[KN,Jb,Jd,Je,Ja,Jf,Jc],[JS,Jb,Jd,Je,Ja,Jf,Jr,Jc],[JS,Jb,Jd,Je,Ja,Jf,Jc],[Jz,Kb,Jb,Jd,Je,Ja,Jf,Jc],[Jz,Jh,Jb,Jd,Ja,Jf,Jc],[Jz,Jb,Jd,Je,Ja,Ju,Jf,Jc],[Jz,Jb,Jd,Je,Ja,Jf,Jq,Jc],[Jz,Jb,Jd,Je,Ja,Jf,Jr,Jc],[Jz,Jb,KP,Je,Ja,Jf,Jc],[Jz,Jb,Je,Ja,Jj,Jf,Jc],[Jz,Jb,Je,Ja,Jf,Jg,Jc],[Jz,Jb,Je,Ja,Jg,Jc],[Kb,Jb,Jd,Je,Jk,Jf,Jc],[Kb,Jb,Jd,Je,Ja,Jj,Jf,Jc],[Kb,Jb,Jd,Je,Ja,Jg,Jc],[V2,Jb,Jd,Je,Ja,Jf,Jc],[Qv,Jb,Jd,Je,Ja,Jj,Jf,Jc],[J8,Jb,Jd,Je,Ja,Jg,Jc],[KY,Jb,Jd,Je,Ja,Jj,Jf,Jc],[KY,Jb,Jd,Je,Ja,Jg,Jc],[0x55ff55ff00000000,Jb,Jd,Je,Ja,Jf,Jc],[Kf,Jh,Jb,Jd,Ja,Jf,Jc],[0x5f5f5f5f00000000,Jh,Jb,Jd,Ja,Jf,Jc],[QP,Jb,Jd,Je,Ja,Jf,Jc],[Vk,Jh,Jb,Jd,Ja,Jf,Jc],[Xd,Jh,Jb,Jd,Ja,Jf,Jc],[Jh,J9,Jb,Jd,Ja,Jf,Jc],[Jh,JP,Jb,Jd,Ja,Jf,Jc],[Jh,Jb,Jd,XB,Ja,Jf,Jc],[Jh,Jb,Jd,Jk,Ja,Jf,Jc],[Jh,Jb,Jd,Ja,KS,Jf,Jc],[Jh,Jb,Jd,Ja,Jj,Jf,Jc],[Jh,Jb,Jd,Ja,Jf,Qz,Jc],[Jh,Jb,Jd,Ja,Jf,Jg,Jc],[Jh,Jb,Jd,Ja,Jf,Jr,Jc],[Jh,Jb,Jd,Ja,Jg,Jc],[Jh,Jd,KP,Ja,Jf,Jc],[Jh,Jd,Ja,Ju,Jf,Jc],[Jh,Jd,Ja,Jf,Jq,Jc],[KZ,Jb,Jd,Ja,Jf,Jc],[KO,Jb,Jd,Ja,Jf,Jc],[0xaa00aa0000000000,Jb,Jd,Je,Ja,Jf,Jc],[J9,Jb,Jd,Je,Ja,Jj,Jf,Jc],[J9,Jb,Jd,Je,Ja,Jf,Jg,Jc],[J9,Jb,Jd,Je,Ja,Jf,Jr,Jc],[J9,Jb,Jd,Je,Ja,Jg,Jc],[J9,Jd,Je,Ja,Ju,Jf,Jc],[K0,Jb,Jd,Je,Ja,Jf,Jc],[0xaa00aa00ff00ff00,Jb,Jd,Je,Ja,Jf,Jc],[KH,Jb,Jd,Je,Ja,Jj,Jf,Jc],[KH,Jb,Jd,Je,Ja,Jf,Jc],[0xaaaa0000aaaaaaaa,Jb,Jd,Je,Ja,Jf,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 800) (nx := stop_x_7) (decHints stop_P 1176 [0x27b5bd12421c24df,0x1c62df2b40157b23,0x72df4fb172df2b1b,0xb7d194c7b4031eb2,0xdf714df9890b2b40,0x31b962dfea0df5f3,0xf3b118f98ea0df18,0xc1e0df70b51f672d,0x33df7b0a72df170f,0x1db7e72df1e0df75,0xf4b282df7182dffc,0x0082dff72df71e0d,0x0030df7dc7612df4,0x382dfdca5f7dc202,0x0b02070201b08bf5,0x8bc8bc482df02020,0x82df20382df380df,0xdf20202b5f87f075,0x80bffaf380df8482,0x2f9983df5703f03f,0xa82df532f982df53,0x40b6b9477b2761df,0xb2b9c092df192df1,0x2df9c0121210d6f0,0x73f4c6b4c2a0df09,0xdfc23df46bb82df1,0xc16b0b14d82df2a0,0xf6b392df4cf82df9,0xe82df0bd6f4c2a0d,0xf202a81df4c912df,0x20e92df4b20b262d,0x95f562df0492df23,0xf992dfb92df01f02,0xdf792df692dfa92d,0x0410db210f212892,0x12992df020a72df2,0x2df014b00a2df120,0x2df02f1f507041c9,0x124b024a2df501a9,0x2dfa3f170b2b1513,0x2df10b16bcc46bb8,0x2800b2b6b3a2df7a,0xf25f8989820b92df,0x2121010692df1f0d,0xa2df180b01f0df81,0x4f85251a2df859f3,0x0792df780df87872,0x031f04a2df31f101,0x7a2df31f780df202,0x202df63a2df167cf,0x780dfa42df2a2df8,0x892df780df87f9f8,0xa2df492df0a2df4b,0xf92df780df592df6,0xdf8302df86f8a2df,0xf292928833df25a2,0xb129292080dfba2d,0xa2df1431703df01f,0x0f732ca2df31313d,0x3df072b0df7f3df2,0xf78923df1e3df780,0xf20f2b0df5afa23d,0x0df492df20f2da2d,0x109bfba2df34132b,0x2df29204b0933df2,0x020f603df01fb1ea,0x2b2df1491df42431,0xf7c7321b2df31313,0x503df071b0df170d,0xf7870e03dfd83df7,0x72f7dbf170df823d,0x25b2df170df1b0df,0x61b0df592df170df,0xb2df60692f13b2df,0x023303df0fb1b2f4,0xdf0108b2df101021,0x3df0fb789f3df7b2,0x28b2df0707070740,0x72091b0580704130,0x1df20cc2df2370df,0xdf07af67fc42dfea,0x52020db2df25bcb2,0x71d3df5802020520,0x0df058f5090c2df0,0x052c2df03c2df537,0xf505202020e80df5,0x20705707058f4c2d,0x2df6c2df07052020,0x3f20202028b0df35,0x7f01f3df0f3df201,0x0f4c2df202021af5,0x2df2f42df4f2df01,0x2df202c5fbaf075f,0xf2df2e2f08f2df6f,0x2df010f6c2dfa6f7,0xdf562df5b0e2df0d,0x862df5b06d2df1d2,0x82df25d2df2d2df0,0xe2df3d2df210f1d3,0xf5b28f10f209f5b8,0xf2b61df7d2df4d2d,0x7febf3c2df228f10,0xf2042960df9c1df7,0x2df258fbd2df872d,0xcb2df4044f210fad,0xc01b102eb2df0210,0xf7104c1dfaf2df4d,0x121ecf591df0cf2d,0x962dfdc045fdf2df,0xf2f2df1f2df962df,0x6d2df1d2df1b692d,0xf9e2df12e12df1b0,0xfcd2dfdd2df2281d,0x10f52f0ed2dffd2d,0xdff8f52521095f1b,0x25ce2df1010ab3b0,0x0205dc0d52c61df5,0xdc7202070ce2df72,0x103df5c1df7452df,0x71f2dfdcc0ffdc3f,0xe3ffe2df7792dfdc,0x9e2df1ec2dfdc2df,0x2df502df402dfa2f,0xdfdcf207c12df02d,0x30df01f15e2df4e2,0x52df725252452140,0xe2df74a0f61f9af2,0xd82df409e2df101f,0x7d2df4d2df85f712,0xc81df85f7f12df42,0xd62f127e2df6e2df,0xdfbd2df0742dfdc0,0xfdcfb2dfee2dfdb2,0xbf2df70552dfd42d,0xf0203df7078c1df0,0xdfdc72f2dfdc0771,0x98f0f2dffc2df892,0xdfabf05d2df602df,0xc7dc2020fbe1fde2,0xf2dfae1df7b92dfd,0x2df842df2ac16f24,0xdfac27370df0af2c,0xdfe72df7b62dfaf2,0x758f7992df2acbf2,0x122df28f2df6f2df,0x30df252525257bbf,0x7c62dfdf2df90f20,0xdf290f982df103df,0xf2df5bff61df7a92,0x7202017f7222df27,0x03df7d62df303df0,0xf72370df0710f704,0x03df79703df0ac1d,0xfb040f522df59708,0xb20f909052aa2df0,0xdf01b0a03df1b431,0xd3df5708af3df903,0xb2df608b3df10702,0x1b343434501b070a,0xbf3df00b540b7540,0xdfbb2df2e3df0708,0xf0434305a03dfb03,0x9025b9b2df792e0d,0x280790794bb03df7,0x7c03df01bd03df05,0xf10613df43123070,0x5208213df010313d,0x3df0413df5513df0,0x2052ab0df05809f8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[Qw,Jb,Jd,Je,Ja,Jf,Jc],[JF,Jb,Jd,Je,Ja,Jf,Jg,Jc],[JF,Jb,Jd,Je,Ja,Jf,Jc],[JF,Jb,Jd,Je,Ja,Jg,Jc],[QT,Jb,Jd,Je,Ja,Jf,Jr,Jc],[QT,Jb,Jd,Je,Ja,Jf,Jc],[JP,Jb,Jd,Je,Jk,Ja,Jf],[JP,Jb,Jd,Je,Ja,Jj,Jf,Jc],[JP,Jb,Jd,Je,Ja,Jf,Jg,Jc],[JP,Jb,Jd,Je,Ja,Jf,Jr,Jc],[JP,Jb,Jd,Je,Ja,Jg,Jc],[Jb,Xm,Jd,Je,Ja,Jf,Jc],[Jb,Jd,JX,Je,Ja,Jf,Jc],[Jb,Jd,Qx,Je,Ja,Jf,Jc],[Jb,Jd,K2,Je,Ja,Jf,Jc],[Jb,Jd,QU,Je,Ja,Jf,Jc],[Jb,Jd,Qj,Je,Ja,Jf,Jc],[Jb,Jd,K4,Je,Ja,Jf,Jc],[Jb,Jd,K5,Je,Ja,Jf,Jc],[Jb,Jd,QW,Je,Ja,Jf,Jc],[Jb,Jd,Xy,Je,Ja,Jf,Jc],[Jb,Jd,Vo,Ja,Jf,Jc],[Jb,Jd,0xee00ee00ee00ee00,Je,Ja,Jf,Jc],[Jb,Jd,Vp,Je,Ja,Jf,Jc],[Jb,Jd,XC,Je,Ja,Jf,Jc],[Jb,Jd,0xeeeeeeeecccccccc,Je,Ja,Jf,Jc],[Jb,Jd,KP,Je,Jk,Ja,Jf,Jc],[Jb,Jd,Kw,Ja,Jf,Jc],[Jb,Jd,Kx,Ja,Jf,Jc],[Jb,Jd,Je,XI,Ja,Jf,Jc],[Jb,Jd,Je,XJ,Ja,Jf,Jc],[Jb,Jd,Je,Jp,Ja,Jf,Jg,Jc],[Jb,Jd,Je,Jp,Ja,Jf,Jc],[Jb,Jd,Je,Jp,Ja,Jg,Jc],[Jb,Jd,Je,Jk,Ja,JH,Jf,Jc],[Jb,Jd,Je,Jk,Ja,Ju,Jf,Jc],[Jb,Jd,Je,Jk,Ja,JV,Jf,Jc],[Jb,Jd,Je,Jk,Ja,Jj,Jf,Jc],[Jb,Jd,Je,Jk,Ja,Jf,Jq,Jc],[Jb,Jd,Je,Jk,Ja,Jf,Jg,Jc],[Jb,Jd,Je,Jk,Ja,Jf,KV,Jc],[Jb,Jd,Je,Jk,Ja,Jf,Jr,Jc],[Jb,Jd,Je,Jk,Ja,Jg,Jc],[Jb,Jd,Je,Jk,Ju,Jf,Jc],[Jb,Jd,Je,Jk,Jj,Jf,Jc],[Jb,Jd,Je,Jk,Jf,Jr,Jc],[Jb,Jd,Je,Ja,XM,Jf,Jc],[Jb,Jd,Je,Ja,JA,Jf,Jc],[Jb,Jd,Je,Ja,XV,Jf,Jc],[Jb,Jd,Je,Ja,0xff55ff55ff00ff00,Jf,Jc],[Jb,Jd,Je,Ja,J1,Jf],[Jb,Jd,Je,Ja,J1,Jf,Jc],[Jb,Jd,Je,Ja,Vs,Jf,Jc],[Jb,Jd,Je,Ja,Ju,Jj,Jf,Jc],[Jb,Jd,Je,Ja,Ju,Jg,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 800) (nx := stop_x_7) (decHints stop_P 1251 [0xc2df523f070c24df,0xf567080101075075,0xf06161501070913d,0xc08070707809093d,0xdf07fa2df193df07,0x605813dfa13df652,0x700b5157a5751061,0x73470df8080b0570,0x63df202d2f0163df,0x70df6c2df02d2f03,0x020297f0723df204,0x62dfc13df3470df2,0x70df482dfb13df6e,0x71dfd13df0b0d5f4,0x00b0a10230210301,0xc13df3623df523df,0x2058e13df32123df,0xf2020704d3df1020,0xdf323323df20523d,0x0b215f13df626123,0xb123df0323df2520,0x1c023dfd13df0b20,0xa2df593dfa42df08,0x623df6b2df5e3dfe,0xf8b13df6423df302,0x2829262df207223d,0x101210129a23df23,0x3df1b7c2dfaa0df2,0xb0c90c91b3b3bb13,0x0dfd92df0c2f3dfb,0x23df3333dfbb0caa,0xbaa0df782df1030e,0x2df033df3b233dfb,0x293f3df28282bb72,0x2df0433df277e1df,0x2b3df08024f3df3f,0x23024041507fe3df,0x8404048c2dfde0df,0xdf6238de0df5f3df,0x90bde0df9265f5b3,0xc2dfee0df2102108,0xe0df6f3df14f8149,0xf82d3f6b3df1218e,0xdf20fab08413ee0d,0xf20f5309ac2dfb01,0xfcb0927b3df9b01d,0x5822df9b01df362d,0x0f7f3df720f920f7,0xf47020f020e92df2,0x3b724262df30733d,0x50fb02922df833df,0x59942df0fb08f3df,0xf3df50b33df8e1df,0x72020dc79e1df599,0x07070a22df2c33df,0x0208bf3dfaf3df09,0x2020fb01b028b3df,0x4f2df232020d33df,0x2013fc33df05c280,0x42021cd33df20290,0xf7072df043df0742,0xf0f33df72020143d,0x172df543df07b22d,0x443df72020643df7,0xb04df993dfd22df2,0xf59289843df29820,0xf652943df590a93d,0xf60100ddc2df952d,0x6f0dd0fab12fe43d,0x56fff3dfdf3dfdd5,0xdf67d656fdd10d0b,0xf271df63653df153,0xddd6913553dfd43d,0xdf56f90929ec2df0,0x9dd56f0d0b3b3f43,0x0956f890ddd004df,0x2dfdd0b56f542df9,0xb43df03fc2df0da5,0xfc43df37306e1df7,0xf353df053df6bc1d,0xdfdd0d33b3b2dfb4,0x04dfef3dfdd7ccf3,0x3f30df92dfdd56f1,0x0a43df37dd7f60c8,0x3df253df642df303,0x3bd7f683f753df45,0x964f5f2df062df26,0x03d723df292a7f90,0xfb72df20073df901,0xe33df21bf924263d,0x63df24203d92064f,0xd2dd1df96f2df281,0xdf209273df010103,0xf2f5f924463dff72,0xf2429420213ff33d,0x0d2df3d163dff22d,0xf30424df310880df,0x9698302173dfed1d,0xf9880df85c204df6,0x35c696860880df2b,0x4df310070df1d2df,0x30273dffd1df3052,0xdf304df5c9098302,0x0dff2f3070df8404,0xf36673df3bb13007,0xdf285c2763df032d,0x2df573df101057f2,0x3df524525a63df27,0x24522cf56c213f44,0x8563df2452f3f56c,0x07610360df2d2df5,0x86026a63df02daf6,0x4df304df8414df65,0xc7f6360df85cbc50,0x9f8e3df6bc0360df,0x02df693c3df69671,0xe6f63b73dfd63dff,0x686963a73df763df,0x180df3d2df8663df,0x21e1df65624df616,0x3bf9180df61c6020,0x2df0b1c9629180df,0x1df957915d60df4d,0x14141c0b020b522e,0x3dfd63df0b673df6,0xf4bf9d60df40b076,0x848f0b942919d60d,0x05d2df360dfb52df,0x724df124df7263df,0x63df0734e1dfcaf0,0x3df0ba2df3373df4,0xf8360df8b13df6c6,0xdf404df514df204d,0xe5f360df85cbc604,0xe3dfa43df60af1df,0x63df3838f06f91fe,0xdf38f86a8fc73dfe,0x0eaf34f8f2df2b63,0x73df082df29173df,0x2df240f0f1df22d3,0x06d2df070df83df2,0x39d1df224df073df,0x6573df02302473df,0xdf504df5c98c13df,0x601f1df070df8604,0x73df773df38032df,0x60df652685c6ccfa,0xdf5324df267d2dfd,0xf1cd13df25259ad1,0x3df6bcb73df6d60d,0xdfe82df0ba73df97,0x9bcb7fd60df1c160,0x2df20321c948f1c2,0xd80df421c583df77,0xc40fc09f2df9d2df,0xf704dffc1bdb524f,0x063dfa0d80df804d,0xdfa2832dfa0f63df,0x683dfcb2c71dfbb3,0xf0fb068f58e1df40,0xd0232df5240f4b1d,0xc40dfb80df23d753,0x972df2372df293df,0x163dfb80df393df7,0xdf20323d277b1df2,0xdf2c40df493dfa72,0x32df163df203dc92,0x0f593dfd72df2033,0xaf2dfa127363df24,0x82df1843b2513df4,0xfb043dfa14904df1,0x293df310fc273dfa,0x7a2693df793df181,0xb03df7bf2df4b0df,0x7904dffc4b0df1db,0xb0df0a2dffc282df,0x3df04b0df143df74,0x40373df463df41c4,0xdf96fe83df7932df,0x0893df78393df493,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[Jb,Jd,Je,Ja,Ji,Jj,Jf],[Jb,Jd,Je,Ja,Ji,Jj,Jf,Jc],[Jb,Jd,Je,Ja,Ji,Jf],[Jb,Jd,Je,Ja,Ji,Jf,Jc],[Jb,Jd,Je,Ja,JV,Jf,Jc],[Jb,Jd,Je,Ja,Jj,JT,Jf,Jc],[Jb,Jd,Je,Ja,Jj,Jf,Jq,Jc],[Jb,Jd,Je,Ja,Jj,Jf,Jr,Jc],[Jb,Jd,Je,Ja,Jj,Jf,Js,Jc],[Jb,Jd,Je,Ja,Jf,JN,Jc],[Jb,Jd,Je,Ja,Jf,KU,Jc],[Jb,Jd,Je,Ja,Jf,KK,Jc],[Jb,Jd,Je,Ja,Jf,Q8,Jc],[Jb,Jd,Je,Ja,Jf,KD,Jc],[Jb,Jd,Je,Ja,Jf,Yb,Jc],[Jb,Jd,Je,Ja,Jf,Vu,Jc],[Jb,Jd,Je,Ja,Jf,Vv,Jc],[Jb,Jd,Je,Ja,Jf,Jn,Jg,Jc],[Jb,Jd,Je,Ja,Jf,Jn,Jc],[Jb,Jd,Je,Ja,Jf,Jg,Js,Jc],[Jb,Jd,Je,Ja,Jf,Kk,Jr,Jc],[Jb,Jd,Je,Ja,Jf,Kk,Jc],[Jb,Jd,Je,Ja,Jf,KV,Jc],[Jb,Jd,Je,Ja,Jf,Jr,Js,Jc],[Jb,Jd,Je,Ja,Jf,Js,Jc],[Jb,Jd,Je,Ja,JN,Jc],[Jb,Jd,Je,Ja,Jq,Jg,Jc],[Jb,Jd,Je,Ja,Jn,Jg,Jc],[Jb,Jd,Je,Ja,Jg,Jv,Jc],[Jb,Jd,Je,Ja,Jg,Jr,Jc],[Jb,Jd,Je,Ja,Jg,Js,Jc],[Jb,Je,Ja,Jj,Jf,Jg,Jc],[Jb,Je,Ja,Jj,Jg,Jc],[Jd,Je,Jk,Ja,JH,Jf,Jc],[Jd,Je,Ja,JH,Jf,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 800) (nx := stop_x_7) (decHints stop_P 1082 [0x34cd2df44f1c24df,0x13dfa9f37f824df1,0x1b2df791dfd93df2,0x72df662df672df5c,0xdf44fe04dfc04df6,0x3df18c138a85c1a1,0x4fdd2df8c481df3a,0xf91df30b24df3104,0xc0b93fb3830e93df,0xa2df8f04dfd04df5,0x5c844f4a1df344f1,0xa3df3bb130a32df3,0xdf44f5c18e9f3864,0xaaf693df903dfed2,0xfb93df113dfca2df,0xb2df04fb91df924d,0x4df5c55ff93df8c0,0x85cfcf44f214df01,0xa3df571df1a3df8c,0x0fd2df44f8d71df2,0x4df7c93df03793df,0xa3df02347fb9f0a2,0xdf7b2dfe13df88c0,0xdfc9f44f314df114,0x8c432df85c0b85a1,0x8ce9f82f6f2c3df6,0x100e2df880df79f8,0x14df898121021090,0xeb138880df514df4,0x5c2f71df3c3df123,0xb2613df1cf2dfa18,0xb4614df182df1fc3,0x04473df0fb243df2,0xdf312d93dfe93df1,0x41bdf2df2b1816a3,0xb543df2b4a14df1b,0xa5581df12573df4f,0xf93df0a3df15a232,0xb9cd14dfa40311b2,0x9f17673dfaf82df0,0x1c11a3df0b1bb9c6,0xf82df4e14dfa4034,0x7f1bb4773df7d42b,0xf6b3a3df4a3df120,0xdf53817a3df31a33,0xdf506c3df51a0ef2,0x2578cf8c3df502b3,0xdf1b1e2df6e0df35,0xc36e0df25253cbc3,0x604b3df303cc3df3,0xc3df3c6e0df782df,0xe0df193c50f950fd,0x53cec3df1b2e2df3,0x01fc3df3c3b2b252,0x0df882df606b3df1,0x4f3c50f0d3df3c3e,0xdf532fff2df550fa,0xba0df159bb3df771,0x0b2101210143e2df,0xcba0df714df9c16b,0xbf873df0b4c94c94,0x6bda3dfeb89f4c9c,0x3df2d3df54565f0b,0x523d3df53579508b,0x010563df525950df,0x2871df524d3df50b,0xd3df0c50df4e2df5,0x8814df5860260165,0x3c50df2a2df8254f,0xdfb8f1b3df69d3df,0x1810091df6863fa3,0x205e2dfc50df00f8,0xdf20206d3df54f30,0x4fc50df914df8f13,0x691c3df393cd3df5,0xf854f8663dfef1df,0x1f9c4c1bb9c2b100,0x64553dfd43dfeb14,0xa3df916bbb0c1e7f,0x2df1810b3df616bf,0x0b520b515280df6e,0x3df31410b6e3df1c,0xb2bc0b280df40b9b,0x91df0b93bcc32df0,0x0df352b0f311c101,0xf252535237e2df28,0xdfbc3280df1c023d,0x2df300c3df36b7e3,0xc2bc280df1c78fb8,0xdf1b0f1cbc532df1,0x252015158e2df180,0x16b8e3dfbc96162b,0x80dfc82df603c3df,0x9c1b1c91c2bc9bc1,0x973df30fa092df0b,0x19b3df6b169f22fa,0x550df11c1ab3df0b,0xdf21012101b9e2df,0x2df092df9c16b123,0xf7d422fbb550df3a,0xf46ba73df763dfe7,0xb3df27f07fbbd32d,0xcb3dffb3dfdb3dfe,0x3fbe2df0cc189d6b,0xa3df057070003df2,0xfe3df7c3df472df9,0x58cf723f4b682df5,0x401df7732df863df,0x401df913df7103df,0x2fa82df5a14df32f,0x43df7401df4a2df3,0xf1df943df7401df6,0xf4bd1f43dfe43dfd,0x3d3df2032f40a63d,0x1f106d3df5d3df70,0xe2dfc50dfd52df8f,0x077d3df03893df0d,0xdf6bd3df8d3df073,0xf8c50df8223df4b2,0x0df5a2df854fb14d,0xc8fde3dfa43df3c5,0x6dd3dfad3dfff1df,0x3f93f8b63df802df,0x3df7203df8a0df79,0x2c14df32f8a0dfa1,0xa2df32fa82df732f,0xa0df743df78a0df6,0x4e4f1353df053df8,0xc63df112df7e53df,0x8f1bd3df8d3df040,0x9c783e3df4e3df7d,0x4fe2dff60dfe52df,0xdf16b323df701701,0x2df9c7d14df9cf60,0x60df7a2df392df19,0xf491653df9153dff,0x46bb73dfd63df76b,0x9d3df90c19cf32df,0x6e3dfa3f16bcd3df,0x2df9ced2b6b7e3df,0x10140f2df550dff5,0x0df16b423df71017,0x2df9cbbe14df9c55,0x50df8a2df392df29,0x753df453df253df5,0x3dff7f7df7f4e0f1,0x1042df46bc73dfe6,0xbdd3dfad3dfe0f0c,0xfae3dfbe3df15f16,0x1843f6b9e3dfce3d,0x151b1f2dfa30dfad,0x3df111fa14dfbb15,0x14dfbb8a30df1852,0xfff3df9df3dfacfd,0x04dfd02dfa91004d,0xfbb342dfa8504df3,0x4dfbb91881dfe14d,0x14df114dfc04dfd0,0xfbb8bb824fa94f80,0x5f18914df814df99,0xa03df2f2dfa30df2,0xfda2dfdc1df904df,0xdf614df413df313d,0x813df2b2dfc2f891,0x3df5b2df81fc14df,0xdf8a30df8b2df862,0xf0fe14df104dfef3,0x4df404df08fc02df,0x04df442df242df60,0x4dfbbf0fe14df7ca,0x14df314dfe04dff0,0x4dff9faa1df60f82,0xdb424df964f02fb1,0xdf6c72df23224df9,0x64f3d0cf582df124,0xf9f14df64fbf1df9,0x93d92624df940fa7,0xf3d024df292324df,0x724df79524dfdb64,0x0000073d72764fdb]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 279 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[JG,Jb,Jd,Je,Ja,Jf,Jc],[Jw,Jb,Jd,Je,Ja,Jf,Jc],[JW,Jb,Jd,Je,Ja,Jf,Jc],[Jy,Jb,Jd,Je,Ja,Jf,Jc],[Jo,Jb,Jd,Je,Ja,Jf,Jc],[Jl,Jb,Jd,Je,Ja,Jf,Jc],[JC,Jb,Jd,Je,Ja,Jf,Jc],[JZ,Jb,Jd,Je,Ja,Jc],[Jz,Jb,Jd,Je,Ja,Jf,Jc],[Kb,Jb,Jd,Je,Ja,Jf,Jc],[KY,Jb,Jd,Je,Ja,Jf,Jc],[Jh,Jb,Jd,Ja,Jf,Jc],[J9,Jb,Jd,Je,Ja,Jf,Jc],[JP,Jb,Jd,Je,Ja,Jf,Jc],[Jb,Jd,KP,Je,Ja,Jf,Jc],[Jb,Jd,Je,Jk,Ja,Jf,Jc],[Jb,Jd,Je,Ja,Ju,Jf,Jc],[Jb,Jd,Je,Ja,Jj,Jf,Jc],[Jb,Jd,Je,Ja,Jf,Jq,Jc],[Jb,Jd,Je,Ja,Jf,Jg,Jc],[Jb,Jd,Je,Ja,Jf,Jr,Jc],[Jb,Jd,Je,Ja,Jg,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 279) (nx := stop_x_8) (decHints stop_P 876 [0x2f7fa0dfcc787bbf,0xd0ffa0df78fd52f7,0xdf4b91f771f81f07,0x772f9c0f2b4f7fa0,0x1df86f0c9c1dfc1f,0xd7c050df0ca0f95d,0x0c6bf98f50fc4f9b,0x2f7976f050dfd4f7,0x0df750f73f7c83f8,0xf0ca8f7c9a2f0c05,0xf9bd7c050dfb1f50,0xfd27ca1f63f50f92,0x0f6d1df288c1df27,0x2c4f88f670df8edb,0x5786e1df9d33fc7f,0xf2525f0f670df752,0x1fb8f8670df27cc8,0x4f7c670df896f7cd,0x0060df35f0cd7cdf,0x5f5758f8b2fcaf08,0xc45f52f912dfe7f5,0xf70f4bf040fa3f07,0x0f002f735f0b3f58,0xf511fc3fe8ff8f04,0x6f82f12f558f4b25,0x7a61dfa3fd8f15fa,0x61df84c1df7cff1f,0x826f00f01f9d1dfb,0xd9d94ff7f071df3c,0x26f29fc61df8e3fc,0x571df85fd6f761df,0x171df3c75f6cf15f,0xcff61df826fcdc0f,0xce6f271df39f5cf8,0x1dff3f3c26f849f3,0xf78e3fcda1f63f77,0x3bff71df22f0a60d,0xf57ad1dfd71dfb2f,0xa7f089cf07ccc02d,0xc71dfacfa60df878,0x81df59f6d7807070,0xf6fd4fbcf5a60df2,0xf797881df22f929f,0x40df89f6df9f581d,0xf9d02dfc81df4c8d,0x4f981df8ccf94ca0,0xfdcf969fd40df6d3,0xdf807f71f17f4ce8,0x9f9d40df89f6d481,0x39f5cf8a81df94c7,0xdf6d7c6d7cd1f84c,0xf25f727f191df260,0x491df260df6d7899,0xf83a0df879cf49f8,0xa0df04fed8700fcc,0x1df891df37f0c2f3,0x7ff91dfb9f831fb9,0x8b1fa9f31f3a0df4,0x0df7370df8bd1df7,0x7f787060df75af37,0x9fcf20f370df02f9,0x0df891df220fc9f7,0x75f6cf21a1df9737,0x1df7101df8dd1df7,0x5c1dfaf1df74af10,0xf7481df95f01c7cd,0xdc13fcd7101df8e9,0xfda1df871df1b1df,0x5b1df7aa1df93f1a,0xdc24f10fea1df53f,0xf0afc71dfacf2af7,0xdfd0fa5fb3f70f3a,0x9f4b1dfdc710f0b1,0xc191df78b1dfd2f6,0x76f7b1df7c2f10fd,0xf10f7761df10f57f,0xfdaf08058f35f0f0,0x72f08f57060df822,0xf0af14f08086af07,0x7f0735f077f7060d,0xf4b27f58af7af096,0x08d6f595e2f9060d,0xf0980df89cf2e1df,0x1df2a3f0df1df26a,0x0b1df07fd06f274a,0xf87f0787020980df,0x0df899f2c5fb5f07,0xfc1dfcd73fbaf298,0x6d2872af8b0df76d,0xd1df8b0df704f6d7,0x81e1df19ffd1df7e,0x1df23e1df78b0df7,0x7f13ff6f3e1df8c6,0x122df7be1df6af95,0xcf09fd3f65f222df,0x1dfa6ff5ffaf9792,0xc1dfcdb4fe5fbc1a,0xcf9402df0bf813ff,0xf8a81df982bfd5fc,0x5c491dfbc1bf0f1d,0xbc8c51dfb6f13fcd,0xbcc4f9612df1f1df,0xc92ff2fb7f9e3fcd,0x73af960df7e3fcdb,0x1dffc960df23d77f,0xff1df091df7dcfef,0xe1df7960df37f2fc,0x5ffaf758f7960df4,0xf5bf7571df85f3df,0xdf540df6d7cdbf1d,0xcff8fef1df67f4b1,0xf7502df7c1df9aff,0x02dfbb5a1dfb2f05,0x89f6d95f887f81f6,0xdfb9f16ff12df89f,0xfd5fa2fd7fbb8540,0x2dfbb8cff61df82b,0x102dfe0fe4f03f80,0x8202df302df002df,0x8f8bb00fe1fcd42f,0x3b0df7a5f3b0df7b,0x89bf717f602df32f,0xfb91df232f591df7,0x3f73b0dfeaf73b0d,0xf2e5fd51df7e1df8,0xd78f02dfc8f7171d,0x77afd2f430df59f6,0xac1df91f9bf7cc3f,0x78b5fcc43f7bc1df,0x6d7cf12df6d430df,0xfabf7c430dff91df,0x12df9e1df8e1dfa8,0x3cfc6fa0f61f03f3,0x7c87c271df80f1df,0xda4f87bf112df96f,0xb1dfa40dfbcf79ce,0x1dfdc1df12f7e2f7,0xdf71cbaf52f51fec,0xabf7c79fd7f9ca40,0x791dfecf03f8bf9c,0x7fbd7ca40dfa9f1c,0x7c771dff3f1cf2fb,0xf1c18f412dff4fbd,0x430df281df6d9d60,0x11fff1df8af8b1df,0xd9fadc12dfaafc9f,0x6f6d430dfe9f8c5f,0x1df430df47f6d7c1,0x1bf4cf62fe12dfae,442156181240]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 22 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Jb,Jd,Je,Ja,Jf,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 22) (nx := stop_x_9) (decHints stop_P 37 [0x350df60fa4f6dd0f,0x7cad33f66f62fa0f,0xdf61fcdb0f42f72f,0xc71ffd9d53f6d350,0xc350dfcccd6d43f7,0x7c94fcded51fc0f7,339917]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 62825881262841678
def wit : Circuit := ⟨[⟨.or, [1,3]⟩,⟨.or, [6,4]⟩,⟨.or, [0,7]⟩,⟨.or, [1,4]⟩,⟨.and, [6,5]⟩,⟨.not, [10]⟩,⟨.and, [0,11]⟩,⟨.and, [9,5]⟩,⟨.and, [12,2]⟩,⟨.and, [3,13]⟩,⟨.or, [14,15]⟩,⟨.not, [16]⟩,⟨.and, [17,8]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 5) (p2 := 39) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130665__k13

theorem PEqualNP.Outside.V_meta_130665__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (62825881262841678 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (62825881262841678 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130665__k13.upper, PEqualNP.Outside.V_meta_130665__k13.lower⟩
