import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130654__k12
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
def Ja : Nat := 0xffff0000ffff0000
def Jb : Nat := 0xff00ff00ff00ff00
def Jc : Nat := 0xf0f0f0f0f0f0f0f0
def Jd : Nat := 0xcccccccccccccccc
def Je : Nat := 0xffffffff00000000
def Jf : Nat := 0xaaaaaaaaaaaaaaaa
def Jg : Nat := 0xfffffffff0f0f0f0
def Jh : Nat := 0xffaaffaaffaaffaa
def Ji : Nat := 4042322160
def Jj : Nat := 0x00aa00aa00aa00aa
def Jk : Nat := 0x8888888888888888
def Jl : Nat := 0x4444444444444444
def Jm : Nat := 0xfff0fff0fff0fff0
def Jn : Nat := 0xc0c0c0c0c0c0c0c0
def Jo : Nat := 0x3300330033003300
def Jp : Nat := 0x00ff00ff00000000
def Jq : Nat := 0x0f0f0f0f00000000
def Jr : Nat := 0xcc00cc00cc00cc00
def Js : Nat := 0x00f000f000f000f0
def Jt : Nat := 0x0a0a0a0a0a0a0a0a
def Ju : Nat := 3435973836
def Jv : Nat := 0xff0fff0f00000000
def Jw : Nat := 0xff00ff0000000000
def Jx : Nat := 0xa0a0a0a0a0a0a0a0
def Jy : Nat := 4278255360
def Jz : Nat := 4289396650
def JA : Nat := 0x3f3f3f3f00000000
def JB : Nat := 0xfafafafafafafafa
def JC : Nat := 0x0000fff00000fff0
def JD : Nat := 0x5050505050505050
def JE : Nat := 0xc0c0c0c0cccccccc
def JF : Nat := 0xffffffff00f000f0
def JG : Nat := 0x0f0a0f0a0f0a0f0a
def JH : Nat := 0xcc88cc88cc88cc88
def JI : Nat := 0xffffffffc0c0c0c0
def JJ : Nat := 0xff00ff00ffaaffaa
def JK : Nat := 0xff88ff88ff88ff88
def JL : Nat := 0xffffccccffffcccc
def JM : Nat := 0x0c0c0c0c0c0c0c0c
def JN : Nat := 0xaa00aa00aa00aa00
def JO : Nat := 0xf0a0f0a0f0a0f0a0
def JP : Nat := 0xf0f0f0f000000000
def JQ : Nat := 0x00cc00cc00cc00cc
def JR : Nat := 0x0000f0f00000f0f0
def JS : Nat := 0x0f000f000f000f00
def JT : Nat := 0xc4c4c4c4c4c4c4c4
def JU : Nat := 0xffffff00ffffff00
def JV : Nat := 2863311530
def JW : Nat := 0x0000aaaa0000aaaa
def JX : Nat := 0xccc0ccc0ccc0ccc0
def JY : Nat := 0xc0c4c0c4c0c4c0c4
def JZ : Nat := 0xffffffffff00ff00
def J0 : Nat := 0x0000cccc0000cccc
def J1 : Nat := 0x88888888cccccccc
def J2 : Nat := 0xcc44cc44cc44cc44
def J3 : Nat := 0xcccccccc00000000
def J4 : Nat := 0xf0fff0fff0f0f0f0
def J5 : Nat := 0xffffaaaaffffaaaa
def J6 : Nat := 0xffffffffaaaaaaaa
def J7 : Nat := 0x0044004400440044
def J8 : Nat := 0x00ff000000ff0000
def J9 : Nat := 0x5555555500000000
def Ka : Nat := 0xa0a0a0a0f0f0f0f0
def Kb : Nat := 0xf5f5f5f5f0f0f0f0
def Kc : Nat := 0xff44ff44ff44ff44
def Kd : Nat := 4293984240
def Ke : Nat := 0x00ff00ff00f000f0
def Kf : Nat := 0x0f0f0f0ff0f0f0f0
def Kg : Nat := 0x5500550055005500
def Kh : Nat := 0xa0a0a0a0aaaaaaaa
def Ki : Nat := 0xeeeeeeeeeeeeeeee
def Kj : Nat := 0xf0f05050f0f05050
def Kk : Nat := 0xff55ff5500000000
def Kl : Nat := 0xffc0ffc0ffc0ffc0
def Km : Nat := 0xffffcc00ffffcc00
def Kn : Nat := 0xfffff0f0fffff0f0
def Ko : Nat := 0x0000ff000000ff00
def Kp : Nat := 0x00f000f0f0f0f0f0
def Kq : Nat := 0x7070707070707070
def Kr : Nat := 0x7777777700000000
def Ks : Nat := 0xaaaaaaaa00000000
def Kt : Nat := 0xafafafafaaaaaaaa
def Ku : Nat := 0xcc0ccc0ccc0ccc0c
def Kv : Nat := 0xeeaaeeaaeeaaeeaa
def Kw : Nat := 0xf000f000f000f000
def Kx : Nat := 0xf0f0fafaf0f0fafa
def Ky : Nat := 0xff00cc00ff00cc00
def Kz : Nat := 0xff00ff00fff0fff0
def KA : Nat := 0xff50ff50ff50ff50
def KB : Nat := 0xffaaffaa00000000
def KC : Nat := 0xffcf0000cccc0000
def KD : Nat := 0xffffffff88888888
def KE : Nat := 0x00ff00fff0f0f0f0
def KF : Nat := 0x0f0f00000f0f0000
def KG : Nat := 0x2222222222222222
def KH : Nat := 0x22aa22aa22aa22aa
def KI : Nat := 0x30303030f0f0f0f0
def KJ : Nat := 0xa0aaa0aaa0aaa0aa
def KK : Nat := 0xaa0aaa0aaa0aaa0a
def KL : Nat := 0xaaaaaaaaffaaffaa
def KM : Nat := 0xccccccccc0c0c0c0
def KN : Nat := 0xf000f000f0f0f0f0
def KO : Nat := 0xfaf0faf0faf0faf0
def KP : Nat := 0xfcfcfcfcf0f0f0f0
def KQ : Nat := 0xff0aff0aff0aff0a
def KR : Nat := 0xffa0ffa0ffa0ffa0
def KS : Nat := 0xffffffff00aa00aa
def KT : Nat := 4287168392
def KU : Nat := 0x0088008800880088
def KV : Nat := 0x00aa00aaffaaffaa
def KW : Nat := 0x00cc00cccccccccc
def KX : Nat := 0x00fa00fa00fa00fa
def KY : Nat := 0x00ff00aa00ff00aa
def KZ : Nat := 0x0aaa0aaa0aaa0aaa
def K0 : Nat := 0x50505050f0f0f0f0
def K1 : Nat := 0x50f050f050f050f0
def K2 : Nat := 0x50fa50fa50fa50fa
def K3 : Nat := 0xafaaafaaafaaafaa
def K4 : Nat := 0xb0b0b0b0b0b0b0b0
def K5 : Nat := 0xcfcfcfcfcccccccc
def K6 : Nat := 0xf0a0f0a0ffaaffaa
def K7 : Nat := 0xf0f0f0f050505050
def K8 : Nat := 0xf0faf0faf0faf0fa
def K9 : Nat := 0xf4f4f4f4f4f4f4f4
def Qa : Nat := 0xf5f0f5f0f5f0f5f0
def Qb : Nat := 0xf7f7f7f7f0f0f0f0
def Qc : Nat := 0xf8f8f8f8f8f8f8f8
def Qd : Nat := 0xffaaffaaaaaaaaaa
def Qe : Nat := 0xfff00000fff00000
def Qf : Nat := 0xfff0fff0f0f0f0f0
def Qg : Nat := 0xfff5fff5f0f0f0f0
def Qh : Nat := 0xffff3300ffff3300
def Qi : Nat := 0xffffffff0a0a0a0a
def Qj : Nat := 0xffffffff0c0c0c0c
def Qk : Nat := 0xffffffff44444444
def Ql : Nat := 0xffffffff50505050
def Qm : Nat := 0xffffffffa0a0a0a0
def Qn : Nat := 0xfffffffff0a0f0a0
def Qo : Nat := 0x0000fafa0000fafa
def Qp : Nat := 0x000c000c000c000c
def Qq : Nat := 0x00880088cccccccc
def Qr : Nat := 0x00a000a0f0f0f0f0
def Qs : Nat := 0x00aa00aaaaaaaaaa
def Qt : Nat := 0x00c000c000c000c0
def Qu : Nat := 0x00c000c0cccccccc
def Qv : Nat := 0x00ff00ff00440044
def Qw : Nat := 0x0c0c0c0ccccccccc
def Qx : Nat := 0x0f080f080f080f08
def Qy : Nat := 0x0f0a0f0affaaffaa
def Qz : Nat := 0x30f030f030f030f0
def QA : Nat := 0x3330333033303330
def QB : Nat := 0x3333000033330000
def QC : Nat := 0x33aa33aa33aa33aa
def QD : Nat := 0x33f033f033f033f0
def QE : Nat := 0x33ff33ff00000000
def QF : Nat := 0x5f5f5f5f50505050
def QG : Nat := 0x7350735073507350
def QH : Nat := 0x80808080f0f0f0f0
def QI : Nat := 0x8c8c8c8c8c8c8c8c
def QJ : Nat := 0xa0f0a0f0a0f0a0f0
def QK : Nat := 0xaaaaaaaa00aa00aa
def QL : Nat := 0xaafaaafaaafaaafa
def QN : Nat := 0xbbbbbbbb00000000
def QO : Nat := 0xc0ccc0ccc0ccc0cc
def QP : Nat := 0xcc00cc00cccccccc
def QQ : Nat := 0xcccccc00cccccc00
def QR : Nat := 0xf050f050f050f050
def QS : Nat := 0xf0f00000f0f00000
def QT : Nat := 0xf0f0f0f000f000f0
def QU : Nat := 0xf0f0f0f0fafafafa
def QV : Nat := 0xf0f0f0f0fff0fff0
def QW : Nat := 0xf3f07350f3f07350
def QX : Nat := 0xfaaafaaafaaafaaa
def QY : Nat := 0xfafafafaf0f0f0f0
def QZ : Nat := 0xfcf0fcf0fcf0fcf0
def Q0 : Nat := 0xff003300ff003300
def Q1 : Nat := 0xff00ff000f000f00
def Q2 : Nat := 0xff00ff0055005500
def Q3 : Nat := 0xff00ff00f000f000
def Q4 : Nat := 0xff00ff00f0f0f0f0
def Q5 : Nat := 0xff00ff00ffccffcc
def Q6 : Nat := 0xff00ffaaff00ffaa
def Q7 : Nat := 0xff0cff0cff0cff0c
def Q8 : Nat := 0xffa0ffa0ffaaffaa
def Q9 : Nat := 0xffaaffaa0f0a0f0a
def Va : Nat := 0xffaaffaaf0a0f0a0
def Vb : Nat := 0xffc40000c0c40000
def Vc : Nat := 0xffc4ffc4c0c4c0c4
def Vd : Nat := 0xfff0ccc0fff0ccc0
def Ve : Nat := 0xfff0fff000000000
def Vf : Nat := 0xffff0a0affff0a0a
def Vg : Nat := 0xffff0c0cffff0c0c
def Vh : Nat := 0xffffffff00c000c0
def Vi : Nat := 0xffffffff0f0a0f0a
def Vj : Nat := 0xffffffff70707070
def Vk : Nat := 0xffffffffcc00cc00
def Vl : Nat := 0xfffffffff050f050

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
def s0_d_2 : List (List Nat) := [[Jf,Jd,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x2efe2efe2efe2efe
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(21845,3,[1,2,3],false),(65280,3,[0,1,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  unfold s1_Z
  simp only [List.forall_mem_cons]
  exact ⟨s1_s_0,s1_s_1,by simp⟩
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s1_QM : List Nat := [1,256,4096,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 2 2 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,4]]
def s1_d_3 : List (List Nat) := [[Jf,Jd,Kw,Jc],[Jd,Ki,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 2 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[Jf,Jd,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 2) (nx := s1_x_3) (decHints s1_P 5 [8500]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_4 : 1 = s1_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 0x024e024e024e024e
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (255,3,[1,0,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(255,3,[1,0,2],false),(3855,3,[0,1,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_s_0,s2_s_1,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,64,512]
def s2_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3,4]]
def s2_d_3 : List (List Nat) := [[JQ,Jf,Jd,Jc],[Jt,Jf,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 2 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[Jf,Jd,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 2) (nx := s2_x_3) (decHints s2_P 5 [131860]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 1 = s2_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 0xeac8eac8eac8eac8
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s3_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[Jf,Jd,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 0x000a73fa000a73fa
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (65535,5,[2,0,3,1],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (2863311530,4,[3,4,2,1],true) := mkSlice (w := 1) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_4 : SliceProp true s4_R s4_T (52428,3,[2,0,3],false) := mkSlice (w := 2) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_5 : SliceProp true s4_R s4_T (3342387,3,[0,2,4],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_6 : SliceProp true s4_R s4_T (13369548,3,[0,2,4],false) := mkSlice (w := 2) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_7 : SliceProp true s4_R s4_T (50529027,3,[0,3,4],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(65535,5,[2,0,3,1],false),(3435973836,5,[0,2,3,4],false),(2863311530,4,[3,4,2,1],true),(3855,3,[0,3,1],false),(52428,3,[2,0,3],false),(3342387,3,[0,2,4],false),(13369548,3,[0,2,4],false),(50529027,3,[0,3,4],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,s4_s_1,s4_s_2,s4_s_3,s4_s_4,s4_s_5,s4_s_6,s4_s_7,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(3,[]),(1,[]),(2,[]),(7,[]),(0,[]),(1,[(2,0,2)]),(4,[]),(6,[]),(0,[(0,2,3)]),(0,[(1,0,1)]),(1,[(2,1,3)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,4,5,6,7,8,9,12,13,14,17,19],[0,2,10,11,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16,32,64,128,256,512,4096,8192,16384,131072,524288]
def s4_QM : List Nat := [1,4,1024,2048,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 12 12 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,4,1,2,3,8,5,7,6,9,13,12,16,17,28,10],[11,14,15,40,19,22,30,31,32,34,18,20,21,23,24,25],[26,27,29,35,41,42,58,62,63,36,37,38,39,43,44,45],[46,49,50,52,53,55,57,59,60,61,64,65,68,77,78,79],[80,33,47,48,54,56,67,69,70,75,76,81,143,51,66,71],[72,73,74,82,83,86,89,93,94,95,105,106,107,108,109,111],[112,113,133,147,150,151,152,155,156,84,85,87,88,90,91,92],[96,97,98,99,100,101,102,103,104,110,114,115,116,117,118,119],[120,121,122,123,124,125,126,127,128,129,130,131,132,134,135,136],[137,138,139,140,141,142,144,145,146,148,149,153,154,157,158,159],[160,161]]
def s4_d_2 : List (List Nat) := [[Jj,QW,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 1 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[JR,Jf,Jb,Vd],[JC,Jf,Jc,Ky],[Jj,Jo,Kj,Ja],[Jj,QG,Jc,Ja],[Jo,K2,Jc,Ja],[K2,Jd,Jm,Ja],[Jf,QW,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 1) (nx := s4_x_2) (decHints s4_P 3 [45242]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 7 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[0x0000333000003330,JC,Jf,Jc,Jb],[JW,Jj,Jo,Jc,Ja],[0x0000ccc00000ccc0,JC,Jf,Jc,Jb],[J0,JC,Jf,Jc,Jb],[JR,Ko,Jf,Jd,Jm],[JR,Jt,Jf,Jb,JL],[JR,Jf,Jc,Ky,Jb],[JR,Jf,Jb,Jm,JL],[Qo,Jf,Jc,Jb,JL],[JC,Jj,Jf,Jd,Jc],[JC,Jo,Jf,Jc,Jb],[JC,QA,Jf,Jc,Jb],[JC,JN,Jf,Jd,Jc],[JC,Jf,Jr,Jc,Jb],[JC,Jf,Jr,Jc,Jm],[JC,Jf,JX,Jc,Jb],[JC,Jf,Jd,Jc,Jb],[JC,Jf,Jc,Jb,JL],[Jj,Jo,JD,Jc,Ja],[Jj,Jo,Jx,Jc,Ja],[Jj,Jo,Jc,Ja,J5],[Jj,QC,Jf,Jc,Ja],[Jj,JD,Jd,Jm,Ja],[Jj,Jf,Jc,Q0,Ja],[Jj,Jf,Jc,Ja,Qh],[Jj,Jd,Kj,Jb,Ja],[KX,Jo,Jf,Jc,Ja],[KY,Jo,Jf,Jc,Ja],[Jt,Jo,JN,Jc,Ja],[JS,Jf,Jc,Ja,Km],[Jo,JN,Jc,JB,Ja],[Jo,KK,Jc,Jb,Ja],[Jo,Jf,Kj,Jb,Ja],[Jo,Jf,Jc,KA,Ja],[Jo,Jf,Kx,Jb,Ja],[Jo,QL,Jc,Jb,Ja],[0x3310331033103310,Jf,Jc,KA,Ja],[QC,Jf,Jc,Jb,Ja],[QD,Jf,Jc,Jb,Ja],[QD,Jf,Jc,Jm,Ja],[K2,Jd,Jc,Jb,Ja],[0x5f0a5f0a5f0a5f0a,Jd,Jc,Jb,Ja],[QG,Jf,Jc,Jb,Ja],[KJ,Jd,Jc,Ja,JU],[JN,Jf,Jc,Ja,Qh],[JN,Jd,JB,Jm,Ja],[KK,Jd,JB,Jb,Ja],[Jf,Jr,Jc,Q6,Ja],[Jf,Jr,Jc,Qe,Jm],[Jf,Jr,Kx,Jb,Ja],[Jf,Jr,JB,Jm,Ja],[Jf,Jr,Jm,Ja,Kn],[Jf,0xccaaccaaccaaccaa,Jc,Jb,Ja],[Jf,JX,Jc,Jb,Qe],[Jf,Jd,Jc,Jb,0xffff000affff000a],[Jf,Jd,0xf0f0f0faf0f0f0fa,Jb,Ja],[Jf,Jd,KO,Ja,JU],[Jf,Jc,Ky,Jh,Ja],[Jf,Jc,Ky,Jm,Ja],[Jf,Jc,Jb,0xff55cc44ff55cc44,Ja],[Jf,Jc,Jb,0xffaacc88ffaacc88,Ja],[Jf,Jc,Jb,Vd,Ja],[Jf,Jc,Jb,Ja,0xffffcc44ffffcc44],[Jf,Jc,Jb,Ja,0xffffcc88ffffcc88],[Jf,Jc,Jb,Ja,0xffffccc0ffffccc0],[Jf,Jc,Jb,Vf,JL],[Jf,Jc,Jb,J5,Km],[Jf,Jc,Jm,Ja,Km],[Jd,Kj,Jb,Jh,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 7) (nx := s4_x_3) (decHints s4_P 22 [0x2b7b1ba0b4b6ba9b,0xb7b2b1b6bfb1b6b0,1096322]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 69 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[730144440490,Jf,Jd,Jc,Jb,Ja],[0x00000a0a00000a0a,Jf,Jd,Jc,Jb,Ja],[JW,Jj,Jd,Jc,Jb,Ja],[JW,Jt,Jd,Jc,Jb,Ja],[JW,Jo,Jf,Jc,Jb,Ja],[JW,Jf,Jr,Jc,Jb,Ja],[JW,Jf,Jd,Kj,Jb,Ja],[JW,Jf,Jd,Kx,Jb,Ja],[JW,Jd,Jc,JB,Jb,Ja],[JW,Jd,Jc,Jb,Jh,Ja],[0x0000cc000000cc00,Jf,Jc,Jb,Ja],[J0,Jj,Jf,Jc,Jb,Ja],[J0,Jt,Jf,Jc,Jb,Ja],[J0,Jf,Jc,JB,Jb,Ja],[J0,Jf,Jc,Jb,Jh,Ja],[J0,Jf,Jc,Jb,Jm,Ja],[JR,Ko,Jf,Jd,Jc,Jb],[JR,Jt,Jf,Jd,Jb,Ja],[JR,Jo,Jf,Jc,Jb,Ja],[JR,Jf,Jd,Jb,Jm,Ja],[JR,Jf,Jc,Jb,JL],[Qo,Jf,Jd,Jc,Jb,Ja],[Ko,Jj,Jf,Jd,Jc,Ja],[Ko,Jf,Jd,Jc,Jm,Ja],[0x0000ffaa0000ffaa,Jf,Jd,Jc,Jb,Ja],[JC,Jf,Jd,Jc,Jb],[JC,Jf,Jd,Jc,Jb,Jm],[JC,Jf,Jd,Jc,Jb,Ja],[0x000a000a000a000a,Jf,Jd,Jc,Jb,Ja],[Jj,JS,Jf,Jd,Jc,Ja],[Jj,Jo,Jf,Jc,Jb,Ja],[Jj,Jo,Jf,Jc,Ja],[Jj,JD,Jd,Jc,Jb,Ja],[Jj,Jx,Jd,Jc,Jb,Ja],[Jj,Jf,Jr,Jc,Jb,Ja],[Jj,Jf,J2,Jc,Jb,Ja],[Jj,Jf,Jd,Jc,Jb,Ja],[Jj,Jf,Jd,Jc,Jm,Ja],[Jj,Jf,Jd,Jc,Ja,JU],[Jj,Jf,0xcceecceecceeccee,Jc,Jb,Ja],[Jj,Jf,Jc,Jb,Ja,JL],[Jj,Jd,Jc,Jb,Ja,J5],[Js,Jo,Jf,Jc,Jb,Ja],[Js,Jf,Jd,JB,Jb,Ja],[KX,Jf,Jd,Jc,Jb,Ja],[KY,Jf,Jd,Jc,Jb,Ja],[Jt,Jo,Jf,Jc,Jb,Ja],[Jt,Kg,Jd,Jc,Jb,Ja],[Jt,JN,Jd,Jc,Jb,Ja],[Jt,Jf,Jr,Jc,Jb,Ja],[Jt,Jf,Jd,Jc,Jb,Ja],[Jt,Jf,Jd,Jb,Ja,Kn],[Jt,Jf,Jc,Jb,Ja,JL],[Jt,Jd,Jc,Jb,Ja,J5],[KZ,Jf,Jd,Jc,Jb,Ja],[JS,Jf,Jr,Jc,Ja],[JS,Jf,Jd,Jc,Ja,JU],[JG,Jf,Jd,Jc,Jb,Ja],[0x0f0f0a0a0f0f0a0a,Jf,Jd,Jc,Jb,Ja],[0x0f0f0f000f0f0f00,Jf,Jd,Jc,Jb,Ja],[KH,Jf,Jr,Jc,Jb,Ja],[KH,Jf,Jd,Jc,Jb,Ja],[0x2a2a2a2a2a2a2a2a,Jf,Jd,Jc,Jb,Ja],[Jo,JD,Jf,Jc,Jb,Ja],[Jo,Jx,Jf,Jc,Jb,Ja],[Jo,JN,Jf,Jc,Ja],[Jo,Jf,Jc,JB,Jb,Ja],[Jo,Jf,Jc,Jb,Jh,Ja],[Jo,Jf,Jc,Jb,Jm,Ja],[Jo,Jf,Jc,Jb,Ja,J5],[Jo,Jf,Jc,Jb,Ja,Kn],[Jo,Jf,Jc,Jb,Ja,JU],[QA,Jf,Jc,Jb,Jm,Ja],[0x3333330033333300,Jf,Jc,Jb,Ja,JU],[JD,Jf,Jd,Jb,Jm,Ja],[K1,Jf,Jd,Jb,Ja],[QI,Jf,Jc,Jb,Ja],[Jx,Jd,Jc,Jb,Jh,Ja],[KJ,Jf,Jd,Jc,Jb,Ja],[KJ,Jd,Jc,Jb,Ja],[0xa2a2a2a2a2a2a2a2,Jf,Jd,Jc,Jb,Ja],[JN,Jf,Jd,Jc,Jm,Ja],[JN,Jf,Jd,Jc,Ja,JU],[JN,Jd,Jc,JB,Jb,Ja],[KK,Jf,Jd,Jc,Jb,Ja],[KK,Jd,Jc,Jb,Ja],[0xaaa0aaa0aaa0aaa0,Jf,Jd,Jc,Jb,Ja],[0xaaaa00aaaaaa00aa,Jf,Jd,Jc,Jb,Ja],[0xaaaa0a0aaaaa0a0a,Jf,Jd,Jc,Jb,Ja],[0xaaaaaa00aaaaaa00,Jf,Jd,Jc,Jb,Ja],[Jf,0xaf00af00af00af00,Jd,Jc,Ja],[Jf,0xbb00bb00bb00bb00,Jd,Jc,Ja],[Jf,Jr,Kv,Jc,Jb,Ja],[Jf,Jr,Jc,JB,Jb,Ja],[Jf,Jr,Jc,Jb,Jh,Ja],[Jf,Jr,Jc,Jb,Jm,Ja],[Jf,Jr,Jc,Jb,Ja],[Jf,Jr,Jc,Jb,Ja,J5],[Jf,Jr,Jc,Jb,Ja,Km],[Jf,Jr,Jc,Jb,Ja,Kn],[Jf,Jr,Jc,Jb,Ja,JU],[Jf,Jr,Jc,Jm,Ja],[Jf,Ku,Jc,Jb,Ja],[Jf,J2,Jc,Jb,Ja],[Jf,JH,Jc,Jb,Ja],[Jf,JX,Jc,Jb,Jm,Ja],[Jf,JX,Jc,Jb,Ja],[Jf,QQ,Jc,Jb,Ja],[Jf,QQ,Jc,Jb,Ja,JU],[Jf,Jd,Kj,Jb,Ja],[Jf,Jd,Jc,Kx,Jb,Ja],[Jf,Jd,Jc,0xf0f0fff0f0f0fff0,Jb,Ja],[Jf,Jd,Jc,K8,Jb,Ja],[Jf,Jd,Jc,Qa,Jb,Ja],[Jf,Jd,Jc,KO,Jb,Ja],[Jf,Jd,Jc,Jb,Q6,Ja],[Jf,Jd,Jc,Jb,0xff00fff0ff00fff0,Ja],[Jf,Jd,Jc,Jb,KQ,Ja],[Jf,Jd,Jc,Jb,KA,Ja],[Jf,Jd,Jc,Jb,KR,Ja],[Jf,Jd,Jc,Jb,Qe,Jm],[Jf,Jd,Jc,Jb,Jm,Ja],[Jf,Jd,Jc,Jb,Ja,0xffff00aaffff00aa],[Jf,Jd,Jc,Jb,Ja,Vf],[Jf,Jd,Jc,Jb,Ja,Vg],[Jf,Jd,Jc,Jb,Ja,0xffff0f00ffff0f00],[Jf,Jd,Jc,Jb,Ja,0xffff4444ffff4444],[Jf,Jd,Jc,Jb,Ja,0xffff5500ffff5500],[Jf,Jd,Jc,Jb,Ja,0xffff8888ffff8888],[Jf,Jd,Jc,Jb,Ja,0xffffaa00ffffaa00],[Jf,Jd,Jc,Jb,Ja,Km],[Jf,Jd,Jc,Jb,Ja,0xfffffff0fffffff0],[Jf,Jd,Jc,Jb,Vg],[Jf,Jd,Jc,Kc,Ja],[Jf,Jd,Jc,KA,Ja],[Jf,Jd,Jc,Jm,Ja,JU],[Jf,Jd,Kx,Jb,Ja],[Jf,Jd,KO,Jb,Ja],[Jf,Jd,JB,Jb,Jm,Ja],[Jf,Jd,Jb,Jm,Ja,Kn],[Jf,Jc,JB,Jb,Ja,JL],[Jf,Jc,Q0,Jb,Ja],[Jf,Jc,Ky,Jb,Ja],[Jf,Jc,Jb,Jh,Ja,JL],[Jf,Jc,Jb,Jm,Ja,JL],[Jf,Jc,Jb,Ja,Qh],[Jf,Jc,Jb,Ja,Km],[QL,Jd,Jc,Jb,Ja],[K3,Jd,Jc,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 69) (nx := s4_x_4) (decHints s4_P 312 [0xd5dafc4bb0f1301f,0x9050f24b0cd1eda3,0x1b5b3b7b7178c071,0xb25b61b9b15b2b4b,0x21b180c4bfb5b9b2,0x5cab4c1c3c0b6b70,0x0231f07b7c302c6c,0xbbcbec80860f06d4,0x08fdcbebbb08dadb,0xdb41f80821c8eb18,0x030d032bc2d70f7d,0x102b20f8b29d8b1d,0xbb04d90f8080ad9c,0xd0dac8bac08a0fcb,0x2c7191d0dbab718f,0x2ad059d020521eb0,0xcbdac8d110f3c5bd,0xc05150520522dbcb,0xdc30f1904c97d6dc,0xdd1dc040f21f1cc7,0xf81e0f3171f0205c,0xc50f1319f0f06c00,0x3b313cd03b3023df,0x13b00fdd7134d131,0x05020505b20f03b7,0x0f1805b15b03b302,0xbd10f054b5ded128,0x0c0f78c00cdc4bcc,0xb751fc0f90fb9d0f,0xf0eca0f61f7cd0f9,0x4270f1019c40f930,5]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 149 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[JW,Jf,Jd,Jc,Jb,Ja],[J0,Jf,Jd,Jc,Jb,Ja],[J0,Jf,Jc,Jb,Ja],[JR,Jf,Jd,Jc,Jb,Ja],[Ko,Jf,Jd,Jc,Jb,Ja],[Jj,Jf,Jd,Jc,Jb,Ja],[JQ,Jf,Jd,Jc,Jb,Ja],[Js,Jf,Jd,Jc,Jb,Ja],[Jt,Jf,Jd,Jc,Jb,Ja],[JM,Jf,Jd,Jc,Jb,Ja],[JS,Jf,Jd,Jc,Jb,Ja],[Jo,Jf,Jc,Jb,Ja],[Jl,Jf,Jd,Jc,Jb,Ja],[JD,Jf,Jd,Jc,Jb,Ja],[Kg,Jf,Jd,Jc,Jb,Ja],[Jk,Jf,Jd,Jc,Jb,Ja],[Jx,Jf,Jd,Jc,Jb,Ja],[JN,Jf,Jd,Jc,Jb,Ja],[Jf,Jn,Jd,Jc,Jb,Ja],[Jf,Jr,Jd,Jc,Jb,Ja],[Jf,Jr,Jc,Jb,Ja],[Jf,Jd,Kw,Jc,Jb,Ja],[Jf,Jd,Jc,JB,Jb,Ja],[Jf,Jd,Jc,Jb,Jh,Ja],[Jf,Jd,Jc,Jb,Jm,Ja],[Jf,Jd,Jc,Jb,Ja,J5],[Jf,Jd,Jc,Jb,Ja,Kn],[Jf,Jd,Jc,Jb,Ja,JU],[Jf,Jc,Jb,Ja,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 149) (nx := s4_x_5) (decHints s4_P 511 [0xae5f74f9b130266f,0x7b0c40bc4f064ffb,0x017401b2b6426b1c,0x6f0ab17070301303,0x6c262c5c03c4c230,0x17c20d4f193f4260,0xb083f403bcbdb2bb,0x68c0eb560184f03a,0x04f170f321f0203b,0xd4d00b25f248b94f,0x8d2dac85d6b9d043,0x22f540eb7d9c6d2c,0x3f53f246f4150501,0x90f1ad272ff3f136,0x5f28be4f04030202,0xed7b00fcddd141a3,0x0143f47cdc3cfdbc,0x56f4031306b5f45f,0xc5255f72f33f23f0,0x6f22f310f020b0f9,0x20f0e0fbc30ff0f2,0x0f01b01f72dac40f,0x17091fbb81f790f5,0x03014265fc3fc5f0,0xb3f0d5ff4f13f134,0x04a1f2e0f13d4242,0x1305cd4275f02a4f,0x05fcc131014285f0,0x0f02f0f4db1f1420,0x295f003f2f5fb4f8,0x1fc1f020f54dde1f,0x061f403120171f4d,0xf130303012a5f013,0x5d02f0edf1f51fd3,0xb36fe3f0312b32f9,0x2f1b0f062f12f19a,0x202031f409052f94,0xf1f3400ce1f42410,0xad92f4cc4cb2f30f,0xb1f060f42a0f404b,0x14f4040f02f1c404,0x80fc0f425cc2f343,0xf6dc1fa1f92fec42,0xf50f62f12f108b73,0x6cd2fe2f30334f24,0xf8c82f1cba2f0202,0x00f4fc1d0d11f615,0x42340601f32f429d,0x2fa4dc246bd40d0f,0x2011fa2f203281f4,0x1f52f0b4a3f7dd1f,0xff2f30344f54f069,0x020641f11f210f82,0xf2368dc2f5fdb2f2,0x003616f363db65d2]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
def s4_x_6 := toC16 s4_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_6 : 29 = s4_d_6.length := rfl
def s4_d_7 : List (List Nat) := [[Jf,Jd,Jc,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_7 : LevelN true s4_T 7 s4_d_7 := levelStep_fast (nl := 29) (nx := s4_x_6) (decHints s4_P 36 [0xc4c0ceb3b3c36c9c,0xc3bb0bfc65c2b8c7,0x6ba8b362cfbdbcb1,0x1d7b0d6ab9bec60f,27]) s4_cfg s4_l_6 s4_n_6 rfl (by decide +kernel)
def s4_x_7 := toC16 s4_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_7 : 1 = s4_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 8 := lowSearch s4_B s4_l_7 (by decide +kernel)

def s5_T : Nat := 0x002feeee002feeee
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (16711935,5,[0,1,4,2],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (5570645,3,[1,4,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (15728880,3,[0,1,4],false) := mkSlice (w := 4) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (50529027,3,[0,4,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(16711935,5,[0,1,4,2],false),(5570645,3,[1,4,2],false),(15728880,3,[0,1,4],false),(50529027,3,[0,4,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,s5_s_1,s5_s_2,s5_s_3,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(1,[]),(0,[]),(0,[(0,2,3)]),(0,[(1,0,1)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,16,17,18,19,21],[0,4,8,12,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,2097152]
def s5_QM : List Nat := [1,16,256,4096,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 6 6 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,14,15,16,12],[13,17,18,19]]
def s5_d_3 : List (List Nat) := [[0x2f2f22222f2f2222,Jd,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 1 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[0x000f0000000f0000,J8,Jf,Jd,Ja],[0x00f0000000f00000,J8,Jf,Jd,Ja],[J8,KF,Jf,Jd,Ja],[J8,KG,Jd,Jc,Ja],[J8,Jf,Jd,QS,Ja],[J8,Jd,Ki,Jc,Ja],[KY,Jf,Jd,Jc,Ja],[0x00ff00cc00ff00cc,Jf,Jd,Jc,Ja],[KF,KG,Jd,Jb,Ja],[KF,Jd,Ki,Jb,Ja],[KG,Jc,Jb,Ja,JL],[QB,Ki,Jc,Jb,Ja],[Jf,0xddddccccddddcccc,Jc,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 1) (nx := s5_x_3) (decHints s5_P 4 [24903]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 13 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[J8,Jf,Jd,Jc,Ja],[KF,Jf,Jd,Jb,Ja],[KG,Jd,Jc,Jb,Ja],[QB,Jf,Jd,Jc,Jb,Ja],[0x5555000055550000,Jf,Jd,Jc,Jb,Ja],[Jf,Jd,Ki,Jc,Jb,Ja],[Jf,Jd,QS,Jb,Ja],[Jf,Jd,Jc,Jb,Ja,J5],[Jf,Jd,Jc,Jb,Ja,JL],[Jd,Ki,Jc,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 13) (nx := s5_x_4) (decHints s5_P 49 [0x11b2b08a90b1678b,0xb6b921b0203b2028,0x103b4b10a4140207,0x00b52b056b05025b]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 10 = s5_d_5.length := rfl
def s5_d_6 : List (List Nat) := [[Jf,Jd,Jc,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 10) (nx := s5_x_5) (decHints s5_P 25 [0x0a5b201082b0b23b,0x06371014b0391b03]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_x_6 := toC16 s5_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_6 : 1 = s5_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 0x02eefeee02eefeee
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(855651072,3,[0,2,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,25],[0,4,8,16,20,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432]
def s6_QM : List Nat := [1,16,256,65536,1048576,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1]]
def s6_d_5 : List (List Nat) := [[Jf,Jd,Jc,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [1]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 1 = s6_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def stop_T : Nat := 0x007fffff3074f0f0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,18,19),(1,16,18),(2,0,4),(3,18,26),(4,2,18),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446462603027742720,8,[2,0,5,1,3],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,7,[5,2,0,3,4],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (6148914691236517205,6,[2,5,1,4,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (57421771435671756,5,[5,2,4,0],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (71776119077928960,5,[5,2,1,0],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (12297641735351828480,5,[2,5,1,3],false) := mkSlice (w := 17) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (17361376567555522560,4,[1,3,5,0],true) := mkSlice (w := 20) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (13369548,3,[2,4,0],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (16711680,3,[2,1,0],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1145324612,3,[2,4,3],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1431633920,3,[2,1,3],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (38281180957114504,3,[5,2,4],false) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (47850746051952640,3,[5,2,1],false) := mkSlice (w := 17) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (289360691352306692,3,[5,4,3],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1224997790627664128,3,[2,5,4],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1229764173535182848,3,[2,5,3],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (2449995581255328256,3,[2,5,4],false) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (2459528347070365696,3,[2,5,3],false) := mkSlice (w := 17) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(18446462603027742720,8,[2,0,5,1,3],false),(14757395258967641292,7,[5,2,0,3,4],false),(6148914691236517205,6,[2,5,1,4,3],false),(57421771435671756,5,[5,2,4,0],false),(71776119077928960,5,[5,2,1,0],false),(12297641735351828480,5,[2,5,1,3],false),(17361376567555522560,4,[1,3,5,0],true),(13369548,3,[2,4,0],false),(16711680,3,[2,1,0],false),(1145324612,3,[2,4,3],false),(1431633920,3,[2,1,3],false),(38281180957114504,3,[5,2,4],false),(47850746051952640,3,[5,2,1],false),(289360691352306692,3,[5,4,3],false),(1224997790627664128,3,[2,5,4],false),(1229764173535182848,3,[2,5,3],false),(2449995581255328256,3,[2,5,4],false),(2459528347070365696,3,[2,5,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(16,[]),(7,[]),(13,[]),(5,[]),(10,[]),(3,[]),(6,[]),(2,[]),(4,[]),(3,[(1,0,1)]),(11,[]),(15,[]),(1,[(1,0,1)]),(1,[]),(8,[]),(0,[(2,0,4),(1,5,2)]),(0,[(2,0,2)]),(9,[]),(14,[]),(0,[(0,1,3)]),(0,[(2,1,4)]),(0,[(1,0,2)]),(0,[(2,0,4),(1,0,2)]),(0,[(0,0,3),(1,5,2)]),(17,[]),(0,[(2,0,2),(1,0,4)]),(0,[(1,1,4),(1,0,2)]),(0,[(2,1,4),(1,0,2)]),(0,[]),(1,[(2,0,1)]),(0,[(2,0,4),(3,5,2)]),(0,[(2,0,4)]),(0,[(2,0,2),(1,1,4)]),(0,[(0,1,3),(1,5,4)]),(0,[(1,0,4),(2,5,2)]),(0,[(2,2,4),(1,1,4)]),(0,[(3,0,2)]),(0,[(1,1,4)]),(0,[(2,2,4)]),(0,[(1,0,4)]),(0,[(1,2,4)]),(0,[(0,0,2)]),(0,[(3,0,2),(3,5,3)]),(0,[(0,1,3),(1,0,2)]),(0,[(3,1,3),(1,0,2)]),(0,[(3,2,3)]),(0,[(0,0,3)]),(0,[(2,1,2),(1,5,4)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(0,0,3),(1,0,2)]),(0,[(3,0,3)]),(0,[(3,1,3),(0,0,3)]),(12,[]),(0,[(2,3,4)]),(0,[(2,1,2)]),(0,[(0,0,1)]),(0,[(3,1,3),(0,0,3),(1,0,2)]),(0,[(3,2,3),(0,1,3)]),(0,[(3,2,4),(1,0,2)]),(0,[(0,2,4),(1,0,2)]),(0,[(0,1,2)]),(0,[(3,0,1)]),(0,[(1,1,4),(0,5,3)]),(0,[(2,2,4),(3,5,0)]),(0,[(0,0,3),(3,5,2)]),(0,[(0,2,3),(3,5,0)]),(0,[(2,0,2),(2,1,4)]),(0,[(0,2,4),(1,1,4),(1,0,2)]),(0,[(0,1,2),(3,5,0)]),(0,[(3,0,1),(3,5,3)]),(0,[(2,0,2),(3,1,3)]),(0,[(3,1,3),(1,5,4)]),(0,[(2,0,2),(0,1,3)]),(0,[(2,1,4),(3,5,3)]),(0,[(0,1,3),(3,5,0)]),(0,[(2,0,2),(2,0,4)]),(0,[(2,0,2),(3,0,3)]),(0,[(3,0,3),(1,5,2)]),(0,[(2,0,2),(0,0,3)]),(0,[(2,1,2),(3,5,0)]),(0,[(3,0,2),(3,5,1)]),(0,[(3,1,3),(3,0,2)]),(0,[(1,0,2),(0,2,4),(3,6,0)]),(0,[(3,2,3),(3,5,0)]),(0,[(2,0,2),(3,1,3),(0,0,3)]),(0,[(3,1,3),(0,0,2)]),(0,[(2,1,4),(0,5,3)]),(0,[(1,0,2),(2,5,4)]),(0,[(2,0,2),(1,5,4)]),(0,[(1,1,4),(2,1,2),(1,6,4)]),(0,[(1,1,4),(1,0,2),(2,6,4)]),(0,[(1,1,4),(2,0,2),(1,6,4)]),(0,[(3,0,1),(1,5,4)]),(0,[(0,0,1),(1,5,4)]),(0,[(3,0,2),(3,1,3),(1,5,6)]),(0,[(1,2,4),(3,5,0)]),(0,[(2,0,1),(2,1,2),(1,6,4)]),(0,[(3,1,3),(1,5,2),(3,4,6)]),(0,[(2,2,4),(1,1,4),(3,6,3)]),(0,[(2,2,4),(1,1,4),(0,6,3)]),(0,[(0,0,3),(3,1,3),(1,6,4)]),(0,[(0,1,3),(2,0,4)]),(0,[(0,1,3),(1,0,4)]),(0,[(3,1,3),(1,0,4)]),(0,[(1,0,4),(0,1,3),(1,6,4)]),(0,[(0,1,3),(1,5,0)]),(0,[(3,1,3),(0,1,3),(3,6,0)]),(0,[(3,2,3),(1,5,4)]),(0,[(2,3,4),(2,2,4)]),(0,[(3,0,3),(1,5,4)]),(0,[(0,0,3),(1,5,4)]),(0,[(2,1,4),(2,0,4),(1,6,2)]),(0,[(2,2,4),(1,1,4),(2,6,2)]),(0,[(1,1,4),(2,0,4),(1,6,2)]),(0,[(3,1,3),(2,2,4)]),(0,[(3,1,3),(2,0,4)]),(0,[(0,1,3),(1,2,4)]),(0,[(3,1,3),(1,2,4)]),(0,[(0,1,3),(2,0,4),(1,6,2)]),(0,[(3,2,3),(0,1,3),(1,6,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,7,12,13,14,15,18,20,21,22,28,29,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54],[0,1,2,3,8,9,10,11,16,17,19,23,24,25,26,27,30,31,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,64,128,4096,8192,16384,32768,262144,1048576,2097152,4194304,268435456,536870912,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984]
def stop_QM : List Nat := [1,2,4,8,256,512,1024,2048,65536,131072,524288,8388608,16777216,33554432,67108864,134217728,1073741824,2147483648,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 121 121 134217727 37 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656,18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,2,1,5,3,4,6,17,8,14,7,11,10,9,18,12],[24,13,53,29,15,121,20,22,30,122,123,124,138,35,126,132],[141,23,25,139,140,19,26,27,33,47,125,127,131,137,144,154],[156,16,31,34,42,128,129,130,134,135,143,145,146,148,149,152],[153,183,252,350,21,32,36,37,38,39,40,41,52,133,136,147],[150,151,155,157,159,160,162,164,269,341,380,45,46,50,51,54],[56,57,61,66,67,70,73,75,158,163,165,167,169,185,203,209],[221,225,241,253,260,266,307,334,445,452,43,44,49,55,59,60],[63,64,69,71,72,74,82,87,98,142,161,170,174,178,184,190],[191,211,212,213,217,222,223,227,233,254,267,268,285,292,296,316],[332,340,342,425,476,508,48,58,62,65,68,78,79,80,81,84],[86,89,106,166,168,171,173,175,176,177,186,188,189,192,193,194],[195,202,204,206,207,208,214,218,219,220,231,232,234,235,236,237],[239,240,242,243,247,249,250,257,263,264,270,271,272,273,274,284],[287,288,289,298,306,308,313,314,315,317,319,322,324,325,326,330],[333,335,336,343,345,348,352,354,359,368,375,381,382,383,384,396],[397,401,403,405,407,408,411,422,426,429,447]]
def stop_d_2 : List (List Nat) := [[Jh,Vb,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_2 : 1 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[Jc,Jb,0xff4fff0f44440000,KC],[Jc,Jh,Vb,Je],[Jh,Vc,Ja,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 3 [11250667]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 3 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[0x00cf000000cc0000,Jf,Jc,Jv,KC],[0x5545000044440000,Jc,Jb,Jv,KC],[Jf,Jb,Jv,KC,0xfffff0f0fcfcf0f0],[JY,Jw,Jh,Ja,Jg],[Jc,Jh,Vc,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 3) (nx := stop_x_3) (decHints stop_P 5 [1013544889100]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 5 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[Ji,J7,Jn,Jb,Ja,Je],[Ji,JM,JH,Jb,Ja,Je],[Ji,Jl,JX,Jb,Ja,Je],[Ji,Jf,JY,Jb,Ja,Je],[Ji,JY,Jb,Jh,Ja,Je],[Ji,JT,Jb,Jh,Ja,Je],[Ji,Jd,JK,Jm,Ja,Je],[Ji,Jd,Jh,Kl,Ja,Je],[Jy,Jf,JT,Jb,Ja,Jg],[Jz,Jx,Jd,Jb,Ja,Jg],[Jz,Jd,JO,Jb,Ja,Jg],[J7,Jn,Jb,Ja,Je,Jg],[KV,Jq,Jd,Jc,Jh,Ja],[KV,Jd,Jc,Jh,Ja,Jg],[KE,Jd,Jc,Jh,Ja,Je],[KE,Jd,Jc,Jh,Ja,Jg],[JM,JH,Jb,Ja,Je,Jg],[JG,Jd,Jw,Jh,Ja,Jg],[Kf,Jd,Jc,Jb,Jh,Ja],[JA,Jl,Jn,Jb,Ja,Jg],[JA,Jl,Jc,Jb,Ja,JI],[JA,Jd,Jc,0xff80ff80ffaaffaa,Ja],[Jl,JX,Jb,Ja,Je,Jg],[Jk,Ku,Jb,Ja,Je,Jg],[J1,Jc,JJ,Ja,Je],[Ka,Jd,JJ,Ja,Je],[Jf,Jc,Jb,Jv,KC],[Jn,J2,Jb,Ja,Je,Jg],[Jn,Jb,Kc,Ja,Je,Jg],[JE,Jc,0xff80ff80ff88ff88,Ja,Je],[JY,JO,Jc,Jb,Ja,Je],[JY,Jc,Jw,Jh,Ja,Je],[JY,Jb,Jh,Ja,Je,Jg],[JT,Jb,Jh,Ja,Je,Jg],[JH,Jc,Jb,Ja,Je,Qj],[Jd,JO,Jw,Jh,Ja,Jg],[Jd,Jc,J4,JK,Ja,Je],[Jd,Jc,Jw,Jh,Ja,Qn],[Jd,Jc,Q4,Jh,Ja,Je],[Jd,Jc,Jb,Jh,0xffff0000f0f50000,Je],[Jd,Jc,Jv,Q8,Ja],[Jd,Jc,Kk,Jh,Ja,Jg],[Jd,JK,Jm,Ja,Je,Jg],[Jd,Jh,Kl,Ja,Je,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 5) (nx := stop_x_4) (decHints stop_P 20 [0x21fb2eb1910c2b3c,0x02b500c0cfc50bab]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 44 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[252317450,Jd,Jc,Jb,Jh,Ja,Je],[JV,J1,Jc,Jb,Ja,Je],[JV,Ka,Jd,Jb,Ja,Je],[Ju,Ji,Jk,Jc,Jb,Ja,Je],[Ju,Ji,Jf,Jn,Jb,Ja,Je],[Ju,KU,Jc,Jb,Ja,Je],[Ju,KI,Jf,Jc,Jb,Ja,Je],[Ju,Kq,Jk,Jc,Jb,Ja,Je],[Ju,Kq,Jf,Jc,Jb,Ja,Je],[Ju,Kr,Jk,Jc,Jb,Ja],[Ju,Jk,Jc,Qc,Jb,Ja,Je],[Ju,Jk,Jc,Jb,Ja,Je,Jg],[Ju,Jk,Jc,Jb,Ja,KD],[Ju,Jf,Jn,Jb,Ja,Je,Jg],[Ju,JH,Jc,Jb,Ja,Je],[Ju,Jc,Jb,JK,Ja,Je],[4037079200,Jd,Jc,Jb,Jh,Ja,Je],[Ji,Qp,Jf,Jd,Jb,Ja,Je],[Ji,J7,Jd,Jc,Jb,Ja,Je],[Ji,Jj,Jd,Jb,Jm,Ja,Je],[Ji,JQ,Jf,Jn,Jb,Ja,Je],[Ji,0x00cc00ccc0ccc0cc,Jf,Jc,Jb,Ja,Je],[Ji,KW,Jf,Jc,Jb,Ja,Je],[Ji,Js,Jd,Jb,Jh,Ja,Je],[Ji,Jp,Jd,Jc,Jh,Ja,Je],[Ji,Jt,Jd,Jb,Jh,Ja,Je],[Ji,JM,Jd,Jb,Jh,Ja,Je],[Ji,JG,Jf,Jd,Jb,Ja,Je],[Ji,JG,Jd,Jb,Jh,Ja,Je],[Ji,Jq,Jd,Jc,Jb,Jh,Ja],[Ji,Kf,Jf,Jd,Jb,Ja,Je],[Ji,Jl,Jn,Jb,Ja,Je],[Ji,Jl,Jd,Jb,Jm,Ja,Je],[Ji,Jk,Jd,Jb,Jm,Ja,Je],[Ji,J1,Jf,Jc,Jb,Ja,Je],[Ji,Jx,Jd,Jb,Jh,Ja,Je],[Ji,Kh,Jd,Jb,Ja,Je],[Ji,Jf,JE,Jc,Jb,Ja,Je],[Ji,Jf,JE,Jb,Ja,Je],[Ji,Jf,QO,Jc,Jb,Ja,Je],[Ji,Jf,JT,Jb,Ja,Je],[Ji,Jf,JX,Jd,Jb,Ja,Je],[Ji,Jf,Jd,QV,Jb,Ja,Je],[Ji,Jf,Jd,Qa,Jb,Ja,Je],[Ji,Jf,Jd,Kb,Jb,Ja,Je],[Ji,Jf,Jd,QZ,Jb,Ja,Je],[Ji,Jf,Jd,Jb,KQ,Ja,Je],[Ji,Jf,Jd,Jb,KR,Ja,Je],[Ji,Jf,Jd,Jb,Kl,Ja,Je],[Ji,Jf,Jd,Jb,Qf,Ja,Je],[Ji,KL,Jd,Jc,Jb,Ja,Je],[Ji,K3,Jd,Jc,Jb,Ja,Je],[Ji,Kt,Jd,Jc,Jb,Ja,Je],[Ji,Jn,Jd,Jb,Jh,Ja,Je],[Ji,JH,Jd,Jc,Jb,Ja,Je],[Ji,Jd,Kv,Jc,Jb,Ja,Je],[Ji,Jd,JO,Jb,Jh,Ja,Je],[Ji,Jd,Jc,Jw,Jh,Ja,Je],[Ji,Jd,Jc,Q1,Jh,Ja,Je],[Ji,Jd,Jc,Jb,JK,Ja,Je],[Ji,Jd,Jc,Jb,Qd,Ja,Je],[Ji,Jd,Jc,Jb,0xffaaffaaafaaafaa,Ja,Je],[Ji,Jd,Jc,Jb,Jh,Ja,Jg],[Ji,Jd,Jc,Kz,Jh,Ja,Je],[Ji,Jd,Jb,Jh,Jm,Ja,Je],[4126209520,Jf,Jd,Jc,Jb,Ja,Je],[4243651824,Jf,Jd,Jc,Jb,Ja,Je],[Jy,Ke,Jf,Jd,Jc,Ja,Je],[Jy,Ke,Jf,Jd,Jc,Ja,Jg],[Jy,Jt,Jf,Jd,Jb,Ja,Jg],[Jy,Jx,Jf,Jd,Jb,Ja,Jg],[Jy,Jf,JT,Jc,Jb,Ja,Je],[Jy,Jf,Jd,Jc,Jb,Ja,Qm],[Jy,Jf,Jd,Jc,JJ,Ja,Je],[Jy,Jf,Jd,Jc,Kz,Ja,Je],[4278910730,Jf,Jd,Jc,Jb,Ja,Je],[4279041804,Jf,Jd,Jc,Jb,Ja,Je],[KT,Jk,Jd,Jc,Jb,Ja,Je],[KT,Jf,Jd,Jc,Jb,Ja,Je],[KT,Jd,Jc,Jb,JK,Ja,Je],[4288741280,Jf,Jd,Jc,Jb,Ja,Je],[Jz,Jj,Jd,Jc,Jb,Ja,Je],[Jz,Jp,Jd,Jc,Jh,Ja],[Jz,Jp,Jd,Jc,Jh,Ja,Je],[Jz,Jq,Jf,Jd,Jc,Jb,Ja],[Jz,Jq,Jd,Jc,Jb,Jh,Ja],[Jz,Jk,Jd,Jc,Jb,Ja,Je],[Jz,Jx,Jd,Jc,Jb,Ja,Je],[Jz,Jf,Jd,Jc,Jb,Ja,Jg],[Jz,Jf,Jd,Jc,JJ,Ja,Je],[Jz,JH,Jd,Jc,Jb,Ja,Je],[Jz,Jd,JO,Jc,Jb,Ja,Je],[Jz,Jd,Jc,Jw,Jh,Ja,Je],[Jz,Jd,Jc,Jb,Jh,Ja,Jg],[Jz,Jd,Jc,JJ,Jh,Ja,Je],[4290838464,Jf,Jd,Jc,Jb,Ja,Je],[Kd,Jj,Jd,Jc,Jb,Ja,Je],[Kd,Jl,Jd,Jc,Jb,Ja,Je],[Kd,Jk,Jd,Jc,Jb,Ja,Je],[Kd,Jd,Jc,Jb,Jh,Ja,Je],[J7,Jp,Jd,Jc,Ja,Je],[J7,Jn,Jc,Jb,Ja,Je],[J7,Jd,Jc,Jb,Ja,Je,Jg],[0x00500050f0f0f0f0,Jd,Jc,Jb,Jh,Ja,Je],[KU,Jd,Jc,Jb,Ja,Je,Jg],[Qq,Jj,Jc,Jb,Ja,Je],[Qq,Jf,Jc,Jb,Ja,Je],[0x00a000a0aaaaaaaa,Jd,Jc,Jb,Jv,Ja],[Qr,Jj,Jd,Jb,Ja,Je],[Qr,Jf,Jd,Jb,Ja,Je],[Jj,Js,Jd,Jb,Ja,Je,Jg],[Jj,JM,Jd,Jb,Ja,Je,Jg],[Jj,JG,Jd,Jc,Jb,Ja,Je],[Jj,JA,Jd,Jc,Jb,Ja],[Jj,J1,Jc,Jb,Ja,Je],[Jj,Ka,Jd,Jb,Ja,Je],[Jj,Jn,Jd,Jb,Ja,Je,Jg],[Jj,JE,Jc,Jb,Ja,Je],[Jj,Jd,Jc,J4,Jb,Ja,Je],[Jj,Jd,Jc,Kb,Jb,Ja,Je],[Jj,Jd,Jc,KP,Jb,Ja,Je],[Jj,Jd,Jc,Jb,Jv,Ja],[Jj,Jd,Jc,Jb,Kk,Ja,Jg],[Jj,Jd,Jc,Jb,Qg,Ja,Je],[Jj,Jd,Jc,Jb,Ja,Je,JF],[Jj,Jd,Jc,Jb,Ja,Je,Ql],[Jj,Jd,Jc,Jb,Ja,Je,JI],[Jj,Jd,Jc,Jb,Ja,Je,Vl],[Jj,Jd,Jc,Jb,Ja,KS,Jg],[Jj,Jd,Jc,Jb,Ja,JF],[Jj,Jd,Jc,Jb,Ja,JI],[Jj,Jd,Jc,Jh,Ja,Je,Jg],[Jj,Jd,Kb,Jb,Ja,Je],[Jj,Jd,Jb,Jm,Ja,Je,Jg],[Jj,Jd,Jb,Qg,Ja,Je],[0x00aa00aa0aaa0aaa,Jd,Jc,Jb,Ja,Je,Jg],[Qs,Jd,Jc,Jb,Ja,Je,Jg],[KV,Jd,Jc,Jh,Ja,Je],[0x00af00af00aa00aa,Jd,Jc,Jb,Ja,Je],[Qt,Jf,Jd,Jb,Ja,Je,Jg],[Qu,Jf,Jc,Jb,Jv,Ja],[Qu,Jf,Jc,Jb,Ja,Je],[JQ,Jf,Jn,Jb,Ja,Je,Jg],[JQ,Jf,Jc,Jb,Ja,Je,JI],[JQ,Jf,Jc,Jb,Ja,JI],[KW,Jf,Jc,Jb,Ja,Je,Jg],[Js,Jl,Jd,Jb,Ja,Je,Jg],[Js,Jk,Jd,Jb,Ja,Je,Jg],[Js,Jf,Jd,Jb,Jv,Ja,Jg],[Js,Jf,Jd,Jb,Ja,JF,Jg],[Js,Jd,Jb,Jh,Ja,Je,Jg],[Kp,Jf,Jd,Jb,Jv,Ja],[Kp,Jf,Jd,Jb,Ja,Je,Jg],[Kp,Jf,Jd,Jb,Ja,Jg],[Jp,JG,Jd,Jc,Jh,Ja,Je],[Jp,KL,Jd,Jc,Ja,Je],[Jp,JH,Jd,Jc,Ja,Je],[Jp,Jd,Kv,Jc,Ja,Je],[Jp,Jd,KN,Jc,Jh,Ja,Je],[Jp,Jd,JO,Jc,Jh,Ja,Je],[Jp,Jd,Jc,J4,Jh,Ja,Je],[Jp,Jd,Jc,JK,Ja,Je],[Jp,Jd,Jc,KB,Jh,Ja],[Jp,Jd,Jc,Jh,Ja,Je,Jg],[Qv,Jl,Jd,Jc,Ja,Je],[Qv,Jf,Jd,Jc,Ja,Je],[Ke,Jd,Jc,Jh,Ja,Je],[Ke,Jd,Jc,Jh,Ja,Je,Jg],[KE,Jf,Jd,Jc,Jb,Ja,Je],[KE,Jf,Jd,Jc,Jb,Ja,Jg],[0x00ff00ffff00ff00,Jf,Jd,Jc,Ja,Je],[Jt,Jd,Jb,Jh,Ja,Je,Jg],[0x0a0a0a0aff0aff0a,Jf,Jd,Jc,Jb,Ja,Je],[KZ,Jd,Jc,Jb,Ja,Je,Jg],[JM,JH,Jc,Jb,Ja,Je],[JM,Jd,Jb,Jh,Ja,Je,Jg],[Qw,Jk,Jc,Jb,Ja,Je],[JS,Jf,Jd,Jc,JJ,Ja,Je],[0x0f000f000f0a0f0a,Jf,Jd,Jc,JJ,Ja,Je],[0x0f000f00afaaafaa,Jf,Jd,Jc,Jb,Ja,Je],[0x0f000f00fff0fff0,Jf,Jd,Jc,Jb,Ja,Je],[Qx,Jk,Jd,Jc,Jb,Ja,Je],[Qx,Jd,Jc,Jb,JK,Ja,Je],[JG,Jk,Jd,Jc,Jb,Ja,Je],[JG,JY,Jc,Jb,Jh,Ja,Je],[JG,JH,Jd,Jc,Jb,Ja,Je],[JG,Jd,JO,Jc,Jb,Ja,Je],[JG,Jd,Jc,Jw,Jh,Ja,Je],[JG,Jd,Jb,Jh,Ja,Je,Jg],[JG,0xcfcecfcecfcecfce,Jc,Jb,Jh,Ja,Je],[Qy,Jf,Jd,Jc,Jb,Ja,Je],[Qy,Jd,Jc,Jb,Jh,Ja,Je],[Jq,Jl,Jn,Jc,Jb,Ja,Je],[Jq,Jf,Jd,Jc,Jb,Ja,JF],[Jq,Jf,Jd,Jc,Jb,Ja,JI],[Jq,Jd,Jc,Jw,Jh,Ja],[Kf,Jf,Jd,Jc,Jb,Ja],[Kf,Jf,Jd,Jc,Jb,Ja,Je],[Kf,Jf,Jd,Jb,Ja,Je],[Kf,Jf,Jd,Jb,Ja,Je,Jg],[0x0faf0faf00aa00aa,Jd,Jc,Jb,Ja,Je],[0x0ff00ff00ff00ff0,Jf,Jd,Jc,Ja,Je],[0x0fff0fff00f000f0,Jf,Jd,Jc,Jb,Ja,Je],[KH,Jd,Jc,Jb,Ja,Je,Jg],[KI,Jd,Jc,Jb,Jh,Ja,Je],[Qz,Jf,Jd,Jb,Ja,Je,Jg],[QE,Jf,Jd,Jc,Jb,Ja,Jg],[0x33ff33ff30f030f0,Jf,Jd,Jc,Jb,Ja,Je],[JA,Jl,Jn,Jc,Jb,Ja],[JA,Jl,Jn,Jc,Jb,Ja,Je],[JA,0x80808080aaaaaaaa,Jd,Jc,Jb,Ja],[JA,Jf,Jn,Jd,Jb,Ja,Jg],[JA,Jf,JE,Jc,Jb,Ja],[JA,Jf,Jd,Jc,Jb,Ja,JI],[JA,Jf,Jd,Jc,Jb,Ja,Jg],[JA,Jf,Jd,Jb,Ja,Jg],[JA,0xbfbfbfbfaaaaaaaa,Jd,Jc,Jb,Ja],[JA,Jd,Jc,Jb,Jh,Ja],[0x4040404044444444,JE,Jc,Jb,Ja,Je],[Jl,Kq,Jc,Jb,Ja,Je],[Jl,Jk,Jc,Jb,Ja,Je,Jg],[Jl,Jf,Jn,Jb,Ja,Je,Jg],[Jl,K4,Jn,Jb,Ja,Je],[Jl,Jn,Jc,Jb,Ja,Je,JI],[Jl,Jn,Jc,Jb,Ja,Je,Jg],[Jl,Jn,Jc,Jb,Ja,JI],[Jl,Jn,K9,Jb,Ja,Je],[Jl,Jn,Jb,Ja,Je,Jg],[Jl,JE,Jc,Jb,Ja,Je],[Jl,JT,Jc,Jb,Ja,Je],[Jl,JX,Jc,Jb,Ja,Je],[Jl,KM,Jc,Jb,Ja,Je],[Jl,KM,Jc,Jb,Ja,Je,Jg],[Jl,Jd,Jc,J4,Jb,Ja,Je],[Jl,Jd,Jc,Jb,Jv,Ja],[Jl,Jd,Jc,Jb,Ja,Je,JF],[Jl,Jd,Jc,Jb,Ja,JF],[Jl,Jd,Jc,JJ,Ja,Je],[Jl,Jd,Jb,Jm,Ja,Je,Jg],[0x4c4c4c4c44444444,Jd,Jc,Jb,Ja,Je],[0x4f4f4f4f44444444,Jd,Jc,Jb,Ja,Je],[JD,JT,Jc,Jb,Ja,Je],[JD,Jd,Jc,Jb,Ja,Je,Qi],[JD,Jd,Jc,JJ,Ja,Je],[K0,Jd,Jc,Jb,Jh,Ja,Je],[K0,Jd,Jc,Jb,Ja,Je,J6],[K1,Jf,Jd,Jb,Ja,Je,Jg],[J9,Jd,Jc,JJ,Ja,Je],[0x55555555aaaaaaaa,Jd,Jc,Jb,Ja,Je],[0x55555555f0f0f0f0,Jf,Jd,Jc,Jb,Ja,Je],[0x5a5a5a5a5a5a5a5a,Jd,Jc,Jb,Ja,Je],[QF,Jf,Jd,Jc,Jb,Ja,Je],[QF,Jf,Jd,Jb,Ja,Je,Jg],[Kr,Jk,Jd,Jc,Jb,Ja,Jg],[Kr,Jf,Jd,Jc,Jb,Ja,Jg],[0x8080808088888888,JE,Jc,Jb,Ja,Je],[0x80808080cccccccc,Jf,Jc,Jb,Ja,Je],[QH,Jk,Jd,Jb,Ja,Je],[QH,Jf,Jd,Jb,Ja,Je],[Jk,J1,Jc,Jb,Ja,Je],[Jk,Ka,Jd,Jb,Ja,Je],[Jk,JE,Jc,Jb,Ja,Je],[Jk,QP,Jc,Jb,Ja,Je],[Jk,Ku,Jc,Jb,Ja,Je],[Jk,Jd,Jc,J4,Jb,Ja,Je],[Jk,Jd,Jc,Kb,Jb,Ja,Je],[Jk,Jd,Jc,Qb,Jb,Ja,Je],[Jk,Jd,Jc,Jb,Jv,Ja],[Jk,Jd,Jc,Jb,Ja,Je,JF],[Jk,Jd,Jc,Jb,Ja,Je,Ql],[Jk,Jd,Jc,Jb,Ja,Je,Vj],[Jk,Jd,Jc,Jb,Ja,JF],[Jk,Jd,Jc,Jb,Ja,KD,Jg],[Jk,Jd,Kb,Jb,Ja,Je],[Jk,Jd,Qb,Jb,Ja,Je],[Jk,Jd,Jb,Jm,Ja,Je,Jg],[Jk,Jc,Jb,Ja,Je,Qk],[J1,Jf,Jc,Jb,Ja,Je,Jg],[0x8c8c8c8c88888888,Jd,Jc,Jb,Ja,Je],[0x8f8f8f8f88888888,Jd,Jc,Jb,Ja,Je],[Jx,Jd,Jb,Jh,Ja,Je,Jg],[Kh,JE,Jc,Jb,Ja,Je],[Kh,Jd,Jb,Ja,Je,Jg],[Kh,K5,Jc,Jb,Ja,Je],[Ka,Jf,Jd,Jb,Ja,Je,Jg],[0xa0a0a0a0ffa0ffa0,Jf,Jd,Jc,Jb,Ja,Je],[QJ,Jf,Jd,Jb,Ja,Je,Jg],[QK,Jd,Jc,Jb,Ja,Je,Jg],[Jf,0xc0c0c0c0c0ccc0cc,Jc,Jb,Ja,Je],[Jf,0xc0c0c0c0c4c4c4c4,Jc,Jb,Ja,Je],[Jf,JE,Jb,Ja,Je,Jg],[Jf,JY,Jc,Jb,Ja,Je],[Jf,JT,Jb,Ja,Je,Jg],[Jf,0xcc00cc00fcf0fcf0,Jd,Jc,Jb,Ja,Je],[Jf,Ku,Jd,Jb,Ja,Je,Jg],[Jf,JX,Jd,Jb,Ja,Je,Jg],[Jf,0xccc0ccc0cccccccc,Jc,Jb,Ja,Je],[Jf,Jd,JO,Jb,Ja,Je,Jg],[Jf,Jd,K6,Jc,Jb,Ja,Je],[Jf,Jd,QT,Jb,Ja,Je,Jg],[Jf,Jd,K7,Jb,Ja,Je,Jg],[Jf,Jd,Jc,Jw,Jh,Ja,Jg],[Jf,Jd,Jc,Q2,Ja,Je,Jg],[Jf,Jd,Jc,Q4,Jb,Ja,Je],[Jf,Jd,Jc,Jb,Jv,Ja,JF],[Jf,Jd,Jc,Jb,Jv,Ja,Jg],[Jf,Jd,Jc,Jb,0xff3fff3f00000000,Ja],[Jf,Jd,Jc,Jb,Kk,Ja,Jg],[Jf,Jd,Jc,Jb,KB,Ja,Jg],[Jf,Jd,Jc,Jb,Q9,Ja,Je],[Jf,Jd,Jc,Jb,Va,Ja,Je],[Jf,Jd,Jc,Jb,0xfff00000ffff0000,Je],[Jf,Jd,Jc,Jb,Ja,Je,0xffffffff000c000c],[Jf,Jd,Jc,Jb,Ja,Je,Vh],[Jf,Jd,Jc,Jb,Ja,Je,Vi],[Jf,Jd,Jc,Jb,Ja,Je,0xffffffff30f030f0],[Jf,Jd,Jc,Jb,Ja,Je,0xffffffff50f050f0],[Jf,Jd,Jc,Jb,Ja,Je,Vj],[Jf,Jd,Jc,Jb,Ja,Je,0xffffffffa0f0a0f0],[Jf,Jd,Jc,Jb,Ja,Je,0xffffffffccc0ccc0],[Jf,Jd,Jc,Jb,Ja,Je,Vl],[Jf,Jd,Jc,Jb,Ja,Je,Qn],[Jf,Jd,Jc,Jb,Ja,KS,Jg],[Jf,Jd,Jc,Jb,Ja,Vh],[Jf,Jd,Jc,Jb,Ja,JF,Jg],[Jf,Jd,Jc,Jb,Ja,KD,Jg],[Jf,Jd,Jc,Jb,Ja,Vk,Jg],[Jf,Jd,Jc,JJ,Ja,Je,Jg],[Jf,Jd,Qb,Jb,Ja,Je],[Jf,Jd,Jb,KQ,Ja,Je,Jg],[Jf,Jd,Jb,Q7,Ja,Je,Jg],[Jf,Jd,Jb,Jv,Ja,Jg],[Jf,Jd,Jb,KR,Ja,Je,Jg],[Jf,Jd,Jb,Kl,Ja,Je,Jg],[Jf,Jd,Jb,Qg,Ja,Je],[Jf,Jc,Jb,Jv,0xffcfffcfcccccccc,Ja],[KL,Jd,Jc,Jb,Ja,Je,Jg],[Kt,JE,Jc,Jb,Ja,Je],[Kt,K5,Jc,Jb,Ja,Je],[Jn,J2,Jc,Jb,Ja,Je],[Jn,Jd,Jb,Jh,Ja,Je,Jg],[Jn,Jc,Jb,Kc,Ja,Je],[JE,Jc,Jb,Jh,Ja,Je],[JY,Jc,Jb,Jh,Ja,Je],[JT,Jc,Jb,Jh,Ja,Je],[J2,Jd,Jc,Jb,Ja,Je,Jg],[JH,Jd,JO,Jc,Jb,Ja,Je],[JH,Jd,Jc,Jb,Ja,Je,Jg],[Jd,Kv,Jc,Jb,Ja,Je,Jg],[Jd,KN,Jc,Jb,Jh,Ja,Je],[Jd,0xf080f080f080f080,Jc,Jb,JK,Ja,Je],[Jd,JO,Jc,Jw,Jh,Ja,Je],[Jd,JO,Jb,Jh,Ja,Je,Jg],[Jd,K6,Jc,Jb,Jh,Ja,Je],[Jd,K6,Jc,Jb,Ja,Je],[Jd,JP,Jc,Jb,Jh,Ja,Jg],[Jd,0xf0f0f0f000500050,Jc,Jb,Jh,Ja,Je],[Jd,K7,Jc,Jb,Jh,Ja,Je],[Jd,Jc,QU,Jb,Jh,Ja,Je],[Jd,Jc,0xf0f0f0f0fffafffa,Jb,Jh,Ja,Je],[Jd,Jc,J4,Jb,Jh,Ja,Je],[Jd,Jc,QX,Jb,Ja,Je,Jg],[Jd,Jc,QY,Jb,Jh,Ja,Je],[Jd,Jc,KP,Jb,Jh,Ja,Je],[Jd,Jc,Jw,Jh,Ja,Je,Jg],[Jd,Jc,Jw,Jh,Ja,Jg],[Jd,Jc,Q3,Jh,Ja,Je,Jg],[Jd,Jc,Jb,Jv,Jh,Ja],[Jd,Jc,Jb,Jv,0xffafffafaaaaaaaa,Ja],[Jd,Jc,Jb,Kc,Ja,Je,Jg],[Jd,Jc,Jb,JK,Ja,Je,Jg],[Jd,Jc,Jb,Q8,Ja,Je],[Jd,Jc,Jb,KB,Jh,Ja,Jg],[Jd,Jc,Jb,Q9,Jh,Ja,Je],[Jd,Jc,Jb,Qd,Ja,Je,Jg],[Jd,Jc,Jb,Va,Jh,Ja,Je],[Jd,Jc,Jb,0xffaaffaafaaafaaa,Ja,Je,Jg],[Jd,Jc,Jb,Jh,0xfffafffaf0f0f0f0,Ja,Je],[Jd,Jc,Jb,Jh,Ja,Je,JF],[Jd,Jc,Jb,Jh,Ja,Je,Qi],[Jd,Jc,Jb,Jh,Ja,Je,Qj],[Jd,Jc,Jb,Jh,Ja,Je,Vi],[Jd,Jc,Jb,Jh,Ja,Je,Qm],[Jd,Jc,Jb,Jh,Ja,Je,JI],[Jd,Jc,Jb,Jh,Ja,Je,Qn],[Jd,Jc,Jb,Jh,Ja,JF],[Jd,Jc,Jb,Jh,Ja,JI],[Jd,Jc,JJ,Jh,Ja,Je],[Jd,Jc,Q5,Jh,Ja,Je],[Jd,Jc,Kz,Jh,Ja,Je],[Jd,Jc,Kk,Jh,Ja,Je],[Jd,Jc,JK,Jm,Ja,Je],[Jd,Jc,Jh,Kl,Ja,Je],[Jd,Jb,Jh,Jm,Ja,Je,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 44) (nx := stop_x_5) (decHints stop_P 803 [0x1400f3ba1f802f2f,0xb0150b1b527510f0,0xf0202030b2020151,0xab2020870df2870d,0x28cfc00ceb3cedab,0x50df1550dfab14b1,0x3c1652652100dfb5,0x0eb20abad20adfb5,0x00d2b02b02b91f03,0x1b020202010bd1bd,0x5201b2021b170df2,0xd02b01d1202cd0cd,0x360df0360df02021,0x4c0b20b0360df202,0x9290b1202b4c03ab,0x0b970291915f4f3b,0x1f50255b120f51b9,0x0b10b5b070df051b,0x721fdd827b51bb1f,0x5b2b02b4c55b9019,0x0df521213d202b0b,0x5053b2350df2b235,0x202460df02460df0,0x02052581f02b1828,0x10d4f1d4f091f2b5,0xfad4f1201d4f0d4f,0x0df0b50df020b50d,0x54d92831fed2b0b5,0xd2b03eb2d71f0b34,0x2020202010105202,0x1c40f361f0b61f20,0x2010104b011c050f,0x67b5268c121f522b,0x010b20b19c5c0163,0x9c1e4f979c5c162f,0xb5215125c2b0b5b2,0x11b02020b7905b90,0x07151b51b60df01b,0x262f14b5c0b711f7,0x0b710b4b5c0b0101,0xc4b62f162f4c30f7,0x020b7162f2b62f29,0x0b20b30b7020b102,0x02104b0b20b0fbfd,0xd0b10b102b010201,0x1f50df0102020b7f,0x3b63bf50df7f50df,0x100f0160df2160df,0x551f01604093b10f,0xb25251b9152155b7,0x1f0313d010b05250,0x01770df2b1020158,0xbe2f5251b15770df,0x0b0cd50524141412,0xb5b0b203b9191529,0x4d70c600b6975250,0x90b2b2fd3d1bd516,0x01b1f912101091f5,0x51525205150b5b59,0x1f5257152522bc1f,0xf100b3a5295b02b4,0x60df2b4c2c1f0b20,0x25b20560df030f15,0x40f5b0fc50f61f5b,0x20f5b55b3c4d15b0,0xf0202b02b02b2d02,0x0208c91d05d5d2d2,0xc5d2bf6f2bed202b,0x1f2bf6fdd2b2f6f1,0xf07929020920f6f3,0x02b902020e2f2b30,0x20271f502b020202,0xdf02b02d2f0202b5,0x5b2b0270df02b270,0x0df1a50df0b5b02b,0x5b25b202a50df2a5,0x0df2c50df0c50df0,0x2f20301b53b1f5c5,0x1f5b302960df00de,2829020]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 394 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[13369548,Jf,Jd,Jc,Jb,Ja,Je],[15728880,Jf,Jd,Jc,Jb,Ja,Je],[202116108,Jf,Jd,Jc,Jb,Ja,Je],[JV,Jy,Jf,Jd,Jc,Jb,Ja,Je],[JV,JS,Jf,Jd,Jc,Jb,Ja,Je],[JV,Jl,Jd,Jc,Jb,Ja,Je],[JV,JD,Jd,Jc,Jb,Ja,Je],[JV,J9,Jd,Jc,Jb,Ja,Je],[JV,Jf,Jd,Jc,Jb,Ja,Je,Jg],[JV,Jd,Jc,Jb,Jh,Ja,Je],[3233857728,Jf,Jd,Jc,Jb,Ja,Je],[Ju,Ji,Jf,Jd,Jc,Jb,Ja,Je],[Ju,Jj,Jd,Jc,Jb,Ja,Je],[Ju,JQ,Jf,Jc,Jb,Ja,Je],[Ju,Jk,Jf,Jc,Jb,Ja,Je],[Ju,Jk,Jc,Jb,Ja,Je],[Ju,Jf,Jn,Jc,Jb,Ja,Je],[Ju,Jf,J3,Jc,Jb,Ja,Je],[Ju,Jf,Jd,Jc,Jb,Ja,Je,Jg],[Ju,Jd,Jc,Jb,Jh,Ja,Je],[Ji,Jy,Jf,Jd,Jc,Jb,Ja,Je],[Ji,Jj,Jd,Jc,Jb,Ja,Je],[Ji,JQ,Jf,Jd,Jc,Jb,Ja,Je],[Ji,Js,Jf,Jd,Jb,Ja,Je],[Ji,Jp,Jf,Jd,Jc,Jb,Ja,Je],[Ji,Jt,Jf,Jd,Jb,Ja,Je],[Ji,JM,Jf,Jd,Jb,Ja,Je],[Ji,JS,Jf,Jd,Jc,Jb,Ja,Je],[Ji,Jq,Jf,Jd,Jc,Jb,Ja],[Ji,Jq,Jf,Jd,Jc,Jb,Ja,Je],[Ji,Jq,Jf,Jd,Jb,Ja,Je],[Ji,Jl,Jd,Jc,Jb,Ja,Je],[Ji,Kg,Jf,Jd,Jc,Jb,Ja,Je],[Ji,J9,Jf,Jd,Jc,Jb,Ja,Je],[Ji,Jk,Jd,Jc,Jb,Ja,Je],[Ji,Jx,Jf,Jd,Jb,Ja,Je],[Ji,Jf,Jn,Jd,Jb,Ja,Je],[Ji,Jf,Jr,Jd,Jc,Jb,Ja,Je],[Ji,Jf,J3,Jd,Jc,Jb,Ja,Je],[Ji,Jf,Jd,JP,Jb,Ja,Je],[Ji,Jf,Jd,Jc,Jw,Jb,Ja,Je],[Ji,Jf,Jd,Jc,Q1,Jb,Ja,Je],[Ji,Jf,Jd,Jc,Jb,Kz,Ja,Je],[Ji,Jf,Jd,Jc,Jb,Jh,Ja,Je],[Ji,Jf,Jd,Jc,Jb,Jm,Ja,Je],[Ji,Jf,Jd,Jc,Jb,Ja,Je,J6],[Ji,Jf,Jd,Jc,Jb,Ja,Je,Jg],[Ji,Jf,Jd,Jc,Jb,Ja,Je,JZ],[Ji,Jf,Jd,Jc,Jb,Ja,Jg],[Ji,Jf,Jd,Jb,Jm,Ja,Je],[Ji,Jd,Jc,Jb,Jh,Ja,Je],[4210752250,Jf,Jd,Jc,Jb,Ja,Je],[Jy,Jp,Jf,Jd,Jc,Ja,Je],[Jy,Jt,Jf,Jd,Jc,Jb,Ja,Je],[Jy,Jq,Jf,Jd,Jc,Jb,Ja],[Jy,Jx,Jf,Jd,Jc,Jb,Ja,Je],[Jy,Jf,Jd,Jc,Jb,Ja,Je,Jg],[Jy,Jf,Jd,Jc,Jb,Ja,Jg],[Jz,Jf,Jd,Jc,Jb,Ja,Je],[Jz,Jd,Jc,Jb,Jh,Ja,Je],[Kd,Jf,Jd,Jc,Jb,Jm,Ja,Je],[Kd,Jf,Jd,Jc,Jb,Ja,Je],[Qp,Jf,Jd,Jc,Jb,Ja,Je],[0x000f000f00000000,Jf,Jd,Jc,Jb,Ja,Je],[J7,Jd,Jc,Jb,Ja,Je],[KU,Jd,Jc,Jb,Ja,Je],[Jj,Js,Jd,Jc,Jb,Ja,Je],[Jj,Jp,Jd,Jc,Jb,Ja,Je],[Jj,JM,Jd,Jc,Jb,Ja,Je],[Jj,Jq,Jd,Jc,Jb,Ja,Je],[Jj,Jl,Jd,Jc,Jb,Ja,Je],[Jj,JD,Jd,Jc,Jb,Ja,Je],[Jj,J9,Jd,Jc,Jb,Ja,Je],[Jj,Jf,Jd,Jc,Jb,Ja,Je,Jg],[Jj,Jn,Jd,Jc,Jb,Ja,Je],[Jj,J2,Jd,Jc,Jb,Ja,Je],[Jj,J3,Jd,Jc,Jb,Ja,Je],[Jj,Jd,QR,Jc,Jb,Ja,Je],[Jj,Jd,JP,Jc,Jb,Ja,Je],[Jj,Jd,Jc,K8,Jb,Ja,Je],[Jj,Jd,Jc,JB,Jb,Ja,Je],[Jj,Jd,Jc,Jb,Kk,Ja,Je],[Jj,Jd,Jc,Jb,Jh,Ja,Je],[Jj,Jd,Jc,Jb,Jm,Ja,Je],[Jj,Jd,Jc,Jb,Ja,Je,KS],[Jj,Jd,Jc,Jb,Ja,Je,J6],[Jj,Jd,Jc,Jb,Ja,Je,Jg],[Jj,Jd,Jc,Jb,Ja,Je,JZ],[Jj,Jd,Jc,Jh,Ja,Je],[Qs,Jd,Jc,Jb,Ja,Je],[Qt,Jf,Jd,Jc,Jb,Ja,Je],[0x00cc00cc00000000,Jf,Jd,Jc,Jb,Ja,Je],[JQ,Jp,Jf,Jd,Jc,Ja,Je],[JQ,Jf,Jn,Jc,Jb,Ja,Je],[JQ,Jf,Jd,Jc,Jb,Ja,Je,Jg],[KW,Jf,Jc,Jb,Ja,Je],[0x00f000f000000000,Jf,Jd,Jc,Jb,Ja,Je],[Js,JS,Jf,Jd,Jc,Ja,Je],[Js,Jq,Jf,Jd,Jc,Jb,Ja,Je],[Js,Jl,Jd,Jc,Jb,Ja,Je],[Js,Jk,Jd,Jc,Jb,Ja,Je],[Js,Jf,Jd,Jc,Jb,Jv,Ja],[Js,Jf,Jd,Jc,Jb,Jv,Ja,Je],[Js,Jf,Jd,Jc,Jb,Ja,Je,JF],[Js,Jf,Jd,Jc,Jb,Ja,Je,Jg],[Js,Jf,Jd,Jc,Jb,Ja,JF],[Js,Jf,Jd,Jc,Jm,Ja,Je],[Js,Jf,Jd,Jb,Ja,Je,Jg],[Js,Jd,Jc,Jb,Jh,Ja,Je],[Kp,Jf,Jd,Jc,Jb,Ja,Je],[Kp,Jf,Jd,Jb,Ja,Je],[KX,Jf,Jd,Jc,Jb,Ja,Je],[Jp,Jl,Jd,Jc,Jb,Ja,Je],[Jp,Kg,Jf,Jd,Jc,Ja,Je],[Jp,Jk,Jd,Jc,Jb,Ja,Je],[Jp,Jf,Jr,Jd,Jc,Ja,Je],[Jp,Jf,Jd,KN,Jc,Jb,Ja,Je],[Jp,Jf,Jd,Jc,J4,Jb,Ja,Je],[Jp,Jf,Jd,Jc,Jb,Ja,Je,Jg],[Jp,Jf,Jd,Jc,Jh,Ja,Je],[Jp,Jf,Jd,Jc,Ja,Je,JZ],[Jp,Jd,Jc,Jb,Jh,Ja,Je],[Jp,Jd,Jc,Jh,Ja,Je],[0x00ff00ff00aa00aa,Jf,Jd,Jc,Jb,Ja,Je],[Ke,Jf,Jd,Jc,Jb,Ja,Je],[Ke,Jf,Jd,Jc,Jb,Ja,Je,Jg],[Jt,Jl,Jd,Jc,Jb,Ja,Je],[Jt,JD,Jd,Jc,Jb,Ja,Je],[Jt,Jf,Jd,Jb,Ja,Je,Jg],[Jt,Jd,Jc,Jb,Jh,Ja,Je],[KZ,Jd,Jc,Jb,Ja,Je],[0x0c0c0c0c00000000,Jf,Jd,Jc,Jb,Ja,Je],[JM,Jf,Jn,Jc,Jb,Ja,Je],[JM,Jf,Jd,Jb,Ja,Je,Jg],[JM,Jd,Jc,Jb,Jh,Ja,Je],[Qw,Jf,Jd,Jc,Jb,Ja,Je],[JS,Jx,Jf,Jd,Jc,Jb,Ja,Je],[JG,Jf,Jd,Jc,Jb,Ja,Je],[JG,Jd,Jc,Jb,Jh,Ja,Je],[Jq,Jl,Jd,Jc,Jb,Ja,Je],[Jq,JD,Jf,Jd,Jc,Jb,Ja,Je],[Jq,Jk,Jd,Jc,Jb,Ja,Je],[Jq,Kh,Jd,Jc,Jb,Ja,Je],[Jq,Jf,Jn,Jd,Jc,Jb,Ja,Je],[Jq,Jf,JE,Jc,Jb,Ja,Je],[Jq,Jf,Jd,JP,Jc,Jb,Ja],[Jq,Jf,Jd,Jc,Jw,Jb,Ja],[Jq,Jf,Jd,Jc,Jb,Jh,Ja,Je],[Jq,Jf,Jd,Jb,Ja,Je,Jg],[Jq,Jf,K5,Jc,Jb,Ja,Je],[Jq,Kt,Jd,Jc,Jb,Ja,Je],[Jq,Jd,Jc,Jb,Jh,Ja,Je],[0x0f0f0f0f0a0a0a0a,Jf,Jd,Jc,Jb,Ja,Je],[0x0f0f0f0f0f000f00,Jf,Jd,Jc,Jb,Ja,Je],[0x0fff0fff00000000,Jf,Jd,Jc,Jb,Ja,Je],[KH,Jd,Jc,Jb,Ja,Je],[KI,Jf,J3,Jd,Jc,Jb,Ja,Je],[KI,Jf,Jd,Jc,Jb,Ja,Je],[Qz,Jf,Jd,Jc,Jb,Ja,Je],[QE,Jf,Jd,Jc,Jb,Ja,Je],[JA,Jf,Jn,Jd,Jc,Jb,Ja],[JA,Jf,Jn,Jd,Jc,Jb,Ja,Je],[JA,Jf,Jd,Jc,Jb,Ja],[JA,Jf,Jd,Jc,Jb,Ja,Je],[Jl,Jk,Jc,Jb,Ja,Je],[Jl,Jx,Jd,Jc,Jb,Ja,Je],[Jl,Ks,Jd,Jc,Jb,Ja,Je],[Jl,Jf,Jn,Jc,Jb,Ja,Je],[Jl,Jf,Jd,Jc,Jb,Ja,Je,Jg],[Jl,K4,Jd,Jc,Jb,Ja,Je],[Jl,QN,Jd,Jc,Jb,Ja,Je],[Jl,Jn,Jc,Jb,Ja,Je],[Jl,Jd,JP,Jc,Jb,Ja,Je],[Jl,Jd,Jc,K9,Jb,Ja,Je],[Jl,Jd,Jc,Jb,Kc,Ja,Je],[Jl,Jd,Jc,Jb,Jm,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 394) (nx := stop_x_6) (decHints stop_P 2021 [0x0b20b20b260302df,0xdf09b0060df67f12,0xf2140b6016070060,0xb148af2c21df1448,0x1414143661df3b10,0xdf74243b41c61df0,0xf69fb1eb7ebf9171,0x617a1df0c1df5a1d,0xfed1dffd1df3b454,0xb012454140b4a3a6,0xfc0c024b0b03b4b0,0x302070b23c70b202,0x420b2023c02b0b20,0xf1f050505bd01540,0x1fad1d03c6f20204,0xf202cd21f5c6f3c3,0x09d052c6f0c4c5c6,0xcdd20b0203b10b06,0x4c4b120d950b40bf,0x5b3df1df202030dd,0x08d25b25b2ed0202,0x2f20e2f1a7f58f2b,0xc92f192fa0f1cc19,0x20202092f2192f19,0x7c1cb12135c1c8c1,0xfc40df3d121c40df,0x1503ff4f7100f27a,0x12d40df1c162510f,0x0dfd21dfd40df41f,0x162eaf617ca1f1ca,0xd2f1b7fe31df651f,0x91f81f76faf261f6,0xf8c14b184f201529,0x84f150f84f40f184,0xc1fa0f203b084f21,0x2f20f2f71f271df1,0x2f1b2f4b0df14b1b,0x41b2f21b2f4d0c1b,0x14b13155d1597f71,0x17f13f117f15f40f,0xf117ffc117f5c121,0x24b87f1d7f20e91d,0xdf2b8a1df9297141,0x2b1005ffd25f15b0,0x7ce4f3b0df16b0df,0x0133b0a27c135f21,0x1220f110f5dea1df,0x62b1202026150506,0x4d626161660f14b1,0x1cb1f7c19c23f50f,0xf1df035f202027c1,0xfee1df02d33b0dfe,0xc7f41f15fbc60fa0,0x30fe7f3d23fa0f8c,0x0f25fa0f151f60f2,0x21df241414142010,0x1521df829411df73,0xf922b9145f28f214,0xdf55f238f141691d,0x9b624a1df6acf9c1,0x3f2b34f2b108f2b2,0x2b34f45f55f2b9bd,0x8f2b34f234f2b34f,0xc2d0df2161020241,0x3f4268fa8f98f45e,0xdf2d020505dc0df4,0x7d0df2dd1dfab0e1,0x75f65f42385fa6f0,0x78f085f68f88fb8f,0x020b01627c42433f,0x8fc8fd8f08d20231,0x1df61208d68d95fe,0x1df035a241c6021b,0x434970b1df64061a,0x48cb5f2434a5f343,0x4f35c4f3a3a453f3,0x3c4f563f1c4f3c3c,0xb9f5f0df08181c4f,0x82c781f8f01079f2,0x010b30b0929159f0,0x7a141df50b09f101,0x19129ccee0df2352,0xdf7b17b14177b174,0x69f29f0351b426f0,0xdfbb1df5039f183f,0x1df01070f51b6ca1,0x5bf0df99f0b30bcc,0xb1a0b149f010319f,0x9173f090b177b177,0x8f0df7b07b17b102,0x7b151992f52917b2,0x10417b11b27b17b1,0x32ff1df7b541027b,0xf0df4f0df2e0df50,0xb01b089f5e0df91f,0xd5f7b13081b01b07,0x5f2130868f024030,0xf751b795f02809ce,0x5450751b07b71ba9,0xfccbc70f2d1df63f,0x9f49f1b01b089fa9,0xccf8fe5f20201cc0,0x801cc0202bcc2121,0x4741ff1dfa4a9020,0xf1878158a34570f1,0x1df2b1df0b3185c9,0x93f0103bba1df2cb,0xf253f0355b9160b1,0x363a5f030207d60d,0x1dfe9f0b04b03b30,0xfb5f63f035cd9f90,0x02b0d9f2b602b693,0xfda3f58585b50783,0x63610bf8150db918,0x31cb0102caf341df,0x561df461df0470df,0x31f5f01010361df2,0x1df0660df33cf130,0xdf0481df2881df58,0x1660df106f301660,0xf0101010db9b86f0,0x1cb0186f09bdb1d1,0x3f2cb1f9f286fd1f,0x3b86fdb9b016dcfd,0x56160639bf9f2b10,0xff9f2cb6f91df93f,0x8f0aff5f06fe3fd1,0xf08031cb2bcb1cbf,0x08e1df2af1df3f1d,0x61818083d0af0303,0x823af2af18181db1,0x5831af23af2af181,0xb43b201b04130878,0x2370df01cbf01b07,0xc252370df20753f0,0x181df2cf03503b02,0x3b82525a11df0501,0xb1711df0690611df,0xaf8a1df2b2911df2,0x2c72c05072ca5a24,0x1df1e1df05050350,0x911df0980202086d,0x02032ca6f0a711df,0x1df22c53f511df02,0x0f4af22c311df081,0x33f78f0b11df22c0,0x626051b5477b6035,0x05af3b209b0850df,0xb08f0850df6850df,0x3118f66af2bd3f2c,0x473b13b1743b80f1,0x1df60a61df371df1,0x2c1dfd91df743bb6,0xa145f516526f7465,0xf1dfa43b1d1df0a3,0x345410f26f140b24,0x285621df18781581,0x1030203b969d5a24,0x1df4b650b160603b,0x261609f36f4b563c,0x025f1df5b30162b6,0x5b41f36f3721df03,0x0921df3b24015b03,0xf06361640b140201,0xdf23b1df6202c91d,0xf020f60d5f464031,0x0d1df0131df3631d,0xfab6f1df24b3f202,0x30f531df4b3f049a,0x61df7311dfaafd5f,0xb4f24bd51df28b49,0xf712b4fbaf7b4f27,0xf5010471dfb4f2b4,0x2524b1cf28ba091d,0xf491df24525128b5,0x109125297cf6291d,0xdf78bdafbaf4b04b,0x529bcf63291dfac1,0xdb22b96525264962,0x3a091528b246f952,0xcfdc0df73a1df020,0x1df7697524b9bcf7,0x91252969d491dfbc,0x296ac1dfbc1df2a5,0x942bcfc1df239625,0x51f292bd1dfad1df,0x91df735488f46f95,0x0636a2425474206a,0x81528167929991df,0xd6851bf187815813,0x2bf1214b82f20100,0xf282f00d182f082f,0xf808124b1df18182,0x741df7878167813b,0xb8b56f014bc3f108,0x15b1e6f070941df3,0x6f0c3f4bf122f04b,0xf8bb41df151df515,0x1df018b97bf6bf5b,0x202e6f8be6f19f25,0x98b4b29d2a242e6f,0xf43917bf6bf28b52,0xe1f143015466fa5c,0x743b1a73b7530545,0x1a0b142173b473b1,0x111f30100b01a010,0x010e1f760170b76f,0xf17420131a74176f,0x041414217414748b,0xdf08bfb51df1a80f,0x04b101011fa5fec1,0xbfa51df851df111f,0xf9bf111f30941df4,0xf030311fbaf40fab,0x57f2157f157f2111,0x0fb51df14157f712,0x177b414742027438,0x1df030860df07410,0xdf050fdbf21303f5,3371182176]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Jl,Jd,Jc,Jb,Ja,Je,Qk],[Jl,Jd,Jc,Jb,Ja,Je,Jg],[Jl,Jd,Jc,Jb,Ja,Je,JZ],[0x44444444cccccccc,Jf,Jd,Jc,Jb,Ja,Je],[0x4c4c4c4c4c4c4c4c,Jf,Jd,Jc,Jb,Ja,Je],[JD,Jk,Jd,Jc,Jb,Ja,Je],[JD,Jf,Jd,Jc,Jb,Ja,Je,Jg],[K0,Jf,Jd,Jc,Jb,Ja,Je],[K1,Jf,Jd,Jc,Jb,Ja,Je],[Kg,Jf,Jd,Jc,Jb,Ja,Je,Jg],[J9,Jk,Jd,Jc,Jb,Ja,Je],[J9,Jf,Jd,Jc,Jb,Ja,Je,Jg],[0x5555555550505050,Jf,Jd,Jc,Jb,Ja,Je,Jg],[0x55ff55ff00000000,Jf,Jd,Jc,Jb,Ja,Je],[0x5f5f5f5f00000000,Jf,Jd,Jc,Jb,Ja,Je],[Kq,Jk,Jd,Jc,Jb,Ja,Je],[Kq,Jf,Jd,Jc,Jb,Ja,Je],[Kr,Jk,Jd,Jc,Jb,Ja,Je],[Kr,Jf,Jd,Jc,Jb,Ja,Je],[Jk,Jf,Jd,Jc,Jb,Ja,Je,Jg],[Jk,Jd,JP,Jc,Jb,Ja,Je],[Jk,Jd,Jc,Qc,Jb,Ja,Je],[Jk,Jd,Jc,JB,Jb,Ja,Je],[Jk,Jd,Jc,Jb,JK,Ja,Je],[Jk,Jd,Jc,Jb,Jh,Ja,Je],[Jk,Jd,Jc,Jb,Jm,Ja,Je],[Jk,Jd,Jc,Jb,Ja,Je,KD],[Jk,Jd,Jc,Jb,Ja,Je,J6],[Jk,Jd,Jc,Jb,Ja,Je,Jg],[Jk,Jd,Jc,Jb,Ja,Je,JZ],[J1,Jf,Jd,Jc,Jb,Ja,Je],[J1,Jf,Jc,Jb,Ja,Je],[QI,Jf,Jd,Jc,Jb,Ja,Je],[Jx,Jf,Jd,Jc,Jb,Ja,Je,Jg],[Jx,Jf,Jd,Jb,Ja,Je,Jg],[Jx,Jd,Jc,JB,Jb,Ja,Je],[Jx,Jd,Jc,Jb,Jh,Ja,Je],[Jx,Jd,Jc,Jb,Ja,Je,J6],[Kh,Jd,Jc,Jb,Ja,Je],[Ka,Jf,Jd,Jc,Jb,Ja,Je],[Ka,Jf,Jd,Jb,Ja,Je],[KJ,Jd,Jc,Jb,Ja,Je],[QJ,Jf,Jd,Jc,Jb,Ja,Je],[JN,Jf,Jd,Jc,Jb,Ja,Je,Jg],[Ks,Jf,Jd,Jc,Jb,Ja,Je,Jg],[Ks,Jd,Jc,Jb,Jh,Ja,Je],[Ks,Jd,Jc,Jb,Ja,Je,J6],[QK,Jd,Jc,Jb,Ja,Je],[0xaaaaaaaaa0a0a0a0,Jf,Jd,Jc,Jb,Ja,Je,Jg],[Jf,0xaaffaaff00000000,Jd,Jc,Jb,Ja,Je],[Jf,0xafafafaf00000000,Jd,Jc,Jb,Ja,Je],[Jf,K4,Jd,Jc,Jb,Ja,Je],[Jf,QN,Jd,Jc,Jb,Ja,Je],[Jf,0xc0c0c0c000000000,Jd,Jc,Jb,Ja,Je],[Jf,Jn,Jd,Jc,Jb,Ja,Je,JI],[Jf,Jn,Jd,Jc,Jb,Ja,Je,Jg],[Jf,Jn,Jd,Jc,Jb,Ja,JI],[Jf,Jn,Jd,Jb,Ja,Je,Jg],[Jf,JE,Jd,Jc,Jb,Ja,Je],[Jf,JE,Jc,Jb,Ja,Je],[Jf,QO,Jc,Jb,Ja,Je],[Jf,JT,Jd,Jc,Jb,Ja,Je],[Jf,JT,Jc,Jb,Ja,Je],[Jf,0xc8c8c8c8c8c8c8c8,Jd,Jc,Jb,Ja,Je],[Jf,Jr,Jd,Jc,Jb,Ja,Je,Jg],[Jf,QP,Jd,Jc,Jb,Ja,Je],[Jf,Ku,Jd,Jc,Jb,Ja,Je],[Jf,J2,Jd,Jc,Jb,Ja,Je],[Jf,JH,Jd,Jc,Jb,Ja,Je],[Jf,JX,Jd,Jc,Jb,Ja,Je],[Jf,J3,Jd,Jc,KP,Jb,Ja,Je],[Jf,J3,Jd,Jc,Jb,Ja,Je,Jg],[Jf,0xcccccccc0c0c0c0c,Jd,Jc,Jb,Ja,Je],[Jf,0xcccccccc44444444,Jd,Jc,Jb,Ja,Je],[Jf,0xcccccccc88888888,Jd,Jc,Jb,Ja,Je],[Jf,KM,Jd,Jc,Jb,Ja,Je],[Jf,KM,Jd,Jc,Jb,Ja,Je,Jg],[Jf,0xcccccccccc00cc00,Jd,Jc,Jb,Ja,Je],[Jf,Jd,Kw,Jc,Jb,Ja,Je,Jg],[Jf,Jd,Kw,Jc,Jm,Ja,Je],[Jf,Jd,KN,Jc,Jb,Ja,Je],[Jf,Jd,QR,Jc,Jb,Ja,Je],[Jf,Jd,JO,Jc,Jb,Ja,Je],[Jf,Jd,JP,Jc,Jb,Jh,Ja,Je],[Jf,Jd,JP,Jc,Jb,Jm,Ja,Je],[Jf,Jd,JP,Jc,Jb,Ja,Je,Jg],[Jf,Jd,JP,Jc,Jb,Ja,Jg],[Jf,Jd,JP,Jb,Ja,Je,Jg],[Jf,Jd,QT,Jc,Jb,Ja,Je],[Jf,Jd,0xf0f0f0f030303030,Jc,Jb,Ja,Je],[Jf,Jd,K7,Jc,Jb,Ja,Je],[Jf,Jd,0xf0f0f0f0a0a0a0a0,Jc,Jb,Ja,Je],[Jf,Jd,0xf0f0f0f0f000f000,Jc,Jb,Ja,Je],[Jf,Jd,Jc,QU,Jb,Ja,Je],[Jf,Jd,Jc,0xf0f0f0f0fcfcfcfc,Jb,Ja,Je],[Jf,Jd,Jc,QV,Jb,Ja,Je],[Jf,Jd,Jc,K8,Jb,Ja,Je],[Jf,Jd,Jc,0xf0fff0ff00000000,Jb,Ja,Je],[Jf,Jd,Jc,J4,Jb,Ja,Je],[Jf,Jd,Jc,0xf3f3f3f300000000,Jb,Ja,Je],[Jf,Jd,Jc,K9,Jb,Ja,Je],[Jf,Jd,Jc,Qa,Jb,Ja,Je],[Jf,Jd,Jc,0xf5f5f5f500000000,Jb,Ja,Je],[Jf,Jd,Jc,Kb,Jb,Ja,Je],[Jf,Jd,Jc,Qc,Jb,Ja,Je],[Jf,Jd,Jc,KO,Jb,Ja,Je],[Jf,Jd,Jc,0xfafafafa00000000,Jb,Ja,Je],[Jf,Jd,Jc,QY,Jb,Ja,Je],[Jf,Jd,Jc,QZ,Jb,Ja,Je],[Jf,Jd,Jc,KP,Jb,Ja,Je],[Jf,Jd,Jc,Jw,Jb,Ja,Je,Jg],[Jf,Jd,Jc,Jw,Jb,Ja,Jg],[Jf,Jd,Jc,Jw,Jh,Ja,Je],[Jf,Jd,Jc,Jw,Ja,Je,JZ],[Jf,Jd,Jc,Q2,Ja,Je],[Jf,Jd,Jc,Q3,Jb,Ja,Je,Jg],[Jf,Jd,Jc,Jb,JJ,Ja,Je],[Jf,Jd,Jc,Jb,Q5,Ja,Je],[Jf,Jd,Jc,Jb,Kz,Ja,Je],[Jf,Jd,Jc,Jb,KQ,Ja,Je],[Jf,Jd,Jc,Jb,Q7,Ja,Je],[Jf,Jd,Jc,Jb,Jv,Ja],[Jf,Jd,Jc,Jb,Jv,Ja,Je],[Jf,Jd,Jc,Jb,0xff0fff0fff00ff00,Ja,Je],[Jf,Jd,Jc,Jb,Kc,Ja,Je],[Jf,Jd,Jc,Jb,KA,Ja,Je],[Jf,Jd,Jc,Jb,Kk,Ja,Je],[Jf,Jd,Jc,Jb,0xff55ff55ff00ff00,Ja,Je],[Jf,Jd,Jc,Jb,JK,Ja,Je],[Jf,Jd,Jc,Jb,KR,Ja,Je],[Jf,Jd,Jc,Jb,KB,Ja,Je],[Jf,Jd,Jc,Jb,0xffaaffaaff00ff00,Ja,Je],[Jf,Jd,Jc,Jb,Jh,Ja,Je,Jg],[Jf,Jd,Jc,Jb,Kl,Ja,Je],[Jf,Jd,Jc,Jb,0xffccffccff00ff00,Ja,Je],[Jf,Jd,Jc,Jb,Ve,Jm,Ja,Je],[Jf,Jd,Jc,Jb,Ve,Ja,Je],[Jf,Jd,Jc,Jb,Qf,Ja,Je],[Jf,Jd,Jc,Jb,0xfff0fff0ff00ff00,Ja,Je],[Jf,Jd,Jc,Jb,Ja,Je,KS],[Jf,Jd,Jc,Jb,Ja,Je,JF],[Jf,Jd,Jc,Jb,Ja,Je,Qi],[Jf,Jd,Jc,Jb,Ja,Je,Qj],[Jf,Jd,Jc,Jb,Ja,Je,0xffffffff0f000f00],[Jf,Jd,Jc,Jb,Ja,Je,Qk],[Jf,Jd,Jc,Jb,Ja,Je,Ql],[Jf,Jd,Jc,Jb,Ja,Je,0xffffffff55005500],[Jf,Jd,Jc,Jb,Ja,Je,KD],[Jf,Jd,Jc,Jb,Ja,Je,Qm],[Jf,Jd,Jc,Jb,Ja,Je,0xffffffffaa00aa00],[Jf,Jd,Jc,Jb,Ja,Je,J6,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 394) (nx := stop_x_6) (decHints stop_P 1900 [0x12414145cf1302df,0xdf74be1f416f1013,0x4b1010104fb5fae1,0x161df4b04fabf9bf,0x212104ff5fdbfbbf,0x0df0104f0202b04f,0xdf2670df20202067,0x0103ba2401403670,0xb70103b0a7401402,0x01b01b2681df4055,0x1216074f201055b1,0x4f1e61df74fd61df,0x1df08074f274f3b7,0xf6bc81f61df8125b,0xdff1f0302b3b609c,0x52500cf1a81df281,0x065618cf6e81df4b,0xb971df235a250816,0x1c2f1b1912529424,0x11b11b66f12781df,0x2f1b131c2fad1c2f,0xb11b66f126b1df1c,0x1f235c2fbd1c2f11,0x71df1b81df381dff,0x23671dfcd505252a,0x9b71df121c1df624,0x6fbfeb1dffbf5052,0x50325210105e1f1b,0xf1b15152b2f921df,0xb277f1b1d177f177,0x3b1015b1b077f211,0xdc2a1b01b01b1024,0x21df1b13030201b0,0xb01b6c0df02dc50e,0x1df1b1030201b5b1,0xf002df98f0245003,0x04d4cf213030760d,0xf751b7d8f02760df,0xb51b981df541b321,0xbe1f54501451b051,0x1dff3f63fbe1df54,0xf4b1b01b0671df98,0x1f3f06f4cf4c4bf3,0x01f3f0202bf3f212,0x02570df2020570df,0x2020b4f1f7426032,0xf4242020f1f47420,0x1fe81df54202eb29,0x3b41010b1b130947,0xdf716471df0b1010,0x5656cf7571df55c1,0x16140371df155f51,0xf1dfa43b03b4143b,0xf45415d6cf640b27,0x861dfa43b56750a8,0xb237f21537fce1df,0x1937f81f17cf6263,0x2024141412162420,0x28cf14201428cf14,0x1394742fb39f0cf4,0xf183b85162638158,0xf6cc419cf8127b1d,0x1df271df2062f61d,0xf2914242ad61df3e,0x581354171df5e61d,0x43b60585acf18781,0x4149191624248162,0x4191424747420141,0x0851df58b982f03b,0x9bf4b14b01012c3f,0x03ba51df101626bf,0xb0104bc3f8b6c04b,0xc1dfabf76f4b50b4,0x93f6c1df622f49fd,0xf4b7bf256f4b222f,0x2b22f26dd4b22fd9,0x1df1cf3b40a0122f,0x8b0b2608b0b260d5,0xf06351df871df0b7,0xd26059dee0dffc1d,0xfbcf62605bf28b09,0x285b60b399d91fd2,0x408a1f62638320b0,0x017401a2f080f0ba,0xdfa61df80faa2f75,0x6017a2f015a2f1d1,0x5a2f5f4f1d91df61,0x603b14030a2f28f0,0x1df0b101b01b0b1b,0x41dffcf3bf61bf5d,0x02cf3b2b841df607,0x303cf3b207020b26,0xa30bf91df101010b,0x00b437b177b177b1,0x1b0b1b600b00b00b,0x0f51df3b30b301b0,0xdf0b30328b1df0b3,0x0b0103b121b1f0a1,0x01203b1a40b10101,0x00b454530b10140b,0xb0b0160bbf3b51b6,0x4b161df0b4b04b04,0xe1df91603b4b64b2,0x16341df1cb621df2,0x4f164f6d1df10bf6,0x264f0216264f2026,0xdf7b07b17b13164f,0x02414141317b29b1,0x12a1df02ab1df142,0xdf7c731df010a024,0x1696f121e31dfd21,0xdf9297eaf6162b16,0x1219b18181faf041,0x047f247f2184a1df,0xd1df147f70b247f2,0x4227f20127f127fe,0x24154527f15a1df2,0xdf137f1909291520,0x47a7642601616fd1,0x67620b2629d26062,0x8d028e2f68380613,0x28761627b617b316,0x065cbf181df86165,0x2606260659f1e1df,0x913152912b616260,0x3b47602161a14141,0x97f7f628c1f633b4,0xf4281df962142457,0x2f62602426026069,0xb6161b314162602f,0x1028161010616261,0x6163e1df19141916,0x380613616260263b,0x54bbb0df62887f68,0x0164b673f4e1df06,0x9ffe1df66d4b6026,0x22af6a3f4b5e1dfc,0x6e1dfccf2b52b7af,0xb12b44f2b4b2b44f,0xf2b44f2b244f3af2,0x8a1b51b7044f221d,0x21df925251bccf57,0x57a1df1878158133,0x7e1df001df1f1df8,0xa6f03b62b02b6cb6,0x018af01ec0a0a40a,0xf3b42ec48f05ec06,0xf0601c60df20df1d,0x1df3b2c60df2c60d,0x8f067f023167f0ef,0x0a40a03b8d0267f5,0x3f2c1df6026d50df,0xdf02d50df5d50df0,0x3c1df101e60df4c0,0x1df5c0df12e60df0,0x79f8e1df0361df48,0xf21db4e0df9e1df5,0xcf202db501df8c1d,0x52db2db21af1e3fd,0x62db601df2325a54,0x04091e3fdcf23212,0x43412db9020203ba,0x43b43043b0741017,0xaff1df1b01b07b01,0x7c1df26c5f50321b,0x3042ca1df6e0df91,0x02dc3a0a03b90209,0x02dc501b6013030a,0xdf3b0a40a3b7c0df,0xf097f5c1df201e50,0xc0df02e50df5e50d,0x40a2ecf916525429,0xa70f26f6cf902091,0xcf03ccf62a1df0a0,0x02df3b6fa1df43fe,0xf013f6c1df310301,0x90208d0df3b2f60d,0x21323525208d67c3,0x6283606131b65396,0xb7901203b162805f,0x7b61bbb1df77b351,0x3f1df461df581df0,0xb010101019b5f0df,0x6cafd3f102010109,0x09b020202b02b9b2,0x026754f1dfb61df7,0xf107f5f1df152051,0x092007f01207f107,0x74145cf791026291,0xe11df10131241414,0x102016f0df681df4,0xa93b24240201b456,0x51beb1df75351b79,0xf5061757f1df751b,0x0065059025052038]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Jf,Jd,Jc,Jb,Ja,Je,JI],[Jf,Jd,Jc,Jb,Ja,Je,Vk],[Jf,Jd,Jc,Jb,Ja,Je,0xfffffffff000f000],[Jf,Jd,Jc,Jb,Ja,Je,Jg,JZ],[Jf,Jd,Jc,Jb,Ja,Je,0xfffffffffff0fff0],[Jf,Jd,Jc,Jb,Ja,JF],[Jf,Jd,Jc,Jb,Ja,JI],[Jf,Jd,Jc,JJ,Ja,Je],[Jf,Jd,Kb,Jb,Ja,Je],[Jf,Jd,Jb,Qf,Ja,Je],[Jf,Jd,Jb,Jm,Ja,Je,Jg],[KL,Jd,Jc,Jb,Ja,Je],[K3,Jd,Jc,Jb,Ja,Je],[Kt,Jd,Jc,Jb,Ja,Je],[Jn,Jd,Jc,Jb,Jh,Ja,Je],[J2,Jd,Jc,Jb,Ja,Je],[JH,Jd,Jc,Jb,Jh,Ja,Je],[JH,Jd,Jc,Jb,Ja,Je],[J3,Jd,Jc,Jb,Jh,Ja,Je],[Jd,Kv,Jc,Jb,Ja,Je],[Jd,JO,Jc,Jb,Jh,Ja,Je],[Jd,JP,Jc,Jb,Jh,Ja,Je],[Jd,Jc,QX,Jb,Ja,Je],[Jd,Jc,Jw,Jh,Ja,Je],[Jd,Jc,Jb,Kc,Ja,Je],[Jd,Jc,Jb,JK,Ja,Je],[Jd,Jc,Jb,KB,Jh,Ja,Je],[Jd,Jc,Jb,Qd,Ja,Je],[Jd,Jc,Jb,Jh,Jm,Ja,Je],[Jd,Jc,Jb,Jh,Ja,Je,Jg],[Jd,Jc,Jb,Jh,Ja,Je,JZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 394) (nx := stop_x_6) (decHints stop_P 524 [0xc99f8f1df4b302df,0x6ce9f4b010101016,0x02b6c26daf14b14b,0x29109206c020202b,0x139109294b916fcf,0x060603b2022b0906,0x0561df881df168d6,0xb101019bb9faf1df,0xd3f19b2b010109b2,0x14b9b02b02b9bcaf,0x1016cbf0dfbf1df0,0x2b014b6c901df4b0,0xc02b02b6cdaf4b6c,0xca6fc61df661dfa6,0x21df017ec01ebfae,0xdf05ec50c1df1ecb,0x6083fa81df4ec2d0,0xb65394f2f6260242,0x4cf505f628783581,0xa1df6e5f202dfdbf,0x67c636262b6cb2b0,0x7f9c1df243434a43,0x243434a43411df8a,0x1dff81df48ca0df6,0x94b7f62602426030,0xf1df5b102df35b20,0x5f03251df9bf1df8,0xb035b15fdc1df03a,0x4fcc1df37a4f31a5,0x3a4f72d1df1a4f3a,0x1b01b5b1b01b0a4f,0x0349af3d1df03040,0x54f31b01b065f424,0xd354f721df3201b0,0x54fc7f4d1df254fe,0xf4e1df054f511df3,0xf284a4243903092b,0x020611df8d7f5d1d,0xf24b3f20243d1df2,0x9d1dfb3f402d9f1d,0xf811df8d1df41e7f,0xf9831df02a0f9275,0x22e1df1842439196,0xaaf1b8d1df383843,0xf25f6e1df5e1df28,0x5f1b282c201df846,0x94f1394fec1df358,0x794f294f42ae1df1,0xf002df31f3dc394f,0x1df2dcf21df07d1d,0xa11df3dca4b0dfbe,0x1df92dc8c0df02dc,0x5a23de1df0e0df2f,0x1df2434324b11df9,0x2df2030485b0dffe,0xdfe8f02808023f20,0xbcb5f4d1df36fdc1,0xdf0af202df20202b,0x0f296fbc531df9d1,0xf5e1df2bbc70fcc6,0x02037e1df4af6e1d,0xb8fde1dfbc5af6af,0x60fa0fbcab00f1df,0x000008082c902020]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 358 = stop_d_7.length := rfl
def stop_d_8 : List (List Nat) := [[JV,Jf,Jd,Jc,Jb,Ja,Je],[Ju,Jf,Jd,Jc,Jb,Ja,Je],[Ji,Jf,Jd,Jc,Jb,Ja,Je],[Jy,Jf,Jd,Jc,Jb,Ja,Je],[Jj,Jf,Jd,Jc,Jb,Ja,Je],[Jj,Jd,Jc,Jb,Ja,Je],[JQ,Jf,Jd,Jc,Jb,Ja,Je],[Js,Jf,Jd,Jc,Jb,Ja,Je],[Jp,Jf,Jd,Jc,Jb,Ja,Je],[Jt,Jf,Jd,Jc,Jb,Ja,Je],[JM,Jf,Jd,Jc,Jb,Ja,Je],[JS,Jf,Jd,Jc,Jb,Ja,Je],[Jq,Jf,Jd,Jc,Jb,Ja,Je],[Jl,Jf,Jd,Jc,Jb,Ja,Je],[Jl,Jd,Jc,Jb,Ja,Je],[JD,Jf,Jd,Jc,Jb,Ja,Je],[Kg,Jf,Jd,Jc,Jb,Ja,Je],[J9,Jf,Jd,Jc,Jb,Ja,Je],[Jk,Jf,Jd,Jc,Jb,Ja,Je],[Jk,Jd,Jc,Jb,Ja,Je],[Jx,Jf,Jd,Jc,Jb,Ja,Je],[JN,Jf,Jd,Jc,Jb,Ja,Je],[Ks,Jf,Jd,Jc,Jb,Ja,Je],[Jf,Jn,Jd,Jc,Jb,Ja,Je],[Jf,Jr,Jd,Jc,Jb,Ja,Je],[Jf,J3,Jd,Jc,Jb,Ja,Je],[Jf,Jd,Kw,Jc,Jb,Ja,Je],[Jf,Jd,JP,Jc,Jb,Ja,Je],[Jf,Jd,Jc,JB,Jb,Ja,Je],[Jf,Jd,Jc,Jw,Jb,Ja,Je],[Jf,Jd,Jc,Jb,Jh,Ja,Je],[Jf,Jd,Jc,Jb,Jm,Ja,Je],[Jf,Jd,Jc,Jb,Ja,Je,J6],[Jf,Jd,Jc,Jb,Ja,Je,Jg],[Jf,Jd,Jc,Jb,Ja,Je,JZ],[Jd,Jc,Jb,Jh,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 358) (nx := stop_x_7) (decHints stop_P 1484 [0x1df271dfa3afd1df,0xc1dfd91df381df68,0xcd0d3ca424fbcf37,0x3b1724f3b1ada24f,0xc3b524f5bd124ffc,0xd01c6ba04040a050,0x281df7fb0781df21,0xd6b02f3abe91df03,0xf21f9c00b00b31fe,0x1c6b02fdd2d6b702,0xf202f4c8c702f202,0x3131d1a14141a102,0x2f3101fa1f171df1,0xf6d3b1feb1f91dfe,0xd40f71f190f13f03,0x50fe4fa7fc1f10f5,0x2f41f81f4d87f16d,0x5ff2f4c191f6dfdd,0xf03fa1f16d20f3d0,0xf4f6d61f30f51f13,0x3bc1df4300f5c97f,0x81df881df3851dfa,0x2815f1bd7f3f0f81,0xc25fe7f282830c1b,0x61dfa4bab7f8c7f5,0xfabb4a71df981dfc,0xdf55fa37a1df4b1d,0xabb343f33f28f9c0,0xbb3017bb3138f88f,0x3f7fa5305bb548f1,0x8c0dfafc1df4c0df,0xbbc0f43f33f6c0df,0x18f358f68fdc0dfa,0xdf78f21f35c0dfbb,0xe4f98f7c0dfbbbb0,0x7fa3bb08fa8f345f,0x42f60f65f323f43f,0x2f35b0b00bab75f3,0xdd342fb8f320b024,0xf342ffd7d0df242f,0x5f0a04040a042f85,0xe0fc5f03b61df036,0x2e0df0e0df95f17d,0xfb5feb5c1df5b1df,0xf53f2a1df3a1dfa5,0x17dbb0df5e0df0e8,0x3c5f030107d31010,0x3d4e0df63f17dc8f,0x040a07d03037dd8f,0x5fa61df0375f5a04,0x9f35fb81dfee0df9,0x3d0ff0f73f971df4,0x79f69f050d5f29f7,0x0205d0f19f08f89f,0xd0f202d0f85f39f2,0x373f03d0f00f59f5,0xdbf661dfa6ba9b7f,0xb1dfad6f30a1dfa4,0x9f8f0df99ff81df6,0x63b17d6f3b15d6fb,0x3b5d6f510f1a9f61,0x3f6ba04040a0515f,0x032f360f1a1df038,0x4cf1fb07b1df170f,0x132f18fff0df016b,0x6016b32f6b83f010,0x30332f641f1e5f61,0x1dfa3cc1df4332f0,0xf8e0f561df36b825,0x1b6c9f3a81df8b1d,0xf626c8f383fc1b28,0x2dc1df40af5a2820,0xf9f70f26bfad9f54,0xf361df901df28b6b,0xdf23290fd1f6461d,0x1fa3f2b0f335f4a1,0x501df693f601df70,0xf5b0f245f1af06f5,0xf628b28b5b0f26e9,0x30f51fd1f6a3f2d8,0xb0fc7ff5f2b0f61f,0x435a1dfabf5cf4a3,0x416f6bd51df9b1df,0x5af55f4399fe11df,0xf143016b46af6b3c,0xf416f6b40303477a,0xdf721df221df621d,0x921df4b6f323f8d1,0x36bb6f26f6b321df,0xaf521dfb6fe8f36f,0xd5fb21df393f40f8,0xccf4a941df434b6f,0x21dfb51dfab1df43,0x041b10d28f8f0dfe,0x1dff21df141b0101,0xdf3c0f401b01b450,0xdfbb1df8351dfe81,0xf9af243434343a51,0xf741df46b419f850,0xbf8c1df091df841d,0x72f438a1df151df7,0x0242020ad38fb3f4,0x6cfa43944daaf542,0xfcb1dfaac386fbaf,0x1dffafa16f6b43da,0x3f1bfaac3141dfe2,0xf1ac301ed6bac6bb,0xfa16f6b5305ac546,0xdf041df831dfe31d,0xf341dfaac3f7f9d1,0xf0bf331f6bac6bca,0x1df71f2bfeafac53,0xdfa3aac29f3bf360,0xd3fa52f3dcfa4d21,0x5bf56fe11df731df,0xb1752f3b1c3fa52f,0xb41df4bf152fc9f3,0x352fd7f3b552f55d,0xdf8131df291df3bb,0x878158a3631dfeb1,0xdfc21dfa3a8566f1,0x2f3ca1df031df491,0x8bfa72f76f5afa47,0xe1f172f23b272f21,0xf6b40a040a0972f5,0xf58fec1df0126f6a,0xdf0332f83f010112,0xdf80f012f365fea1,0x1df0c1df161dff51,0xaf911dfa11df1d6c,0x2fb8f83f6bb11df4,0xfbbf112f3012d6b1,0xf030312fe9f81fcb,0x11df3a3d1df34312,0xf390b0285b0b00b4,0x1df1c1df8711df8c,0x2f961df286b86b81,0x56b40a040a039f8d,0x14f5c0df2d1df050,0xdff61df80f01c6b5,0x611df511df70f691,0x6b14f375ffa1df03,0xbf514f2021c6b14f,0x6d1df343914f91fe,0x83211b281bf0df3a,0xdf311df2c1df87d3,0x1dfeaf182fbf1871,0x1dff1f142a141a52,0x380f701f27c0df5d,0x1f1201f213001df2,0xf395f3b1df2326da,0x1f20cf1b0fa3f201,0xf5a1f13cf2cf1cf0,0x0df56ffaf4901fa3,0x01041b34861df19c,0x09f4306161601a1b,0x3401b01bca0df7cf,0x8abd1df3431b51b5,0x57d1df991df2d0df,0xb1df8288d0df36b3,0xf5f8f6e0df9c1df2,0x8d0f8f5ff4facf9c,0x5bf43141dfaa91df,0xcd76f43f33f43b9f,0x303043d61df43030,0xf1f201dfb71df430,0x1df34bb06fc1fecf,0xdfba1df469f03099,0x96f0636f0bf3b3b0,0x03be0f40a040a78f,0x60f63e61df03603b,0x5f0871df3030e0f3,0x5ff2fac1df0cf63c,0x0f0303e0fc5f7d00,0xfe3f01b1df0b1dfe,0x4e0f35f6b0df5b0d,0x01b08bf88fc3f1bf,0x1b01b34371df741b,0xaf4481df87ffcf54,0x6fa4f0df4301b052,0xf4bf8af7af4b2bf4,0x66ff21dfa9f6b41d,0xaf98f48fdd1dfecf,0xfaafbdfcfe1f90f9,0xbbf4531dfa646a9b,0xdf961df4be5f6cbf,0x1df8c4bebf90f7d0,0x6fbf4bfb6471df57,0x90f4e0df63fac1df,0x613f03f3cf2cf1cf,0xf9cf90fd1fb0fd1f,0x59f25fe7f3c1dfac,0x6f0df3e3f63c91df,0x13f6d03f90f5f0df,0xdf03b0b21df3bf3b,0x0a03b02f0fa8fed1,0x1df2f0f202040a04,0x1df2f0f203ab0367,0xebe3f0581df97f3c,0x3f0a91df3f0f3af2,0xec1df3f0f73fd0f7,0x41d1df0d1dfff0df,0xf9c32d1dfc0f323f,0x1df44d1df5e0df96,0xfdd1df5d1dfc0f30,0xc0f43fbb33f1afa7,0x9f79fed1df7d1df3,0xf4b0df4ad1dfc0f8,192]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 36 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[Jf,Jd,Jc,Jb,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 36) (nx := stop_x_8) (decHints stop_P 43 [0xf5ceddd6b9c8c81f,0xc5d61fe4f31fcd30,0xb50ffdc10df2d3cf,0xdf0d00f1d6b3d1ca,0x40f41feb6b10fc10,0xfb4d20fc10df4cad,0x000bd0c71f51f21f]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 18410715280172584719
def wit : Circuit := ⟨[⟨.and, [3,4]⟩,⟨.and, [6,5]⟩,⟨.and, [1,4]⟩,⟨.and, [8,2]⟩,⟨.or, [9,7]⟩,⟨.or, [0,3]⟩,⟨.not, [8]⟩,⟨.or, [12,11]⟩,⟨.or, [2,5]⟩,⟨.not, [14]⟩,⟨.or, [10,15]⟩,⟨.and, [16,13]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 0) (p1 := 18) (p2 := 19) (p3 := 51) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130654__k12

theorem PEqualNP.Outside.V_meta_130654__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410715280172584719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410715280172584719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130654__k12.upper, PEqualNP.Outside.V_meta_130654__k12.lower⟩
