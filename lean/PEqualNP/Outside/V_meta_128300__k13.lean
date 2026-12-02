import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128300__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 64
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0x0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29)
        (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨63, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨63, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨63, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨63, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨63, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨63, by omega⟩ h = true := by
      cases hb : bit ⟨63, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨63, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
-- Generic verifier adapted from b-chase's V_meta_127691__k13 (Apache-2.0).
-- All row-specific search states, hints and circuit gates are regenerated.
theorem phaseSlice {R T R' G E' d L vs w} {flip : Bool}
    (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : sliceChk R (if flip then Nat.xor T full else T) R' G d vs w = true) :
    SliceN true R T (d,L,vs) := by
  have b := baseOK_ok hB
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  let v := restrictRows f (observe (W T))
  have e : (if flip then inv v else v) = observe (W G) := by
    funext r
    have eq := (hr r.val r.isLt).2
    change (if flip then Nat.xor T full else T).testBit (f r).val = G.testBit r.val at eq
    have hf : full.testBit (f r).val = true := by rw [← bit_W (f r) full, W_full, bit_one]
    have obs : v r = T.testBit (f r).val := bit_W _ _
    change (if flip then inv v else v) r = bit r (W G)
    rw [bit_W, ← eq]
    cases flip
    · exact obs
    · change Bool.not (v r) = (Nat.xor T full).testBit (f r).val
      rw [obs, tb_xor, hf]
      cases T.testBit (f r).val <;> rfl
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl ⟨false,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have eq : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [eq]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro hc
    apply observe_proper b.prop
    rw [← e]
    cases flip
    · exact hc
    · exact inv_constant hc
  · intro p bank run hit
    apply hL p bank run
    rw [← e]
    cases flip
    · exact hit
    · exact avail_inv rfl hit

theorem lowProjected {R T E d L vs k}
    (hB : baseOK T R E = true) (sl : SliceN true R T (d,L,vs))
    (h : k < L + sumc d (R.map xN)) : LowN true R T (k+1) := by
  have root := baseOK_ok hB
  obtain ⟨⟨f,roots,dom,rest,nc,lo⟩,_⟩ := sl
  apply lowOf hB
  intro j hj live
  have run := list_run live (rootsW R) root.nodup rfl
  have supply' : supply true (roots.map observe)
      (((rootsW R).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact rest w hw
  have cost' : sumc d (R.map xN) ≤ mass (((rootsW R).map observe).map (restrictRows f)) := by
    simpa only [rootsW, RF, List.map_map, Function.comp_def] using sumc_ok dom (R.map xN)
  have bound := projected_bound f run nc Reach.start supply' lo
  change L + mass (((rootsW R).map observe).map (restrictRows f)) ≤ 0+j at bound
  omega

def w0 : Nat := 0x00000000eeaaeeaa
def w1 : Nat := 0x00000000ff00ff00
def w2 : Nat := 0x00000000ffff0000
def w3 : Nat := 0x00000000ffffcccc
def w4 : Nat := 0x00000000ffffeeaa
def w5 : Nat := 0x00000000ffffeeee
def w6 : Nat := 0x00000000ffffff00
def w7 : Nat := 0x00000000ffffffaa
def w8 : Nat := 0x0000444400004444
def w9 : Nat := 0x0000888800008888
def w10 : Nat := 0x0000aaaa0000aaaa
def w11 : Nat := 0x0000cccc0000cccc
def w12 : Nat := 0x0000eeee0000eeaa
def w13 : Nat := 0x0000f0f00000f0f0
def w14 : Nat := 0x0000ffff00000000
def w15 : Nat := 0x0000ffff0000ff00
def w16 : Nat := 0x0000ffffffff0000
def w17 : Nat := 0x00aa00aa00aa00aa
def w18 : Nat := 0x00aa00aa00ff00aa
def w19 : Nat := 0x00cc00cc00cc00cc
def w20 : Nat := 0x00cc00cc00ff00cc
def w21 : Nat := 0x00ee00ee00ee00ee
def w22 : Nat := 0x00ee00ee00ff00ee
def w23 : Nat := 0x00f000f000f000f0
def w24 : Nat := 0x00ff000000ff0000
def w25 : Nat := 0x00ff004400ff0044
def w26 : Nat := 0x00ff00cc00ff00cc
def w27 : Nat := 0x0404040404040404
def w28 : Nat := 0x0a000a000a000a00
def w29 : Nat := 0x0a0a0a0a0a0a0a0a
def w30 : Nat := 0x0c0c0c0c0c0c0c0c
def w31 : Nat := 0x0f0005000f000500
def w32 : Nat := 0x0f000f000f000f00
def w33 : Nat := 0x0f0a0f0a0f0a0f0a
def w34 : Nat := 0x0f0c0f0c0f0c0f0c
def w35 : Nat := 0x0f0f00000f0f0000
def w36 : Nat := 0x1111000011550000
def w37 : Nat := 0x2222222222222222
def w38 : Nat := 0x3030303030303030
def w39 : Nat := 0x3333000033330000
def w40 : Nat := 0x3333333300000000
def w41 : Nat := 0x3333333333003300
def w42 : Nat := 0x3333333333330000
def w43 : Nat := 0x4444444400004444
def w44 : Nat := 0x4444444444444444
def w45 : Nat := 0x4444cccc4444cccc
def w46 : Nat := 0x5050505050505050
def w47 : Nat := 0x5500550055005500
def w48 : Nat := 0x5555000055550000
def w49 : Nat := 0x5555aaaa5555aaaa
def w50 : Nat := 0x8888888888888888
def w51 : Nat := 0x8888cccc8888cccc
def w52 : Nat := 0xa0aaa0aaa0aaa0aa
def w53 : Nat := 0xa2a2a2a2a2a2a2a2
def w54 : Nat := 0xaa00aa00aa00aa00
def w55 : Nat := 0xaa00aaaaaa00aaaa
def w56 : Nat := 0xaaaa0000aaaa0000
def w57 : Nat := 0xaaaa2222aaaa2222
def w58 : Nat := 0xaaaaaaaaaaaaaaaa
def w59 : Nat := 0xaaaaaaaaffffaaaa
def w60 : Nat := 0xaaaaeeeeaaaaeeee
def w61 : Nat := 0xaeaeaeaeaeaeaeae
def w62 : Nat := 0xcc00cc00ff00cc00
def w63 : Nat := 0xcc00cccccc00cccc
def w64 : Nat := 0xcccc4444cccc4444
def w65 : Nat := 0xcccc8888cccc8888
def w66 : Nat := 0xcccccccc0000cccc
def w67 : Nat := 0xcccccccccc00cc00
def w68 : Nat := 0xcccccccccccccccc
def w69 : Nat := 0xccccccccffffcc00
def w70 : Nat := 0xccccccccffffcccc
def w71 : Nat := 0xee00ee00ff00ee00
def w72 : Nat := 0xeeeeaaaaffffaaaa
def w73 : Nat := 0xeeeeeeee00000000
def w74 : Nat := 0xeeeeeeee0000eeee
def w75 : Nat := 0xeeeeeeeeeeaaeeaa
def w76 : Nat := 0xeeeeeeeeeeeeeeee
def w77 : Nat := 0xeeeeeeeeff00ee00
def w78 : Nat := 0xeeeeeeeeffffeeaa
def w79 : Nat := 0xeeeeeeeeffffeeee
def w80 : Nat := 0xf0f00000f0f00000
def w81 : Nat := 0xf0f0f0f0f0f0f0f0
def w82 : Nat := 0xf0f0f8f8f0f0f8f8
def w83 : Nat := 0xf0f0fafaf0f0fafa
def w84 : Nat := 0xf0f0fefef0f0fefa
def w85 : Nat := 0xf2f2f2f2f2f2f2f2
def w86 : Nat := 0xf300f300f300f300
def w87 : Nat := 0xf4f4f4f4f4f4f4f4
def w88 : Nat := 0xf500f500f500f500
def w89 : Nat := 0xf5f0f5f0f5f0f5f0
def w90 : Nat := 0xf5f5f0f0f5f5f0f0
def w91 : Nat := 0xf8f8f8f8f8f8f8f8
def w92 : Nat := 0xfaf0fafafaf0fafa
def w93 : Nat := 0xfafafafafafafafa
def w94 : Nat := 0xfafafafafffffafa
def w95 : Nat := 0xfcf0fcf0fff0fcf0
def w96 : Nat := 0xfcfcfcfcfcfcfcfc
def w97 : Nat := 0xfef0fef0fff0fef0
def w98 : Nat := 0xff005500ff005500
def w99 : Nat := 0xff00ff00ff00ff00
def w100 : Nat := 0xff00ff00ffffff00
def w101 : Nat := 0xff00ffaaff00ffaa
def w102 : Nat := 0xff0aff0aff0aff0a
def w103 : Nat := 0xff0cff0cff0cff0c
def w104 : Nat := 0xff0f0000ff0f0000
def w105 : Nat := 0xff55ff00ff55ff00
def w106 : Nat := 0xffaaffaaffaaffaa
def w107 : Nat := 0xffaaffaaffffffaa
def w108 : Nat := 0xffccffccffccffcc
def w109 : Nat := 0xfff0fff0fff0fff0
def w110 : Nat := 0xfff0fff8fff0fff8
def w111 : Nat := 0xfff0fffafff0fffa
def w112 : Nat := 0xffff000000000000
def w113 : Nat := 0xffff0000ff000000
def w114 : Nat := 0xffff0000ffff0000
def w115 : Nat := 0xffff00f0ffff00f0
def w116 : Nat := 0xffff4444ffff4444
def w117 : Nat := 0xffff8888ffff8888
def w118 : Nat := 0xffffaaaaffffaaaa
def w119 : Nat := 0xffffccccffffcccc
def w120 : Nat := 0xffffeeeeff00ee00
def w121 : Nat := 0xffffeeeeffffeeaa
def w122 : Nat := 0xfffff0f0f0f0f0f0
def w123 : Nat := 0xfffff0f0fff0f0f0
def w124 : Nat := 0xfffff0f0fffff0f0
def w125 : Nat := 0xfffffcf0fffffcf0
def w126 : Nat := 0xfffffefefff0fef0
def w127 : Nat := 0xffffff00ffffff00
def w128 : Nat := 0xfffffff0fff0fff0
def w129 : Nat := 0xffffffff00000000
def w130 : Nat := 0xffffffff00ff00aa
def w131 : Nat := 0xffffffffcccccccc
def w132 : Nat := 0xffffffffeeaa0000
def w133 : Nat := 0xffffffffeeaaeeaa
def w134 : Nat := 0xffffffffff00ff00
def w135 : Nat := 0xffffffffffff0000
def w136 : Nat := 0xffffffffffffaaaa
def w137 : Nat := 0xffffffffffffcccc
def s0_T : Nat := 0x1818181818181818
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,11,s0_C.map (mkCut true s0_Z),(RN (RN (RN (RN (RL (3,2)) (RL (3,6))) (RL (3,7))) (RN (RN (RL (3,1)) (RL (4,2))) (RL (3,5)))) (RN (RN (RN (RL (4,0)) (RL (4,1))) (RL (4,6))) (RN (RL (4,5)) (RL (3,0))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w50,w76,w81],[2,5,8]),([w58,w68,w85],[10,1,3,2,5]),([w58,w68,0xd0d0d0d0d0d0d0d0],[6,3,1,9,2]),([w58,w68,w87],[11,3,1,2,5]),([w58,0xb0b0b0b0b0b0b0b0,w68],[1,4,5,2]),([w58,0xecececececececec,w81],[6,3,1,7,2]),([0x4c4c4c4c4c4c4c4c,w58,w81],[4,1,3,7,2]),([w58,0xc8c8c8c8c8c8c8c8,w81],[4,3,5,2,8]),([0x3232323232323232,w58,w81],[8,4,3,6]),([w29,w46,w68],[6,3,9]),([w68,0xeaeaeaeaeaeaeaea,w81],[4,1,3,7,2]),([0x2a2a2a2a2a2a2a2a,w68,w81],[4,1,3,7,2]),([0xa8a8a8a8a8a8a8a8,w68,w81],[4,1,7,2,5]),([0x5454545454545454,w68,w81],[8,6,1,4]),([w30,w38,w58],[4,1,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s0_G2x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LN (LN (LN (LN (LN (LN (LL s0_B s0_W s0_I1 s0_G2x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s0_G3x0 : List StP := [([w50,w58,w68,w81],[2,5,1,3,6,4,0]),([w58,w68,w76,w81],[2,5,1,3,4,6,0]),([w37,w58,w68,w81],[5,2,4,3,6,1,8,0]),([w44,w58,w68,w81],[5,2,1,6,4,3,8,0]),([0xa0a0a0a0a0a0a0a0,w58,w68,w81],[3,6,4,5,9,2,1,0]),([w58,w68,w81,w93],[3,6,4,9,5,1,2,0]),([w29,w58,w68,w81],[6,3,1,5,2,4,0]),([w46,w58,w68,w81],[3,6,4,2,1,5,0]),([w58,0xc0c0c0c0c0c0c0c0,w68,w81],[1,4,6,5,7,2,3,0]),([w58,w68,w81,w96],[4,1,7,6,5,3,2,0]),([w30,w58,w68,w81],[4,1,3,5,2,6,0]),([w38,w58,w68,w81],[1,4,6,2,3,5,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G3x0_ok : K true s0_T s0_t 2 s0_D2 s0_G3x0 = true := rfl
noncomputable def s0_D3 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s0_G3x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s0_I3 : LevelNT true s0_T 3 s0_D3 := (LN (LN (LN (LN (LN (LN (LL s0_B s0_W s0_I2 s0_G3x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s0_G4x0 : List StP := [([w58,w68,w81],[4,1,6,3,2,5,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G4x0_ok : K true s0_T s0_t 3 s0_D3 s0_G4x0 = true := rfl
noncomputable def s0_D4 : BTree StP := (BL s0_G4x0)
theorem s0_I4 : LevelNT true s0_T 4 s0_D4 := (LL s0_B s0_W s0_I3 s0_G4x0_ok)
theorem s0_L : LowN true s0_R s0_T 5 := lowSearchT s0_B s0_I4 0 rfl
def s1_T : Nat := 0x6666666666666666
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_Y : ∀ q ∈ s1_Z, SliceN true s1_R s1_T q := by
  intro q h; cases h
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,4,s1_C.map (mkCut true s1_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0 : List StP := [([w58,w68],[1,4,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_G2x0_ok : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
noncomputable def s1_D2 : BTree StP := (BL s1_G2x0)
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_G2x0_ok)
theorem s1_L : LowN true s1_R s1_T 3 := lowSearchT s1_B s1_I2 0 rfl
def s2_T : Nat := 0x2c2c2c2c2c2c2c2c
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s2_B s1_B s1_L rfl
theorem s2_L : LowN true s2_R s2_T 4 := lowProjected (k := 3) s2_B s2_slice (by decide)
def s3_T : Nat := 0xacacacacacacacac
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_Y : ∀ q ∈ s3_Z, SliceN true s3_R s3_T q := by
  intro q h; cases h
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,5,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0 : List StP := [([w58,w68,w81],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_G2x0_ok : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
noncomputable def s3_D2 : BTree StP := (BL s3_G2x0)
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_G2x0_ok)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 0 rfl
def s4_T : Nat := 0x0606060606060606
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_slice : SliceN true s4_R s4_T (0x000000000000000f,3,[0,1]) := mkSlice (w := 0) s4_B s1_B s1_L rfl
theorem s4_L : LowN true s4_R s4_T 4 := lowProjected (k := 3) s4_B s4_slice (by decide)
def s5_T : Nat := 0x06a206a206a206a2
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,2,10)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0x000000000000cccc,5,[0,2,3]),(0x0000000000000f0f,4,[3,0,1]),(0x000000000000aaaa,3,[3,1,2]),(0x000000000000ff00,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_Y : ∀ q ∈ s5_Z, SliceN true s5_R s5_T q := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s5_B s0_B s0_L rfl,mkSlice (w := 0) s5_B s2_B s2_L rfl,phaseSlice (w := 1) (flip := true) s3_B s3_L rfl,mkSlice (w := 8) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(3,0,1),(3,3,2)]))) (RL (3,[]))) (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(1,1,2)]))) (RL (3,[(2,1,2),(2,0,2)])))) (RN (RN (RN (RL (2,[])) (RL (3,[(2,1,2)]))) (RL (1,[(2,0,1)]))) (RN (RN (RL (0,[(2,0,1)])) (RL (0,[(0,1,2)]))) (RL (0,[(0,0,2)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(3,0,2)]))) (RL (3,[(2,0,2)]))) (RN (RN (RL (0,[(0,1,2),(1,3,0)])) (RL (1,[(0,0,2)]))) (RL (0,[(2,0,1),(1,3,2)])))) (RN (RN (RN (RL (3,[(1,0,2)])) (RL (0,[(0,0,1)]))) (RL (1,[(3,0,2),(1,3,1)]))) (RN (RN (RL (0,[(2,0,1),(3,3,2)])) (RL (0,[(3,1,2)]))) (RL (0,[(0,0,2),(1,3,1)]))))))
def s5_t : Tabs := (24,28,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RN (RL (10,2)) (RL (1,8))) (RN (RL (1,13)) (RL (5,2)))) (RN (RN (RL (10,8)) (RL (9,0))) (RL (10,11)))) (RN (RN (RN (RL (1,0)) (RL (1,2))) (RN (RL (10,14)) (RL (10,6)))) (RN (RN (RL (9,13)) (RL (9,3))) (RL (1,4))))) (RN (RN (RN (RN (RL (1,3)) (RL (7,6))) (RN (RL (9,11)) (RL (5,8)))) (RN (RN (RL (5,0)) (RL (10,12))) (RL (5,3)))) (RN (RN (RN (RL (5,13)) (RL (7,4))) (RN (RL (9,8)) (RL (10,15)))) (RN (RN (RL (7,3)) (RL (1,11))) (RL (5,4)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0 : List StP := [([w30,w61,w88],[1,9,5,3,40]),([w30,w53,w88],[9,1,19])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_G2x0_ok : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
noncomputable def s5_D2 : BTree StP := (BL s5_G2x0)
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_G2x0_ok)
noncomputable def s5_G3x0 : List StP := [([w28,w30,w58,w99],[2,10,3,12,5,17,1,36]),([w29,w30,w58,w102],[2,5,4,1,17,36]),([w30,w58,w88],[3,5,2,9,1,41,39,0]),([w29,w30,w58,w88],[5,2,6,3,9,26,1]),([w30,w58,w88,w99],[3,5,2,9,41]),([w29,w30,w61,w99],[4,25,2,3,9,5,23,6,41,0]),([w29,w30,w53,w99],[7,4,13,1,2,0]),([w30,w32,w54,w58],[2,7,1,10,5,12]),([w30,w58,w89,w99],[3,5,2,4,15,6,21,9,36]),([w30,w58,w81,0xf700f700f700f700],[3,1,4,19,5,14,15,6]),([w30,w58,0xae00ae00ae00ae00,w81],[3,1,4,13,14,15,6]),([w27,w53,w81,w99],[4,1,3,19,22,15,6]),([w30,w32,w58,w86],[1,7,3,13,12,10]),([w30,w52,w58,w99],[10,1,9,2,5,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_G3x0_ok : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
noncomputable def s5_D3 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s5_G3x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LN (LN (LN (LN (LN (LN (LL s5_B s5_W s5_I2 s5_G3x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s5_G4x0 : List StP := [([w58,w68,w81,0xfa00fa00fa00fa00,w99],[3,2,7,8,10,20,6,12,17,1,4,34]),([w28,w58,w68,w81,w99],[2,3,10,1,4,12,7,20,15,6,14,36,0]),([w29,w58,w68,w81,w102],[5,1,4,2,11,17,9,16,6,36,0]),([w58,w68,w81,w88],[3,5,11,1,4,18,2,8,39,38,36,0]),([w29,w58,w68,w81,w88],[5,2,11,16,1,4,3,8,6,42,0]),([w58,w68,w81,w88,w99],[3,2,8,5,11,4,38,0]),([w29,w30,w58,w99],[5,2,4,1,7,6,3,29,30,41,0]),([w29,w32,w58,w68,w99],[5,2,8,6,4,11,3,9,28,1,38]),([w58,w68,w81,0xfaf0faf0faf0faf0,w99],[3,1,4,2,16,10,20,7,8,44]),([w30,w54,w58,w81,w99],[2,7,10,3,1,5,14,12,4,6,17,30,0]),([w32,w54,w58,w68,w81],[2,4,3,1,8,10,17,7,12,9,20,6,45,0]),([w58,w68,w81,w89,w99],[3,2,4,16,5,11,21,8,27,1,36,0]),([w30,w47,w58,w81,w99],[2,5,7,3,4,14,12,1,6,21,39,0]),([0x0808080808080808,w30,w58,w81,w99],[4,1,3,2,13,19,5,22,15,6,33,47,0]),([w30,w58,w61,w81,w99],[1,4,7,13,19,2,5,14,3,48,47,0]),([w27,w30,w58,w81,w99],[4,1,3,5,13,2,14,15,6,35,0]),([w30,w53,w58,w81,w99],[4,1,7,13,2,5,22,3,48,0]),([0x0c000c000c000c00,w30,w58,w81,w99],[3,13,4,10,1,14,23,2,15,6,9,49,50]),([w30,w58,w81,w86,w99],[3,7,13,1,12,14,10,2,24,6,4,51,0]),([w30,w32,w58,w99],[2,5,3,13,7,9,1,47,29,30,0]),([w52,w58,w68,w81,w99],[10,11,8,1,4,2,5,3,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_G4x0_ok : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
noncomputable def s5_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s5_G4x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LN (LN (LN (LN (LN (LN (LL s5_B s5_W s5_I3 s5_G4x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s5_G5x0 : List StP := [([w58,w68,w81,w93,w99],[5,1,4,2,8,16,7,18,11,31,30,32,33,0]),([w29,w58,w68,w81,w99],[5,4,2,1,11,16,8,30,35,38,31,37,0]),([w54,w58,w68,w81,w99],[2,8,7,10,3,18,1,11,4,5,37,43,30,31,0]),([w47,w58,w68,w81,w99],[2,8,5,11,3,4,18,7,1,37,46,31,39,0]),([w30,w58,w81,w99],[3,4,1,13,5,2,7,14,16,30,47,29,0]),([w32,w58,w68,w81,w99],[3,2,5,12,8,4,18,30,52,37,31,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_G5x0_ok : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
noncomputable def s5_D5 : BTree StP := (BL s5_G5x0)
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_G5x0_ok)
noncomputable def s5_G6x0 : List StP := [([w58,w68,w81,w99],[3,4,7,1,5,18,2,11,8,12,29,30,37,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_G6x0_ok : K true s5_T s5_t 5 s5_D5 s5_G6x0 = true := rfl
noncomputable def s5_D6 : BTree StP := (BL s5_G6x0)
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := (LL s5_B s5_W s5_I5 s5_G6x0_ok)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearchT s5_B s5_I6 0 rfl
def s6_T : Nat := 0x06e606e606e606e6
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0x000000000000aaaa,3,[3,1,2]),(0x000000000000cccc,3,[3,0,2]),(0x000000000000000f,3,[0,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_Y : ∀ q ∈ s6_Z, SliceN true s6_R s6_T q := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s3_B s3_L rfl,phaseSlice (w := 2) (flip := true) s3_B s3_L rfl,mkSlice (w := 0) s6_B s1_B s1_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s6_t : Tabs := (3,14,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RL (2,3)) (RL (5,0))) (RN (RL (9,13)) (RL (9,11)))) (RN (RN (RL (6,14)) (RL (7,15))) (RL (1,3)))) (RN (RN (RN (RL (5,13)) (RL (6,4))) (RN (RL (1,0)) (RL (10,14)))) (RN (RN (RL (7,3)) (RL (9,8))) (RL (2,0))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s6_D3 : BTree StP := BL []
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := levelEmpty
noncomputable def s6_G4x0 : List StP := [([w50,w58,w68,w81,w99],[5,2,4,11,6,1,7,8,9,3,15])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G4x0_ok : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
noncomputable def s6_D4 : BTree StP := (BL s6_G4x0)
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_G4x0_ok)
noncomputable def s6_G5x0 : List StP := [([w58,w68,w81,w99],[14,12,13,4,10,1,3,2,5,17,15,16,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G5x0_ok : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
noncomputable def s6_D5 : BTree StP := (BL s6_G5x0)
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_G5x0_ok)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 0 rfl
def s7_T : Nat := 0x03ca03ca03ca03ca
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_slice : SliceN true s7_R s7_T (0x0000000000005555,5,[1,2,3]) := mkSlice (w := 0) s7_B s0_B s0_L rfl
theorem s7_L : LowN true s7_R s7_T 6 := lowProjected (k := 5) s7_B s7_slice (by decide)
def s8_T : Nat := 0x1e1e1e1e1e1e1e1e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s8_B s1_B s1_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0x03ec03ec03ec03ec
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x0000000000003333,4,[0,3,2]),(0x000000000000aaaa,4,[1,2,3]),(0x0000000000000505,3,[1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_Y : ∀ q ∈ s9_Z, SliceN true s9_R s9_T q := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s9_B s2_B s2_L rfl,mkSlice (w := 1) s9_B s8_B s8_L rfl,mkSlice (w := 0) s9_B s1_B s1_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s9_t : Tabs := (3,7,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RL (2,1)) (RL (6,4))) (RN (RL (5,4)) (RL (8,12)))) (RN (RN (RL (5,1)) (RL (8,10))) (RL (5,13)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s9_D4 : BTree StP := BL []
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := levelEmpty
noncomputable def s9_G5x0 : List StP := [([w58,w68,w81,w99],[4,3,5,7,2,6,1,10,8,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G5x0_ok : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
noncomputable def s9_D5 : BTree StP := (BL s9_G5x0)
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_G5x0_ok)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 0 rfl
def s10_T : Nat := 0x1a1a1a1a1a1a1a1a
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_slice : SliceN true s10_R s10_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s10_B s1_B s1_L rfl
theorem s10_L : LowN true s10_R s10_T 4 := lowProjected (k := 3) s10_B s10_slice (by decide)
def s11_T : Nat := 0x2e2e2e2e2e2e2e2e
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_Y : ∀ q ∈ s11_Z, SliceN true s11_R s11_T q := by
  intro q h; cases h
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,6,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s11_D1 : BTree StP := BL []
theorem s11_I1 : LevelNT true s11_T 1 s11_D1 := levelEmpty
noncomputable def s11_G2x0 : List StP := [([w58,w68,w81],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G2x0_ok : K true s11_T s11_t 1 s11_D1 s11_G2x0 = true := rfl
noncomputable def s11_D2 : BTree StP := (BL s11_G2x0)
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := (LL s11_B s11_W s11_I1 s11_G2x0_ok)
theorem s11_L : LowN true s11_R s11_T 3 := lowSearchT s11_B s11_I2 0 rfl
def s12_T : Nat := 0x0aea0aea0aea0aea
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_slice : SliceN true s12_R s12_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s12_B s11_B s11_L rfl
theorem s12_L : LowN true s12_R s12_T 4 := lowProjected (k := 3) s12_B s12_slice (by decide)
def s13_T : Nat := 0xaafcaafcaafcaafc
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_slice : SliceN true s13_R s13_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s13_B s3_B s3_L rfl
theorem s13_L : LowN true s13_R s13_T 4 := lowProjected (k := 3) s13_B s13_slice (by decide)
def s14_T : Nat := 0xbcbcbcbcbcbcbcbc
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_slice : SliceN true s14_R s14_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s14_B s1_B s1_L rfl
theorem s14_L : LowN true s14_R s14_T 4 := lowProjected (k := 3) s14_B s14_slice (by decide)
def s15_T : Nat := 0xabccabccabccabcc
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s15_B s14_B s14_L rfl
theorem s15_L : LowN true s15_R s15_T 5 := lowProjected (k := 4) s15_B s15_slice (by decide)
def s16_T : Nat := 0x001e001e001e001e
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_slice : SliceN true s16_R s16_T (0x00000000000000ff,4,[0,1,2]) := mkSlice (w := 0) s16_B s8_B s8_L rfl
theorem s16_L : LowN true s16_R s16_T 5 := lowProjected (k := 4) s16_B s16_slice (by decide)
def s17_T : Nat := 0x001efa1a001efa1a
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13),(4,2,18)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x0000000055555555,7,[2,1,3,4]),(0x0000000033333333,6,[0,2,3,4]),(0x00000000cccccccc,6,[0,3,2,4]),(0x0000000000ff00ff,6,[4,0,1,2]),(0x00000000000000ff,4,[0,1,2]),(0x0000000000ff0000,4,[0,1,2]),(0x000000000f0f0f0f,4,[0,1,4,3]),(0x00000000f0f0f0f0,4,[4,0,1,3]),(0x000000000000ffff,5,[3,0,1,2]),(0x00000000ffff0000,5,[0,1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_Y : ∀ q ∈ s17_Z, SliceN true s17_R s17_T q := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s17_B s5_B s5_L rfl,mkSlice (w := 0) s17_B s6_B s6_L rfl,mkSlice (w := 2) s17_B s7_B s7_L rfl,mkSlice (w := 0) s17_B s9_B s9_L rfl,mkSlice (w := 0) s17_B s10_B s10_L rfl,mkSlice (w := 16) s17_B s8_B s8_L rfl,mkSlice (w := 0) s17_B s12_B s12_L rfl,phaseSlice (w := 4) (flip := true) s13_B s13_L rfl,mkSlice (w := 0) s17_B s15_B s15_L rfl,mkSlice (w := 16) s17_B s16_B s16_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (2,[(0,2,3)]))) (RN (RL (1,[(2,1,2)])) (RL (1,[(1,2,3)])))) (RN (RN (RL (0,[(1,0,2)])) (RL (1,[(1,1,3),(2,4,2)]))) (RL (0,[(2,0,2),(3,4,3)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,3)]))) (RN (RL (1,[(2,1,2),(1,4,3)])) (RL (2,[(3,1,3)])))) (RN (RN (RL (0,[(2,0,2),(1,0,2)])) (RL (0,[(2,0,3),(3,0,3)]))) (RL (0,[(1,0,3),(2,4,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,3),(1,0,3)]))) (RN (RL (8,[])) (RL (0,[(3,2,3)])))) (RN (RN (RL (2,[(1,1,2)])) (RL (1,[(2,1,3)]))) (RL (2,[(3,1,2),(3,4,3)])))) (RN (RN (RN (RL (5,[])) (RL (2,[(1,2,3)]))) (RL (3,[(1,0,3)]))) (RN (RN (RL (8,[(3,0,3)])) (RL (2,[(3,2,3)]))) (RL (0,[(0,0,3)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,3)]))) (RN (RL (2,[(3,1,2)])) (RL (2,[(1,1,3)])))) (RN (RN (RL (1,[(1,1,2)])) (RL (2,[(1,2,3),(2,4,1)]))) (RL (1,[(2,1,2),(3,4,3)])))) (RN (RN (RN (RL (4,[])) (RL (1,[(1,1,3)]))) (RL (2,[(3,1,2),(1,4,3)]))) (RN (RN (RL (7,[])) (RL (1,[(3,1,3)]))) (RL (0,[(2,0,2),(3,2,3)]))))) (RN (RN (RN (RN (RL (0,[(1,1,2)])) (RL (0,[(0,0,3),(1,0,3),(3,4,5)]))) (RN (RL (0,[(2,0,2),(1,4,3)])) (RL (1,[(3,2,3)])))) (RN (RN (RL (6,[])) (RL (2,[(2,2,3)]))) (RL (3,[(2,0,3)])))) (RN (RN (RN (RL (0,[(2,1,2)])) (RL (0,[(3,0,3)]))) (RL (9,[]))) (RN (RN (RL (0,[(2,0,2)])) (RL (0,[(1,2,3)]))) (RL (1,[(0,1,3)])))))))
def s17_t : Tabs := (53,45,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RN (RN (RL (18,16)) (RL (14,30))) (RL (20,28))) (RN (RN (RL (1,0)) (RL (13,21))) (RL (12,0)))) (RN (RN (RN (RL (17,25)) (RL (3,27))) (RL (3,7))) (RN (RN (RL (11,27)) (RL (20,0))) (RL (3,23))))) (RN (RN (RN (RN (RL (4,6)) (RL (18,24))) (RL (17,16))) (RN (RN (RL (13,5)) (RL (13,29))) (RL (1,16)))) (RN (RN (RN (RL (14,6)) (RL (12,6))) (RL (1,21))) (RN (RL (1,2)) (RL (14,2)))))) (RN (RN (RN (RN (RN (RL (4,5)) (RL (18,22))) (RL (1,5))) (RN (RN (RL (12,8)) (RL (13,25))) (RL (20,22)))) (RN (RN (RN (RL (3,2)) (RL (4,8))) (RL (4,16))) (RN (RL (17,21)) (RL (4,28))))) (RN (RN (RN (RN (RL (12,28)) (RL (20,21))) (RL (18,26))) (RN (RN (RL (9,25)) (RL (14,26))) (RL (1,25)))) (RN (RN (RN (RL (18,2)) (RL (13,7))) (RL (4,0))) (RN (RL (9,8)) (RL (14,10))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s17_D4 : BTree StP := BL []
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := levelEmpty
noncomputable def s17_G5x0 : List StP := [([0x0f0ff0f00f0ff0f0,w58,w68,w81,w99],[9,4,26,23,17,13,5,2,1,22,6,7,29,51,81])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G5x0_ok : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := rfl
noncomputable def s17_D5 : BTree StP := (BL s17_G5x0)
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_G5x0_ok)
noncomputable def s17_G6x0 : List StP := [([w23,w58,w68,w81,w109,w114],[9,1,12,3,2,8,7,10,20,17,6,38,5,19,25,58,59,57,60]),([w58,w68,w81,w99,w115],[16,3,4,30,2,1,22,15,35,13,68,65,67,69,66]),([w23,w58,w68,w81,w99,w115],[9,1,10,2,3,20,4,5,13,6,30,32,8,52,57,65,66,67,70]),([w58,w68,w81,w99,w104],[16,3,1,7,4,18,13,5,15,2,73,70,72,64,71]),([w23,w58,w68,w81,w99,w104],[9,1,2,3,4,10,20,13,5,6,11,32,8,51,57,70,71,72,65]),([w23,w24,w58,w68,w81,w114],[9,3,11,25,7,2,1,6,31,8,52,60,75]),([0x00ff00f000ff00f0,w58,w68,w81,w114],[9,25,3,7,5,1,2,28,6,31,4,37,52,74,86,87])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G6x0_ok : K true s17_T s17_t 5 s17_D5 s17_G6x0 = true := rfl
noncomputable def s17_G6x1 : List StP := [([w58,w68,w80,w81,w99,w124],[36,26,6,7,42,12,8,44,5,4,1,43,33,17,51,69,80,0]),([w13,w35,w58,w68,w81,w99],[1,19,5,7,2,3,4,33,6,45,29,8,12,14,51,90,69,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G6x1_ok : K true s17_T s17_t 5 s17_D5 s17_G6x1 = true := rfl
noncomputable def s17_D6 : BTree StP := (BN (BN (BL s17_G6x0) (BL s17_G6x1)) (BL []))
theorem s17_I6 : LevelNT true s17_T 6 s17_D6 := (LN (LN (LL s17_B s17_W s17_I5 s17_G6x0_ok) (LL s17_B s17_W s17_I5 s17_G6x1_ok)) levelEmpty)
noncomputable def s17_G7x0 : List StP := [([w58,w81,w99,w108,w114],[9,24,4,10,8,40,35,3,2,1,27,11,49,48,52,50,51]),([w19,w58,w81,w99,w114],[9,18,12,8,11,5,3,1,4,14,15,39,2,19,53,47,50,51,52]),([w58,w68,w81,w99,w109,w114],[9,3,4,8,1,10,2,11,15,7,27,5,17,54,50,56,52,55,51,0]),([w23,w58,w68,w81,w99,w114],[9,1,12,3,10,2,5,4,11,15,20,61,50,63,52,62,51,0]),([w58,w68,w81,w99,w114,w127],[16,1,10,12,20,21,17,3,6,2,41,11,8,51,93,69,94,95]),([w24,w58,w68,w81,w99,w114],[16,10,3,7,21,4,1,6,11,13,5,8,2,28,52,96,64,97,98,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G7x0_ok : K true s17_T s17_t 6 s17_D6 s17_G7x0 = true := rfl
noncomputable def s17_G7x1 : List StP := [([w58,w68,w80,w81,w99,w114],[36,26,7,5,6,1,8,24,21,17,14,4,22,51,76,77,78,79,0]),([w58,w68,w81,w99,w114,w124],[16,3,7,5,14,34,4,6,1,2,22,18,12,52,82,84,83,47,48,85,50,0]),([w13,w58,w68,w81,w99,w114],[2,3,5,7,6,1,8,34,14,18,4,23,52,79,88,89,64,0]),([w35,w58,w68,w81,w99,w114],[19,1,11,5,3,18,4,14,12,15,2,7,23,51,85,92,91,82,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G7x1_ok : K true s17_T s17_t 6 s17_D6 s17_G7x1 = true := rfl
noncomputable def s17_D7 : BTree StP := (BN (BL s17_G7x0) (BL s17_G7x1))
theorem s17_I7 : LevelNT true s17_T 7 s17_D7 := (LN (LL s17_B s17_W s17_I6 s17_G7x0_ok) (LL s17_B s17_W s17_I6 s17_G7x1_ok))
noncomputable def s17_G8x0 : List StP := [([w58,w68,w81,w99,w114],[9,3,24,7,5,4,13,1,21,6,10,14,2,16,19,46,50,47,48,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G8x0_ok : K true s17_T s17_t 7 s17_D7 s17_G8x0 = true := rfl
noncomputable def s17_D8 : BTree StP := (BL s17_G8x0)
theorem s17_I8 : LevelNT true s17_T 8 s17_D8 := (LL s17_B s17_W s17_I7 s17_G8x0_ok)
theorem s17_L : LowN true s17_R s17_T 9 := lowSearchT s17_B s17_I8 0 rfl
def s18_T : Nat := 0x0254025402540254
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_slice : SliceN true s18_R s18_T (0x0000000000000f0f,5,[0,3,1]) := mkSlice (w := 0) s18_B s0_B s0_L rfl
theorem s18_L : LowN true s18_R s18_T 6 := lowProjected (k := 5) s18_B s18_slice (by decide)
def s19_T : Nat := 0x07a207a207a207a2
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0x000000000000cccc,5,[0,2,3]) := mkSlice (w := 2) s19_B s0_B s0_L rfl
theorem s19_L : LowN true s19_R s19_T 6 := lowProjected (k := 5) s19_B s19_slice (by decide)
def s20_T : Nat := 0x02ee02ee02ee02ee
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_slice : SliceN true s20_R s20_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s20_B s11_B s11_L rfl
theorem s20_L : LowN true s20_R s20_T 4 := lowProjected (k := 3) s20_B s20_slice (by decide)
def s21_T : Nat := 0x3e3e3e3e3e3e3e3e
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s21_B s1_B s1_L rfl
theorem s21_L : LowN true s21_R s21_T 4 := lowProjected (k := 3) s21_B s21_slice (by decide)
def s22_T : Nat := 0x003e003e003e003e
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_slice : SliceN true s22_R s22_T (0x00000000000000ff,4,[0,1,2]) := mkSlice (w := 0) s22_B s21_B s21_L rfl
theorem s22_L : LowN true s22_R s22_T 5 := lowProjected (k := 4) s22_B s22_slice (by decide)
def s23_T : Nat := 0x0efa0efa0efa0efa
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0x0000000000005555,4,[1,2,3]) := mkSlice (w := 0) s23_B s2_B s2_L rfl
theorem s23_L : LowN true s23_R s23_T 5 := lowProjected (k := 4) s23_B s23_slice (by decide)
def s24_T : Nat := 0xeee2eee2eee2eee2
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0x00000000000000ff,3,[2,0,1]) := mkSlice (w := 0) s24_B s3_B s3_L rfl
theorem s24_L : LowN true s24_R s24_T 4 := lowProjected (k := 3) s24_B s24_slice (by decide)
def s25_T : Nat := 0x000a7672000a7672
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10),(4,3,19)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0x00000000cccccccc,6,[0,2,3,4]),(0x000000000f0f0f0f,7,[0,1,4,3]),(0x0000000000ff00ff,6,[0,1,4,2]),(0x0000000033333333,4,[0,2,3,4]),(0x00000000ff00ff00,5,[2,0,1,4]),(0x0000000000cc00cc,5,[0,4,2]),(0x000000000000ffff,5,[2,3,0,1]),(0x00000000aaaaaaaa,4,[1,4,2,3]),(0x000000000000ff00,4,[2,0,1]),(0x0000000000aa00aa,3,[2,1,4]),(0x0000000000000f0f,4,[3,0,1]),(0x0000000000330033,3,[0,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_Y : ∀ q ∈ s25_Z, SliceN true s25_R s25_T q := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s25_B s18_B s18_L rfl,mkSlice (w := 0) s25_B s5_B s5_L rfl,mkSlice (w := 0) s25_B s19_B s19_L rfl,mkSlice (w := 0) s25_B s20_B s20_L rfl,mkSlice (w := 8) s25_B s22_B s22_L rfl,mkSlice (w := 2) s25_B s0_B s0_L rfl,mkSlice (w := 0) s25_B s23_B s23_L rfl,phaseSlice (w := 1) (flip := true) s24_B s24_L rfl,mkSlice (w := 8) s25_B s21_B s21_L rfl,phaseSlice (w := 1) (flip := true) s3_B s3_L rfl,mkSlice (w := 0) s25_B s2_B s2_L rfl,mkSlice (w := 0) s25_B s11_B s11_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[(2,0,2),(1,4,3)]))) (RN (RL (1,[(2,1,2),(2,0,1)])) (RL (5,[(0,0,1)])))) (RN (RN (RL (5,[(1,0,1)])) (RL (1,[(2,0,2),(1,1,2)]))) (RL (1,[(0,0,2),(3,4,1)])))) (RN (RN (RN (RL (2,[])) (RL (2,[(2,0,2),(1,4,3)]))) (RN (RL (2,[(2,0,2),(0,4,1)])) (RL (1,[(2,2,3)])))) (RN (RN (RL (0,[(2,0,3)])) (RL (0,[(3,0,3),(1,4,2)]))) (RL (1,[(2,0,2)]))))) (RN (RN (RN (RN (RL (1,[(0,0,1),(3,0,1)])) (RL (1,[(0,1,2),(1,4,0)]))) (RN (RL (1,[(3,0,1),(1,4,2)])) (RL (1,[(2,2,3),(1,4,0)])))) (RN (RN (RL (1,[(2,1,2),(3,4,0)])) (RL (1,[(2,0,2),(3,0,2),(1,4,5)]))) (RL (8,[])))) (RN (RN (RN (RL (0,[(1,0,3)])) (RL (1,[(2,1,2),(2,0,2)]))) (RL (1,[(2,1,2),(1,4,0)]))) (RN (RN (RL (6,[(1,1,2)])) (RL (2,[(2,1,2),(3,4,0)]))) (RL (0,[(0,0,3),(1,0,3)])))))) (RN (RN (RN (RN (RN (RL (1,[(3,0,1)])) (RL (1,[(1,0,2),(1,1,2)]))) (RN (RL (2,[(2,1,2)])) (RL (5,[(3,0,1)])))) (RN (RN (RL (1,[(0,0,1),(3,4,2)])) (RL (1,[(2,1,2),(2,0,2),(3,5,3)]))) (RL (1,[(2,1,2),(3,0,1)])))) (RN (RN (RN (RL (5,[])) (RL (1,[(0,1,2),(3,4,0)]))) (RL (1,[(3,0,1),(3,4,2)]))) (RN (RN (RL (1,[(1,1,2),(3,4,0)])) (RL (1,[(0,1,2)]))) (RL (1,[(0,0,2),(1,0,2),(3,4,5)]))))) (RN (RN (RN (RN (RL (1,[(1,1,2)])) (RL (2,[(2,0,2)]))) (RN (RL (1,[(2,1,2),(3,0,1),(1,5,2)])) (RL (4,[(1,0,1)])))) (RN (RN (RL (1,[(2,1,2),(0,4,0)])) (RL (0,[(3,0,3),(1,4,1)]))) (RL (1,[(1,0,3),(0,4,1)])))) (RN (RN (RN (RL (1,[(3,0,2)])) (RL (1,[(2,0,2),(3,4,3)]))) (RL (0,[(0,0,3)]))) (RN (RN (RL (7,[])) (RL (1,[(2,1,2),(3,0,2)]))) (RL (1,[(1,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (1,[(2,1,2)]))) (RN (RL (4,[(2,2,3)])) (RL (1,[(1,2,3),(0,4,0)])))) (RN (RN (RL (1,[(2,0,2),(0,4,1)])) (RL (6,[(2,1,2)]))) (RL (1,[(2,1,2),(1,0,1)])))) (RN (RN (RN (RL (4,[])) (RL (0,[(2,0,3),(3,4,2)]))) (RL (0,[(2,0,3),(1,4,2)]))) (RN (RN (RL (0,[(3,0,3)])) (RL (1,[(3,0,2),(1,4,3)]))) (RL (1,[(2,0,2),(1,0,2)]))))) (RN (RN (RN (RN (RL (2,[(0,0,1)])) (RL (1,[(1,0,2),(0,4,1)]))) (RN (RL (1,[(0,0,2)])) (RL (1,[(2,2,3),(3,4,0)])))) (RN (RN (RL (0,[(2,0,3),(1,4,1)])) (RL (4,[(2,1,3)]))) (RL (0,[(1,0,2)])))) (RN (RN (RN (RL (1,[(0,0,1),(1,4,2)])) (RL (0,[(2,0,3),(1,4,1),(1,5,2)]))) (RL (1,[(1,0,2),(3,4,1)]))) (RN (RN (RL (1,[(3,0,2),(3,4,1)])) (RL (1,[(2,1,2),(0,0,2)]))) (RL (1,[(0,0,2),(1,0,2)])))))) (RN (RN (RN (RN (RN (RL (1,[(0,0,1)])) (RL (1,[(2,1,2),(1,0,2)]))) (RN (RL (2,[(3,0,1)])) (RL (1,[(1,2,3),(2,4,0)])))) (RN (RN (RL (1,[(0,0,1),(1,1,2)])) (RL (1,[(2,1,2),(2,0,2),(1,5,3)]))) (RL (1,[(1,0,3)])))) (RN (RN (RN (RL (6,[])) (RL (1,[(2,0,2),(3,4,1)]))) (RL (1,[(3,0,1),(1,1,2)]))) (RN (RN (RL (6,[(1,0,2)])) (RL (11,[]))) (RL (9,[]))))) (RN (RN (RN (RN (RL (3,[])) (RL (8,[(1,0,1)]))) (RN (RL (5,[(2,0,1)])) (RL (1,[(2,2,3),(3,4,1)])))) (RN (RN (RL (5,[(2,0,1),(1,3,2)])) (RL (10,[]))) (RL (1,[(2,0,3)])))) (RN (RN (RN (RL (1,[(2,1,2),(0,0,1),(1,5,2)])) (RL (1,[(3,0,2),(2,0,2)]))) (RL (1,[(2,1,2),(2,4,0)]))) (RN (RN (RL (1,[(0,0,1),(2,1,2)])) (RL (1,[(1,2,3)]))) (RL (2,[(1,0,2)]))))))))
def s25_t : Tabs := (105,79,s25_C.map (mkCut true s25_Z),(RN (RN (RN (RN (RN (RN (RN (RL (10,2)) (RL (4,3))) (RL (10,11))) (RN (RL (6,20)) (RL (10,27)))) (RN (RN (RN (RL (4,8)) (RL (9,2))) (RL (9,11))) (RN (RL (19,18)) (RL (9,21))))) (RN (RN (RN (RN (RL (17,25)) (RL (5,23))) (RL (1,8))) (RN (RL (4,21)) (RL (4,22)))) (RN (RN (RN (RL (6,7)) (RL (14,7))) (RL (1,20))) (RN (RL (17,3)) (RL (17,7)))))) (RN (RN (RN (RN (RN (RL (4,0)) (RL (4,23))) (RL (5,3))) (RN (RL (4,2)) (RL (10,3)))) (RN (RN (RN (RL (6,2)) (RL (10,18))) (RL (10,24))) (RN (RL (9,8)) (RL (12,7))))) (RN (RN (RN (RN (RL (17,16)) (RL (6,23))) (RL (17,18))) (RN (RL (6,3)) (RL (6,8)))) (RN (RN (RN (RL (12,8)) (RL (19,16))) (RL (10,0))) (RN (RL (1,16)) (RL (1,24))))))) (RN (RN (RN (RN (RN (RN (RL (10,8)) (RL (4,18))) (RL (19,27))) (RN (RL (17,20)) (RL (12,20)))) (RN (RN (RN (RL (1,0)) (RL (10,16))) (RL (1,29))) (RN (RL (4,7)) (RL (9,24))))) (RN (RN (RN (RN (RL (4,20)) (RL (6,21))) (RL (1,11))) (RN (RL (1,2)) (RL (1,7)))) (RN (RN (RN (RL (9,25)) (RL (14,15))) (RL (9,3))) (RN (RL (5,7)) (RL (1,23)))))) (RN (RN (RN (RN (RN (RL (1,3)) (RL (5,20))) (RL (1,25))) (RN (RL (1,21)) (RL (14,3)))) (RN (RN (RN (RL (5,21)) (RL (10,22))) (RL (17,24))) (RN (RL (6,22)) (RL (14,11))))) (RN (RN (RN (RN (RL (17,21)) (RL (9,0))) (RL (6,0))) (RN (RL (19,3)) (RL (6,18)))) (RN (RN (RL (10,26)) (RL (4,16))) (RN (RL (19,23)) (RL (1,28)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s25_D3 : BTree StP := BL []
theorem s25_I3 : LevelNT true s25_T 3 s25_D3 := levelEmpty
noncomputable def s25_G4x0 : List StP := [([w58,w68,w83,w99,w117],[2,7,1,20,16,3,5,39,18,19,9]),([w58,w83,w99,w118,w119],[3,1,29,4,2,44,7,23,9,74,17]),([w11,w58,w83,w98,w114],[3,23,1,2,4,6,8,17,52,45,9,50]),([w11,w58,w82,w110,w114],[10,23,6,35,9,5,1,55,17,31,3,57])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x0_ok : K true s25_T s25_t 3 s25_D3 s25_G4x0 = true := rfl
noncomputable def s25_G4x1 : List StP := [([w58,w68,w81,w101,w117],[37,2,3,1,6,5,36,39,18,19,17,9]),([w58,w68,w82,w110,w114],[10,6,23,35,9,5,1,31,55,17,3,57]),([w11,w25,w58,w81,w116],[4,17,10,3,7,11,6,18]),([w58,w68,w82,w101,w114],[37,35,1,6,3,5,2,36,52,17,9]),([w11,w58,w60,0xfaf0fef0faf0fef0,w114],[3,8,12,6,4,22,13,35,29,10,172])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x1_ok : K true s25_T s25_t 3 s25_D3 s25_G4x1 = true := rfl
noncomputable def s25_G4x2 : List StP := [([w58,w81,w99,w116,w117],[10,3,2,4,1,29,18,37,26,9,19,35,46]),([w49,w58,w68,0xf5f5fafaf5f5fafa,w99],[31,49,4,1,48,3,66,14,42,40,38,9]),([w11,w31,w58,w83,w114],[23,4,2,6,1,5,3,8,17,9,45]),([w49,w58,w68,w83,w99],[6,45,4,3,1,20,53,14,42,67,31,64,40,38,9]),([0xaaaa6666aaaa6666,w58,w81,w99,w114],[26,4,3,12,1,22,6,14,54,46,59,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x2_ok : K true s25_T s25_t 3 s25_D3 s25_G4x2 = true := rfl
noncomputable def s25_D4 : BTree StP := (BN (BL s25_G4x0) (BN (BL s25_G4x1) (BL s25_G4x2)))
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := (LN (LL s25_B s25_W s25_I3 s25_G4x0_ok) (LN (LL s25_B s25_W s25_I3 s25_G4x1_ok) (LL s25_B s25_W s25_I3 s25_G4x2_ok)))
noncomputable def s25_G5x0 : List StP := [([w49,w58,w68,w81,w99],[2,15,6,1,30,21,14,58,28,11,71,5,139,138,132,0]),([w10,w49,w58,w68,w81,w99],[2,3,4,1,21,6,16,49,19,132,164,139,0]),([w55,w58,w68,w92,w99,w114],[2,1,6,4,14,3,7,16,182,181,152]),([w58,w63,0xeeaaeeeeeeaaeeee,w81,w99,w114],[3,12,1,16,11,13,4,33,6,22,10,2,38,9,114,89]),([0x22aa222222aa2222,w58,w63,w81,w99,w114],[3,1,5,6,8,12,2,10,4,13,26,19,17,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x0_ok : K true s25_T s25_t 4 s25_D4 s25_G5x0 = true := rfl
noncomputable def s25_G5x1 : List StP := [([w50,w58,w68,w81,w101,w114],[3,1,32,36,34,2,37,51,4,39,6,5,17,9,108,0]),([w44,w58,w68,w81,w101,w114],[3,5,1,36,28,11,37,51,2,4,59,18,9]),([w10,w58,w68,w81,w101,w118],[4,3,2,1,5,63,36,42,12,18,7,21,19,9,48,16,144]),([w58,w68,w92,w99,w114],[2,7,60,3,1,6,16,4,8,15,20,11,182,152,107])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x1_ok : K true s25_T s25_t 4 s25_D4 s25_G5x1 = true := rfl
noncomputable def s25_G5x2 : List StP := [([w11,w58,w81,w99,w114,w117],[10,3,5,1,8,7,2,22,19,29,4,9,6,86]),([w50,w58,w68,w90,w99,w114],[3,1,32,48,24,34,2,13,4,22,10,5,9]),([w50,w58,w68,w81,w105,w114],[3,1,32,12,34,24,2,10,13,4,22,21,5,9]),([w25,w44,w58,w68,w81,w114],[5,11,1,36,28,3,10,51,47,4,26,18]),([w11,w57,w81,w99,w114,w118],[3,5,1,2,7,13,12,4,19,26,18,31,10,9,20,33,6,140]),([w58,0xc0c0c8c8c0c0c8c8,w68,w83,w99,w114],[7,1,23,20,16,5,28,3,4,11,19,2,9,151,152]),([w10,w11,w57,w81,w99,w114],[3,5,13,1,7,8,2,33,26,12,4,19,17,6,21,9,145])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x2_ok : K true s25_T s25_t 4 s25_D4 s25_G5x2 = true := rfl
noncomputable def s25_G5x3 : List StP := [([w58,w64,w68,w83,w99,w114],[25,1,20,16,3,5,7,11,18,2,9]),([w58,w83,w99,w114,w119],[4,8,2,43,7,17,20,151,103,0]),([w11,w58,w68,w83,w99,w114],[7,3,5,23,1,11,20,4,28,62,9,8,101]),([w10,w58,w83,w99,w114,w119],[1,2,4,3,7,17,43,6,151,160,103,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x3_ok : K true s25_T s25_t 4 s25_D4 s25_G5x3 = true := rfl
noncomputable def s25_G5x4 : List StP := [([w50,w58,w81,w99,w114,w116],[3,1,4,10,17,2,7,43,26,35,46,18,37,9,19,6,86,85,0]),([w11,w58,w81,w99,w117],[10,2,3,5,6,29,14,1,8,11,15,27,7,95,87]),([w25,w58,w68,w81,w114,w116],[10,4,11,7,3,16,1,5,26,18,47,56,36,88,121,0]),([w45,w57,w58,w81,w99,w114],[3,5,6,1,8,12,2,4,13,26,19,17,10,9]),([0x0c0c04040c0c0404,w58,w68,w83,w99,w114],[23,5,20,16,1,25,7,3,2,11,4,40,9]),([w10,w60,w68,w81,w99,w114],[4,3,1,7,6,49,13,33,11,10,22,12,2,38,9,165])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x4_ok : K true s25_T s25_t 4 s25_D4 s25_G5x4 = true := rfl
noncomputable def s25_G5x5 : List StP := [([w9,w58,w68,w83,w99,w114],[1,2,7,20,16,3,5,23,4,39,18,19,9,106,151,152,0]),([w11,w58,w83,w99,w114],[7,4,8,2,5,1,23,11,6,17,20,151,101,156,0]),([w31,w58,w68,w83,w114],[20,3,16,4,8,2,23,1,5,7,9,103,144,0]),([w10,w11,w58,w83,w99,w114],[1,2,4,3,8,7,6,20,17,50,151,156,0]),([w10,w31,w58,w68,w83,w114],[2,4,6,7,16,23,20,1,44,9,18,3,21,144,158]),([w11,w58,w82,w99,w114],[23,11,5,8,1,7,6,14,2,35,17,9,171,101,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x5_ok : K true s25_T s25_t 4 s25_D4 s25_G5x5 = true := rfl
noncomputable def s25_G5x6 : List StP := [([w58,w68,w82,w99,w114],[27,15,14,8,2,35,1,6,23,5,7,103,102,0]),([w10,w58,w68,w82,w99,w114],[2,3,1,35,6,7,16,10,12,18,44,21,9,136,103,0]),([w58,w68,w83,w111,w114],[7,2,4,6,1,5,16,23,9,20,3,151,157,144,158]),([w58,w68,w83,w101,w114],[7,8,2,4,1,5,6,16,52,11,42,151,158]),([w10,w58,w68,w83,w101,w114],[2,3,1,4,5,6,7,16,52,42,18,21,9,144,158]),([w58,w68,w83,w98,w114],[15,20,8,1,5,7,23,2,16,4,103,144,0]),([w10,w58,w68,w83,w98,w114],[2,4,3,1,6,7,16,23,20,18,44,21,9,158,144]),([w10,w58,w68,w83,w111,w114],[2,4,6,7,1,5,9,23,20,21,17,3,76,144,158])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x6_ok : K true s25_T s25_t 4 s25_D4 s25_G5x6 = true := rfl
noncomputable def s25_G5x7 : List StP := [([w50,w58,w68,w83,w99,w114],[3,1,32,20,34,2,7,23,4,39,45,5,17,9,107,0]),([w44,w58,w68,w83,w99,w114],[3,5,1,20,16,11,7,23,2,4,65,18,9]),([w10,w58,w68,w83,w99,w118],[4,2,1,3,7,16,6,45,20,14,42,18,44,21,9,136])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x7_ok : K true s25_T s25_t 4 s25_D4 s25_G5x7 = true := rfl
noncomputable def s25_G5x8 : List StP := [([w44,w58,w81,w99,w114,w117],[3,5,1,2,10,7,29,4,22,19,18,9,61,35,6,86,0]),([w56,w58,w68,w81,w99,w117],[2,3,1,5,8,10,6,7,29,12,22,31,19,17,9,87]),([w10,w58,w68,w81,w99,w117],[2,3,1,6,24,7,5,16,10,29,39,18,21,19,9,81,0]),([w11,w58,w81,w99,w116],[15,41,8,27,17,5,6,14,11,1,119,118,87,0]),([w9,w58,w81,w99,w114,w116],[3,1,10,7,4,43,17,26,35,46,18,37,9,19,40,47,6,86,120,0]),([w44,w57,w58,w81,w99,w114],[3,5,1,6,8,12,13,19,40,17,53,10,9,104]),([w10,w57,w68,w81,w99,w114],[2,3,7,1,13,6,5,33,16,26,12,4,18,21,19,9,81]),([w58,w64,w68,w81,w101,w114],[37,3,25,5,1,36,28,11,18,2,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x8_ok : K true s25_T s25_t 4 s25_D4 s25_G5x8 = true := rfl
noncomputable def s25_G5x9 : List StP := [([w10,w11,w60,w81,w99,w114],[3,1,13,11,6,4,33,7,22,10,12,2,38,70,21,9,8,50,132]),([w9,w58,w60,w81,w99,w114],[8,5,3,12,6,4,13,35,46,29,10,22,73,47,9,36,120,0]),([w57,w58,w60,w81,w99,w114],[3,12,1,6,4,33,13,14,22,54,38,26,19,40,47,9,172]),([w11,0xaa00ee00aa00ee00,w58,w60,w81,w114],[3,1,14,6,11,13,4,33,38,22,29,10,172,113,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x9_ok : K true s25_T s25_t 4 s25_D4 s25_G5x9 = true := rfl
noncomputable def s25_G5x10 : List StP := [([w8,w58,w81,w99,w114,w117],[3,5,1,10,7,22,19,40,18,29,9,61,35,4,6,86,0]),([w58,w68,w83,w99,w114,w118],[2,3,1,5,8,4,20,7,45,23,9,6,0]),([w58,w68,w83,w99,w114,0xfffffafafffffafa],[2,1,4,5,7,23,20,8,17,48,3,16,159,151]),([w10,w48,w58,w68,w83,w99],[4,1,2,3,6,16,21,49,23,20,14,42,7,9,0]),([w8,w57,w58,w81,w99,w114],[3,5,1,8,12,6,13,19,40,17,10,9,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x10_ok : K true s25_T s25_t 4 s25_D4 s25_G5x10 = true := rfl
noncomputable def s25_G5x11 : List StP := [([w11,w58,w81,w99,w114,w116],[10,3,1,8,5,7,4,26,35,17,2,9,6,86,114,113]),([w10,w58,w81,w99,w118,w119],[3,1,4,2,29,7,17,18,43,19,132,0]),([w10,w11,w58,w81,w99,w118],[4,3,2,1,8,12,14,31,19,7,44,21,9,50,6,145]),([w11,w60,w81,w99,w114,w118],[3,1,13,7,4,12,11,33,14,2,38,29,22,31,9,6,132]),([w57,w68,w81,w99,w114,w118],[2,3,1,5,7,12,13,18,10,26,9,20,33,6,140]),([w9,w58,w68,w81,w101,w114],[3,37,2,1,6,5,36,51,4,39,18,19,17,9,144,153,0]),([w10,w11,w58,w81,w98,w114],[3,2,4,1,8,7,6,10,12,19,17,44,21,9,50,162,163,0]),([w11,0x00aa00ee00aa00ee,w58,w60,w81,w114],[3,6,11,12,13,4,33,38,46,22,47,29,72,20,114])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x11_ok : K true s25_T s25_t 4 s25_D4 s25_G5x11 = true := rfl
noncomputable def s25_D5 : BTree StP := (BN (BN (BN (BN (BN (BL s25_G5x0) (BL s25_G5x1)) (BL s25_G5x2)) (BL s25_G5x3)) (BN (BL s25_G5x4) (BL s25_G5x5))) (BN (BN (BN (BL []) (BN (BL s25_G5x6) (BL s25_G5x7))) (BN (BL s25_G5x8) (BL s25_G5x9))) (BN (BL s25_G5x10) (BL s25_G5x11))))
theorem s25_I5 : LevelNT true s25_T 5 s25_D5 := (LN (LN (LN (LN (LN (LL s25_B s25_W s25_I4 s25_G5x0_ok) (LL s25_B s25_W s25_I4 s25_G5x1_ok)) (LL s25_B s25_W s25_I4 s25_G5x2_ok)) (LL s25_B s25_W s25_I4 s25_G5x3_ok)) (LN (LL s25_B s25_W s25_I4 s25_G5x4_ok) (LL s25_B s25_W s25_I4 s25_G5x5_ok))) (LN (LN (LN levelEmpty (LN (LL s25_B s25_W s25_I4 s25_G5x6_ok) (LL s25_B s25_W s25_I4 s25_G5x7_ok))) (LN (LL s25_B s25_W s25_I4 s25_G5x8_ok) (LL s25_B s25_W s25_I4 s25_G5x9_ok))) (LN (LL s25_B s25_W s25_I4 s25_G5x10_ok) (LL s25_B s25_W s25_I4 s25_G5x11_ok))))
noncomputable def s25_G6x0 : List StP := [([w44,w50,w58,w81,w99,w114],[3,5,6,1,32,24,2,4,10,15,41,27,7,14,19,17,87,84,80,85,0]),([w50,w56,w58,w68,w81,w99,w114],[3,1,32,34,2,6,10,13,4,7,12,22,31,5,17,9,91,80,87,0]),([w50,w58,w68,w81,w99,w114,w118],[3,1,32,34,2,12,24,7,25,4,39,31,10,5,9,6,105,87]),([w10,w50,w58,w68,w81,w99,w114],[3,1,32,2,34,6,7,10,12,25,4,39,21,5,17,9,80,87,83,85,91,0]),([w48,w50,w58,w68,w81,w99,w114],[3,1,32,2,34,12,24,10,7,6,13,4,22,21,5,9,92,87,83,85,0]),([w44,w56,w58,w68,w81,w99,w114],[3,5,1,6,4,8,11,28,10,13,2,7,12,26,31,9,104,87]),([w10,w44,w58,w68,w81,w99,w114],[3,1,5,4,6,16,11,7,10,12,25,2,79,18,21,9,126,87,82,115,0]),([w58,0xcc88cc88cc88cc88,w81,w99,w114],[8,7,4,78,6,16,32,2,3,12,132,134,85,133]),([w56,w58,w68,w81,w99,w118],[4,3,1,5,8,2,12,31,6,16,24,11,15,68,58,30,7,14,91,110,141,140,0]),([w10,w58,w68,w81,w99,w118],[2,15,1,14,30,5,24,31,12,7,25,21,11,6,28,139,137,91,0]),([w10,w58,w68,w81,w99,w114,w118],[2,3,1,4,8,5,19,132,141,143,0]),([w10,w48,w58,w68,w81,w99],[2,15,1,14,30,6,16,12,21,49,24,11,7,139,132,159,0]),([w9,w11,w58,w81,w99,w114],[3,1,10,5,6,14,2,8,15,27,7,4,13,22,19,17,87,102,132,114,100,120,104,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x0_ok : K true s25_T s25_t 5 s25_D5 s25_G6x0 = true := rfl
noncomputable def s25_G6x1 : List StP := [([w58,w63,w81,w99,w114],[27,15,16,2,13,12,30,1,5,8,11,114,183,91,87,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x1_ok : K true s25_T s25_t 5 s25_D5 s25_G6x1 = true := rfl
noncomputable def s25_G6x2 : List StP := [([w58,w68,w81,w101,w114],[8,7,77,1,5,36,11,2,4,28,132,144,121,0]),([w10,w58,w68,w81,w101,w114],[2,3,30,7,1,8,5,25,6,28,36,11,132,144,121,158,0]),([w10,w58,w68,w81,w98,w114],[15,2,8,30,16,1,5,7,6,21,119,158,161,139,144,0]),([0xaaaaaa00aaaaaa00,w58,w68,w81,w99,w114],[15,14,8,4,41,6,2,176,132,177]),([w55,w58,w68,w81,w99,w114],[15,14,2,1,8,30,119,181,91,89,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x2_ok : K true s25_T s25_t 5 s25_D5 s25_G6x2 = true := rfl
noncomputable def s25_G6x3 : List StP := [([w58,w68,w90,w99,w114],[8,10,4,48,13,5,11,2,1,12,56,132,167,166,110,0]),([w58,w68,w81,w105,w114],[30,13,12,75,10,3,2,1,5,8,11,169,89,91,168,110,0]),([w11,w57,w58,w81,w99,w114],[3,5,1,6,14,8,13,2,33,11,15,4,26,100,87,172,126,113,124,173,80,174,0]),([w11,w57,w58,w68,w81,w99,w114],[3,5,1,13,8,11,6,12,2,9,87,126,124]),([0x5555550055555500,w58,w68,w81,w99,w114],[15,8,16,4,2,12,178,132,179]),([w58,0xaaffaaaaaaffaaaa,w68,w81,w99,w114],[15,8,16,2,1,5,12,30,7,96,91,180])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x3_ok : K true s25_T s25_t 5 s25_D5 s25_G6x3 = true := rfl
noncomputable def s25_G6x4 : List StP := [([w58,w68,w81,w99,w114,w116],[15,27,8,4,1,5,25,28,2,119,116,110,117,89,0]),([w44,w58,w68,w81,w99,w114,w116],[3,5,1,11,28,10,4,7,25,26,18,9,16,87,122,123,115,0]),([w44,w58,0xbbbb0000bbbb0000,w68,w81,w99,w114],[3,5,1,28,10,4,8,11,7,13,2,26,9,87,116,123]),([w58,w65,w68,w81,w99,w114],[25,32,34,24,15,1,27,2,6,14,4,87,92,149,89,88]),([w51,w58,w81,w99,w114],[8,7,4,13,6,11,5,1,24,2,132,109,87,110,105]),([w58,w60,w68,w81,w99,w114],[3,6,1,4,5,24,13,15,14,10,22,33,8,41,110,124,105,88,89,109,117,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x4_ok : K true s25_T s25_t 5 s25_D5 s25_G6x4 = true := rfl
noncomputable def s25_G6x5 : List StP := [([w8,w58,w68,w81,w99,w114],[3,5,1,10,4,6,24,11,25,8,15,27,14,13,2,28,41,87,125,92,124,89,88,116]),([w58,w65,w68,w81,w99,w114,w118],[3,1,32,34,2,7,12,25,24,31,10,4,5,9,6,92,87]),([w51,w58,w68,w81,w99,w114],[13,11,1,24,5,6,8,27,15,7,14,4,87,105,109,88,89]),([w58,w68,0xeeeeaaaaeeeeaaaa,w81,w99,w114],[15,8,6,1,5,2,30,24,25,96,91,148])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x5_ok : K true s25_T s25_t 5 s25_D5 s25_G6x5 = true := rfl
noncomputable def s25_G6x6 : List StP := [([w58,w68,w83,w99,w114],[2,7,60,3,1,6,16,4,5,8,20,9,151,101,136,152,0]),([w10,w58,w68,w83,w99,w114],[2,1,4,3,6,7,16,5,8,25,11,20,21,9,151,136,101,152,0]),([w8,w11,w58,w81,w99,w114],[3,5,1,10,11,6,14,4,8,15,27,7,2,13,26,41,29,87,127,124,113,114,92,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x6_ok : K true s25_T s25_t 5 s25_D5 s25_G6x6 = true := rfl
noncomputable def s25_G6x7 : List StP := [([w58,w68,w81,w99,w114,w117],[15,27,8,2,1,5,25,24,4,6,96,93,87,94,0]),([w50,w58,w68,w81,w99,w114,w117],[3,1,32,34,2,10,7,24,25,22,9,87,98,99,0]),([w45,w58,w81,w99,w114],[8,7,4,13,6,11,5,1,2,28,12,132,128,87,126,0]),([w58,w64,w68,w81,w99,w114],[25,1,11,28,14,8,5,4,27,15,2,87,104,155,89,88]),([w10,w58,w64,w68,w81,w99,w114],[3,1,5,4,7,6,16,25,11,10,12,18,21,2,9,119,87,155,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x7_ok : K true s25_T s25_t 5 s25_D5 s25_G6x7 = true := rfl
noncomputable def s25_G6x8 : List StP := [([0x7777000077770000,w50,w58,w68,w81,w99,w114],[3,1,5,32,10,2,7,8,34,24,13,4,22,9,87,93,99]),([w11,w50,w58,w81,w99,w114],[3,5,2,6,10,32,1,14,15,34,27,7,4,22,19,17,13,69,87,111,91,110,85,99,112,113,114,0]),([w11,w44,w58,w81,w99,w114],[3,5,1,4,6,10,14,8,11,15,27,7,2,26,41,28,13,53,87,130,91,123,129,113,114,0]),([w11,w58,w81,w99,w114,w118],[3,5,1,2,30,8,7,11,29,6,132,147,92,102,127,80,0]),([w9,w10,w58,w68,w81,w99,w114],[3,1,2,5,7,6,4,10,12,18,21,9,16,119,97,132,87,0]),([w10,w11,w58,w68,w81,w99,w114],[3,1,5,7,11,6,8,12,104,132,87,102,114,0]),([w11,w58,w60,w68,w81,w99,w114],[3,5,1,13,11,12,6,4,33,9,20,87,105,100,114,132])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x8_ok : K true s25_T s25_t 5 s25_D5 s25_G6x8 = true := rfl
noncomputable def s25_G6x9 : List StP := [([w11,w58,w68,w81,w99,w114,w118],[3,5,1,7,8,11,12,4,31,10,9,6,92,87,110,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x9_ok : K true s25_T s25_t 5 s25_D5 s25_G6x9 = true := rfl
noncomputable def s25_G6x10 : List StP := [([w9,w58,w68,w81,w99,w114],[3,1,10,2,6,5,14,8,25,27,15,13,4,24,87,97,104,89,88,100,93,0]),([w45,w58,w68,w81,w99,w114],[13,11,1,28,14,27,5,8,15,7,4,87,126,128,88,89]),([w58,w81,w99,w114,w118,w119],[15,8,1,5,2,30,7,17,12,96,91,146,0]),([w10,w58,w81,w99,w114,w119],[15,4,8,2,43,29,7,6,119,132,160,0]),([w10,w11,w58,w81,w99,w114],[3,1,4,2,7,5,8,11,12,17,132,156,80,102,127,114,104,0]),([0x2222aaaa2222aaaa,w58,w68,w81,w99,w114],[15,14,8,2,1,5,30,6,25,119,91,154]),([w11,w58,w60,w81,w99,w114],[3,5,6,14,13,1,8,4,33,11,41,15,22,2,124,87,132,105,114,100,80,0]),([w57,w58,w68,w81,w99,w114],[2,3,1,6,5,14,8,13,33,15,10,26,126,100,172,87,89,128,94,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x10_ok : K true s25_T s25_t 5 s25_D5 s25_G6x10 = true := rfl
noncomputable def s25_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s25_G6x0) (BL s25_G6x1)) (BL s25_G6x2)) (BL s25_G6x3)) (BL [])) (BN (BL s25_G6x4) (BL s25_G6x5))) (BN (BN (BL s25_G6x6) (BN (BL s25_G6x7) (BL s25_G6x8))) (BN (BL []) (BN (BL s25_G6x9) (BL s25_G6x10)))))
theorem s25_I6 : LevelNT true s25_T 6 s25_D6 := (LN (LN (LN (LN (LN (LN (LL s25_B s25_W s25_I5 s25_G6x0_ok) (LL s25_B s25_W s25_I5 s25_G6x1_ok)) (LL s25_B s25_W s25_I5 s25_G6x2_ok)) (LL s25_B s25_W s25_I5 s25_G6x3_ok)) levelEmpty) (LN (LL s25_B s25_W s25_I5 s25_G6x4_ok) (LL s25_B s25_W s25_I5 s25_G6x5_ok))) (LN (LN (LL s25_B s25_W s25_I5 s25_G6x6_ok) (LN (LL s25_B s25_W s25_I5 s25_G6x7_ok) (LL s25_B s25_W s25_I5 s25_G6x8_ok))) (LN levelEmpty (LN (LL s25_B s25_W s25_I5 s25_G6x9_ok) (LL s25_B s25_W s25_I5 s25_G6x10_ok)))))
noncomputable def s25_G7x0 : List StP := [([w50,w58,w68,w81,w99,w114],[15,14,32,1,34,6,24,10,2,7,4,5,90,83,91,87,0]),([w44,w58,w68,w81,w99,w114],[15,14,28,5,1,10,8,11,7,2,4,90,82,110,91,0]),([w58,w68,w81,w99,w106,w114],[14,3,6,27,4,8,2,1,132,90,131,0]),([w17,w58,w68,w81,w99,w114],[8,14,4,3,6,12,2,5,132,90,135]),([w56,w58,w68,w81,w99,w114],[8,4,1,5,2,6,11,10,13,28,7,12,31,132,117,126,136,80,0]),([w58,w68,w81,w99,w114,w118],[2,3,1,5,30,12,7,8,14,31,29,9,6,142,132,92,143,110,136,0]),([w10,w58,w68,w81,w99,w114],[2,3,1,30,5,6,7,16,8,12,21,9,136,132,104,150,88,142,0]),([w48,w58,w68,w81,w99,w114],[8,4,1,13,12,10,5,11,2,24,7,6,21,132,94,105,142,80,88,110,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G7x0_ok : K true s25_T s25_t 6 s25_D6 s25_G7x0 = true := rfl
noncomputable def s25_G7x1 : List StP := [([w58,w68,w81,w99,w114,w127],[10,3,14,4,8,16,2,1,132,90,175,0]),([w24,w58,w68,w81,w99,w114],[7,8,1,14,15,4,2,5,37,16,90,91,184,89,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G7x1_ok : K true s25_T s25_t 6 s25_D6 s25_G7x1 = true := rfl
noncomputable def s25_G7x2 : List StP := [([w58,0xcccc0000cccc0000,w68,w81,w99,w114],[25,34,8,2,4,15,1,6,12,32,90,91,170,145,0]),([w58,w81,w99,w114,w119],[27,15,43,8,1,29,5,7,2,4,6,90,86,91,145,0]),([w11,w58,w81,w99,w114],[10,3,5,1,30,6,2,14,13,8,7,11,9,145,132,114,80,0]),([w11,w58,w68,w81,w99,w114],[27,15,5,1,13,6,12,11,8,7,90,145,91,87,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G7x2_ok : K true s25_T s25_t 6 s25_D6 s25_G7x2 = true := rfl
noncomputable def s25_D7 : BTree StP := (BN (BN (BN (BN (BL s25_G7x0) (BL s25_G7x1)) (BL [])) (BL [])) (BL s25_G7x2))
theorem s25_I7 : LevelNT true s25_T 7 s25_D7 := (LN (LN (LN (LN (LL s25_B s25_W s25_I6 s25_G7x0_ok) (LL s25_B s25_W s25_I6 s25_G7x1_ok)) levelEmpty) levelEmpty) (LL s25_B s25_W s25_I6 s25_G7x2_ok))
noncomputable def s25_G8x0 : List StP := [([w58,w68,w81,w99,w114],[10,2,3,1,6,5,30,14,8,27,7,15,17,81,90,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G8x0_ok : K true s25_T s25_t 7 s25_D7 s25_G8x0 = true := rfl
noncomputable def s25_D8 : BTree StP := (BL s25_G8x0)
theorem s25_I8 : LevelNT true s25_T 8 s25_D8 := (LL s25_B s25_W s25_I7 s25_G8x0_ok)
theorem s25_L : LowN true s25_R s25_T 9 := lowSearchT s25_B s25_I8 0 rfl
def s26_T : Nat := 0x07e607e607e607e6
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0x0000000000003333,3,[0,3,2]),(0x0000000000005555,3,[1,3,2]),(0x0000000000000f0f,4,[3,0,1]),(0x00000000000000ff,4,[2,0,1]),(0x000000000000aaaa,3,[3,1,2]),(0x000000000000cccc,3,[3,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_Y : ∀ q ∈ s26_Z, SliceN true s26_R s26_T q := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s26_B s11_B s11_L rfl,mkSlice (w := 0) s26_B s11_B s11_L rfl,mkSlice (w := 0) s26_B s21_B s21_L rfl,mkSlice (w := 0) s26_B s14_B s14_L rfl,phaseSlice (w := 1) (flip := true) s3_B s3_L rfl,phaseSlice (w := 2) (flip := true) s3_B s3_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (3,[(3,0,2)]))) (RL (4,[]))) (RN (RL (2,[])) (RL (3,[(3,0,1)])))) (RN (RN (RN (RL (1,[])) (RL (2,[(1,0,2)]))) (RL (5,[]))) (RN (RL (3,[])) (RL (2,[(1,0,1)])))))
def s26_t : Tabs := (10,37,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RN (RN (RN (RL (8,12)) (RL (6,3))) (RL (10,14))) (RN (RL (8,0)) (RL (2,4)))) (RN (RN (RN (RL (2,0)) (RL (10,13))) (RL (1,13))) (RN (RL (10,11)) (RL (1,11))))) (RN (RN (RN (RN (RL (5,13)) (RL (6,13))) (RL (5,0))) (RN (RL (9,11)) (RL (10,3)))) (RN (RN (RL (5,4)) (RL (7,4))) (RN (RL (6,12)) (RL (2,12)))))) (RN (RN (RN (RN (RN (RL (7,3)) (RL (7,12))) (RL (2,14))) (RN (RL (2,3)) (RL (9,3)))) (RN (RN (RL (1,3)) (RL (6,0))) (RN (RL (5,12)) (RL (1,12))))) (RN (RN (RN (RN (RL (1,0)) (RL (8,11))) (RL (7,15))) (RN (RL (6,4)) (RL (2,11)))) (RN (RN (RL (6,14)) (RL (1,4))) (RN (RL (9,13)) (RL (5,3))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s26_D2 : BTree StP := BL []
theorem s26_I2 : LevelNT true s26_T 2 s26_D2 := levelEmpty
noncomputable def s26_G3x0 : List StP := [([w76,w81,w91,w99],[4,9,3,7,1]),([0x0f080f080f080f08,w58,w68,w99],[4,2,1,5,11,30,18]),([w21,w50,w81,w99],[6,1,2,36,14]),([w58,w68,w81,0xff0eff0eff0eff0e],[7,10,6,21,3,31,5,2]),([w33,w58,w68,w102],[19,6,5,21,30,2,14,18]),([w34,w58,w68,w103],[4,10,22,18,31,2,15,21])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G3x0_ok : K true s26_T s26_t 2 s26_D2 s26_G3x0 = true := rfl
noncomputable def s26_D3 : BTree StP := (BL s26_G3x0)
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := (LL s26_B s26_W s26_I2 s26_G3x0_ok)
noncomputable def s26_G4x0 : List StP := [([w58,w68,w81,w91,w99],[4,5,8,9,7,12,14,1,0]),([w58,w68,w81,w99,0xff88ff88ff88ff88],[4,11,2,5,13,1,3,40,0]),([w50,w76,w81,w99],[1,2,3,9,6,4,20,11,7,23,38,42,0]),([w50,w68,w81,w99,w106],[1,2,14,20,4,6,10,5,19,8,42]),([w50,w58,w81,w99,w108],[1,2,15,20,5,10,6,4,22,3,42]),([w29,w68,w76,w81,w99],[9,6,1,10,7,4,33,27,5,37,35,19,14,18,38]),([w30,w58,w76,w81,w99],[3,9,10,16,1,6,5,32,26,4,38]),([0x0e0e0e0e0e0e0e0e,w58,w68,w81,w99],[7,12,3,10,6,9,2,15,41,0]),([w21,w58,w68,w81,w99],[13,11,1,2,10,6,3,0]),([w58,w68,w81,w85,w99],[5,10,3,7,9,12,15,2]),([w58,w68,w81,w99,0xff22ff22ff22ff22],[5,10,1,2,11,13,8]),([w37,w68,w81,w93,w99],[8,16,33,3,10,6,4,5,12,1,28]),([w19,w37,w58,w81,w99],[2,16,10,9,3,6,5,23,15,4,1]),([w58,w68,w81,w87,w99],[4,6,8,12,9,7,14,2]),([w58,w68,w81,w99,0xff44ff44ff44ff44],[4,6,1,2,13,11,3]),([w17,w44,w68,w81,w99],[2,17,6,9,8,10,4,23,14,5,1]),([w44,w58,w81,w96,w99],[3,32,17,8,6,10,5,4,7,1,29]),([w17,w68,w81,w93,w99],[5,2,6,9,8,24,7,4,14,12,1]),([0x00fa00fa00fa00fa,w58,w68,w81,w99],[13,7,5,1,2,6,11,3]),([w58,w68,w81,w102],[5,7,27,1,8,9,6,17,21,3,12,44,0]),([w58,w68,w81,w99,w102],[5,1,7,13,6,25,26,29,3,44]),([w29,w68,w81,w99,w106],[5,14,6,1,2,27,4,25,34,19,8,44,40]),([w33,w58,w68,w99],[19,13,1,2,5,11,18,3,44,0]),([w33,w58,w68,w81,w99],[7,13,5,3,6,2,25,22,15,45]),([w58,w68,w81,0xf0faf0faf0faf0fa,w99],[5,7,13,3,12,9,15,1]),([w19,w58,w81,w96,w99],[4,2,10,9,3,25,12,6,15,7,1]),([0x00fc00fc00fc00fc,w58,w68,w81,w99],[4,11,12,1,2,10,13,3]),([w58,w68,w81,w103],[4,12,26,18,8,10,16,9,7,3,46,0]),([w58,w68,w81,w99,w103],[4,1,12,11,10,24,27,28,3,46]),([w30,w58,w81,w99,w108],[4,15,10,1,2,26,6,24,34,22,3,46,40]),([w34,w58,w68,w99],[4,13,1,2,22,11,21,8,46,0]),([w34,w58,w68,w81,w99],[4,12,11,3,10,2,24,19,28,47]),([w58,w68,w81,0xf0fcf0fcf0fcf0fc,w99],[4,8,12,11,7,9,14,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G4x0_ok : K true s26_T s26_t 3 s26_D3 s26_G4x0 = true := rfl
noncomputable def s26_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s26_G4x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := (LN (LN (LN (LN (LN (LN (LL s26_B s26_W s26_I3 s26_G4x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s26_G5x0 : List StP := [([w50,w58,w68,w81,w99],[1,2,3,20,4,5,9,7,10,6,12,38,39,40,41,0]),([w58,w68,w76,w81,w99],[1,2,8,9,10,6,11,4,13,5,42,43,40,41,0]),([w37,w58,w68,w81,w99],[2,8,3,16,10,5,12,9,4,6,23,13,39,43,40,41,0]),([w44,w58,w68,w81,w99],[2,3,8,17,6,4,7,9,10,5,23,11,38,42,40,41,0]),([w58,w68,w81,w93,w99],[5,8,11,9,7,2,16,12,1,42,40,38,43,41,0]),([w29,w58,w68,w81,w99],[5,3,11,1,7,9,17,8,2,39,40,41,38,43,44,0]),([w58,w68,w81,w99,w106],[5,1,11,2,13,3,12,20,8,42,41,45,38,43,40,0]),([w17,w58,w68,w81,w99],[5,1,2,6,8,13,9,12,11,3,39,41,38,43,40,0]),([w58,w68,w81,w96,w99],[4,8,9,13,17,12,2,7,3,1,43,40,39,42,41,0]),([w30,w58,w68,w81,w99],[4,3,13,1,12,9,16,2,8,38,40,41,42,39,46,0]),([w58,w68,w81,w99,w108],[4,1,13,2,11,8,7,20,3,43,41,47,39,42,40,0]),([w19,w58,w68,w81,w99],[4,1,2,10,9,11,3,7,13,8,38,41,42,39,40,0]),([w58,w68,w81,w99,w109],[4,5,13,11,1,8,3,16,17,2,40,39,42,38,43,41])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G5x0_ok : K true s26_T s26_t 4 s26_D4 s26_G5x0 = true := rfl
noncomputable def s26_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s26_G5x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s26_I5 : LevelNT true s26_T 5 s26_D5 := (LN (LN (LN (LN (LN (LN (LL s26_B s26_W s26_I4 s26_G5x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s26_G6x0 : List StP := [([w58,w68,w81,w99],[4,5,1,2,8,3,13,11,7,12,40,41,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G6x0_ok : K true s26_T s26_t 5 s26_D5 s26_G6x0 = true := rfl
noncomputable def s26_D6 : BTree StP := (BL s26_G6x0)
theorem s26_I6 : LevelNT true s26_T 6 s26_D6 := (LL s26_B s26_W s26_I5 s26_G6x0_ok)
theorem s26_L : LowN true s26_R s26_T 7 := lowSearchT s26_B s26_I6 0 rfl
def s27_T : Nat := 0x000e7676000e7676
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,17,25),(4,3,19)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_slice : SliceN true s27_R s27_T (0x0000000000ff00ff,7,[0,1,4,2]) := mkSlice (w := 0) s27_B s26_B s26_L rfl
theorem s27_L : LowN true s27_R s27_T 8 := lowProjected (k := 7) s27_B s27_slice (by decide)
def s28_T : Nat := 0x001ffa1a001ffa1a
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13),(4,0,16)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_slice : SliceN true s28_R s28_T (0x0000000033333333,7,[0,2,3,4]) := mkSlice (w := 0) s28_B s26_B s26_L rfl
theorem s28_L : LowN true s28_R s28_T 8 := lowProjected (k := 7) s28_B s28_slice (by decide)
def s29_T : Nat := 0x000ffefa000ffefa
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0x0000000055555555,6,[1,2,3,4]) := mkSlice (w := 0) s29_B s9_B s9_L rfl
theorem s29_L : LowN true s29_R s29_T 7 := lowProjected (k := 6) s29_B s29_slice (by decide)
def s30_T : Nat := 0x02fe02fe02fe02fe
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_slice : SliceN true s30_R s30_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s30_B s11_B s11_L rfl
theorem s30_L : LowN true s30_R s30_T 4 := lowProjected (k := 3) s30_B s30_slice (by decide)
def s31_T : Nat := 0x000afefa000afefa
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,4,20)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0x00000000cccccccc,4,[0,2,3,4]),(0x0000000033333333,4,[0,2,3,4]),(0x000000000f0f0f0f,4,[0,1,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_Y : ∀ q ∈ s31_Z, SliceN true s31_R s31_T q := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s31_B s30_B s30_L rfl,mkSlice (w := 0) s31_B s20_B s20_L rfl,mkSlice (w := 0) s31_B s12_B s12_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s31_t : Tabs := (3,11,s31_C.map (mkCut true s31_Z),(RN (RN (RN (RN (RL (1,0)) (RL (17,16))) (RL (9,25))) (RN (RN (RL (4,20)) (RL (17,25))) (RL (10,8)))) (RN (RN (RN (RL (4,0)) (RL (17,21))) (RL (10,2))) (RN (RL (9,8)) (RL (12,8))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s31_D4 : BTree StP := BL []
theorem s31_I4 : LevelNT true s31_T 4 s31_D4 := levelEmpty
noncomputable def s31_G5x0 : List StP := [([w58,w68,w81,w99,w114],[1,7,2,6,3,11,5,10,8,4,9,12,14,13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_G5x0_ok : K true s31_T s31_t 4 s31_D4 s31_G5x0 = true := rfl
noncomputable def s31_D5 : BTree StP := (BL s31_G5x0)
theorem s31_I5 : LevelNT true s31_T 5 s31_D5 := (LL s31_B s31_W s31_I4 s31_G5x0_ok)
theorem s31_L : LowN true s31_R s31_T 6 := lowSearchT s31_B s31_I5 0 rfl
def s32_T : Nat := 0x03fe03fe03fe03fe
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_slice : SliceN true s32_R s32_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s32_B s21_B s21_L rfl
theorem s32_L : LowN true s32_R s32_T 5 := lowProjected (k := 4) s32_B s32_slice (by decide)
def s33_T : Nat := 0x000003fe000003fe
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_slice : SliceN true s33_R s33_T (0x000000000000ffff,5,[0,1,2,3]) := mkSlice (w := 0) s33_B s32_B s32_L rfl
theorem s33_L : LowN true s33_R s33_T 6 := lowProjected (k := 5) s33_B s33_slice (by decide)
def s34_T : Nat := 0x000a555c000a555c
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_slice : SliceN true s34_R s34_T (0x0000000000ff00ff,6,[1,0,4,2]) := mkSlice (w := 0) s34_B s7_B s7_L rfl
theorem s34_L : LowN true s34_R s34_T 7 := lowProjected (k := 6) s34_B s34_slice (by decide)
def s35_T : Nat := 0x03ee03ee03ee03ee
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_slice : SliceN true s35_R s35_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s35_B s21_B s21_L rfl
theorem s35_L : LowN true s35_R s35_T 5 := lowProjected (k := 4) s35_B s35_slice (by decide)
def s36_T : Nat := 0xeeeefff0eeeefff0
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,0,4),(3,0,8),(4,1,17)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s36_slice : SliceN true s36_R s36_T (0x0000000000ff00ff,4,[2,4,0,1]) := mkSlice (w := 0) s36_B s24_B s24_L rfl
theorem s36_L : LowN true s36_R s36_T 5 := lowProjected (k := 4) s36_B s36_slice (by decide)
def stop_T : Nat := 0x11111010000ffefa
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,0,16),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x5555555555555555,9,[2,3,4,5,1]),(0x0f0f0f0f0f0f0f0f,9,[4,3,0,1,5]),(0x00ff00ff00ff00ff,8,[2,4,0,1,5]),(0x0033003300330033,7,[2,4,5,0]),(0x3333333333333333,8,[2,3,4,5,0]),(0x00000000ffffffff,7,[0,1,2,3,4]),(0x0000ffff0000ffff,6,[2,3,0,1,5]),(0xcccccccccccccccc,6,[0,2,3,4,5]),(0x00000000cccccccc,5,[0,2,3,4]),(0xff00ff00ff00ff00,7,[5,2,0,1,4]),(0x0000000033333333,5,[0,2,3,4]),(0x3300330033003300,6,[2,5,4,0]),(0x0303030303030303,6,[4,3,5,0]),(0x0000000000330033,4,[0,2,4]),(0xffff0000ffff0000,5,[0,1,2,3,5]),(0x000000ff000000ff,4,[2,0,1,5]),(0x00ff000000ff0000,4,[2,5,0,1]),(0x1111111111111111,5,[5,2,3,4]),(0x0000ff000000ff00,4,[2,0,1,5]),(0xf000f000f000f000,4,[4,5,0,1]),(0x0f000f000f000f00,6,[4,0,1,5]),(0x0055005500550055,6,[2,4,5,1]),(0x00f000f000f000f0,4,[4,5,0,1]),(0x000000000f0f0f0f,5,[0,1,4,3]),(0x3333000033330000,4,[0,2,3,5]),(0x0000555500005555,4,[2,3,1,5]),(0x0000000055555555,6,[1,2,3,4]),(0x00cc00cc00cc00cc,5,[0,2,4,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s17_B s17_L rfl,mkSlice (w := 0) stop_B s25_B s25_L rfl,mkSlice (w := 0) stop_B s27_B s27_L rfl,mkSlice (w := 0) stop_B s26_B s26_L rfl,mkSlice (w := 0) stop_B s28_B s28_L rfl,mkSlice (w := 0) stop_B s29_B s29_L rfl,mkSlice (w := 0) stop_B s31_B s31_L rfl,mkSlice (w := 2) stop_B s33_B s33_L rfl,mkSlice (w := 2) stop_B s32_B s32_L rfl,mkSlice (w := 8) stop_B s34_B s34_L rfl,mkSlice (w := 0) stop_B s35_B s35_L rfl,mkSlice (w := 8) stop_B s7_B s7_L rfl,mkSlice (w := 0) stop_B s19_B s19_L rfl,mkSlice (w := 0) stop_B s21_B s21_L rfl,phaseSlice (w := 16) (flip := true) s36_B s36_L rfl,mkSlice (w := 0) stop_B s20_B s20_L rfl,phaseSlice (w := 16) (flip := true) s24_B s24_L rfl,mkSlice (w := 0) stop_B s15_B s15_L rfl,mkSlice (w := 8) stop_B s30_B s30_L rfl,phaseSlice (w := 12) (flip := true) s24_B s24_L rfl,mkSlice (w := 8) stop_B s18_B s18_L rfl,mkSlice (w := 0) stop_B s6_B s6_L rfl,phaseSlice (w := 4) (flip := true) s24_B s24_L rfl,mkSlice (w := 0) stop_B s23_B s23_L rfl,phaseSlice (w := 16) (flip := true) s13_B s13_L rfl,mkSlice (w := 0) stop_B s12_B s12_L rfl,mkSlice (w := 0) stop_B s9_B s9_L rfl,mkSlice (w := 2) stop_B s22_B s22_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[(1,1,4),(3,5,0),(0,5,3)]))) (RN (RL (5,[(1,0,4),(1,5,1)])) (RL (26,[(1,0,3)])))) (RN (RN (RL (1,[(2,0,4),(1,0,3)])) (RL (0,[(3,1,3)]))) (RN (RL (2,[(0,3,4),(1,5,2),(0,6,1)])) (RL (2,[(2,1,4),(3,5,3)]))))) (RN (RN (RN (RL (1,[(2,0,4),(1,5,2),(1,0,3),(2,7,1)])) (RL (1,[(2,1,4),(2,0,4),(1,6,2),(3,6,3)]))) (RN (RL (1,[(1,0,1),(2,0,4),(1,6,3)])) (RL (4,[(2,2,3),(1,5,4),(0,5,1)])))) (RN (RN (RL (11,[(1,1,2)])) (RL (0,[(0,2,3),(1,5,1)]))) (RL (21,[(0,2,3)]))))) (RN (RN (RN (RN (RL (1,[(2,0,4),(1,5,3)])) (RL (0,[(2,2,3),(1,1,3),(1,2,3)]))) (RN (RL (0,[(1,1,2),(1,2,3)])) (RL (1,[(2,0,4),(1,5,2),(1,6,3),(0,7,4)])))) (RN (RN (RL (1,[(1,3,4),(3,5,0),(1,6,2)])) (RL (5,[(1,2,3),(2,5,1)]))) (RL (0,[(1,1,3),(0,5,4),(1,2,4),(0,7,3)])))) (RN (RN (RN (RL (0,[(1,2,4),(1,2,3)])) (RL (1,[(3,0,4),(1,5,1)]))) (RN (RL (2,[(3,1,4)])) (RL (6,[(1,2,3)])))) (RN (RN (RL (3,[(3,1,2)])) (RL (5,[(1,3,4),(2,5,1)]))) (RL (1,[(1,1,4),(3,5,0),(0,5,3),(1,2,7)])))))) (RN (RN (RN (RN (RN (RL (0,[(2,2,4),(1,2,4)])) (RL (11,[(3,1,2)]))) (RN (RL (1,[(0,0,4),(1,0,1)])) (RL (5,[(1,0,4),(1,5,1),(0,6,3)])))) (RN (RN (RL (1,[(1,3,4),(2,5,0)])) (RL (1,[(0,0,4),(1,5,3)]))) (RN (RL (4,[(1,1,3),(1,2,4),(2,6,3)])) (RL (0,[(3,2,3),(1,5,4)]))))) (RN (RN (RN (RL (11,[])) (RL (1,[(1,1,4),(2,5,0)]))) (RN (RL (1,[(1,0,1),(2,5,4)])) (RL (0,[(2,2,3),(1,5,4),(0,6,1),(3,5,4)])))) (RN (RN (RL (1,[(2,0,4),(1,3,4)])) (RL (1,[(1,0,4),(1,5,3),(3,1,6)]))) (RL (9,[(1,2,3)]))))) (RN (RN (RN (RN (RL (3,[(1,1,2)])) (RL (1,[(2,0,4),(1,5,2),(1,6,3),(1,1,4),(0,7,8)]))) (RN (RL (1,[(2,0,4)])) (RL (1,[(2,0,4),(1,5,2)])))) (RN (RN (RL (0,[(2,2,3),(2,2,4)])) (RL (2,[(0,1,4),(1,5,0),(3,3,6)]))) (RL (1,[(1,1,4),(0,5,3),(1,2,6),(2,7,0)])))) (RN (RN (RN (RL (1,[(2,0,4),(1,0,4)])) (RL (1,[(2,1,4),(2,0,4),(1,6,2)]))) (RN (RL (1,[(1,1,4),(0,5,3),(1,2,6)])) (RL (4,[(2,2,3),(0,5,1),(1,6,0)])))) (RN (RN (RL (0,[(2,3,4),(1,5,2)])) (RL (2,[(2,1,4),(1,5,2),(1,2,3),(0,7,4)]))) (RL (0,[(2,2,3),(1,1,3),(0,6,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(1,2,4)])) (RL (9,[(1,1,4)]))) (RN (RL (1,[(1,0,4)])) (RL (4,[(2,2,3),(1,5,4),(0,6,1),(1,7,0)])))) (RN (RN (RL (9,[(3,0,4),(1,5,2)])) (RL (0,[(3,1,3),(3,5,2)]))) (RN (RL (8,[(1,0,2)])) (RL (1,[(2,0,4),(1,5,1)]))))) (RN (RN (RN (RL (4,[(2,2,3),(3,1,2)])) (RL (0,[(1,1,3),(0,5,2)]))) (RN (RL (9,[(2,0,4)])) (RL (1,[(2,0,4),(1,5,2),(1,5,3),(2,7,1)])))) (RN (RN (RL (1,[(1,3,4),(1,0,4)])) (RL (4,[(0,2,3),(1,2,3),(3,5,6)]))) (RL (2,[(1,2,4),(0,3,4),(1,6,2)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (0,[(2,2,3),(1,1,3)]))) (RN (RL (3,[(2,1,2),(1,1,2)])) (RL (1,[(2,0,4),(1,5,2),(2,6,3)])))) (RN (RN (RL (1,[(2,0,3),(1,1,4)])) (RL (2,[(0,1,4),(1,5,0),(0,3,6)]))) (RL (5,[(0,1,3),(1,5,0),(2,6,4),(1,7,2)])))) (RN (RN (RN (RL (4,[(2,2,3),(1,2,3)])) (RL (6,[(2,1,4)]))) (RN (RL (1,[(2,0,1),(3,0,4)])) (RL (6,[(3,2,3)])))) (RN (RN (RL (1,[(3,3,4)])) (RL (1,[(1,0,4),(2,0,4),(1,6,2)]))) (RL (0,[(1,1,3),(1,2,3),(0,5,4)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(2,0,4),(1,1,4),(2,6,3)]))) (RN (RL (5,[(1,3,4)])) (RL (0,[(3,2,4),(2,2,3),(0,3,4)])))) (RN (RN (RL (1,[(2,0,3)])) (RL (22,[(1,2,3)]))) (RL (2,[(1,1,2),(2,5,4),(1,2,3),(0,7,4)])))) (RN (RN (RN (RL (8,[(1,1,2)])) (RL (2,[(2,1,4),(3,3,4)]))) (RN (RL (1,[(2,0,1),(1,5,4)])) (RL (0,[(2,2,3),(1,5,4),(2,6,1),(3,5,4)])))) (RN (RN (RL (0,[(1,3,4),(0,5,2)])) (RL (24,[]))) (RL (3,[(0,2,3)]))))) (RN (RN (RN (RN (RL (0,[(1,2,3),(1,2,4),(2,6,1)])) (RL (5,[(1,0,4),(3,5,1)]))) (RN (RL (0,[(2,2,3)])) (RL (1,[(2,0,4),(1,5,2),(1,6,4)])))) (RN (RN (RL (2,[(1,3,4)])) (RL (0,[(0,2,3),(1,5,0),(2,1,6)]))) (RL (1,[(1,1,4),(0,5,3),(1,2,6),(0,5,0)])))) (RN (RN (RN (RL (4,[(2,2,3),(1,5,4)])) (RL (2,[(2,1,4),(1,5,2),(1,5,3)]))) (RN (RL (6,[(1,1,4),(0,5,3),(1,2,6)])) (RL (1,[(2,0,4),(3,5,3)])))) (RN (RN (RL (0,[(3,2,4),(2,2,3),(1,6,4)])) (RL (0,[(2,2,3),(1,5,4)]))) (RL (4,[(2,2,3),(2,5,1)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (1,[(1,1,4),(0,5,3),(0,5,0)]))) (RN (RL (5,[(1,0,4)])) (RL (1,[(2,0,4),(1,5,2),(1,6,3),(0,7,1)])))) (RN (RN (RL (10,[])) (RL (0,[(3,1,3),(1,5,2)]))) (RN (RL (9,[(1,2,3),(1,5,4)])) (RL (27,[(2,2,3)]))))) (RN (RN (RN (RL (4,[(3,1,2),(2,2,3),(1,6,4)])) (RL (1,[(1,1,4),(2,0,4),(3,6,3)]))) (RN (RL (0,[(3,2,3),(1,1,2)])) (RL (2,[(3,3,4),(2,1,4),(1,6,2)])))) (RN (RN (RL (6,[(1,1,4)])) (RL (3,[(0,1,2),(1,1,2)]))) (RL (1,[(1,1,4),(0,5,3),(1,2,6),(1,7,4)]))))) (RN (RN (RN (RN (RL (4,[(3,1,2)])) (RL (1,[(1,1,4),(1,0,4),(2,0,4),(1,7,3)]))) (RN (RL (2,[(2,1,4),(1,1,4)])) (RL (1,[(2,0,4),(1,5,2),(1,6,3),(2,7,4)])))) (RN (RN (RL (1,[(1,3,4),(3,5,0)])) (RL (6,[(1,0,1),(0,5,3)]))) (RL (3,[(1,1,3),(0,4,2),(1,0,5)])))) (RN (RN (RN (RL (4,[(1,2,3)])) (RL (0,[(2,1,3),(1,2,3)]))) (RN (RL (1,[(2,0,4),(2,0,1)])) (RL (0,[(2,2,3),(3,5,4),(0,3,4),(1,7,2)])))) (RN (RN (RL (5,[(2,1,4)])) (RL (1,[(1,0,4),(2,5,1)]))) (RL (1,[(1,1,4),(0,5,3)])))))) (RN (RN (RN (RN (RN (RL (5,[(1,1,4)])) (RL (11,[(3,1,2),(1,4,3)]))) (RN (RL (9,[(0,0,4),(1,5,1)])) (RL (4,[(2,2,3),(1,5,4),(2,6,1)])))) (RN (RN (RL (1,[(1,0,3),(2,5,4)])) (RL (0,[(0,2,3),(1,5,0),(1,1,6)]))) (RN (RL (9,[(1,2,3),(1,5,4),(0,6,0)])) (RL (0,[(3,2,3),(1,5,1)]))))) (RN (RN (RN (RL (1,[(1,0,3),(1,1,4),(0,5,6)])) (RL (2,[(3,3,4),(1,1,4)]))) (RN (RL (1,[(2,0,1)])) (RL (0,[(2,2,3),(0,3,4),(1,5,4),(0,7,1),(1,8,0)])))) (RN (RN (RL (2,[(2,1,4)])) (RL (0,[(1,2,3),(2,5,4)]))) (RL (9,[(1,2,3),(1,0,4)]))))) (RN (RN (RN (RN (RL (1,[(1,0,4),(1,0,3),(2,6,1)])) (RL (2,[(2,1,4),(1,5,2),(1,6,3)]))) (RN (RL (0,[(2,2,3),(1,1,2)])) (RL (0,[(2,1,2),(2,2,3)])))) (RN (RN (RL (0,[(1,3,4)])) (RL (1,[(0,0,4),(3,5,1)]))) (RL (4,[(1,1,3),(2,2,3),(3,6,4)])))) (RN (RN (RN (RL (1,[(1,0,4),(1,0,3),(2,6,4)])) (RL (0,[(2,1,3),(2,2,3),(3,6,4)]))) (RN (RL (1,[(1,1,4),(0,5,3),(1,2,6),(0,7,0)])) (RL (1,[(2,0,4),(1,5,3),(2,6,1)])))) (RN (RN (RL (0,[(2,3,4),(3,5,2)])) (RL (0,[(2,1,2),(2,2,3),(1,6,4)]))) (RL (2,[(0,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[(1,1,3)])) (RL (5,[(3,1,3)]))) (RN (RL (1,[(1,0,1)])) (RL (8,[(1,1,2),(1,0,3)])))) (RN (RN (RL (0,[(1,2,3),(1,5,4)])) (RL (0,[(0,2,3)]))) (RN (RL (9,[(1,2,3),(2,5,4)])) (RL (3,[(2,1,2),(3,1,2)]))))) (RN (RN (RN (RL (1,[(1,0,3),(1,1,4)])) (RL (0,[(1,1,3),(0,5,2),(1,0,6)]))) (RN (RL (2,[(2,1,4),(3,1,4)])) (RL (1,[(2,0,4),(1,5,2),(1,5,1)])))) (RN (RN (RL (1,[(1,3,4),(2,0,4),(1,6,2)])) (RL (2,[(0,1,4),(1,1,4),(3,5,6)]))) (RL (1,[(1,1,4),(0,5,3),(1,2,6),(2,7,4)]))))) (RN (RN (RN (RN (RL (1,[(1,0,3),(2,5,1),(1,6,4)])) (RL (1,[(1,1,4),(2,0,4),(1,6,2),(1,7,3)]))) (RN (RL (1,[(2,1,4),(1,0,4)])) (RL (1,[(2,0,4),(1,5,2),(3,6,3)])))) (RN (RN (RL (1,[(2,0,3),(1,0,4)])) (RL (11,[(0,1,2),(1,4,0)]))) (RL (20,[(1,1,2),(1,4,0)])))) (RN (RN (RN (RL (1,[(2,0,4),(1,0,3),(1,0,4)])) (RL (1,[(2,0,4),(2,1,4)]))) (RN (RL (1,[(1,1,4)])) (RL (7,[(1,1,2)])))) (RN (RN (RL (1,[(3,3,4),(1,5,1)])) (RL (0,[(2,2,3),(3,5,4)]))) (RL (1,[(1,1,4),(1,0,4),(0,5,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(2,3,4),(1,2,4)])) (RL (1,[(1,1,4),(1,0,4)]))) (RN (RL (9,[(0,0,4)])) (RL (1,[(2,0,4),(1,5,2),(1,6,3),(0,7,1),(0,7,4)])))) (RN (RN (RL (1,[(2,0,3),(1,5,4)])) (RL (6,[(1,0,1),(0,5,3),(1,2,6)]))) (RL (9,[(1,2,3),(1,5,4),(2,6,0)])))) (RN (RN (RN (RL (12,[(1,1,2),(0,4,0)])) (RL (1,[(0,0,4),(1,5,1)]))) (RN (RL (0,[(3,1,2),(1,2,3)])) (RL (5,[(1,0,4),(1,0,1),(2,6,4)])))) (RN (RN (RL (3,[(0,1,2)])) (RL (0,[(1,2,3),(1,5,1),(3,4,6)]))) (RL (2,[(2,1,4),(0,3,4),(1,6,2),(3,5,7)]))))) (RN (RN (RN (RN (RL (4,[(3,1,2),(0,5,3)])) (RL (1,[(1,1,4),(2,0,4),(1,6,2),(1,6,3)]))) (RN (RL (2,[(2,1,4),(1,5,3)])) (RL (26,[])))) (RN (RN (RL (1,[(1,3,4),(1,1,4)])) (RL (5,[(3,2,3)]))) (RL (1,[(1,1,4),(0,5,3),(1,2,6),(3,7,0)])))) (RN (RN (RN (RL (1,[(2,0,4),(1,5,2),(1,0,3)])) (RL (1,[(2,1,4),(2,0,4),(1,6,3)]))) (RN (RL (5,[(0,1,3),(1,5,0)])) (RL (1,[(2,0,4),(1,5,3),(1,5,1)])))) (RN (RN (RL (0,[(1,2,3),(2,2,3),(1,6,4)])) (RL (1,[(2,0,4),(1,5,2),(1,6,3),(1,6,4)]))) (RL (2,[(2,1,4),(0,3,4),(1,5,6)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,1,3),(0,5,4),(0,5,2)]))) (RN (RL (1,[(3,3,4),(3,5,0),(1,2,6)])) (RL (4,[(2,2,3),(1,5,4),(0,6,1)])))) (RN (RN (RL (3,[(2,1,2)])) (RL (1,[(3,1,4)]))) (RN (RL (5,[(0,1,3),(1,5,0),(1,6,4)])) (RL (7,[(2,3,4),(1,1,2)]))))) (RN (RN (RN (RL (8,[(1,0,3)])) (RL (1,[(1,1,4),(2,0,4),(1,6,3)]))) (RN (RL (2,[(0,1,4)])) (RL (4,[(2,2,3),(1,5,4),(0,5,1),(1,7,0)])))) (RN (RN (RL (1,[(1,3,4),(1,1,4),(1,0,4)])) (RL (0,[(0,2,3),(1,2,3)]))) (RL (9,[(1,2,3),(1,5,0)]))))) (RN (RN (RN (RN (RL (0,[(1,2,4),(2,5,1)])) (RL (1,[(1,1,4),(1,0,4),(2,0,4),(1,7,2)]))) (RN (RL (1,[(1,0,1),(1,0,4)])) (RL (0,[(2,2,3),(1,5,4),(2,6,3)])))) (RN (RN (RL (3,[(2,1,2),(1,4,3)])) (RL (1,[(0,0,4),(1,5,1),(0,3,6)]))) (RL (4,[(1,1,3),(2,2,3),(1,6,4)])))) (RN (RN (RN (RL (1,[(1,0,3),(1,0,4)])) (RL (0,[(2,1,3)]))) (RN (RL (16,[])) (RL (0,[(1,2,3),(2,2,3),(3,6,4)])))) (RN (RN (RL (1,[(0,0,4)])) (RL (0,[(1,2,3),(2,5,1)]))) (RL (1,[(1,1,4),(2,5,3)])))))) (RN (RN (RN (RN (RN (RL (1,[(2,0,3),(1,0,3)])) (RL (0,[(2,2,3),(1,1,3),(2,6,4)]))) (RN (RL (0,[(1,1,2),(0,2,3),(1,6,0)])) (RL (1,[(2,0,4),(1,5,2),(1,6,3),(2,7,1)])))) (RN (RN (RL (0,[(1,2,4),(2,5,3)])) (RL (0,[(0,2,3),(1,5,0)]))) (RN (RL (3,[(1,1,3),(0,4,2)])) (RL (1,[(3,0,4),(1,5,3)]))))) (RN (RN (RN (RL (0,[(1,2,4),(1,1,3),(0,5,6)])) (RL (1,[(2,1,4)]))) (RN (RL (0,[(3,1,2)])) (RL (0,[(2,2,3),(3,5,4),(1,5,4),(0,7,1),(1,8,0)])))) (RN (RN (RL (9,[(1,0,3)])) (RL (0,[(1,2,3),(1,5,4),(3,1,6)]))) (RL (1,[(1,1,4),(1,0,4),(0,5,3),(1,2,7)]))))) (RN (RN (RN (RN (RL (10,[(3,2,3)])) (RL (0,[(2,2,3),(1,5,4),(1,1,3),(0,6,7)]))) (RN (RL (1,[(1,0,4),(1,5,1)])) (RL (1,[(2,0,4),(1,5,2),(1,6,1)])))) (RN (RN (RL (1,[(2,0,4),(2,0,3)])) (RL (5,[(1,2,3)]))) (RL (4,[(1,2,4),(1,1,3)])))) (RN (RN (RN (RL (0,[(1,2,3),(1,2,4),(2,6,3)])) (RL (1,[(2,1,4),(2,0,4),(1,6,2),(1,7,3)]))) (RN (RL (17,[(1,0,2)])) (RL (5,[(1,1,4),(0,5,3),(1,6,2)])))) (RN (RN (RL (1,[(3,3,4),(1,5,0)])) (RL (1,[(2,0,4),(1,5,2),(1,6,1),(1,6,3)]))) (RL (0,[(1,1,3),(2,2,3),(0,5,4),(1,6,7)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[(1,0,3)])) (RL (0,[(1,1,3),(2,5,4)]))) (RN (RL (0,[(1,1,2)])) (RL (0,[(2,2,3),(1,5,4),(0,6,1),(1,7,0)])))) (RN (RN (RL (4,[(0,2,3)])) (RL (1,[(3,1,4),(3,5,0)]))) (RN (RL (5,[(0,1,3),(1,5,0),(0,3,4),(1,7,2)])) (RL (1,[(2,0,4),(3,0,4)]))))) (RN (RN (RN (RL (0,[(1,2,4),(1,1,3)])) (RL (1,[(1,1,4),(0,5,0)]))) (RN (RL (0,[(3,2,3),(1,1,2),(2,6,3)])) (RL (1,[(2,0,4),(1,5,2),(3,5,3)])))) (RN (RN (RL (0,[(2,2,3),(1,3,4)])) (RL (1,[(0,0,4),(1,0,4),(3,5,6)]))) (RL (2,[(0,1,4),(0,3,4),(1,6,2)]))))) (RN (RN (RN (RN (RL (0,[(1,2,4),(2,5,1),(1,6,3)])) (RL (0,[(2,2,3),(1,1,3),(3,5,4)]))) (RN (RL (1,[(1,0,4),(1,0,1),(2,6,4)])) (RL (0,[(2,2,3),(2,5,4)])))) (RN (RN (RL (0,[(2,2,4),(1,2,3)])) (RL (0,[(0,2,3),(1,5,0),(1,1,6),(3,4,7)]))) (RL (19,[(1,2,3)])))) (RN (RN (RN (RL (14,[])) (RL (0,[(2,1,3),(2,2,3),(1,2,3)]))) (RN (RL (0,[(1,1,3)])) (RL (1,[(2,0,4),(1,5,3),(0,6,1)])))) (RN (RN (RL (0,[(2,3,4),(1,5,1)])) (RL (1,[(1,0,4),(2,0,4),(1,6,3)]))) (RL (1,[(1,1,4),(1,0,4),(2,5,3)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(1,1,3),(1,2,3)]))) (RN (RL (15,[])) (RL (0,[(2,2,3),(0,3,4),(3,5,4)])))) (RN (RN (RL (0,[(2,2,4),(1,5,3)])) (RL (23,[(0,1,3),(1,4,0)]))) (RL (2,[(1,1,2),(2,5,4),(0,3,4),(1,7,2)])))) (RN (RN (RN (RL (11,[(1,0,2)])) (RL (2,[(0,1,4),(1,5,0)]))) (RN (RL (5,[(3,3,4)])) (RL (0,[(2,2,3),(3,5,4),(1,2,4)])))) (RN (RN (RL (1,[(1,3,4),(0,5,0)])) (RL (0,[(1,2,3),(1,5,1)]))) (RL (1,[(1,1,4),(2,0,4),(0,5,3),(1,2,7),(3,6,8)]))))) (RN (RN (RN (RN (RL (6,[(3,1,3)])) (RL (1,[(1,1,4),(2,0,4),(1,6,2)]))) (RN (RL (0,[(1,1,2),(2,2,3),(1,6,4)])) (RL (0,[(3,2,3),(2,2,3)])))) (RN (RN (RL (0,[(1,3,4),(1,1,3)])) (RL (6,[(3,0,1)]))) (RL (2,[(0,3,4),(1,5,2),(2,6,1)])))) (RN (RN (RN (RL (10,[(1,0,3)])) (RL (1,[(2,1,4),(2,0,4),(1,6,2),(1,6,3)]))) (RN (RL (2,[(0,3,4),(1,5,2)])) (RL (0,[(2,2,3),(1,5,4),(1,5,1)])))) (RN (RN (RL (1,[(3,3,4),(3,5,0),(1,2,6),(1,3,7)])) (RL (25,[]))) (RL (1,[(1,1,4),(2,0,4),(0,5,3),(1,6,7)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,1,3),(0,5,4),(0,5,2),(1,0,7)]))) (RN (RL (1,[(3,3,4),(3,5,0)])) (RL (0,[(2,2,3),(1,5,4),(0,6,1)])))) (RN (RN (RL (2,[(2,1,4),(1,5,2)])) (RL (1,[(3,1,4),(1,5,0)]))) (RN (RL (1,[(1,1,4),(0,5,3),(1,2,6),(1,7,0)])) (RL (0,[(2,2,3),(1,5,1)]))))) (RN (RN (RN (RL (1,[(2,0,4),(1,0,3),(2,6,1)])) (RL (1,[(2,0,4),(1,1,4)]))) (RN (RL (1,[(3,0,4),(1,0,1)])) (RL (1,[(2,0,4),(1,5,2),(1,5,3),(0,7,1)])))) (RN (RN (RL (0,[(1,3,4),(1,2,3)])) (RL (0,[(0,2,3),(1,2,3),(3,5,6)]))) (RL (4,[(1,1,3),(0,2,4),(1,6,3)]))))) (RN (RN (RN (RN (RL (1,[(1,0,3),(2,5,1)])) (RL (1,[(2,0,4),(1,1,4),(1,0,4)]))) (RN (RL (0,[(1,2,3),(1,1,2),(2,6,3)])) (RL (0,[(3,2,4),(2,2,3)])))) (RN (RN (RL (0,[(2,2,4),(1,1,3)])) (RL (5,[(1,2,3),(0,5,1)]))) (RL (2,[(0,3,4),(1,5,2),(1,6,1)])))) (RN (RN (RN (RL (0,[(2,2,3),(1,2,4),(1,2,3)])) (RL (1,[(2,0,4),(2,1,4),(1,0,4)]))) (RN (RL (0,[(3,1,2),(3,2,3)])) (RL (0,[(2,2,3),(0,3,4)])))) (RN (RN (RL (0,[(2,3,4)])) (RL (0,[(2,2,3),(1,2,3)]))) (RL (5,[(0,1,3)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (1,[(1,1,4),(2,5,3),(2,0,4),(1,7,2)]))) (RN (RL (3,[(0,1,2),(1,4,0)])) (RL (0,[(2,2,3),(1,5,4),(2,6,1)])))) (RN (RN (RL (0,[(2,2,4)])) (RL (4,[(0,2,3),(1,5,0),(1,1,6)]))) (RL (0,[(1,1,3),(3,5,2),(0,5,4)])))) (RN (RN (RN (RL (0,[(1,2,4),(1,1,3),(0,5,6),(1,0,7)])) (RL (7,[(1,3,4)]))) (RN (RL (0,[(3,1,2),(1,5,3)])) (RL (0,[(2,2,3),(0,3,4),(1,5,4),(0,7,1)])))) (RN (RN (RL (9,[(3,0,4)])) (RL (1,[(1,0,4),(2,5,3)]))) (RL (13,[(1,0,2)]))))) (RN (RN (RN (RN (RL (9,[(1,0,4)])) (RL (1,[(1,1,4),(2,0,4),(1,6,2),(3,7,3)]))) (RN (RL (9,[(3,0,4),(1,5,2),(1,6,3)])) (RL (1,[(2,0,4),(1,5,2),(2,6,1)])))) (RN (RN (RL (1,[(1,3,4)])) (RL (1,[(3,0,1),(0,0,4)]))) (RL (5,[(0,1,3),(1,5,0),(2,6,4)])))) (RN (RN (RN (RL (0,[(2,2,3),(1,2,4)])) (RL (0,[(2,1,3),(2,2,3),(1,6,4)]))) (RN (RL (1,[(1,1,4),(0,5,3),(1,2,6),(0,7,0),(1,8,4)])) (RL (27,[])))) (RN (RN (RL (0,[(3,2,4),(2,3,4),(3,6,2)])) (RL (1,[(2,0,4),(1,5,2),(1,6,3),(2,6,1)]))) (RL (4,[(2,2,3),(0,5,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,1,3),(1,2,3),(2,5,4)]))) (RN (RL (0,[(0,2,3),(1,1,2)])) (RL (5,[(1,0,4),(1,5,1),(0,6,3),(1,7,2)])))) (RN (RN (RL (1,[(1,0,4),(1,5,3)])) (RL (0,[(0,2,3),(1,5,4)]))) (RN (RL (5,[(0,3,4),(0,1,3),(1,6,0)])) (RL (0,[(3,2,3)]))))) (RN (RN (RN (RL (4,[(1,1,3)])) (RL (0,[(1,1,3),(2,5,2)]))) (RN (RL (0,[(1,1,2),(2,5,3)])) (RL (0,[(2,2,3),(3,5,4),(1,5,4)])))) (RN (RN (RL (1,[(1,3,4),(2,0,4),(3,6,2)])) (RL (0,[(1,2,3)]))) (RL (9,[(1,2,3),(2,5,0)]))))) (RN (RN (RN (RN (RL (5,[(1,1,4),(2,5,3)])) (RL (0,[(1,1,3),(2,2,3),(1,6,4)]))) (RN (RL (1,[(0,0,4),(1,0,4)])) (RL (0,[(3,2,3),(2,2,3),(3,6,4)])))) (RN (RN (RL (2,[(1,1,4)])) (RL (1,[(0,0,4),(1,5,1),(3,3,6)]))) (RL (2,[(0,3,4),(1,5,2),(2,6,1),(1,7,0)])))) (RN (RN (RN (RL (5,[])) (RL (0,[(2,1,3),(2,2,3)]))) (RN (RL (0,[(1,1,3),(0,5,4)])) (RL (6,[(0,1,3),(1,5,0)])))) (RN (RN (RL (2,[(3,3,4)])) (RL (1,[(2,0,4),(1,5,2),(1,6,3)]))) (RL (18,[])))))) (RN (RN (RN (RN (RN (RL (1,[(3,3,4),(1,0,3)])) (RL (0,[(1,1,3),(1,2,3),(2,2,3),(1,7,4)]))) (RN (RL (1,[(2,0,4),(1,0,1)])) (RL (0,[(2,2,3),(0,3,4),(1,5,4)])))) (RN (RN (RL (0,[(1,3,4),(3,5,2)])) (RL (0,[(0,2,3),(1,5,0),(1,1,6),(0,4,7)]))) (RL (1,[(1,1,4),(0,5,3),(1,2,6),(1,7,0),(2,8,4)])))) (RN (RN (RN (RL (13,[])) (RL (1,[(3,0,4)]))) (RN (RL (1,[(2,0,1),(1,0,4)])) (RL (0,[(1,2,4),(2,5,3),(2,2,3),(3,7,4)])))) (RN (RN (RL (0,[(1,3,4),(2,5,2)])) (RL (1,[(1,0,4),(1,5,1),(3,3,6)]))) (RL (1,[(2,0,4),(1,1,4),(0,6,3),(1,2,7)]))))) (RN (RN (RN (RN (RL (0,[(2,2,3),(1,2,4),(2,6,1)])) (RL (1,[(1,1,4),(2,0,4),(1,6,2),(3,6,3)]))) (RN (RL (9,[(3,0,4),(1,5,3)])) (RL (1,[(2,0,4),(1,5,2),(1,5,3)])))) (RN (RN (RL (0,[(1,3,4),(1,1,3),(1,2,3)])) (RL (23,[]))) (RL (2,[(0,3,4),(1,5,2),(3,6,1)])))) (RN (RN (RN (RL (4,[(2,2,3)])) (RL (1,[(2,1,4),(2,0,4),(3,6,3)]))) (RN (RL (18,[(1,1,2)])) (RL (6,[(0,1,3)])))) (RN (RN (RL (7,[(1,0,3)])) (RL (0,[(3,2,3),(2,2,3),(1,6,4)]))) (RL (1,[(2,0,4),(1,1,4),(0,6,3)]))))))))))
def stop_t : Tabs := (459,173,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (10,2)) (RL (12,20))) (RL (5,37))) (RN (RN (RL (56,40)) (RL (36,8))) (RL (56,32)))) (RN (RN (RN (RL (1,2)) (RL (4,33))) (RL (10,33))) (RN (RL (9,25)) (RL (1,32))))) (RN (RN (RN (RN (RL (36,32)) (RL (36,54))) (RL (17,27))) (RN (RN (RL (56,24)) (RL (48,57))) (RL (16,34)))) (RN (RN (RN (RL (48,24)) (RL (11,35))) (RL (3,33))) (RN (RL (7,20)) (RL (4,54)))))) (RN (RN (RN (RN (RN (RL (1,33)) (RL (14,20))) (RL (9,2))) (RN (RN (RL (9,24)) (RL (36,50))) (RL (12,38)))) (RN (RN (RN (RL (3,2)) (RL (9,20))) (RL (16,51))) (RN (RL (48,20)) (RL (4,28))))) (RN (RN (RN (RN (RL (48,50)) (RL (1,29))) (RL (4,21))) (RN (RN (RL (16,33)) (RL (60,28))) (RL (36,46)))) (RN (RN (RN (RL (5,21)) (RL (14,26))) (RL (12,28))) (RN (RL (48,0)) (RL (9,37))))))) (RN (RN (RN (RN (RN (RN (RL (48,32)) (RL (13,20))) (RL (12,32))) (RN (RN (RL (18,50)) (RL (36,33))) (RL (6,0)))) (RN (RN (RN (RL (9,33)) (RL (5,24))) (RL (13,45))) (RN (RL (4,37)) (RL (1,41))))) (RN (RN (RN (RN (RL (36,37)) (RL (48,25))) (RL (44,28))) (RN (RN (RL (52,20)) (RL (52,54))) (RL (36,0)))) (RN (RN (RN (RL (16,49)) (RL (12,24))) (RL (9,0))) (RN (RL (10,42)) (RL (6,54)))))) (RN (RN (RN (RN (RN (RL (16,20)) (RL (18,26))) (RL (10,24))) (RN (RN (RL (48,33)) (RL (48,2))) (RL (13,33)))) (RN (RN (RN (RL (9,8)) (RL (10,32))) (RL (36,28))) (RN (RL (1,25)) (RL (4,49))))) (RN (RN (RN (RN (RL (6,38)) (RL (3,51))) (RL (7,21))) (RN (RL (4,38)) (RL (56,57)))) (RN (RN (RN (RL (17,49)) (RL (18,22))) (RL (44,45))) (RN (RL (4,2)) (RL (11,24)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (16,24)) (RL (12,45))) (RL (7,22))) (RN (RN (RL (13,37)) (RL (36,29))) (RL (1,20)))) (RN (RN (RN (RL (17,25)) (RL (4,45))) (RL (11,26))) (RN (RL (17,20)) (RL (1,37))))) (RN (RN (RN (RN (RL (1,0)) (RL (44,62))) (RL (18,51))) (RN (RN (RL (6,37)) (RL (52,28))) (RL (17,33)))) (RN (RN (RN (RL (9,41)) (RL (12,0))) (RL (7,23))) (RN (RL (10,26)) (RL (5,0)))))) (RN (RN (RN (RN (RN (RL (10,8)) (RL (17,24))) (RL (1,8))) (RN (RN (RL (1,49)) (RL (44,40))) (RL (12,46)))) (RN (RN (RN (RL (4,8)) (RL (10,20))) (RL (18,34))) (RN (RL (16,25)) (RL (4,34))))) (RN (RN (RN (RN (RL (36,38)) (RL (3,34))) (RL (4,46))) (RN (RL (4,32)) (RL (36,53)))) (RN (RN (RN (RL (10,0)) (RL (14,38))) (RL (16,26))) (RN (RL (3,35)) (RL (10,41))))))) (RN (RN (RN (RN (RN (RN (RL (48,49)) (RL (13,28))) (RL (16,21))) (RN (RN (RL (48,34)) (RL (36,45))) (RL (9,32)))) (RN (RN (RN (RL (12,8)) (RL (6,34))) (RL (16,2))) (RN (RL (16,0)) (RL (3,21))))) (RN (RN (RN (RN (RL (17,21)) (RL (56,58))) (RL (1,21))) (RN (RN (RL (16,50)) (RL (56,42))) (RL (36,34)))) (RN (RN (RN (RL (4,20)) (RL (12,40))) (RL (9,57))) (RN (RL (16,32)) (RL (9,34)))))) (RN (RN (RN (RN (RN (RL (4,0)) (RL (36,40))) (RL (12,37))) (RN (RN (RL (6,22)) (RL (48,42))) (RL (14,28)))) (RN (RN (RN (RL (6,2)) (RL (10,37))) (RL (48,8))) (RN (RL (1,35)) (RL (4,53))))) (RN (RN (RN (RN (RL (5,20)) (RL (4,22))) (RL (9,49))) (RN (RL (5,33)) (RL (1,24)))) (RN (RN (RN (RL (10,34)) (RL (19,49))) (RL (48,58))) (RN (RL (6,20)) (RL (11,25))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0 : List StP := [([w4,w75,w114,w123],[51,5,29,8,10,28,114,119,68,76]),([w4,w75,w114,w126],[145,48,29,7,8,10,28,119,68]),([0x00000000fffffefa,w79,w97,w114],[17,107,7,11,16,10,84,28])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G3x0_ok : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
noncomputable def stop_D3 : BTree StP := (BL stop_G3x0)
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LL stop_B stop_W stop_I2 stop_G3x0_ok)
noncomputable def stop_G4x0 : List StP := [([w4,w75,w81,w113,w114],[51,5,8,25,4,114,2,29,76,55,0]),([w4,w78,w81,w114,w134],[8,16,88,2,7,10,19,5,51,22,378]),([w0,w78,w81,w114,w134],[8,88,29,19,7,43,51,10,125,5,54,22,154]),([w79,w97,0xfefafefafffffefa,w114,w129],[11,5,13,3,16,7,43,8,48,17,0]),([0x000a000a000f000a,w79,w97,w114,w129],[16,5,3,65,11,10,7,17,8,122,43,563]),([w73,w79,w94,w109,w114],[17,1,16,5,22,6,51,152,48,45,28,150,98,572])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_G4x1 : List StP := [([w4,w75,w81,w114,w120],[25,8,2,4,29,19,125,5,50,16,51,76,55,0]),([w75,w114,w121,w126,w129],[8,53,48,7,4,16,29,10,68,28,5,384,0]),([0xeeeee0e0eea0e0a0,w75,w114,w123,w129],[28,5,53,29,65,8,11,12,50,10,52]),([w59,w73,w97,w114],[10,47,27,8,61,7,43,16,565]),([w59,w73,w81,w97,w114],[10,5,43,47,16,45,8,147,149,30,112])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x1_ok : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
noncomputable def stop_G4x2 : List StP := [([w75,w114,w121,w123,w129],[8,53,5,7,4,16,29,10,68,28,371,0]),([w75,w84,w113,w114,w129],[8,25,5,2,28,76,50,10,134,54,52,141,388]),([w12,w75,w114,w123,w129],[8,53,5,28,4,10,29,77,68,52,388]),([0x1111101011501050,w75,w114,w123,w129],[29,5,53,28,12,11,8,10,122,52]),([w59,w77,w81,w114,w135],[10,2,7,8,30,43,108,16]),([w59,w74,w97,w114,w129],[14,17,7,5,3,8,10,42,99,16,46,38,599,600]),([w2,w59,w73,w97,w114],[8,7,5,10,61,43,27,16,51,118,36,600])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x2_ok : K true stop_T stop_t 3 stop_D3 stop_G4x2 = true := rfl
noncomputable def stop_D4 : BTree StP := (BN (BN (BL stop_G4x0) (BL stop_G4x1)) (BL stop_G4x2))
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LN (LL stop_B stop_W stop_I3 stop_G4x0_ok) (LL stop_B stop_W stop_I3 stop_G4x1_ok)) (LL stop_B stop_W stop_I3 stop_G4x2_ok))
noncomputable def stop_G5x0 : List StP := [([w4,w75,w81,w114,w134],[72,25,8,88,29,2,34,12,4,18,5,380,367,379,381,0]),([w73,w79,w81,w99,w107,w114],[8,16,5,23,17,2,20,47,48,19,42,45,63,70,93,98,69,112,64,550]),([w5,w59,w66,w81,w99,w114],[51,5,8,16,47,1,21,24,37,56,19,45,72,120,78,57,22])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w75,w81,w114,w129,w134,0xffffffffffffeeaa],[8,11,2,29,19,7,68,110,100,54,10,103,22,87,55,28,5,374,363,377]),([w75,w81,w114,w129,0xffffffff11550000,w134],[10,12,9,29,3,11,18,2,19,43]),([0x0000ffff0000eeaa,w75,w81,w114,w129,w134],[4,8,9,28,11,25,19,2,29,54,52,117,5,357,403]),([0x1111111111550000,w75,w81,w114,w129,w134],[8,29,3,19,18,25,2,7,12,11,103,22,5]),([w79,w81,w99,w114,w129,w130],[8,11,69,16,23,37,5,7,93,48,17,45,329]),([w18,w73,w79,w81,w99,w114],[7,16,5,8,69,37,23,17,42,10,2,47,48,124,45,93,22,550]),([w73,w79,w81,w94,w99,w114],[1,37,5,6,43,17,7,2,51,48,126,19,45,8,98,71,0]),([0x0a0a0a0a0f0f0a0a,w73,w79,w81,w99,w114],[2,37,5,16,65,43,6,17,10,7,69,51,19,45,8,22])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([w4,w75,w81,w114,w129,w134],[11,8,3,29,2,7,19,68,54,67,161,22,367,379,377]),([w78,w81,w114,w129,w134],[9,3,4,7,19,2,11,16,34,5,409,365,0]),([w75,w78,w81,w114,w129,w134],[8,3,29,19,2,7,10,50,68,134,54,25,67,22,5,367,374,410,377,0]),([w5,w79,w81,w99,w107,w114],[8,16,5,47,17,130,20,37,24,23,115,19,42,45,121,69,64]),([w7,w79,w81,w99,w114,w129],[11,20,2,16,23,3,8,42,17,107,329]),([w5,w18,w79,w81,w99,w114],[8,16,7,69,5,37,47,42,17,23,124,45,51,2,146,121,22])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([w75,w81,w114,0xffffeeee00000000,w121,w134],[8,2,4,29,25,7,19,50,16,10,54,103,22,28,55,5,374,375,376]),([w75,w81,w114,w120,w121,w129],[8,25,2,4,29,7,19,50,16,54,10,46,55,28,5,377,375,0]),([w5,w43,w59,w81,w99,w114],[5,8,1,16,15,47,7,51,19,45,17,24,78,36,72,120,22,37]),([w58,w70,0xfcf0fcf00000fcf0,w95,w114,w129],[10,84,13,5,11,14,65,17,39,56,8,64,7,116,105,615])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w59,w77,w81,w114,w129],[9,30,7,3,32,2,14,34,10,16,409,454,455,0]),([w59,w79,w97,w114,w129],[9,3,7,15,27,13,17,16,14,10,564,562,563,0]),([w59,w71,w73,w81,w114],[10,30,47,8,61,26,2,7,43,16,27,550,566,0]),([w2,w59,w79,w81,w99,0xffffeeeeffff0000],[8,1,7,2,5,36,6,105,16,10,17,42,22,608]),([w2,w58,w70,w95,w125,w129],[10,7,14,11,5,65,64,57,28,84,44,17,165,3,56,8,613,623])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_G5x5 : List StP := [([w75,w81,w113,w114,w121,w129],[8,25,5,4,7,2,50,54,16,29,10,46,55,28,372,373,0]),([w4,w75,w81,w114,w121,w134],[8,2,25,7,19,4,29,5,50,16,72,54,22,88,55,382,380,0]),([w12,w75,w81,w113,w114,w129],[8,25,5,4,2,28,10,29,50,54,77,52,46,117,394,368,0]),([w59,w78,w81,w114,w129,w134],[8,3,16,2,19,7,6,81,101,67,22,5,409,329])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x5_ok : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
noncomputable def stop_G5x6 : List StP := [([w75,w81,w121,w129,w134,w135],[8,2,39,3,9,29,25,50,10,54,16,7,87,106,19,55,367,370]),([w36,w75,w81,w129,w134,w135],[8,18,10,9,3,25,2,29,39,7,87,28,12,162,77,106,19,55]),([w59,w79,w81,w114,w134,w135],[7,2,8,1,6,17,3,19,10,81,36,101,22,16,445,0]),([0xeeeeeeeaeeeaeeea,w114,w122,w128,w129],[10,5,52,4,53,29,2,18,8,506,507,508]),([w58,w70,w95,w114,w125,w129],[10,13,5,44,7,64,11,14,17,57,8,65,84,614,612,613]),([w58,w70,w95,0xfcf0fcf0fffffcf0,w114,w129],[10,64,13,5,3,11,14,65,17,57,56,8])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x6_ok : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
noncomputable def stop_G5x7 : List StP := [([w75,w81,w114,w132,w134],[10,8,28,25,2,12,139,3,34,18,20,11,359,361,362,363]),([w75,w81,w114,w129,w132,w134],[10,12,28,11,3,9,8,2,18,16,19,31]),([w75,w81,w114,w129,0xffffffff0000eeaa,w134],[8,28,11,3,9,2,68,39,100,19,10,54,25,5,392,357,363]),([w59,w70,w95,w114,w129],[10,14,8,3,57,15,5,7,11,13,21,4,9,85,591,563,592])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x7_ok : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
noncomputable def stop_G5x8 : List StP := [([w75,w84,w114,w129,w134],[52,4,25,19,8,2,163,12,76,18,9,3,5,387,386,389,0]),([w75,w114,w123,w129],[10,4,28,8,53,5,12,29,52,221,362,387,394,0]),([w69,w78,w81,w114,w129,w134],[8,3,71,2,7,19,10,6,81,72,91,67,22,133,255]),([w43,w59,w81,w114,w134,w135],[8,2,1,7,6,10,25,17,63,36,137,151,19,22,16]),([w22,w59,w74,w81,w114,w129],[2,17,24,5,30,3,1,7,8,19,91,42,16,78,46,38,602]),([w5,w59,w74,w81,w99,w114],[5,17,47,8,61,2,7,1,6,19,38,24,22,605]),([0x0000fcf00000fcf0,w58,w70,w95,w114,w129],[10,13,5,14,11,65,84,8,64,17,39,56,7,116,105])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x8_ok : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
noncomputable def stop_G5x9 : List StP := [([w2,w75,w81,w121,w129,w134],[8,39,2,19,7,29,3,28,25,49,50,10,54,67,22,5,367,359,370]),([w75,w81,w114,w133,w134,w135],[8,2,12,11,25,19,3,18,139,10,100,22,87,106,28,401,402]),([w0,w2,w75,w81,w114,w134],[8,18,12,19,72,25,88,2,80,39,22,221,374,0]),([0xeeeeeeee0000eeaa,w81,w114,w129,w134],[10,8,28,11,3,9,25,2,34,4,7,5,359,411,362,412]),([w59,w71,w74,w81,w114,w129],[17,2,14,7,5,3,1,8,10,42,19,99,16,46,38,598,601,0]),([w2,w59,w79,w97,w114,w129],[8,7,5,3,17,14,16,27,10,42,36,46,38,563,0]),([w2,w59,w71,w73,w81,w114],[30,8,2,7,5,10,61,43,27,16,51,19,118,36,601,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x9_ok : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
noncomputable def stop_G5x10 : List StP := [([w75,w81,w114,0xffff0000ffffeeaa,w129,w134],[8,4,29,25,2,11,7,72,54,67,22,28,80,55,19,31,374,403,377]),([w2,w59,w77,w81,w114,w129],[30,8,2,7,19,10,3,16,81,108,5,46,80,455,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x10_ok : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BL stop_G5x2)) (BL stop_G5x3)) (BN (BL stop_G5x4) (BL stop_G5x5))) (BN (BN (BL stop_G5x6) (BL stop_G5x7)) (BN (BL stop_G5x8) (BN (BL stop_G5x9) (BL stop_G5x10)))))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LL stop_B stop_W stop_I4 stop_G5x1_ok)) (LL stop_B stop_W stop_I4 stop_G5x2_ok)) (LL stop_B stop_W stop_I4 stop_G5x3_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x4_ok) (LL stop_B stop_W stop_I4 stop_G5x5_ok))) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x6_ok) (LL stop_B stop_W stop_I4 stop_G5x7_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x8_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x9_ok) (LL stop_B stop_W stop_I4 stop_G5x10_ok)))))
noncomputable def stop_G6x0 : List StP := [([w58,w68,w114,0xfffffcfcfff0fcf0,w129],[4,9,28,10,148,12,53,5,52,218,217,219,220]),([w75,w81,w114,w129,w133,w134],[9,3,4,28,11,2,8,12,18,29,19,221,400,398,365,399,0]),([w0,w75,w81,w114,w129,w134],[9,3,12,29,4,2,11,18,19,25,221,404,398,365,405,0]),([w75,w81,w113,w114,w129],[4,9,11,25,5,12,28,29,2,18,55,221,394,362,414,0]),([w59,w66,w81,w114,w129,w134],[21,24,16,32,3,6,11,34,7,1,2,13,4,9,14,5,440,272,453,461,462]),([w79,w81,w99,w107,w114,w129],[8,14,3,15,16,23,27,2,17,7,13,9,69,329,456,551,552,0]),([w18,w79,w81,w99,w114,w129],[7,16,27,14,9,3,23,69,17,15,13,2,329,255,553,554,0]),([w59,w79,w81,w99,w114,w129,w136],[8,1,7,3,16,2,5,14,6,11,22,48,19,300,557])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w43,w59,w81,w114,w129,w134],[24,16,10,32,3,6,11,34,2,7,13,1,4,9,17,14,5,440,458,453,457,0]),([0x0000eeee0000eeee,w59,w79,w81,w99,w114,w129],[8,2,27,17,1,7,5,13,24,3,6,16,4,96,137,22,46,19,298,570]),([w59,w62,w70,w81,w114,w129],[9,3,4,1,15,2,7,14,5,11,57,13,30,32,85,207,490,590,593,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w5,w59,w68,w81,w99,w114],[8,61,2,4,15,1,26,7,47,130,20,16,13,37,27,102,207,576,0]),([w59,w66,w81,w99,w114,w129,w136],[6,8,2,1,7,5,11,14,16,110,113,10,57,22,48,19,45,15,300,581]),([w59,w79,w81,w99,w100,w114,w129],[7,37,5,3,8,2,17,14,6,26,10,42,46,1,329]),([w2,w58,w70,w95,w114,w129],[10,8,12,3,15,5,44,14,11,39,13,218,613,563,622,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w59,w79,w81,w99,w114,w127,w129],[7,5,17,14,8,2,37,6,26,10,71,42,138,46,131,1,16,27,329]),([w41,w59,w81,w114,w129,w134],[9,3,4,7,30,94,32,16,11,34,2,56,207,440,441,421]),([w59,w79,w81,w99,w114,w129,w134],[7,16,20,3,17,14,26,6,37,10,126,156,19,1,5,329,409,456]),([w59,w79,w81,w99,w107,w114,w129],[8,3,15,16,7,2,5,14,6,23,17,1,329,456]),([w79,w81,w99,w114,w129,w136],[9,1,3,6,11,20,2,5,17,16,7,37,26,4,27,64,42,207,556,329,558,300]),([w22,w59,w79,w81,w114,w129],[9,3,7,1,26,2,15,17,16,30,109,14,91,96,27,207,567,329,456,568,569]),([w59,w68,w81,w99,w114,w129,w130],[23,6,7,1,16,11,14,37,5,8,58,57,48,45,242,486,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w26,w59,w68,w81,w114,w129],[9,2,97,4,7,5,1,15,30,66,11,13,109,27,207,206,208]),([w75,w81,w114,w121,w129,w134],[8,25,2,12,34,4,29,18,16,9,5,368,369,359,365,367,221,385,0]),([w41,w59,w81,w99,w114,w129],[9,4,7,85,3,30,16,11,94,47,6,14,207,440,441]),([w1,w59,w79,w81,w114,w129],[9,3,1,2,7,14,6,17,15,27,20,16,37,19,10,13,207,456,487,488,489]),([w5,w59,w79,w81,w99,w114],[8,61,1,7,2,15,26,17,13,102,20,16,37,6,27,51,207,576,575,0]),([w22,w59,w68,w81,w114,w129],[9,2,3,169,7,26,1,15,30,16,21,164,27,207,568,567]),([w20,w59,w68,w81,w114,w129],[9,2,3,4,7,5,1,15,30,66,21,11,74,207,255,594])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w72,w79,w81,w99,w114,w129],[8,1,3,15,16,17,6,14,26,7,2,22,27,255,302,299,301,297,298]),([w58,w70,w81,w114,w134,w135],[12,10,25,8,1,32,34,3,11,18,6,39,14,31,421,187,445,448]),([w59,w79,w81,w114,w129,w134],[9,3,7,1,2,32,6,17,16,34,14,10,13,5,207,452,329,409,453,456,0]),([w22,w59,w79,w81,w99,w114,w129],[8,37,26,17,7,16,5,6,14,1,23,64,42,30,138,102,46,45,329,456]),([w59,w73,w79,w81,w99,w114],[8,1,61,15,7,2,26,17,6,20,16,27,37,10,47,207,574,571,573,550,570,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([0xeeee0000eeaa0000,w75,w81,w114,w129,w134],[12,10,25,2,11,28,34,9,18,3,4,29,16,5,365,360,359,364,366,0]),([w12,w75,w81,w114,w129,w134],[8,19,28,3,4,9,18,12,25,10,29,77,5,359,390,372,221,391,365,393,395,0]),([w36,w75,w81,w114,w129,w134],[7,25,10,18,11,29,34,2,12,49,9,4,28,77,5,365,396,391,364,359,397,0]),([w59,w67,w81,w114,w129,w134],[9,3,6,4,7,32,2,14,11,16,13,34,30,5,409,421,0]),([w59,w71,w79,w81,w114,w129],[9,3,1,15,2,7,26,17,13,16,14,10,30,27,207,456,560,559,561,0]),([w43,w59,w81,w99,w114,w129,w136],[8,2,1,16,6,14,7,5,11,36,110,113,10,22,48,19,45,15,300,581]),([w7,w59,w68,w81,w99,w114,w129],[11,14,8,2,3,23,6,16,20,15,57,107,242,486,0]),([w59,0xcceecceeccffccee,w81,w99,w114,w129],[23,6,8,1,3,15,16,26,7,14,17,94,95,20,111,13,9,37,27,456,242,548])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w58,w69,w81,w114,w129,w134],[12,10,13,9,71,32,34,2,11,3,6,128,14,104,133,5,421,423,425,427,428,0]),([w59,w68,w81,w114,w134,w135],[7,10,13,24,1,32,34,2,11,3,21,6,14,421,304,447,207,0]),([w58,0xccccccc0ccc0ccc0,w114,w122,w128,w129],[10,28,15,5,4,6,22,13,2,52,53,40,136,30,8,509,505,513,511,512,514,510,0]),([0x3333333033303330,w58,w114,w122,w128,w129],[10,5,52,4,53,22,6,29,13,30,73,136,2,99,516,515,510,517,518])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w1,w59,w70,w81,w114,w129],[9,3,4,1,14,2,7,6,23,20,127,85,19,15,13,207,491,490,488]),([w2,w79,w81,w99,w114,w129,w136],[8,1,7,11,2,6,5,3,16,27,39,22,48,19,38,42,557,607]),([w2,w59,w71,w79,w81,w114,w129],[8,1,7,5,2,3,17,14,16,27,10,42,30,19,36,46,38,561,0]),([w2,w22,w59,w79,w81,w114,w129],[8,7,1,5,2,3,17,30,16,27,14,19,91,42,168,78,46,38,569,0]),([w2,w5,w59,w68,w81,w99,w114],[47,8,1,7,2,51,5,61,27,16,19,38,24,36,22,575,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w2,w75,w81,w114,w129,w134],[7,4,3,12,19,11,34,25,2,5,365,221,413,359,414,0]),([w2,w59,w79,w81,w114,w129,w134],[8,1,7,2,19,3,6,17,16,10,81,36,101,67,22,80,5,453,451,0]),([w59,w79,w81,w99,w114,w129,w135],[7,2,17,14,8,27,1,6,3,10,36,22,9,45,16,300,0]),([w20,w59,w70,w81,w114,w129],[9,3,4,7,1,5,2,15,57,30,21,11,109,85,207,255,594]),([w2,w59,w73,w79,w81,w99,w114],[8,1,7,61,2,5,17,6,27,16,42,10,47,48,19,167,22,573,571,0]),([w2,w5,w59,w79,w81,w99,w114],[8,1,7,2,61,5,17,47,27,16,42,6,19,38,51,78,36,22,575,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_G6x10 : List StP := [([w58,w67,w114,w123,w129],[4,157,9,30,10,12,32,13,53,52,221,433,432,434,0]),([w43,w59,w81,w99,w114,w129,w135],[8,2,1,6,10,14,7,27,11,3,17,36,39,22,9,45,16,5,0]),([w59,w74,w79,w81,w99,w114,w129],[7,2,3,5,17,8,1,24,16,27,22,46,19,38,597,302,603,604,571,0]),([w58,w70,w95,w114,w129],[11,3,9,14,12,79,44,4,13,15,5,218,563,613,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
noncomputable def stop_G6x11 : List StP := [([w75,w81,w114,w129,w134,w135],[11,9,3,10,12,2,8,4,25,31,19,221,407,408,359,365,0]),([w59,w70,w81,w114,w129,w134],[9,3,4,7,1,6,2,57,32,34,10,11,14,207,255,460,272]),([w2,w43,w59,w81,w114,w129,w134],[8,1,2,7,19,3,32,6,16,17,63,36,10,39,67,22,80,5,453,451,0]),([w1,w2,w59,w79,w81,w114,w129],[8,1,7,2,5,3,14,17,6,22,19,16,27,10,42,36,46,38,489,488]),([w59,w70,w81,w99,w114,w129,w136],[6,8,2,7,1,5,11,14,57,16,22,48,19,300,557])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BN (BN (BL stop_G6x2) (BL stop_G6x3)) (BL stop_G6x4)) (BN (BL stop_G6x5) (BL stop_G6x6)))) (BN (BN (BL stop_G6x7) (BN (BL stop_G6x8) (BL stop_G6x9))) (BN (BL stop_G6x10) (BL stop_G6x11))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x2_ok) (LL stop_B stop_W stop_I5 stop_G6x3_ok)) (LL stop_B stop_W stop_I5 stop_G6x4_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x5_ok) (LL stop_B stop_W stop_I5 stop_G6x6_ok)))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x7_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x8_ok) (LL stop_B stop_W stop_I5 stop_G6x9_ok))) (LN (LL stop_B stop_W stop_I5 stop_G6x10_ok) (LL stop_B stop_W stop_I5 stop_G6x11_ok))))
noncomputable def stop_G7x0 : List StP := [([w2,w59,w68,w81,w99,w119,w129],[9,2,11,15,26,7,1,36,66,82,23,3,20,33,40,16,27,207,234,185,236,233,235]),([0xaaaaaaaabbbbaaaa,w68,w81,w99,w114,w129],[11,2,40,1,15,16,20,26,7,45,255,187,254,185]),([w75,w81,w114,w129,w134],[10,8,28,4,3,34,25,12,29,2,18,9,5,358,406,364,363,0]),([w58,w67,w81,w113,w114,w129],[4,30,9,32,11,13,25,12,108,55,221,432,431,430,0]),([w59,w68,w81,w99,w114,w129,w136],[6,8,1,3,11,5,2,14,66,7,95,13,20,37,26,62,48,588,586,207,545,234,241,242,0]),([w59,w66,w81,w99,w114,w129],[21,24,37,6,4,1,15,27,7,2,3,13,22,9,19,255,595,185,548,554,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w58,w68,w81,w114,w129,0xffffffff00ff00cc],[11,9,3,18,15,8,12,55,10,4,5,187,195,196,198,199,194]),([w2,w58,w68,w81,w114,w134,w135],[7,10,13,1,18,32,34,25,11,24,3,21,6,14,170,39,421,446,187,449,0]),([0x00000f000f000f00,w58,w68,w114,w122,w129],[23,24,4,14,49,26,40,53,6,12,1,18,22,17,13,313,524,522,520,476,523]),([w16,w58,w68,w81,w99,w114],[38,12,18,5,6,1,14,20,10,13,92,11,17,4,529,531,187,421,530,532])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w58,w70,w81,w99,w114,w129,w135],[11,9,1,3,18,6,23,14,20,12,4,44,33,13,187,300,547,421,332,0]),([w43,w59,w81,w99,w114,w129],[24,23,37,15,2,4,27,6,13,7,3,1,17,22,9,19,255,580,548,458,554,0]),([w2,w20,w58,w70,w81,w114,w129],[10,8,12,1,18,3,5,15,44,21,14,39,187,203,616,569,426,624,332,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w1,w59,w68,w81,w114,w129],[14,1,2,20,7,4,27,15,13,19,17,3,255,304,486,485,0]),([w1,w2,w58,w70,w81,w114,w129],[10,8,1,3,18,12,14,6,11,20,15,5,19,44,39,187,482,332,489,492,493,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w59,w68,w81,w99,w114,w129,w131],[8,2,3,4,15,7,1,59,20,11,23,16,37,74,14,89,6,5,207,235,276]),([w59,w68,w81,w99,w114,w127,w129],[6,7,23,26,15,33,2,24,82,11,14,21,9,132,131,1,16,315,242,255,0]),([w59,w68,w81,w99,w114,w129,w134],[13,3,11,21,59,83,7,24,37,16,14,1,409,421,255,0]),([w1,w2,w58,w68,w81,w114,w135],[23,20,12,14,1,18,4,35,15,31,5,6,3,60,17,36,38,322,481,482,483,229]),([w59,w68,w79,w81,w99,w114,w129],[9,3,2,7,15,1,26,6,22,27,207,255,549,304,554,577,0]),([w59,w68,w81,w99,w107,w114,w129],[24,66,15,27,3,7,6,23,14,95,111,9,13,1,255,242,583,304,584,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w2,w58,w68,w81,w99,w114,w131,w135],[10,7,2,1,24,14,35,15,3,21,74,160,86,31,50,70,39,142,36,6,89,22,143,5,185,227,265]),([w68,w72,w81,w99,w114,w129],[14,2,1,20,7,4,27,15,17,57,3,19,255,304,303,185,0]),([w59,w68,w81,w99,w100,w114,w129],[24,82,23,26,6,7,15,2,3,14,11,9,17,132,255,242,185,596,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w3,w58,w68,w81,w99,w114,w135],[10,8,18,3,5,1,12,35,14,4,41,20,33,26,23,187,232,231,226]),([w59,w68,w81,w114,w129,w134],[11,16,14,1,2,9,21,3,7,66,32,19,13,4,5,459,304,409,207,242,450,241,0]),([w2,w58,w70,w81,w114,w129,w134],[7,10,13,32,34,1,3,11,9,18,21,14,39,421,453,184,239,463,0]),([w59,w79,w81,w99,w114,w129],[16,1,15,14,17,3,8,2,6,26,7,13,20,37,27,9,549,207,555,234,456,554,0]),([0x2222222233332222,w59,w68,w81,w99,w114,w129],[7,20,2,62,3,1,16,15,26,27,207,255,578,554,185,579]),([w18,w59,w68,w81,w99,w114,w129],[7,27,37,13,1,15,23,16,6,95,3,14,9,2,555,255,242,585,330,0]),([w58,w62,w70,w81,w114,w129],[11,3,9,44,18,1,14,12,4,5,30,32,13,187,611,561,332,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w2,w58,w68,w81,w99,w119,w135],[10,8,1,86,36,18,15,26,31,12,21,3,23,24,172,20,33,41,60,227,228,185,225]),([w58,w68,w99,w114,w122,w127,w129],[6,23,12,26,15,58,2,4,13,24,21,49,9,129,1,93,28,75,315,312,311,314]),([w58,w70,w81,w114,w129,w134],[11,3,9,12,79,6,18,13,1,10,4,187,453,463,239,421,0]),([w2,w58,w66,w81,w114,w129,w134],[21,24,32,12,2,34,3,13,11,25,1,39,5,438,272,288,451,464,463,0]),([w58,w68,w114,w123,w129,w134],[4,9,6,21,155,13,32,25,1,5,221,468,467,219,0]),([w58,w68,w114,w122,w128,w129],[6,29,5,18,13,52,10,53,1,4,22,17,15,504,519,421,218,505,476,475,0]),([w58,w68,w99,w114,w122,w128,w129],[21,4,15,40,5,20,14,49,6,53,52,166,13,1,313,312,504,519,476,187,185,521]),([w2,w58,w62,w70,w81,w114,w129],[10,8,1,3,18,12,15,5,44,39,30,32,187,621,332,611,561,622,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w58,w68,w81,w114,0xffffccccff00cc00,w129],[4,58,13,32,11,65,29,1,18,24,12,25,17,221,216,215,187,0]),([w6,w14,w58,w68,w81,w99,w114],[10,14,8,2,35,38,6,15,12,5,123,31,11,21,23,43,4,24,13,26,3,338,314,340,339,316,323]),([w2,w59,w68,w81,w114,w129,w134],[7,10,13,32,34,1,2,3,24,21,5,421,304,459,450,207,383,0]),([w59,w68,w81,w99,w114,w129,w135],[10,6,8,1,13,2,27,3,7,4,21,23,24,20,33,74,9,304,546,207,421,545,234,241,0]),([w2,w59,w79,w81,w99,w114,w129],[8,1,7,15,3,2,6,17,13,26,20,16,27,10,9,33,38,606,549,554,548,365,207,456,234,0]),([w2,w59,w68,w81,w99,w114,w129,w136],[6,8,1,2,7,5,11,14,3,16,36,22,48,19,38,545,587,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w59,w68,w81,w99,w114,w119,w129],[9,11,2,15,26,7,1,13,23,66,82,20,4,27,6,207,234,236,233,241,235,242,0]),([w58,w70,w81,w99,w114,w127,w129],[10,8,14,15,71,12,5,2,4,33,6,21,13,104,9,44,11,1,333,332,331,334,237,186,184]),([w58,w70,w81,w99,w114,w129,w134],[12,10,13,64,9,11,59,3,83,21,79,14,71,1,421,239,453,463]),([w58,w68,w99,w114,w123,w129],[5,14,21,4,53,6,12,13,52,221,468,434,467]),([w1,w58,w70,w81,w114,w129],[11,3,9,14,18,6,1,12,4,22,19,13,44,187,492,489,332]),([w59,w68,w70,w81,w99,w114,w129],[9,3,4,2,15,26,7,1,20,23,82,6,74,207,234,589,241,242,0]),([w20,w58,w70,w81,w114,w129],[10,8,5,3,79,12,1,18,14,30,4,15,96,44,617,569,616,187]),([w58,w70,w81,w99,w100,w114,w129],[10,8,14,15,3,12,128,5,6,11,21,9,104,333,332,185,619,620])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w2,w26,w58,w68,w81,w114,w129],[11,9,2,12,97,5,4,15,13,31,187,203,205,209,204,180,210,0]),([w6,w58,w68,w81,w99,w114,w129,w135],[10,14,8,2,6,3,11,7,23,9,17,39,36,320,201,314]),([w2,w58,w67,w81,w114,w129,w134],[7,4,13,3,32,34,12,11,14,25,2,30,5,221,421,422,429,430,0]),([w2,w41,w58,w81,w99,w114,w129],[7,13,4,56,30,47,3,11,10,94,44,421,438,439,436,442,474,0]),([w2,w20,w58,w68,w81,w114,w129],[11,9,2,12,3,5,15,21,18,35,39,187,203,426,616,569,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w26,w58,w68,w81,w114,w129,w135],[10,1,30,8,4,12,41,13,97,9,21,24,31,86,198,200,202,203,197,201]),([w58,w68,w81,w114,w131,w134,w135],[21,24,12,18,4,25,1,3,32,153,10,6,87,270,187,271,269,272]),([w58,w67,w81,w114,w129,w134,w135],[11,9,6,3,10,14,12,2,8,4,13,30,31,19,221,418,420,201,421,0]),([w41,w58,w81,w99,w114,w129,w135],[10,6,8,30,13,4,3,44,12,73,173,20,56,436,472,419,437,473,421,239])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w41,w58,w81,w114,w129,w134,w135],[10,8,4,12,6,25,3,13,30,73,2,9,44,19,270,419,436,437,421]),([0x00ff00ff00ff00cc,w58,w68,w81,w114,w129,w135],[21,24,1,41,30,11,14,33,8,9,10,60,55,115,198,227,535,534,201,197,281]),([0x3333333333333300,w58,w81,w99,w114,w129,w135],[23,20,6,35,30,11,14,3,9,10,8,2,25,60,144,56,198,227,540,541,201,542,281]),([w59,w70,w81,w99,w114,w129],[11,57,14,1,15,26,3,6,9,2,7,22,127,589,185,207,421,554,490,234,0]),([w2,w59,w68,w79,w81,w99,w114,w129],[8,1,3,5,7,2,15,27,6,22,19,207,234,554,548,241,421,609,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w2,w59,w68,w81,w99,w114,w129,w131],[8,1,2,21,14,3,15,7,24,62,74,89,6,22,32,5,235,207,277]),([w6,w58,w68,w81,w99,w114,w135],[23,20,14,4,12,2,6,41,33,5,15,8,43,13,17,11,322,321,314,201,323]),([w2,w41,w58,w81,w114,w129,w134],[7,4,30,13,73,32,34,3,12,25,20,2,56,421,187,442,439,214,0]),([w1,w2,w59,w68,w81,w114,w129],[20,23,14,7,15,5,2,3,6,11,1,19,27,17,36,255,482,304,486,485,0]),([w16,w58,w68,w81,w99,w114,w135],[10,6,8,1,35,14,18,11,60,43,20,41,21,7,3,23,75,227,529,531,187,229,530,532,421]),([w2,w43,w59,w81,w99,w114,w129],[24,23,7,1,15,33,26,2,11,13,9,16,27,17,6,22,38,255,610,580,548,554,458,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BL stop_G7x2)) (BN (BN (BL stop_G7x3) (BN (BL stop_G7x4) (BL stop_G7x5))) (BL stop_G7x6))) (BN (BN (BL stop_G7x7) (BL stop_G7x8)) (BN (BL stop_G7x9) (BN (BN (BL stop_G7x10) (BL stop_G7x11)) (BN (BL stop_G7x12) (BL stop_G7x13))))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LL stop_B stop_W stop_I6 stop_G7x2_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x3_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LL stop_B stop_W stop_I6 stop_G7x5_ok))) (LL stop_B stop_W stop_I6 stop_G7x6_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x7_ok) (LL stop_B stop_W stop_I6 stop_G7x8_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x9_ok) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x10_ok) (LL stop_B stop_W stop_I6 stop_G7x11_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x12_ok) (LL stop_B stop_W stop_I6 stop_G7x13_ok))))))
noncomputable def stop_G8x0 : List StP := [([w58,w68,w81,0xff33ff33ff00ff00,w114,w129],[21,24,40,15,4,3,1,12,6,18,96,35,213,292,291,194,229]),([w6,w58,w68,w81,w99,w114,w129],[14,49,20,23,6,11,9,3,12,13,17,4,15,239,341,342,194,314,0]),([w58,w68,w81,w99,w113,w114,w129],[13,4,41,15,6,12,17,70,63,22,2,129,49,221,185,466,467,476,0]),([w2,w58,w68,w81,w99,w114,w135],[7,2,4,13,5,6,1,31,24,21,35,23,15,20,26,41,60,50,33,38,185,545,230,322,538,421,229,0]),([w58,w68,w81,0xff00ffffff00ff00,w114,w129],[21,24,40,32,31,6,13,4,12,1,18,67,214,478,632,229])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w26,w58,w68,w81,w114,w129],[21,24,62,1,40,4,31,30,12,9,97,13,192,191,193,194,187,0]),([w2,w58,w68,w81,w99,w114,w119,w129],[11,9,12,2,15,4,26,31,70,22,187,239,185,233,238,243,0]),([w58,w67,w81,w114,w129,w134],[10,8,28,34,58,14,4,25,6,12,3,2,13,30,9,5,416,357,213,194,417,424,0]),([w15,w58,w68,w81,w114,w129,w134],[11,9,13,6,25,19,2,12,4,1,17,63,135,31,221,470,469,214]),([w41,w58,w81,w99,w114,w129],[10,8,28,56,6,13,4,44,30,12,9,3,73,214,435,415,436,293,0]),([w58,w68,w81,w99,w114,0xffff00ffffff0000,w129],[83,14,18,21,12,1,20,4,6,13,198,496,497,229]),([w58,w68,w81,w99,w112,w114,w135],[4,13,12,18,5,6,1,24,43,21,20,41,26,23,35,75,3,185,527,325,528,187,421,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w58,w68,w81,w99,w119,w129,w135],[11,20,23,18,86,9,1,33,6,25,60,5,187,198,223,222,0]),([w58,w68,w81,w99,w114,w119,w129,w135],[11,9,18,23,12,1,35,20,4,25,187,198,222,223,185,229,0]),([w58,w68,w81,w114,w129,w131,w134],[21,1,24,40,158,4,12,18,6,3,62,240,214,268,267,187,0]),([w58,w68,w81,w99,w114,w129,0xffffffff00ff0000],[58,14,21,12,6,4,20,9,3,35,13,198,345,346,194,185,347])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w39,w58,w68,w81,w99,w129,w135],[4,2,86,12,23,20,1,43,36,28,25,5,187,198,260,259,240,185]),([w41,w58,w81,w114,w129,w134],[10,8,28,32,4,25,6,13,12,9,3,2,30,73,56,214,415,435,436,293,0]),([w58,w68,w81,w113,w114,w129,w134],[4,6,9,32,13,25,21,12,1,63,2,5,221,467,466,214,0]),([w15,w58,w68,w81,w99,w114,w129],[31,18,13,20,6,12,83,23,4,1,17,63,221,469,470,194]),([w58,w68,w81,0xff000000ffff0000,w99,w114,w129],[14,11,18,1,20,41,12,111,140,17,15,239,498,499,229]),([w58,w68,w81,w114,0xffffff00ff00ff00,w129],[21,15,24,40,6,4,12,1,18,25,13,214,476,526,229])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_G8x4 : List StP := [([w58,w68,w81,w99,w114,w129,w135,w137],[10,8,1,35,11,18,3,6,22,9,25,62,187,227,198,244,245,240,0]),([w42,w58,w68,w81,w99,w114,w129,w135],[10,8,1,35,3,11,43,14,70,22,25,62,538,187,198,536,537]),([w2,w58,w68,w70,w81,w99,w114,w129],[11,20,12,2,33,15,26,23,35,39,187,239,185,554,190,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
noncomputable def stop_G8x5 : List StP := [([w39,w58,w68,w81,w99,w114,w129,w135],[4,7,2,23,20,35,1,43,13,50,25,187,198,259,260,185,240]),([w58,w68,w81,w99,w114,0xffff3333ffff0000,w129],[18,15,21,171,12,4,6,20,1,32,198,294,295,229]),([w58,0xcccc0000ffff0000,w68,w81,w99,w114,w129],[12,18,35,4,14,6,20,26,17,23,3,15,36,33,185,296,237,305,229,190,194,176,0]),([w58,w68,w81,w99,w114,0xffffcccccccccccc,w129],[21,24,35,18,1,40,11,12,15,4,13,22,19,284,501,502,229,185]),([w2,w58,w68,w81,w99,w114,w129,w135],[10,6,8,1,18,12,13,4,21,3,24,20,9,33,185,230,545,229,187,226,421,320,224,201,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x5_ok : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
noncomputable def stop_G8x6 : List StP := [([w39,w58,w81,w99,w114,w119,w129],[4,20,26,12,11,31,18,1,6,15,187,177,182,183]),([w2,w58,w68,w81,w99,w119,w129],[11,20,2,15,90,1,26,7,28,31,70,6,33,187,239,238,233,240,0]),([w2,w39,w58,w68,w81,w99,w129],[4,7,2,5,3,15,90,23,20,26,58,31,36,33,38,50,187,185,262,263,237]),([w59,w68,w81,w99,w114,w129],[11,16,14,1,15,2,26,8,21,3,6,66,7,23,13,20,37,27,24,9,582,255,330,304,185,0]),([w2,w58,w70,w81,w99,w114,w129],[7,2,4,13,15,26,6,3,20,23,44,17,50,9,33,38,185,554,190,187,332,237,421,0]),([w2,w14,w58,w68,w81,w99,w114],[7,2,4,13,15,26,31,6,35,1,21,23,123,24,20,92,41,11,3,185,587,627,229,628,0]),([w58,w68,0xccccffffcccccccc,w81,w99,w114,w129],[21,24,59,18,4,12,1,31,15,22,286,630,631,186,229])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x6_ok : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
noncomputable def stop_G8x7 : List StP := [([0x0000ffff0000cccc,w58,w68,w81,w99,w114,w129],[14,62,21,1,9,13,12,18,31,4,40,22,32,240,286,285,246,186]),([w42,w58,w68,w81,w99,w114,w129],[11,9,2,59,7,1,4,14,70,22,187,198,537,536]),([w58,w70,w81,w99,w114,w129],[12,18,79,6,5,13,23,20,3,1,26,4,9,71,44,17,554,190,617,187,185,237,0]),([w58,w68,w70,w81,w99,w114,w129],[11,20,18,35,12,1,4,15,6,19,187,239,190,554,194])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x7_ok : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
noncomputable def stop_G8x8 : List StP := [([w58,w68,w81,w99,w114,w129,w137],[23,20,59,58,12,18,4,1,15,6,28,5,187,198,244,245,194,246]),([w3,w58,w68,w81,w99,w114,w129],[11,20,18,14,1,12,4,3,62,56,46,19,187,239,248,247,190,194,0]),([w58,w68,w81,w99,w114,w129,0xffffffff33330000],[11,9,18,6,12,1,4,14,3,22,25,5,187,198,251,252,185]),([0x0000000033330000,w58,w68,w81,w99,w114,w129],[7,2,11,3,15,26,23,20,28,31,6,66,14,58,187,256,253,185,190,194,176,0]),([w58,w68,w81,w99,0xffff0000cccc0000,w114,w129],[6,11,13,159,18,4,15,20,35,1,17,135,19,40,240,284,282,283,256]),([w2,w58,w66,w81,w99,w114,w129],[7,18,14,6,21,11,3,9,28,31,39,36,22,19,38,239,185,548,618,190,224,288,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x8_ok : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
noncomputable def stop_G8x9 : List StP := [([w2,w58,w68,w81,w99,w114,w129,w131],[10,8,2,3,12,1,15,59,4,23,20,33,14,35,89,6,5,187,240,275,278,266,279,0]),([w58,w68,w81,w99,w112,w114,w127,w129],[21,24,4,14,15,58,12,13,1,33,31,75,284,316,314,310,309,280,185,0]),([w2,w58,w68,w81,w99,w114,w127,w129],[21,24,12,26,6,4,15,2,14,33,49,31,13,9,92,239,185,281,328,317,314,335,319,0]),([w2,w58,w68,w81,w99,w114,w129,w134],[13,33,7,4,59,83,12,11,14,41,17,1,221,421,450,239,465,194,0]),([w1,w2,w58,w68,w81,w114,w129],[23,20,14,1,2,12,4,13,3,19,31,17,15,239,484,485,229,0]),([w2,w58,w68,w81,w99,w100,w114,w129],[21,24,12,14,15,3,5,11,6,49,41,39,36,9,38,239,281,185,625,626,201,314,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x9_ok : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
noncomputable def stop_G8x10 : List StP := [([w40,w58,w81,w99,w114,w119,w129],[11,9,140,18,59,12,4,1,44,36,6,22,56,184,177,189,188,186,185,190]),([w26,w58,w68,w81,w114,w119,w129],[11,9,18,5,12,15,90,4,31,30,187,191,193,192,180]),([w14,w58,w68,w81,w99,w114,w127,w129],[21,24,11,14,58,12,35,9,49,33,5,4,13,1,92,286,338,314,337,336,319,185,0]),([w14,w24,w58,w68,w81,w99,w114,w129],[21,24,11,1,13,9,35,12,4,58,14,33,2,286,185,347,353,354,338,261]),([w58,w68,w81,w99,w114,w129,w135,0xffffffffffffff00],[21,24,6,41,11,2,33,14,9,1,60,49,26,198,227,539,327,201,221,281,0]),([w2,w59,w68,w81,w99,w114,w129],[7,2,4,13,15,26,1,21,3,6,24,16,27,22,9,33,38,185,582,421,241,330,234,304,555,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x10_ok : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
noncomputable def stop_G8x11 : List StP := [([w58,w68,w99,w114,w122,w129],[18,12,6,13,29,5,49,10,20,53,1,4,26,17,23,15,503,229,187,313,185,525,287,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x11_ok : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
noncomputable def stop_G8x12 : List StP := [([w58,w68,w81,w114,w119,w129,w134],[10,8,32,40,34,18,12,4,25,1,6,5,187,214,212,211,0]),([w39,w58,w68,w81,w114,w129,w134],[4,7,32,2,11,25,9,1,10,13,5,187,214,258,257]),([w58,w68,w81,w99,w114,w129,w131,w135],[23,20,12,4,18,33,1,35,6,9,62,187,198,274,273,240,0]),([w58,w68,w81,w99,w114,w127,w129,w135],[21,24,4,12,6,41,14,33,13,9,75,198,201,319,318,185,314,229,0]),([w24,w58,w68,w81,w99,w114,w129,w135],[6,23,20,41,11,33,14,9,43,2,17,75,49,5,351,198,201,348,349,350,347,352]),([w58,w68,w81,w114,w129,w134,w135],[10,6,8,18,13,1,4,9,3,25,12,17,63,31,19,443,444,221,187,229,201,261,0]),([w2,w58,w68,w81,w114,w129,w134],[10,6,8,18,1,13,34,12,3,4,9,25,17,32,63,5,450,465,221,187,229,281,213,280,0]),([w58,w68,w81,w99,w114,w129,w134,w135],[11,20,6,12,33,23,14,4,13,17,9,1,26,221,201,443,444,198,421,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x12_ok : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
noncomputable def stop_G8x13 : List StP := [([w1,w58,w68,w81,w114,w129,w135],[23,20,14,1,18,12,4,6,13,3,25,17,9,5,198,480,324,229,0]),([0x00ff00ff00ff0000,w58,w68,w81,w99,w114,w129,w135],[21,24,4,12,6,41,33,13,9,2,60,198,201,544,543,421,347])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x13_ok : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BL stop_G8x2) (BL stop_G8x3))) (BL stop_G8x4)) (BN (BL stop_G8x5) (BL stop_G8x6))) (BN (BN (BN (BL stop_G8x7) (BL stop_G8x8)) (BN (BL stop_G8x9) (BL stop_G8x10))) (BN (BL stop_G8x11) (BN (BL stop_G8x12) (BL stop_G8x13)))))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LL stop_B stop_W stop_I7 stop_G8x1_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) (LL stop_B stop_W stop_I7 stop_G8x3_ok))) (LL stop_B stop_W stop_I7 stop_G8x4_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x5_ok) (LL stop_B stop_W stop_I7 stop_G8x6_ok))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x7_ok) (LL stop_B stop_W stop_I7 stop_G8x8_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x9_ok) (LL stop_B stop_W stop_I7 stop_G8x10_ok))) (LN (LL stop_B stop_W stop_I7 stop_G8x11_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x12_ok) (LL stop_B stop_W stop_I7 stop_G8x13_ok)))))
noncomputable def stop_G9x0 : List StP := [([w58,w68,w81,w99,w114,w129,w131],[21,24,40,18,1,29,15,12,4,35,10,3,14,13,22,9,32,177,265,264,229,240,186,0]),([w40,w58,w68,w81,w99,w114,w129],[11,18,9,1,3,40,59,4,14,6,17,12,63,22,35,177,229,290,289,0]),([w58,w68,w81,w99,w114,w127,w129],[21,15,24,58,31,14,12,4,33,6,13,9,1,177,194,307,308,229,0]),([w24,w58,w68,w81,w99,w114,w129],[4,7,31,15,13,58,21,24,6,33,2,50,9,177,194,343,344,185,229,0]),([w58,w68,w81,w114,w129,w134],[10,6,8,28,34,18,1,13,3,4,21,12,32,24,40,9,25,356,355,214,176,229,0]),([w58,w68,w81,w99,w114,w129,w134],[21,24,40,59,4,14,41,12,9,3,13,177,194,356,355,229,0]),([w1,w58,w68,w81,w114,w129],[23,20,49,15,14,31,6,12,4,13,3,1,18,19,17,9,177,479,471,229,356,0]),([0x00ff00ff00000000,w58,w68,w81,w99,w114,w129],[11,14,3,9,18,1,12,4,59,13,17,22,41,177,229,495,494,356,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_G9x1 : List StP := [([w58,w68,w81,w99,w114,w119,w129],[21,15,24,18,90,26,11,1,20,31,13,12,4,6,9,177,179,178,187,229,0]),([w39,w58,w68,w81,w99,w114,w129],[21,15,24,31,18,1,4,12,40,13,6,14,22,9,19,177,249,250,187,229,185,0]),([w58,w68,w81,w99,w112,w114,w129],[4,13,9,1,28,18,6,15,21,12,24,40,20,49,26,23,3,31,60,229,287,500,284,187,194,176,185,326,0]),([w58,w68,w81,w99,w114,w129,w135],[10,6,8,1,13,18,4,12,35,33,41,21,24,20,9,23,60,5,533,306,198,229,194,326,0]),([w2,w58,w68,w81,w99,w114,w129],[10,6,8,1,18,13,15,12,4,33,26,21,24,20,31,23,9,38,330,326,239,229,185,194,181,306,0]),([w14,w58,w68,w81,w99,w114,w129],[11,14,9,28,18,1,35,40,49,6,21,13,20,41,3,5,12,23,4,24,38,229,477,629,286,187,194,176,306,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x1_ok : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
noncomputable def stop_D9 : BTree StP := (BN (BL stop_G9x0) (BL stop_G9x1))
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_G9x0_ok) (LL stop_B stop_W stop_I8 stop_G9x1_ok))
noncomputable def stop_G10x0 : List StP := [([w58,w68,w81,w99,w114,w129],[10,6,8,1,28,15,13,18,26,4,31,21,12,24,40,20,49,3,23,9,175,174,177,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G10x0_ok : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_G10x0_ok)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (17216962239554126085 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xeeeeefeffff00105
def sample (r : Row) (i : Fin 6) : Bool := bit r (inputWords.getD i.val zero)

theorem sampled (r : Row) : List.ofFn (sample r) = inputWords.map (bit r) := by
  have h : List.ofFn (fun i : Fin 6 => inputWords.getD i.val zero) = inputWords := rfl
  rw [← h, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ r : Row, bit r raw = target (sample r) := by
  unfold target
  decide +kernel

theorem executeGoal (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates inputWords).getD C.output zero = raw := by
  apply bit_ext
  intro r
  have h : bit r ((execute C.gates inputWords).getD C.output zero) =
      (C.wires (List.ofFn (sample r))).getD C.output false := by
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), sampled]
    rfl
  exact h.trans ((correct (sample r)).trans (sampleOK r).symm)

theorem gatePartition (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨0, by decide⟩
    let r1 : Row := ⟨4, by decide⟩
    let r2 : Row := ⟨20, by decide⟩
    let r3 : Row := ⟨52, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have h1 : wiresLe r1 r2 inputWords := wiresLe_of_all (by decide +kernel)
    have h2 : wiresLe r2 r3 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    have b2 : bit r2 raw = true := by decide +kernel
    have b3 : bit r3 raw = false := by decide +kernel
    exact two_drops_implies_two_nots (fun g hg => (legal g hg).1) h0 h1 h2 b0 b1 b2 b3 goal
  have bp := baseOK_ok stop_B
  have normalized : nrm true raw = W stop_T := by decide +kernel
  have represented := get_rep (u := true) (execute C.gates inputWords) C.output
  rw [goal] at represented
  unfold Repr at represented
  rw [normalized] at represented
  obtain ⟨b, S, hb, live, subset⟩ := extract (u := true) C.gates inputWords legal (by simp) bp.prop
    (represented.resolve_right (fun hc => hc bp.prop))
  have plain : inputWords.all plainWord = true := bp.plainR
  rw [nrm_map plain] at subset
  have eq : S = inputWords.toFinset := by
    ext a
    constructor
    · exact fun ha => List.mem_toFinset.mpr (subset a ha)
    · intro ha
      obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
      exact raw_required live inputWords a subset r s diff only
  have steps := list_run (eq ▸ live) inputWords bp.nodup rfl
  obtain ⟨p, bank, run, hit, cost⟩ := contraction (observe_proper bp.prop) steps
    (inputWords.map observe) Reach.start (fun _ hw => Or.inl hw)
  have bound := stop_L p bank run hit
  have part := gatePartition C.gates
  omega

def witness : Circuit := ⟨[⟨.or, [4,5]⟩,⟨.or, [3,5]⟩,⟨.or, [2,7]⟩,⟨.and, [8,6]⟩,⟨.and, [1,7]⟩,⟨.or, [0,10]⟩,⟨.not, [5]⟩,⟨.or, [11,12]⟩,⟨.and, [13,9]⟩,⟨.or, [11,4]⟩,⟨.or, [2,15]⟩,⟨.not, [16]⟩,⟨.or, [14,17]⟩], 18⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_128300__k13

theorem PEqualNP.Outside.V_meta_128300__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216962239554126085 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216962239554126085 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128300__k13.LB.upper, PEqualNP.Outside.V_meta_128300__k13.LB.lower⟩
