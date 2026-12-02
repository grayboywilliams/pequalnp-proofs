import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129898__k13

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

def w0 : Nat := 0x00000000cccccccc
def w1 : Nat := 0x00000000f0f0f0f0
def w2 : Nat := 0x00000000fafafafa
def w3 : Nat := 0x0000cccc0000cccc
def w4 : Nat := 0x0000f0a00000f0a0
def w5 : Nat := 0x0000f0f00000f0f0
def w6 : Nat := 0x0000ffaa0000ffaa
def w7 : Nat := 0x0000ffff00000000
def w8 : Nat := 0x00cc00cc00cc00cc
def w9 : Nat := 0x00f000f000f000f0
def w10 : Nat := 0x00ff00ff00000000
def w11 : Nat := 0x0404040444444444
def w12 : Nat := 0x0a0a0a0a0a0a0a0a
def w13 : Nat := 0x0c0c0c0c0c0c0c0c
def w14 : Nat := 0x0c0c0c0c0ccc0ccc
def w15 : Nat := 0x0c0c0c0ccccccccc
def w16 : Nat := 0x0c4c0c4c0c4c0c4c
def w17 : Nat := 0x0f000f000f000f00
def w18 : Nat := 0x0f0a0f0a0f0a0f0a
def w19 : Nat := 0x0f0f00000f0f0000
def w20 : Nat := 0x0f0f0000cfcf0000
def w21 : Nat := 0x0f0f0f0f00000000
def w22 : Nat := 0x2222222222222222
def w23 : Nat := 0x3070307030703070
def w24 : Nat := 0x3a7a3a7a3a7a3a7a
def w25 : Nat := 0x4040404040404040
def w26 : Nat := 0x4444444404040404
def w27 : Nat := 0x4444444444004400
def w28 : Nat := 0x4444444444440000
def w29 : Nat := 0x4444444444444444
def w30 : Nat := 0x4c4c4c4c0c0c0c0c
def w31 : Nat := 0x5050505050005000
def w32 : Nat := 0x5050505050500000
def w33 : Nat := 0x5050505050505050
def w34 : Nat := 0x5500550055005500
def w35 : Nat := 0x5555555500000000
def w36 : Nat := 0x5555555555005500
def w37 : Nat := 0x5555555555550000
def w38 : Nat := 0x8c8c8c8c8c8c8c8c
def w39 : Nat := 0xa0a0a0a0a0a0a0a0
def w40 : Nat := 0xa0a0a0a0f0f0f0f0
def w41 : Nat := 0xa2a2a2a2a2a2a2a2
def w42 : Nat := 0xaa00aa00aa00aa00
def w43 : Nat := 0xaaaa0000aaaa0000
def w44 : Nat := 0xaaaaaaaaaaaaaaaa
def w45 : Nat := 0xaaaaaaaafafafafa
def w46 : Nat := 0xaaaafafaaaaafafa
def w47 : Nat := 0xaeaeaeaeaeaeaeae
def w48 : Nat := 0xb0b0b0b0b0b0b0b0
def w49 : Nat := 0xc080c080c080c080
def w50 : Nat := 0xc0c0c0c0c000c000
def w51 : Nat := 0xc0c0c0c0c0c00000
def w52 : Nat := 0xc0c0c0c0c0c0c0c0
def w53 : Nat := 0xc4c4c4c4c4c4c4c4
def w54 : Nat := 0xcc88cc88cc88cc88
def w55 : Nat := 0xcc8ccc8ccc8ccc8c
def w56 : Nat := 0xcccc0000cccccccc
def w57 : Nat := 0xcccccccc00000000
def w58 : Nat := 0xcccccccc0c0c0c0c
def w59 : Nat := 0xcccccccccc00cc00
def w60 : Nat := 0xcccccccccccc0000
def w61 : Nat := 0xcccccccccccccccc
def w62 : Nat := 0xcfcccfcccfcccfcc
def w63 : Nat := 0xeaeaeaeaeaeaaaaa
def w64 : Nat := 0xeaeaeaeaeaeaeaea
def w65 : Nat := 0xeeeeeeeeeeeeeeee
def w66 : Nat := 0xf000f000f000f000
def w67 : Nat := 0xf0a0f0a0f0a0f0a0
def w68 : Nat := 0xf0f0f0f000000000
def w69 : Nat := 0xf0f0f0f030303030
def w70 : Nat := 0xf0f0f0f0f000f000
def w71 : Nat := 0xf0f0f0f0f0f00000
def w72 : Nat := 0xf0f0f0f0f0f0f0f0
def w73 : Nat := 0xf0ff0000f0ff0000
def w74 : Nat := 0xf300f300f300f300
def w75 : Nat := 0xf3a2f3a2f3a2f3a2
def w76 : Nat := 0xf3b30000f3b30000
def w77 : Nat := 0xf3f30000f3f30000
def w78 : Nat := 0xf3f3f3f300000000
def w79 : Nat := 0xfaaafaaafaaafaaa
def w80 : Nat := 0xfafafafaaaaaaaaa
def w81 : Nat := 0xfafafafababababa
def w82 : Nat := 0xfafafafafaaafaaa
def w83 : Nat := 0xfafafafafafaaaaa
def w84 : Nat := 0xfafafafafafafafa
def w85 : Nat := 0xfcfcfcfcfcfcfcfc
def w86 : Nat := 0xff000000ff000000
def w87 : Nat := 0xff00ff00ff00ff00
def w88 : Nat := 0xff0cff0cff0cff0c
def w89 : Nat := 0xff0fff0fff00ff00
def w90 : Nat := 0xffaaf0a0ffaaf0a0
def w91 : Nat := 0xffaaffaaffaaffaa
def w92 : Nat := 0xfff0fff0fff0fff0
def w93 : Nat := 0xffff0000ffff0000
def w94 : Nat := 0xffff0c0cffff0c0c
def w95 : Nat := 0xffff0c4cffff0c4c
def w96 : Nat := 0xffff4c4cffff0c0c
def w97 : Nat := 0xffffaaaaffffaaaa
def w98 : Nat := 0xffffccccffff0000
def w99 : Nat := 0xfffff0a0fffff0a0
def w100 : Nat := 0xfffff0f0ffff0000
def w101 : Nat := 0xfffff0f0ffff3030
def w102 : Nat := 0xfffff0f0fffff0f0
def w103 : Nat := 0xffffff00ffffff00
def w104 : Nat := 0xffffffff00000000
def w105 : Nat := 0xffffffff0c0c0c0c
def w106 : Nat := 0xffffffffaaaaaaaa
def w107 : Nat := 0xfffffffff0f0f0f0
def w108 : Nat := 0xffffffffff00ff00
def w109 : Nat := 0xffffffffffff0000
def s0_T : Nat := 0x8e8e8e8e8e8e8e8e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,6,s0_C.map (mkCut true s0_Z),(RN (RN (RN (RL (1,0)) (RL (7,5))) (RL (2,0))) (RN (RN (RL (1,5)) (RL (7,6))) (RL (2,6)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D2 : BTree StP := BL []
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := levelEmpty
noncomputable def s0_G3x0 : List StP := [([w44,w61,w72],[1,6,3,5,4,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G3x0_ok : K true s0_T s0_t 2 s0_D2 s0_G3x0 = true := rfl
noncomputable def s0_D3 : BTree StP := (BL s0_G3x0)
theorem s0_I3 : LevelNT true s0_T 3 s0_D3 := (LL s0_B s0_W s0_I2 s0_G3x0_ok)
theorem s0_L : LowN true s0_R s0_T 4 := lowSearchT s0_B s0_I3 0 rfl
def s1_T : Nat := 0x088a088a088a088a
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0x000000000000aaaa,4,[2,3,1]) := phaseSlice (w := 1) (flip := true) s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 5 := lowProjected (k := 4) s1_B s1_slice (by decide)
def s2_T : Nat := 0x6666666666666666
def s2_R : List Nat := [0,1]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_Y : ∀ q ∈ s2_Z, SliceN true s2_R s2_T q := by
  intro q h; cases h
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,4,s2_C.map (mkCut true s2_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s2_D1 : BTree StP := BL []
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := levelEmpty
noncomputable def s2_G2x0 : List StP := [([w44,w61],[1,4,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_G2x0_ok : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
noncomputable def s2_D2 : BTree StP := (BL s2_G2x0)
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_G2x0_ok)
theorem s2_L : LowN true s2_R s2_T 3 := lowSearchT s2_B s2_I2 0 rfl
def s3_T : Nat := 0x6e6e6e6e6e6e6e6e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_slice : SliceN true s3_R s3_T (0x00000000000000f0,3,[0,1]) := mkSlice (w := 4) s3_B s2_B s2_L rfl
theorem s3_L : LowN true s3_R s3_T 4 := lowProjected (k := 3) s3_B s3_slice (by decide)
def s4_T : Nat := 0x28fc28fc28fc28fc
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,2,10)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_slice : SliceN true s4_R s4_T (0x000000000000aaaa,4,[1,2,3]) := mkSlice (w := 1) s4_B s3_B s3_L rfl
theorem s4_L : LowN true s4_R s4_T 5 := lowProjected (k := 4) s4_B s4_slice (by decide)
def s5_T : Nat := 0x2e2e2e2e2e2e2e2e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_Y : ∀ q ∈ s5_Z, SliceN true s5_R s5_T q := by
  intro q h; cases h
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,6,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0 : List StP := [([w44,w61,w72],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_G2x0_ok : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
noncomputable def s5_D2 : BTree StP := (BL s5_G2x0)
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_G2x0_ok)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearchT s5_B s5_I2 0 rfl
def s6_T : Nat := 0x08a808a808a808a8
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_slice : SliceN true s6_R s6_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s6_B s5_B s5_L rfl
theorem s6_L : LowN true s6_R s6_T 4 := lowProjected (k := 3) s6_B s6_slice (by decide)
def s7_T : Nat := 0x88fa88fa88fa88fa
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_Y : ∀ q ∈ s7_Z, SliceN true s7_R s7_T q := by
  intro q h; cases h
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,11,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (1,0)) (RL (4,14))) (RL (3,9))) (RN (RN (RL (1,9)) (RL (11,14))) (RL (4,2)))) (RN (RN (RN (RL (1,2)) (RL (6,0))) (RL (4,0))) (RN (RL (3,0)) (RL (4,12))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0 : List StP := [([w44,w61,w72,w87],[1,6,8,3,2,4,11,7,10,5,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G3x0_ok : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
noncomputable def s7_D3 : BTree StP := (BL s7_G3x0)
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_G3x0_ok)
theorem s7_L : LowN true s7_R s7_T 4 := lowSearchT s7_B s7_I3 0 rfl
def s8_T : Nat := 0x1a1a1a1a1a1a1a1a
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s8_B s2_B s2_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0x2828282828282828
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s9_B s2_B s2_L rfl
theorem s9_L : LowN true s9_R s9_T 4 := lowProjected (k := 3) s9_B s9_slice (by decide)
def s10_T : Nat := 0x0288af8c0288af8c
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,2,18)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x0000000033333333,5,[3,0,2,4]),(0x000000000f0f0f0f,5,[0,1,3,4]),(0x00000000f0f0f0f0,4,[0,1,3,4]),(0x00000000cccccccc,4,[4,3,2,0]),(0x0000000033003300,4,[2,4,0]),(0x00000000aaaa0000,4,[1,2,3]),(0x000000000a0a0a0a,4,[1,3,4]),(0x000000000f0f0000,4,[0,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_Y : ∀ q ∈ s10_Z, SliceN true s10_R s10_T q := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s10_B s1_B s1_L rfl,mkSlice (w := 0) s10_B s4_B s4_L rfl,mkSlice (w := 4) s10_B s6_B s6_L rfl,phaseSlice (w := 2) (flip := true) s7_B s7_L rfl,phaseSlice (w := 8) (flip := true) s0_B s0_L rfl,mkSlice (w := 17) s10_B s8_B s8_L rfl,mkSlice (w := 1) s10_B s3_B s3_L rfl,mkSlice (w := 16) s10_B s9_B s9_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RN (RL (2,[])) (RL (6,[])))) (RN (RN (RL (1,[])) (RL (5,[]))) (RN (RL (3,[])) (RL (7,[])))))
def s10_t : Tabs := (8,19,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RN (RL (2,18)) (RL (15,31))) (RL (25,24))) (RN (RL (13,5)) (RL (19,27)))) (RN (RN (RN (RL (2,6)) (RL (25,17))) (RL (8,24))) (RN (RL (8,0)) (RL (8,12))))) (RN (RN (RN (RN (RL (2,0)) (RL (23,31))) (RL (25,27))) (RN (RL (25,29)) (RL (7,5)))) (RN (RN (RL (7,6)) (RL (19,18))) (RN (RL (13,29)) (RL (13,12)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s10_D5 : BTree StP := BL []
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := levelEmpty
noncomputable def s10_G6x0 : List StP := [([w22,w44,w61,w72,w87,w93],[3,1,6,8,7,5,2,4,12,24,25,23,21,22]),([w42,w44,w61,w72,w87,w93],[2,3,6,1,8,10,25,24,26]),([w44,w61,w72,w85,w87,w93],[1,4,5,9,11,13,7,8,26,24,27]),([0x3333000033330000,w44,w61,w72,w87,w93],[3,7,6,4,9,19,1,5,17,25,24,23,22,21]),([w17,w44,w61,w72,w87,w93],[2,1,10,11,4,9,5,18,15,26,22,27,23,20]),([w44,w61,w72,w86,w87,w93],[2,3,6,4,9,10,25,24,27])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G6x0_ok : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := rfl
noncomputable def s10_D6 : BTree StP := (BL s10_G6x0)
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LL s10_B s10_W s10_I5 s10_G6x0_ok)
noncomputable def s10_G7x0 : List StP := [([w44,w61,w72,w87,w93],[2,16,12,3,6,7,1,8,13,14,10,5,25,24,26,27,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G7x0_ok : K true s10_T s10_t 6 s10_D6 s10_G7x0 = true := rfl
noncomputable def s10_D7 : BTree StP := (BL s10_G7x0)
theorem s10_I7 : LevelNT true s10_T 7 s10_D7 := (LL s10_B s10_W s10_I6 s10_G7x0_ok)
theorem s10_L : LowN true s10_R s10_T 8 := lowSearchT s10_B s10_I7 0 rfl
def s11_T : Nat := 0x0aea0aea0aea0aea
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_slice : SliceN true s11_R s11_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s11_B s5_B s5_L rfl
theorem s11_L : LowN true s11_R s11_T 4 := lowProjected (k := 3) s11_B s11_slice (by decide)
def s12_T : Nat := 0x2c2c2c2c2c2c2c2c
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_slice : SliceN true s12_R s12_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s12_B s2_B s2_L rfl
theorem s12_L : LowN true s12_R s12_T 4 := lowProjected (k := 3) s12_B s12_slice (by decide)
def s13_T : Nat := 0x1af01af01af01af0
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x000000000000cccc,4,[0,2,3]),(0x0000000000002222,3,[2,3]),(0x000000000000ff00,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_Y : ∀ q ∈ s13_Z, SliceN true s13_R s13_T q := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s13_B s12_B s12_L rfl,mkSlice (w := 1) s13_B s2_B s2_L rfl,mkSlice (w := 8) s13_B s8_B s8_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s13_t : Tabs := (3,7,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RL (6,2)) (RL (9,10))) (RN (RL (9,1)) (RL (12,14)))) (RN (RN (RL (6,14)) (RL (12,13))) (RL (9,8)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s13_D4 : BTree StP := BL []
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := levelEmpty
noncomputable def s13_G5x0 : List StP := [([w44,w61,w72,w87],[2,1,4,7,5,6,3,9,10,8])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x0_ok : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
noncomputable def s13_D5 : BTree StP := (BL s13_G5x0)
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_G5x0_ok)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearchT s13_B s13_I5 0 rfl
def s14_T : Nat := 0x02cc02cc02cc02cc
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_slice : SliceN true s14_R s14_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s14_B s12_B s12_L rfl
theorem s14_L : LowN true s14_R s14_T 5 := lowProjected (k := 4) s14_B s14_slice (by decide)
def s15_T : Nat := 0x6a6a6a6a6a6a6a6a
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0x00000000000000cc,3,[0,2]) := mkSlice (w := 2) s15_B s2_B s2_L rfl
theorem s15_L : LowN true s15_R s15_T 4 := lowProjected (k := 3) s15_B s15_slice (by decide)
def s16_T : Nat := 0x1e1e1e1e1e1e1e1e
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_slice : SliceN true s16_R s16_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s16_B s2_B s2_L rfl
theorem s16_L : LowN true s16_R s16_T 4 := lowProjected (k := 3) s16_B s16_slice (by decide)
def s17_T : Nat := 0x1aea1aea1aea1aea
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x0000000000003333,4,[0,2,3]),(0x0000000000005555,4,[2,1,3]),(0x000000000000f0f0,4,[0,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_Y : ∀ q ∈ s17_Z, SliceN true s17_R s17_T q := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s17_B s15_B s15_L rfl,mkSlice (w := 0) s17_B s9_B s9_L rfl,mkSlice (w := 4) s17_B s16_B s16_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s17_t : Tabs := (3,8,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RL (1,0)) (RL (6,14))) (RN (RL (6,2)) (RL (9,13)))) (RN (RN (RL (1,2)) (RL (9,8))) (RN (RL (6,4)) (RL (12,14))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s17_D4 : BTree StP := BL []
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := levelEmpty
noncomputable def s17_G5x0 : List StP := [([w44,w61,w72,w87],[1,5,3,7,6,4,2,8,11,9,10])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G5x0_ok : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := rfl
noncomputable def s17_D5 : BTree StP := (BL s17_G5x0)
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_G5x0_ok)
theorem s17_L : LowN true s17_R s17_T 6 := lowSearchT s17_B s17_I5 0 rfl
def s18_T : Nat := 0x0256cccc0256cccc
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,16,20),(3,18,26),(4,1,17)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x0000000000aa00aa,4,[1,2,4]),(0x0000000055555555,4,[1,2,4,3]),(0x000000000f0f0f0f,6,[0,3,1,4]),(0x00000000ff00ff00,5,[0,1,2,4]),(0x0000000000ff00ff,6,[1,2,4,0]),(0x0000000033330000,4,[0,3,2]),(0x0000000050505050,3,[1,4,3]),(0x000000000f0f0000,4,[0,3,1]),(0x00000000aa00aa00,4,[1,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_Y : ∀ q ∈ s18_Z, SliceN true s18_R s18_T q := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s18_B s8_B s8_L rfl,mkSlice (w := 0) s18_B s11_B s11_L rfl,mkSlice (w := 0) s18_B s13_B s13_L rfl,mkSlice (w := 8) s18_B s14_B s14_L rfl,mkSlice (w := 0) s18_B s17_B s17_L rfl,mkSlice (w := 16) s18_B s8_B s8_L rfl,mkSlice (w := 4) s18_B s5_B s5_L rfl,mkSlice (w := 16) s18_B s8_B s8_L rfl,mkSlice (w := 9) s18_B s8_B s8_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (7,[(1,0,1)]))) (RN (RL (5,[(1,0,1)])) (RL (8,[(1,0,1)])))) (RN (RN (RL (4,[])) (RL (4,[(0,2,3)]))) (RL (2,[(0,0,3),(1,0,1)])))) (RN (RN (RN (RL (2,[(2,0,2)])) (RL (2,[(1,0,1),(0,4,3)]))) (RN (RL (2,[])) (RL (7,[])))) (RN (RN (RL (2,[(2,0,2),(1,0,1)])) (RL (0,[(1,0,1)]))) (RL (4,[(1,0,1)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (4,[(3,1,2)]))) (RN (RL (4,[(3,0,3)])) (RL (2,[(3,1,2)])))) (RN (RN (RL (5,[])) (RL (2,[(0,0,3),(1,4,1)]))) (RL (4,[(3,2,3)])))) (RN (RN (RN (RL (3,[])) (RL (2,[(0,0,3)]))) (RN (RL (2,[(1,0,1)])) (RL (2,[(3,1,3)])))) (RN (RN (RL (4,[(0,0,3)])) (RL (5,[(3,1,2)]))) (RL (6,[]))))))
def s18_t : Tabs := (28,35,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RN (RN (RL (20,16)) (RL (18,16))) (RL (3,1))) (RN (RL (20,4)) (RL (3,8)))) (RN (RN (RL (17,21)) (RL (10,30))) (RN (RL (25,29)) (RL (10,0))))) (RN (RN (RN (RN (RL (10,26)) (RL (25,1))) (RL (3,23))) (RN (RL (18,19)) (RL (6,23)))) (RN (RN (RL (2,4)) (RL (25,24))) (RN (RL (17,24)) (RL (10,19)))))) (RN (RN (RN (RN (RN (RL (2,0)) (RL (20,0))) (RL (3,5))) (RN (RL (3,19)) (RL (3,26)))) (RN (RN (RL (18,26)) (RL (20,21))) (RN (RL (6,4)) (RL (10,8))))) (RN (RN (RN (RL (17,19)) (RL (7,23))) (RN (RL (17,1)) (RL (6,30)))) (RN (RN (RL (17,16)) (RL (2,19))) (RN (RL (20,28)) (RL (10,27))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s18_D4 : BTree StP := BL []
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := levelEmpty
noncomputable def s18_G5x0 : List StP := [([w22,w61,w72,w91,w93],[1,5,10,9,2,11,12,17,8,7,25,44,42,37,43]),([w43,w61,w72,w91,w93],[2,1,5,4,9,26,8,10,7,44,48,37,49]),([w44,w61,w85,w91,w93],[12,18,1,5,7,9,8,3,2,44,51,50]),([w19,w44,w61,w91,w93],[2,4,1,21,5,19,34,10,8,52,44,53]),([w44,w61,w72,0xffaa0000ffaa0000,w93],[2,1,5,4,9,7,44,54,36]),([w43,w61,w72,0xffaaff00ffaaff00,w93],[2,1,5,4,9,3,8,31,7,44,57,56,37]),([0x00fc00fc00fc00fc,w44,w61,w85,w93],[11,8,3,12,6,5,10,29,59,60,58,61])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x0_ok : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
noncomputable def s18_D5 : BTree StP := (BL s18_G5x0)
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LL s18_B s18_W s18_I4 s18_G5x0_ok)
noncomputable def s18_G6x0 : List StP := [([w22,w44,w61,w72,w87,w93],[6,1,13,10,11,2,12,3,17,7,20,41,37,38,45,39,0]),([w44,w61,w72,w91,w93],[2,1,9,3,4,8,7,6,36,47,44,0]),([w43,w61,w72,w87,w93],[11,6,14,4,13,1,15,24,9,3,41,55,56,36,0]),([w43,w44,w61,w72,w87,w93],[30,1,6,13,4,3,7,9,41,36,55,56,39,37,0]),([0x5555000055550000,w61,w72,w87,w93],[33,6,14,8,32,22,16,27,23,3,36,41]),([w44,w61,w85,w87,w93],[11,6,3,12,23,13,1,18,2,41,50,51,46,0]),([w19,w44,w61,w87,w93],[2,22,16,21,4,19,1,5,6,10,15,62,53,41,0]),([0x00ff000000ff0000,w44,w61,w72,w93],[6,11,14,28,5,35,1,4,10,41,63,39,36])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x0_ok : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := rfl
noncomputable def s18_D6 : BTree StP := (BL s18_G6x0)
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (LL s18_B s18_W s18_I5 s18_G6x0_ok)
noncomputable def s18_G7x0 : List StP := [([w44,w61,w72,w87,w93],[2,8,1,6,3,12,4,16,11,5,15,7,20,40,46,41,36,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G7x0_ok : K true s18_T s18_t 6 s18_D6 s18_G7x0 = true := rfl
noncomputable def s18_D7 : BTree StP := (BL s18_G7x0)
theorem s18_I7 : LevelNT true s18_T 7 s18_D7 := (LL s18_B s18_W s18_I6 s18_G7x0_ok)
theorem s18_L : LowN true s18_R s18_T 8 := lowSearchT s18_B s18_I7 0 rfl
def s19_T : Nat := 0x0256025602560256
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0x00000000000000ff,4,[1,2,0]) := mkSlice (w := 0) s19_B s16_B s16_L rfl
theorem s19_L : LowN true s19_R s19_T 5 := lowProjected (k := 4) s19_B s19_slice (by decide)
def s20_T : Nat := 0x1afa1afa1afa1afa
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_slice : SliceN true s20_R s20_T (0x0000000000003333,4,[0,2,3]) := mkSlice (w := 0) s20_B s3_B s3_L rfl
theorem s20_L : LowN true s20_R s20_T 5 := lowProjected (k := 4) s20_B s20_slice (by decide)
def s21_T : Nat := 0x0288028802880288
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s21_B s9_B s9_L rfl
theorem s21_L : LowN true s21_R s21_T 5 := lowProjected (k := 4) s21_B s21_slice (by decide)
def s22_T : Nat := 0x8282828282828282
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_slice : SliceN true s22_R s22_T (0x00000000000000aa,3,[1,2]) := phaseSlice (w := 1) (flip := true) s2_B s2_L rfl
theorem s22_L : LowN true s22_R s22_T 4 := lowProjected (k := 3) s22_B s22_slice (by decide)
def s23_T : Nat := 0x6aee6aee6aee6aee
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x000000000000cccc,4,[3,0,2]),(0x000000000000f0f0,4,[0,1,3]),(0x000000000000ff00,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_Y : ∀ q ∈ s23_Z, SliceN true s23_R s23_T q := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 2) (flip := true) s22_B s22_L rfl,mkSlice (w := 4) s23_B s3_B s3_L rfl,mkSlice (w := 8) s23_B s15_B s15_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s23_t : Tabs := (3,7,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RL (1,0)) (RL (11,15))) (RN (RL (2,10)) (RL (14,10)))) (RN (RN (RL (2,0)) (RL (13,15))) (RL (7,15)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s23_D4 : BTree StP := BL []
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := levelEmpty
noncomputable def s23_G5x0 : List StP := [([w44,w61,w72,w87],[1,2,3,6,7,5,4,8,9,10])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_G5x0_ok : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := rfl
noncomputable def s23_D5 : BTree StP := (BL s23_G5x0)
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LL s23_B s23_W s23_I4 s23_G5x0_ok)
theorem s23_L : LowN true s23_R s23_T 6 := lowSearchT s23_B s23_I5 0 rfl
def s24_T : Nat := 0x8382838283828382
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0x00000000000000aa,3,[1,2]),(0x000000000000ff00,4,[1,2,0]),(0x00000000000000ff,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_Y : ∀ q ∈ s24_Z, SliceN true s24_R s24_T q := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s2_B s2_L rfl,phaseSlice (w := 8) (flip := true) s3_B s3_L rfl,mkSlice (w := 0) s24_B s22_B s22_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s24_t : Tabs := (3,18,s24_C.map (mkCut true s24_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (7,4))) (RL (8,2))) (RN (RL (1,3)) (RL (7,13)))) (RN (RN (RL (7,3)) (RL (8,4))) (RN (RL (1,5)) (RL (8,12))))) (RN (RN (RN (RN (RL (8,0)) (RL (15,14))) (RL (7,11))) (RN (RL (7,5)) (RL (8,10)))) (RN (RN (RL (7,14)) (RL (8,14))) (RN (RL (7,6)) (RL (7,2)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s24_D2 : BTree StP := BL []
theorem s24_I2 : LevelNT true s24_T 2 s24_D2 := levelEmpty
noncomputable def s24_G3x0 : List StP := [([w44,w52,w85,w87],[1,2,8,3,4,12,10,9,5]),([w41,w61,w72,w87],[1,2,7,6,14,16,4,11]),([0x8a8a8a8a8a8a8a8a,w61,w72,w87],[1,2,5,3,15,17,4,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G3x0_ok : K true s24_T s24_t 2 s24_D2 s24_G3x0 = true := rfl
noncomputable def s24_D3 : BTree StP := (BL s24_G3x0)
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := (LL s24_B s24_W s24_I2 s24_G3x0_ok)
noncomputable def s24_G4x0 : List StP := [([w44,w52,w61,w72,w87],[1,2,8,7,5,4,6,3,9,11,20,21,0]),([w44,w61,w72,w85,w87],[1,2,8,6,3,4,5,13,7,10,20,21,0]),([w13,w44,w61,w72,w87],[1,2,8,6,7,5,3,4,12,13,11,19,20,0]),([0x3030303030303030,w44,w61,w72,w87],[1,2,8,5,3,6,7,4,12,9,10,19,20,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G4x0_ok : K true s24_T s24_t 3 s24_D3 s24_G4x0 = true := rfl
noncomputable def s24_D4 : BTree StP := (BL s24_G4x0)
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := (LL s24_B s24_W s24_I3 s24_G4x0_ok)
noncomputable def s24_G5x0 : List StP := [([w44,w61,w72,w87],[14,15,1,18,3,2,6,19,20,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G5x0_ok : K true s24_T s24_t 4 s24_D4 s24_G5x0 = true := rfl
noncomputable def s24_D5 : BTree StP := (BL s24_G5x0)
theorem s24_I5 : LevelNT true s24_T 5 s24_D5 := (LL s24_B s24_W s24_I4 s24_G5x0_ok)
theorem s24_L : LowN true s24_R s24_T 6 := lowSearchT s24_B s24_I5 0 rfl
def s25_T : Nat := 0x2cec2cec2cec2cec
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0x000000000000aaaa,4,[1,2,3]) := mkSlice (w := 1) s25_B s3_B s3_L rfl
theorem s25_L : LowN true s25_R s25_T 5 := lowProjected (k := 4) s25_B s25_slice (by decide)
def s26_T : Nat := 0x1af0faf21af0faf2
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,1,17)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0x0000000033333333,6,[2,0,3,4]),(0x00000000aaaaaaaa,6,[4,2,3,1]),(0x00000000ff00ff00,5,[0,1,2,4]),(0x00000000ffff0000,6,[0,1,2,3]),(0x00000000cccccccc,5,[0,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_Y : ∀ q ∈ s26_Z, SliceN true s26_R s26_T q := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s26_B s23_B s23_L rfl,phaseSlice (w := 1) (flip := true) s24_B s24_L rfl,mkSlice (w := 8) s26_B s20_B s20_L rfl,mkSlice (w := 16) s26_B s13_B s13_L rfl,mkSlice (w := 2) s26_B s25_B s25_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RN (RL (2,[])) (RL (0,[(3,0,2),(1,4,3)])))) (RN (RN (RL (1,[(0,1,2)])) (RL (3,[(3,2,3)]))) (RL (1,[(3,1,2)])))) (RN (RN (RN (RL (1,[])) (RL (3,[(3,2,3),(1,4,1)]))) (RN (RL (3,[(0,2,3)])) (RL (3,[])))) (RN (RN (RL (0,[(0,0,2)])) (RL (0,[(3,0,2),(3,4,3)]))) (RL (0,[(3,0,2)])))))
def s26_t : Tabs := (14,26,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (12,8))) (RN (RL (4,2)) (RL (9,0)))) (RN (RN (RL (14,30)) (RL (20,16))) (RL (7,3)))) (RN (RN (RN (RL (1,17)) (RL (9,3))) (RL (28,29))) (RN (RN (RL (21,29)) (RL (4,8))) (RL (11,10))))) (RN (RN (RN (RN (RL (1,3)) (RL (20,30))) (RN (RL (6,3)) (RL (14,8)))) (RN (RN (RL (11,3)) (RL (25,17))) (RL (9,8)))) (RN (RN (RN (RL (4,0)) (RL (11,8))) (RL (28,30))) (RN (RN (RL (22,30)) (RL (6,8))) (RL (12,0)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s26_D3 : BTree StP := BL []
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := levelEmpty
noncomputable def s26_G4x0 : List StP := [([w44,w62,w72,w73,w87],[1,4,2,5,3,14,19,10,9,18,24])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G4x0_ok : K true s26_T s26_t 3 s26_D3 s26_G4x0 = true := rfl
noncomputable def s26_D4 : BTree StP := (BL s26_G4x0)
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := (LL s26_B s26_W s26_I3 s26_G4x0_ok)
noncomputable def s26_G5x0 : List StP := [([w17,w44,w61,w66,w72,w93],[1,2,3,5,22,6,7,4,8,25,23,20,10,9,16,27]),([w17,w44,w62,w72,w87,w93],[1,3,5,14,4,2,8,26,19,10,9,18,16,34,36,0]),([w44,w61,w72,w73,w87],[1,12,2,4,5,3,8,11,6,13,15,7,21,17]),([w17,w44,w61,w72,w73,w87],[1,2,5,3,14,4,8,17,6,20,10,9,18,16,38,39,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G5x0_ok : K true s26_T s26_t 4 s26_D4 s26_G5x0 = true := rfl
noncomputable def s26_D5 : BTree StP := (BL s26_G5x0)
theorem s26_I5 : LevelNT true s26_T 5 s26_D5 := (LL s26_B s26_W s26_I4 s26_G5x0_ok)
noncomputable def s26_G6x0 : List StP := [([w44,w61,w66,w72,w87,w93],[1,12,2,5,3,11,4,6,13,22,15,21,7,31,29,30,32,0]),([w17,w44,w61,w72,w87,w93],[1,2,3,12,5,15,4,8,13,11,7,6,37,31,34,33,35,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G6x0_ok : K true s26_T s26_t 5 s26_D5 s26_G6x0 = true := rfl
noncomputable def s26_D6 : BTree StP := (BL s26_G6x0)
theorem s26_I6 : LevelNT true s26_T 6 s26_D6 := (LL s26_B s26_W s26_I5 s26_G6x0_ok)
noncomputable def s26_G7x0 : List StP := [([w44,w61,w72,w87,w93],[1,2,4,6,12,7,11,5,3,17,40,28,27,31,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G7x0_ok : K true s26_T s26_t 6 s26_D6 s26_G7x0 = true := rfl
noncomputable def s26_D7 : BTree StP := (BL s26_G7x0)
theorem s26_I7 : LevelNT true s26_T 7 s26_D7 := (LL s26_B s26_W s26_I6 s26_G7x0_ok)
theorem s26_L : LowN true s26_R s26_T 8 := lowSearchT s26_B s26_I7 0 rfl
def s27_T : Nat := 0x808e808e808e808e
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0x000000000000aaaa,3,[3,2,1]),(0x000000000000cccc,3,[3,2,0]),(0x00000000000000ff,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_Y : ∀ q ∈ s27_Z, SliceN true s27_R s27_T q := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s5_B s5_L rfl,phaseSlice (w := 2) (flip := true) s5_B s5_L rfl,mkSlice (w := 0) s27_B s0_B s0_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s27_t : Tabs := (3,23,s27_C.map (mkCut true s27_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (7,9))) (RL (1,4))) (RN (RN (RL (1,5)) (RL (15,11))) (RL (1,11)))) (RN (RN (RN (RL (7,5)) (RL (15,9))) (RL (2,4))) (RN (RN (RL (2,10)) (RL (15,14))) (RL (3,11))))) (RN (RN (RN (RN (RL (2,0)) (RL (7,10))) (RL (7,11))) (RN (RN (RL (1,9)) (RL (15,13))) (RL (2,8)))) (RN (RN (RN (RL (2,6)) (RL (15,10))) (RL (1,8))) (RN (RL (7,6)) (RL (7,4)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s27_D1 : BTree StP := BL []
theorem s27_I1 : LevelNT true s27_T 1 s27_D1 := levelEmpty
noncomputable def s27_G2x0 : List StP := [([w44,w53,w92],[1,3,2,9,4]),([w41,w61,w92],[1,3,2,9,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G2x0_ok : K true s27_T s27_t 1 s27_D1 s27_G2x0 = true := rfl
noncomputable def s27_D2 : BTree StP := (BL s27_G2x0)
theorem s27_I2 : LevelNT true s27_T 2 s27_D2 := (LL s27_B s27_W s27_I1 s27_G2x0_ok)
noncomputable def s27_G3x0 : List StP := [([w44,w61,w72,0xffa0ffa0ffa0ffa0],[1,3,2,4,10,12,7]),([w39,w44,w61,w92],[2,3,1,8,5,9,4]),([w44,w53,w72,w87],[1,3,4,7,2,6,9,0]),([w12,w44,w61,w92],[2,4,6,3,1,17,0]),([w44,w61,w72,0xffc0ffc0ffc0ffc0],[1,8,5,10,2,14,6]),([w44,w52,w61,w92],[1,8,5,3,4,11,13]),([w41,w61,w72,w87],[1,3,4,7,2,6,9,0]),([w13,w44,w61,w92],[1,5,7,18,2,3,16,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G3x0_ok : K true s27_T s27_t 2 s27_D2 s27_G3x0 = true := rfl
noncomputable def s27_D3 : BTree StP := (BL s27_G3x0)
theorem s27_I3 : LevelNT true s27_T 3 s27_D3 := (LL s27_B s27_W s27_I2 s27_G3x0_ok)
noncomputable def s27_G4x0 : List StP := [([0x8888888888888888,w44,w61,w72,w87],[5,6,21,15,1,8,3,2,4,7,24]),([w39,w44,w61,w72,w87],[2,6,3,7,4,8,5,9,1,26,0]),([w12,w44,w61,w72,w87],[2,7,6,3,4,1,5,8,20,25,0]),([w44,w52,w61,w72,w87],[1,7,8,6,5,3,4,11,2,26,0]),([w13,w44,w61,w72,w87],[1,6,7,8,5,2,4,3,19,24,0]),([w44,w61,w72,w92],[1,8,2,3,10,7,6,5,26,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G4x0_ok : K true s27_T s27_t 3 s27_D3 s27_G4x0 = true := rfl
noncomputable def s27_D4 : BTree StP := (BL s27_G4x0)
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := (LL s27_B s27_W s27_I3 s27_G4x0_ok)
noncomputable def s27_G5x0 : List StP := [([w44,w61,w72,w87],[1,23,2,22,4,7,5,6,10,26,24,25,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x0_ok : K true s27_T s27_t 4 s27_D4 s27_G5x0 = true := rfl
noncomputable def s27_D5 : BTree StP := (BL s27_G5x0)
theorem s27_I5 : LevelNT true s27_T 5 s27_D5 := (LL s27_B s27_W s27_I4 s27_G5x0_ok)
theorem s27_L : LowN true s27_R s27_T 6 := lowSearchT s27_B s27_I5 0 rfl
def s28_T : Nat := 0x8880bab28880bab2
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,1,17)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_slice : SliceN true s28_R s28_T (0x0000000000ff00ff,6,[0,2,1,4]) := mkSlice (w := 0) s28_B s27_B s27_L rfl
theorem s28_L : LowN true s28_R s28_T 7 := lowProjected (k := 6) s28_B s28_slice (by decide)
def s29_T : Nat := 0x88a288a288a288a2
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,1,9)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s29_B s22_B s22_L rfl
theorem s29_L : LowN true s29_R s29_T 5 := lowProjected (k := 4) s29_B s29_slice (by decide)
def s30_T : Nat := 0x808a808a808a808a
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_slice : SliceN true s30_R s30_T (0x000000000000aaaa,3,[3,2,1]) := phaseSlice (w := 1) (flip := true) s5_B s5_L rfl
theorem s30_L : LowN true s30_R s30_T 4 := lowProjected (k := 3) s30_B s30_slice (by decide)
def s31_T : Nat := 0x1aeaffee1aeaffee
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,18,22),(3,0,8),(4,2,18)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0x0000000033333333,6,[0,3,2,4]),(0x00000000ffff0000,6,[0,1,2,3]),(0x0000000050505050,4,[1,3,4]),(0x00000000ff00ff00,5,[4,2,1,0]),(0x00000000cccccccc,4,[4,3,2,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_Y : ∀ q ∈ s31_Z, SliceN true s31_R s31_T q := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s31_B s23_B s23_L rfl,mkSlice (w := 16) s31_B s17_B s17_L rfl,mkSlice (w := 4) s31_B s3_B s3_L rfl,phaseSlice (w := 8) (flip := true) s29_B s29_L rfl,phaseSlice (w := 2) (flip := true) s30_B s30_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[]))) (RL (4,[]))) (RN (RN (RL (2,[])) (RL (1,[(0,2,3)]))) (RL (0,[(3,0,1)])))) (RN (RN (RN (RL (1,[(1,0,1)])) (RL (0,[(0,1,2)]))) (RL (3,[]))) (RN (RL (3,[(1,2,3)])) (RL (1,[(3,0,3)])))))
def s31_t : Tabs := (11,20,s31_C.map (mkCut true s31_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (6,0))) (RL (22,18))) (RN (RL (8,0)) (RL (25,26)))) (RN (RN (RN (RL (2,18)) (RL (23,31))) (RL (8,24))) (RN (RL (17,18)) (RL (1,4))))) (RN (RN (RN (RN (RL (2,0)) (RL (19,18))) (RL (25,29))) (RN (RL (13,29)) (RL (28,24)))) (RN (RN (RN (RL (28,30)) (RL (28,29))) (RL (25,24))) (RN (RL (21,29)) (RL (5,4)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s31_D4 : BTree StP := BL []
theorem s31_I4 : LevelNT true s31_T 4 s31_D4 := levelEmpty
noncomputable def s31_G5x0 : List StP := [([w44,0xee00ee00ee00ee00,w65,w72,w87,w93],[10,6,3,9,7,13,2,1,4,8,17,5,11,24])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_G5x0_ok : K true s31_T s31_t 4 s31_D4 s31_G5x0 = true := rfl
noncomputable def s31_D5 : BTree StP := (BL s31_G5x0)
theorem s31_I5 : LevelNT true s31_T 5 s31_D5 := (LL s31_B s31_W s31_I4 s31_G5x0_ok)
noncomputable def s31_G6x0 : List StP := [([w44,w65,w72,w87,w93],[5,8,3,2,9,10,6,4,1,7,13,14,11,23,22,24,21,25,0]),([w34,w44,w61,w72,w87,w93],[2,3,4,11,9,14,1,8,18,19,12,15,23,28,27,26]),([w44,w61,w66,w72,w87,w93],[2,3,6,4,1,20,5,7,10,23,30,31,26])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_G6x0_ok : K true s31_T s31_t 5 s31_D5 s31_G6x0 = true := rfl
noncomputable def s31_D6 : BTree StP := (BL s31_G6x0)
theorem s31_I6 : LevelNT true s31_T 6 s31_D6 := (LL s31_B s31_W s31_I5 s31_G6x0_ok)
noncomputable def s31_G7x0 : List StP := [([w44,w61,w72,w87,w93],[1,2,5,9,10,8,3,6,4,16,12,7,29,21,23,26,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_G7x0_ok : K true s31_T s31_t 6 s31_D6 s31_G7x0 = true := rfl
noncomputable def s31_D7 : BTree StP := (BL s31_G7x0)
theorem s31_I7 : LevelNT true s31_T 7 s31_D7 := (LL s31_B s31_W s31_I6 s31_G7x0_ok)
theorem s31_L : LowN true s31_R s31_T 8 := lowSearchT s31_B s31_I7 0 rfl
def s32_T : Nat := 0x02ccfecc02ccfecc
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,1,9),(4,10,26)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := [(0x00000000aaaaaaaa,5,[1,2,3,4]),(0x000000000f0f0f0f,5,[0,1,3,4]),(0x0000000033003300,3,[0,2,4]),(0x0000000050505050,3,[1,3,4]),(0x00000000ffff0000,5,[0,1,2,3]),(0x000000000f000f00,3,[0,1,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_Y : ∀ q ∈ s32_Z, SliceN true s32_R s32_T q := by
  unfold s32_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s32_B s20_B s20_L rfl,mkSlice (w := 0) s32_B s25_B s25_L rfl,mkSlice (w := 8) s32_B s5_B s5_L rfl,mkSlice (w := 4) s32_B s5_B s5_L rfl,mkSlice (w := 16) s32_B s14_B s14_L rfl,mkSlice (w := 8) s32_B s5_B s5_L rfl,by simp⟩
def s32_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[(0,2,3)]))) (RL (1,[(0,0,2)]))) (RN (RL (2,[])) (RL (4,[])))) (RN (RN (RL (1,[(2,0,1)])) (RL (3,[]))) (RN (RL (1,[])) (RL (5,[])))))
def s32_t : Tabs := (9,26,s32_C.map (mkCut true s32_Z),(RN (RN (RN (RN (RN (RL (2,0)) (RL (2,26))) (RN (RL (12,4)) (RL (18,20)))) (RN (RN (RL (25,29)) (RL (10,8))) (RL (18,16)))) (RN (RN (RN (RL (9,8)) (RL (3,5))) (RL (6,4))) (RN (RN (RL (10,26)) (RL (13,1))) (RL (2,1))))) (RN (RN (RN (RN (RL (12,8)) (RL (3,1))) (RN (RL (18,26)) (RL (18,30)))) (RN (RN (RL (9,1)) (RL (12,0))) (RL (25,27)))) (RN (RN (RN (RL (25,24)) (RL (9,0))) (RL (12,28))) (RN (RN (RL (11,27)) (RL (13,29))) (RL (2,4)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_W : TabsP true s32_R s32_T s32_t := ⟨cutsGoodT s32_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s32_D4 : BTree StP := BL []
theorem s32_I4 : LevelNT true s32_T 4 s32_D4 := levelEmpty
noncomputable def s32_G5x0 : List StP := [([w22,w61,w72,w87,w93],[7,9,24,3,10,2,5,1,6,4,11,15,13,29,28,27]),([w42,w61,w72,w87,w93],[7,1,3,2,5,14,9,10,8,4,11,12,20,29,31,27]),([w44,w61,w85,w87,w93],[6,3,19,2,5,10,8,4,1,25,32,29]),([w17,w44,w61,w87,w93],[1,12,8,3,22,2,5,18,26,23,4,13,6,34,29]),([w44,w61,w72,w86,w87],[7,1,3,2,5,9,6,14,8,4,11,12,17,29,35,33])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_G5x0_ok : K true s32_T s32_t 4 s32_D4 s32_G5x0 = true := rfl
noncomputable def s32_D5 : BTree StP := (BL s32_G5x0)
theorem s32_I5 : LevelNT true s32_T 5 s32_D5 := (LL s32_B s32_W s32_I4 s32_G5x0_ok)
noncomputable def s32_G6x0 : List StP := [([w44,w61,w72,w87,w93],[1,2,9,7,10,21,16,27,33,30,29,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_G6x0_ok : K true s32_T s32_t 5 s32_D5 s32_G6x0 = true := rfl
noncomputable def s32_D6 : BTree StP := (BL s32_G6x0)
theorem s32_I6 : LevelNT true s32_T 6 s32_D6 := (LL s32_B s32_W s32_I5 s32_G6x0_ok)
theorem s32_L : LowN true s32_R s32_T 7 := lowSearchT s32_B s32_I6 0 rfl
def s33_T : Nat := 0x0aeaeaee0aeaeaee
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,2,18)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_slice : SliceN true s33_R s33_T (0x00000000cccccccc,6,[3,4,2,0]) := phaseSlice (w := 2) (flip := true) s27_B s27_L rfl
theorem s33_L : LowN true s33_R s33_T 7 := lowProjected (k := 6) s33_B s33_slice (by decide)
def s34_T : Nat := 0x8888b3a28888b3a2
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8),(4,1,17)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_slice : SliceN true s34_R s34_T (0x000000000f0f0f0f,6,[0,1,4,3]) := mkSlice (w := 0) s34_B s24_B s24_L rfl
theorem s34_L : LowN true s34_R s34_T 7 := lowProjected (k := 6) s34_B s34_slice (by decide)
def s35_T : Nat := 0x1efe1efe1efe1efe
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_slice : SliceN true s35_R s35_T (0x0000000000003333,4,[0,2,3]) := mkSlice (w := 0) s35_B s3_B s3_L rfl
theorem s35_L : LowN true s35_R s35_T 5 := lowProjected (k := 4) s35_B s35_slice (by decide)
def s36_T : Nat := 0x0256fefe0256fefe
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,3,19)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s36_slice : SliceN true s36_R s36_T (0x0000000000ff00ff,5,[1,2,0,4]) := mkSlice (w := 0) s36_B s35_B s35_L rfl
theorem s36_L : LowN true s36_R s36_T 6 := lowProjected (k := 5) s36_B s36_slice (by decide)
def s37_T : Nat := 0x03aa03aa03aa03aa
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s37_slice : SliceN true s37_R s37_T (0x0000000000000f0f,3,[0,3,1]) := mkSlice (w := 0) s37_B s5_B s5_L rfl
theorem s37_L : LowN true s37_R s37_T 4 := lowProjected (k := 3) s37_B s37_slice (by decide)
def s38_T : Nat := 0xa8eea8eea8eea8ee
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s38_slice : SliceN true s38_R s38_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s38_B s0_B s0_L rfl
theorem s38_L : LowN true s38_R s38_T 5 := lowProjected (k := 4) s38_B s38_slice (by decide)
def s39_T : Nat := 0x02fe02fe02fe02fe
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s39_slice : SliceN true s39_R s39_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s39_B s5_B s5_L rfl
theorem s39_L : LowN true s39_R s39_T 4 := lowProjected (k := 3) s39_B s39_slice (by decide)
def stop_T : Nat := 0x3a7a3b7b3a2afbaa
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,10,14),(3,0,8),(4,7,23),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x5555555555555555,8,[2,5,4,3,1]),(0xcccccccccccccccc,8,[5,0,3,4,2]),(0xc0c0c0c0c0c0c0c0,5,[5,0,3,4]),(0x5050505050505050,5,[5,4,3,1]),(0x4444444444444444,5,[2,5,4,3]),(0x00ff00ff00ff00ff,8,[5,4,0,2,1]),(0xff00ff00ff00ff00,7,[1,2,4,5,0]),(0x4040404040404040,4,[5,4,3]),(0x0000ffff0000ffff,8,[0,3,2,5,1]),(0xffff0000ffff0000,7,[5,0,3,2,1]),(0x00000000ffffffff,7,[0,3,2,1,4]),(0xffffffff00000000,7,[1,2,3,4,0]),(0x000000ff000000ff,6,[0,5,2,1]),(0x00ff00ff00000000,6,[1,0,2,4]),(0x0000ffff00000000,5,[1,2,3,0]),(0xf0f0f0f0f0f0f0f0,6,[5,0,3,4,1]),(0x0000f0f00000f0f0,5,[0,3,5,1]),(0x00f000f000f000f0,5,[5,4,0,1]),(0x00c000c000c000c0,4,[5,4,0]),(0x0000444400004444,4,[2,3,5]),(0x00000000ff00ff00,6,[1,4,2,0]),(0x00000000ffff0000,4,[0,3,2,1]),(0xffff000000000000,5,[0,3,2,1]),(0x0000cccc00000000,4,[0,3,2]),(0x0000505000005050,4,[3,5,1]),(0x00000000cccccccc,4,[0,3,2,4]),(0x0000000055555555,5,[3,2,1,4]),(0x5555555500000000,4,[1,3,4,2]),(0xcccc000000000000,4,[0,3,2]),(0xcc00cc00cc00cc00,4,[0,4,5,2]),(0x5500550055005500,5,[1,4,5,2]),(0xcccc0000cccc0000,5,[5,0,3,2]),(0x5555000055550000,4,[2,5,3,1]),(0xf0f00000f0f00000,4,[5,0,3,1]),(0x0000c0c00000c0c0,4,[0,3,5]),(0x000000f0000000f0,4,[0,5,1]),(0x0000cccc0000cccc,6,[0,3,2,5]),(0x00cc00cc00cc00cc,6,[5,4,0,2]),(0x5050000050500000,3,[5,3,1]),(0x0000ff000000ff00,4,[1,5,2,0]),(0x0000cc000000cc00,3,[0,2,5]),(0x00000000cc00cc00,3,[0,2,4]),(0x00ff000000ff0000,5,[5,0,2,1]),(0x00cc000000cc0000,4,[5,0,2]),(0x0000000055005500,4,[1,4,2]),(0x00ff000000000000,4,[0,2,1]),(0x000000cc00000000,3,[0,2]),(0x000000ff00000000,4,[1,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s10_B s10_L rfl,mkSlice (w := 2) stop_B s18_B s18_L rfl,mkSlice (w := 6) stop_B s19_B s19_L rfl,mkSlice (w := 4) stop_B s20_B s20_L rfl,mkSlice (w := 2) stop_B s21_B s21_L rfl,mkSlice (w := 0) stop_B s26_B s26_L rfl,phaseSlice (w := 8) (flip := true) s28_B s28_L rfl,mkSlice (w := 6) stop_B s8_B s8_L rfl,mkSlice (w := 0) stop_B s31_B s31_L rfl,mkSlice (w := 16) stop_B s32_B s32_L rfl,mkSlice (w := 0) stop_B s33_B s33_L rfl,phaseSlice (w := 32) (flip := true) s34_B s34_L rfl,mkSlice (w := 0) stop_B s23_B s23_L rfl,phaseSlice (w := 32) (flip := true) s24_B s24_L rfl,phaseSlice (w := 32) (flip := true) s29_B s29_L rfl,mkSlice (w := 4) stop_B s36_B s36_L rfl,mkSlice (w := 4) stop_B s35_B s35_L rfl,mkSlice (w := 4) stop_B s20_B s20_L rfl,mkSlice (w := 6) stop_B s8_B s8_L rfl,mkSlice (w := 2) stop_B s9_B s9_L rfl,phaseSlice (w := 8) (flip := true) s27_B s27_L rfl,mkSlice (w := 16) stop_B s11_B s11_L rfl,mkSlice (w := 48) stop_B s20_B s20_L rfl,mkSlice (w := 34) stop_B s8_B s8_L rfl,mkSlice (w := 4) stop_B s3_B s3_L rfl,mkSlice (w := 2) stop_B s11_B s11_L rfl,mkSlice (w := 0) stop_B s1_B s1_L rfl,phaseSlice (w := 32) (flip := true) s7_B s7_L rfl,mkSlice (w := 50) stop_B s8_B s8_L rfl,mkSlice (w := 10) stop_B s37_B s37_L rfl,phaseSlice (w := 8) (flip := true) s38_B s38_L rfl,mkSlice (w := 18) stop_B s14_B s14_L rfl,mkSlice (w := 16) stop_B s6_B s6_L rfl,mkSlice (w := 20) stop_B s39_B s39_L rfl,mkSlice (w := 6) stop_B s16_B s16_L rfl,mkSlice (w := 4) stop_B s3_B s3_L rfl,mkSlice (w := 2) stop_B s17_B s17_L rfl,mkSlice (w := 2) stop_B s13_B s13_L rfl,mkSlice (w := 20) stop_B s5_B s5_L rfl,phaseSlice (w := 8) (flip := true) s30_B s30_L rfl,mkSlice (w := 10) stop_B s5_B s5_L rfl,mkSlice (w := 10) stop_B s5_B s5_L rfl,mkSlice (w := 16) stop_B s25_B s25_L rfl,mkSlice (w := 18) stop_B s12_B s12_L rfl,phaseSlice (w := 8) (flip := true) s0_B s0_L rfl,mkSlice (w := 48) stop_B s3_B s3_L rfl,mkSlice (w := 34) stop_B s2_B s2_L rfl,phaseSlice (w := 32) (flip := true) s22_B s22_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (10,[(0,0,3)]))) (RL (20,[(2,0,2)]))) (RN (RL (0,[(0,3,4),(3,5,0)])) (RL (5,[(1,1,2)])))) (RN (RN (RL (9,[(3,2,3)])) (RL (0,[(3,2,3),(3,5,0)]))) (RN (RL (3,[(1,0,1)])) (RL (8,[(0,2,4),(1,1,3)]))))) (RN (RN (RN (RL (6,[(2,0,4)])) (RL (1,[(1,1,2),(0,5,4),(1,1,6)]))) (RN (RL (2,[(1,0,3)])) (RL (8,[(3,0,3)])))) (RN (RN (RL (11,[(1,2,3)])) (RL (11,[(1,1,3)]))) (RN (RL (5,[(0,0,4),(1,5,1)])) (RL (8,[(3,2,4),(3,5,3),(1,5,3)])))))) (RN (RN (RN (RN (RN (RL (14,[])) (RL (8,[(1,1,3),(2,5,2)]))) (RL (0,[(3,0,4),(0,3,4)]))) (RN (RL (11,[(1,1,4),(1,2,4)])) (RL (8,[(0,2,3),(1,0,3)])))) (RN (RN (RL (6,[(0,1,3)])) (RL (11,[(2,0,1)]))) (RN (RL (14,[(0,0,1)])) (RL (8,[(3,2,4),(3,5,1),(3,5,3)]))))) (RN (RN (RN (RL (0,[(0,1,4)])) (RL (0,[(1,0,2)]))) (RN (RL (0,[(2,1,2)])) (RL (6,[(1,2,3),(0,5,0)])))) (RN (RN (RL (8,[(3,1,3)])) (RL (1,[(3,1,2),(0,0,4)]))) (RN (RL (8,[(1,0,1)])) (RL (8,[(3,3,4),(1,5,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (5,[(1,0,3),(0,5,4)]))) (RL (0,[(3,0,4),(1,5,1)]))) (RN (RL (20,[(2,0,2),(1,2,3)])) (RL (8,[(1,0,3)])))) (RN (RN (RL (1,[(0,0,4)])) (RL (8,[(0,2,4),(0,5,0)]))) (RN (RL (0,[(3,2,4),(0,0,4)])) (RL (8,[(3,2,4),(1,5,1)]))))) (RN (RN (RN (RL (11,[(2,0,4)])) (RL (0,[(0,0,3),(3,5,4),(1,6,2)]))) (RN (RL (13,[(1,1,2)])) (RL (6,[(2,0,3),(3,5,1)])))) (RN (RN (RL (8,[(3,0,4),(3,5,3)])) (RL (13,[(0,0,2)]))) (RN (RL (8,[(0,3,4)])) (RL (10,[(3,2,3),(3,5,4)])))))) (RN (RN (RN (RN (RN (RL (0,[(0,0,4)])) (RL (9,[(2,3,4)]))) (RL (36,[(1,0,1)]))) (RN (RL (5,[(3,1,2)])) (RL (8,[(3,2,4),(1,5,3)])))) (RN (RN (RL (28,[])) (RL (5,[(0,2,3),(3,5,4),(1,6,1)]))) (RN (RL (11,[(2,0,2)])) (RL (9,[(3,3,4),(3,5,0)]))))) (RN (RN (RN (RL (8,[(2,0,2),(3,5,4)])) (RL (8,[(1,0,1),(1,2,3)]))) (RN (RL (3,[(0,2,3)])) (RL (8,[(0,2,4),(0,2,3),(3,6,4)])))) (RN (RN (RL (16,[(0,2,3)])) (RL (8,[(3,0,1),(1,2,4)]))) (RN (RL (5,[(3,1,4),(0,3,4)])) (RL (0,[(3,1,4),(3,5,0),(3,6,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (1,[(0,0,4),(1,0,3)]))) (RL (9,[(1,1,2),(0,5,4)]))) (RN (RL (20,[(0,0,2),(1,2,3)])) (RL (0,[(3,0,2)])))) (RN (RN (RL (5,[(3,1,3)])) (RL (33,[(1,1,2)]))) (RN (RL (5,[(3,2,3),(0,3,4)])) (RL (1,[(1,0,3),(0,5,4)]))))) (RN (RN (RN (RL (5,[(3,2,4),(1,5,1)])) (RL (1,[(1,1,2),(0,5,4),(2,6,3)]))) (RN (RL (11,[(1,1,4)])) (RL (1,[(2,0,1),(1,0,3),(0,6,4)])))) (RN (RN (RL (8,[(1,1,3)])) (RL (10,[(3,0,1)]))) (RN (RL (0,[(1,1,3),(3,5,0)])) (RL (8,[(1,1,3),(2,5,0)])))))) (RN (RN (RN (RN (RN (RL (8,[(3,0,4),(1,5,2)])) (RL (8,[(0,0,2),(3,5,3)]))) (RL (1,[(1,1,2),(2,5,4)]))) (RN (RL (6,[(3,1,4)])) (RL (5,[(1,0,2),(2,5,3)])))) (RN (RN (RL (1,[(0,0,4),(1,5,3)])) (RL (5,[(3,1,4),(0,2,4)]))) (RN (RL (0,[(3,3,4)])) (RL (1,[(0,0,4),(3,3,4)]))))) (RN (RN (RN (RL (22,[])) (RL (0,[(2,0,2)]))) (RN (RL (6,[(2,1,4)])) (RL (10,[(0,2,4)])))) (RN (RN (RL (6,[(1,2,3)])) (RL (46,[]))) (RN (RL (1,[(1,1,2),(0,5,4)])) (RL (5,[(3,0,4),(1,5,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (10,[(0,1,2)]))) (RL (6,[(2,0,1),(1,5,3)]))) (RN (RL (1,[(1,1,2),(1,1,4),(2,5,4)])) (RL (11,[(1,0,3)])))) (RN (RN (RL (0,[(3,1,4),(0,5,0)])) (RL (10,[(3,2,3),(1,5,4)]))) (RN (RL (5,[(2,2,4),(3,5,3)])) (RL (11,[(2,0,1),(1,5,2)]))))) (RN (RN (RN (RL (0,[(0,1,4),(1,5,2)])) (RL (6,[(0,1,2)]))) (RN (RL (0,[(1,1,2),(0,5,0)])) (RL (1,[(3,0,4)])))) (RN (RN (RL (0,[(1,1,3),(0,5,4)])) (RL (44,[]))) (RN (RL (5,[(0,3,4)])) (RL (1,[(1,0,4)])))))) (RN (RN (RN (RN (RN (RL (18,[])) (RL (0,[(2,1,2),(3,5,0)]))) (RL (20,[(3,0,2),(1,4,3)]))) (RN (RL (8,[(3,2,4)])) (RL (8,[(2,2,3),(1,5,0)])))) (RN (RN (RL (13,[(2,0,1)])) (RL (5,[(3,1,2),(0,5,3)]))) (RN (RL (6,[(2,0,2)])) (RL (8,[(1,3,4)]))))) (RN (RN (RN (RL (5,[(0,0,3),(2,2,3),(3,6,4)])) (RL (23,[(1,0,1)]))) (RN (RL (9,[(3,1,3)])) (RL (45,[(0,1,2)])))) (RN (RN (RL (6,[(3,2,3)])) (RL (0,[(3,0,1),(1,5,3)]))) (RN (RL (1,[(1,1,2),(1,0,3),(0,6,4)])) (RL (6,[(1,0,4)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (1,[(0,0,4),(1,5,1)]))) (RL (0,[(3,0,4),(1,5,2)]))) (RN (RL (34,[(1,0,1)])) (RL (10,[(1,0,4)])))) (RN (RN (RL (11,[(2,1,2)])) (RL (20,[(0,0,1)]))) (RN (RL (6,[(2,1,3),(1,5,4)])) (RL (8,[(1,1,3),(0,5,2)]))))) (RN (RN (RN (RL (1,[(1,1,2),(2,5,3)])) (RL (6,[(3,0,1)]))) (RN (RL (9,[(0,0,4)])) (RL (8,[(3,0,3),(0,2,4)])))) (RN (RN (RL (1,[(1,0,2)])) (RL (8,[(3,0,1),(0,2,4)]))) (RN (RL (5,[(0,2,3)])) (RL (5,[(1,0,2),(2,5,4)])))))) (RN (RN (RN (RN (RN (RL (1,[(2,1,4)])) (RL (1,[(1,0,3),(2,5,1)]))) (RL (8,[(3,2,4),(1,0,1)]))) (RN (RL (0,[(3,0,4),(3,5,3)])) (RL (20,[(0,2,3)])))) (RN (RN (RL (9,[(0,0,3)])) (RL (5,[(0,2,4),(3,5,3)]))) (RN (RL (37,[])) (RL (10,[(3,2,3),(3,5,1)]))))) (RN (RN (RN (RL (5,[(1,0,2),(3,5,4)])) (RL (6,[(1,1,2)]))) (RN (RL (1,[(3,1,4)])) (RL (5,[(2,0,2),(1,0,1),(0,6,4)])))) (RN (RN (RL (1,[(1,0,3)])) (RL (36,[(3,0,1)]))) (RN (RL (10,[(1,0,1)])) (RL (8,[(3,3,4),(1,5,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (11,[(1,0,4)]))) (RL (1,[(1,1,2),(3,0,4)]))) (RN (RL (1,[(1,1,2),(1,1,4)])) (RL (22,[(0,2,3)])))) (RN (RN (RL (25,[])) (RL (11,[(0,0,1)]))) (RN (RL (12,[(0,2,3)])) (RL (20,[(2,0,2),(3,4,1)]))))) (RN (RN (RN (RL (0,[(3,1,4)])) (RL (0,[(0,0,3),(1,5,2)]))) (RN (RL (35,[])) (RL (1,[(1,3,4)])))) (RN (RN (RL (1,[(1,0,2),(1,5,1)])) (RL (1,[(3,1,2),(3,5,4)]))) (RN (RL (6,[(0,0,1),(1,5,4)])) (RL (9,[(1,3,4)])))))) (RN (RN (RN (RN (RN (RL (8,[(0,0,2)])) (RL (5,[(1,0,1),(2,5,3)]))) (RL (8,[(2,0,2),(1,0,1)]))) (RN (RL (20,[(0,1,2),(1,2,3)])) (RL (8,[(3,0,3),(3,5,2)])))) (RN (RN (RL (6,[(2,1,3)])) (RL (5,[(0,2,3),(1,5,1)]))) (RN (RL (0,[(3,2,4)])) (RL (13,[(2,0,2),(3,4,3)]))))) (RN (RN (RN (RL (5,[(2,2,3),(3,5,4)])) (RL (0,[(2,0,1),(2,1,4)]))) (RN (RL (20,[(2,2,3)])) (RL (8,[(0,2,3),(0,5,4)])))) (RN (RN (RL (33,[])) (RL (18,[(1,0,1)]))) (RN (RL (40,[])) (RL (0,[(1,0,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (5,[(0,3,4),(2,5,2)])) (RL (8,[(1,2,3)]))) (RL (6,[(2,0,1),(1,5,2)]))) (RN (RL (1,[(1,1,2),(0,5,4),(1,1,4)])) (RL (5,[(1,0,2)])))) (RN (RN (RL (10,[(2,2,4)])) (RL (8,[(0,2,3),(1,0,1)]))) (RN (RL (9,[(3,1,3),(0,3,4)])) (RL (1,[(3,2,4),(1,5,1)]))))) (RN (RN (RN (RL (9,[(3,1,4)])) (RL (5,[(0,2,3),(3,5,4)]))) (RN (RL (8,[(3,3,4)])) (RL (1,[(2,0,1),(3,3,4)])))) (RN (RN (RL (29,[])) (RL (9,[(3,1,2),(0,3,4)]))) (RN (RL (38,[])) (RL (6,[(1,0,1)])))))) (RN (RN (RN (RN (RN (RL (17,[])) (RL (20,[(2,1,3)]))) (RL (8,[(1,0,1),(0,5,4)]))) (RN (RL (5,[(3,2,3)])) (RL (8,[(3,0,3),(3,5,4)])))) (RN (RN (RL (5,[(0,0,3),(1,5,1)])) (RL (8,[(0,0,2),(1,5,1)]))) (RN (RL (9,[(3,2,4)])) (RL (13,[(2,0,2),(1,4,3)]))))) (RN (RN (RN (RL (9,[(0,3,4)])) (RL (20,[(3,1,2)]))) (RN (RL (1,[(1,1,2),(3,5,4)])) (RL (8,[(3,0,3),(0,2,3)])))) (RN (RN (RL (32,[])) (RL (5,[(0,0,3),(3,5,4)]))) (RN (RL (20,[(0,0,2)])) (RL (0,[(3,1,4),(3,5,0),(1,6,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (8,[(0,2,4),(2,5,0)])) (RL (5,[(0,0,3),(1,5,4)]))) (RL (20,[]))) (RN (RL (9,[(1,1,3),(1,1,2)])) (RL (20,[(0,0,3)])))) (RN (RN (RL (4,[(0,0,1)])) (RL (9,[(3,3,4)]))) (RN (RL (1,[(3,1,4),(1,0,3),(0,6,4)])) (RL (1,[(0,2,4),(3,3,4)]))))) (RN (RN (RN (RL (8,[(0,3,4),(2,5,0)])) (RL (0,[(3,0,3)]))) (RN (RL (8,[(2,0,3)])) (RL (8,[(2,2,3),(3,0,3)])))) (RN (RN (RL (1,[(2,0,2)])) (RL (8,[(3,0,1),(3,2,4)]))) (RN (RL (5,[(0,3,4),(3,5,2)])) (RL (5,[(3,0,4),(1,5,2)])))))) (RN (RN (RN (RN (RL (5,[(3,2,4)])) (RL (8,[(3,3,4),(1,0,1)]))) (RN (RL (5,[(1,2,3)])) (RL (5,[(2,0,2)])))) (RN (RN (RL (0,[(1,2,3)])) (RL (8,[(2,0,2)]))) (RN (RL (11,[(2,0,3)])) (RL (1,[(0,3,4)]))))) (RN (RN (RN (RL (0,[(2,0,3)])) (RL (5,[(3,1,2),(3,5,4)]))) (RN (RL (11,[(2,1,4)])) (RL (8,[(0,2,4),(3,5,3)])))) (RN (RN (RL (15,[(1,1,2)])) (RL (47,[]))) (RN (RL (6,[(2,0,1)])) (RL (9,[(0,0,3),(1,5,1)])))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (1,[(0,0,4),(3,0,1)]))) (RL (5,[(3,3,4),(3,5,2)]))) (RN (RL (2,[(1,1,2)])) (RL (6,[(1,2,4)])))) (RN (RN (RL (10,[(3,1,2)])) (RL (0,[(3,2,3)]))) (RN (RL (5,[(0,0,3),(2,5,2)])) (RL (1,[(1,0,2),(0,5,4)]))))) (RN (RN (RN (RL (0,[(0,3,4)])) (RL (9,[(0,2,3),(1,5,1)]))) (RN (RL (9,[(1,1,3)])) (RL (9,[(2,0,1)])))) (RN (RN (RL (12,[(3,0,3)])) (RL (8,[(3,0,1)]))) (RN (RL (13,[(3,1,2)])) (RL (6,[(2,0,1),(3,5,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(1,0,4)])) (RL (9,[(1,1,4)]))) (RL (8,[(3,2,4),(1,0,1),(0,6,4)]))) (RN (RL (20,[(1,2,3)])) (RL (5,[(1,0,2),(0,5,3)])))) (RN (RN (RL (8,[(0,2,3)])) (RL (8,[(2,0,4),(0,5,2)]))) (RN (RL (5,[(3,3,4),(3,2,3)])) (RL (9,[(3,3,4),(3,5,2)]))))) (RN (RN (RN (RL (1,[(2,0,1)])) (RL (5,[(1,1,3)]))) (RN (RL (5,[(3,2,3),(3,5,4)])) (RL (31,[(2,0,1)])))) (RN (RN (RL (9,[(2,0,2)])) (RL (16,[(3,0,1)]))) (RN (RL (9,[(1,1,2)])) (RL (1,[(2,0,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (8,[(1,2,3),(0,5,4)]))) (RL (5,[(3,3,4),(1,5,0)]))) (RN (RL (15,[(1,1,2),(0,5,4)])) (RL (9,[(1,0,1)])))) (RN (RN (RL (0,[(0,0,1)])) (RL (10,[(0,2,3)]))) (RN (RL (8,[(2,0,4),(3,5,2)])) (RL (1,[(0,3,4),(3,2,4)]))))) (RN (RN (RN (RL (10,[(3,0,3)])) (RL (8,[(1,0,1),(0,5,2)]))) (RN (RL (0,[(2,0,1)])) (RL (8,[(3,3,4),(3,0,3)])))) (RN (RN (RL (1,[(1,0,2),(2,5,1)])) (RL (0,[(3,0,4),(1,5,3)]))) (RN (RL (1,[(2,0,3)])) (RL (8,[(3,2,4),(0,3,4)])))))) (RN (RN (RN (RN (RN (RL (1,[(1,1,4)])) (RL (8,[(3,2,3)]))) (RL (20,[(2,0,1)]))) (RN (RL (9,[(2,1,3),(1,1,2)])) (RL (0,[(2,0,1),(1,5,4)])))) (RN (RN (RL (0,[(2,0,1),(3,5,4)])) (RL (8,[(3,2,4),(3,5,1)]))) (RN (RL (36,[])) (RL (1,[(0,3,4),(3,0,4)]))))) (RN (RN (RN (RL (12,[(3,0,3),(0,2,3)])) (RL (8,[(1,0,1),(2,2,3),(1,6,0)]))) (RN (RL (24,[(0,0,2)])) (RL (5,[(0,0,3),(0,5,4)])))) (RN (RN (RL (8,[(3,0,4),(0,3,4)])) (RL (8,[(3,0,1),(0,2,3)]))) (RN (RL (39,[])) (RL (13,[(3,2,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (10,[(3,0,4)]))) (RL (1,[(1,1,2),(3,3,4)]))) (RN (RL (0,[(0,0,3),(0,5,4)])) (RL (0,[(3,0,2),(3,5,4)])))) (RN (RN (RL (6,[(2,1,2)])) (RL (20,[(0,1,2),(1,4,3)]))) (RN (RL (8,[(0,2,4)])) (RL (1,[(3,2,4)]))))) (RN (RN (RN (RL (20,[(2,0,3)])) (RL (1,[(1,1,2),(0,5,4),(0,6,3)]))) (RN (RL (8,[(3,3,4),(3,5,0)])) (RL (1,[(2,0,1),(1,0,3)])))) (RN (RN (RL (9,[(1,0,2)])) (RL (11,[(2,2,4)]))) (RN (RL (5,[(0,2,3),(0,0,3)])) (RL (8,[(3,2,4),(1,1,3)])))))) (RN (RN (RN (RN (RN (RL (16,[])) (RL (5,[(1,0,1),(2,5,2)]))) (RL (20,[(3,0,2)]))) (RN (RL (0,[(0,0,3)])) (RL (20,[(3,2,3)])))) (RN (RN (RL (0,[(0,0,1),(1,5,2)])) (RL (8,[(0,1,2),(1,5,0)]))) (RN (RL (8,[(3,1,4)])) (RL (1,[(3,3,4),(3,0,4)]))))) (RN (RN (RN (RL (5,[(3,2,4),(0,3,4)])) (RL (20,[(3,1,2),(1,4,3)]))) (RN (RL (17,[(0,2,3)])) (RL (6,[(1,2,3),(0,5,1)])))) (RN (RN (RL (31,[])) (RL (1,[(3,1,2),(1,0,3)]))) (RN (RL (6,[(0,0,1)])) (RL (8,[(3,3,4),(3,5,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (12,[])) (RL (8,[(1,1,3),(0,5,2),(2,4,6)]))) (RL (22,[(1,0,1)]))) (RN (RL (8,[(1,0,2),(1,0,1)])) (RL (5,[(1,0,2),(0,5,4)])))) (RN (RN (RL (0,[(3,1,4),(3,5,0)])) (RL (11,[(2,0,1),(1,5,3)]))) (RN (RL (5,[(0,0,4),(2,2,4),(3,6,3)])) (RL (9,[(3,3,4),(1,5,2)]))))) (RN (RN (RN (RL (7,[(1,0,1)])) (RL (0,[(3,2,3),(0,0,3)]))) (RN (RL (9,[(2,1,3)])) (RL (6,[(2,1,3),(3,5,0)])))) (RN (RN (RL (0,[(3,0,4),(3,5,1)])) (RL (1,[(3,1,2),(3,3,4)]))) (RN (RL (1,[(1,1,2)])) (RL (0,[(0,0,4),(1,5,1)])))))) (RN (RN (RN (RN (RL (19,[])) (RL (41,[]))) (RN (RL (8,[(0,0,4)])) (RL (0,[(2,0,1),(1,1,2)])))) (RN (RN (RL (1,[(1,2,3)])) (RL (0,[(2,0,2),(0,5,3)]))) (RN (RL (10,[(2,3,4)])) (RL (8,[(0,2,3),(3,5,4)]))))) (RN (RN (RN (RL (23,[])) (RL (8,[(2,2,3),(1,0,1)]))) (RN (RL (8,[(3,0,2)])) (RL (5,[(0,3,4),(0,0,3)])))) (RN (RN (RL (6,[(1,1,4)])) (RL (0,[(3,0,1)]))) (RN (RL (1,[(1,1,2),(1,0,3)])) (RL (0,[(0,0,1),(1,1,2)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (1,[(0,0,4),(1,0,4)]))) (RL (5,[(3,3,4),(1,5,1)]))) (RN (RL (6,[(0,0,1),(1,1,4)])) (RL (11,[(1,3,4)])))) (RN (RN (RL (24,[])) (RL (8,[(0,3,4),(1,0,1)]))) (RN (RL (5,[(1,0,2),(3,5,3)])) (RL (8,[(3,1,3),(0,2,4)]))))) (RN (RN (RN (RL (7,[(3,1,2)])) (RL (8,[(1,2,4),(1,0,1)]))) (RN (RL (10,[(1,0,2)])) (RL (1,[(2,0,1),(0,0,4),(1,6,3)])))) (RN (RN (RL (0,[(1,1,3)])) (RL (9,[(3,1,2)]))) (RN (RL (12,[(3,0,2)])) (RL (8,[(3,2,4),(1,1,3),(3,5,6)])))))) (RN (RN (RN (RN (RN (RL (15,[])) (RL (8,[(0,0,4),(3,5,3)]))) (RL (5,[(0,2,4)]))) (RN (RL (8,[(1,0,2),(1,0,1),(0,6,2)])) (RL (8,[(1,0,3),(0,5,2)])))) (RN (RN (RL (6,[(0,1,3),(1,5,4)])) (RL (43,[]))) (RN (RL (37,[(3,2,3)])) (RL (1,[(0,2,4)]))))) (RN (RN (RN (RL (8,[(1,0,3),(3,5,4)])) (RL (20,[(1,1,2)]))) (RN (RL (13,[(3,1,2),(3,4,0)])) (RL (8,[(3,0,3),(0,3,4)])))) (RN (RN (RL (0,[(1,1,2)])) (RL (45,[]))) (RN (RL (11,[(1,2,4)])) (RL (20,[(1,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (6,[(0,1,4)]))) (RL (8,[(1,0,1),(3,2,4),(1,6,3)]))) (RN (RL (16,[(1,0,1)])) (RL (1,[(1,0,3),(1,0,1)])))) (RN (RN (RL (26,[])) (RL (8,[(1,1,4),(1,5,0)]))) (RN (RL (8,[(3,0,2),(0,2,4)])) (RL (1,[(3,2,4),(3,0,4)]))))) (RN (RN (RN (RL (1,[(1,0,1)])) (RL (9,[(1,1,2),(0,5,3)]))) (RN (RL (0,[(1,1,3),(0,5,0)])) (RL (1,[(3,3,4)])))) (RN (RN (RL (0,[(1,1,3),(3,5,4)])) (RL (13,[(2,0,2)]))) (RN (RL (20,[(0,0,2),(1,4,3)])) (RL (36,[(3,1,2)])))))) (RN (RN (RN (RN (RN (RL (5,[(3,2,4),(3,5,3)])) (RL (0,[(2,1,2),(3,5,4)]))) (RL (1,[(1,1,2),(0,0,4),(1,6,1)]))) (RN (RL (34,[])) (RL (9,[(2,0,1),(3,5,3)])))) (RN (RN (RL (8,[(2,2,3)])) (RL (0,[(0,0,3),(1,2,3)]))) (RN (RL (5,[(3,1,4)])) (RL (1,[(0,3,4),(0,0,4)]))))) (RN (RN (RN (RL (6,[(3,1,4),(3,5,0)])) (RL (5,[(3,0,3),(1,5,2)]))) (RN (RL (5,[(3,2,3),(1,5,1)])) (RL (8,[(0,2,4),(2,5,3)])))) (RN (RN (RL (5,[(2,0,1)])) (RL (5,[(2,0,3)]))) (RN (RL (1,[(1,1,2),(0,0,4),(1,6,3)])) (RL (1,[(1,2,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (5,[(1,0,3),(2,5,2)]))) (RL (20,[(2,0,2),(1,4,1)]))) (RN (RL (6,[(2,0,1),(1,1,4)])) (RL (6,[(1,3,4)])))) (RN (RN (RL (11,[(2,1,3)])) (RL (20,[(0,1,2)]))) (RN (RL (36,[(3,0,2)])) (RL (1,[(3,2,4),(3,3,4)]))))) (RN (RN (RN (RL (8,[(3,0,4)])) (RL (0,[(0,0,3),(1,3,4)]))) (RN (RL (9,[(3,0,4)])) (RL (36,[(3,0,3)])))) (RN (RN (RL (30,[])) (RL (15,[(3,1,2)]))) (RN (RL (24,[(0,1,2)])) (RL (8,[(3,1,3),(3,2,4)])))))) (RN (RN (RN (RN (RN (RL (0,[(3,0,4)])) (RL (8,[(0,2,3),(2,5,4)]))) (RL (0,[(3,2,4),(0,3,4)]))) (RN (RL (8,[(1,0,1),(0,1,2),(1,6,0)])) (RL (9,[(3,3,4),(1,5,0)])))) (RN (RN (RL (27,[])) (RL (8,[(2,0,2),(0,5,4)]))) (RN (RL (10,[(3,1,3)])) (RL (8,[(3,2,4),(3,5,3)]))))) (RN (RN (RN (RL (8,[(3,0,4),(0,2,4)])) (RL (0,[(1,0,1)]))) (RN (RL (0,[(2,0,3),(3,5,4)])) (RL (5,[(2,0,2),(1,0,1),(0,6,3)])))) (RN (RN (RL (0,[(1,1,2),(0,5,4)])) (RL (0,[(0,0,1),(3,5,4)]))) (RN (RL (8,[(0,2,4),(1,0,1)])) (RL (13,[(1,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (13,[])) (RL (5,[(0,0,3),(1,0,4)]))) (RL (5,[(3,3,4)]))) (RN (RL (10,[(1,0,2),(1,0,1)])) (RL (6,[(0,1,3),(3,5,0)])))) (RN (RN (RL (5,[(0,0,3)])) (RL (10,[(3,2,3)]))) (RN (RL (1,[(3,1,4),(1,0,3)])) (RL (1,[(0,2,4),(0,0,4)]))))) (RN (RN (RN (RL (21,[])) (RL (8,[(1,0,1),(2,5,2),(1,6,3)]))) (RN (RL (8,[(0,2,3),(2,5,0)])) (RL (10,[(0,3,4)])))) (RN (RN (RL (0,[(2,1,3)])) (RL (5,[(3,3,4),(3,5,0)]))) (RN (RL (5,[(0,3,4),(0,5,2)])) (RL (20,[(1,0,3)])))))) (RN (RN (RN (RN (RL (1,[(3,1,2)])) (RL (42,[]))) (RN (RL (8,[(1,0,2)])) (RL (6,[(2,3,4)])))) (RN (RN (RL (10,[(1,1,4)])) (RL (10,[(1,2,4)]))) (RN (RL (5,[(0,0,4)])) (RL (1,[(0,0,4),(3,0,4)]))))) (RN (RN (RN (RL (8,[(3,1,2)])) (RL (31,[(1,1,2)]))) (RN (RL (10,[(3,0,2)])) (RL (8,[(0,2,4),(1,1,3),(0,5,6)])))) (RN (RN (RL (0,[(0,0,3),(3,5,4)])) (RL (1,[(1,1,3)]))) (RN (RL (8,[(3,2,4),(1,0,1),(3,5,6)])) (RL (8,[(1,0,4),(2,5,2)])))))))))))
def stop_t : Tabs := (541,170,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (8,0)) (RL (17,10))) (RL (3,6))) (RN (RN (RL (1,4)) (RL (40,0))) (RL (33,39)))) (RN (RN (RN (RL (5,4)) (RL (8,6))) (RL (51,55))) (RN (RL (1,16)) (RL (15,31))))) (RN (RN (RN (RN (RL (38,46)) (RL (38,62))) (RL (7,4))) (RN (RN (RL (21,20)) (RL (60,24))) (RL (35,55)))) (RN (RN (RN (RL (37,39)) (RL (25,30))) (RL (12,24))) (RN (RL (8,4)) (RL (1,24)))))) (RN (RN (RN (RN (RN (RL (8,24)) (RL (35,47))) (RL (7,10))) (RN (RN (RL (12,10)) (RL (49,56))) (RL (11,47)))) (RN (RN (RN (RL (28,30)) (RL (14,39))) (RL (19,31))) (RN (RL (53,55)) (RL (28,23))))) (RN (RN (RN (RN (RL (14,10)) (RL (1,20))) (RL (43,47))) (RN (RL (3,39)) (RL (53,39)))) (RN (RN (RN (RL (32,16)) (RL (29,30))) (RL (38,22))) (RN (RL (3,0)) (RL (12,6))))))) (RN (RN (RN (RN (RN (RN (RL (8,10)) (RL (21,16))) (RL (29,31))) (RN (RN (RL (3,2)) (RL (40,34))) (RL (7,55)))) (RN (RN (RN (RL (35,39)) (RL (11,31))) (RL (1,10))) (RN (RL (12,0)) (RL (21,55))))) (RN (RN (RN (RN (RL (7,39)) (RL (54,50))) (RL (14,42))) (RN (RL (54,22)) (RL (40,39)))) (RN (RN (RN (RL (17,24)) (RL (28,31))) (RL (21,24))) (RN (RL (15,39)) (RL (9,10)))))) (RN (RN (RN (RN (RN (RL (1,0)) (RL (36,34))) (RL (8,16))) (RN (RN (RL (12,4)) (RL (53,48))) (RL (19,55)))) (RN (RN (RN (RL (52,48)) (RL (19,24))) (RL (52,16))) (RN (RL (17,48)) (RL (40,24))))) (RN (RN (RN (RN (RL (14,46)) (RL (3,24))) (RL (3,4))) (RN (RL (27,31)) (RL (11,42)))) (RN (RN (RN (RL (14,30)) (RL (36,39))) (RL (19,18))) (RN (RL (43,42)) (RL (14,2)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (7,23)) (RL (21,4))) (RL (14,4))) (RN (RN (RL (14,6)) (RL (40,2))) (RL (52,34)))) (RN (RN (RN (RL (28,20)) (RL (9,47))) (RL (54,55))) (RN (RL (3,23)) (RL (17,56))))) (RN (RN (RN (RN (RL (28,24)) (RL (52,4))) (RL (7,2))) (RN (RN (RL (35,42)) (RL (60,48))) (RL (38,23)))) (RN (RN (RN (RL (38,34)) (RL (25,31))) (RL (14,47))) (RN (RL (32,2)) (RL (5,20)))))) (RN (RN (RN (RN (RN (RL (21,23)) (RL (36,0))) (RL (7,47))) (RN (RN (RL (25,24)) (RL (51,39))) (RL (14,26)))) (RN (RN (RN (RL (17,16)) (RL (19,22))) (RL (36,48))) (RN (RL (3,34)) (RL (28,26))))) (RN (RN (RN (RN (RL (32,34)) (RL (1,39))) (RL (54,62))) (RN (RL (5,39)) (RL (7,0)))) (RN (RN (RN (RL (38,39)) (RL (36,23))) (RL (3,42))) (RN (RL (38,6)) (RL (12,30))))))) (RN (RN (RN (RN (RN (RN (RL (32,0)) (RL (28,16))) (RL (36,4))) (RN (RN (RL (17,23)) (RL (40,46))) (RL (8,42)))) (RN (RN (RN (RL (3,10)) (RL (13,47))) (RL (8,2))) (RN (RL (49,48)) (RL (28,10))))) (RN (RN (RN (RN (RL (19,23)) (RL (60,46))) (RL (40,56))) (RN (RL (7,6)) (RL (40,42)))) (RN (RN (RN (RL (35,34)) (RL (29,23))) (RL (27,30))) (RN (RL (28,4)) (RL (9,24)))))) (RN (RN (RN (RN (RN (RL (32,48)) (RL (38,30))) (RL (17,20))) (RN (RN (RL (5,0)) (RL (54,30))) (RL (27,23)))) (RN (RN (RN (RL (11,10)) (RL (25,23))) (RL (60,62))) (RN (RL (5,23)) (RL (1,6))))) (RN (RN (RN (RN (RL (52,20)) (RL (3,55))) (RL (17,4))) (RN (RL (1,2)) (RL (12,46)))) (RN (RN (RN (RL (15,47)) (RL (38,2))) (RL (28,56))) (RN (RL (44,46)) (RL (15,46))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0 : List StP := [([w49,w84,w91,w95,w104],[3,11,4,2,1,33,107,73,79,58])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_D4 : BTree StP := (BL stop_G4x0)
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_G4x0_ok)
noncomputable def stop_G5x0 : List StP := [([w29,w52,w82,w87,w93,w104],[3,31,30,7,36,1,11,5,4,2,110,152,27,15,29]),([w16,w49,w84,w91,w93,w104],[2,11,27,33,3,4,5,12,83,79,58,107,73,1,80,29,0]),([w24,w49,w61,w91,w93,w104],[11,2,20,4,1,5,27,12,7,94,107,74,120,79,80,29]),([w24,w61,w67,w91,w93,w104],[20,11,3,2,4,69,1,27,5,12,7,94,107,79,17,80,29]),([w61,w63,w72,w91,w93,w104],[27,3,1,2,11,12,4,5,83,36,66,69,7,51,60,29]),([w52,w61,w83,w91,w93,w104],[20,1,5,11,4,2,34,27,72,36,12,69,29]),([w44,0xccccccccc080c080,w72,w75,w93,w104],[61,6,11,10,1,5,4,2,117,79,27,36,66,51,60,29])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w16,w61,w84,w91,w95,w104],[27,33,11,65,20,5,4,2,19,50,144,1,29,0]),([w61,w67,w84,w91,w95,w104],[5,6,11,4,2,33,65,1,50,129,143,91,17,29,0]),([w61,w67,0xfafa0a5afafa0a5a,w91,w93,w104],[27,3,11,5,4,6,33,12,69,20,79,40,1,94,80,29]),([w44,w49,w72,w91,w95,w104],[2,11,4,3,20,1,116,6,117,7,50,66,51,60,58,0]),([w44,w49,w72,w87,w95,w104],[7,1,15,3,2,4,6,21,116,33,20,54,50,51,58])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BL stop_G5x0) (BL stop_G5x1))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LL stop_B stop_W stop_I4 stop_G5x1_ok))
noncomputable def stop_G6x0 : List StP := [([0x4f4f4f4f4f004f00,w44,w61,w72,w87,w93,w104],[7,6,12,39,2,11,3,13,5,15,24,9,46,45,8]),([0x7373737373007300,w44,w61,w72,w87,w93,w104],[7,6,12,9,2,11,5,10,21,15,38,1,46,45,8,176]),([w44,w61,w72,w75,w93,w104,0xfffffffff3a2f3a2],[27,10,6,8,14,2,35,26,11,65,149,168,9,1,4,425,401,426,0]),([w6,w61,w67,w72,w79,w93,w104],[6,11,3,4,8,1,26,20,22,57,2,12,41,72,86,138,322,460]),([0x5151515151005100,w44,w61,w72,w87,w93,w104],[6,12,9,2,11,5,10,21,15,38,1,20,7,46,45,8,176]),([w44,w61,w72,0xfbfbfbfbfbaafbaa,w87,w93,w104],[6,12,5,11,9,38,30,2,10,7,3,21,46,13,45,1,4,70,8,653,572,180,181,280])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([0x00000000f3a2f3a2,w44,w61,w72,w75,w93,w104],[35,14,6,26,10,8,2,27,4,1,11,65,54,9,161])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([0x4040404040004000,w44,w61,w72,w87,w93,w104],[1,2,11,9,7,5,3,15,12,31,30,21,13,48,40,20,36,46,45,29]),([w44,w48,w61,w70,w87,w93,w104],[7,13,1,5,15,3,12,67,2,4,32,40,92,20,57,6,39,102,29,178]),([w29,w44,w52,w70,w87,w93,w104],[36,10,1,31,32,2,4,3,7,14,67,48,37,110,27,5,51,29,231,0]),([w44,0xb0b0b0b0b0f0b0f0,w61,w72,w87,w93,w104],[7,1,5,15,3,6,2,17,39,11,4,20,12,29]),([0x0404040404440444,w44,w61,w72,w87,w93,w104],[12,1,2,11,7,6,5,10,15,21,35,3,13,34,62,27,46,45,29,178,176,181,180,280]),([w29,w61,w72,w82,w87,w93,w104],[12,7,9,31,1,11,5,4,30,6,3,92,2,15,61,40,29,172,0]),([w49,w61,w84,w91,w93,w104],[4,5,11,2,14,26,8,36,69,27,301,303,0]),([w61,w75,w84,w91,w93,w104],[8,26,14,27,2,4,11,12,36,65,19,150,16,307,297,305]),([w13,w54,w84,w91,w93,w104],[23,8,14,20,11,2,16,36,12,97,33,73,72,307,308,309]),([w49,w54,w61,w84,w91,w93,w104],[5,11,4,2,27,20,33,69,3,65,120,14,1,80,29,306,311]),([w49,w61,w67,w84,w91,w93,w104],[5,4,11,2,3,33,27,6,83,91,1,80,29,300,0]),([w16,w61,w84,w91,w93,w104],[4,2,27,26,8,33,62,3,12,11,301,307,0]),([w16,w61,w67,w84,w91,w93,w104],[2,11,27,33,4,20,65,5,62,3,12,6,36,91,17,1,80,29,318,0]),([w33,w44,w49,w55,w87,w93,w104],[1,2,15,12,3,10,7,5,11,14,33,37,51,31,74,48,20,36,104,45,29,354]),([w31,w44,w52,w61,w87,w93,w104],[1,2,15,12,3,10,7,5,11,14,30,37,51,31,74,48,20,36,104,45,29,172]),([w13,w31,w44,w61,w87,w93,w104],[1,2,15,7,36,12,21,31,11,19,13,35,3,85,30,10,51,20,5,142,29]),([w31,w61,w72,w82,w87,w93,w104],[3,1,2,9,11,21,5,4,31,15,7,92,33,40,29,180]),([0x8c8c8c8c8ccc8ccc,w44,w61,w72,w87,w93,w104],[7,10,1,5,15,2,12,35,11,21,3,34,20,66,112,45,29,176]),([w33,w61,w72,w82,w87,w93,w104],[3,7,1,2,9,11,21,5,4,31,15,92,17,12,40,29,180]),([w49,w61,0xeaaaeaaaeaaaeaaa,w72,w91,w93,w104],[5,4,11,2,3,10,1,27,6,12,83,37,14,7,51,60,29,409,304]),([w16,w44,w49,w72,w91,w93,w104],[2,11,27,3,4,10,5,1,14,83,37,6,117,7,36,66,51,60,29,411,0]),([w61,w72,w81,w91,w93,w104],[8,14,42,6,2,17,19,4,27,11,1,13,12,34,41,16,455,454,312,453]),([w49,w61,w72,w79,w91,w93,w104],[5,4,11,2,3,23,1,27,8,6,12,135,83,14,57,7,409,304]),([w16,w61,w72,w79,w91,w93,w104],[23,2,11,8,4,27,1,26,20,62,3,57,7,459,458,322,298]),([w26,w45,w61,w72,w91,w93,w104],[12,17,2,11,26,9,6,27,4,5,20,3,151,23,130,29,440,484,485]),([w16,w44,w49,w72,w87,w93,w104],[7,1,2,15,3,5,4,10,14,6,21,48,37,33,20,54,36,51,29,180,0]),([w44,w61,0xeaeaeaeaeaaaeaaa,w72,w87,w93,w104],[3,10,1,2,15,6,5,12,4,30,9,7,11,29,405]),([w14,w44,w50,w72,w87,w93,w104],[7,1,5,15,3,6,4,2,21,12,58,157,40,20,54,154,66,126,57,29,180]),([w44,w52,w61,w82,w87,w93,w104],[1,2,15,5,4,30,10,12,3,92,7,11,36,13,104,37,14,51,29,302,0]),([w14,w44,w52,w70,w87,w93,w104],[7,12,1,2,15,21,31,4,3,30,14,48,37,5,20,10,51,29]),([w13,w44,w61,w82,w87,w93,w104],[1,2,15,30,10,12,36,5,4,19,92,3,85,153,7,11,164,145,51,29,342,306]),([w44,0xc8c8c8c8c888c888,w61,w72,w87,w93,w104],[7,1,5,10,4,2,30,9,11,12,27,6,29]),([w44,0xaeaeaeaeaeeeaeee,w61,w72,w87,w93,w104],[6,1,5,15,10,2,12,21,11,7,35,20,34,46,45,29,176])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w27,w44,w52,w72,w87,w93,w104],[1,31,15,3,7,4,5,6,10,2,123,37,34,11,73,33,27,13,125,51,29,230]),([w38,w44,w59,w72,w87,w93,w104],[7,6,1,5,32,12,21,4,2,24,47,13,84,40,66,126,29,178]),([w33,w44,w52,w59,w87,w93,w104],[36,3,1,2,15,31,4,7,10,24,47,33,37,51,32,110,5,34,29,376])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([0x4040404040400000,w44,w61,w72,w87,w93,w104],[1,2,11,9,7,5,43,3,13,30,21,26,31,48,33,20,36,46,45,182]),([w32,w44,w52,w61,w87,w93,w104],[1,2,11,13,3,10,7,5,34,72,118,132,31,96,65,48,20,90,36,45,100,59,29,172]),([w44,w51,w61,w72,w91,w93,w104],[4,5,20,1,9,43,3,10,27,13,7,94,6,12,2,60,171,301,422,423,0]),([w44,w61,w63,w72,w87,w93,w104],[3,13,1,5,11,6,12,4,2,9,7,30,29,0]),([0x4c4c4c4c4c4c0c0c,w44,w61,w72,w87,w93,w104],[7,10,26,1,2,11,9,35,43,5,3,31,33,20,6,46,503])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w29,w44,w51,w72,w87,w93,w104],[1,5,4,3,7,9,6,10,25,13,48,58,155,33,27,49,55,36,75,60,29,171,225]),([w44,0xb0b0b0b0b0b0f0f0,w61,w72,w87,w93,w104],[7,1,5,3,4,6,2,11,17,39,20,13,59,29]),([w33,w44,w51,w61,w87,w93,w104],[1,4,5,13,7,9,12,3,10,19,33,75,20,49,54,36,60,377,171]),([w61,w72,w83,w91,w93,w104],[14,1,42,2,4,5,13,11,27,34,12,495,496,0]),([w35,w44,w51,w61,w72,w87,w93],[9,5,43,7,4,1,3,13,11,10,54,90,48,33,20,49,46,45,60,590,591]),([w44,w52,w61,w83,w87,w93,w104],[1,11,2,5,13,3,12,72,10,30,7,36,45,118,34,100,132,15,59,29,0]),([w44,0xc8c8c8c8c8c88888,w61,w72,w87,w93,w104],[7,1,5,13,4,2,30,9,11,12,10,27,6,29])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w25,w44,w61,w71,w87,w93,w104],[12,1,5,4,7,9,3,13,6,65,21,102,75,131,20,49,54,58,50,96,18,29,181]),([w29,w44,w52,w71,w87,w93,w104],[13,10,1,5,4,6,3,7,9,48,118,58,72,27,49,55,75,2,96,18,29,225]),([w4,w61,w67,w84,w91,w93,w104],[3,4,11,5,25,33,1,2,79,6,91,12,121,20,80,29,310,0]),([w44,w52,w61,w71,w91,w93,w104],[4,5,10,20,1,9,13,3,27,7,94,6,102,18,29,301,423,0]),([w16,w44,w61,w72,w76,w91,w104],[10,11,26,27,1,20,62,5,6,3,7,46,60,29,464,433,301]),([w16,w44,w61,w72,w76,w87,w104],[7,10,26,1,11,5,35,2,62,21,3,34,33,20,66,46,29,15,433,516]),([w30,w44,0xb3b30000f3f30000,w61,w72,w87,w104],[7,10,26,1,11,9,5,35,2,3,15,33,20,90,29,6,46,503,579]),([w44,w61,w72,w81,w87,w101,w104],[56,13,1,5,4,3,12,2,68,9,17,7,106,58,456])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w61,w67,w84,w91,w93,w99,w104],[3,11,4,6,33,27,2,20,72,12,79,91,41,166,19,1,5,16]),([w30,w44,w61,w72,w87,w96,w104],[7,10,1,9,11,35,26,5,2,140,93,33,20,90,6,46,29,180,578]),([w40,w44,w61,w72,w87,w96,w104],[7,140,1,5,4,2,11,17,6,39,50,20,98,26,59,29])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w44,w54,w72,w91,w94,w104],[14,42,25,98,2,15,16,50,21,27,7,66,355,434,431,432]),([w16,w44,w61,w72,w91,w95,w104],[10,11,27,1,26,62,2,20,5,6,7,46,463,411,0]),([w44,w61,w67,w72,w91,w95,w104],[2,8,6,11,4,20,26,1,129,7,98,50,39,57,463,458,467,0]),([w44,w54,w72,w87,w94,w104],[5,24,15,21,10,105,2,16,1,25,11,7,63,14,352,433,444]),([w16,w44,w61,w72,w87,w95,w104],[7,10,1,11,35,26,62,21,5,2,137,33,20,66,46,15,515,180,0]),([w44,w61,w67,w72,w87,w95,w104],[7,1,15,6,5,2,4,26,21,17,33,20,54,98,50,39,57,29,515,463,467,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w29,w61,w72,w80,w87,w93,w109],[12,7,1,43,13,6,30,18,34,29,11,3,106,128,10,158,4,27,2]),([w61,w71,w84,w91,w93,w104],[14,6,41,1,42,27,43,91,30,301,325,324]),([w3,w44,w49,w72,w91,w93,w104],[11,4,5,3,27,10,26,6,1,2,7,13,60,29,301]),([w3,w44,w49,w72,w87,w93,w104],[7,1,15,3,5,6,10,26,14,21,11,48,2,33,20,49,13,56,115,60,29,180]),([w35,w44,w52,w61,w71,w87,w93],[11,9,5,10,4,7,18,13,3,54,75,58,96,29,65,48,20,49,6,102,591]),([w20,w44,w61,w72,w81,w87,w104],[2,11,5,25,3,12,1,4,13,39,17,29,7,59,456])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BL stop_G6x0) (BN (BL stop_G6x1) (BN (BL stop_G6x2) (BL stop_G6x3)))) (BL [])) (BN (BL stop_G6x4) (BL stop_G6x5))) (BN (BL stop_G6x6) (BN (BN (BL stop_G6x7) (BL stop_G6x8)) (BL stop_G6x9))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x1_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x2_ok) (LL stop_B stop_W stop_I5 stop_G6x3_ok)))) levelEmpty) (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x5_ok))) (LN (LL stop_B stop_W stop_I5 stop_G6x6_ok) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x7_ok) (LL stop_B stop_W stop_I5 stop_G6x8_ok)) (LL stop_B stop_W stop_I5 stop_G6x9_ok))))
noncomputable def stop_G7x0 : List StP := [([w29,w44,w61,w72,w87,0xffff4444ffff0000,w104],[1,19,8,52,10,4,13,7,6,9,35,3,61,25,216,208,209]),([w6,w44,w52,w61,w72,w91,w93,w104],[4,11,27,8,18,10,14,3,2,22,6,23,138,301,421,412,205]),([w46,w61,w72,w91,w93,w104],[3,27,10,18,16,19,5,11,42,14,23,8,30,6,301,480,176]),([w36,w44,w52,w61,w72,w87,w93,w104],[9,2,11,5,7,3,10,15,44,14,23,6,13,37,8,173,416,274,525,585,527,183,0]),([w44,w61,w72,w74,w78,w93,w104],[5,38,21,30,1,9,10,8,2,12,25,18,534,174,637,635,636]),([0x5505550555005500,w44,w61,w72,w93,w104],[3,22,2,8,15,19,30,10,68,20,1,34,341,527,551])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w25,w44,w61,w72,w87,w93,w103,w104],[11,7,3,12,18,5,15,31,24,14,19,78,44,21,13,40,124,36,85,71,1,2,119,184,178]),([w25,w44,w61,w72,w87,w93,w104,w108],[2,7,3,12,9,32,31,6,15,24,47,8,44,21,13,40,100,101,59,1,11,178,176,179,0]),([w10,w25,w44,w61,w72,w87,w93,w104],[2,7,3,12,8,1,32,28,14,19,34,31,15,9,11,44,21,13,40,20,36,70,182,186]),([w44,w48,w61,w72,w87,w93,w104,w108],[7,5,3,6,2,15,9,26,17,24,32,13,12,100,59,1,8,11,178,176,175,174,0]),([w10,w44,w48,w61,w72,w87,w93,w104],[7,3,2,8,13,1,15,6,26,28,14,17,39,32,9,11,20,12,71,70,182,186]),([w29,w44,w52,w72,w87,w93,w103,w104],[11,3,7,6,10,18,31,15,25,14,22,5,23,48,37,73,33,27,13,156,71,1,2,119,228,227]),([w29,w44,w52,w72,w87,w93,w104,w108],[31,3,7,6,10,8,38,32,67,14,23,2,48,37,73,33,15,13,148,59,9,1,11,229,175,174,0]),([w10,w29,w44,w52,w72,w87,w93,w104],[2,3,7,6,10,8,14,23,52,25,1,31,9,11,48,37,73,33,27,13,34,15,70,229]),([w6,w61,w72,w84,w91,w93,w104],[4,6,14,11,12,27,19,42,41,82,3,2,69,72,301,313,296,315,314,323]),([w38,w44,w61,w72,w87,w93,w104,w108],[7,10,5,2,12,15,24,9,21,32,3,112,101,1,8,348,178,174,349,0]),([w10,w38,w44,w61,w72,w87,w93,w104],[7,12,2,8,28,1,21,10,15,9,11,3,32,20,71,70,350,178]),([w33,w44,w52,w61,w87,w93,w103,w104],[15,12,3,10,7,5,18,11,24,19,14,31,33,37,23,74,124,36,104,71,1,2,119,373,372]),([w33,w44,w52,w61,w87,w93,w104,w108],[2,12,3,10,7,5,15,24,47,23,14,33,37,31,74,111,36,101,59,9,1,8,11,375,174,349,0]),([w10,w33,w44,w52,w61,w87,w93,w104],[2,10,7,12,3,8,23,14,28,19,1,31,9,11,33,37,74,20,36,34,15,70,375]),([w13,w33,w44,w61,w87,w93,w104,w108],[2,7,36,12,23,21,31,15,24,47,10,19,8,13,3,33,111,146,59,9,1,11,174,0]),([w10,w13,w33,w44,w61,w87,w93,w104],[2,7,36,12,10,23,28,8,19,1,97,21,31,9,11,13,3,85,33,20,15,70]),([w6,w44,w61,w67,w72,w93,w104],[20,3,11,4,6,26,1,18,8,78,23,22,57,72,470,441,472,468,310,415,323,0]),([0x5f0f5f0f55005500,w44,w61,w72,w93,w104],[28,3,2,8,170,12,15,7,68,1,34,341,527,551]),([w44,w52,w61,w72,w87,0xffffc0c0ffff0000,w104],[1,7,4,8,44,3,10,54,6,13,37,136,216,417,225]),([w44,w47,w61,w72,w87,w93,w104,w108],[6,12,5,2,10,15,21,35,24,9,32,7,112,101,59,1,8,11,178,176,174,0]),([w10,w44,w47,w61,w72,w87,w93,w104],[6,12,2,8,35,1,15,10,21,28,25,19,32,9,11,7,20,71,70,186,178]),([w44,w61,w72,w78,w87,w93,w105],[6,1,5,7,25,9,8,10,30,24,22,18,21,23,174,650,651,436,439,578,538,652,643]),([w13,w36,w44,w61,w72,w87,w93,w104],[9,2,11,7,5,6,10,21,15,35,23,3,13,33,36,46,8,425,190,223,274,585,655,527,537,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([0x5d5d5d5d0c0c0c0c,w44,w61,w72,w87,w93,w104],[6,2,10,1,7,26,5,11,9,24,14,17,21,18,22,28,258,506,514,435,176,178,181]),([w44,w61,w72,w88,w93,w104,w105],[8,2,7,1,163,9,28,133,10,21,22,18,427,174,631,627,632]),([w44,w61,w72,0xf3f3f3f3f300f300,w87,w93,w104],[28,8,2,12,38,6,15,23,25,21,32,427,193,654,171,620,181,507,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w2,w61,w72,w84,w91,w93,w104],[8,14,6,1,2,4,41,19,12,165,42,26,300,316,315,313,312]),([w44,w61,w72,w91,w93,0xffffffff0f0a0f0a],[3,5,11,16,27,6,2,39,26,20,23,34,18,45,54,4,174,261,414,474,440]),([w15,w44,w61,w72,w87,w93,w106],[1,5,2,10,12,55,4,111,11,34,64,9,32,115,18,16,13,179,182,564,507,570]),([w35,w44,w61,w69,w72,w87,w93],[9,8,17,46,13,12,4,3,11,2,24,16,5,1,22,18,54,58,115,45,32,245,248,588,595,183]),([w35,w44,w58,w61,w72,w87,w93],[1,8,22,4,10,5,9,11,6,45,24,26,21,46,32,179,232,506,600,588]),([0x0f0f0f0ff0f0f0f0,w44,w61,w72,w87,w93],[11,6,2,3,5,7,1,17,39,174,441,173,192]),([w1,w44,w61,w72,w89,w93],[6,18,134,22,103,11,2,68,13,5,35,34,174,192,237,261])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w44,w61,w72,0xfafafafafa00fa00,w87,w93,w104],[5,14,7,15,19,21,31,2,22,32,6,12,29,199,316,342,180,181,335]),([w34,w44,w61,w72,w78,w93],[5,4,23,1,7,2,9,30,3,13,16,20,6,18,22,539,538,280,527,540]),([w44,w61,w72,w74,w78,w93],[5,1,7,4,38,30,23,9,8,21,25,174,634,192,538])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w11,w44,w61,w72,w87,w93,w104],[1,5,12,7,4,8,13,64,34,31,6,38,32,18,35,10,16,179,246,191,176,178,181,245]),([w29,w61,w72,w80,w87,w93,w104],[1,5,7,4,12,13,2,6,38,30,18,32,82,10,67,159,29,179,246,254,0]),([w26,w44,w61,w72,w87,w93,w104],[1,5,38,10,9,4,26,44,8,3,21,6,32,179,232,176,178,259,258]),([w29,w44,w61,w70,w72,w87,w93,w104],[1,2,32,12,9,31,4,7,6,15,67,5,35,3,61,40,27,13,29,175,193,0]),([w52,w61,w84,w91,w93,w104],[5,4,1,2,27,8,11,3,12,14,23,30,36,69,19,83,301,303,0]),([w13,w61,w84,w91,w93,w104],[5,4,1,27,12,8,19,11,36,23,30,3,20,65,97,310,309,307,0]),([w54,w61,w72,w84,w91,w93,w104],[4,5,2,12,27,20,11,1,8,14,69,301,316,0]),([w61,w67,w84,w91,w93,w104],[14,8,6,2,26,4,27,11,12,1,72,16,316,301,274,0]),([w61,w67,w72,w84,w91,w93,w104],[5,4,14,6,11,2,8,1,26,300,316,310,319]),([w18,w61,w84,w91,w93,w104],[14,8,26,19,11,16,6,12,3,33,27,17,41,300,316]),([w1,w61,w72,w84,w91,w93,w104],[1,5,14,6,41,2,19,27,20,26,81,300,316,315,244,313,312]),([w61,w72,w79,w84,w91,w93,w104],[8,14,6,4,11,2,1,26,300,316,310]),([w44,w61,w72,0xfafafafa32323232,w87,w93,w104],[17,19,39,8,4,3,53,13,2,24,16,5,12,1,95,18,245,335,336,248,181,176,178]),([w33,w44,w55,w72,w87,w93,w104],[8,14,2,11,7,19,1,31,35,17,13,15,40,4,356,357,348,0]),([w33,w44,w61,w72,w87,0xffff0050ffff0050,w104],[4,6,8,28,3,1,21,12,22,130,13,15,40,19,68,206,357,358]),([w33,w61,w72,w80,w87,w93,w104],[1,5,7,4,3,2,9,30,12,6,24,32,8,14,47,19,179,238,244,254]),([w33,w45,w61,w72,w87,w93,w104],[1,5,7,4,3,21,2,18,24,17,33,12,6,47,32,179,361,238,340,365]),([0x5050505010101010,w44,w61,w72,w87,w93,w104],[39,8,7,11,19,3,2,13,16,6,24,5,64,1,12,44,22,18,32,17,10,4,245,248,181,180,247,178,176]),([w31,w44,w61,w72,w87,w93,w104],[14,8,17,21,31,11,1,19,28,78,15,12,22,4,30,357,274,172,180,181,361,0]),([w31,w33,w44,w61,w72,w87,w93,w104],[3,1,2,11,9,21,31,15,7,12,17,48,40,20,46,5,45,29,399,342,0]),([w33,w44,w61,w70,w72,w87,w93,w104],[3,1,2,32,9,21,31,4,7,15,12,17,48,40,20,47,5,29,171,364,366,400,0]),([w61,w64,w72,w91,w93,w104],[27,3,10,18,16,19,5,11,42,14,23,8,30,6,301,406,176]),([w44,w49,w61,w72,w91,w93,w104],[8,42,2,26,14,15,4,10,27,39,7,6,13,18,16,417,304,300,415,273,411,412,176,355,0]),([w44,w61,w72,w75,w93,w104],[6,10,27,18,28,16,26,15,5,14,8,9,65,238,415,427,0]),([w44,w61,w72,w75,w91,w93,w104],[8,2,14,42,4,15,27,26,35,238,427,415,0]),([w13,w44,w54,w72,w91,w93,w104],[8,42,14,25,23,27,11,16,6,2,13,1,7,36,66,18,355,427,431,273,408,444,0]),([w44,w49,w54,w61,w72,w91,w93,w104],[5,4,11,2,20,10,27,1,14,7,3,84,51,60,29,273,425,446,204,447,415,0]),([w23,w44,w61,w72,w91,w93,w104],[16,3,2,27,1,12,8,39,4,6,10,11,7,36,14,421,299,448,329,304,412,411,300,355]),([w44,w61,w69,w72,w91,w93,w104],[8,3,4,27,2,1,53,9,13,12,16,42,7,10,18,456,248,412,411,300,247,0]),([w61,w67,w72,w79,w91,w93,w104],[14,8,6,2,4,11,23,26,27,20,1,16,316,297,459,322,458,0]),([w44,w49,w61,w67,w72,w91,w93,w104],[5,4,11,2,20,3,26,1,8,27,7,6,23,14,10,57,300,397,461,415,0]),([w16,w44,w61,w72,w91,w93,w104],[8,42,4,27,26,1,10,62,3,11,21,7,25,18,16,179,427,462,412,0]),([w16,w44,w61,w67,w72,w91,w93,w104],[2,11,8,4,27,23,1,20,62,3,7,10,39,57,415,468,298,0]),([w45,w61,w72,w91,w93,w104],[14,8,26,6,2,1,4,27,23,41,20,11,316,179,440,484,258,414,0]),([w44,w58,w61,w72,w91,w93,w104],[10,5,1,27,4,8,19,7,3,487,179,427,411,412]),([w44,w49,w61,w72,w87,w93,w104],[7,1,5,15,2,3,10,4,26,14,24,18,16,17,28,8,22,6,13,304,410,415,499,273,181,182,183,352,416,0]),([w44,w61,w72,w75,w87,w93,w104],[38,21,10,5,15,28,14,26,16,2,8,4,65,317,425,428,297,502,181,182,183,410]),([w13,w44,w54,w72,w87,w93,w104],[24,5,15,14,21,10,1,2,16,25,11,23,22,63,8,13,36,352,425,443,441,431,273,444,0]),([w44,w49,w54,w61,w72,w87,w93,w104],[7,5,11,1,2,4,24,10,33,3,14,84,51,29,273,446,425,204,304,410]),([w23,w44,w61,w72,w87,w93,w104],[16,17,2,3,12,1,28,5,39,4,14,19,6,10,36,8,421,299,508,348,410,181,183,182,352,509]),([w44,w49,w61,w67,w72,w87,w93,w104],[7,1,5,15,2,4,3,26,33,54,6,23,10,39,57,29,415,304,397,410,461,0]),([w16,w44,w61,w72,w87,w93,w104],[5,4,1,7,10,26,62,21,25,2,11,16,22,28,8,3,199,425,514,181,182,183,298,0]),([w16,w44,w61,w67,w72,w87,w93,w104],[7,1,2,11,23,5,4,35,26,62,6,3,17,33,10,39,57,15,29,415,465,466,468,298,0]),([0x5d0c5d0c5d0c5d0c,w44,w61,w72,w93,w104],[35,8,23,15,2,25,127,6,11,22,16,535,193,533]),([w15,w34,w44,w61,w72,w93,w104],[5,7,10,4,1,2,28,12,34,16,13,20,25,18,9,22,53,199,546,527,547,526]),([0x0c0c0c0c4c4c4c4c,w44,w61,w72,w87,w93,w104],[1,5,7,4,10,24,8,13,34,31,32,64,6,22,18,33,23,16,179,246,514,176,178,181]),([0x80808080c0c0c0c0,w44,w61,w72,w87,w93,w104],[2,34,3,7,10,5,26,4,44,32,1,88,24,14,18,6,13,22,16,258,499,260,248,178,176,181]),([0x7070707030303030,w44,w61,w72,w87,w93,w104],[17,39,8,11,19,3,2,13,88,24,16,5,1,12,22,18,32,10,14,4,245,248,508,181,247,178,176]),([w30,w44,w61,w72,w87,w93,w104],[1,5,7,4,10,26,9,24,8,21,25,32,22,18,16,3,33,28,179,514,181,176,178,258,0]),([w30,w40,w44,w61,w72,w87,w93,w104],[7,1,2,11,23,5,9,4,35,26,17,39,6,10,20,258,580,581,485,0]),([w15,w44,w52,w72,w87,w93,w104],[8,28,1,14,2,4,44,22,25,10,34,13,53,18,9,16,179,417,225,243,611]),([w44,w52,w58,w72,w87,w93,w104],[22,1,5,44,4,3,20,179,232,531,225]),([w44,w50,w61,w72,w87,w93,w104],[7,1,5,15,3,10,30,9,2,4,6,12,31,16,22,32,14,23,8,20,21,13,18,612,618,171,273,181,416,545,617,0]),([w44,w52,w61,w70,w87,w93,w104],[30,8,22,31,1,15,14,23,12,4,78,2,32,36,417,620,342,621,368,616,193,501,565,0]),([0x5504550455045504,w44,w61,w72,w93,w104],[84,5,15,7,19,10,2,16,1,6,18,11,22,193,441,625,532]),([w13,w44,w61,w70,w87,w93,w104],[30,8,36,23,15,22,12,25,31,2,21,35,3,13,32,427,193,620,621,327,507,342,657,0]),([w44,0xbabababafafafafa,w61,w72,w87,w93,w104],[8,14,1,6,2,17,39,33,12,179,316,232]),([0xa0a0a0a0e0e0e0e0,w44,w61,w72,w87,w93,w104],[7,3,1,5,4,6,32,2,10,44,34,26,16,24,18,9,8,13,22,28,14,247,197,245,176,178,181,260,664]),([w44,w61,w72,w81,w87,w93,w104],[1,5,17,4,3,2,6,9,13,12,32,16,18,8,30,7,41,14,19,179,455,176,180,181,245,0]),([w44,w61,w69,w72,w81,w87,w93,w104],[25,1,5,3,4,2,9,68,17,13,12,30,19,29,456,248,0]),([w44,w61,0xeeaeeeaeeeaeeeae,w72,w87,w93,w104],[5,15,67,24,13,2,16,1,10,25,19,28,8,95,193,354,679,180,181,182,183,353]),([w44,0xaeaeaeaeeeeeeeee,w61,w72,w87,w93,w104],[8,1,28,64,6,10,4,5,19,24,95,18,32,7,16,179,245,682,176,178,181]),([w11,w15,w44,w61,w72,w87,w93,w104],[12,1,2,4,5,34,7,10,13,31,25,6,11,27,55,46,75,9,29,245,683,684,685]),([0x88888888c8c8c8c8,w44,w61,w72,w87,w93,w104],[12,2,34,3,7,5,4,10,32,44,1,88,38,14,19,18,6,16,258,260,328,248,178,176,181]),([w26,w44,w45,w61,w72,w87,w93,w104],[12,1,2,11,26,5,9,4,6,39,7,17,23,258,693,223,583,485,0]),([w44,w61,w72,w82,w87,w93,w104],[14,8,6,2,30,19,1,15,78,4,12,7,82,316,342,172,180,181,335,0]),([w44,w61,w70,w72,w82,w87,w93,w104],[3,1,2,15,6,4,5,9,30,12,21,31,7,90,47,29,342,296,0]),([w31,w44,w61,w70,w72,w87,w93,w104],[3,1,2,32,9,21,31,4,7,15,5,30,48,33,40,20,47,29,694,342,0]),([w44,w50,w61,w70,w72,w87,w93,w104],[7,1,5,4,30,9,31,15,3,2,20,21,12,36,10,29,461,620,0]),([w14,w44,w61,w72,w87,w93,w104],[5,7,2,12,15,28,25,23,21,22,16,3,32,199,427,696,171,181,0]),([w14,w44,w61,w70,w72,w87,w93,w104],[7,1,5,15,12,2,30,9,4,35,21,31,3,29,425,697,698,695,620,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w29,w44,w61,w72,w87,0xffff0044ffff0044,w104],[4,12,8,52,13,1,6,7,24,3,137,61,10,25,62,206,208,207]),([w27,w44,w61,w72,w87,w93,w104],[12,2,11,6,8,1,13,4,9,7,31,15,25,10,38,19,16,24,35,17,52,18,274,217,190,181,176,273,275,276,0]),([w27,w29,w44,w61,w72,w87,w93,w104],[12,1,2,11,13,9,31,15,6,7,35,61,27,10,5,46,45,29,277,278,279]),([w0,w61,w72,w84,w91,w93,w104],[5,1,14,53,12,20,2,41,19,27,44,69,300,316,315,313,312]),([w33,w44,w59,w61,w72,w87,w93,w104],[1,2,32,6,9,31,4,7,12,24,15,47,5,17,13,40,3,29,273,174,0]),([w44,w61,w72,w91,w93,w105],[5,1,4,27,10,8,21,20,45,58,18,7,15,160,16,174,437,414,438,440,436]),([w44,0xc0c0c4c4c0c0c4c4,w72,w87,w93,w104],[3,38,5,15,13,30,26,14,1,9,8,193,173,225,560]),([w44,w52,w59,w72,w87,w93,w104],[22,18,5,6,10,3,15,24,1,2,32,125,31,29,199,232,279,416,0]),([w44,w61,w72,w88,w93,w105],[5,7,4,1,35,10,9,8,21,49,162,174,630,193,192])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w28,w37,w44,w61,w72,w87,w93,w104],[13,1,2,11,9,8,43,26,3,7,22,48,33,20,36,46,289,700,587])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w29,w44,w61,w72,w87,w100,w104],[1,86,8,52,13,4,17,6,9,35,3,61,216,208,209]),([w44,w61,w72,w84,w87,w100,w104],[1,4,8,17,3,6,30,12,9,7,331,316,256,332]),([w33,w44,w61,w72,w87,w100,w104],[1,14,8,28,21,4,22,12,9,17,13,40,216,357,359]),([w34,w44,w61,w72,w100,w104],[6,12,2,4,3,5,13,9,1,7,86,20,54,58,527,549,526,256,257]),([w44,w61,w72,w87,w100,w106],[6,12,2,3,5,13,55,4,106,1,10,441,216,564,523,256]),([w44,w52,w61,w72,w87,w100,w104],[1,7,4,8,44,3,10,54,6,13,37,136,216,417,225]),([w13,w44,w61,w72,w87,w100,w104],[28,25,8,86,22,1,9,3,33,363,427,255,505,257,252,523]),([w37,w44,w61,w68,w72,w87,w93],[3,1,2,4,7,11,13,16,29,9,6,10,12,24,21,17,45,32,113,253,688,243,680,190,251,601])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w28,w44,w61,w72,w87,w93,w104],[1,4,13,7,26,9,2,32,3,6,43,12,24,5,17,52,21,25,288,217,190,176,178,290,289,275,0]),([w32,w44,w61,w72,w87,w93,w104],[3,1,11,2,7,13,14,9,24,5,19,16,32,41,10,28,401,346,172,176,178,256,0]),([w33,w44,w60,w61,w72,w87,w93,w104],[1,5,4,3,9,43,7,12,95,17,13,40,20,55,6,19,60,402,288,378,403,0]),([w44,w60,w61,w72,w91,w93,w104],[26,4,20,3,1,10,5,9,27,12,7,114,6,2,43,490,493,290,301,412,402,494,0]),([w44,w51,w61,w72,w87,w93,w104],[22,1,5,13,30,9,3,10,20,4,6,326,531,288,171,623,293,0]),([0x888888888888cccc,w44,w61,w72,w87,w93,w104],[11,10,19,34,7,14,5,21,24,2,32,1,4,9,3,52,8,401,217,178,176,647,702]),([0xa0a0a0a0a0a0f0f0,w44,w61,w72,w87,w93,w104],[11,6,39,26,7,10,5,2,9,4,17,3,24,1,14,32,13,28,8,289,172,346,178,176,689,703,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w29,w44,w60,w72,w87,w93,w104],[13,3,1,7,12,5,4,9,6,43,17,27,25,263,288,290,291,292,0]),([w33,w44,w61,w72,w87,0xffff5050ffff0000,w104],[1,14,8,28,21,4,22,12,9,17,13,40,19,216,357,359]),([w35,w44,w60,w61,w72,w87,w93],[1,13,4,7,5,3,26,11,9,17,24,55,43,8,46,32,10,604,290,602,603,588,402,605,606,0]),([w37,w44,w52,w61,w72,w87,w93,w104],[1,2,8,11,16,10,3,7,18,44,14,34,22,20,6,13,37,87,59,173,289,0]),([w13,w44,w60,w72,w87,w93,w104],[5,24,3,10,1,17,9,6,402,534,288,660]),([w44,w61,w72,w83,w87,w93,w104],[3,1,4,30,13,32,12,6,5,2,41,9,14,7,19,8,293,343,496,172,176,345,0]),([0x0c0c0c0c0c0ccccc,w44,w61,w72,w87,w93,w104],[5,24,13,34,17,10,4,1,43,3,2,49,25,9,401,534,613,642,648]),([w44,w61,w72,0xfafaaaaafafafafa,w87,w93,w104],[1,3,12,4,17,26,6,5,2,11,232,293,316,711])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w44,w61,0xf0f00050f0f00050,w72,w91,w93,w104],[16,3,27,5,1,78,6,13,19,11,4,7,42,14,2,421,491,412,329,310,414,413]),([w44,w61,w72,w87,w90,w93,w104],[8,4,1,38,2,3,6,11,10,26,28,16,12,14,199,477,182,183,468]),([w40,w44,w61,w72,w87,w93,0xffffa0a0fffff0f0,w104],[7,3,1,4,6,11,17,39,2,26,23,31,12,20,59,5,581,582]),([w44,w61,w72,w77,w88,w104],[4,5,7,1,8,28,23,15,25,9,33,49,174,628,627,629]),([w44,w61,w72,w77,w87,w105],[1,5,7,4,8,10,24,15,21,9,33,49,174,644,579,645]),([w44,w61,w72,w77,w78,w87],[1,5,7,4,8,30,3,15,24,25,23,9,49,174,646,642,629])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([0xaaaaa0a0fffff0f0,w44,w61,w72,w87,w93,w104],[2,6,3,28,26,1,10,34,17,8,15,24,4,11,31,258,218]),([w44,w61,w72,w78,w87,w94],[1,5,7,4,8,15,24,23,30,25,9,174,639,192,434]),([w44,w51,w61,w71,w72,w87,w93,w104],[7,1,5,4,30,9,43,3,20,10,89,13,293,706,707,225,613])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w44,w61,w72,0xfafafafafafa0000,w87,w93,w104],[3,5,24,6,1,9,13,12,41,326,339,343,332]),([w33,w44,w61,w71,w87,w93,w104],[3,5,24,13,47,1,22,9,33,89,4,131,43,19,401,396,238,0]),([w35,w44,w61,w71,w72,w87,w93],[3,4,1,7,5,14,11,13,9,24,41,54,43,8,45,32,89,401,607,608,609,610,0]),([w44,w52,w61,w71,w87,w93,w104],[41,5,1,10,24,4,13,3,9,6,326,531,225,293,0]),([w44,w61,w72,0xf3f3f3f3f3f30000,w87,w93,w104],[24,3,76,1,22,9,13,16,10,33,2,238,534,623,659]),([w13,w44,w61,w71,w87,w93,w104],[5,24,21,41,1,9,13,10,3,12,238,534,623,293,661]),([w44,w61,w69,w72,w87,w101,w104],[3,17,7,25,13,1,2,9,12,5,4,68,456,674,672,673,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w7,w25,w44,w61,w72,w87,w93,w104],[1,7,3,12,9,2,16,28,19,31,14,43,8,11,44,21,13,40,20,36,56,99,182,187]),([w7,w29,w44,w52,w72,w87,w93,w104],[1,3,7,6,10,31,9,2,8,11,37,73,33,27,16,99,232,227]),([w44,w61,w72,w84,w87,0xfffffafaffff0000,w104],[1,4,8,17,3,6,30,12,9,7,331,316,256,332]),([w7,w33,w44,w52,w61,w87,w93,w104],[1,10,7,12,3,9,19,28,2,14,31,16,8,11,33,37,87,74,20,36,5,99,379,372]),([w44,0xcccc0044cccc0044,w61,w72,w91,w93,w104],[4,13,1,27,11,3,25,12,5,78,42,26,7,6,2,109,490,420,301,489,412]),([w3,w35,w44,w52,w72,w87,w93,w104],[1,3,5,6,10,88,9,7,8,14,23,48,37,2,28,15,33,20,49,11,90,13,56,589])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_G7x15 : List StP := [([w3,w44,w61,w67,w72,w91,w93,w104],[4,11,27,5,6,23,26,1,8,3,2,7,56,13,301,412,0]),([w3,w44,w52,w72,w87,w91,w93,w104],[11,3,5,6,10,4,38,8,14,23,21,15,123,2,13,1,341,173,418,0]),([w3,w44,w61,w67,w72,w87,w93,w104],[7,1,4,23,11,5,6,26,35,8,3,2,17,33,20,49,21,56,13,39,57,15,388,181,178,397,512,513,0]),([w3,w40,w44,w61,w72,w87,w93,w104],[7,1,4,23,11,34,5,26,35,17,88,6,3,2,13,20,49,56,60,59,29,181,388]),([w3,w44,w61,w72,w80,w87,w93,w104],[12,1,4,82,13,11,9,5,21,30,6,3,2,7,10,56,60,29,181,388,452])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
noncomputable def stop_G7x16 : List StP := [([w33,w44,w56,w61,w72,w87,w93,w104],[1,2,4,14,5,43,34,7,64,35,12,31,19,17,13,40,20,55,3,9,187,288]),([w44,w61,w72,w87,w98,w106],[6,12,2,3,5,13,1,55,4,106,93,9,441,566,564,215,567])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x16_ok : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
noncomputable def stop_G7x17 : List StP := [([w44,w61,w72,w84,w87,w98,w104],[1,4,8,17,3,6,30,12,9,7,331,316,215,332]),([w33,w44,w61,w72,w87,w98,w104],[109,8,28,19,31,3,1,4,9,7,93,21,17,357,215,378,359,331]),([w44,w61,w67,w72,w91,w93,w99,w104],[3,4,11,6,20,2,26,1,7,14,12,18,57,5,470,468,458,469,0]),([w44,w61,w72,w90,w91,w93,w104],[14,8,42,6,4,27,15,26,12,7,179,478,468]),([w44,w61,w67,w72,w87,w93,w99,w104],[7,1,15,3,6,4,26,2,22,23,41,33,20,31,54,12,18,57,5,16,517,468,469,181,518]),([w34,w44,w61,w72,w98,w104],[10,4,8,1,7,9,2,19,20,6,3,17,55,93,544,215,395,526,527]),([w35,w44,w61,w72,w87,w94,w104],[8,64,9,23,6,7,24,147,18,11,2,5,28,32,174,503,588,593,433,430]),([w44,w61,w72,w78,w87,w94,w104],[25,8,30,1,23,9,2,50,434,174,192,639])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x17_ok : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
noncomputable def stop_G7x18 : List StP := [([w5,w44,w54,w61,w72,w91,w93,w104],[4,11,20,5,12,14,1,27,10,13,2,7,3,50,18,29,301,412,356,432]),([w4,w44,w61,w67,w72,w91,w93,w104],[3,4,11,20,5,25,26,1,8,2,7,121,14,6,12,57,86,310,458,397,468,471,0]),([w4,w44,w61,w67,w72,w87,w93,w104],[7,3,1,4,25,11,5,26,8,2,41,33,20,49,6,12,18,57,86,15,471,397,320,468,519,520,181]),([w44,w61,w72,w77,w78,w87,w104],[25,8,30,1,23,9,2,13,22,629,174,642,646])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x18_ok : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
noncomputable def stop_G7x19 : List StP := [([w44,w61,w72,w91,w94,w104],[1,4,5,27,10,11,21,23,8,9,50,7,2,42,25,174,432,412,434,430,0]),([w44,w61,w72,w87,w91,w94,w104],[5,21,15,38,10,16,25,50,2,63,8,23,11,1,193,433,412,432,503,504,0]),([w34,w44,w61,w72,w94,w104],[5,7,4,1,9,10,28,20,6,25,105,8,193,536,526,429]),([w44,w52,w72,w87,w94,w104],[7,1,3,4,28,9,21,116,20,50,25,98,14,173,225,174,193]),([w44,w61,w72,w88,w94,w104],[4,1,7,5,28,8,15,23,25,9,174,626,192,434]),([w44,w61,w72,w74,w94,w104],[4,1,7,5,28,10,9,8,21,27,25,105,174,633,192,430]),([w44,w61,w68,w72,w87,w94,w104],[30,25,8,1,9,7,10,4,105,434,174,253,639,327]),([w44,w61,w72,w87,w94,w105],[1,5,7,4,24,8,10,15,21,9,174,640,192,641])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x19_ok : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
noncomputable def stop_G7x20 : List StP := [([w29,w44,w61,w68,w72,w87,w93,w109],[1,12,29,9,7,6,13,16,4,43,22,35,3,61,27,10,25,103,11,18,2,249,253,252,210,0]),([w40,w44,w61,w72,w87,w93,w109],[7,3,1,6,26,34,16,4,32,17,29,24,169,43,582,584,581,182,287]),([w44,w61,w72,w80,w87,w93,w109],[6,3,1,13,9,12,30,29,11,16,4,43,10,238,441,681,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x20_ok : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
noncomputable def stop_G7x21 : List StP := [([w7,w44,w45,w61,w72,w87,w93],[14,2,5,1,6,26,11,16,17,9,43,4,12,29,7,44,39,87,238,316,183])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x21_ok : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
noncomputable def stop_G7x22 : List StP := [([w25,w44,w61,w72,w87,w93,w104,w109],[1,7,3,12,9,8,16,6,43,22,19,44,21,13,40,20,55,18,29,2,11,181,179,180,0]),([w29,w44,w52,w72,w87,w93,w104,w109],[1,3,7,6,10,9,8,16,14,22,25,48,37,73,33,27,55,13,87,18,29,2,11,173,227,225,226,0]),([w29,w44,w61,w71,w72,w87,w93,w104],[1,5,4,13,43,9,7,6,41,35,3,61,27,55,25,12,18,2,89,293,175,252,256,0]),([w61,w72,w84,w91,w93,w104,w109],[1,14,6,8,19,42,30,3,20,12,27,69,301,316,313,0]),([w44,w61,w71,w84,w87,w93,w104],[3,5,33,1,6,9,13,7,10,326,339,343,332,344,0]),([w33,w44,w52,w61,w87,w93,w104,w109],[1,12,3,10,7,9,8,28,14,19,16,33,37,87,74,20,22,36,18,29,2,11,378,368,174,173,0]),([w44,w52,w61,w72,w91,w93,w104,w109],[20,1,9,8,16,10,3,27,7,114,6,13,37,14,87,18,2,301,412,418,424,0]),([w44,w61,w71,w72,w91,w93,w104],[14,42,4,1,27,13,5,9,7,43,12,2,89,401,498,343,408,497,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x22_ok : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
noncomputable def stop_G7x23 : List StP := [([w3,w33,w44,w52,w87,w93,w104],[18,16,21,10,22,11,19,23,9,24,1,15,28,370,369,173,371]),([w3,w44,w52,w72,w91,w93,w104],[4,27,1,5,3,11,6,10,8,14,42,23,9,37,2,7,13,56,53,301,371,418,419,0]),([w3,w44,w54,w72,w91,w93,w104],[16,27,10,14,8,6,12,26,11,1,2,4,7,34,56,39,421,452,450,431,301,0]),([w3,w44,w54,w72,w87,w93,w104],[22,16,12,6,1,14,5,10,4,11,19,8,84,2,17,63,56,53,39,421,450,431,180,511,0]),([w3,w34,w44,w52,w72,w93,w104],[11,34,35,4,1,44,14,8,6,10,21,23,15,3,9,28,53,37,20,529,525,371,202,530,419]),([w35,w44,w52,w61,w72,w87,w93,w109],[9,8,1,7,16,11,44,43,10,3,22,55,87,29,15,20,6,13,37,14,18,2,588,589,592,0]),([w20,w44,w61,w69,w72,w87,w104],[3,17,22,25,2,5,12,1,9,13,4,68,456,676,672,255,675,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x23_ok : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G7x0) (BN (BL stop_G7x1) (BL stop_G7x2))) (BN (BN (BL stop_G7x3) (BL stop_G7x4)) (BN (BL stop_G7x5) (BL stop_G7x6)))) (BL stop_G7x7)) (BN (BN (BL stop_G7x8) (BL stop_G7x9)) (BL stop_G7x10))) (BN (BN (BN (BL stop_G7x11) (BL stop_G7x12)) (BN (BN (BL stop_G7x13) (BL stop_G7x14)) (BL stop_G7x15))) (BN (BN (BN (BL stop_G7x16) (BL stop_G7x17)) (BN (BL stop_G7x18) (BL stop_G7x19))) (BN (BL stop_G7x20) (BN (BN (BL stop_G7x21) (BL stop_G7x22)) (BL stop_G7x23))))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x1_ok) (LL stop_B stop_W stop_I6 stop_G7x2_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x3_ok) (LL stop_B stop_W stop_I6 stop_G7x4_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x5_ok) (LL stop_B stop_W stop_I6 stop_G7x6_ok)))) (LL stop_B stop_W stop_I6 stop_G7x7_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x8_ok) (LL stop_B stop_W stop_I6 stop_G7x9_ok)) (LL stop_B stop_W stop_I6 stop_G7x10_ok))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x11_ok) (LL stop_B stop_W stop_I6 stop_G7x12_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x13_ok) (LL stop_B stop_W stop_I6 stop_G7x14_ok)) (LL stop_B stop_W stop_I6 stop_G7x15_ok))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x16_ok) (LL stop_B stop_W stop_I6 stop_G7x17_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x18_ok) (LL stop_B stop_W stop_I6 stop_G7x19_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x20_ok) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x21_ok) (LL stop_B stop_W stop_I6 stop_G7x22_ok)) (LL stop_B stop_W stop_I6 stop_G7x23_ok))))))
noncomputable def stop_G8x0 : List StP := [([w21,w34,w44,w61,w72,w93,w104],[8,14,28,9,6,1,18,22,19,4,20,12,13,11,45,16,199,527,552,550,526,524,0]),([w44,w52,w61,w72,w87,w93,w104,w106],[1,5,52,8,10,30,3,14,63,11,7,6,23,32,179,232,246,561,562,407,416]),([w13,w44,w61,w72,w87,w93,w104,w106],[5,1,30,21,10,2,63,11,6,3,7,23,32,238,507,214,441,561,223,563,246,442,425]),([w44,w61,w72,0xf5f5f5f5f0f0f0f0,w87,w93,w104],[7,8,14,1,6,11,3,26,5,22,15,23,4,18,16,173,441,482,180,181]),([w35,w44,w52,w61,w72,w87,w93,w104],[1,8,7,14,23,9,44,11,5,24,22,18,28,3,10,6,13,37,32,179,500,589,416,407,225,585,586,588,183,0]),([w44,w46,w61,w72,w87,w93,w104],[3,2,1,4,19,17,8,30,9,7,10,5,14,341,479,326,182,183,0]),([w44,0xafafafafaaaaaaaa,w61,w72,w87,w93,w104],[14,19,8,52,10,11,28,3,1,6,15,18,16,179,441,176,181,180]),([w44,w61,w72,w89,w93,w104],[7,6,12,2,11,14,8,16,13,1,22,10,133,18,178,326,182,179,238,0]),([0x0f0f0f0f0f000f00,w44,w61,w72,w87,w93,w104],[3,5,24,22,39,12,6,11,4,51,18,16,174,550,183,173,699,182,181])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w29,w44,w61,w72,w87,w93,w103,w104],[10,16,38,67,18,19,5,31,52,4,35,3,61,17,25,2,76,200,268,203,192,266,267,0]),([w29,w44,w61,w72,w87,w93,w104,w108],[12,2,8,7,6,32,13,9,31,15,25,17,38,10,19,1,208,269,270,201,193,271,272,211,175,174,210,209,0]),([w10,w29,w44,w61,w72,w87,w93,w104],[13,31,38,67,8,10,1,17,34,25,9,11,32,18,70,263,212,282,281,193,283,284,0]),([w44,w61,w72,w84,w87,w93,w104,w108],[8,6,14,12,2,17,15,19,7,9,41,128,1,199,316,270,335,176,271,272,330,332,0]),([w10,w44,w61,w72,w84,w87,w93,w104],[5,3,17,47,6,41,19,9,7,15,199,339,282,296,334,283,284]),([w33,w44,w61,w72,w87,w93,w103,w104],[3,22,47,15,4,5,28,31,14,76,17,13,18,40,19,2,238,398,351,264,266,267,0]),([w33,w44,w61,w72,w87,w93,w104,w108],[2,6,14,8,7,12,32,9,21,31,19,15,35,22,1,357,270,321,193,361,269,271,272,174,349,360,359,0]),([w10,w33,w44,w61,w72,w87,w93,w104],[3,31,24,47,8,21,1,22,34,19,9,32,18,70,396,362,282,193,281,283,284,0]),([w44,w61,w72,w91,w93,w104,w107],[14,42,8,27,26,1,3,6,5,15,16,19,7,23,18,4,179,441,483,412]),([w6,w44,w61,w72,w91,w93,w104],[42,14,26,11,6,4,8,3,13,10,18,27,12,1,22,441,412,492,205,238,411,0]),([w44,w61,0xf0f0a0a0f0f0a0a0,w72,w87,w93,w104],[6,7,18,16,13,5,2,26,41,15,3,24,9,54,8,238,200,542,178,182]),([0x0f0f0a0a0f0f0a0a,w44,w61,w72,w87,w93,w104],[22,1,4,3,30,13,9,2,5,27,14,26,173,181,193,559,183,182,521,172,178,176,0]),([0x0f0f0f0f0a0a0a0a,w44,w61,w72,w87,w93,w104],[8,28,1,3,6,5,11,13,14,63,41,18,4,15,10,16,173,183,552,575,576,521,178,176,181]),([w13,w35,w44,w61,w72,w87,w93,w104],[8,7,64,23,9,24,1,2,11,5,3,28,6,10,33,32,238,506,220,441,585,587,183,425,442,0]),([w44,w52,w61,w72,w87,w93,w103,w104],[22,16,10,18,3,5,113,11,28,23,6,13,37,14,2,76,326,373,416,265,266,267,0]),([w44,w52,w61,w72,w87,w93,w104,w108],[7,8,14,23,2,15,22,32,9,6,13,37,1,199,417,619,565,501,270,195,176,225,0]),([w10,w44,w52,w61,w72,w87,w93,w104],[5,7,3,10,2,22,15,9,32,6,13,37,199,531,416,500,615,622,282,0]),([w13,w44,w61,w72,w87,w93,w104,w108],[35,8,2,6,23,15,22,25,32,3,9,21,1,427,193,269,223,656,270,407,271,194,507,505,0]),([w10,w13,w44,w61,w72,w87,w93,w104],[24,5,21,10,25,2,22,15,9,3,32,534,193,425,281,506,542,283,282,658,0]),([0x5555505055555050,w44,w61,w72,w87,w93,w104],[1,4,3,7,19,10,2,15,24,21,9,31,11,179,181,542,178,182,360]),([0x5555555550505050,w44,w61,w72,w87,w93,w104],[1,5,3,12,7,21,26,2,11,24,18,15,22,16,179,183,357,690,180,181]),([w36,w44,w61,w72,w87,w93,w104],[6,12,2,11,14,8,9,7,19,10,17,274,441,223,276,655,585,183,190,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w13,w44,w61,w72,w87,w93,w104,w105],[5,7,21,1,10,24,9,14,2,534,174,192,599,427,223,187,0]),([w13,w44,w61,w72,w78,w87,w93,w104],[25,8,30,1,23,9,35,3,2,427,174,243,192,599,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w44,w61,w72,0xfafafafa00000000,w84,w87,w93,w104],[8,1,25,30,3,4,9,19,7,122,316,173,192,244,340,0]),([w2,w44,w61,w72,w84,w87,w93,w104],[5,1,17,6,3,12,2,4,18,28,9,339,173,340,192,244,0]),([w44,w57,w61,w72,w87,w93,w106],[10,18,55,3,6,12,5,2,30,11,1,46,15,4,68,232,441,219,0]),([w44,w61,w68,w72,w87,w93,w106],[25,12,2,5,30,3,13,4,55,1,11,10,59,441,179,223,244,571,183,253,0]),([w1,w21,w44,w61,w72,w87,w93],[14,8,28,11,6,2,1,4,7,68,134,45,34,174,441,192,183,599,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_G8x4 : List StP := [([w25,w44,w61,w72,w87,w93,w104],[1,5,4,7,3,8,6,10,19,15,24,22,28,18,9,16,44,21,13,14,179,177,185,178,181,182,183,0]),([w44,w61,w72,0xf4f4f4f4f4f4f4f4,w87,w93,w104],[38,1,4,5,30,9,8,21,13,37,25,12,26,192,189,193,188,182,183]),([0x0404040404040404,w44,w61,w72,w87,w93,w104],[38,21,10,16,19,18,30,9,35,3,13,2,25,8,192,193,196,194,183,182,178,176,181,180]),([w44,w48,w61,w72,w87,w93,w104],[7,18,16,3,6,2,139,13,17,15,24,28,9,5,12,14,8,179,200,198,178,183,182,0]),([0x0044004400440044,w29,w44,w61,w72,w87,w93,w104],[26,8,11,12,25,7,62,1,2,24,3,61,10,15,179,208,200,202,204,0]),([w29,w44,w52,w72,w87,w93,w104],[1,5,4,7,3,8,6,10,38,15,14,52,25,23,18,9,16,48,37,73,33,13,67,179,226,224,195,225,0]),([w9,w29,w44,w61,w72,w87,w93,w104],[5,4,38,1,47,6,15,13,31,7,11,16,2,52,25,8,12,39,3,10,51,77,199,203,233,234,235,236,237]),([w29,w44,w61,w68,w72,w87,w93,w104],[8,12,1,52,4,13,25,9,7,35,3,6,61,10,19,18,179,208,210,252,253,209,0]),([w1,w29,w44,w61,w72,w87,w93,w104],[5,18,23,17,4,2,26,38,6,13,1,3,179,232,263,0]),([w33,w61,w72,w84,w87,w93,w104],[3,1,5,4,9,8,17,33,30,12,7,14,40,19,28,174,173,193,192,180]),([w61,w72,w84,w91,w93,w104],[3,17,5,4,12,27,6,2,42,14,1,8,19,11,41,30,16,69,301,316,171,176,0]),([w61,w72,w84,w87,w91,w93,w104],[14,8,6,4,15,12,38,24,17,13,33,19,20,1,41,16,199,316,176]),([w44,w52,w61,w84,w87,w93,w104],[5,4,1,33,3,30,10,9,8,12,7,141,36,13,19,37,14,23,199,326,195,0]),([w13,w44,w61,w84,w87,w93,w104],[5,4,1,12,72,19,10,30,9,8,3,85,21,7,97,23,193,196,192,194,0]),([w44,0xc8c8c8c8c8c8c8c8,w61,w72,w87,w93,w104],[38,1,4,5,12,30,9,8,3,10,6,14,19,326,199,195,182,183]),([w44,w61,w68,w72,w84,w87,w93,w104],[8,1,25,30,3,4,9,12,7,122,19,316,173,192,244,340,0]),([w1,w44,w61,w72,w84,w87,w93,w104],[5,1,17,6,3,2,4,18,12,19,7,9,339,173,340,192,244,0]),([w38,w44,w61,w72,w87,w93,w104],[5,10,11,2,1,17,15,21,19,24,64,9,8,3,28,238,349,348,178,176,183,182,0]),([0x0050005000500050,w33,w44,w61,w72,w87,w93,w104],[14,8,11,7,1,68,19,2,13,48,40,15,179,357,238,193,320,0]),([0x5050505000000000,w33,w44,w61,w72,w87,w93,w104],[64,1,8,28,3,9,22,4,17,13,12,40,179,357,238,340,0]),([0x0000000050505050,w33,w44,w61,w72,w87,w93,w104],[1,5,3,7,21,18,12,24,2,11,31,30,26,6,40,32,179,361,238,357,244,321,366,0]),([w33,w44,w52,w61,w87,w93,w104],[1,5,4,7,10,8,12,3,15,24,23,22,28,19,14,18,9,16,33,37,74,36,47,179,374,367,195,0]),([w13,w33,w44,w61,w87,w93,w104],[36,2,11,1,7,12,31,19,15,24,47,10,23,97,9,8,13,3,33,21,28,238,349,380,0]),([w8,w33,w44,w61,w72,w87,w93,w104],[5,15,7,47,3,4,31,21,19,16,22,28,8,34,1,66,108,382,351,383,193,384,385,386,387]),([w9,w33,w44,w61,w72,w87,w93,w104],[5,4,3,24,6,16,31,2,11,21,47,22,28,77,8,12,39,13,1,14,85,199,351,233,234,235,236,237]),([w33,w44,w61,w68,w72,w87,w93,w104],[25,8,1,28,9,3,4,17,13,2,12,40,19,179,357,238,340,0]),([w1,w33,w44,w61,w72,w87,w93,w104],[21,5,1,24,3,4,39,2,7,12,17,26,19,167,9,179,396,238,244,0]),([w44,w52,w61,w72,w91,w93,w104],[5,1,4,20,8,3,10,11,27,14,23,18,9,16,7,42,6,13,37,179,417,418,195,407,412,414,0]),([w13,w44,w61,w72,w91,w93,w104],[2,6,10,8,1,27,4,11,42,23,9,3,7,25,238,408,427,441,411,414,442,0]),([w44,w54,w61,w72,w91,w93,w104],[26,8,12,2,4,27,11,14,1,18,7,10,16,441,408,204,421,179,411,412,0]),([w44,w61,w67,w72,w91,w93,w104],[14,8,42,6,2,15,4,26,23,27,7,1,16,441,320,179,238,412,176,0]),([w18,w44,w61,w72,w91,w93,w104],[14,42,8,26,6,11,16,3,5,27,1,17,23,39,18,179,441,171,176,412,411,0]),([w1,w44,w61,w72,w91,w93,w104],[14,8,42,6,2,26,1,27,23,19,18,7,441,414,179,340,488,440,412,0]),([w44,w52,w61,w72,w87,w91,w93,w104],[5,4,38,14,23,63,8,16,3,10,6,13,37,199,416,195,418,176,412,413,414,225,500,501,0]),([w13,w44,w61,w72,w87,w91,w93,w104],[5,21,15,24,10,16,25,38,23,2,8,11,63,3,193,425,408,194,186,445,441,412,411,505,506,507,0]),([w44,w54,w61,w72,w87,w93,w104],[19,8,2,10,11,7,4,1,18,14,15,441,204,408,510,449,199,273,0]),([w44,w61,w67,w72,w87,w93,w104],[28,14,8,6,2,15,4,26,23,22,33,16,441,320,199,397,341,181,0]),([w18,w44,w61,w72,w87,w93,w104],[8,14,24,41,4,6,3,39,5,26,1,11,15,23,18,16,173,441,473,521,181,183]),([w34,w44,w52,w61,w72,w93,w104],[5,7,4,1,9,14,23,16,22,28,8,20,3,10,18,6,37,199,195,525,510,527,528,0]),([w13,w34,w44,w61,w72,w93,w104],[35,2,21,1,23,10,25,8,9,28,3,20,71,341,202,194,186,524,527,0]),([w34,w44,w61,w68,w72,w93,w104],[3,5,7,13,6,2,30,9,10,1,25,20,18,186,527,244,199,542,548,524,0]),([w44,w52,w61,w72,w87,w93,w97,w104],[18,16,22,10,82,2,15,23,9,3,1,38,4,14,49,5,200,225,192,555,556,557,558]),([w9,w44,w61,w72,w87,w93,w97,w104],[3,38,15,13,4,1,95,52,14,12,10,77,5,341,238,235,556]),([w44,w61,w68,w72,w87,w93,w97,w104],[6,1,22,13,25,9,82,3,38,2,12,49,7,5,238,259,557,253,556,555]),([w44,w61,0xf0f0f0f0a0a0a0a0,w72,w87,w93,w104],[6,2,9,4,3,7,5,32,13,30,1,24,10,29,246,223,179,572,573,574,183,0]),([w40,w44,w61,w72,w87,w93,w104],[28,14,8,6,2,1,11,17,26,23,18,4,22,59,441,340,179,238,258,181,0]),([w1,w35,w44,w61,w72,w87,w93],[14,8,7,6,2,1,11,45,23,4,17,9,35,441,340,179,183,223,601,588,0]),([w44,w61,w64,w72,w87,w93,w104],[5,4,1,9,6,12,82,44,8,7,14,19,199,195,326,182,183,0]),([w13,w44,w52,w72,w87,w93,w104],[35,1,5,4,3,14,28,9,8,37,2,21,10,20,36,25,23,173,193,174,192,180,0]),([w44,0xc0c0c0c000000000,w52,w61,w72,w87,w93,w104],[30,8,1,22,4,9,3,10,6,13,37,179,417,326,599,0]),([0x00000000c0c0c0c0,w44,w52,w61,w72,w87,w93,w104],[44,5,1,22,4,34,2,3,10,20,25,19,37,18,9,16,179,531,614,243,565,225,0]),([w44,w52,w61,w68,w72,w87,w93,w104],[30,8,1,22,4,9,3,10,6,13,37,23,179,417,326,599,0]),([w1,w44,w52,w61,w72,w87,w93,w104],[17,5,1,4,24,39,2,3,10,23,6,19,135,9,179,531,326,243,0]),([w44,w47,w61,w72,w87,w93,w104],[6,10,19,11,5,2,1,35,15,24,25,9,8,21,28,238,349,341,178,176,183,182,0]),([w44,w61,w72,w88,w93,w104],[25,23,8,7,2,15,11,85,127,17,22,84,6,1,4,18,16,441,624,238,0]),([w13,w44,w61,w72,w88,w93,w104],[35,4,5,1,22,8,15,23,28,25,9,84,174,192,624,427,442,441,0]),([w13,w44,w61,w72,w74,w93,w104],[35,4,5,1,38,10,28,9,8,14,21,25,23,174,192,638,442,186,624,184,0]),([w13,w44,w61,w68,w72,w87,w93,w104],[25,30,8,1,22,9,35,3,4,10,23,427,174,243,192,599,250,252,183,0]),([w1,w13,w44,w61,w72,w87,w93,w104],[17,5,21,1,24,2,4,34,10,3,23,9,534,174,192,599,441,243,223,262]),([0x30303030f0f0f0f0,w44,w61,w72,w87,w93,w104],[3,1,5,17,2,4,6,24,16,39,26,19,58,9,543,179,441,0]),([w44,w61,w69,w72,w87,w93,w104],[3,24,5,17,13,1,53,12,9,2,16,186,243,179,223,672,245,181,180,0]),([0x5550555055505550,w44,w61,w72,w87,w93,w104],[14,19,8,28,10,11,22,3,39,6,15,18,16,179,441,524,181]),([w44,0xccc0ccc0ccc0ccc0,w61,w72,w87,w93,w104],[28,8,23,14,13,1,22,4,15,179,441,326]),([w44,0xaafaaafaaafaaafa,w61,w72,w87,w93,w104],[12,2,8,11,4,17,44,10,1,341,274,441,321]),([w44,0xcc0ccc0ccc0ccc0c,w61,w72,w87,w93,w104],[23,8,28,15,2,25,31,7,47,11,341,441,624,354,0]),([w44,w61,w72,w80,w87,w93,w104],[19,6,2,4,14,8,30,9,10,1,82,11,18,246,441,179,238,340,181,0]),([w15,w44,w61,w72,w87,w93,w104],[28,23,8,2,17,1,4,64,34,12,53,9,16,441,243,179,259,648,245,0]),([w44,w61,w68,w72,w87,w93,w107],[30,25,1,5,22,3,2,9,16,15,75,4,96,19,174,441,192,686,0]),([w44,w45,w61,w72,w87,w93,w104],[6,2,12,1,11,3,5,34,17,4,23,44,32,340,183,179,316,223,583,486,258,0]),([w44,w58,w61,w72,w87,w93,w104],[10,22,18,5,21,19,17,2,4,6,1,20,232,186,179,427,181,180,0]),([w44,w61,w70,w72,w87,w93,w104],[30,14,8,22,21,31,1,15,12,4,78,6,2,32,441,199,342,621,223,250,183,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
noncomputable def stop_G8x5 : List StP := [([0x4444444400000000,w29,w44,w61,w72,w87,w93,w104],[26,8,1,52,10,9,17,4,6,35,3,61,25,18,16,179,208,213,210,214,209,217,218,0]),([0x0000000044444444,w29,w44,w61,w72,w87,w93,w104],[1,5,12,13,7,6,2,11,38,34,31,18,28,14,61,10,25,32,16,179,211,208,219,220,201,209,210,221,222,223]),([w44,w57,w61,w72,w84,w87,w93,w104],[8,1,30,3,6,4,19,9,41,12,7,14,18,16,316,173,219,232,330,332,333,0]),([w0,w44,w61,w72,w84,w87,w93,w104],[5,1,17,12,2,14,4,53,34,44,3,19,7,41,18,9,16,339,173,213,332,330,337,338,0]),([w33,w44,w57,w61,w72,w87,w93,w104],[8,1,28,3,21,4,22,19,9,17,13,12,40,14,18,16,179,357,232,360,333,359,0]),([w0,w33,w44,w61,w72,w87,w93,w104],[5,1,24,12,14,4,2,64,34,22,3,19,17,13,40,53,18,9,16,179,396,359,360,337,338,0]),([w0,w44,w61,w72,w91,w93,w104],[26,8,42,2,14,53,12,34,20,1,7,441,414,213,408,440,457,174,412,0]),([w34,w44,w57,w61,w72,w93,w104],[10,2,22,1,9,8,6,4,17,20,3,71,14,11,58,68,543,219,527,524,0]),([w44,0xcccccccc88888888,w61,w72,w87,w93,w104],[38,2,10,18,8,12,17,4,11,3,1,5,6,21,232,246,568,569]),([0x88888888cccccccc,w44,w61,w72,w87,w93,w104],[52,19,8,10,2,1,34,4,88,32,14,17,16,441,220,213,577,259,179,258,245,0]),([w0,w35,w44,w61,w72,w87,w93],[26,8,7,2,11,46,34,12,4,14,15,1,68,9,17,441,213,223,220,183,596,588,0]),([w44,w61,w72,w87,w93,w105],[21,10,5,7,45,1,2,4,17,22,58,6,20,15,11,18,16,186,599,174,223,579,0]),([w13,w44,w61,w72,w87,w93,w105],[5,24,1,22,10,16,9,58,21,25,8,174,193,599,192,186,243,0]),([w44,w61,w72,w78,w87,w93],[30,25,23,8,22,2,11,13,12,15,3,6,1,4,16,18,441,243,238,0]),([w13,w44,w61,w72,w78,w87,w93],[35,1,5,4,8,6,15,23,30,9,3,2,20,25,174,192,243,427,599,441,538,0]),([w44,w61,0xeeeeeeeeaaaaaaaa,w72,w87,w93,w104],[25,2,12,8,3,28,30,1,4,11,34,232,246,441]),([w44,w61,w72,0xfcfcfcfcf0f0f0f0,w87,w93,w104],[8,28,25,1,22,4,3,26,81,6,15,18,16,174,441,663,180,181]),([w44,0xaaaaaaaaeeeeeeee,w61,w72,w87,w93,w104],[12,2,6,1,11,5,10,34,35,14,44,20,4,32,16,213,183,220,667,223,666,665,258,190,245,0]),([w44,w61,w72,0xf0f0f0f0fcfcfcfc,w87,w93,w104],[1,5,7,4,17,2,14,21,13,12,24,18,22,15,16,174,668,183,669,670,671,181]),([w44,0xccccccccc0c0c0c0,w61,w72,w87,w93,w104],[1,5,7,4,10,19,8,28,3,15,24,16,49,179,223,691,403,178,692,500]),([w44,0xc0c0c0c0cccccccc,w61,w72,w87,w93,w104],[1,5,7,4,13,23,2,24,15,14,11,108,29,179,326,182,176,178]),([w44,w59,w61,w72,w87,w93,w104],[22,10,18,5,15,31,12,6,17,4,2,32,29,232,394,279,178,199,0]),([0x0f0f0f0f0f0f0000,w44,w61,w72,w87,w93,w104],[14,8,22,1,31,3,13,24,11,4,15,174,173,183,708,178,176,709])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x5_ok : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
noncomputable def stop_G8x6 : List StP := [([w44,0xcccc8888cccc8888,w61,w72,w87,w93,w104],[7,13,78,3,1,5,2,19,52,64,27,6,510,238]),([w44,0xcccc0c0ccccc0c0c,w61,w72,w87,w93,w104],[7,43,10,1,5,64,12,24,25,15,3,2,109,4,50,259,238,598]),([w44,w61,w72,w87,w100,w104],[28,14,86,8,6,2,12,1,17,4,9,93,441,181,256,255,0]),([w37,w44,w61,w72,w87,w93,w104],[6,12,1,2,11,14,9,10,7,8,24,18,16,17,32,286,587,183,401,705,704,701,190,0]),([w44,w60,w61,w72,w87,w93,w104],[7,13,1,5,3,4,12,20,9,2,10,288,186,326,290,403,285,0]),([w44,0xaaaaffffaaaaaaaa,w61,w72,w87,w93,w104],[14,2,12,6,28,16,11,30,1,5,9,232,246,441]),([w44,w61,0xf0f00000f0f0f0f0,w72,w87,w93,w104],[14,8,17,2,34,6,7,26,19,1,4,232,441,238,553,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x6_ok : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
noncomputable def stop_G8x7 : List StP := [([w5,w44,w61,w72,w91,w93,w104],[6,1,4,20,14,5,11,10,8,9,27,12,23,13,2,7,42,50,238,481,412,432,479,239,440,0]),([w5,w34,w44,w61,w72,w93,w104],[3,1,7,4,9,8,28,25,13,2,20,12,71,6,50,81,341,510,479]),([w13,w44,w61,w72,w77,w87,w104],[5,24,4,1,6,10,28,8,9,3,49,25,23,174,193,649,327,598,184,187,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x7_ok : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
noncomputable def stop_G8x8 : List StP := [([w7,w29,w44,w61,w72,w87,w93,w104],[10,18,38,6,16,19,2,17,5,1,25,8,3,31,67,200,232,212,192,294,295,0]),([w7,w44,w61,w72,w84,w87,w93,w104],[14,19,1,6,2,30,5,9,8,7,16,326,316,347,187]),([w7,w33,w44,w61,w72,w87,w93,w104],[14,2,28,1,19,9,5,7,31,16,8,17,13,40,43,238,357,187,349,404,0]),([w3,w35,w44,w61,w72,w87,w93,w104],[1,10,7,26,6,9,12,88,24,8,17,3,2,15,56,594,223,392,389,588,192,391,390,0]),([w7,w44,w52,w61,w72,w87,w93,w104],[22,18,14,23,5,2,8,16,6,232,417,326,347,510,0]),([w7,w13,w44,w61,w72,w87,w93,w104],[22,6,10,18,25,24,2,16,23,8,3,21,33,5,232,238,506,441,294,181]),([w1,w7,w44,w61,w72,w87,w93],[18,14,17,6,5,2,7,103,26,1,29,232,441,238,186,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x8_ok : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
noncomputable def stop_G8x9 : List StP := [([w3,w33,w44,w61,w72,w87,w93,w104],[1,4,22,12,6,15,24,28,9,19,2,17,21,13,40,53,47,238,370,359,390,391,392,393,0]),([w3,w44,w61,w72,w87,w91,w93,w104],[10,16,38,26,8,6,4,63,3,12,2,56,53,451,391,389,412,390,341,392,393,0]),([w3,w9,w44,w61,w72,w87,w93,w104],[22,4,1,10,11,21,28,53,77,2,12,39,51,341,662,235,391]),([w3,w44,w61,w68,w72,w87,w93,w104],[18,7,13,4,21,30,53,9,5,3,12,2,10,56,8,326,542,452,389,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x9_ok : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
noncomputable def stop_G8x10 : List StP := [([w44,w61,w72,w91,w93,w102,w104],[1,4,3,20,10,11,6,14,23,9,12,7,42,5,179,412,478,411,476,414,0]),([w44,w61,w72,w87,w91,w93,w102,w104],[4,14,24,6,23,31,11,12,63,1,5,199,477,412,411,475,476,522,523,413,414,0]),([w34,w44,w61,w72,w93,w102,w104],[7,4,1,3,9,6,28,20,12,14,81,5,199,526,475,524,527,528]),([w5,w35,w44,w61,w72,w87,w93,w104],[6,1,17,14,12,9,23,5,24,3,13,2,8,47,50,238,259,241,588,240,239]),([w44,w61,w72,w87,w98,w104],[28,109,19,8,3,17,2,1,13,4,9,93,441,285,181,215,0]),([w44,w61,w68,w72,w87,w93,w102,w104],[25,30,1,7,4,3,9,81,89,13,5,478,174,253,173,262]),([w44,w56,w61,w72,w87,w93,w104],[1,4,10,7,12,5,2,14,25,17,9,553,288,441,710,326,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x10_ok : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
noncomputable def stop_G8x11 : List StP := [([w5,w29,w44,w61,w72,w87,w93,w104],[1,4,7,5,6,12,8,15,38,52,10,9,17,25,2,35,139,67,200,238,209,239,240,241,242]),([w5,w44,w61,w72,w87,w91,w93,w104],[4,3,11,10,38,8,25,63,23,13,2,12,14,6,50,1,341,510,240,176,241,242]),([w35,w44,w61,w72,w87,w93,w102,w104],[1,14,7,23,9,24,11,47,28,3,32,5,179,522,588,587,477,476,585,586,183,0]),([w44,w61,w72,w87,w94,w104],[7,1,4,5,10,2,15,18,21,50,24,11,16,17,25,9,8,598,542,174,181,193,0]),([w13,w44,w61,w72,w87,w94,w104],[35,1,4,5,6,10,28,9,8,20,25,23,192,598,174,193,180,223,0]),([w44,0xccccc0c0ccccc0c0,w61,w72,w87,w93,w104],[1,5,7,4,12,28,9,8,3,10,20,49,179,199,368,223,182]),([w5,w44,w61,w68,w72,w87,w93,w104],[30,1,22,9,8,3,25,4,13,2,81,50,238,481,326,253]),([w44,w61,w72,0xf0f0fffff0f0f0f0,w87,w93,w104],[3,1,5,7,16,2,26,24,15,6,11,77,4,174,173,689,182,176,178])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x11_ok : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
noncomputable def stop_G8x12 : List StP := [([w7,w34,w44,w61,w72,w93,w104],[10,3,1,7,9,6,2,17,8,11,20,71,16,99,553,510,347,527]),([w7,w44,w61,w72,w87,w93,w106],[14,55,2,19,6,5,1,9,8,15,30,232,246,441]),([w44,w61,w68,w72,w87,w93,w109],[7,25,13,3,1,30,9,29,12,4,10,16,103,441,253,238,687,252,186,326,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x12_ok : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
noncomputable def stop_G8x13 : List StP := [([w29,w44,w61,w72,w87,w93,w104,w109],[10,18,8,7,16,1,6,13,17,38,35,3,61,25,9,2,200,263,209,192,180,174,0]),([w44,w61,w72,w84,w87,w93,w104,w109],[3,6,1,76,9,12,17,7,41,16,19,2,326,339,286,332,180,182,0]),([w33,w44,w61,w72,w87,w93,w104,w109],[3,76,1,24,9,12,22,16,17,21,13,40,43,19,2,238,396,359,285,180,182,349,0]),([w44,w61,w72,w91,w93,w104,w109],[14,26,20,1,6,9,8,3,13,16,10,27,12,7,114,11,441,412,286,424,238,411,414,0]),([w35,w44,w61,w72,w87,w93,w109],[14,26,7,1,9,6,11,8,16,17,10,55,3,13,15,441,588,286,592,238,587,0]),([w44,w52,w61,w72,w87,w93,w104,w109],[7,1,76,3,10,16,9,20,6,13,37,2,326,531,225,368,286,195,0]),([w13,w44,w61,w72,w87,w93,w104,w109],[24,76,1,17,9,10,16,3,22,2,238,534,285,441,327,181,0]),([w44,w61,w71,w72,w87,w93,w104],[3,24,5,6,41,1,43,9,13,4,186,252,401,623,181,343,326,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x13_ok : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
noncomputable def stop_G8x14 : List StP := [([w3,w44,w61,w72,w91,w93,w104],[10,16,27,18,26,11,8,53,1,4,9,3,12,2,7,42,56,451,389,452,412,301,390,440,0]),([w3,w34,w44,w61,w72,w93,w104],[16,10,18,7,17,1,3,2,4,20,6,8,15,56,542,541,389,0]),([w3,w44,w52,w72,w87,w93,w104],[22,1,4,5,3,6,10,8,11,24,15,14,21,9,2,326,615,388,371,225,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x14_ok : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G8x0) (BL [])) (BN (BL stop_G8x1) (BL stop_G8x2))) (BN (BL stop_G8x3) (BN (BL stop_G8x4) (BL stop_G8x5)))) (BL [])) (BL stop_G8x6)) (BN (BN (BL stop_G8x7) (BN (BL stop_G8x8) (BL stop_G8x9))) (BN (BN (BL stop_G8x10) (BL stop_G8x11)) (BN (BL stop_G8x12) (BN (BL stop_G8x13) (BL stop_G8x14))))))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) levelEmpty) (LN (LL stop_B stop_W stop_I7 stop_G8x1_ok) (LL stop_B stop_W stop_I7 stop_G8x2_ok))) (LN (LL stop_B stop_W stop_I7 stop_G8x3_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x4_ok) (LL stop_B stop_W stop_I7 stop_G8x5_ok)))) levelEmpty) (LL stop_B stop_W stop_I7 stop_G8x6_ok)) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x7_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x8_ok) (LL stop_B stop_W stop_I7 stop_G8x9_ok))) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x10_ok) (LL stop_B stop_W stop_I7 stop_G8x11_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x12_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x13_ok) (LL stop_B stop_W stop_I7 stop_G8x14_ok))))))
noncomputable def stop_G9x0 : List StP := [([w44,w61,w72,w87,w93,w104,w106],[3,13,1,5,6,2,12,52,11,63,34,10,18,30,32,183,171,441,561,214,563,223,181,0]),([w35,w44,w61,w72,w87,w93,w104],[14,26,8,7,1,2,9,6,11,10,17,28,22,18,441,171,220,587,181,0]),([w44,w61,w72,w87,w93,w104,w107],[3,24,5,77,6,23,1,22,11,18,17,2,16,15,75,13,4,186,179,689,223,482,663,441,181,0]),([w21,w44,w61,w72,w87,w93,w104],[28,14,8,12,6,1,13,22,11,2,10,16,19,4,15,45,18,441,179,326,171,172,183,176,181,180,238,0]),([w44,w61,w72,w87,w93,w103,w104],[6,15,12,22,14,10,76,113,28,4,17,18,11,71,1,2,184,441,265,264,341,0]),([w44,w61,w72,w87,w93,w104,w108],[7,6,12,2,14,8,15,13,9,28,17,10,1,441,223,271,270,176,183,269,181,0]),([w10,w44,w61,w72,w87,w93,w104],[3,13,24,5,2,6,17,1,10,19,34,9,11,15,18,70,186,182,542,283,282,281,178,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_G9x1 : List StP := [([w29,w44,w61,w72,w87,w93,w104],[12,1,2,11,13,6,7,5,15,38,4,9,16,31,19,18,8,17,52,10,67,25,179,172,171,210,201,178,181,182,183,200,0]),([w44,w61,w72,w84,w87,w93,w104],[3,1,5,15,6,12,9,4,17,2,19,16,30,14,47,18,8,7,41,199,171,326,172,329,330,178,181,182,183,341,0]),([w33,w44,w61,w72,w87,w93,w104],[3,1,2,11,7,12,6,5,16,9,19,21,24,31,15,4,14,47,18,8,17,22,28,179,171,321,360,172,178,181,238,182,183,0]),([w44,w61,w72,w91,w93,w104],[3,13,5,15,27,1,4,9,6,2,8,42,10,14,26,18,16,12,7,171,441,408,411,176,0]),([w44,w61,w72,w87,w91,w93,w104],[14,26,8,63,6,15,2,4,10,38,12,16,441,171,176,408,411,181,0]),([w34,w44,w61,w72,w93,w104],[6,12,2,11,3,5,1,4,9,7,16,10,20,18,17,22,171,176,186,524,202,0]),([w44,w61,w72,w87,w93,w97,w104],[3,13,1,15,4,22,9,2,6,41,38,10,11,181,171,542,554,180,238,555,510,259,178,182,183,0]),([w44,w52,w61,w72,w87,w93,w104],[7,1,5,15,9,3,10,4,2,23,44,24,11,16,22,28,14,18,8,6,199,172,368,195,179,407,178,181,326,182,183,0]),([w13,w44,w61,w72,w87,w93,w104],[7,1,2,11,10,5,24,4,23,6,15,16,22,28,18,9,8,3,21,33,25,172,238,341,327,176,171,178,181,182,183,180,0]),([w8,w44,w61,w72,w87,w93,w104],[8,7,15,10,19,2,108,67,11,17,6,34,1,66,4,381,441,510,384,383,199,0]),([w44,w61,w72,w87,w92,w93,w104],[28,14,8,77,6,10,4,22,39,15,2,11,1,16,441,179,326,176,677,678,238,180,181,0]),([w9,w44,w61,w72,w87,w93,w104],[17,6,2,15,14,8,77,10,11,1,22,4,39,16,441,199,176,233,234,172,181,341,0]),([w44,w61,w68,w72,w87,w93,w104],[30,25,8,12,2,1,22,4,3,9,13,6,10,19,11,75,18,441,243,244,252,183,181,180,0]),([w1,w44,w61,w72,w87,w93,w104],[17,3,5,6,2,1,77,23,4,24,34,13,11,45,9,186,223,599,262,340,182,181,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x1_ok : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
noncomputable def stop_G9x2 : List StP := [([w44,w57,w61,w72,w87,w93,w104],[28,19,8,1,10,2,4,3,6,9,17,16,14,441,172,259,403,219,181,180,0]),([w0,w44,w61,w72,w87,w93,w104],[13,24,5,2,108,1,12,4,53,34,17,16,3,9,186,172,223,337,213,181,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x2_ok : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
noncomputable def stop_G9x3 : List StP := [([w3,w44,w61,w72,w87,w93,w104],[22,10,18,16,19,21,11,24,15,1,4,17,9,3,2,6,5,56,388,181,542,389,326,0]),([w44,w61,w72,w87,w93,w102,w104],[7,3,1,4,10,81,6,24,2,15,11,17,9,5,181,179,542,180,199,475,597,476,259,178,182,183,0]),([w5,w44,w61,w72,w87,w93,w104],[17,25,39,11,3,10,81,4,5,24,15,1,2,181,259,238,180,239,171,172,178,183,182,326,510,341,542,0]),([w44,w61,w72,w87,w93,w104,w109],[3,13,24,1,6,17,16,8,9,12,10,2,186,181,285,286,180,0]),([w7,w44,w61,w72,w87,w93,w104],[28,14,19,2,1,6,9,10,17,5,16,8,441,180,404,347,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x3_ok : K true stop_T stop_t 8 stop_D8 stop_G9x3 = true := rfl
noncomputable def stop_D9 : BTree StP := (BN (BN (BN (BN (BL stop_G9x0) (BN (BL []) (BN (BL stop_G9x1) (BL stop_G9x2)))) (BL [])) (BL [])) (BL stop_G9x3))
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LN (LN (LL stop_B stop_W stop_I8 stop_G9x0_ok) (LN levelEmpty (LN (LL stop_B stop_W stop_I8 stop_G9x1_ok) (LL stop_B stop_W stop_I8 stop_G9x2_ok)))) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I8 stop_G9x3_ok))
noncomputable def stop_G10x0 : List StP := [([w44,w61,w72,w87,w93,w104],[7,3,13,1,5,15,6,2,4,12,9,24,11,16,17,22,28,10,14,19,18,8,171,172,176,180,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G10x0_ok : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_G10x0_ok)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (14232998271908119637 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xc585c484c5d50455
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
    let r1 : Row := ⟨8, by decide⟩
    let r2 : Row := ⟨10, by decide⟩
    let r3 : Row := ⟨11, by decide⟩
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

def witness : Circuit := ⟨[⟨.and, [1,2]⟩,⟨.or, [1,4]⟩,⟨.or, [4,5]⟩,⟨.and, [6,8]⟩,⟨.not, [7]⟩,⟨.or, [2,10]⟩,⟨.and, [11,3]⟩,⟨.and, [11,5]⟩,⟨.or, [0,12]⟩,⟨.and, [9,14]⟩,⟨.or, [13,14]⟩,⟨.not, [16]⟩,⟨.or, [15,17]⟩], 18⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_129898__k13

theorem PEqualNP.Outside.V_meta_129898__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14232998271908119637 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14232998271908119637 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129898__k13.LB.upper, PEqualNP.Outside.V_meta_129898__k13.LB.lower⟩
