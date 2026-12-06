import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_213_aux

open PEqualNP.ProofComplexity

private theorem res_sound {α : Type} [DecidableEq α] (a : α → Bool)
    {C D E : Clause α} (h : IsResolvent C D E)
    (hC : ClauseSat a C) (hD : ClauseSat a D) : ClauseSat a E := by
  obtain ⟨v,_,_,rfl⟩ := h
  cases hv : a v
  · obtain ⟨l,hl,ha⟩ := hC
    have ne : l ≠ (v,true) := by rintro rfl; simp [hv] at ha
    exact ⟨l,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,hl⟩),ha⟩
  · obtain ⟨l,hl,ha⟩ := hD
    have ne : l ≠ (v,false) := by rintro rfl; simp [hv] at ha
    exact ⟨l,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hl⟩),ha⟩

private def derived {α : Type} [DecidableEq α] (F : Finset (Clause α)) (π : List (Clause α)) :
    ℕ := (π.filter (fun C => decide (C ∉ F))).length

private theorem footprint {α : Type} [DecidableEq α] (F : Finset (Clause α))
    {π : List (Clause α)} (h : IsDerivation (↑F : Set (Clause α)) π) :
    ∀ S : Finset (Clause α), S ⊆ π.toFinset →
    ∃ G : Finset (Clause α), G ⊆ F ∧ G ⊆ π.toFinset ∧ G.card ≤ S.card + derived F π ∧
      ∀ a, Satisfies a (↑G : Set (Clause α)) → Satisfies a (↑S : Set (Clause α)) := by
  have drop {π : List (Clause α)} {C : Clause α} {S : Finset (Clause α)}
      (hS : S ⊆ (C::π).toFinset) : S.erase C ⊆ π.toFinset := by
    intro E hE
    obtain ⟨hne,he⟩ := Finset.mem_erase.mp hE
    have hh := List.mem_toFinset.mp (hS he)
    exact List.mem_toFinset.mpr ((List.mem_cons.mp hh).resolve_left hne)
  have carry {π : List (Clause α)} {C : Clause α} {G : Finset (Clause α)}
      (hG : G ⊆ π.toFinset) : G ⊆ (C::π).toFinset := by
    intro E he
    exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hG he)))
  have bump {π : List (Clause α)} {C : Clause α} {S : Finset (Clause α)}
      (hc : C ∈ F) (hS : S ⊆ (C::π).toFinset)
      (hr : ∃ G : Finset (Clause α), G ⊆ F ∧ G ⊆ π.toFinset ∧
        G.card ≤ (S.erase C).card + derived F π ∧
        ∀ a, Satisfies a (↑G : Set (Clause α)) → Satisfies a (↑(S.erase C) : Set (Clause α))) :
      ∃ G : Finset (Clause α), G ⊆ F ∧ G ⊆ (C::π).toFinset ∧
        G.card ≤ S.card + derived F (C::π) ∧
        ∀ a, Satisfies a (↑G : Set (Clause α)) → Satisfies a (↑S : Set (Clause α)) := by
    obtain ⟨G,hGF,hGπ,hgc,hG⟩ := hr
    by_cases cm : C ∈ S
    · refine ⟨insert C G,Finset.insert_subset hc hGF,
        Finset.insert_subset (by simp) (carry hGπ), ?_,?_⟩
      · have := Finset.card_insert_le C G
        have := Finset.card_erase_add_one cm
        simp [derived,hc] at hgc ⊢
        omega
      · intro a ha E he
        by_cases e : E = C
        · subst E; exact ha _ (Finset.mem_insert_self _ _)
        · exact hG a (fun D hd => ha D (Finset.mem_insert_of_mem hd)) E (Finset.mem_erase.mpr ⟨e,he⟩)
    · refine ⟨G,hGF,carry hGπ,?_,?_⟩
      · simpa [Finset.erase_eq_of_notMem cm,derived,hc] using hgc
      · simpa [Finset.erase_eq_of_notMem cm] using hG
  induction h with
  | nil =>
    intro S hS
    have he : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst S
    exact ⟨∅,Finset.empty_subset _,Finset.empty_subset _,by simp,
      fun _ _ E h => False.elim (Finset.notMem_empty E h)⟩
  | @ax π C _ hc ih =>
    intro S hs
    exact bump hc hs (ih _ (drop hs))
  | @res π C D E _ hc hd he ih =>
    intro S hs
    by_cases hx : E ∈ F
    · exact bump hx hs (ih _ (drop hs))
    by_cases hE : E ∈ S
    · let T := insert C (insert D (S.erase E))
      have hT : T ⊆ π.toFinset := Finset.insert_subset (List.mem_toFinset.mpr hc)
        (Finset.insert_subset (List.mem_toFinset.mpr hd) (drop hs))
      obtain ⟨G,hGF,hGπ,hcG,hsG⟩ := ih T hT
      refine ⟨G,hGF,carry hGπ,?_,?_⟩
      · have b₁ := Finset.card_insert_le C (insert D (S.erase E))
        have b₂ := Finset.card_insert_le D (S.erase E)
        have b₃ := Finset.card_erase_add_one hE
        dsimp [T] at hcG
        simp [derived,hx] at hcG ⊢
        omega
      · intro a ha X hX
        by_cases r : X = E
        · subst X
          exact res_sound a he (hsG a ha _ (by simp [T])) (hsG a ha _ (by simp [T]))
        · exact hsG a ha _ (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨r,hX⟩)))
    · obtain ⟨G,hGF,hGπ,hGc,hGs⟩ := ih _ (drop hs)
      rw [Finset.erase_eq_of_notMem hE] at hGc hGs
      exact ⟨G,hGF,carry hGπ,hGc.trans (by simp [derived,hx]),hGs⟩

private theorem essential_bound {α : Type} [DecidableEq α] (F : Finset (Clause α))
    (hmin : ∀ C ∈ F, Satisfiable (↑(F.erase C) : Set (Clause α)))
    (π : List (Clause α)) (hπ : IsRefutation (↑F : Set (Clause α)) π) :
    2*F.card ≤ π.length+1 := by
  obtain ⟨G,hG,hGπ,hc,hs⟩ := footprint F hπ.1 {∅}
    (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hπ.2))
  have eq : G = F := by
    apply Finset.Subset.antisymm hG
    intro C hC
    by_contra hm
    obtain ⟨a,ha⟩ := hmin C hC
    have e := hs a (fun D hd => ha _ (Finset.mem_erase.mpr
      ⟨fun h => hm (h ▸ hd),hG hd⟩)) ∅ (Finset.mem_singleton_self _)
    simp [ClauseSat] at e
  subst G
  let used := π.filter fun C => decide (C ∈ F)
  have hF : F ⊆ used.toFinset := by
    intro C hC
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_toFinset.mp (hGπ hC),decide_eq_true hC⟩)
  have hu : F.card ≤ used.length :=
    (Finset.card_le_card hF).trans (List.toFinset_card_le used)
  have e := List.length_eq_length_filter_add (l := π) (fun C => decide (C ∈ F))
  have e' : π.length = used.length + derived F π := by
    simpa [used,derived,decide_not] using e
  rw [Finset.card_singleton] at hc
  omega

private def Window (n w : ℕ) := Fin n → (Fin (w+1) → Bool) → Bool

private def pos {n w : ℕ} (hn : 0 < n) (i : Fin n) (j : Fin (w+1)) : Fin n :=
  ⟨(i.val+j.val)%n,Nat.mod_lt _ hn⟩

private def localPat {n w : ℕ} (hn : 0 < n) (x : Fin n → Bool) (i : Fin n) :
    Fin (w+1) → Bool := fun j => x (pos hn i j)

private def clause {n w : ℕ} (hn : 0 < n) (i : Fin n) (pat : Fin (w+1) → Bool) :
    Clause (Fin n) := Finset.univ.image fun j : Fin (w+1) => (pos hn i j, !(pat j))

private def bad {n w : ℕ} (table : Window n w) (i : Fin n) :=
  (Finset.univ : Finset (Fin (w+1) → Bool)).filter (fun pat => table i pat = false)

private def formula {n w : ℕ} (hn : 0 < n) (table : Window n w) : Finset (Clause (Fin n)) :=
  Finset.univ.biUnion fun i => (bad table i).image (clause hn i)

private theorem clause_false {n w : ℕ} (hn : 0 < n) (x : Fin n → Bool)
    (i : Fin n) (p : Fin (w+1) → Bool) :
    ¬ ClauseSat x (clause hn i p) ↔ localPat hn x i = p := by
  simp only [ClauseSat,clause,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · intro h
    funext j
    have hh : x (pos hn i j) ≠ !p j :=
      fun e => h ⟨_, ⟨j,rfl⟩,e⟩
    change x (pos hn i j) = p j
    cases e : p j <;> cases h' : x (pos hn i j) <;> simp_all
  · rintro r ⟨_,⟨j,rfl⟩,hj⟩
    have he : x (pos hn i j) = p j := congrFun r j
    rw [he] at hj
    cases p j <;> simp_all

private theorem sat_windows {n w : ℕ} (hn : 0 < n) (table : Window n w)
    (x : Fin n → Bool) :
    Satisfies x (↑(formula hn table) : Set _) ↔ ∀ i, table i (localPat hn x i) = true := by
  classical
  constructor
  · intro h i
    cases e : table i (localPat hn x i)
    · exfalso
      have hm : clause hn i (localPat hn x i) ∈ formula hn table :=
        Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
          ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,rfl⟩⟩
      exact (clause_false hn x i _).mpr rfl (h _ hm)
    · rfl
  · intro h C hC
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hC
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    by_contra hbad
    obtain rfl := (clause_false hn x i p).mp hbad
    exact Bool.false_ne_true ((Finset.mem_filter.mp hp).2.symm.trans (h i))

private theorem characterize {n w : ℕ} (hn : 0 < n) (table : Window n w)
    (impossible : ¬∃ x : Fin n → Bool, ∀ i, table i (localPat hn x i) = true)
    (alone : ∀ i p, p ∈ bad table i → ∃ x : Fin n → Bool, localPat hn x i = p ∧
      ∀ j, j ≠ i → table j (localPat hn x j) = true) :
    (formula hn table).card = ∑ i, (bad table i).card ∧
      ¬Satisfiable (↑(formula hn table) : Set (Clause (Fin n))) ∧
      ∀ C ∈ formula hn table, Satisfiable (↑((formula hn table).erase C) : Set (Clause (Fin n))) := by
  classical
  have unique {i j : Fin n} {p q : Fin (w+1) → Bool} (hp : p ∈ bad table i)
      (hq : q ∈ bad table j) (he : clause hn i p = clause hn j q) : i = j ∧ p = q := by
    obtain ⟨x,hx,ho⟩ := alone i p hp
    have hx' := (clause_false hn x i p).mpr hx
    rw [he] at hx'
    have hqx := (clause_false hn x j q).mp hx'
    have hij : i = j := by
      by_contra heq
      exact Bool.false_ne_true ((Finset.mem_filter.mp hq).2.symm.trans
        (hqx ▸ ho j (Ne.symm heq)))
    subst j
    exact ⟨rfl,hx.symm.trans hqx⟩
  refine ⟨?_,fun ⟨x,hx⟩ => impossible ⟨x,(sat_windows hn table x).mp hx⟩,?_⟩
  · change (Finset.univ.biUnion (fun i => (bad table i).image (clause hn i))).card = _
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro i hi
      exact Finset.card_image_of_injOn (fun _ hp _ hq h => (unique hp hq h).2)
    · intro i hi j hj hne
      apply Finset.disjoint_left.mpr
      intro C hC hC'
      obtain ⟨p,hp,hp'⟩ := Finset.mem_image.mp hC
      obtain ⟨q,hq,hq'⟩ := Finset.mem_image.mp hC'
      exact hne (unique hp hq (hp'.trans hq'.symm)).1
  · intro C hC
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hC
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨x,hx,hj⟩ := alone i p hp
    refine ⟨x,fun D hD => ?_⟩
    obtain ⟨hd,hm⟩ := Finset.mem_erase.mp hD
    obtain ⟨j,_,hj'⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj'
    by_contra hbad
    have he := (clause_false hn x j q).mp hbad
    by_cases e : j = i
    · subst j
      exact hd (congrArg (clause hn i) (he.symm.trans hx))
    · exact Bool.false_ne_true ((Finset.mem_filter.mp hq).2.symm.trans (he ▸ hj j e))

private theorem range_set_card (n k : ℕ) (h : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  exact Finset.card_eq_of_equiv_fin
    { toFun := fun i => ⟨i.val.val,(Finset.mem_filter.mp i.property).2⟩
      invFun := fun i => ⟨Fin.castLE h i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩⟩
      left_inv := fun i => Subtype.ext (Fin.ext rfl)
      right_inv := fun i => Fin.ext rfl }

private theorem single_cover (n w : ℕ) (hw : 0 < w) (hwn : w ≤ n) (hbig : n ≤ w+1) :
    ∃ table : Window n w,
      (n-w+2)*2^(w-1) ≤ (formula (lt_of_lt_of_le hw hwn) table).card ∧
      ¬ Satisfiable (↑(formula (lt_of_lt_of_le hw hwn) table) : Set (Clause (Fin n))) ∧
      ∀ C ∈ formula (lt_of_lt_of_le hw hwn) table,
        Satisfiable (↑((formula (lt_of_lt_of_le hw hwn) table).erase C) : Set (Clause (Fin n))) := by
  classical
  let hn : 0 < n := hw.trans_le hwn
  let z : Fin n := ⟨0,hn⟩
  let e : Fin n → Fin (w+1) := Fin.castLE hbig
  have hpos (i : Fin n) : pos hn z (e i) = i := by
    apply Fin.ext
    simpa [pos,z,e] using Nat.mod_eq_of_lt i.isLt
  let good := fun p : Fin (w+1) → Bool => ∀ j, p j = p (e (pos hn z j))
  let tab : Window n w := fun i p => if i = z then decide (¬good p) else true
  have localGood (x : Fin n → Bool) : good (localPat hn x z) := by
    intro j
    simp only [localPat,hpos]
  have bad_zero (x : Fin n → Bool) : tab z (localPat hn x z) = false := by
    simp [tab,localGood]
  have impossible : ¬∃ x : Fin n → Bool, ∀ i, tab i (localPat hn x i) = true := by
    rintro ⟨x,hx⟩
    exact Bool.false_ne_true (bad_zero x ▸ hx z)
  have alone (i) (p) (hp : p ∈ bad tab i) :
      ∃ x : Fin n → Bool, localPat hn x i = p ∧
        ∀ j, j ≠ i → tab j (localPat hn x j) = true := by
    have h := (Finset.mem_filter.mp hp).2
    by_cases eq : i = z
    · subst i
      have hh : good p := by simpa [tab] using h
      refine ⟨fun j => p (e j), ?_,fun j hj => by simp [tab,hj]⟩
      funext j
      exact (hh j).symm
    · simp [tab,eq] at h
  obtain ⟨hc,hu,hm⟩ := characterize hn tab impossible alone
  have lc : 2^n ≤ (bad tab z).card := by
    let f := fun x : Fin n → Bool => localPat (w:=w) hn x z
    have inj : Function.Injective f := by
      intro x y he
      funext i
      simpa [f,localPat,hpos] using congrFun he (e i)
    have sub : (Finset.univ.image f) ⊆ bad tab z := by
      intro p hp
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad_zero x⟩
    have := Finset.card_le_card sub
    simpa [Finset.card_image_of_injective _ inj,Fintype.card_fun] using this
  refine ⟨tab, ?_,hu,hm⟩
  rw [hc]
  have hs := Finset.single_le_sum (f := fun i => (bad tab i).card) (fun i _ => Nat.zero_le _)
    (Finset.mem_univ z)
  apply le_trans _ (lc.trans hs)
  rcases eq_or_lt_of_le hwn with h | h
  · subst n
    have e : 2^w = 2^(w-1)*2 := by rw [← pow_succ, show w-1+1=w by omega]
    simp [e,mul_comm]
  · have eq : n = w+1 := by omega
    rw [eq, show w+1-w+2 = 3 by omega,
      show w+1 = (w-1)+2 by omega,pow_add]
    norm_num
    omega

private def checksum {w : ℕ} (p : Fin w → Bool) : ZMod 2 :=
  ∑ j, if p j then 1 else 0

private def asBit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem flip_bit (b : Bool) : asBit (!b) ≠ asBit b := by cases b <;> decide

private theorem slide {w : ℕ} (p : Fin (w+1) → Bool) :
    checksum (fun j => p j.succ) + asBit (p 0) =
    checksum (fun j => p j.castSucc) + asBit (p (Fin.last w)) := by
  unfold checksum asBit
  calc
    _ = ∑ j : Fin (w+1), if p j then (1 : ZMod 2) else 0 := by
      rw [Fin.sum_univ_succ]
      ac_rfl
    _ = _ := by rw [Fin.sum_univ_castSucc]

private theorem slide_same {w : ℕ} (p : Fin (w+1) → Bool) (h : p (Fin.last w) = p 0) :
    checksum (fun j => p j.succ) = checksum (fun j => p j.castSucc) := by
  have he := slide p
  rw [h] at he
  exact add_right_cancel he

private theorem slide_change {w : ℕ} (p : Fin (w+1) → Bool) (h : p (Fin.last w) = !p 0)
    (h0 : checksum (fun j => p j.castSucc) = 0) :
    checksum (fun j => p j.succ) = 1 := by
  rcases bit_cases (checksum (fun j => p j.succ)) with hz | hu
  · have he := slide p
    rw [hz,h0,h,zero_add,zero_add] at he
    exact False.elim (flip_bit _ he.symm)
  · exact hu

private def residue (w c i : ℕ) (hw : 0 < w) : Fin w :=
  ⟨(((i : ℤ) - c) % (w : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos ((i : ℤ)-c) (by exact_mod_cast hw : (0:ℤ) < w)
    omega⟩

private theorem residue_add (w c i : ℕ) (hw : 0 < w) :
    residue w c (i+w) hw = residue w c i hw := by
  apply Fin.ext
  dsimp [residue]
  rw [show (i : ℤ)+w-c = ((i : ℤ)-c)+w by ring,Int.add_emod]
  simp

private theorem residue_at (w c j : ℕ) (hw : 0 < w) (hj : j < w) :
    residue w c (c+j) hw = ⟨j,hj⟩ := by
  apply Fin.ext
  dsimp [residue]
  rw [show (c : ℤ)+j-c = j by omega,Int.emod_eq_of_lt (by omega) (by omega)]
  simp

private def periodic (w c : ℕ) (hw : 0 < w)
    (a b : Fin w → Bool) (z : Bool) (i : ℕ) : Bool :=
  if i = 0 then z else if i ≤ c then a (residue w c i hw) else b (residue w c i hw)

private theorem periodic_shift (w c i : ℕ) (hw : 0 < w) (hi : 0 < i) (hne : i ≠ c)
    (a b : Fin w → Bool) (z : Bool) (hab : ∀ j : Fin w, j.val ≠ 0 → a j = b j) :
    periodic w c hw a b z (i+w) = periodic w c hw a b z i := by
  unfold periodic
  simp only [show i+w ≠ 0 by omega,hi.ne',ite_false,residue_add]
  by_cases h₁ : i+w ≤ c
  · simp [h₁,show i ≤ c by omega]
  · by_cases h₂ : i ≤ c
    · simp only [h₁,h₂,ite_false,ite_true]
      apply (hab _ ?_).symm
      have hlt : 0 < i+w-c := by omega
      have hu : i+w-c < w := by omega
      have e : residue w c (i+w) hw = ⟨i+w-c,hu⟩ := by
        have r := residue_at w c (i+w-c) hw hu
        rwa [show c+(i+w-c)=i+w by omega] at r
      rw [← residue_add w c i hw,e]
      exact hlt.ne'
    · simp [h₁,h₂]

private def balanced {v : ℕ} (b : ZMod 2) (a : Fin v → Bool) : Fin (v+1) → Bool :=
  Fin.cons (decide (b - checksum a = 1)) a

private theorem balanced_sum {v : ℕ} (b : ZMod 2) (a : Fin v → Bool) :
    checksum (balanced b a) = b := by
  have h (x : ZMod 2) : asBit (decide (x=1)) = x := by
    rcases bit_cases x with h | h <;> rw [h] <;> decide
  simp only [checksum,Fin.sum_univ_succ,balanced,Fin.cons_zero,Fin.cons_succ]
  change asBit (decide (b-checksum a=1)) + checksum a = b
  rw [h,sub_add_cancel]

private theorem balanced_inj {v : ℕ} (b : ZMod 2) : Function.Injective (@balanced v b) := by
  intro a c he
  funext i
  simpa [balanced] using congrFun he i.succ

private def centerTable (n w : ℕ) : Window n w := fun i p =>
  if i.val = 0 then decide (checksum (fun j => p j.succ) = 0)
  else if i.val < n-w then decide (checksum (fun j => p j.castSucc) = 0 →
    checksum (fun j => p j.succ) = 0)
  else if i.val = n-w then decide (checksum (fun j => p j.castSucc) = 1)
  else true

private theorem card_from {α β : Type} [Fintype α] [DecidableEq β] (S : Finset β)
    (f : α → β) (hinj : Function.Injective f) (hm : ∀ x, f x ∈ S) :
    Fintype.card α ≤ S.card := by
  have hsub : Finset.univ.image f ⊆ S := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact hm x
  have h := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj,Finset.card_univ] at h

private theorem center_bounds (n v : ℕ) (hbig : v+2 < n) :
    (n-(v+1)+2)*2^v ≤ ∑ i : Fin n, (bad (centerTable n (v+1)) i).card := by
  classical
  let t := n-(v+1)
  have ht : t < n := by dsimp [t]; omega
  have ht₂ : 2 ≤ t := by dsimp [t]; omega
  let z : Fin n := ⟨0,by omega⟩
  let e : Fin n := ⟨t,ht⟩
  have zne : z ≠ e := by intro h; have := congrArg Fin.val h; change 0=t at this; omega
  have lbound (i : Fin n) :
      (if i.val ≤ t then 2^v else 0) + (if i = z ∨ i = e then 2^v else 0) ≤
        (bad (centerTable n (v+1)) i).card := by
    by_cases h0 : i.val = 0
    · have hi : i = z := Fin.ext h0
      have f_inj : Function.Injective (fun x : Bool × (Fin v→Bool) =>
          Fin.cons (α := fun _ => Bool) x.1 (balanced 1 x.2)) := by
        intro a b e
        refine Prod.ext (by simpa using congrFun e 0) (balanced_inj 1 ?_)
        funext j
        simpa using congrFun e j.succ
      have h := card_from (bad (centerTable n (v+1)) i) _ f_inj (by
        intro a
        simp [bad,centerTable,h0,balanced_sum])
      have h' : 2*2^v ≤ (bad (centerTable n (v+1)) i).card := by
        simpa [Fintype.card_fun] using h
      simp [hi,z,two_mul] at h' ⊢
      exact h'
    by_cases he : i.val = t
    · have hi : i = e := Fin.ext he
      have f_inj : Function.Injective (fun x : Bool × (Fin v→Bool) =>
          Fin.snoc (α := fun _ => Bool) (balanced 0 x.2) x.1) := by
        intro a b e
        refine Prod.ext (by simpa using congrFun e (Fin.last (v+1))) (balanced_inj 0 ?_)
        funext j
        simpa using congrFun e j.castSucc
      have h := card_from (bad (centerTable n (v+1)) i) _ f_inj (by
        intro a
        have he' : i.val = n-(v+1) := he
        simp [bad,centerTable,he',show n-(v+1)≠0 by omega,balanced_sum])
      have h' : 2*2^v ≤ (bad (centerTable n (v+1)) i).card := by
        simpa [Fintype.card_fun] using h
      simp [hi,e,two_mul] at h' ⊢
      exact h'
    have hinz : i ≠ z := fun h => h0 (congrArg Fin.val h)
    have hine : i ≠ e := fun h => he (congrArg Fin.val h)
    by_cases hm : i.val < t
    · let f := fun a : Fin v→Bool =>
        Fin.snoc (α := fun _ => Bool) (balanced 0 a) (!(balanced 0 a 0))
      have left_sum (a : Fin v→Bool) : checksum (fun j => f a j.castSucc) = 0 := by
        simpa [f] using balanced_sum 0 a
      have lastEq (a : Fin v→Bool) : f a (Fin.last (v+1)) = !(f a 0) := by
        have h : (0 : Fin (v+2)) = (0 : Fin (v+1)).castSucc := rfl
        rw [h]
        simp [f]
      have h := card_from (bad (centerTable n (v+1)) i) f (by
        intro a b e
        apply balanced_inj 0
        funext j
        simpa [f] using congrFun e j.castSucc) (by
        intro a
        have hr := slide_change (f a) (lastEq a) (left_sum a)
        have hm' : i.val < n-(v+1) := hm
        simp [bad,centerTable,h0,hm',left_sum,hr])
      have h' : 2^v ≤ (bad (centerTable n (v+1)) i).card := by simpa [Fintype.card_fun] using h
      simpa [hm.le,hinz,hine] using h'
    · simp [hinz,hine,show ¬ i.val ≤ t by omega]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => lbound i)
  rw [Finset.sum_add_distrib] at h
  have ha : (∑ i : Fin n, if i.val ≤ t then 2^v else 0) = (t+1)*2^v := by
    rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
    have eq : (Finset.univ.filter fun i : Fin n => i.val ≤ t) =
        (Finset.univ.filter fun i : Fin n => i.val < t+1) := by
      ext i; simp
    rw [eq,range_set_card n (t+1) (by omega)]
    rfl
  have hb : (∑ i : Fin n, if i = z ∨ i = e then 2^v else 0) = 2*2^v := by
    rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
    have eq : (Finset.univ.filter fun i : Fin n => i = z ∨ i = e) = {z,e} := by
      ext i; simp
    simp [eq,zne]
  rw [ha,hb] at h
  calc
    _ ≤ (t+1)*2^v+2*2^v := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by dsimp [t]; omega)
    _ ≤ _ := h

private def shiftParity {n w : ℕ} (hn : 0 < n) (x : Fin n → Bool) (i : ℕ) : ZMod 2 :=
  checksum (fun j : Fin w => x ⟨(i+j.val)%n,Nat.mod_lt _ hn⟩)

private theorem shift_left {n w : ℕ} (hn : 0 < n) (x : Fin n → Bool) (i : Fin n) :
    checksum (fun j : Fin w => localPat (w:=w) hn x i j.castSucc) = shiftParity (w:=w) hn x i.val :=
  rfl

private theorem shift_right {n w : ℕ} (hn : 0 < n) (x : Fin n → Bool) (i : Fin n) :
    checksum (fun j : Fin w => localPat (w:=w) hn x i j.succ) = shiftParity (w:=w) hn x (i.val+1) := by
  apply congrArg checksum
  funext j
  apply congrArg x
  apply Fin.ext
  exact congrArg (· % n) (show i.val+(j.val+1)=i.val+1+j.val by omega)

private theorem slide_assignment {n w : ℕ} (hn : 0 < n) (x : Fin n → Bool) (i : ℕ)
    (hib : i < n) (hval : x ⟨(i+w)%n,Nat.mod_lt _ hn⟩ = x ⟨i,hib⟩) :
    shiftParity (w:=w) hn x (i+1) = shiftParity (w:=w) hn x i := by
  let j : Fin n := ⟨i,hib⟩
  rw [← shift_right hn x j,← shift_left hn x j]
  apply slide_same
  change x ⟨(i+w)%n,Nat.mod_lt _ hn⟩ = x ⟨(i+0)%n,Nat.mod_lt _ hn⟩
  simpa [Nat.mod_eq_of_lt hib] using hval

private theorem interval_constant {α : Type} (f : ℕ → α) (l r : ℕ) (h : l ≤ r)
    (hs : ∀ i, l ≤ i → i < r → f (i+1) = f i) : f r = f l := by
  induction r with
  | zero =>
    have hl : l=0 := by omega
    rw [hl]
  | succ r ih =>
    by_cases h' : l ≤ r
    · exact (hs r h' (by omega)).trans (ih h' (fun i hl hr => hs i hl (by omega)))
    · have hl : l=r+1 := by omega
      rw [hl]

private theorem directed_checks {n w : ℕ} (hn : 0 < n) (x : Fin n → Bool) (i : Fin n) :
    centerTable n w i (localPat hn x i) =
      if i.val = 0 then decide (shiftParity (w:=w) hn x 1 = 0)
      else if i.val < n-w then decide (shiftParity (w:=w) hn x i.val = 0 →
        shiftParity (w:=w) hn x (i.val+1) = 0)
      else if i.val = n-w then decide (shiftParity (w:=w) hn x i.val = 1)
      else true := by
  unfold centerTable
  rw [shift_left,shift_right]
  by_cases h : i.val=0 <;> simp [h]

private theorem center_impossible {n w : ℕ} (hw : 0 < w) (hbig : w+1 < n) :
    let hn : 0 < n := by omega
    ¬∃ x : Fin n→Bool, ∀ i, centerTable n w i (localPat hn x i) = true := by
  intro hn
  rintro ⟨x,hx⟩
  let P := shiftParity (w:=w) hn x
  let t := n-w
  have ht : t < n := by dsimp [t]; omega
  have ht₁ : 1 ≤ t := by dsimp [t]; omega
  have h0 : P 1 = 0 := by
    have h := hx ⟨0,hn⟩
    rw [directed_checks] at h
    simpa using h
  have h1 : P t = 1 := by
    have h := hx ⟨t,ht⟩
    rw [directed_checks] at h
    simpa [show n-w ≠ 0 by omega, t] using h
  have zeros (i : ℕ) : 1 ≤ i → i ≤ t → P i = 0 := by
    induction i with
    | zero => omega
    | succ i ih =>
      intro h iT
      by_cases hi : i=0
      · subst i; exact h0
      have hprev := ih (by omega) (by omega)
      have h := hx ⟨i,by omega⟩
      rw [directed_checks] at h
      have hprop : P i = 0 → P (i+1) = 0 := by
        simpa only [Fin.val_mk,hi,show i < n-w by change i < t; omega,
          ite_true,ite_false,decide_eq_true_eq] using h
      exact hprop hprev
  exact (by decide : (0 : ZMod 2) ≠ 1) ((zeros t ht₁ le_rfl).symm.trans h1)

private theorem uniform_extend {n w : ℕ} (hn : 0 < n) (hw : 0 < w)
    (c : ℕ) (hc : 0 < c) (hc' : c+w ≤ n)
    (p : Fin w → Bool) (z : Bool) :
    ∃ x : Fin n→Bool,
      x ⟨0,hn⟩ = z ∧ (∀ j : Fin w, x ⟨c+j.val,by have := j.isLt; omega⟩ = p j) ∧
      ∀ i, 1 ≤ i → i < n-w → shiftParity (w:=w) hn x (i+1) = shiftParity (w:=w) hn x i := by
  let x : Fin n → Bool := fun i => periodic w c hw p p z i.val
  refine ⟨x,by simp [x,periodic],?_,?_⟩
  · intro j
    change periodic w c hw p p z (c+j.val) = p j
    simp only [periodic,show c+j.val ≠ 0 by omega,ite_false,ite_self,
      residue_at w c j.val hw j.isLt]
  · intro i hi hib
    apply slide_assignment hn x i (by omega)
    simp only [x,Nat.mod_eq_of_lt (by omega : i+w<n),periodic,show i+w ≠ 0 by omega,
      show i ≠ 0 by omega,ite_false,ite_self,residue_add]

private theorem switch_extend {n w : ℕ} (hn : 0 < n) (hw : 0 < w)
    (c : Fin n) (hc : 0 < c.val) (hc' : c.val < n-w)
    (p : Fin (w+1) → Bool) :
    ∃ x : Fin n→Bool, localPat hn x c = p ∧
      ∀ i, 1 ≤ i → i < n-w → i ≠ c.val →
        shiftParity (w:=w) hn x (i+1) = shiftParity (w:=w) hn x i := by
  let a : Fin w → Bool := fun j => p j.castSucc
  let b : Fin w → Bool := fun j => if j.val = 0 then p (Fin.last w) else p j.castSucc
  let x : Fin n → Bool := fun i => periodic w c.val hw a b false i.val
  refine ⟨x,?_,?_⟩
  · funext j
    have hj := j.isLt
    change periodic w c.val hw a b false ((c.val+j.val)%n) = p j
    rw [Nat.mod_eq_of_lt (by omega)]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · change periodic w c.val hw a b false (c.val+w) = p (Fin.last w)
      have he : residue w c.val c.val hw = ⟨0,hw⟩ := by
        simpa using residue_at w c.val 0 hw hw
      simp only [periodic,b,show c.val+w ≠ 0 by omega,show ¬ c.val+w ≤ c.val by omega,
        ite_false,ite_true,residue_add,he]
    · change periodic w c.val hw a b false (c.val+k.val) = p k.castSucc
      by_cases hk : k.val = 0
      · simp only [periodic,a,show c.val+k.val ≠ 0 by omega,
          show c.val+k.val ≤ c.val by omega,ite_false,ite_true,
          residue_at w c.val k.val hw k.isLt]
      · simp only [periodic,b,show c.val+k.val ≠ 0 by omega,show ¬ c.val+k.val ≤ c.val by omega,
          ite_false,residue_at w c.val k.val hw k.isLt,hk]
  · intro i hi hib hic
    apply slide_assignment hn x i (by omega)
    change periodic w c.val hw a b false ((i+w)%n) = periodic w c.val hw a b false i
    rw [Nat.mod_eq_of_lt (by omega)]
    exact periodic_shift w c.val i hw (by omega) hic a b _ fun j hj => by simp [a,b,hj]

private theorem parity_at {n w : ℕ} (hn : 0 < n) (x : Fin n → Bool) (c : ℕ)
    (hc : c+w ≤ n) (f : Fin w → Bool)
    (h : ∀ j : Fin w, x ⟨c+j.val,by have := j.isLt; omega⟩ = f j) :
    shiftParity (w:=w) hn x c = checksum f := by
  apply congrArg checksum
  funext j
  have hj := j.isLt
  simpa only [Nat.mod_eq_of_lt (by omega : c+j.val < n)] using h j

private theorem center_alone {n w : ℕ} (hn : 0 < n) (hw : 0 < w) (hbig : w+1 < n)
    (i : Fin n) (p : Fin (w+1)→Bool) (hp : p ∈ bad (centerTable n w) i) :
    ∃ x : Fin n→Bool, localPat hn x i = p ∧
      ∀ j, j ≠ i → centerTable n w j (localPat hn x j) = true := by
  let t := n-w
  have ht : 1 < t := by dsimp [t]; omega
  have htn : t+w=n := by dsimp [t]; omega
  have hp' := (Finset.mem_filter.mp hp).2
  have to_one (p : ZMod 2) (h : p ≠ 0) : p = 1 := (bit_cases p).resolve_left h
  have to_zero (p : ZMod 2) (h : p ≠ 1) : p = 0 := (bit_cases p).resolve_right h
  by_cases hi : i.val=0
  · have ph : checksum (fun j => p j.succ) = 1 :=
      to_one _ (by simpa [centerTable,hi] using hp')
    obtain ⟨x,hx,hv,hs⟩ := uniform_extend hn hw 1 (by omega) (by omega) (fun j => p j.succ) (p 0)
    have hP := (parity_at hn x 1 (by omega) _ hv).trans ph
    have hT : shiftParity (w:=w) hn x t = 1 :=
      (interval_constant (shiftParity (w:=w) hn x) 1 t (by omega) hs).trans hP
    refine ⟨x,?_,?_⟩
    · funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa [localPat,pos,hi] using hx
      · have hk := k.isLt
        simpa [localPat,pos,hi,Fin.val_succ,Nat.mod_eq_of_lt (by omega : k.val+1 < n),
          Nat.add_comm] using hv k
    · intro j hj
      have h0 : j.val≠0 := fun e => hj (Fin.ext (e.trans hi.symm))
      rw [directed_checks]
      by_cases hmid : j.val < t
      · have hh := hs j.val (by omega) hmid
        simp [h0,show j.val < n-w from hmid,hh]
      · by_cases he : j.val=t
        · rw [he]
          simpa [show n-w≠0 by omega,t] using hT
        · simp [h0,show ¬j.val<n-w from hmid,show j.val≠n-w from he]
  by_cases hend : i.val=t
  · have ph : checksum (fun j => p j.castSucc) = 0 :=
      to_zero _ (by
        have he : i.val=n-w := hend
        simp [centerTable,he,show n-w≠0 by omega] at hp'
        exact hp')
    obtain ⟨x,hx,hv,hs⟩ := uniform_extend hn hw t (by omega) htn.le (fun j => p j.castSucc)
      (p (Fin.last w))
    have hP := (parity_at hn x t htn.le _ hv).trans ph
    have hT : shiftParity (w:=w) hn x 1 = 0 :=
      (interval_constant (shiftParity (w:=w) hn x) 1 t (by omega) hs).symm.trans hP
    refine ⟨x,?_,?_⟩
    · funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simpa [localPat,pos,hend,htn] using hx
      · have hk := k.isLt
        simpa [localPat,pos,hend,Nat.mod_eq_of_lt (by omega : t+k.val < n)] using hv k
    · intro j hj
      have hE : j.val≠t := fun e => hj (Fin.ext (e.trans hend.symm))
      rw [directed_checks]
      by_cases h0 : j.val=0
      · simp [h0,hT]
      · by_cases hmid : j.val < t
        · have hh := hs j.val (by omega) hmid
          simp [h0,show j.val < n-w from hmid,hh]
        · simp [h0,show ¬j.val<n-w from hmid,show j.val≠n-w from hE]
  have hmid : i.val < t := by
    by_contra h
    simp [centerTable,hi,show ¬i.val<n-w from h,show i.val≠n-w from hend] at hp'
  have ph : checksum (fun j => p j.castSucc) = 0 ∧ checksum (fun j => p j.succ) ≠ 0 := by
    simpa [centerTable,hi,show i.val<n-w from hmid] using hp'
  obtain ⟨x,hx,hs⟩ := switch_extend hn hw i (by omega) hmid p
  have h₁ := shift_left (w:=w) hn x i
  have h₂ := shift_right (w:=w) hn x i
  rw [hx] at h₁ h₂
  have hleft : shiftParity (w:=w) hn x 1 = 0 :=
    (interval_constant (shiftParity (w:=w) hn x) 1 i.val (by omega)
      (fun j hj₁ hj₂ => hs j hj₁ (hj₂.trans hmid) hj₂.ne)).symm.trans (h₁.symm.trans ph.1)
  have hright : shiftParity (w:=w) hn x t = 1 :=
    (interval_constant (shiftParity (w:=w) hn x) (i.val+1) t (by omega)
      (fun j hj₁ hj₂ => hs j (by omega) hj₂ (by omega))).trans
        (h₂.symm.trans (to_one _ ph.2))
  refine ⟨x,hx,?_⟩
  intro j hj
  have hne : j.val ≠ i.val := fun e => hj (Fin.ext e)
  rw [directed_checks]
  by_cases h0 : j.val=0
  · simp [h0,hleft]
  by_cases hm : j.val<t
  · have hh := hs j.val (by omega) hm hne
    simp [h0,show j.val<n-w from hm,hh]
  by_cases he : j.val=t
  · rw [he]
    simpa [show n-w≠0 by omega,t] using hright
  · simp [h0,show ¬j.val<n-w from hm,show j.val≠n-w from he]

theorem main (n w : ℕ) (hw : 0 < w) (hwn : w ≤ n) :
    let hn := lt_of_lt_of_le hw hwn
    ∃ table : Window n w,
      (n-w+2)*2^(w-1) ≤ (formula hn table).card ∧
      ¬ Satisfiable (↑(formula hn table) : Set (Clause (Fin n))) ∧
      (∀ C ∈ formula hn table, Satisfiable
        (↑((formula hn table).erase C) : Set (Clause (Fin n)))) ∧
      ∀ π : List (Clause (Fin n)), IsRefutation (↑(formula hn table) : Set _) π →
        2*(formula hn table).card ≤ π.length+1 := by
  intro hn
  suffices e : ∃ table : Window n w,
      (n-w+2)*2^(w-1) ≤ (formula hn table).card ∧
      ¬ Satisfiable (↑(formula hn table) : Set (Clause (Fin n))) ∧
      (∀ C ∈ formula hn table, Satisfiable
        (↑((formula hn table).erase C) : Set (Clause (Fin n)))) by
    obtain ⟨table,hc,hu,hm⟩ := e
    exact ⟨table,hc,hu,hm,essential_bound (formula hn table) hm⟩
  by_cases h : n ≤ w+1
  · exact single_cover n w hw hwn h
  obtain ⟨hc,hu,hm⟩ := characterize hn (centerTable n w) (center_impossible hw (by omega))
    (center_alone hn hw (by omega))
  refine ⟨centerTable n w, ?_,hu,hm⟩
  rw [hc]
  cases w with
  | zero => omega
  | succ v =>
    rw [show v+1-1=v by omega]
    exact center_bounds n v (by omega)

end PEqualNP.Outside.L_pcx_213_aux

theorem PEqualNP.Outside.L_pcx_213 :
    ∀ (n w : ℕ) (hw : 0 < w) (hwn : w ≤ n),
  ∃ table : Fin n → (Fin (w + 1) → Bool) → Bool,
    let pos := fun (start : Fin n) (offset : Fin (w + 1)) =>
      (⟨(start.val + offset.val) % n, Nat.mod_lt _ (lt_of_lt_of_le hw hwn)⟩ : Fin n)
    let F : Finset (PEqualNP.ProofComplexity.Clause (Fin n)) := Finset.univ.biUnion (fun i : Fin n =>
        ((Finset.univ : Finset (Fin (w + 1) → Bool)).filter
          (fun p => table i p = false)).image (fun pat =>
            Finset.univ.image (fun j : Fin (w + 1) => (pos i j, !(pat j)))))
    (n - w + 2) * 2 ^ (w - 1) ≤ F.card ∧
    ¬ PEqualNP.ProofComplexity.Satisfiable (↑F : Set (PEqualNP.ProofComplexity.Clause (Fin n))) ∧
    (∀ C ∈ F, PEqualNP.ProofComplexity.Satisfiable
      (↑(F.erase C) : Set (PEqualNP.ProofComplexity.Clause (Fin n)))) ∧
    ∀ π : List (PEqualNP.ProofComplexity.Clause (Fin n)),
      PEqualNP.ProofComplexity.IsRefutation (↑F : Set _) π →
      2 * F.card ≤ π.length + 1 := by
  exact L_pcx_213_aux.main
