import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28387_aux

open PEqualNP.Pebble Finset

abbrev Cfg (n : ℕ) := Finset (Fin n)

def Ready {n : ℕ} (G : GateGraph n) (P : Cfg n) (v : Fin n) : Prop :=
  G.src v = true ∨ (G.p v ∈ P ∧ G.q v ∈ P)

lemma ready_mono {n : ℕ} {G : GateGraph n} {P Q : Cfg n} {v : Fin n}
    (h : P ⊆ Q) (hr : Ready G P v) : Ready G Q v :=
  hr.imp id fun e => ⟨h e.1,h e.2⟩

inductive Reach {n : ℕ} (G : GateGraph n) (w : ℕ) : Cfg n → Prop
  | start : Reach G w ∅
  | trim {P R} : Reach G w P → R ⊆ P → Reach G w R
  | place {R v} : Reach G w R → Ready G R v → v ∉ R →
      (insert v R).card ≤ w → Reach G w (insert v R)

lemma reach_mono {n : ℕ} {G : GateGraph n} {w W : ℕ} {P : Cfg n}
    (h : Reach G w P) (hw : w ≤ W) : Reach G W P := by
  induction h with
  | start => exact .start
  | trim _ hs ih => exact .trim ih hs
  | place _ hr hv hc ih => exact .place ih hr hv (hc.trans hw)

lemma reach_union {n : ℕ} {G : GateGraph n} {w W : ℕ} {P Q : Cfg n}
    (hP : Reach G W P) (hQ : Reach G w Q) (hW : P.card + w ≤ W) :
    Reach G W (P ∪ Q) := by
  induction hQ with
  | start => simpa using hP
  | trim _ hs ih =>
    apply Reach.trim ih
    intro v hv
    exact mem_union.mpr ((mem_union.mp hv).imp id (fun e=>hs e))
  | @place R v _ hr hv hc ih =>
    have eq : P ∪ insert v R=insert v (P ∪ R) := by
      ext j; simp only [mem_union,mem_insert]; tauto
    rw [eq]
    by_cases h : v∈P∪R
    · rwa [insert_eq_of_mem h]
    · refine .place ih (ready_mono subset_union_right hr) h ?_
      rw [←eq]
      exact (card_union_le _ _).trans (le_trans (Nat.add_le_add_left hc _) hW)

lemma reach_trace {n : ℕ} {G : GateGraph n} {w : ℕ} {P : Cfg n}
    (h : Reach G w P) :
    ∃ L : List (Cfg n), List.IsChain (Step G.BlackMove) (∅::L) ∧
      P ⊆ L.getLastD ∅ ∧ ∀ K∈L, K.card≤w := by
  induction h with
  | start => exact ⟨[],by simp,by simp,by simp⟩
  | trim _ hs ih =>
    obtain ⟨L,hl,hp,hc⟩ := ih
    exact ⟨L,hl,hs.trans hp,hc⟩
  | @place R v _ hr hv hc ih =>
    obtain ⟨L,hl,hp,hsize⟩ := ih
    let K := insert v R
    have move : Step G.BlackMove (L.getLastD ∅) K := by
      refine ⟨R,{v},hp,⟨v,rfl,hv,hr⟩,?_⟩
      ext j; simp [K]
    refine ⟨L++[K],?_,?_,?_⟩
    · change List.IsChain (Step G.BlackMove) ((∅::L)++[K])
      apply List.IsChain.append hl (List.isChain_singleton _)
      intro p hp q hq
      have ep : L.getLastD ∅=p := by simpa [List.getLast?_cons] using hp
      have eq : K=q := by simpa using hq
      simpa only [ep,eq] using move
    · simp [K]
    · intro U hu
      rcases List.mem_append.mp hu with hu|hu
      · exact hsize U hu
      · rw [List.mem_singleton.mp hu]
        exact hc

lemma reach_price {n : ℕ} {G : GateGraph n} {w : ℕ} {x : Fin n}
    (h : Reach G w ({x} : Cfg n)) : PriceLe G.BlackMove x w := by
  obtain ⟨L,hl,hs,hc⟩ := reach_trace h
  have hm : x∈L.getLastD ∅ := hs (mem_singleton_self _)
  have hn : L≠[] := by rintro rfl; simp at hm
  have eq : L.getLastD ∅=L.getLast hn := by simp [List.getLast?_eq_some_getLast hn]
  rw [eq] at hm
  exact ⟨L,hl,⟨_,List.getLast_mem hn,hm⟩,hc⟩

lemma upper {n : ℕ} (G : GateGraph n) (h : Fin n → ℕ)
    (ht : ∀ v, G.src v = false → h (G.p v)<h v ∧ h (G.q v)<h v) :
    ∀ v, PriceLe G.BlackMove v (h v+2) := by
  suffices R : ∀ v, Reach G (h v+2) ({v} : Cfg n) from fun v => reach_price (R v)
  have H : ∀ k (v : Fin n), h v=k → Reach G (k+2) ({v} : Cfg n) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hv
      cases e : G.src v
      · obtain ⟨hp,hq⟩ := ht v e
        let p := G.p v
        let q := G.q v
        have hp' : h p<k := hv ▸ hp
        have hq' : h q<k := hv ▸ hq
        have rp : Reach G (k+2) ({p} : Cfg n) :=
          reach_mono (ih (h p) hp' p rfl) (by omega)
        have r : Reach G (k+2) (({p}:Cfg n)∪{q}) :=
          reach_union rp (ih (h q) hq' q rfl) (by simp; omega)
        have ne : v∉(({p}:Cfg n)∪{q}) := by
          simpa [p,q] using And.intro (ne_of_gt (G.p_lt v e)) (ne_of_gt (G.q_lt v e))
        apply Reach.trim (Reach.place r (Or.inr ⟨by simp [p],by simp [q]⟩) ne ?_)
          (singleton_subset_iff.mpr (mem_insert_self _ _))
        have hu : (({p}:Cfg n)∪{q}).card≤2 := by
          have := card_union_le ({p}:Cfg n) {q}
          simpa using this
        have := card_insert_le v (({p}:Cfg n)∪{q})
        omega
      · simpa using (Reach.place (G:=G) (w:=k+2) (R:=∅) (v:=v)
          .start (Or.inl e) (by simp) (by simp))
  intro v
  exact H (h v) v rfl

def Loose {n : ℕ} (G : GateGraph n) (P Q : Cfg n) : Prop :=
  Q ⊆ P ∨ Step G.BlackMove P Q

def Trace {n : ℕ} (G : GateGraph n) (K w : ℕ) (S : ℕ → Cfg n) : Prop :=
  S 0=∅ ∧ (∀ i, i<K → Loose G (S i) (S (i+1))) ∧
  ∀ i, i≤K → (S i).card≤w

lemma chain_index {α : Type} {r : α → α → Prop} (a : α) (L : List α)
    (h : List.IsChain r L) (i : ℕ) (hi : i+1<L.length) :
    r (L.getD i a) (L.getD (i+1) a) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons u L ih =>
    cases L with
    | nil => simp at hi
    | cons v L =>
      obtain ⟨b,l,hb,ht,eq⟩ := ((List.isChain_cons_iff r u _).mp h).resolve_left (by simp)
      cases eq
      cases i with
      | zero => exact hb
      | succ i =>
        have he : i+1<(v::L).length := by simp only [List.length_cons] at hi ⊢; omega
        simpa only [List.getD_cons_succ] using ih ht i he

lemma price_trace {n : ℕ} {G : GateGraph n} {x : Fin n} {w : ℕ}
    (h : PriceLe G.BlackMove x w) :
    ∃ (K : ℕ) (S : ℕ → Cfg n), Trace G K w S ∧ x∈S K := by
  obtain ⟨L,hl,⟨U,hU,hx⟩,hc⟩ := h
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hU
  let S (i : ℕ) := (∅::L).getD i ∅
  refine ⟨j+1,S,⟨rfl,?_,?_⟩,?_⟩
  · intro i hi
    exact Or.inr (chain_index ∅ _ hl i (by simp; omega))
  · rintro (_|i) hi
    · simp [S]
    · change (L.getD i ∅).card ≤ w
      have he : i<L.length := by omega
      rw [List.getD_eq_getElem _ _ he]
      exact hc _ (List.getElem_mem _)
  · change x∈L.getD j ∅
    rwa [List.getD_eq_getElem _ _ hj,eq]

lemma placed {n : ℕ} {G : GateGraph n} {K w : ℕ} {S : ℕ→Cfg n} {x : Fin n}
    (h : Trace G K w S) (hn : G.src x=false) (hx : x∈S K) :
    ∃ i, i<K ∧ G.p x∈S i ∧ G.q x∈S i ∧ G.gate x⊆S (i+1) := by
  induction K with
  | zero => rw [h.1] at hx; simp at hx
  | succ K ih =>
    by_cases hm : x∈S K
    · obtain ⟨i,hi,hp,hq,hg⟩ := ih ⟨h.1,fun i hi=>h.2.1 i (by omega),
        fun i hi=>h.2.2 i (by omega)⟩ hm
      exact ⟨i,by omega,hp,hq,hg⟩
    · rcases h.2.1 K (by omega) with he|⟨R,U,hR,⟨v,rfl,hv,hr⟩,hS⟩
      · exact (hm (he hx)).elim
      have hx' : x∈({v}:Cfg n) := (mem_union.mp (hS ▸ hx)).resolve_left fun e=>hm (hR e)
      have eql : x=v := mem_singleton.mp hx'
      subst v
      have hpq : G.p x∈R ∧ G.q x∈R := hr.resolve_left (by simp [hn])
      refine ⟨K,by omega,hR hpq.1,hR hpq.2,?_⟩
      rw [hS]
      simp [GateGraph.gate,insert_subset_iff,hpq.1,hpq.2]

lemma gate_three {n : ℕ} (G : GateGraph n) (x : Fin n) (hn : G.src x=false) :
    (G.gate x).card=3 := by
  have ep := ne_of_gt (G.p_lt x hn)
  have eq := ne_of_gt (G.q_lt x hn)
  rw [GateGraph.gate,card_insert_of_notMem (by simpa [ep,eq]),
    card_insert_of_notMem (by simpa using G.p_ne x hn),card_singleton]

lemma gate_bound {n : ℕ} {G : GateGraph n} {K w : ℕ} {S : ℕ→Cfg n} {x : Fin n}
    (h : Trace G K w S) (hn : G.src x=false) (hx : x∈S K) : 3≤w := by
  obtain ⟨i,hi,_,_,hg⟩ := placed h hn hx
  have hl := (card_le_card hg).trans (h.2.2 (i+1) (by omega))
  rwa [gate_three G x hn] at hl

def Tree {n : ℕ} (G : GateGraph n) (x : Fin n) : Prop :=
  ∀ v, G.Desc v x → G.src v=false → ∀ u, ¬ (G.Desc u (G.p v) ∧ G.Desc u (G.q v))

lemma pred_desc {n : ℕ} (G : GateGraph n) {x : Fin n} (hn : G.src x=false) :
    G.Desc (G.p x) x ∧ G.Desc (G.q x) x :=
  ⟨Relation.ReflTransGen.single ⟨hn,Or.inl rfl⟩,Relation.ReflTransGen.single ⟨hn,Or.inr rfl⟩⟩

lemma project_step {n : ℕ} (G : GateGraph n) (A : Fin n → Prop) [DecidablePred A]
    (closed : ∀ v, A v → G.src v=false → A (G.p v) ∧ A (G.q v))
    {P Q : Cfg n} (step : Loose G P Q) : Loose G (P.filter A) (Q.filter A) := by
  rcases step with sub|⟨R,_,hR,⟨v,rfl,hv,hr⟩,hQ⟩
  · exact Or.inl (filter_subset_filter _ sub)
  · rw [hQ]
    by_cases ha : A v
    · right
      refine ⟨R.filter A,{v},filter_subset_filter _ hR,⟨v,rfl,fun e=>hv (mem_filter.mp e).1,?_⟩,?_⟩
      · rcases hr with hs|⟨hp,hq⟩
        · exact Or.inl hs
        · by_cases hs : G.src v=false
          · exact Or.inr ⟨mem_filter.mpr ⟨hp,(closed _ ha hs).1⟩,
                           mem_filter.mpr ⟨hq,(closed _ ha hs).2⟩⟩
          · exact Or.inl (Bool.eq_true_of_not_eq_false hs)
      · ext p
        simp only [mem_filter,mem_union,mem_singleton]
        constructor
        · rintro ⟨hp,hA⟩
          exact hp.imp (fun e=>⟨e,hA⟩) id
        · rintro (⟨hp,ha'⟩|rfl)
          · exact ⟨Or.inl hp,ha'⟩
          · exact ⟨Or.inr rfl,ha⟩
    · left
      intro p hp
      obtain ⟨hs,hA⟩ := mem_filter.mp hp
      rcases mem_union.mp hs with h|h
      · exact mem_filter.mpr ⟨hR h,hA⟩
      · exact (ha (mem_singleton.mp h ▸ hA)).elim

lemma choose_subtrace {n : ℕ} {G : GateGraph n} {K w : ℕ} {S : ℕ→Cfg n}
    (tr : Trace G K w S) {i : ℕ} (hi : i ≤ K)
    (A B : Fin n→Prop) [DecidablePred A] [DecidablePred B]
    (dis : ∀ u, ¬ (A u ∧ B u)) :
    ∃ t : ℕ, t ≤ i ∧ (((S t).filter A=∅) ∨ ((S t).filter B=∅)) ∧
      (∀ j : ℕ, t < j → j ≤ i → ((S j).filter A).card ≤ w - 1 ∧ ((S j).filter B).card ≤ w - 1) := by
  let E (j : ℕ) := (S j).filter A=∅ ∨ (S j).filter B=∅
  let t := Nat.findGreatest E i
  have h0 : E 0 := Or.inl (by rw [tr.1]; simp)
  have et : E t := Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨t,Nat.findGreatest_le i,et,?_⟩
  intro j ht hj
  have he : ¬ E j := fun e=>Nat.not_le_of_gt ht (Nat.le_findGreatest hj e)
  have a : ((S j).filter A).Nonempty := nonempty_iff_ne_empty.mpr (fun e=>he (Or.inl e))
  have b : ((S j).filter B).Nonempty := nonempty_iff_ne_empty.mpr (fun e=>he (Or.inr e))
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  have al : (S j).filter A ⊂ S j := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,fun e=>?_⟩
    have hp : v∈(S j).filter A := e.symm ▸ (mem_filter.mp hv).1
    exact dis v ⟨(mem_filter.mp hp).2,(mem_filter.mp hv).2⟩
  have bl : (S j).filter B ⊂ S j := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,fun e=>?_⟩
    have hp : u∈(S j).filter B := e.symm ▸ (mem_filter.mp hu).1
    exact dis u ⟨(mem_filter.mp hu).2,(mem_filter.mp hp).2⟩
  have cap := tr.2.2 j (hj.trans hi)
  have a' := card_lt_card al
  have b' := card_lt_card bl
  omega

lemma project_trace {n : ℕ} {G : GateGraph n} {K w : ℕ} {S : ℕ→Cfg n}
    (tr : Trace G K w S) {i t : ℕ} (hi : i ≤ K) (ht : t ≤ i)
    (A : Fin n→Prop) [DecidablePred A]
    (closed : ∀ v, A v → G.src v=false → A (G.p v) ∧ A (G.q v))
    (first : (S t).filter A=∅)
    (cap : ∀ j : ℕ, t < j → j ≤ i → ((S j).filter A).card ≤ w - 1) :
    Trace G (i-t) (w-1) (fun j=>(S (t+j)).filter A) := by
  refine ⟨by simpa using first,?_ ,?_⟩
  · intro j hj
    change Loose G ((S (t+j)).filter A) ((S (t+(j+1))).filter A)
    rw [←Nat.add_assoc]
    exact project_step G A closed (tr.2.1 (t+j) (by omega))
  · rintro (_|j) hj
    · simpa [first]
    · exact cap (t+(j+1)) (by omega) (by omega)

lemma lower {n : ℕ} (G : GateGraph n) (d : Fin n→ℕ)
    (d0 : ∀ v, G.src v=true → d v=0)
    (dp : ∀ v, G.src v=false → d v≤d (G.p v)+1 ∧ d v≤d (G.q v)+1)
    (k : ℕ) {x : Fin n} {K w : ℕ} {S : ℕ→Cfg n}
    (tree : Tree G x) (depth : k+1≤d x) (tr : Trace G K w S) (hit : x∈S K) :
    k+3≤w := by
  classical
  induction k generalizing x K w S with
  | zero =>
    have hn : G.src x=false := Bool.eq_false_of_not_eq_true (fun e=>by have := d0 x e; omega)
    exact gate_bound tr hn hit
  | succ k ih =>
    have hn : G.src x=false := Bool.eq_false_of_not_eq_true (fun e=>by have := d0 x e; omega)
    obtain ⟨i,hi,hp,hq,_⟩ := placed tr hn hit
    obtain ⟨ep,eq⟩ := pred_desc G hn
    obtain ⟨dp',dq'⟩ := dp x hn
    let A (u : Fin n) := G.Desc u (G.p x)
    let B (u : Fin n) := G.Desc u (G.q x)
    have dis : ∀ u, ¬ (A u ∧ B u) := tree x .refl hn
    have a : G.p x∈(S i).filter A := mem_filter.mpr ⟨hp,.refl⟩
    have b : G.q x∈(S i).filter B := mem_filter.mpr ⟨hq,.refl⟩
    obtain ⟨t,ht,he,hcap⟩ := choose_subtrace tr hi.le A B dis
    have endtime : t+(i-t)=i := by omega
    rcases he with ha|hb
    · have ta : Tree G (G.p x) := fun v hv s=>tree v (hv.trans ep) s
      have pred (v : Fin n) (hv : A v) (nv : G.src v=false) : A (G.p v) ∧ A (G.q v) :=
        ⟨(pred_desc G nv).1.trans hv,(pred_desc G nv).2.trans hv⟩
      have tr' := project_trace tr hi.le ht A pred ha (fun j h1 h2=>(hcap j h1 h2).1)
      have h' : G.p x∈(S (t+(i-t))).filter A := endtime.symm ▸ a
      have bound := ih ta (by omega) tr' h'
      omega
    · have tb : Tree G (G.q x) := fun v hv s=>tree v (hv.trans eq) s
      have pred (v : Fin n) (hv : B v) (nv : G.src v=false) : B (G.p v) ∧ B (G.q v) :=
        ⟨(pred_desc G nv).1.trans hv,(pred_desc G nv).2.trans hv⟩
      have tr' := project_trace tr hi.le ht B pred hb (fun j h1 h2=>(hcap j h1 h2).2)
      have h' : G.q x∈(S (t+(i-t))).filter B := endtime.symm ▸ b
      have bound := ih tb (by omega) tr' h'
      omega

end PEqualNP.Outside.L_lib_28387_aux

open PEqualNP.Outside.L_lib_28387_aux in
theorem PEqualNP.Outside.L_lib_28387 :
    ∀ (n : ℕ) (G : PEqualNP.Pebble.GateGraph n),
  (∀ h : Fin n → ℕ, (∀ v : Fin n, G.src v = false → h (G.p v) < h v ∧ h (G.q v) < h v) →
      ∀ x : Fin n, PEqualNP.Pebble.PriceLe G.BlackMove x (h x + 2)) ∧
  (∀ (x : Fin n) (w : ℕ), G.src x = false → PEqualNP.Pebble.PriceLe G.BlackMove x w → 3 ≤ w) ∧
  (∀ (d : Fin n → ℕ) (x : Fin n) (w : ℕ),
      (∀ v : Fin n, G.src v = true → d v = 0) →
      (∀ v : Fin n, G.src v = false → d v ≤ d (G.p v) + 1 ∧ d v ≤ d (G.q v) + 1) →
      (∀ v : Fin n, G.Desc v x → G.src v = false → ∀ u : Fin n, ¬ (G.Desc u (G.p v) ∧ G.Desc u (G.q v))) →
      1 ≤ d x → PEqualNP.Pebble.PriceLe G.BlackMove x w → d x + 2 ≤ w) := by
  intro n G
  refine ⟨upper G,?_ ,?_⟩
  · intro x w hn h
    obtain ⟨K,S,tr,hit⟩ := price_trace h
    exact gate_bound tr hn hit
  · intro d x w d0 dp tree hpos h
    obtain ⟨K,S,tr,hit⟩ := price_trace h
    have bound := lower G d d0 dp (d x-1) tree (by omega) tr hit
    omega
