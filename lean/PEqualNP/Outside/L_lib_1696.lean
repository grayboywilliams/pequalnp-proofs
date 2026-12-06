import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1696_aux

open Finset
open scoped Classical

noncomputable section PoolCore

abbrev Mask (p : ℕ) := Finset (Fin p)

def Hit {n : ℕ} (G : Finset (Fin n×Fin n)) (C : Finset (Fin n)) :=
  ∀ e∈G, e.1∈C ∨ e.2∈C

def Bip {n : ℕ} (G : Finset (Fin n×Fin n)) (U S : Finset (Fin n)) :=
  ∀ e∈G, e.1∈U → e.2∈U → (e.1∈S ↔ e.2∉S)

def Hits {p : ℕ} (F : Finset (Mask p)) (T : Mask p) :=
  ∀ X∈F, ∃ i∈T, i∈X

lemma not_hits {p : ℕ} (F : Finset (Mask p)) (S : Mask p) :
    ¬ Hits F S ↔ ∃ Q∈F, Disjoint S Q := by
  unfold Hits
  simp only [not_forall,not_exists,not_and,disjoint_left]
  constructor
  · rintro ⟨Q,hQ,h⟩
    exact ⟨Q,hQ,fun i hi => h i hi⟩
  · rintro ⟨Q,hQ,h⟩
    exact ⟨Q,hQ,fun i hi => h hi⟩

def Minimal {p : ℕ} (F : Finset (Mask p)) (T : Mask p) :=
  Hits F T ∧ ∀ i∈T, ¬ Hits F (T.erase i)

def Criterion {p d : ℕ} (F : Finset (Mask p)) :=
  ∃ (S : Mask p) (pieces : Fin (2^d)→Finset (Mask p)),
    (∀ j, (pieces j).Nonempty ∧ pieces j⊆F) ∧
    (∀ Q∈F, ∃ j, Q∈pieces j) ∧
    ∀ j T, Minimal F T →
      (∃ i∈T, Hits (pieces j) {i}) ∨
      ∃ i∈T, ∃ k∈T, i∈S ∧ k∉S ∧ Hits (pieces j) {i,k}

def probes {p n : ℕ} (a : Fin p→ℕ) (fam : Finset (Mask p)) (G : Finset (Fin n×Fin n))
    (port : Fin p→Fin n) (w : Fin n→ℕ) (K : ℕ) :=
  ∀ (t : ℕ) (A : Finset (Fin p×Fin t)) (F : Finset (Fin t×Fin t)),
    (∀ e∈F, e.1<e.2) → ∀ b : ℕ,
    (∃ C I, Hit G C ∧ Hit F I ∧ (∀ e∈A, port e.1∈C ∨ e.2∈I) ∧ C.sum w+I.card≤K+b) ↔
      ∃ Q∈fam, ∃ L : Mask p, ∃ I, L⊆Q ∧ Hit F I ∧
        (∀ e∈A, e.1∈Q → e.1∈L ∨ e.2∈I) ∧ L.sum a+I.card≤b

def Pool {p : ℕ} (a : Fin p→ℕ) (d : ℕ) (fam : Finset (Mask p)) (bounded : Bool) :=
  ∃ (n K : ℕ) (G : Finset (Fin n×Fin n)) (port : Fin p→Fin n) (w : Fin n→ℕ),
    (∀ e∈G, e.1<e.2) ∧ Function.Injective port ∧ (∀ i, w (port i)=a i) ∧
    (bounded=true → n≤5*d+4*p+2+(3*(p+(p*p)/4)+1)*2^d) ∧
    (∃ D S : Finset (Fin n), D.card≤d ∧ Bip G (univ\D) S) ∧
    (∀ b, (∃ C, Hit G C ∧ C.sum w≤b) ↔ K≤b) ∧ probes a fam G port w K

def Required {p t : ℕ} (A : Finset (Fin p×Fin t)) (I : Finset (Fin t)) : Mask p :=
  univ.filter (fun i => ∃ j∉I,(i,j)∈A)

def coversPorts {p n : ℕ} (s : Fin p→Fin n) (C : Finset (Fin n)) (R : Mask p) :=
  ∀ i∈R, s i∈C

lemma require_spec {p n t : ℕ} (A : Finset (Fin p×Fin t)) (I : Finset (Fin t))
    (s : Fin p→Fin n) (C : Finset (Fin n)) :
    (∀ e∈A, s e.1∈C ∨ e.2∈I) ↔ coversPorts s C (Required A I) := by
  constructor
  · intro h i hi
    obtain ⟨j,hj,he⟩ := (mem_filter.mp hi).2
    exact (h (i,j) he).resolve_right hj
  · intro h e he
    by_cases hh : e.2∈I
    · exact Or.inr hh
    · exact Or.inl (h e.1 (mem_filter.mpr ⟨mem_univ _,e.2,hh,he⟩))

def Query {p n : ℕ} (a : Fin p→ℕ) (fam : Finset (Mask p)) (G : Finset (Fin n×Fin n))
    (s : Fin p→Fin n) (w : Fin n→ℕ) (K : ℕ) :=
  ∀ (R : Mask p) (b : ℕ),
    (∃ C, Hit G C ∧ coversPorts s C R ∧ C.sum w≤K+b) ↔
      ∃ Q∈fam, (R∩Q).sum a≤b

lemma queries_probe {p n : ℕ} {a : Fin p→ℕ} {fam : Finset (Mask p)} {G : Finset (Fin n×Fin n)}
    {s : Fin p→Fin n} {w : Fin n→ℕ} {K : ℕ}
    (hK : ∀ C, Hit G C → K≤C.sum w) (hQ : Query a fam G s w K) :
    probes a fam G s w K := by
  intro t A F hF b
  constructor
  · rintro ⟨C,I,hC,hI,hA,hb⟩
    let R := Required A I
    have hc := hK C hC
    obtain ⟨Q,hq,hprice⟩ := (hQ R (b-I.card)).mp
      ⟨C,hC,(require_spec A I s C).mp hA,by omega⟩
    refine ⟨Q,hq,R∩Q,I,inter_subset_right,hI,?_,by omega⟩
    intro e he hq
    by_cases hi : e.2∈I
    · exact Or.inr hi
    · exact Or.inl (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e.2,hi,he⟩,hq⟩)
  · rintro ⟨Q,hQmem,L,I,hl,hi,hA,hb⟩
    let R := Required A I
    have sub : R∩Q⊆L := by
      intro i hin
      obtain ⟨hr,hq⟩ := mem_inter.mp hin
      obtain ⟨j,hne,hAj⟩ := (mem_filter.mp hr).2
      exact (hA (i,j) hAj hq).resolve_right hne
    have hprice : (R∩Q).sum a≤L.sum a :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    obtain ⟨C,hc,hR,hpay⟩ := (hQ R (b-I.card)).mpr ⟨Q,hQmem,by omega⟩
    exact ⟨C,I,hc,hi,(require_spec A I s C).mpr hR,by omega⟩

lemma weights_zero {p : ℕ} {a : Fin p→ℕ} (ha : ∀ i, 0<a i) {L : Mask p}
    (h : L.sum a=0) : L=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hh := single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) hi
  have hp := ha i
  change (∑ x∈L,a x)=0 at h
  omega

lemma zero_profile {p n : ℕ} {a : Fin p→ℕ} (ha : ∀ i, 0<a i)
    {fam : Finset (Mask p)} {G : Finset (Fin n×Fin n)} {s : Fin p→Fin n} {w : Fin n→ℕ} {K : ℕ}
    (hK : ∀ C, Hit G C → K≤C.sum w) (hp : probes a fam G s w K)
    (R : Mask p) :
    (∃ C, Hit G C ∧ coversPorts s C R ∧ C.sum w=K) ↔ ∃ Q∈fam, Disjoint R Q := by
  let A := R ×ˢ (univ : Finset (Fin 1))
  have H := hp 1 A ∅ (by simp) 0
  constructor
  · rintro ⟨C,hC,hR,hCw⟩
    obtain ⟨Q,hq,L,I,hL,hI,hAj,hCost⟩ := H.mp ⟨C,∅,hC,by simp [Hit],by
      intro e he
      exact Or.inl (hR e.1 (mem_product.mp he).1),by simp [hCw]⟩
    have hL0 : L.sum a=0 := by omega
    have hI0 : I=∅ := card_eq_zero.mp (by omega)
    refine ⟨Q,hq,disjoint_left.mpr fun i hi hq => ?_⟩
    have h0 := hAj (i,0) (mem_product.mpr ⟨hi,mem_univ _⟩) hq
    simpa [weights_zero ha hL0,hI0] using h0
  · rintro ⟨Q,hq,hd⟩
    obtain ⟨C,I,hC,hI,hA,hPrice⟩ := H.mpr ⟨Q,hq,∅,∅,empty_subset _,by simp [Hit],by
      intro e he hq
      exact (disjoint_left.mp hd (mem_product.mp he).1 hq).elim,by simp⟩
    have hlow := hK C hC
    have hi : I=∅ := card_eq_zero.mp (by omega)
    refine ⟨C,hC,fun i hi' => ?_,by omega⟩
    have e := hA (i,0) (mem_product.mpr ⟨hi',mem_univ _⟩)
    simpa [hi] using e

lemma find_minimal {p : ℕ} {fam : Finset (Mask p)} {R : Mask p} (h : Hits fam R) :
    ∃ T⊆R, Minimal fam T := by
  let A := R.powerset.filter (Hits fam)
  have ne : A.Nonempty := ⟨R,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image A Finset.card ne
  have hS := mem_powerset.mp (mem_filter.mp hs).1
  refine ⟨S,hS,(mem_filter.mp hs).2,fun i hi h => ?_⟩
  have he := hmin (S.erase i) (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset i S).trans hS),h⟩)
  exact (not_le_of_gt (card_erase_lt_of_mem hi)) he

lemma no_forbidden_completes {p d : ℕ} {S : Mask p} {fam : Finset (Mask p)}
    {pieces : Fin (2^d)→Finset (Mask p)}
    (H : ∀ j T, Minimal fam T → (∃ i∈T, Hits (pieces j) {i}) ∨
          ∃ i∈T, ∃ k∈T, i∈S ∧ k∉S ∧ Hits (pieces j) {i,k})
    (j : Fin (2^d)) (R : Mask p)
    (hs : ∀ i∈R, ¬ Hits (pieces j) {i})
    (hc : ∀ i∈R, ∀ k∈R, i∈S → k∉S → ¬ Hits (pieces j) {i,k}) :
    ∃ Q∈fam, Disjoint R Q := by
  apply (not_hits fam R).mp
  intro h
  obtain ⟨T,hT,hm⟩ := find_minimal h
  rcases H j T hm with h|h
  · obtain ⟨i,hi,hh⟩ := h
    exact hs i (hT hi) hh
  · obtain ⟨i,hi,k,hk,hs',hk',hh⟩ := h
    exact hc i (hT hi) k (hT hk) hs' hk' hh

end PoolCore

end PEqualNP.Outside.L_lib_1696_aux

namespace PEqualNP.Outside.L_lib_1696_aux

open Finset
open scoped Classical

noncomputable section PoolNec

variable {p n : ℕ}

def mix (S C D : Finset (Fin n)) :=
  (S∩(C∪D)) ∪ ((univ\S)∩(C∩D))

lemma mix_spec (S C D : Finset (Fin n)) (i : Fin n) :
    i∈mix S C D ↔ if i∈S then i∈C ∨ i∈D else i∈C ∧ i∈D := by
  by_cases h : i∈S <;> simp [mix,h]

lemma mix_both (S C D : Finset (Fin n)) (i : Fin n) (ha : i∈C) (hb : i∈D) :
    i∈mix S C D := by
  rw [mix_spec]
  split <;> tauto

lemma mix_balance (w : Fin n→ℕ) (S C D : Finset (Fin n)) :
    (mix S C D).sum w+(mix (univ\S) C D).sum w = C.sum w+D.sum w := by
  have e (C : Finset (Fin n)) : (∑ i : Fin n, if i∈C then w i else 0)=C.sum w := by
    rw [← sum_filter]
    apply sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp
  rw [← e,← e,← e,← e,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  by_cases a : v∈C <;> by_cases b : v∈D <;> by_cases s : v∈S <;>
    simp [mix_spec,a,b,s]

lemma mix_legal {G : Finset (Fin n×Fin n)} {H S C D : Finset (Fin n)}
    (hB : Bip G (univ\H) S) (hC : Hit G C) (hD : Hit G D)
    (hEq : ∀ i∈H, i∈C ↔ i∈D) : Hit G (mix S C D) := by
  intro e he
  have hc := hC e he
  have hd := hD e he
  have h₀ : e.1∉H → e.2∉H → (e.1∈S ↔ e.2∉S) :=
    fun h0 h1 => hB e he (mem_sdiff.mpr ⟨mem_univ _,h0⟩) (mem_sdiff.mpr ⟨mem_univ _,h1⟩)
  have h₁ := hEq e.1
  have h₂ := hEq e.2
  rw [mix_spec,mix_spec]
  by_cases d₀ : e.1∈H <;> by_cases d₁ : e.2∈H <;>
    by_cases s₀ : e.1∈S <;> by_cases s₁ : e.2∈S <;>
    simp [d₀,d₁,s₀,s₁] at h₀ h₁ h₂ ⊢ <;> tauto

lemma flip_bip {G : Finset (Fin n×Fin n)} {H S : Finset (Fin n)}
    (hB : Bip G (univ\H) S) : Bip G (univ\H) (univ\S) := by
  intro e he h₁ h₂
  have h := hB e he h₁ h₂
  simp only [mem_sdiff,mem_univ,true_and]
  tauto

def sector {G : Finset (Fin n×Fin n)} (K : ℕ) (w : Fin n→ℕ) (H P : Finset (Fin n))
    (C : Finset (Fin n)) := Hit G C ∧ C.sum w=K ∧ C∩H=P

lemma sector_mix {G : Finset (Fin n×Fin n)} {K : ℕ} {w : Fin n→ℕ} {H P S C D : Finset (Fin n)}
    (hB : Bip G (univ\H) S) (hK : ∀ C, Hit G C → K≤C.sum w)
    (hC : sector (G:=G) K w H P C) (hD : sector (G:=G) K w H P D) :
    sector (G:=G) K w H P (mix S C D) ∧ sector (G:=G) K w H P (mix (univ\S) C D) := by
  have he : C∩H=D∩H := hC.2.2.trans hD.2.2.symm
  have eq (i : Fin n) (hi : i∈H) : i∈C ↔ i∈D := by
    constructor <;> intro h
    · exact (mem_inter.mp (he ▸ mem_inter.mpr ⟨h,hi⟩)).1
    · exact (mem_inter.mp (he.symm ▸ mem_inter.mpr ⟨h,hi⟩)).1
  have H1 := mix_legal hB hC.1 hD.1 eq
  have H2 := mix_legal (flip_bip hB) hC.1 hD.1 eq
  have L1 := hK _ H1
  have L2 := hK _ H2
  have h := mix_balance w S C D
  rw [hC.2.1,hD.2.1] at h
  have keep (R : Finset (Fin n)) : mix R C D ∩ H = P := by
    rw [← hC.2.2]
    ext i
    by_cases hi : i∈H
    · rw [mem_inter,mem_inter,mix_spec,(eq i hi)]
      split <;> tauto
    · simp [hi]
  exact ⟨⟨H1,by omega,keep _⟩,⟨H2,by omega,keep _⟩⟩

lemma union_side (s : Fin p→Fin n) (S : Finset (Fin n)) (P : Finset (Fin n)→Prop)
    (close : ∀ C D, P C → P D → P (mix S C D)) (A R : Mask p)
    (side : ∀ i∈A, s i∈S)
    (base : ∃ C, P C ∧ coversPorts s C R)
    (local_cover : ∀ i∈A, ∃ C, P C ∧ coversPorts s C R ∧ s i∈C) :
    ∃ C, P C ∧ coversPorts s C R ∧ coversPorts s C A := by
  induction A using Finset.induction_on with
  | empty => obtain ⟨C,hc,hr⟩ := base; exact ⟨C,hc,hr,by simp [coversPorts]⟩
  | insert i A hi ih =>
    obtain ⟨C,hc,hR,hA⟩ := ih
      (fun j hj => side j (mem_insert_of_mem hj)) (fun j hj => local_cover j (mem_insert_of_mem hj))
    obtain ⟨D,hd,hRD,hI⟩ := local_cover i (mem_insert_self _ _)
    refine ⟨mix S C D,close C D hc hd,fun j hj => mix_both S C D _ (hR j hj) (hRD j hj),?_⟩
    intro j hj
    rw [mix_spec,if_pos (side j hj)]
    rcases mem_insert.mp hj with rfl|h
    · exact Or.inr hI
    · exact Or.inl (hA j h)

lemma all_cover (s : Fin p→Fin n) (S : Finset (Fin n)) (P : Finset (Fin n)→Prop)
    (h0 : ∃ C, P C) (hL : ∀ C D, P C → P D → P (mix S C D))
    (hR : ∀ C D, P C → P D → P (mix (univ\S) C D))
    (T : Mask p) (single : ∀ i∈T, ∃ C, P C ∧ s i∈C)
    (cross : ∀ i∈T, ∀ j∈T, s i∈S → s j∉S → ∃ C, P C ∧ s i∈C ∧ s j∈C) :
    ∃ C, P C ∧ coversPorts s C T := by
  let L := T.filter (fun i => s i∈S)
  let R := T.filter (fun i => s i∉S)
  have side (i) (hi : i∈L) : s i∈S := (mem_filter.mp hi).2
  have side' (i) (hi : i∈R) : s i∈univ\S := mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have left : ∃ C, P C ∧ coversPorts s C L := by
    obtain ⟨C,hc,_,ht⟩ := union_side s S P hL L ∅ side (by
      obtain ⟨C,hc⟩ := h0
      exact ⟨C,hc,by simp [coversPorts]⟩) (by
      intro i hi
      obtain ⟨C,hc,he⟩ := single i (mem_filter.mp hi).1
      exact ⟨C,hc,by simp [coversPorts],he⟩)
    exact ⟨C,hc,ht⟩
  have right (j : Fin p) (hj : j∈R) : ∃ C, P C ∧ coversPorts s C L ∧ s j∈C := by
    have base : ∃ C, P C ∧ coversPorts s C {j} := by
      obtain ⟨C,hc,h⟩ := single j (mem_filter.mp hj).1
      exact ⟨C,hc,by simpa [coversPorts] using h⟩
    have row (i : Fin p) (hi : i∈L) : ∃ C, P C ∧ coversPorts s C {j} ∧ s i∈C := by
      obtain ⟨C,hc,h₁,h₂⟩ := cross i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (side i hi)
        (mem_filter.mp hj).2
      exact ⟨C,hc,by simpa [coversPorts] using h₂,h₁⟩
    obtain ⟨C,hc,h₁,h₂⟩ := union_side s S P hL L {j} side base row
    exact ⟨C,hc,h₂,h₁ j (mem_singleton_self _)⟩
  obtain ⟨C,hc,hLeft,hRight⟩ := union_side s (univ\S) P hR R L side' left right
  refine ⟨C,hc,fun i hi => ?_⟩
  by_cases h : s i∈S
  · exact hLeft i (mem_filter.mpr ⟨hi,h⟩)
  · exact hRight i (mem_filter.mpr ⟨hi,h⟩)

lemma needed {p d : ℕ} {a : Fin p→ℕ} (ha : ∀ i, 0<a i) {fam : Finset (Mask p)}
    (hne : fam.Nonempty) (h : Pool a d fam false) : Criterion (d:=d) fam := by
  obtain ⟨n,K,G,s,w,_,_,_,_,⟨H,S,hH,hB⟩,hOpt,hProbe⟩ := h
  have hK (C) (hC : Hit G C) : K≤C.sum w := (hOpt (C.sum w)).mp ⟨C,hC,le_rfl⟩
  let items := fun T : Finset (Fin n) => fam.filter (fun Q =>
    ∃ C, sector (G:=G) K w H T C ∧ coversPorts s C (univ\Q))
  let choices := H.powerset.filter (fun T => (items T).Nonempty)
  have coverQ (Q : Mask p) (hQ : Q∈fam) : ∃ T∈choices, Q∈items T := by
    have hdis : Disjoint (univ\Q) Q := disjoint_left.mpr fun i h₁ h₂ => (mem_sdiff.mp h₁).2 h₂
    obtain ⟨C,hc,hP,hcost⟩ := (zero_profile ha hK hProbe (univ\Q)).mpr ⟨Q,hQ,hdis⟩
    have hI : Q∈items (C∩H) := mem_filter.mpr ⟨hQ,⟨C,⟨hc,hcost,rfl⟩,hP⟩⟩
    exact ⟨C∩H,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,⟨Q,hI⟩⟩,hI⟩
  have hchoices : choices.Nonempty := by
    obtain ⟨Q,hQ⟩ := hne
    obtain ⟨T,hT,_⟩ := coverQ Q hQ
    exact ⟨T,hT⟩
  haveI : Nonempty ↥choices := ⟨⟨hchoices.choose,hchoices.choose_spec⟩⟩
  have hcard : Fintype.card ↥choices ≤ Fintype.card (Fin (2^d)) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact (card_le_card (filter_subset _ _)).trans
      ((card_powerset H).trans_le (Nat.pow_le_pow_right (by decide) hH))
  obtain ⟨ix⟩ := Function.Embedding.nonempty_of_card_le hcard
  let inv := Function.invFun ix
  have inv_at (u : choices) : inv (ix u)=u := Function.leftInverse_invFun ix.injective u
  let F : Fin (2^d)→Finset (Mask p) := fun j => items (inv j).val
  let cut := univ.filter (fun i => s i∈S)
  refine ⟨cut,F,fun j => ⟨(mem_filter.mp (inv j).property).2,filter_subset _ _⟩,?_,?_⟩
  · intro Q hQ
    obtain ⟨T,hT,hI⟩ := coverQ Q hQ
    refine ⟨ix ⟨T,hT⟩,?_⟩
    simpa only [F,inv_at] using hI
  · intro j T ht
    let P := sector (G:=G) K w H (inv j).val
    have extCover (R : Mask p) (hn : ¬ Hits (F j) R) : ∃ C, P C ∧ coversPorts s C R := by
      obtain ⟨Q,hQ,hd⟩ := (not_hits _ _).mp hn
      obtain ⟨C,hc,hCov⟩ := (mem_filter.mp hQ).2
      refine ⟨C,hc,fun i hi => hCov i (mem_sdiff.mpr ⟨mem_univ _,fun hq => disjoint_left.mp hd hi hq⟩)⟩
    have nP : ∃ C, P C := by
      obtain ⟨Q,hQ⟩ := (mem_filter.mp (inv j).property).2
      obtain ⟨C,hc,_⟩ := (mem_filter.mp hQ).2
      exact ⟨C,hc⟩
    by_contra! hn
    have single (i) (hi : i∈T) : ∃ C, P C ∧ s i∈C := by
      obtain ⟨C,hc,h⟩ := extCover {i} (hn.1 i hi)
      exact ⟨C,hc,h _ (mem_singleton_self _)⟩
    have cross (i) (hi : i∈T) (k) (hk : k∈T) (hs : s i∈S) (hs' : s k∉S) :
        ∃ C, P C ∧ s i∈C ∧ s k∈C := by
      have hh : ¬ Hits (F j) {i,k} := fun he =>
        hn.2 i hi k hk (mem_filter.mpr ⟨mem_univ _,hs⟩)
          (fun h => hs' (mem_filter.mp h).2) he
      obtain ⟨C,hc,h⟩ := extCover {i,k} hh
      exact ⟨C,hc,h _ (mem_insert_self _ _),h _ (mem_insert_of_mem (mem_singleton_self _))⟩
    obtain ⟨C,hc,hct⟩ := all_cover s S P nP
      (fun C D hC hD => (sector_mix hB hK hC hD).1)
      (fun C D hC hD => (sector_mix hB hK hC hD).2) T single cross
    exact ((not_hits _ _).mpr ((zero_profile ha hK hProbe T).mp ⟨C,hc.1,hct,hc.2.1⟩)) ht.1

end PoolNec

end PEqualNP.Outside.L_lib_1696_aux

namespace PEqualNP.Outside.L_lib_1696_aux.Host

open Finset
open PEqualNP.Outside.L_lib_1696_aux
open scoped Classical

noncomputable section Host

abbrev Bank (d : ℕ) := Fin d→Bool
abbrev Cross {p : ℕ} (S : Mask p) := {i : Fin p // i∈S} × {i : Fin p // i∉S}
abbrev Gid {p : ℕ} (S : Mask p) := Fin p⊕(Cross S×Bool)
abbrev Node {p : ℕ} (S : Mask p) (d : ℕ) :=
  Fin d⊕((Fin d×Bool×Bool)⊕((Fin p×Fin 3)⊕(Bank d×Gid S)))
abbrev Eid {p : ℕ} (S : Mask p) (d : ℕ) :=
  (Fin d×Bool×Bool)⊕((Fin p×Bool)⊕((Bank d×Cross S)⊕
    ((Bank d×Gid S)⊕(Bank d×Gid S×Fin d))))

variable {p d : ℕ} {S : Mask p}

def pick (i : Fin d) : Node S d := .inl i
def rail (i : Fin d) (s b : Bool) : Node S d := .inr (.inl (i,s,b))
def unit (i : Fin p) (r : Fin 3) : Node S d := .inr (.inr (.inl (i,r)))
def gadget (j : Bank d) (z : Gid S) : Node S d := .inr (.inr (.inr (j,z)))

def terminal : Gid S→Fin p
  | .inl i => i
  | .inr (e,b) => if b then e.2.val else e.1.val

def sideOf : Node S d→Bool
  | .inl _ => false
  | .inr (.inl (_,s,b)) => if b then !s else s
  | .inr (.inr (.inl (i,r))) => if r=2 then !(decide (i∈S)) else decide (i∈S)
  | .inr (.inr (.inr (_,z))) => decide (terminal z∈S)

def forbidden (F : Finset (Mask p)) : Gid S→Prop
  | .inl i => Hits F {i}
  | .inr (e,_) => Hits F {e.1.val,e.2.val}

def enabled (piece : Bank d→Finset (Mask p)) : Eid S d→Prop
  | .inr (.inr (.inr (.inl (j,z)))) => forbidden (piece j) z
  | _ => True

def guardRail (j : Bank d) (i : Fin d) (s : Bool) : Node S d :=
  if j i then rail i s true else rail i (!s) false

def points : Eid S d→Node S d×Node S d
  | .inl (i,s,b) => if b then (rail i s false,rail i s true) else (pick i,rail i s false)
  | .inr (.inl (i,b)) => (unit i (if b then 1 else 0),unit i 2)
  | .inr (.inr (.inl (j,e))) => (gadget j (.inr (e,false)),gadget j (.inr (e,true)))
  | .inr (.inr (.inr (.inl (j,z)))) => (gadget j z,unit (terminal z) 2)
  | .inr (.inr (.inr (.inr (j,z,i)))) => (gadget j z,guardRail j i (sideOf (gadget j z)))

def abstractHit (piece : Bank d→Finset (Mask p)) (c : Node S d→Bool) :=
  ∀ e, enabled piece e → c (points e).1=true ∨ c (points e).2=true

lemma edge_ne (e : Eid S d) : (points e).1≠(points e).2 := by
  rcases e with ⟨i,s,b⟩ | (⟨i,b⟩ | (⟨j,z⟩ | (⟨j,z⟩ | ⟨j,z,i⟩)))
  · cases b <;> simp [points,rail,pick]
  · cases b <;> simp [points,unit]
  · simp [points,gadget]
  · simp [points,gadget,unit]
  · by_cases h : j i=true <;> simp [points,guardRail,h,gadget,rail]

def isPick : Node S d→Prop
  | .inl _ => True
  | .inr _ => False

lemma edges_bip (e : Eid S d) (h₁ : ¬isPick (points e).1) (h₂ : ¬isPick (points e).2) :
    sideOf (points e).1≠sideOf (points e).2 := by
  rcases e with ⟨i,s,b⟩ | (⟨i,b⟩ | (⟨j,z⟩ | (⟨j,z⟩ | ⟨j,z,i⟩)))
  · cases b
    · exact (h₁ trivial).elim
    · cases s
      · exact Bool.noConfusion
      · exact Bool.noConfusion
  · cases b <;> simp [points, unit,sideOf,decide_not]
  · simp [points,gadget,terminal,sideOf,z.1.property,z.2.property]
  · simp [points,gadget,unit,sideOf,decide_not]
  · cases h : j i
    · simp [points,guardRail,sideOf,gadget,rail,h]
    · simp [points,guardRail,sideOf,gadget,rail,h]

lemma rail_laws {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool}
    (h : abstractHit piece c) (i : Fin d) (s : Bool) :
    (c (pick i)=true ∨ c (rail i s false)=true) ∧
      (c (rail i s false)=true ∨ c (rail i s true)=true) :=
  ⟨h (.inl (i,s,false)) trivial,h (.inl (i,s,true)) trivial⟩

lemma terminal_laws {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool}
    (h : abstractHit piece c) (i : Fin p) :
    (c (unit i 0)=true ∨ c (unit i 2)=true) ∧
      (c (unit i 1)=true ∨ c (unit i 2)=true) :=
  ⟨h (.inr (.inl (i,false))) trivial,h (.inr (.inl (i,true))) trivial⟩

lemma balance_law {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool}
    (h : abstractHit piece c) (j : Bank d) (e : Cross S) :
    c (gadget j (.inr (e,false)))=true ∨ c (gadget j (.inr (e,true)))=true :=
  h (.inr (.inr (.inl (j,e)))) trivial

lemma forbidden_law {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool}
    (h : abstractHit piece c) (j : Bank d) (e : Gid S) (he : forbidden (piece j) e) :
    c (gadget j e)=true ∨ c (unit (terminal e) 2)=true :=
  h (.inr (.inr (.inr (.inl (j,e))))) he

lemma gate_law {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool}
    (h : abstractHit piece c) (j : Bank d) (z : Gid S) (i : Fin d) :
    c (gadget j z)=true ∨ c (guardRail j i (sideOf (gadget j z)))=true :=
  h (.inr (.inr (.inr (.inr (j,z,i))))) trivial

def liveBank (c : Node S d→Bool) : Bank d := fun i => c (pick i)
def stable (c : Node S d→Bool) :=
  ∀ i s, c (rail i s false)= !liveBank c i ∧ c (rail i s true)=liveBank c i

def sScore (c : Node S d→Bool) (i : Fin d) :=
  2*(c (pick i)).toNat+
    (2*(c (rail i false false)).toNat+(c (rail i false true)).toNat)+
    (2*(c (rail i true false)).toNat+(c (rail i true true)).toNat)

def tScore (a : Fin p→ℕ) (H : ℕ) (c : Node S d→Bool) (i : Fin p) :=
  a i*(c (unit i 0)).toNat+(H-a i)*(c (unit i 1)).toNat+H*(c (unit i 2)).toNat

def gScore (c : Node S d→Bool) (j : Bank d) :=
  (∑ i : Fin p, (c (gadget j (.inl i))).toNat) +
    ∑ e : Cross S, ((c (gadget j (.inr (e,false)))).toNat+(c (gadget j (.inr (e,true)))).toNat)

def weights (a : Fin p→ℕ) (H L : ℕ) : Node S d→ℕ
  | .inl _ => 2*L
  | .inr (.inl (_,_,r)) => if r then L else 2*L
  | .inr (.inr (.inl (i,r))) => if r=0 then a i else if r=1 then H-a i else H
  | .inr (.inr (.inr _)) => H

def rawCost (a : Fin p→ℕ) (H L : ℕ) (c : Node S d→Bool) : ℕ :=
  ∑ v, weights a H L v * (c v).toNat

lemma raw_profile (a : Fin p→ℕ) (H L : ℕ) (c : Node S d→Bool) :
    rawCost a H L c = L*(∑ i, sScore c i)+(∑ i, tScore a H c i)+H*(∑ j, gScore c j) := by
  classical
  unfold rawCost sScore tScore gScore
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Fin.sum_univ_succ]
  simp only [pick,rail,unit,gadget,weights,ite_true,ite_false,ite_eq_left,ite_eq_right,
    Bool.false_eq_true,Fin.zero_eta,Fin.succ_zero_eq_one,Fin.succ_one_eq_two]
  simp only [show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,
    ite_false,sum_const_zero,add_zero,zero_add,not_false_eq_true]
  simp_rw [Finset.mul_sum,Nat.left_distrib,Finset.sum_add_distrib]
  simp_rw [show ∀ x : ℕ, (2*L)*x=L*(2*x) by intro; ring]
  ring_nf
  simp_rw [Finset.mul_sum,Finset.sum_add_distrib,sum_const_zero]
  ring

lemma rail_math : ∀ z a b c d : Bool,
    (z=true ∨ a=true) → (z=true ∨ c=true) →
    (a=true ∨ b=true) → (c=true ∨ d=true) →
    4≤2*z.toNat+(2*a.toNat+b.toNat)+(2*c.toNat+d.toNat) ∧
    (2*z.toNat+(2*a.toNat+b.toNat)+(2*c.toNat+d.toNat)=4 →
      a=(!z) ∧ b=z ∧ c=(!z) ∧ d=z) := by decide

lemma rail_local {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool} (h : abstractHit piece c)
    (i : Fin d) :
    4 ≤ sScore c i ∧ (sScore c i=4 → ∀ s, c (rail i s false)= !liveBank c i ∧
      c (rail i s true)=liveBank c i) := by
  have e := rail_math _ _ _ _ _ (rail_laws h i false).1 (rail_laws h i true).1
    (rail_laws h i false).2 (rail_laws h i true).2
  refine ⟨e.1,fun eq b => ?_⟩
  have hEq := e.2 eq
  cases b
  · exact ⟨hEq.1,hEq.2.1⟩
  · exact hEq.2.2

lemma selector_lower {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool} (h : abstractHit piece c) :
    4*d ≤ ∑ i, sScore c i := by
  have e : (∑ _ : Fin d,(4:ℕ)) ≤ ∑ i, sScore c i :=
    sum_le_sum fun i _ => (rail_local h i).1
  simpa [Nat.mul_comm] using e

lemma selector_stable {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool}
    (h : abstractHit piece c) (hv : (∑ i, sScore c i)≤4*d) : stable c := by
  intro i
  have e : sScore c i=4 := by
    by_contra! hn
    have hi : 4 < sScore c i := lt_of_le_of_ne (rail_local h i).1 hn.symm
    have hh : (∑ _ : Fin d,(4:ℕ)) < ∑ i, sScore c i :=
      sum_lt_sum (fun i _ => (rail_local h i).1) ⟨i,mem_univ _,hi⟩
    simp [Nat.mul_comm] at hh
    omega
  exact (rail_local h i).2 e

lemma stable_guard {c : Node S d→Bool} (h : stable c) (j : Bank d) (i : Fin d) (s : Bool) :
    c (guardRail j i s)=true ↔ j i=liveBank c i := by
  cases e : j i
  · simp [guardRail,e,(h i (!s)).1]
  · rw [guardRail,if_pos e,(h i s).2]
    exact eq_comm

lemma inactive_all {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool} (h : abstractHit piece c)
    (hs : stable c) (j : Bank d) (hj : j≠liveBank c) (z : Gid S) :
    c (gadget j z)=true := by
  have hne : ¬ ∀ i, j i=liveBank c i := fun q => hj (funext q)
  obtain ⟨i,hi⟩ := not_forall.mp hne
  exact (gate_law h j z i).resolve_right (fun q => hi ((stable_guard hs j i _).mp q))

lemma term_local {a : Fin p→ℕ} {H : ℕ} (ha : ∀ i, a i≤H) {piece : Bank d→Finset (Mask p)}
    {c : Node S d→Bool} (h : abstractHit piece c) (i : Fin p) :
    H≤tScore a H c i ∧ (c (unit i 0)=true → c (unit i 2)=true → H+a i≤tScore a H c i) := by
  obtain ⟨hp,hx⟩ := terminal_laws h i
  have e := ha i
  unfold tScore
  cases hy : c (unit i 2)
  · rw [hy] at hp hx
    simp only [Bool.false_eq_true,or_false] at hp hx
    simp [hp,hx,hy]
    omega
  · cases hz : c (unit i 0) <;> simp [hy,hz] <;> omega

lemma term_lower {a : Fin p→ℕ} {H : ℕ} (ha : ∀ i, a i≤H)
    {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool} (h : abstractHit piece c)
    (R : Mask p) (hr : ∀ i∈R, c (unit i 0)=true ∧ c (unit i 2)=true) :
    p*H+R.sum a≤∑ i, tScore a H c i := by
  have hh : (∑ i : Fin p, (H+(if i∈R then a i else 0))) ≤ ∑ i, tScore a H c i := by
    apply sum_le_sum
    intro i _
    by_cases hi : i∈R
    · rw [if_pos hi]
      exact (term_local ha h i).2 (hr i hi).1 (hr i hi).2
    · rw [if_neg hi,Nat.add_zero]
      exact (term_local ha h i).1
  rw [sum_add_distrib,← sum_filter] at hh
  simpa using hh

end Host

end PEqualNP.Outside.L_lib_1696_aux.Host

namespace PEqualNP.Outside.L_lib_1696_aux.Host

open Finset
open PEqualNP.Outside.L_lib_1696_aux
open scoped Classical

noncomputable section HostPrice

variable {p d : ℕ} {S : Mask p}

def cc (S : Mask p) := Fintype.card (Cross S)
def Hmax (a : Fin p→ℕ) := (∑ i, a i)+1
def setup (S : Mask p) (d : ℕ) := (2^d-1)*(p+2*cc S)+cc S
def wage (a : Fin p→ℕ) (S : Mask p) (d : ℕ) := Hmax a*setup S d+(∑ i, a i)+1
def cheapest (a : Fin p→ℕ) (S : Mask p) (d : ℕ) :=
  wage a S d*(4*d)+p*Hmax a+Hmax a*setup S d

lemma max_price (a : Fin p→ℕ) (i : Fin p) : a i≤Hmax a := by
  have h := single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold Hmax
  omega

lemma active_pair {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool}
    (h : abstractHit piece c) (j : Bank d) (e : Cross S) :
    1≤(c (gadget j (.inr (e,false)))).toNat+(c (gadget j (.inr (e,true)))).toNat := by
  rcases balance_law h j e with h|h <;> simp [h]

lemma gadget_floor {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool}
    (h : abstractHit piece c) (j : Bank d) : cc S≤gScore c j := by
  have e : (∑ _ : Cross S,(1:ℕ)) ≤
      ∑ e : Cross S, ((c (gadget j (.inr (e,false)))).toNat+(c (gadget j (.inr (e,true)))).toNat) :=
    sum_le_sum fun e _ => active_pair h j e
  simp [cc] at e ⊢
  unfold gScore at *
  omega

lemma gadget_other {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool} (h : abstractHit piece c)
    (hs : stable c) (j : Bank d) (hj : j≠liveBank c) :
    gScore c j=p+2*cc S := by
  simp [gScore,inactive_all h hs j hj,cc,Nat.mul_comm]

lemma gadget_sum {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool} (h : abstractHit piece c)
    (hs : stable c) :
    (∑ j, gScore c j) = (2^d-1)*(p+2*cc S)+gScore c (liveBank c) := by
  rw [← sum_erase_add _ _ (mem_univ (liveBank c))]
  have e : ∑ j ∈ (univ : Finset (Bank d)).erase (liveBank c), gScore c j =
      ((univ : Finset (Bank d)).erase (liveBank c)).card*(p+2*cc S) :=
    sum_const_nat fun j hj => gadget_other h hs j (mem_erase.mp hj).1
  rw [e,card_erase_of_mem (mem_univ _),card_univ]
  simp

lemma gadget_lower {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool} (h : abstractHit piece c)
    (hs : stable c) :
    setup S d≤∑ j, gScore c j := by
  rw [gadget_sum h hs]
  exact Nat.add_le_add_left (gadget_floor h _) _

lemma active_precise {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool}
    (h : abstractHit piece c) (j : Bank d) (hj : gScore c j≤cc S) :
    (∀ i, c (gadget j (.inl i))=false) ∧
    (∀ e : Cross S, ¬ (c (gadget j (.inr (e,false)))=true ∧ c (gadget j (.inr (e,true)))=true)) := by
  let U := ∑ i : Fin p, (c (gadget j (.inl i))).toNat
  let B := ∑ e : Cross S, ((c (gadget j (.inr (e,false)))).toNat+(c (gadget j (.inr (e,true)))).toNat)
  change U+B≤cc S at hj
  have hb : cc S≤B := by
    have he := sum_le_sum (s:=(univ : Finset (Cross S))) (fun e _ => active_pair h j e)
    simpa [cc,B] using he
  refine ⟨fun i => ?_,fun e hE => ?_⟩
  · have hu : (c (gadget j (.inl i))).toNat≤U :=
      single_le_sum (f:=fun i => (c (gadget j (.inl i))).toNat) (fun _ _ => Nat.zero_le _) (mem_univ i)
    cases he : c (gadget j (.inl i)) <;> simp [he] at hu ⊢
    omega
  · have hh : (∑ _ : Cross S,(1:ℕ)) < B :=
      sum_lt_sum (fun e _ => active_pair h j e) ⟨e,mem_univ _,by simp [hE.1,hE.2]⟩
    have e : (∑ _ : Cross S,(1:ℕ))=cc S := by simp [cc]
    rw [e] at hh
    omega

lemma rail_large {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool} (h : abstractHit piece c)
    (hn : ¬ stable c) : 4*d+1≤∑ i, sScore c i := by
  by_contra! he
  exact hn (selector_stable h (by omega))

lemma raw_lower (a : Fin p→ℕ) {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool}
    (h : abstractHit piece c) : cheapest a S d ≤ rawCost a (Hmax a) (wage a S d) c := by
  have hl : p*Hmax a≤∑ i, tScore a (Hmax a) c i := by
    simpa using term_lower (max_price a) h ∅ (by simp)
  have hc := selector_lower h
  rw [raw_profile]
  by_cases hs : stable c
  · unfold cheapest
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hc) hl)
      (Nat.mul_le_mul_left _ (gadget_lower h hs))
  · have e := Nat.mul_le_mul_left (wage a S d) (rail_large h hs)
    rw [Nat.mul_add,Nat.mul_one] at e
    dsimp [cheapest,wage] at *
    omega

lemma raw_small (a : Fin p→ℕ) {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool}
    (h : abstractHit piece c) (hPrice : rawCost a (Hmax a) (wage a S d) c≤cheapest a S d+(∑ i, a i)) :
    stable c ∧ gScore c (liveBank c)≤cc S := by
  have hl : p*Hmax a≤∑ i, tScore a (Hmax a) c i := by
    simpa using term_lower (max_price a) h ∅ (by simp)
  rw [raw_profile] at hPrice
  have hs : stable c := by
    by_contra hn
    have e := Nat.mul_le_mul_left (wage a S d) (rail_large h hn)
    rw [Nat.mul_add,Nat.mul_one] at e
    dsimp [cheapest,wage] at *
    omega
  refine ⟨hs,?_⟩
  by_contra! hv
  have hg : setup S d+1≤∑ j, gScore c j := by
    rw [gadget_sum h hs,setup]
    omega
  have g := Nat.mul_le_mul_left (Hmax a) hg
  have ss := Nat.mul_le_mul_left (wage a S d) (selector_lower h)
  rw [Nat.mul_add,Nat.mul_one] at g
  dsimp [cheapest,Hmax] at *
  omega

def free {S : Mask p} (c : Node S d→Bool) : Mask p :=
  univ.filter (fun i => c (unit i 2)=false)

lemma free_allowed {piece : Bank d→Finset (Mask p)} {c : Node S d→Bool} (h : abstractHit piece c)
    (hCap : gScore c (liveBank c)≤cc S) :
    (∀ i∈free c, ¬ Hits (piece (liveBank c)) {i}) ∧
    (∀ i∈free c, ∀ k∈free c, i∈S → k∉S → ¬ Hits (piece (liveBank c)) {i,k}) := by
  let j := liveBank c
  obtain ⟨hs,hp⟩ := active_precise h j hCap
  constructor
  · intro i hi hF
    have hf : c (unit i 2)=false := (mem_filter.mp hi).2
    have h0 := forbidden_law h j (.inl i) hF
    change c (gadget j (.inl i))=true ∨ c (unit i 2)=true at h0
    simp [hs i,hf] at h0
  · intro i hi k hk hS hS' hh
    let e : Cross S := (⟨i,hS⟩,⟨k,hS'⟩)
    have h₀ := forbidden_law h j (.inr (e,false)) hh
    have h₁ := forbidden_law h j (.inr (e,true)) hh
    change c (gadget j (.inr (e,false)))=true ∨ c (unit i 2)=true at h₀
    change c (gadget j (.inr (e,true)))=true ∨ c (unit k 2)=true at h₁
    have hi₀ : c (unit i 2)=false := (mem_filter.mp hi).2
    have hk₀ : c (unit k 2)=false := (mem_filter.mp hk).2
    exact hp e ⟨h₀.resolve_right (by simp [hi₀]),h₁.resolve_right (by simp [hk₀])⟩

end HostPrice

end PEqualNP.Outside.L_lib_1696_aux.Host

namespace PEqualNP.Outside.L_lib_1696_aux.Host

open Finset
open PEqualNP.Outside.L_lib_1696_aux
open scoped Classical

noncomputable section Build

variable {p d : ℕ} {S : Mask p} {F : Finset (Mask p)}

def assignment (j : Bank d) (Q R : Mask p) : Node S d→Bool
  | .inl i => j i
  | .inr (.inl (i,_,b)) => if b then j i else !j i
  | .inr (.inr (.inl (i,b))) => if b=2 then decide (i∈Q)
    else if b=1 then decide (i∉Q) else decide (i∉Q ∨ i∈R)
  | .inr (.inr (.inr (t,z))) => if t=j then
      z.elim (fun _ => false) (fun e => if e.2 then decide (e.1.1.val∈Q) else decide (e.1.1.val∉Q))
    else true

lemma legal_assignment {piece : Bank d→Finset (Mask p)} {j : Bank d} {Q R : Mask p}
    (hq : Q∈piece j) : abstractHit piece (assignment j Q R : Node S d→Bool) := by
  intro e h
  rcases e with ⟨i,s,b⟩ | (⟨i,b⟩ | (⟨t,z⟩ | (⟨t,z⟩ | ⟨t,z,i⟩)))
  · cases b <;> cases h : j i <;> simp [points,rail,pick,assignment,h]
  · cases b <;> by_cases h : i∈Q <;> simp [points,unit,assignment,h]
  · by_cases ht : t=j
    · subst t
      by_cases h : z.1.val∈Q <;> simp [points,gadget,assignment,h]
    · simp [points,gadget,assignment,ht]
  · by_cases ht : t=j
    · subst t
      rcases z with i | ⟨e,s⟩
      · have hi : i∈Q := by
          obtain ⟨u,hu,hU⟩ := h Q hq
          exact mem_singleton.mp hu ▸ hU
        simp [points,gadget,unit,terminal,assignment,hi]
      · obtain ⟨i,hi,hQ⟩ := h Q hq
        have hh : e.1.val∈Q ∨ e.2.val∈Q := by
          rcases mem_insert.mp hi with L|L
          · exact Or.inl (L ▸ hQ)
          · exact Or.inr ((mem_singleton.mp L) ▸ hQ)
        cases s <;> by_cases h0 : e.1.val∈Q <;> by_cases h1 : e.2.val∈Q <;>
          simp [points,gadget,unit,terminal,assignment,h0,h1] at hh ⊢
    · simp [points,gadget,assignment,ht]
  · by_cases ht : t=j
    · subst t
      cases h : j i <;> simp [points,guardRail,gadget,rail,assignment,h]
    · simp [points,gadget,assignment,ht]

lemma assignment_cost (a : Fin p→ℕ) {piece : Bank d→Finset (Mask p)} {j : Bank d} {Q R : Mask p}
    (hQ : Q∈piece j) :
    rawCost a (Hmax a) (wage a S d) (assignment (S:=S) j Q R) =
      cheapest a S d+(R∩Q).sum a := by
  let c : Node S d→Bool := assignment j Q R
  have hh : abstractHit piece c := legal_assignment hQ
  have hj : liveBank c=j := rfl
  have hStable : stable c := by
    intro i s
    exact ⟨rfl,rfl⟩
  have s_eq (i : Fin d) : sScore c i=4 := by
    cases h : j i <;> simp [c,sScore,pick,rail,assignment,h]
  have tt (i : Fin p) : tScore a (Hmax a) c i = Hmax a+(if i∈R∩Q then a i else 0) := by
    have ha := max_price a i
    by_cases hQ : i∈Q <;> by_cases hR : i∈R <;>
      simp [c,tScore,unit,assignment,hQ,hR] <;> omega
  have g_eq : gScore c j=cc S := by
    unfold gScore
    have h₀ : ∀ i : Fin p, (c (gadget j (.inl i))).toNat = 0 := by
      intro i; simp [c,gadget,assignment]
    have h₁ : ∀ z : Cross S,
        ((c (gadget j (.inr (z,false)))).toNat+(c (gadget j (.inr (z,true)))).toNat)=1 := by
      intro z
      by_cases hi : z.1.val ∈ Q <;> simp [c,gadget,assignment,hi]
    simp [h₀,h₁,cc]
  change rawCost a (Hmax a) (wage a S d) c = _
  rw [raw_profile,gadget_sum hh hStable,hj,g_eq]
  simp_rw [s_eq,tt]
  rw [sum_add_distrib,← sum_filter]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,cheapest,setup]
  have eq : univ.filter (fun i : Fin p => i∈R∩Q) = R∩Q := by ext i; simp only [mem_filter,mem_univ,true_and]
  rw [eq]
  simp only [Nat.cast_id]
  ring

lemma stock_bound (a : Fin p→ℕ) (R : Mask p) : R.sum a≤∑ i, a i :=
  sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun _ _ _ => Nat.zero_le _)

lemma price_forced (a : Fin p→ℕ) {piece : Bank d→Finset (Mask p)}
    (hpiece : ∀ j, (piece j).Nonempty ∧ piece j⊆F)
    (hCrit : ∀ j T, Minimal F T →
      (∃ i∈T, Hits (piece j) {i}) ∨ ∃ i∈T, ∃ k∈T, i∈S ∧ k∉S ∧ Hits (piece j) {i,k})
    (c : Node S d→Bool) (h : abstractHit piece c) (R : Mask p) (hR : ∀ i∈R, c (unit i 0)=true)
    (b : ℕ) (hPay : rawCost a (Hmax a) (wage a S d) c≤cheapest a S d+b) :
    ∃ Q∈F, (R∩Q).sum a≤b := by
  let j := liveBank c
  by_cases hbig : (∑ i, a i)≤b
  · obtain ⟨Q,hQ⟩ := (hpiece j).1
    exact ⟨Q,(hpiece j).2 hQ,(stock_bound a _).trans hbig⟩
  have hb : b≤∑ i, a i := le_of_lt (Nat.lt_of_not_ge hbig)
  obtain ⟨hs,hg⟩ := raw_small a h (hPay.trans (Nat.add_le_add_left hb _))
  have H (T : Mask p) (hm : Minimal F T) :
      (∃ i∈T, Hits (piece j) {i}) ∨ ∃ i∈T, ∃ k∈T, i∈S ∧ k∉S ∧ Hits (piece j) {i,k} :=
    hCrit j T hm
  have dis : ∃ Q∈F, Disjoint (free c) Q := by
    apply (not_hits F _).mp
    intro hp
    obtain ⟨T,hT,hmin⟩ := find_minimal hp
    obtain ⟨h₁,h₂⟩ := free_allowed h hg
    rcases H T hmin with h'|h'
    · obtain ⟨i,hi,he⟩ := h'
      exact h₁ i (hT hi) he
    · obtain ⟨i,hi,k,hk,hips,hkps,he⟩ := h'
      exact h₂ i (hT hi) k (hT hk) hips hkps he
  obtain ⟨Q,hQ,hdis⟩ := dis
  have t2 (i : Fin p) (hi : i∈R∩Q) : c (unit i 2)=true := by
    cases h : c (unit i 2)
    · exact (disjoint_left.mp hdis (mem_filter.mpr ⟨mem_univ _,h⟩) (mem_inter.mp hi).2).elim
    · rfl
  have hp := term_lower (max_price a) h (R∩Q) (fun i hi => ⟨hR i (mem_inter.mp hi).1,t2 i hi⟩)
  have hg' := Nat.mul_le_mul_left (Hmax a) (gadget_lower h hs)
  have hs' := Nat.mul_le_mul_left (wage a S d) (selector_lower h)
  rw [raw_profile] at hPay
  unfold cheapest at hPay
  exact ⟨Q,hQ,by omega⟩

lemma cross_count (S : Mask p) : cc S ≤ p*p/4 := by
  unfold cc
  rw [Fintype.card_prod,Fintype.card_coe]
  have eq : (Fintype.card {i : Fin p // i∉S})=p-S.card := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe]
  rw [eq]
  have hs : S.card≤p := by simpa using card_le_card (subset_univ S)
  have h : S.card + (p-S.card)=p := by omega
  have ee : 4*(S.card*(p-S.card)) ≤ p*p := by
    let x := S.card
    let y := p-S.card
    change 4*(x*y)≤p*p
    have e : x+y=p := h
    calc
      _ ≤ (x+y)*(x+y) := by nlinarith [sq_nonneg ((x : ℤ)-(y : ℤ))]
      _ = _ := by rw [e]
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [Nat.mul_comm])

lemma vertex_bound (S : Mask p) (d : ℕ) :
    Fintype.card (Node S d) ≤ 5*d+4*p+2+(3*(p+(p*p)/4)+1)*2^d := by
  have h := cross_count S
  have hc : Fintype.card (Node S d)=5*d+3*p+2^d*(p+2*cc S) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
      Fintype.card_pi_const,cc]
    ring
  rw [hc]
  have hle : p+2*cc S≤3*(p+(p*p)/4)+1 := by omega
  have hm := Nat.mul_le_mul_left (2^d) hle
  rw [Nat.mul_comm (3*(p+(p*p)/4)+1) (2^d)]
  omega

end Build

end PEqualNP.Outside.L_lib_1696_aux.Host

namespace PEqualNP.Outside.L_lib_1696_aux.Host

open Finset
open PEqualNP.Outside.L_lib_1696_aux
open scoped Classical

noncomputable section HostEncode

variable {p d : ℕ} {S : Mask p} {F : Finset (Mask p)}

def asCover {U : Type} [Fintype U] (c : U→Bool) : Finset U := univ.filter (fun x => c x=true)

lemma mem_asCover {U : Type} [Fintype U] {c : U→Bool} {u : U} : u∈asCover c ↔ c u=true := by
  simp only [asCover,mem_filter,mem_univ,true_and]

lemma coverCost {U : Type} [Fintype U] (c : U→Bool) (w : U→ℕ) :
    (asCover c).sum w=∑ i, w i*(c i).toNat := by
  rw [asCover,sum_filter]
  apply sum_congr rfl
  intro i _
  cases h : c i <;> simp [h]

lemma perm_sum {U : Type} [Fintype U] {n : ℕ} (v : U≃Fin n) (f : Fin n→ℕ) :
    (∑ i : Fin n,f i) = ∑ i : U,f (v i) := (Equiv.sum_comp v f).symm

def oriented {n : ℕ} (v w : Fin n) : Fin n×Fin n := if v<w then (v,w) else (w,v)

lemma orient_lt {n : ℕ} {v w : Fin n} (he : v≠w) :
    (oriented v w).1 < (oriented v w).2 := by
  unfold oriented
  split
  · assumption
  · exact lt_of_le_of_ne (le_of_not_gt ‹¬v<w›) he.symm

set_option maxHeartbeats 800000 in
lemma realization (a : Fin p→ℕ) (piece : Bank d→Finset (Mask p))
    (hpiece : ∀ j, (piece j).Nonempty ∧ piece j⊆F)
    (hCover : ∀ Q∈F, ∃ j, Q∈piece j)
    (crit : ∀ j T, Minimal F T →
      (∃ i∈T, Hits (piece j) {i}) ∨ ∃ i∈T, ∃ k∈T, i∈S ∧ k∉S ∧ Hits (piece j) {i,k}) :
    Pool a d F true := by
  let N := Node S d
  let n := Fintype.card N
  let idx : N≃Fin n := Fintype.equivFin N
  let K := cheapest a S d
  let w := fun v : Fin n => weights a (Hmax a) (wage a S d) (idx.symm v)
  let make := fun e : Eid S d => oriented (idx (points e).1) (idx (points e).2)
  let G := ((univ : Finset (Eid S d)).filter (enabled piece)).image make
  let port := fun i => idx (unit i 0)
  let deleted := (univ : Finset (Fin d)).image (fun i => idx (pick i))
  let cut := (univ : Finset (Fin n)).filter (fun v => sideOf (idx.symm v)=true)
  have hG (e) (he : e∈G) : e.1<e.2 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact orient_lt (fun h => edge_ne j (idx.injective h))
  have hd (e : Eid S d) (h₁ : idx (points e).1∉deleted) (h₂ : idx (points e).2∉deleted) :
      sideOf (points e).1≠sideOf (points e).2 := by
    apply edges_bip
    · cases h : (points e).1 with
      | inl i => exact fun _ => h₁ (by rw [h]; exact mem_image_of_mem _ (mem_univ i))
      | inr _ => simp [isPick]
    · cases h : (points e).2 with
      | inl i => exact fun _ => h₂ (by rw [h]; exact mem_image_of_mem _ (mem_univ i))
      | inr _ => simp [isPick]
  have bip : Bip G (univ\deleted) cut := by
    intro e he h₁ h₂
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    change (make j).1 ∈ cut ↔ (make j).2 ∉ cut
    have ask (a b : N) (h : sideOf a≠sideOf b) : (idx a∈cut ↔ idx b∉cut) := by
      simp only [cut,mem_filter,mem_univ,true_and,Equiv.symm_apply_apply]
      cases h0 : sideOf a <;> cases h1 : sideOf b <;> simp [h0,h1] at h ⊢
    by_cases h : idx (points j).1 < idx (points j).2
    · simp only [make,oriented,if_pos h] at h₁ h₂ ⊢
      have x := (mem_sdiff.mp h₁).2
      have y := (mem_sdiff.mp h₂).2
      exact ask _ _ (hd j x y)
    · simp only [make,oriented,if_neg h] at h₁ h₂ ⊢
      have x := (mem_sdiff.mp h₂).2
      have y := (mem_sdiff.mp h₁).2
      exact ask _ _ (hd j x y).symm
  let bits := fun C : Finset (Fin n) => fun v : N => decide (idx v∈C)
  have eqHit (c : N→Bool) :
    abstractHit piece c ↔ Hit G (asCover (c ∘ idx.symm)) := by
    constructor
    · intro h g hg
      obtain ⟨e,he,rfl⟩ := mem_image.mp hg
      have hh := h e (mem_filter.mp he).2
      unfold make oriented
      split <;> simp only [mem_asCover,Function.comp_apply,Equiv.symm_apply_apply]
      · exact hh
      · exact hh.symm
    · intro h e he
      have hh := h (make e) (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩)
      unfold make oriented at hh
      split at hh <;> simp only [mem_asCover,Function.comp_apply,Equiv.symm_apply_apply] at hh
      · exact hh
      · exact hh.symm
  have mkCost (c : N→Bool) :
      (asCover (c ∘ idx.symm)).sum w=rawCost a (Hmax a) (wage a S d) c := by
    rw [coverCost,perm_sum idx]
    unfold rawCost
    apply sum_congr rfl
    intro j _
    simp only [w,Function.comp_apply,Equiv.symm_apply_apply]
  have recover (C : Finset (Fin n)) : asCover (bits C ∘ idx.symm) = C := by
    ext v
    rw [mem_asCover]
    simp only [bits,Function.comp_apply,Equiv.apply_symm_apply,decide_eq_true_eq]
  have decodeCost (C : Finset (Fin n)) : C.sum w=rawCost a (Hmax a) (wage a S d) (bits C) := by
    rw [← mkCost,recover]
  have below (C : Finset (Fin n)) (hC : Hit G C) : K≤C.sum w := by
    rw [decodeCost]
    apply raw_lower a (piece:=piece)
    apply (eqHit (bits C)).mpr
    rwa [recover]
  have q2 : Query a F G port w K := by
    intro R b
    constructor
    · rintro ⟨C,hC,hR,hPay⟩
      have hLegal : abstractHit piece (bits C) := (eqHit (bits C)).mpr (by rwa [recover])
      have hCovers : ∀ i∈R, bits C (unit i 0)=true := fun i hi => decide_eq_true (hR i hi)
      apply price_forced a hpiece crit (bits C) hLegal R hCovers b
      rwa [← decodeCost]
    · rintro ⟨Q,hQ,hprice⟩
      obtain ⟨j,hj⟩ := hCover Q hQ
      let c : N→Bool := assignment j Q R
      refine ⟨asCover (c ∘ idx.symm),(eqHit c).mp (legal_assignment hj),?_,?_⟩
      · intro i hi
        apply mem_asCover.mpr
        change c (idx.symm (idx (unit i 0)))=true
        rw [Equiv.symm_apply_apply]
        simp [c,unit,assignment,hi]
      · rw [mkCost,assignment_cost a hj]
        exact Nat.add_le_add_left hprice _
  refine ⟨n,K,G,port,w,hG,?_,?_,fun _ => vertex_bound S d,⟨deleted,cut,?_,bip⟩,?_,
    queries_probe below q2⟩
  · intro i j h
    exact congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (idx.injective h))))
  · intro i
    change weights a (Hmax a) (wage a S d) (idx.symm (idx (unit i 0)))=a i
    rw [Equiv.symm_apply_apply]
    rfl
  · simpa [deleted] using card_image_le (s:=(univ : Finset (Fin d))) (f:=fun i => idx (pick i))
  · intro b
    constructor
    · rintro ⟨C,hC,hP⟩
      exact (below C hC).trans hP
    · intro h
      let j : Bank d := fun _ => false
      obtain ⟨Q,hQ⟩ := (hpiece j).1
      let c : N→Bool := assignment j Q ∅
      refine ⟨asCover (c ∘ idx.symm),(eqHit c).mp (legal_assignment hQ),?_⟩
      rw [mkCost,assignment_cost a hQ]
      simpa [K] using h

end HostEncode

end PEqualNP.Outside.L_lib_1696_aux.Host

namespace PEqualNP.Outside.L_lib_1696_aux

open Finset
open scoped Classical

noncomputable section PoolFinal

lemma sufficient {p d : ℕ} (a : Fin p→ℕ) (F : Finset (Mask p))
    (h : Criterion (d:=d) F) : Pool a d F true := by
  obtain ⟨S,pieces,he,hcov,hcrit⟩ := h
  have count : Fintype.card (Host.Bank d)=2^d := by simp
  let eq : Host.Bank d ≃ Fin (2^d) := Fintype.equivFinOfCardEq count
  let piece := fun j => pieces (eq j)
  exact Host.realization (S:=S) a piece (fun j => he (eq j))
    (fun Q hQ => by
      obtain ⟨j,hj⟩ := hcov Q hQ
      exact ⟨eq.symm j,by simpa [piece] using hj⟩)
    (fun j T ht => hcrit (eq j) T ht)

lemma drop_bound {p d : ℕ} {a : Fin p→ℕ} {F : Finset (Mask p)} (h : Pool a d F true) :
    Pool a d F false := by
  obtain ⟨n,K,G,s,w,hG,hinj,hw,_,hB,hopt,hp⟩ := h
  exact ⟨n,K,G,s,w,hG,hinj,hw,fun e => Bool.noConfusion e,hB,hopt,hp⟩

end PoolFinal

end PEqualNP.Outside.L_lib_1696_aux

theorem PEqualNP.Outside.L_lib_1696 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p d : Nat) (a : Fin p → Nat), (∀ i, 0 < a i) →
let hits := fun {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) =>
  ∀ edge ∈ G, edge.1 ∈ C ∨ edge.2 ∈ C
  let bipOn := fun {n : Nat} (G : Finset (Fin n × Fin n)) (U S : Finset (Fin n)) =>
  ∀ edge ∈ G, edge.1 ∈ U → edge.2 ∈ U → (edge.1 ∈ S ↔ edge.2 ∉ S)
  let pool := fun (fam : Finset (Finset (Fin p))) (bounded : Bool) =>
  ∃ (n K : Nat) (G : Finset (Fin n × Fin n)) (port : Fin p → Fin n) (w : Fin n → Nat),
    (∀ edge ∈ G, edge.1 < edge.2) ∧ Function.Injective port ∧ (∀ i, w (port i) = a i) ∧
    (bounded = true → n ≤ 5*d+4*p+2+(3*(p+(p*p)/4)+1)*2^d) ∧
    (∃ D S : Finset (Fin n), D.card ≤ d ∧ bipOn G (Finset.univ \ D) S) ∧
    (∀ b : Nat, (∃ C, hits G C ∧ C.sum w ≤ b) ↔ K ≤ b) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ edge ∈ F, edge.1 < edge.2) → ∀ b : Nat,
        ((∃ C I, hits G C ∧ hits F I ∧ (∀ edge ∈ A, port edge.1 ∈ C ∨ edge.2 ∈ I) ∧
          C.sum w + I.card ≤ K+b) ↔
         ∃ Q ∈ fam, ∃ (L : Finset (Fin p)) (I : Finset (Fin t)), L ⊆ Q ∧ hits F I ∧
           (∀ edge ∈ A, edge.1 ∈ Q → edge.1 ∈ L ∨ edge.2 ∈ I) ∧ L.sum a + I.card ≤ b)
  ∀ fam : Finset (Finset (Fin p)), fam.Nonempty →
  (∀ X ∈ fam, ∀ Y ∈ fam, X ⊆ Y → X = Y) →
  let cuts := fun (B : Finset (Finset (Fin p))) (T : Finset (Fin p)) =>
    ∀ X ∈ B, ∃ i ∈ T, i ∈ X
  let criterion := ∃ (S : Finset (Fin p)) (piece : Fin (2^d) → Finset (Finset (Fin p))),
      (∀ j, (piece j).Nonempty ∧ piece j ⊆ fam) ∧
      (∀ X ∈ fam, ∃ j, X ∈ piece j) ∧
      ∀ j (T : Finset (Fin p)), cuts fam T → (∀ i ∈ T, ¬ cuts fam (T.erase i)) →
        (∃ i ∈ T, cuts (piece j) {i}) ∨
        (∃ i ∈ T, ∃ k ∈ T, i ∈ S ∧ k ∉ S ∧ cuts (piece j) {i,k})
  (pool fam false ↔ criterion) ∧ (criterion → pool fam true) := by
  classical
  intro p d a ha hits bipOn pool fam hne hanti cuts criterion
  have CP : criterion ↔ L_lib_1696_aux.Criterion (d:=d) fam := by
    have eraseEq (T : Finset (Fin p)) (i : Fin p) :
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable; T.erase i) = T.erase i := by
      apply congrArg (fun d : DecidableEq (Fin p) => @Finset.erase _ d T i)
      funext i j
      exact Subsingleton.elim _ _
    have one (i : Fin p) :
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable; ({i} : Finset (Fin p)))={i} := rfl
    have two (i j : Fin p) :
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable; ({i,j} : Finset (Fin p)))={i,j} := by
      apply congrArg (fun d : DecidableEq (Fin p) => @Insert.insert (Fin p) (Finset (Fin p))
        (@Finset.instInsert (Fin p) d) i {j})
      funext i j
      exact Subsingleton.elim _ _
    unfold criterion L_lib_1696_aux.Criterion L_lib_1696_aux.Minimal
    simp only [eraseEq,one,two,and_imp,L_lib_1696_aux.Hits,cuts]
  have PP (b : Bool) : pool fam b ↔ L_lib_1696_aux.Pool a d fam b := by
    have hDiff {α : Type} [DecidableEq α] (U S : Finset α) :
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable; U\S) = U\S := by
      apply congrArg (fun d : DecidableEq α => @SDiff.sdiff (Finset α) (@Finset.instSDiff α d) U S)
      funext i j
      exact Subsingleton.elim _ _
    unfold pool L_lib_1696_aux.Pool L_lib_1696_aux.probes L_lib_1696_aux.Hit L_lib_1696_aux.Bip hits bipOn
    simp only [hDiff]
  refine ⟨⟨fun h => CP.mpr (L_lib_1696_aux.needed ha hne ((PP false).mp h)),
    fun h => (PP false).mpr (L_lib_1696_aux.drop_bound (L_lib_1696_aux.sufficient a fam (CP.mp h)))⟩,?_⟩
  exact fun h => (PP true).mpr (L_lib_1696_aux.sufficient a fam (CP.mp h))
