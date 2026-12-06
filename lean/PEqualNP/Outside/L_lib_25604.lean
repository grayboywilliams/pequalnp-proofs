import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25604_aux

abbrev V (k : ℕ) := Finset (Fin k)
abbrev QSet (k q : ℕ) := {S : V k // S.card = q}
abbrev Test (k q : ℕ) := V k × (Fin k → Fin q)

def Rainbow {k q : ℕ} (t : Test k q) (U : V k) : Prop :=
  (U \ t.1).image t.2 = Finset.univ

open Finset

theorem rainbow_q {k q : ℕ} (t : Test k q) (U : V k) :
    Rainbow t U ↔ ∃ S : QSet k q, S.val ⊆ U ∧ Rainbow t S.val := by
  classical
  constructor
  · intro ht
    have get (c : Fin q) : ∃ u ∈ U\t.1, t.2 u=c :=
      Finset.mem_image.mp (ht.symm ▸ Finset.mem_univ c)
    choose f hf hg using get
    have hi : Function.Injective f := fun i j h => (hg i).symm.trans ((congrArg t.2 h).trans (hg j))
    let A : V k := Finset.univ.image f
    have ha (x : Fin k) (hx : x ∈ A) : x ∈ U\t.1 := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact hf i
    have hc : A.card=q := by rw [Finset.card_image_of_injective _ hi]; simp
    refine ⟨⟨A,hc⟩,fun x hx => (Finset.mem_sdiff.mp (ha x hx)).1,?_⟩
    unfold Rainbow
    apply Finset.eq_univ_of_forall
    intro i
    exact Finset.mem_image.mpr ⟨f i,Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,(Finset.mem_sdiff.mp (hf i)).2⟩,hg i⟩
  · rintro ⟨S,hS,hs⟩
    unfold Rainbow at hs ⊢
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp (hs.symm ▸ Finset.mem_univ i)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr
      ⟨hS (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩,e⟩

private def grid {k q : ℕ} : Fin q × Fin (k/q) ↪ Fin k where
  toFun p := ⟨p.1.val*(k/q)+p.2.val,by
    have h₁ := p.1.isLt
    have h₂ := p.2.isLt
    have h₃ := Nat.div_mul_le_self k q
    rw [Nat.mul_comm] at h₃
    have hl := Nat.mul_le_mul_right (k/q) h₁
    rw [Nat.succ_mul] at hl
    omega⟩
  inj' := by
    intro p r h
    have h₀ := congrArg Fin.val h
    change p.1.val*(k/q)+p.2.val=r.1.val*(k/q)+r.2.val at h₀
    have hm : 0 < k/q := lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    have hd (a b : ℕ) (hb : b < k/q) : (a*(k/q)+b)/(k/q)=a := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt hb,zero_add]
    have hr (a b : ℕ) (hb : b < k/q) : (a*(k/q)+b)%(k/q)=b := by
      simp [Nat.add_mod,Nat.mod_eq_of_lt hb]
    exact Prod.ext (Fin.ext (by simpa [hd _ _ p.2.isLt,hd _ _ r.2.isLt] using congrArg (·/(k/q)) h₀))
      (Fin.ext (by simpa [hr _ _ p.2.isLt,hr _ _ r.2.isLt] using congrArg (·%(k/q)) h₀))

private theorem finite_choice_count (m s : ℕ) :
    Fintype.card {S : V m // S.card ≤ s} =
      ∑ j ∈ Finset.range (min s m+1), Nat.choose m j := by
  classical
  let r := min s m + 1
  let E : {S : V m // S.card ≤ s} ≃ Σ j : Fin r, QSet m j.val :=
    { toFun := fun S => ⟨⟨S.val.card,by
        have h₁ : S.val.card ≤ m := by simpa using Finset.card_le_univ S.val
        have h₂ := S.property
        dsimp [r]
        omega⟩,
        S.val,rfl⟩
      invFun := fun p => ⟨p.2.val,by have := p.1.isLt; have := p.2.property; dsimp [r] at *; omega⟩
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨j,S,h⟩; cases j; dsimp only at h; subst h; rfl }
  rw [Fintype.card_congr E,Fintype.card_sigma]
  have h (j : Fin r) : Fintype.card (QSet m j.val) = Nat.choose m j.val := by
    let e : QSet m j.val ≃ ↥((Finset.univ : V m).powersetCard j.val) :=
      Equiv.subtypeEquivRight fun S => by simp [Finset.mem_powersetCard]
    rw [Fintype.card_congr e,Fintype.card_coe,Finset.card_powersetCard]
    simp
  simp_rw [h]
  exact Fin.sum_univ_eq_sum_range (fun j => Nat.choose m j) r

open Polynomial Matrix

abbrev Space (k : ℕ) := Fin k → ℚ

private noncomputable def weights {k : ℕ} (E : V k) : Polynomial ℚ :=
  ∏ i ∈ E, (X-C (i.val : ℚ))

private theorem weight_nonzero {k : ℕ} (E : V k) (i : Fin k) :
    (weights E).eval (i.val : ℚ) ≠ 0 ↔ i ∉ E := by
  classical
  unfold weights
  change (Polynomial.evalRingHom (i.val:ℚ)) (E.prod (fun j : Fin k => X-C (j.val:ℚ))) ≠ 0 ↔ _
  rw [map_prod]
  simp only [Polynomial.coe_evalRingHom,eval_sub,eval_X,eval_C,Finset.prod_ne_zero_iff,sub_ne_zero]
  constructor
  · intro h hi
    exact h i hi rfl
  · intro h j hj hij
    exact h ((Fin.ext (by exact_mod_cast hij)).symm ▸ hj)

private noncomputable def coloured {k q : ℕ} (t : Test k q) (j : Fin q) : Space k :=
  fun i => if t.2 i=j then (weights t.1).eval i.val else 0

private noncomputable def wedge {k q : ℕ} (t : Test k q) : ⋀[ℚ]^q (Space k) :=
  exteriorPower.ιMulti ℚ q (coloured t)

private noncomputable def coord {k q : ℕ} (U : QSet k q) : (⋀[ℚ]^q (Space k)) →ₗ[ℚ] ℚ :=
  exteriorPower.ιMultiDual ℚ q (Pi.basisFun ℚ (Fin k)) ⟨U.val,U.property⟩

private theorem coord_wedge {k q : ℕ} (t : Test k q) (U : QSet k q) :
    coord U (wedge t) ≠ 0 ↔ Rainbow t U.val := by
  classical
  let E : Fin q ↪o Fin k := Set.powersetCard.ofFinEmbEquiv.symm ⟨U.val,U.property⟩
  have em (x : Fin k) : (∃ i, E i=x) ↔ x ∈ U.val :=
    Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ _
  let M : Matrix (Fin q) (Fin q) ℚ := Matrix.of fun i j => coloured t i (E j)
  have hM : coord U (wedge t) = M.det := by
    simp only [coord,wedge,exteriorPower.ιMultiDual_apply_ιMulti]
    congr 1
  rw [hM]
  constructor
  · intro h
    unfold Rainbow
    apply Finset.eq_univ_of_forall
    intro c
    by_contra hn
    apply h
    apply Matrix.det_eq_zero_of_row_eq_zero c
    intro j
    change coloured t c (E j) = 0
    unfold coloured
    split
    next he =>
      have hE : E j ∈ t.1 := by
        by_contra h'
        exact hn (Finset.mem_image.mpr ⟨E j,Finset.mem_sdiff.mpr ⟨(em (E j)).mp ⟨j,rfl⟩,h'⟩,he⟩)
      by_contra H
      exact (weight_nonzero t.1 (E j)).mp H hE
    next => rfl
  · intro h
    let f (j : Fin q) := t.2 (E j)
    have each (j : Fin q) : ∃ l, f l=j ∧ E l ∉ t.1 := by
      obtain ⟨x,hx,h'⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_univ j)
      obtain ⟨l,rfl⟩ := (em x).mpr (Finset.mem_sdiff.mp hx).1
      exact ⟨l,h',(Finset.mem_sdiff.mp hx).2⟩
    have hsur : Function.Surjective f := fun j => ⟨(each j).choose,(each j).choose_spec.1⟩
    have hf := Finite.injective_iff_surjective.mpr hsur
    let σ := Equiv.ofBijective f ⟨hf,hsur⟩
    have hE (i : Fin q) : E i ∉ t.1 := by
      obtain ⟨j,hj,hN⟩ := each (f i)
      have he := σ.injective hj
      exact he ▸ hN
    have he : M.submatrix σ id = diagonal (fun i => (weights t.1).eval ((E i).val : ℚ)) := by
      ext i j
      change (if f j = f i then _ else 0) = _
      by_cases hij : i=j
      · subst j
        simp [Matrix.diagonal_apply]
      · have h' : f j ≠ f i := hf.ne (Ne.symm hij)
        simp [h',hij,Matrix.diagonal_apply]
    intro hz
    have he' := Matrix.det_permute σ M
    rw [he,hz,mul_zero,Matrix.det_diagonal] at he'
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => (weight_nonzero t.1 (E i)).mpr (hE i))) he'

private noncomputable def evaluate (k s : ℕ) : degreeLT ℚ (s+1) →ₗ[ℚ] Space k :=
  (LinearMap.pi (fun i : Fin k => Polynomial.leval (i.val:ℚ))).comp (degreeLT ℚ (s+1)).subtype

private theorem eval_inj {k s : ℕ} (hk : s+1 ≤ k) : Function.Injective (evaluate k s) := by
  classical
  apply (LinearMap.ker_eq_bot).mp
  refine le_antisymm (fun P h => ?_) bot_le
  change P = 0
  apply Subtype.ext
  by_contra hp
  have hz : ∀ i : Fin k, (P.val : Polynomial ℚ).eval (i.val : ℚ) = 0 :=
    fun i => congrFun (LinearMap.mem_ker.mp h) i
  let xs : Finset ℚ := Finset.univ.image (fun i : Fin k => (i.val : ℚ))
  have hX : xs.card = k := by
    rw [Finset.card_image_of_injective _ (fun i j e => Fin.ext (by exact_mod_cast e))]
    simp
  have hdeg : (P.val : Polynomial ℚ).natDegree < s+1 :=
    (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (Polynomial.mem_degreeLT.mp P.property)
  have hR : xs.card ≤ (P.val : Polynomial ℚ).natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show y ∈ xs from hy)
    exact (Polynomial.mem_roots hp).mpr (hz i)
  omega

private theorem witness_rank {k q s : ℕ} (hq : 0 < q) (B : Finset (QSet k q))
    (witness : ∀ U ∈ B, ∃ t : Test k q, t.1.card ≤ s ∧ Rainbow t U.val ∧
      ∀ W ∈ B, W ≠ U → ¬ Rainbow t W.val) :
    B.card ≤ Nat.choose k q - Nat.choose (k-(s+1)) q := by
  classical
  by_cases hk : s+1 ≤ k
  · let W := LinearMap.range (evaluate k s)
    let A := exteriorPower.map q W.mkQ
    have hW : Module.finrank ℚ W = s+1 := by
      rw [LinearMap.finrank_range_of_inj (eval_inj hk),
        (Polynomial.degreeLTEquiv ℚ (s+1)).finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    have hK : Module.finrank ℚ A.ker = Nat.choose k q - Nat.choose (k-(s+1)) q := by
      have hSur : Function.Surjective A := exteriorPower.map_surjective W.mkQ_surjective
      have hh := A.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hSur,finrank_top,exteriorPower.finrank_eq,
        Submodule.finrank_quotient,hW,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
        exteriorPower.finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
      omega
    have hKer (t : Test k q) (ht : t.1.card ≤ s) : wedge t ∈ A.ker := by
      have hDegree : (weights t.1).natDegree ≤ t.1.card := by
        unfold weights
        apply (Polynomial.natDegree_prod_le _ _).trans
        simp only [Polynomial.natDegree_X_sub_C,Finset.sum_const,nsmul_eq_mul,mul_one]
        exact le_rfl
      have hmem : weights t.1 ∈ degreeLT ℚ (s+1) := by
        apply Polynomial.mem_degreeLT.mpr
        have hh : (weights t.1).natDegree < s+1 := by omega
        exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hh)
      have sh (i : Fin k) : (∑ j : Fin q, coloured t j i) = (weights t.1).eval (i.val:ℚ) := by
        simp [coloured,Finset.sum_ite_eq']
      have hSum : (∑ j : Fin q, coloured t j) ∈ W := by
        refine ⟨⟨weights t.1,hmem⟩,?_⟩
        funext i
        change (weights t.1).eval (i.val:ℚ) = (∑ j : Fin q, coloured t j) i
        rw [Finset.sum_apply]
        exact (sh i).symm
      have hz : (∑ j : Fin q, W.mkQ (coloured t j)) = 0 := by
        rw [← map_sum]
        exact Submodule.Quotient.mk_eq_zero _ |>.mpr hSum
      have hD : ¬ LinearIndependent ℚ (W.mkQ ∘ coloured t) := by
        intro h
        have hh := (linearIndependent_iff'.mp h) Finset.univ (fun _ => 1) (by simpa using hz)
        exact one_ne_zero (hh ⟨0,hq⟩ (Finset.mem_univ _))
      change A (wedge t)=0
      rw [show A (wedge t) = exteriorPower.ιMulti ℚ q (W.mkQ ∘ coloured t) from
        exteriorPower.map_apply_ιMulti _ _]
      exact AlternatingMap.map_linearDependent _ _ hD
    have hex (U : ↥B) := witness U.val U.property
    choose ts hs hR hX using hex
    let v (U : ↥B) : A.ker := (coord U.val (wedge (ts U)))⁻¹ • ⟨wedge (ts U), hKer _ (hs U)⟩
    let L (U : ↥B) : A.ker →ₗ[ℚ] ℚ := (coord U.val).comp A.ker.subtype
    have eval_v (U V : ↥B) :
        L U (v V) = (coord V.val (wedge (ts V)))⁻¹ * coord U.val (wedge (ts V)) := by
      simp [L,v,smul_eq_mul]
    have hl : LinearIndependent ℚ v := by
      apply LinearIndependent.of_pairwise_dual_eq_zero_one v L
      · intro U V hUV
        rw [eval_v]
        have he : coord U.val (wedge (ts V)) = 0 := by
          by_contra he
          exact hX V U.val U.property (fun he => hUV (Subtype.ext he)) ((coord_wedge _ _).mp he)
        simp [he]
      · intro U
        rw [eval_v]
        exact inv_mul_cancel₀ ((coord_wedge _ _).mpr (hR U))
    simpa only [Fintype.card_coe,hK] using hl.fintype_card_le_finrank
  · have he : k-(s+1)=0 := by omega
    rw [he,Nat.choose_eq_zero_of_lt hq,Nat.sub_zero]
    let E : QSet k q ≃ ↥((Finset.univ : V k).powersetCard q) :=
      Equiv.subtypeEquivRight fun S => by simp [Finset.mem_powersetCard]
    have hC : Fintype.card (QSet k q) = Nat.choose k q := by
      rw [Fintype.card_congr E,Fintype.card_coe,Finset.card_powersetCard]; simp
    exact hC ▸ Finset.card_le_univ B

private theorem qsets_card (k q : ℕ) : Fintype.card (QSet k q) = Nat.choose k q := by
  let E : QSet k q ≃ ↥((Finset.univ : V k).powersetCard q) :=
    Equiv.subtypeEquivRight fun S => by simp [Finset.mem_powersetCard]
  rw [Fintype.card_congr E,Fintype.card_coe,Finset.card_powersetCard]
  simp

private def limited {α : Type} [Fintype α] [DecidableEq α] (r : ℕ) : Finset (Finset α) :=
  Finset.univ.filter (fun B => B.card ≤ r)

private theorem limited_count {α : Type} [Fintype α] [DecidableEq α] (r : ℕ)
    (hr : r ≤ Fintype.card α) :
    (limited (α:=α) r).card = ∑ j ∈ Finset.range (r+1), Nat.choose (Fintype.card α) j := by
  classical
  let e := Fintype.equivFin α
  let E : ↥(limited (α:=α) r) ≃ {S : V (Fintype.card α) // S.card ≤ r} :=
    Equiv.subtypeEquiv (Equiv.finsetCongr e) (by intro B; simp [limited,Equiv.finsetCongr])
  have h := Fintype.card_congr E
  rw [Fintype.card_coe,finite_choice_count,Nat.min_eq_left hr] at h
  exact h

abbrev EdgeSet (k : ℕ) := Finset (V k × V k)
abbrev PairCode (k r : ℕ) := QSet k r × QSet k r
abbrev Atom (k r : ℕ) := QSet k (r+1) ⊕ PairCode k r

def seen {k q : ℕ} (t : Test k q) (U : V k) : Finset (Fin q) :=
  (U \ t.1).image t.2

def palette {k q : ℕ} (t : Test k q) (U : V k) (c : Fin q) : Prop :=
  seen t U = Finset.univ.erase c

def clash {k q : ℕ} (t : Test k q) (U W : V k) : Prop :=
  ∃ c, palette t U c ∧ palette t W c

def pass {k q : ℕ} (t : Test k q) (p : V k × V k) : Prop :=
  ∃ x y : Fin q, x ≠ y ∧ x ∉ seen t p.1 ∧ y ∉ seen t p.2

def Split {k : ℕ} (r : ℕ) (G : EdgeSet k) : Prop :=
  ∃ side : V k, ∀ p ∈ G, p.1 ⊆ side ∧ Disjoint p.2 side ∧ p.1.card = r ∧ p.2.card = r

noncomputable def GraphProfile {k q : ℕ} (s : ℕ) (G : EdgeSet k) : Finset (Test k q) := by
  classical
  exact univ.filter (fun t => t.1.card ≤ s ∧ ∀ p ∈ G, pass t p)

noncomputable def smallProfiles (k r s : ℕ) : Finset (Finset (Test k (r+1))) := by
  classical
  exact ((univ : Finset (EdgeSet k)).filter (Split r)).image (GraphProfile s)

noncomputable def allProfiles (k r s : ℕ) : Finset (Finset (Test k (r+1))) := by
  classical
  exact (univ : Finset (EdgeSet k)).image (GraphProfile s)

lemma mem_graphProfile {k q s : ℕ} {G : EdgeSet k} {t : Test k q} :
    t ∈ GraphProfile s G ↔ t.1.card ≤ s ∧ ∀ p ∈ G, pass t p := by
  simp [GraphProfile]

lemma profiles_mono (k r s : ℕ) : (smallProfiles k r s).card ≤ (allProfiles k r s).card := by
  classical
  exact card_le_card (image_subset_image (filter_subset _ _))

lemma seen_mono {k q : ℕ} (t : Test k q) {U W : V k} (h : U ⊆ W) :
    seen t U ⊆ seen t W := by
  apply image_subset_image
  intro x hx
  exact mem_sdiff.mpr ⟨h (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩

lemma missing_unique {q : ℕ} {U : Finset (Fin q)} {c d : Fin q}
    (hc : U = univ.erase c) (hd : U = univ.erase d) : c=d := by
  by_contra h
  have hm : c ∈ (univ : Finset (Fin q)).erase d := mem_erase.mpr ⟨h,mem_univ _⟩
  rw [← hd,hc] at hm
  exact (mem_erase.mp hm).1 rfl

lemma pass_iff {k q : ℕ} (t : Test k q) (p : V k × V k) :
    ¬pass t p ↔ Rainbow t p.1 ∨ Rainbow t p.2 ∨ clash t p.1 p.2 := by
  classical
  constructor
  · intro h
    by_cases hA : Rainbow t p.1
    · exact Or.inl hA
    by_cases hB : Rainbow t p.2
    · exact Or.inr (Or.inl hB)
    have miss (U : V k) (hn : ¬Rainbow t U) : ∃ c : Fin q, c ∉ seen t U := by
      by_contra! H
      exact hn (eq_univ_of_forall H)
    obtain ⟨x,hx⟩ := miss p.1 hA
    obtain ⟨y,hy⟩ := miss p.2 hB
    have eq : x=y := by by_contra hn; exact h ⟨x,y,hn,hx,hy⟩
    subst y
    refine Or.inr (Or.inr ⟨x,?_,?_⟩)
    · ext z
      simp only [mem_erase,mem_univ,and_true]
      exact ⟨fun hz hz' => hx (hz' ▸ hz),fun hn => by
        by_contra hz; exact h ⟨z,x,hn,hz,hy⟩⟩
    · ext z
      simp only [mem_erase,mem_univ,and_true]
      exact ⟨fun hz hz' => hy (hz' ▸ hz),fun hn => by
        by_contra hz; exact h ⟨x,z,hn.symm,hx,hz⟩⟩
  · intro h hh
    obtain ⟨x,y,he,hx,hy⟩ := hh
    rcases h with hA | hB | ⟨c,hA,hB⟩
    · have he : seen t p.1 = univ := hA
      exact hx (he.symm ▸ mem_univ x)
    · have he : seen t p.2 = univ := hB
      exact hy (he.symm ▸ mem_univ y)
    · have ex : x=c := by
        by_contra hn; exact hx (hA.symm ▸ mem_erase.mpr ⟨hn,mem_univ _⟩)
      have ey : y=c := by
        by_contra hn; exact hy (hB.symm ▸ mem_erase.mpr ⟨hn,mem_univ _⟩)
      exact he (ex.trans ey.symm)

lemma rainbow_impossible {k r : ℕ} (t : Test k (r+1)) (U : V k) (hn : U.card ≤ r) :
    ¬Rainbow t U := by
  intro h
  have e := (card_image_le (s:=U\t.1) (f:=t.2)).trans (card_le_card (sdiff_subset (s:=U) (t:=t.1)))
  rw [show (U\t.1).image t.2 = univ from h,card_univ,Fintype.card_fin] at e
  omega

lemma pass_split {k r : ℕ} (t : Test k (r+1)) (p : V k × V k)
    (hp₁ : p.1.card ≤ r) (hp₂ : p.2.card ≤ r) :
    pass t p ↔ ¬clash t p.1 p.2 := by
  classical
  have e := pass_iff t p
  rw [or_iff_right (rainbow_impossible t _ hp₁),or_iff_right (rainbow_impossible t _ hp₂)] at e
  tauto

lemma palette_subset {k r : ℕ} (t : Test k (r+1)) (U : V k) {c : Fin (r+1)}
    (h : palette t U c) : ∃ W : QSet k r, W.val ⊆ U ∧ palette t W.val c := by
  classical
  let S := (univ : Finset (Fin (r+1))).erase c
  have hS : Set.SurjOn t.2 (↑(U\t.1) : Set (Fin k)) (↑S : Set (Fin (r+1))) := by
    intro y hy
    have e : y ∈ seen t U := h.symm ▸ hy
    exact mem_image.mp e
  obtain ⟨W,hW,hi,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ S hS
  have hc : W.card = r := by
    rw [← card_image_of_injOn hi,he]
    simp [S,Finset.card_erase_of_mem (mem_univ c)]
  have hD : W \ t.1 = W := by
    apply subset_antisymm sdiff_subset
    intro y hy
    exact mem_sdiff.mpr ⟨hy,(mem_sdiff.mp (hW hy)).2⟩
  exact ⟨⟨W,hc⟩,fun y hy => (mem_sdiff.mp (hW hy)).1,by unfold palette seen; rwa [hD]⟩

def atomClash {k r : ℕ} (t : Test k (r+1)) : Atom k r → Prop
  | .inl U => Rainbow t U.val
  | .inr p => clash t p.1.val p.2.val

def derived {k r : ℕ} (G : EdgeSet k) : Atom k r → Prop
  | .inl U => ∃ p ∈ G, U.val ⊆ p.1 ∨ U.val ⊆ p.2
  | .inr u => ∃ p ∈ G, u.1.val ⊆ p.1 ∧ u.2.val ⊆ p.2

noncomputable def Core {k r : ℕ} (G : EdgeSet k) : Finset (Atom k r) := by
  classical
  exact univ.filter (derived G)

noncomputable def AtomProfile {k r : ℕ} (s : ℕ) (B : Finset (Atom k r)) : Finset (Test k (r+1)) := by
  classical
  exact univ.filter (fun t => t.1.card ≤ s ∧ ∀ U ∈ B, ¬atomClash t U)

lemma mem_atomProfile {k r s : ℕ} {B : Finset (Atom k r)} {t : Test k (r+1)} :
    t ∈ AtomProfile s B ↔ t.1.card ≤ s ∧ ∀ U ∈ B, ¬atomClash t U := by
  simp [AtomProfile]

lemma core_mem {k r : ℕ} {G : EdgeSet k} {u : Atom k r} :
    u ∈ Core G ↔ derived G u := by
  simp [Core]

lemma core_complete {k r s : ℕ} (G : EdgeSet k) :
    GraphProfile (q:=r+1) s G = AtomProfile s (Core G) := by
  classical
  ext t
  rw [mem_graphProfile,mem_atomProfile]
  apply and_congr_right
  intro _
  constructor
  · intro h U hU hu
    cases U with
    | inl U =>
      obtain ⟨p,hp,hs⟩ := core_mem.mp hU
      obtain ⟨x,y,hne,hx,hy⟩ := h p hp
      change seen t U.val = univ at hu
      rcases hs with hs|hs
      · exact hx (seen_mono t hs (hu.symm ▸ mem_univ x))
      · exact hy (seen_mono t hs (hu.symm ▸ mem_univ y))
    | inr U =>
      obtain ⟨p,hp,h₁,h₂⟩ := core_mem.mp hU
      obtain ⟨c,hc,hd⟩ := hu
      obtain ⟨x,y,hne,hx,hy⟩ := h p hp
      have ex : x=c := by
        by_contra he
        exact hx (seen_mono t h₁ (hc.symm ▸ mem_erase.mpr ⟨he,mem_univ _⟩))
      have ey : y=c := by
        by_contra he
        exact hy (seen_mono t h₂ (hd.symm ▸ mem_erase.mpr ⟨he,mem_univ _⟩))
      exact hne (ex.trans ey.symm)
  · intro h p hp
    by_contra hn
    rcases (pass_iff t p).mp hn with h₁ | h₂ | ⟨c,h₃,h₄⟩
    · obtain ⟨S,hS,he⟩ := (rainbow_q _ _).mp h₁
      exact h (.inl S) (core_mem.mpr ⟨p,hp,Or.inl hS⟩) he
    · obtain ⟨S,hS,he⟩ := (rainbow_q _ _).mp h₂
      exact h (.inl S) (core_mem.mpr ⟨p,hp,Or.inr hS⟩) he
    · obtain ⟨U,hU,hu⟩ := palette_subset t _ h₃
      obtain ⟨W,hW,hw⟩ := palette_subset t _ h₄
      exact h (.inr (U,W)) (core_mem.mpr ⟨p,hp,hU,hW⟩) ⟨c,hu,hw⟩

lemma atom_private_tests {k r s : ℕ} (A : Finset (Atom k r)) :
    ∃ B : Finset (Atom k r), AtomProfile s B = AtomProfile s A ∧
      ∀ U ∈ B, ∃ t : Test k (r+1), t.1.card ≤ s ∧ atomClash t U ∧
        ∀ W ∈ B, W ≠ U → ¬atomClash t W := by
  classical
  let C := A.powerset.filter (fun B => AtomProfile s B = AtomProfile s A)
  have hNE : C.Nonempty := ⟨A,by simp [C]⟩
  obtain ⟨B,hB,hMin⟩ := C.exists_min_image Finset.card hNE
  have hb : B ⊆ A ∧ AtomProfile s B = AtomProfile s A := by simpa [C] using hB
  refine ⟨B,hb.2,?_⟩
  intro U hU
  have hne : AtomProfile s (B.erase U) ≠ AtomProfile s B := by
    intro e
    have hc : B.erase U ∈ C :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hb.1),e.trans hb.2⟩
    exact (Nat.not_le_of_lt (card_lt_card (erase_ssubset hU))) (hMin _ hc)
  have hs : AtomProfile s B ⊆ AtomProfile s (B.erase U) := by
    intro t ht
    obtain ⟨he,ht⟩ := mem_atomProfile.mp ht
    exact mem_atomProfile.mpr ⟨he,fun W hW => ht W (mem_erase.mp hW).2⟩
  have hex : ∃ t ∈ AtomProfile s (B.erase U), t ∉ AtomProfile s B := by
    by_contra! h
    exact hne (Finset.Subset.antisymm h hs)
  obtain ⟨t,ht,hn⟩ := hex
  obtain ⟨hS,hP⟩ := mem_atomProfile.mp ht
  have e : atomClash t U := by
    by_contra hu
    apply hn
    refine mem_atomProfile.mpr ⟨hS,fun W hW => ?_⟩
    by_cases eq : W=U
    · exact eq.symm ▸ hu
    · exact hP W (mem_erase.mpr ⟨eq,hW⟩)
  exact ⟨t,hS,e,fun W hW h => hP W (mem_erase.mpr ⟨h,hW⟩)⟩

abbrev TileLine (k r : ℕ) := Fin r → Fin (k/(2*r))
abbrev Tile (k r : ℕ) := TileLine k r × TileLine k r

def gridSide (k r : ℕ) : Bool × Fin r × Fin (k/(2*r)) ↪ Fin k where
  toFun x := grid (q:=2*r)
    (⟨if x.1 then r+x.2.1.val else x.2.1.val,by
      have := x.2.1.isLt
      split <;> omega⟩,x.2.2)
  inj' := by
    rintro ⟨b,i,u⟩ ⟨c,j,v⟩ h
    have e := grid.injective h
    have el := congrArg (fun x : Fin (2*r) × Fin (k/(2*r)) => x.1.val) e
    have er : u=v := congrArg Prod.snd e
    have H := i.isLt
    have J := j.isLt
    cases b <;> cases c <;> simp at el
    · exact Prod.ext rfl (Prod.ext (Fin.ext el) er)
    · omega
    · omega
    · exact Prod.ext rfl (Prod.ext (Fin.ext (by omega)) er)

def sideTile {k r : ℕ} (b : Bool) (f : TileLine k r) : QSet k r :=
  let g (i : Fin r) := gridSide k r (b,i,f i)
  ⟨univ.image g,by
    have hg : Function.Injective g := fun i j e =>
      congrArg (fun z : Bool × Fin r × Fin (k/(2*r)) => z.2.1) ((gridSide k r).injective e)
    rw [card_image_of_injective _ hg]
    simp⟩

lemma sideTile_mem {k r : ℕ} (b : Bool) (f : TileLine k r) (x : Fin k) :
    x ∈ (sideTile b f).val ↔ ∃ i : Fin r, gridSide k r (b,i,f i)=x := by
  simp [sideTile]

def tilePair {k r : ℕ} (f : Tile k r) : V k × V k :=
  ((sideTile false f.1).val,(sideTile true f.2).val)

def tiles {k r : ℕ} (S : Finset (Tile k r)) : EdgeSet k := S.image tilePair

lemma tiles_split {k r : ℕ} (S : Finset (Tile k r)) : Split r (tiles S) := by
  let T := (univ : Finset (Fin r × Fin (k/(2*r)))).image (fun x => gridSide k r (false,x))
  refine ⟨T,?_⟩
  intro p hp
  obtain ⟨f,_,rfl⟩ := mem_image.mp hp
  refine ⟨?_,disjoint_left.mpr ?_,(sideTile false f.1).property,(sideTile true f.2).property⟩
  · intro v hv
    obtain ⟨i,rfl⟩ := (sideTile_mem false f.1 v).mp hv
    exact mem_image.mpr ⟨(i,f.1 i),mem_univ _,rfl⟩
  · intro v hv ht
    obtain ⟨i,rfl⟩ := (sideTile_mem true f.2 v).mp hv
    obtain ⟨j,_,hj⟩ := mem_image.mp ht
    have e := (gridSide k r).injective hj
    have er : false=true := congrArg Prod.fst e
    contradiction

noncomputable def extendGrid {k r : ℕ} (f : Bool × Fin r × Fin (k/(2*r)) → Fin (r+1)) (x : Fin k) :
    Fin (r+1) :=
  if h : ∃ t, gridSide k r t=x then h.choose |> f else Fin.last r

lemma extend_grid {k r : ℕ} (f : Bool × Fin r × Fin (k/(2*r)) → Fin (r+1))
    (x : Bool × Fin r × Fin (k/(2*r))) :
    extendGrid f (gridSide k r x) = f x := by
  unfold extendGrid
  split
  · rename_i h
    exact congrArg f ((gridSide k r).injective h.choose_spec)
  · rename_i h
    exact (h ⟨x,rfl⟩).elim

noncomputable def colourTest {k r : ℕ} (a : TileLine k r) (R : Fin r → Fin (k/(2*r)) → Fin r) (E : V k) :
    Test k (r+1) :=
  (E,extendGrid (fun x => if x.1 then (R x.2.1 x.2.2).castSucc
    else if x.2.2=a x.2.1 then x.2.1.castSucc else Fin.last r))

lemma colour_left {k r : ℕ} (a : TileLine k r) (R : Fin r → Fin (k/(2*r)) → Fin r)
    (E : V k) (i : Fin r) (z : Fin (k/(2*r))) :
    (colourTest a R E).2 (gridSide k r (false,i,z)) = (if z=a i then i.castSucc else Fin.last r) := by
  simp [colourTest,extend_grid]

lemma colour_right {k r : ℕ} (a : TileLine k r) (R : Fin r → Fin (k/(2*r)) → Fin r)
    (E : V k) (i : Fin r) (z : Fin (k/(2*r))) :
    (colourTest a R E).2 (gridSide k r (true,i,z)) = (R i z).castSucc := by
  simp [colourTest,extend_grid]

def surviving {k r : ℕ} (E : V k) (b : Bool) (x : TileLine k r) (i : Fin r) : Prop :=
  gridSide k r (b,i,x i) ∉ E

lemma image_side {k r q : ℕ} (t : Test k q) (b : Bool) (x : TileLine k r) (c : Fin q) :
    c ∈ seen t (sideTile b x).val ↔
      ∃ i, surviving t.1 b x i ∧ t.2 (gridSide k r (b,i,x i))=c := by
  unfold seen
  constructor
  · intro hc
    obtain ⟨v,hv,he⟩ := mem_image.mp hc
    obtain ⟨i,rfl⟩ := (sideTile_mem b x v).mp (mem_sdiff.mp hv).1
    exact ⟨i,(mem_sdiff.mp hv).2,he⟩
  · rintro ⟨i,hi,he⟩
    exact mem_image.mpr ⟨_,mem_sdiff.mpr ⟨(sideTile_mem _ _ _).mpr ⟨i,rfl⟩,hi⟩,he⟩

lemma right_palette {k r : ℕ} (a : TileLine k r) (R : Fin r → Fin (k/(2*r)) → Fin r)
    (E : V k) (y : TileLine k r) :
    palette (colourTest a R E) (sideTile true y).val (Fin.last r) ↔
      ∀ c : Fin r, ∃ i, surviving E true y i ∧ R i (y i)=c := by
  constructor
  · intro h c
    have hc : c.castSucc ∈ seen (colourTest a R E) (sideTile true y).val := by
      rw [h]
      exact mem_erase.mpr ⟨Fin.castSucc_ne_last _,mem_univ _⟩
    obtain ⟨i,hi,he⟩ := (image_side _ _ _ _).mp hc
    rw [colour_right] at he
    exact ⟨i,hi,Fin.castSucc_injective _ he⟩
  · intro h
    unfold palette
    ext c
    induction c using Fin.lastCases with
    | last =>
      rw [image_side]
      simp [colour_right,Fin.castSucc_ne_last]
    | cast c =>
      have hc : c.castSucc ∈ (univ : Finset (Fin (r+1))).erase (Fin.last r) :=
        mem_erase.mpr ⟨Fin.castSucc_ne_last _,mem_univ _⟩
      refine iff_of_true ?_ hc
      obtain ⟨i,hi,e⟩ := h c
      exact (image_side _ _ _ _).mpr ⟨i,hi,by rw [colour_right,e]⟩

lemma left_palette {k r : ℕ} (a : TileLine k r) (R : Fin r → Fin (k/(2*r)) → Fin r)
    (E : V k) (x : TileLine k r) (hE : ∀ i z, gridSide k r (false,i,z) ∉ E) :
    palette (colourTest a R E) (sideTile false x).val (Fin.last r) ↔ x=a := by
  classical
  constructor
  · intro h
    funext i
    by_contra hn
    have he : Fin.last r ∈ seen (colourTest a R E) (sideTile false x).val :=
      (image_side _ _ _ _).mpr ⟨i,hE i _,by rw [colour_left,if_neg hn]⟩
    rw [h] at he
    exact (mem_erase.mp he).1 rfl
  · rintro rfl
    unfold palette
    ext c
    induction c using Fin.lastCases with
    | last =>
      rw [image_side]
      simp [colour_left,Fin.castSucc_ne_last]
    | cast c =>
      have hc : c.castSucc ∈ (univ : Finset (Fin (r+1))).erase (Fin.last r) :=
        mem_erase.mpr ⟨Fin.castSucc_ne_last _,mem_univ _⟩
      exact iff_of_true ((image_side _ _ _ _).mpr ⟨c,hE c _,by simp [colour_left]⟩) hc

lemma tile_clash {k r : ℕ} (a : TileLine k r) (R : Fin r → Fin (k/(2*r)) → Fin r)
    (E : V k) (x y : TileLine k r) (hE : ∀ i z, gridSide k r (false,i,z) ∉ E) :
    clash (colourTest a R E) (tilePair (x,y)).1 (tilePair (x,y)).2 ↔
      x=a ∧ ∀ c : Fin r, ∃ i, surviving E true y i ∧ R i (y i)=c := by
  constructor
  · rintro ⟨c,hL,hR⟩
    have he : c=Fin.last r := by
      by_contra hn
      have hh : Fin.last r ∈ seen (colourTest a R E) (sideTile true y).val :=
        hR.symm ▸ mem_erase.mpr ⟨fun e => hn e.symm,mem_univ _⟩
      obtain ⟨i,_,hi⟩ := (image_side _ _ _ _).mp hh
      rw [colour_right] at hi
      exact Fin.castSucc_ne_last _ hi
    subst c
    exact ⟨(left_palette _ _ _ _ hE).mp hL,(right_palette _ _ _ _).mp hR⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨Fin.last r,(left_palette _ _ _ _ hE).mpr h₁,(right_palette _ _ _ _).mpr h₂⟩

def preSlot {p h : ℕ} (i : Fin p) : Fin (p+h) := finSumFinEquiv (Sum.inl i)
def tailSlot {p h : ℕ} (i : Fin h) : Fin (p+h) := finSumFinEquiv (Sum.inr i)

def combined {p h n : ℕ} (x : Fin p → Fin n) (y : Fin h → Fin n) : Fin (p+h) → Fin n :=
  (Sum.elim x y) ∘ finSumFinEquiv.symm

lemma combined_pre {p h n : ℕ} (x : Fin p → Fin n) (y : Fin h → Fin n) (i : Fin p) :
    combined x y (preSlot (h:=h) i) = x i := by simp [combined,preSlot]

lemma combined_tail {p h n : ℕ} (x : Fin p → Fin n) (y : Fin h → Fin n) (i : Fin h) :
    combined x y (tailSlot (p:=p) i) = y i := by simp [combined,tailSlot]

def roleColour {p h n : ℕ} (a : Fin p → Fin n) (C : Fin h → Fin n → Fin h) (d : Fin h)
    (j : Fin (p+h)) (z : Fin n) : Fin (p+h) :=
  match finSumFinEquiv.symm j with
  | Sum.inl i => if z=a i then preSlot i else tailSlot d
  | Sum.inr i => tailSlot (C i z)

lemma colour_pre {p h n : ℕ} (a : Fin p → Fin n) (C : Fin h → Fin n → Fin h) (d : Fin h)
    (i : Fin p) (z : Fin n) :
    roleColour a C d (preSlot i) z = (if z=a i then preSlot i else tailSlot d) := by
  simp [roleColour,preSlot]

lemma colour_tail {p h n : ℕ} (a : Fin p → Fin n) (C : Fin h → Fin n → Fin h) (d : Fin h)
    (i : Fin h) (z : Fin n) :
    roleColour a C d (tailSlot i) z = tailSlot (C i z) := by
  simp [roleColour,tailSlot]

lemma slot_cases {p h : ℕ} (j : Fin (p+h)) :
    (∃ i : Fin p, preSlot i=j) ∨ (∃ i : Fin h, tailSlot i=j) := by
  generalize e : finSumFinEquiv.symm j = z
  have he := congrArg finSumFinEquiv e
  rw [Equiv.apply_symm_apply] at he
  cases z with
  | inl i => exact Or.inl ⟨i,he.symm⟩
  | inr i => exact Or.inr ⟨i,he.symm⟩

lemma pre_inj {p h : ℕ} : Function.Injective (@preSlot p h) :=
  fun x y h => Sum.inl.inj (finSumFinEquiv.injective h)

lemma tail_inj {p h : ℕ} : Function.Injective (@tailSlot p h) :=
  fun x y h => Sum.inr.inj (finSumFinEquiv.injective h)

lemma pre_tail_ne {p h : ℕ} (i : Fin p) (j : Fin h) : preSlot (h:=h) i ≠ tailSlot j := by
  intro e
  have eq : (Sum.inl i : Fin p ⊕ Fin h) = Sum.inr j := finSumFinEquiv.injective e
  cases eq

lemma role_complete {k p h : ℕ} {E : V k} (y : TileLine k (p+h))
    (a : Fin p → Fin (k/(2*(p+h)))) (C : Fin h → Fin (k/(2*(p+h))) → Fin h) (d : Fin h) :
    (∀ c : Fin (p+h), ∃ i, surviving E true y i ∧ roleColour a C d i (y i)=c) ↔
      (∀ i : Fin p, y (preSlot i)=a i ∧ surviving E true y (preSlot i)) ∧
      (∀ c : Fin h, ∃ i : Fin h, surviving E true y (tailSlot i) ∧ C i (y (tailSlot i))=c) := by
  constructor
  · intro H
    have hpre (j : Fin p) : y (preSlot j)=a j ∧ surviving E true y (preSlot j) := by
      obtain ⟨i,hi,he⟩ := H (preSlot j)
      rcases slot_cases i with ⟨v,rfl⟩|⟨v,rfl⟩
      · rw [colour_pre] at he
        split at he
        · obtain rfl := pre_inj he
          exact ⟨by assumption,hi⟩
        · exact (pre_tail_ne j d he.symm).elim
      · rw [colour_tail] at he
        exact (pre_tail_ne j _ he.symm).elim
    refine ⟨hpre,fun c => ?_⟩
    obtain ⟨i,hi,he⟩ := H (tailSlot c)
    rcases slot_cases i with ⟨v,rfl⟩|⟨v,rfl⟩
    · rw [colour_pre,if_pos (hpre v).1] at he
      exact (pre_tail_ne v c he).elim
    · rw [colour_tail] at he
      exact ⟨v,hi,tail_inj he⟩
  · rintro ⟨hpre,htail⟩ c
    rcases slot_cases c with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨preSlot i,(hpre i).2,by rw [colour_pre,if_pos (hpre i).1]⟩
    · obtain ⟨j,hj,he⟩ := htail i
      exact ⟨tailSlot j,hj,by rw [colour_tail,he]⟩

lemma from_split_inj {k r s : ℕ} {A : Type} [Fintype A]
    (G : A → EdgeSet k) (hS : ∀ x, Split r (G x))
    (hi : Function.Injective (GraphProfile (q:=r+1) s ∘ G)) :
    Fintype.card A ≤ (smallProfiles k r s).card := by
  classical
  let f (a : A) : ↥(smallProfiles k r s) :=
    ⟨GraphProfile s (G a),mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hS a⟩,rfl⟩⟩
  simpa only [Fintype.card_coe] using
    Fintype.card_le_of_injective f (fun _ _ e => hi (congrArg Subtype.val e))

lemma mem_tiles_profile {k r s : ℕ} (S : Finset (Tile k r)) (t : Test k (r+1)) :
    t ∈ GraphProfile s (tiles S) ↔ t.1.card ≤ s ∧
      ∀ f ∈ S, ¬clash t (tilePair f).1 (tilePair f).2 := by
  rw [mem_graphProfile]
  apply and_congr_right
  intro _
  have H (f : Tile k r) := pass_split t (tilePair f)
    (sideTile false f.1).property.le (sideTile true f.2).property.le
  constructor
  · intro hh f hf
    exact (H f).mp (hh _ (mem_image.mpr ⟨f,hf,rfl⟩))
  · intro hh p hp
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    exact (H f).mpr (hh f hf)

lemma combined_key {p h n : ℕ} (a : Fin p → Fin n) (b : Fin h → Fin n) :
    combined a b ∘ preSlot = a := funext (combined_pre a b)

lemma erased_bank (k p s : ℕ) :
    let r := p+1
    let n := k/(2*r)
    (∑ j ∈ Finset.range (min s n+1), Nat.choose n j)^(n^(2*r-1)) ≤
      (smallProfiles k r s).card := by
  classical
  intro r n
  let Key := TileLine k r × (Fin p → Fin n)
  let Config := Key → {S : V n // S.card ≤ s}
  let key (f : Tile k r) : Key := (f.1,f.2 ∘ preSlot)
  let entry (f : Tile k r) := f.2 (tailSlot (p:=p) (0 : Fin 1))
  let bank (F : Config) : Finset (Tile k r) :=
    univ.filter (fun f => entry f ∈ (F (key f)).val)
  let Er (S : V n) := S.image (fun z => gridSide k r (true,tailSlot (p:=p) (0 : Fin 1),z))
  let T (a : Key) (S : V n) := colourTest a.1 (roleColour a.2 (fun _ _ => 0) (0 : Fin 1)) (Er S)
  have er_card (S : V n) : (Er S).card=S.card :=
    card_image_of_injective _ (fun _ _ e => congrArg (fun z : Bool × Fin r × Fin n => z.2.2) ((gridSide k r).injective e))
  have er_key (S : V n) (c : Bool) (i : Fin r) (z : Fin n) :
      gridSide k r (c,i,z) ∈ Er S ↔ c=true ∧ i=tailSlot (p:=p) (0:Fin 1) ∧ z∈S := by
    constructor
    · intro he
      obtain ⟨v,hv,e⟩ := mem_image.mp he
      have eq := (gridSide k r).injective e
      have eb := congrArg Prod.fst eq
      have ei := congrArg (fun t : Bool × Fin r × Fin n => t.2.1) eq
      have ez : v=z := congrArg (fun t : Bool × Fin r × Fin n => t.2.2) eq
      exact ⟨eb.symm,ei.symm,ez ▸ hv⟩
    · rintro ⟨rfl,rfl,hz⟩
      exact mem_image.mpr ⟨z,hz,rfl⟩
  have detects (a : Key) (S : V n) (f : Tile k r) :
      clash (T a S) (tilePair f).1 (tilePair f).2 ↔ key f=a ∧ entry f∉S := by
    change clash (colourTest a.1 (roleColour a.2 (fun _ _ => 0) (0:Fin 1)) (Er S))
      (tilePair (f.1,f.2)).1 (tilePair (f.1,f.2)).2 ↔ _
    rw [tile_clash _ _ _ _ _ (fun i z he => Bool.noConfusion ((er_key S false i z).mp he).1),
      role_complete]
    have survives (i : Fin p) : surviving (Er S) true f.2 (preSlot i) := by
      intro h
      exact pre_tail_ne i (0:Fin 1) ((er_key S true _ _).mp h).2.1
    have ht : (∀ c : Fin 1, ∃ i : Fin 1, surviving (Er S) true f.2 (tailSlot i) ∧ (0 : Fin 1)=c) ↔
        entry f∉S := by
      constructor
      · intro h he
        obtain ⟨i,hi,_⟩ := h 0
        have ei : i=0 := Subsingleton.elim _ _
        subst i
        exact hi ((er_key _ _ _ _).mpr ⟨rfl,rfl,he⟩)
      · intro h c
        exact ⟨0,fun he => h ((er_key _ _ _ _).mp he).2.2,Subsingleton.elim _ _⟩
    have hs : (∀ i : Fin p, f.2 (preSlot i)=a.2 i ∧ surviving (Er S) true f.2 (preSlot i)) ↔
        f.2 ∘ preSlot=a.2 :=
      ⟨fun h => funext (fun i => (h i).1),fun h i => ⟨congrFun h i,survives i⟩⟩
    have hk : key f=a ↔ f.1=a.1 ∧ f.2 ∘ preSlot=a.2 :=
      ⟨fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩,fun e => Prod.ext e.1 e.2⟩
    rw [hs,ht,hk,and_assoc]
  have test_iff (F : Config) (a : Key) (S : V n) (hS : S.card ≤ s) :
      T a S ∈ GraphProfile s (tiles (bank F)) ↔ (F a).val ⊆ S := by
    rw [mem_tiles_profile]
    constructor
    · intro hh v hv
      by_contra hn
      let f : Tile k r := (a.1,combined a.2 (fun _ => v))
      have ek : key f=a := Prod.ext rfl (combined_key a.2 _)
      have en : entry f=v := combined_tail a.2 _ 0
      have hm : f ∈ bank F := mem_filter.mpr ⟨mem_univ _,by rw [ek,en]; exact hv⟩
      exact hh.2 f hm ((detects a S f).mpr ⟨ek,by rwa [en]⟩)
    · intro h
      refine ⟨by change (Er S).card ≤ s; rwa [er_card],?_⟩
      intro f hf he
      obtain ⟨he,hn⟩ := (detects a S f).mp he
      have hb := (mem_filter.mp hf).2
      change entry f ∈ (F (key f)).val at hb
      rw [he] at hb
      exact hn (h hb)
  have inj : Function.Injective (GraphProfile (q:=r+1) s ∘ (fun (F : Config) => tiles (bank F))) := by
    intro F G h
    change GraphProfile s (tiles (bank F)) = GraphProfile s (tiles (bank G)) at h
    funext a
    apply Subtype.ext
    apply subset_antisymm
    · apply (test_iff F a (G a).val (G a).property).mp
      exact h.symm ▸ (test_iff G a (G a).val (G a).property).mpr (Subset.rfl)
    · apply (test_iff G a (F a).val (F a).property).mp
      exact h ▸ (test_iff F a (F a).val (F a).property).mpr (Subset.rfl)
  have h := from_split_inj (fun F : Config => tiles (bank F)) (fun _ => tiles_split _) inj
  have e : r+p=2*r-1 := by dsimp [r]; omega
  have hK : Fintype.card Key = n^(2*r-1) := by
    simp only [Key,TileLine,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    change n^r*n^p=_
    rw [← pow_add,e]
  rwa [show Fintype.card Config = (Fintype.card {S : V n // S.card ≤ s})^(Fintype.card Key) from Fintype.card_fun,
    hK,finite_choice_count] at h

def toggleTwo {n : ℕ} (u v : Fin n) (i : Fin 2) (z : Fin n) : Fin 2 :=
  if z=(if i=0 then u else v) then 0 else 1

lemma two_colours {n : ℕ} (u v : Fin n) (f : Fin 2 → Fin n) :
    (∀ c, ∃ i, toggleTwo u v i (f i)=c) ↔
      (f 0=u ∧ f 1≠v) ∨ (f 0≠u ∧ f 1=v) := by
  by_cases h₀ : f 0=u <;> by_cases h₁ : f 1=v <;>
    simp [Fin.forall_fin_two,Fin.exists_fin_two,toggleTwo,h₀,h₁]

lemma permutation_bank (k p s : ℕ) :
    let r := p+2
    let n := k/(2*r)
    (Nat.factorial n)^(n^(2*r-2)) ≤ (smallProfiles k r s).card := by
  classical
  intro r n
  let Key := TileLine k r × (Fin p → Fin n)
  let Config := Key → Equiv.Perm (Fin n)
  let key (f : Tile k r) : Key := (f.1,f.2 ∘ preSlot)
  let val (f : Tile k r) (i : Fin 2) := f.2 (tailSlot (p:=p) i)
  let bank (F : Config) : Finset (Tile k r) := univ.filter (fun f => val f 1 = F (key f) (val f 0))
  let T (a : Key) (x y : Fin n) :=
    colourTest a.1 (roleColour a.2 (toggleTwo x y) (0:Fin 2)) ∅
  have detects (a : Key) (x y : Fin n) (f : Tile k r) :
      clash (T a x y) (tilePair f).1 (tilePair f).2 ↔ key f=a ∧
        ((val f 0=x ∧ val f 1≠y) ∨ (val f 0≠x ∧ val f 1=y)) := by
    change clash (colourTest a.1 (roleColour a.2 (toggleTwo x y) (0:Fin 2)) ∅)
      (tilePair (f.1,f.2)).1 (tilePair (f.1,f.2)).2 ↔ _
    rw [tile_clash _ _ _ _ _ (fun _ _ => Finset.notMem_empty _),role_complete]
    simp only [surviving,Finset.notMem_empty,not_false_eq_true,and_true,true_and]
    have hs : (∀ i : Fin p, f.2 (preSlot i)=a.2 i) ↔ f.2 ∘ preSlot=a.2 :=
      ⟨funext,congrFun⟩
    have hk : key f=a ↔ f.1=a.1 ∧ f.2 ∘ preSlot=a.2 :=
      ⟨fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩,fun e => Prod.ext e.1 e.2⟩
    rw [hs,two_colours x y (val f),hk,and_assoc]
  have fit (F : Config) (a : Key) (x : Fin n) : T a x (F a x) ∈ GraphProfile s (tiles (bank F)) := by
    rw [mem_tiles_profile]
    refine ⟨by change 0 ≤ s; exact Nat.zero_le _,?_⟩
    intro f hf he
    obtain ⟨he,he'⟩ := (detects _ _ _ _).mp he
    have hb := (mem_filter.mp hf).2
    change val f 1 = F (key f) (val f 0) at hb
    rw [he] at hb
    rcases he' with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact hy (hb.trans (congrArg (F a) hx))
    · exact hx ((F a).injective (hb.symm.trans hy))
  have inj : Function.Injective (GraphProfile (q:=r+1) s ∘ (fun (F : Config) => tiles (bank F))) := by
    intro F G h
    change GraphProfile s (tiles (bank F)) = GraphProfile s (tiles (bank G)) at h
    funext a
    apply Equiv.ext
    intro x
    by_contra hn
    let tail (i : Fin 2) := if i=0 then x else G a x
    let f : Tile k r := (a.1,combined a.2 tail)
    have ek : key f=a := Prod.ext rfl (combined_key a.2 _)
    have eL : val f 0=x := by change combined a.2 tail (tailSlot 0)=_; rw [combined_tail]; simp [tail]
    have eR : val f 1=G a x := by change combined a.2 tail (tailSlot 1)=_; rw [combined_tail]; simp [tail]
    have hf : f ∈ bank G := mem_filter.mpr ⟨mem_univ _,by rw [ek,eL,eR]⟩
    have ht : T a x (F a x) ∈ GraphProfile s (tiles (bank G)) := h ▸ fit F a x
    exact ((mem_tiles_profile _ _).mp ht).2 f hf ((detects _ _ _ _).mpr
      ⟨ek,Or.inl ⟨eL,by rw [eR]; exact fun e => hn e.symm⟩⟩)
  have h := from_split_inj (fun F : Config => tiles (bank F)) (fun _ => tiles_split _) inj
  have e : r+p=2*r-2 := by dsimp [r]; omega
  have hK : Fintype.card Key = n^(2*r-2) := by
    simp only [Key,TileLine,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    change n^r*n^p=_
    rw [← pow_add,e]
  rwa [show Fintype.card Config = (Fintype.card (Equiv.Perm (Fin n)))^(Fintype.card Key) from Fintype.card_fun,
    hK,Fintype.card_perm,Fintype.card_fin] at h

open Matrix Polynomial

noncomputable def enumQ {k r : ℕ} (U : QSet k r) : Fin r ↪o Fin k :=
  Set.powersetCard.ofFinEmbEquiv.symm ⟨U.val,U.property⟩

lemma enumQ_image {k r : ℕ} (U : QSet k r) :
    univ.image (fun i => enumQ U i) = U.val := by
  classical
  ext x
  simp only [mem_image,mem_univ,true_and]
  exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨U.val,U.property⟩ _

noncomputable def colourMat {k q r : ℕ} (t : Test k q) (enc : Fin r → Fin q) (v : Fin r → Fin k) :
    Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of (fun i j => coloured t (enc i) (v j))

lemma det_colour {k q r : ℕ} (t : Test k q) (enc : Fin r → Fin q) (he : Function.Injective enc)
    (v : Fin r → Fin k) :
    (colourMat t enc v).det ≠ 0 ↔ seen t (univ.image v) = univ.image enc := by
  classical
  let S := (univ : Finset (Fin r)).image v
  let C := (univ : Finset (Fin r)).image enc
  change (colourMat t enc v).det≠0 ↔ seen t S=C
  constructor
  · intro H
    have sub : C ⊆ seen t S := by
      intro c hc
      obtain ⟨i,_,rfl⟩ := mem_image.mp hc
      by_contra hn
      apply H
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      change coloured t (enc i) (v j)=0
      by_cases e : t.2 (v j)=enc i
      · by_cases hE : v j∈t.1
        · have h' : (weights t.1).eval ((v j).val : ℚ)=0 := by
            by_contra h
            exact (weight_nonzero _ _).mp h hE
          simp [coloured,e,h']
        · exact (hn (mem_image.mpr ⟨v j,mem_sdiff.mpr ⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩,hE⟩,e⟩)).elim
      · simp [coloured,e]
    have cC : C.card = r := by
      change ((univ : Finset (Fin r)).image enc).card = r
      rw [card_image_of_injective _ he]
      simp
    have cS : (seen t S).card ≤ r := calc
      _ ≤ (S\t.1).card := card_image_le
      _ ≤ S.card := card_le_card sdiff_subset
      _ ≤ r := by simpa only [card_univ,Fintype.card_fin] using
        (card_image_le (f:=v) (s:=(univ : Finset (Fin r))))
    exact (eq_of_subset_of_card_le sub (cS.trans_eq cC.symm)).symm
  · intro h
    have ex (i : Fin r) : ∃ j : Fin r, t.2 (v j)=enc i ∧ v j∉t.1 := by
      have hi : enc i∈seen t S := h.symm ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
      obtain ⟨x,hx,he⟩ := mem_image.mp hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
      exact ⟨j,he,(mem_sdiff.mp hx).2⟩
    choose row hrow hActive using ex
    have inj : Function.Injective row := fun i j e =>
      he ((hrow i).symm.trans ((congrArg (t.2 ∘ v) e).trans (hrow j)))
    let σ := Equiv.ofBijective row ⟨inj,Finite.injective_iff_surjective.mp inj⟩
    have eq : (colourMat t enc v).submatrix id σ =
      Matrix.diagonal (fun i => (weights t.1).eval ((v (row i)).val : ℚ)) := by
      ext i j
      change coloured t (enc i) (v (row j)) = _
      by_cases hij : i=j
      · subst j
        simp [coloured,hrow,Matrix.diagonal_apply]
      · have hh : enc j ≠ enc i := he.ne (fun e => hij e.symm)
        simp [coloured,hrow,Matrix.diagonal_apply,hh,hij]
    intro hz
    have hh := Matrix.det_permute' σ (colourMat t enc v)
    rw [eq,hz,mul_zero,Matrix.det_diagonal] at hh
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => (weight_nonzero _ _).mpr (hActive i))) hh

def replaceColour {r : ℕ} (i j : Fin r) : Fin (r+1) :=
  if j=i then 0 else j.succ

lemma succ_palette (r : ℕ) : univ.image (Fin.succ : Fin r → Fin (r+1)) = univ.erase 0 := by
  ext c
  induction c using Fin.cases with
  | zero => simp
  | succ i => exact iff_of_true (mem_image.mpr ⟨i,mem_univ _,rfl⟩) (by simp)

lemma replace_palette {r : ℕ} (i : Fin r) : univ.image (replaceColour i)=univ.erase i.succ := by
  classical
  ext c
  induction c using Fin.cases with
  | zero =>
    exact iff_of_true (mem_image.mpr ⟨i,mem_univ _,by simp [replaceColour]⟩)
      (mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm,mem_univ _⟩)
  | succ j =>
    simp only [mem_erase,mem_univ,and_true,Fin.succ_inj]
    constructor
    · intro h
      obtain ⟨a,_,ha⟩ := mem_image.mp h
      unfold replaceColour at ha
      split at ha
      · exact (Fin.succ_ne_zero j ha.symm).elim
      · rename_i hne
        obtain rfl := Fin.succ_injective _ ha
        exact fun e => hne (Fin.succ_injective _ e)
    · intro h
      exact mem_image.mpr ⟨j,mem_univ _,if_neg (fun e => h (congrArg Fin.succ e))⟩

lemma replace_inj {r : ℕ} (i : Fin r) : Function.Injective (replaceColour i) := by
  intro a b h
  by_cases ha : a=i <;> by_cases hb : b=i
  · exact ha.trans hb.symm
  · have hh : (0 : Fin (r+1))=b.succ := by simpa [replaceColour,ha,hb] using h
    exact (Fin.succ_ne_zero b hh.symm).elim
  · have hh : a.succ=(0 : Fin (r+1)) := by simpa [replaceColour,ha,hb] using h
    exact (Fin.succ_ne_zero a hh).elim
  · exact Fin.succ_injective _ (by simpa [replaceColour,ha,hb] using h)

noncomputable def baseMat {k r : ℕ} (t : Test k (r+1)) (v : Fin r → Fin k) :=
  colourMat t Fin.succ v

noncomputable def altMat {k r : ℕ} (t : Test k (r+1)) (v : Fin r → Fin k) (i : Fin r) :=
  colourMat t (replaceColour i) v

noncomputable def weightAt {k q : ℕ} (t : Test k q) (v : Fin k) : ℚ :=
  (weights t.1).eval (v.val : ℚ)

noncomputable def pivotMat {k r : ℕ} (t : Test k (r+1)) (v : Fin r → Fin k) (i : Fin r) :=
  (baseMat t v).updateRow i (fun j => weightAt t (v j))

lemma alt_update {k r : ℕ} (t : Test k (r+1)) (v : Fin r → Fin k) (i : Fin r) :
    altMat t v i = (baseMat t v).updateRow i (fun j => coloured t 0 (v j)) := by
  ext j z
  by_cases h : j=i
  · subst j
    simp [altMat,baseMat,colourMat,replaceColour,Matrix.updateRow_apply]
  · simp [altMat,baseMat,colourMat,replaceColour,Matrix.updateRow_apply,h]

lemma pivot_sum {k r : ℕ} (t : Test k (r+1)) (v : Fin r → Fin k) (i : Fin r) :
    (pivotMat t v i).det = (altMat t v i).det + (baseMat t v).det := by
  have h (j : Fin r) : coloured t 0 (v j) + ∑ c : Fin r, coloured t c.succ (v j) =
      weightAt t (v j) := by
    rw [← Fin.sum_univ_succ (fun c : Fin (r+1) => coloured t c (v j))]
    simp [coloured,weightAt,Finset.sum_ite_eq']
  have he : (fun j => weightAt t (v j)) =
      (fun j => coloured t 0 (v j)) + ∑ c : Fin r, (1:ℚ) • baseMat t v c := by
    funext j
    simp only [Pi.add_apply,one_smul]
    change _ = _ + (∑ c : Fin r, (fun z : Fin r => coloured t c.succ (v z))) j
    rw [Finset.sum_apply]
    exact (h j).symm
  unfold pivotMat
  rw [he,Matrix.det_updateRow_add,Matrix.det_updateRow_sum,one_smul,← alt_update]

noncomputable def pairVal {k r : ℕ} (t : Test k (r+1)) (U : PairCode k r) : ℚ :=
  ∑ i : Fin r, ((altMat t (enumQ U.1) i).det*(altMat t (enumQ U.2) i).det -
    (baseMat t (enumQ U.1)).det*(baseMat t (enumQ U.2)).det)

lemma base_nonzero {k r : ℕ} (t : Test k (r+1)) (U : QSet k r) :
    (baseMat t (enumQ U)).det≠0 ↔ palette t U.val 0 := by
  rw [baseMat,det_colour t _ (Fin.succ_injective _),enumQ_image,succ_palette]
  rfl

lemma alt_nonzero {k r : ℕ} (t : Test k (r+1)) (U : QSet k r) (i : Fin r) :
    (altMat t (enumQ U) i).det≠0 ↔ palette t U.val i.succ := by
  rw [altMat,det_colour t _ (replace_inj i),enumQ_image,replace_palette]
  rfl

lemma pairVal_nonzero {k r : ℕ} (hr : 0 < r) (t : Test k (r+1)) (U : PairCode k r) :
    pairVal t U ≠ 0 ↔ clash t U.1.val U.2.val := by
  classical
  let B := (baseMat t (enumQ U.1)).det*(baseMat t (enumQ U.2)).det
  let A (i : Fin r) := (altMat t (enumQ U.1) i).det*(altMat t (enumQ U.2) i).det
  have val : pairVal t U = (∑ i, A i) - (r:ℚ)*B := by
    unfold pairVal
    rw [Finset.sum_sub_distrib]
    simp [A,B,nsmul_eq_mul]
  have hB : B ≠ 0 ↔ palette t U.1.val 0 ∧ palette t U.2.val 0 := by
    simp [B,mul_ne_zero_iff,base_nonzero]
  have hA (i : Fin r) : A i ≠ 0 ↔ palette t U.1.val i.succ ∧ palette t U.2.val i.succ := by
    simp [A,mul_ne_zero_iff,alt_nonzero]
  constructor
  · intro h
    by_contra hn
    have b0 : B=0 := by by_contra e; exact hn ⟨0,hB.mp e⟩
    have a0 (i : Fin r) : A i=0 := by by_contra e; exact hn ⟨i.succ,(hA i).mp e⟩
    apply h
    simp [val,b0,a0]
  · rintro ⟨c,hL,hR⟩
    induction c using Fin.cases with
    | zero =>
      have b0 : B≠0 := hB.mpr ⟨hL,hR⟩
      have a0 (i : Fin r) : A i=0 := by
        by_contra e
        exact (Fin.succ_ne_zero i) (missing_unique ((hA i).mp e).1 hL)
      have hR : (r:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
      rw [val]
      simp [a0,mul_ne_zero hR b0]
    | succ j =>
      have b0 : B=0 := by
        by_contra e
        exact (Fin.succ_ne_zero j) (missing_unique hL (hB.mp e).1)
      have a0 (i : Fin r) (hi : i≠j) : A i=0 := by
        by_contra e
        exact hi (Fin.succ_injective _ (missing_unique ((hA i).mp e).1 hL))
      rw [val,b0,mul_zero,sub_zero,Finset.sum_eq_single j (fun i _ h => a0 i h) (by simp)]
      exact (hA j).mpr ⟨hL,hR⟩

noncomputable def cofactorAt {k d : ℕ} (t : Test k (d+2)) (j z : Fin (d+1)) (x : Fin d → Fin k) : ℚ :=
  (-1:ℚ)^(j.val+z.val) *
    (Matrix.of (fun a b : Fin d => coloured t (j.succAbove a).succ (x b))).det

lemma pivot_expand {k d : ℕ} (t : Test k (d+2)) (x : Fin (d+1) → Fin k) (j : Fin (d+1)) :
    (pivotMat t x j).det = ∑ z, weightAt t (x z) * cofactorAt t j z (x ∘ z.succAbove) := by
  rw [Matrix.det_succ_row _ j]
  apply Finset.sum_congr rfl
  intro z _
  have e : (pivotMat t x j).submatrix j.succAbove z.succAbove =
      Matrix.of (fun a b : Fin d => coloured t (j.succAbove a).succ (x (z.succAbove b))) := by
    ext a b
    have h : j.succAbove a ≠ j := Fin.succAbove_ne _ _
    simp [pivotMat,Matrix.submatrix_apply,Matrix.updateRow_apply,h,baseMat,colourMat]
  rw [e]
  simp [pivotMat,Matrix.updateRow_apply,cofactorAt]
  ring

noncomputable def coeffSide {k d : ℕ} (t : Test k (d+2)) (b : Fin 2)
    (z : Fin (d+1)) (x : Fin d → Fin k) (y : Fin (d+1) → Fin k) : ℚ :=
  if b=0 then ∑ j, cofactorAt t j z x * (altMat t y j).det
  else -(∑ j, (baseMat t y).det * cofactorAt t j z x)

lemma pair_expand {k d : ℕ} (t : Test k (d+2)) (U : PairCode k (d+1)) :
    let x : Fin (d+1) → Fin k := enumQ U.1
    let y : Fin (d+1) → Fin k := enumQ U.2
    pairVal t U =
      (∑ z, weightAt t (x z) * coeffSide t 0 z (x ∘ z.succAbove) y) +
      (∑ z, weightAt t (y z) * coeffSide t 1 z (y ∘ z.succAbove) x) := by
  intro x y
  have e (j : Fin (d+1)) :
      (altMat t x j).det*(altMat t y j).det-(baseMat t x).det*(baseMat t y).det =
        (pivotMat t x j).det*(altMat t y j).det-(baseMat t x).det*(pivotMat t y j).det := by
    rw [pivot_sum,pivot_sum]
    ring
  have L : (∑ j, (pivotMat t x j).det*(altMat t y j).det) =
      ∑ z, weightAt t (x z) * coeffSide t 0 z (x ∘ z.succAbove) y := by
    simp only [pivot_expand,coeffSide,ite_true,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have R : -(∑ j, (baseMat t x).det*(pivotMat t y j).det) =
      ∑ z, weightAt t (y z) * coeffSide t 1 z (y ∘ z.succAbove) x := by
    simp only [pivot_expand,coeffSide,show (1 : Fin 2)≠0 by decide,ite_false,Finset.mul_sum,mul_neg,← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (∑ j : Fin (d+1), ((altMat t x j).det*(altMat t y j).det -
    (baseMat t x).det*(baseMat t y).det)) = _
  simp_rw [e,Finset.sum_sub_distrib,sub_eq_add_neg,L,R]

abbrev Rest (k d : ℕ) := (Fin d → Fin k) × (Fin (d+1) → Fin k)
abbrev Feature (k d s : ℕ) := Fin 2 × Fin (d+1) × Fin (s+1) × Rest k d

noncomputable def removed {k d : ℕ} (U : PairCode k (d+1)) (b : Fin 2) (z : Fin (d+1)) : Fin k :=
  if b=0 then enumQ U.1 z else enumQ U.2 z

noncomputable def restOf {k d : ℕ} (U : PairCode k (d+1)) (b : Fin 2) (z : Fin (d+1)) : Rest k d :=
  if b=0 then (enumQ U.1 ∘ z.succAbove,enumQ U.2) else (enumQ U.2 ∘ z.succAbove,enumQ U.1)

noncomputable def signature {k d s : ℕ} (U : PairCode k (d+1)) (f : Feature k d s) : ℚ := by
  classical
  rcases f with ⟨b,z,e,x⟩
  exact if x=restOf U b z then ((removed U b z).val : ℚ)^e.val else 0

noncomputable def featureDual {k d s : ℕ} (t : Test k (d+2)) :
    (Feature k d s → ℚ) →ₗ[ℚ] ℚ where
  toFun V := ∑ b : Fin 2, ∑ z : Fin (d+1), ∑ e : Fin (s+1), ∑ x : Rest k d,
    V (b,z,e,x) * ((weights t.1).coeff e.val * coeffSide t b z x.1 x.2)
  map_add' V W := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a V := by simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

lemma weight_degree {k : ℕ} (E : V k) : (weights E).natDegree ≤ E.card := by
  unfold weights
  apply (Polynomial.natDegree_prod_le _ _).trans
  simp only [Polynomial.natDegree_X_sub_C,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact le_rfl

lemma weight_expand {k q s : ℕ} (t : Test k q) (ht : t.1.card ≤ s) (x : Fin k) :
    weightAt t x = ∑ e : Fin (s+1), ((x.val : ℚ)^e.val)* (weights t.1).coeff e.val := by
  unfold weightAt
  rw [Polynomial.eval_eq_sum_range' ((weight_degree t.1).trans_lt (Nat.lt_succ_of_le ht))]
  rw [← Fin.sum_univ_eq_sum_range (fun j => (weights t.1).coeff j * ((x.val : ℚ)^j)) (s+1)]
  exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)

lemma dual_signature {k d s : ℕ} (t : Test k (d+2)) (ht : t.1.card ≤ s) (U : PairCode k (d+1)) :
    featureDual (s:=s) t (signature U)=pairVal t U := by
  classical
  have row (b : Fin 2) (z : Fin (d+1)) :
      (∑ e : Fin (s+1), ∑ x : Rest k d, signature U (b,z,e,x) *
        ((weights t.1).coeff e.val * coeffSide t b z x.1 x.2)) =
      weightAt t (removed U b z) * coeffSide t b z (restOf U b z).1 (restOf U b z).2 := by
    simp only [signature,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp only [← mul_assoc,← Finset.sum_mul]
    rw [← weight_expand t ht]
  change (∑ b : Fin 2, ∑ z : Fin (d+1), ∑ e : Fin (s+1), ∑ x : Rest k d,
    signature U (b,z,e,x) * ((weights t.1).coeff e.val * coeffSide t b z x.1 x.2)) = pairVal t U
  simp_rw [row]
  rw [Fin.sum_univ_two]
  simp only [removed,restOf,ite_true,show (1:Fin 2)≠0 by decide,ite_false]
  exact (pair_expand t U).symm

lemma feature_card (k d s : ℕ) :
    Fintype.card (Feature k d s) = (s+1)*(2*(d+1))*k^(2*(d+1)-1) := by
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [show 2*(d+1)-1=d+(d+1) by omega,pow_add]
  ring

lemma pair_witness_rank {k d s : ℕ} (B : Finset (PairCode k (d+1)))
    (witness : ∀ U ∈ B, ∃ t : Test k (d+2), t.1.card ≤ s ∧ clash t U.1.val U.2.val ∧
      ∀ W ∈ B, W≠U → ¬clash t W.1.val W.2.val) :
    B.card ≤ (s+1)*(2*(d+1))*k^(2*(d+1)-1) := by
  classical
  have hex (U : ↥B) := witness U.val U.property
  choose t hs hP hW using hex
  let v (U : ↥B) : Feature k d s → ℚ := (pairVal (t U) U.val)⁻¹ • signature U.val
  let L (U : ↥B) := featureDual (s:=s) (t U)
  have e (U W : ↥B) :
      L U (v W) = (pairVal (t W) W.val)⁻¹ * pairVal (t U) W.val := by
    simp [L,v,smul_eq_mul,dual_signature _ (hs U)]
  have z (U : ↥B) : pairVal (t U) U.val ≠ 0 :=
    (pairVal_nonzero (by omega) _ _).mpr (hP U)
  have li : LinearIndependent ℚ v := by
    apply LinearIndependent.of_pairwise_dual_eq_zero_one v L
    · intro U W hn
      have h0 : pairVal (t U) W.val = 0 := by
        by_contra he
        exact hW U W.val W.property (fun h => hn (Subtype.ext h.symm))
          ((pairVal_nonzero (by omega) _ _).mp he)
      rw [e,h0,mul_zero]
    · intro U
      rw [e,inv_mul_cancel₀ (z U)]
  simpa only [Fintype.card_coe,Module.finrank_fintype_fun_eq_card,feature_card] using li.fintype_card_le_finrank

def atomCount (k r : ℕ) := k.choose (r+1)+(k.choose r)^2

lemma card_atom (k r : ℕ) : Fintype.card (Atom k r) = atomCount k r := by
  simp [atomCount,Fintype.card_sum,Fintype.card_prod,qsets_card,pow_two]

def limitSize (k r s : ℕ) :=
  min (atomCount k r) ((s+1)*((r+1)*k^r+(2*r)*k^(2*r-1)))

lemma choose_drop (k q d : ℕ) : k.choose (q+1) ≤ (k-d).choose (q+1)+d*k^q := by
  induction d with
  | zero => simp
  | succ d ih =>
    have m : (d+1)*k^q = d*k^q+k^q := by rw [Nat.add_mul,Nat.one_mul]
    rw [m]
    cases h : k-d with
    | zero =>
      have h' : k-(d+1)=0 := by omega
      rw [h] at ih
      rw [h']
      exact ih.trans (by omega)
    | succ z =>
      have h' : k-(d+1)=z := by omega
      have hl : z ≤ k := by omega
      have hz := (Nat.choose_le_pow z q).trans (Nat.pow_le_pow_left hl _)
      rw [h,Nat.choose_succ_succ'] at ih
      rw [h']
      omega

def leftAtoms {k r : ℕ} (A : Finset (Atom k r)) : Finset (QSet k (r+1)) :=
  univ.filter (fun U => Sum.inl U ∈ A)

def rightAtoms {k r : ℕ} (A : Finset (Atom k r)) : Finset (PairCode k r) :=
  univ.filter (fun U => Sum.inr U ∈ A)

lemma left_atom_mem {k r : ℕ} {A : Finset (Atom k r)} {U : QSet k (r+1)} :
    U ∈ leftAtoms A ↔ Sum.inl U ∈ A := by simp [leftAtoms]

lemma right_atom_mem {k r : ℕ} {A : Finset (Atom k r)} {U : PairCode k r} :
    U ∈ rightAtoms A ↔ Sum.inr U ∈ A := by simp [rightAtoms]

lemma atom_partition {k r : ℕ} (A : Finset (Atom k r)) :
    A.card = (leftAtoms A).card+(rightAtoms A).card := by
  classical
  let L : Finset (Atom k r) := (leftAtoms A).map Function.Embedding.inl
  let R : Finset (Atom k r) := (rightAtoms A).map Function.Embedding.inr
  have d : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hL hR
    obtain ⟨U,_,rfl⟩ := mem_map.mp hL
    obtain ⟨V,_,e⟩ := mem_map.mp hR
    change Sum.inr V=Sum.inl U at e
    cases e
  have eq : L∪R=A := by
    apply subset_antisymm
    · apply union_subset
      · intro x hx
        obtain ⟨U,hU,rfl⟩ := mem_map.mp hx
        exact left_atom_mem.mp hU
      · intro x hx
        obtain ⟨U,hU,rfl⟩ := mem_map.mp hx
        exact right_atom_mem.mp hU
    · intro x hx
      cases x with
      | inl U => exact mem_union_left R (mem_map.mpr ⟨U,left_atom_mem.mpr hx,rfl⟩)
      | inr U => exact mem_union_right L (mem_map.mpr ⟨U,right_atom_mem.mpr hx,rfl⟩)
  rw [show A.card=(L∪R).card from congrArg Finset.card eq.symm,card_union_of_disjoint d]
  simp [L,R]

lemma atom_witness_rank {k d s : ℕ} (A : Finset (Atom k (d+1)))
    (witness : ∀ U ∈ A, ∃ t : Test k (d+2), t.1.card ≤ s ∧ atomClash t U ∧
      ∀ W ∈ A, W ≠ U → ¬atomClash t W) :
    A.card ≤ limitSize k (d+1) s := by
  classical
  let r := d+1
  have hL : (leftAtoms A).card ≤ k.choose (r+1)-(k-(s+1)).choose (r+1) := by
    apply witness_rank (by omega)
    intro U hu
    obtain ⟨t,ht,he,hP⟩ := witness (.inl U) (left_atom_mem.mp hu)
    exact ⟨t,ht,he,fun W hw h => hP (.inl W) (left_atom_mem.mp hw) (fun e => h (Sum.inl.inj e))⟩
  have hR : (rightAtoms A).card ≤ (s+1)*(2*r)*k^(2*r-1) := by
    apply pair_witness_rank
    intro U hu
    obtain ⟨t,ht,he,hP⟩ := witness (.inr U) (right_atom_mem.mp hu)
    exact ⟨t,ht,he,fun W hw h => hP (.inr W) (right_atom_mem.mp hw) (fun e => h (Sum.inr.inj e))⟩
  unfold limitSize
  apply Nat.le_min.mpr
  refine ⟨by rw [← card_atom]; exact card_le_univ _,?_⟩
  have hD := choose_drop k r (s+1)
  have hL' : (leftAtoms A).card ≤ (s+1)*k^r := by omega
  have hm : k^r ≤ (r+1)*k^r := by
    simpa only [one_mul] using Nat.mul_le_mul_right (k^r) (show 1 ≤ r+1 by omega)
  calc
    A.card = (leftAtoms A).card+(rightAtoms A).card := atom_partition A
    _ ≤ (s+1)*((r+1)*k^r)+(s+1)*(2*r)*k^(2*r-1) :=
      Nat.add_le_add (hL'.trans (Nat.mul_le_mul_left _ hm)) hR
    _ = _ := by ring

lemma profile_upper (k d s : ℕ) :
    (allProfiles k (d+1) s).card ≤
      ∑ j ∈ range (limitSize k (d+1) s + 1), (atomCount k (d+1)).choose j := by
  classical
  let R := limitSize k (d+1) s
  have hSub : allProfiles k (d+1) s ⊆ (limited (α:=Atom k (d+1)) R).image (AtomProfile s) := by
    intro Z hZ
    obtain ⟨G,_,rfl⟩ := mem_image.mp hZ
    obtain ⟨A,he,hW⟩ := atom_private_tests (s:=s) (r:=d+1) (Core G)
    exact mem_image.mpr ⟨A,by simp [limited,R,atom_witness_rank A hW],he.trans (core_complete G).symm⟩
  have h := (card_le_card hSub).trans card_image_le
  have hr : R ≤ Fintype.card (Atom k (d+1)) := by rw [card_atom]; exact min_le_left _ _
  rw [limited_count R hr,card_atom] at h
  exact h

theorem solve (k p s : ℕ) :
    let r := p+2
    let n := k/(2*r)
    let S := (smallProfiles k r s).card
    let T := (allProfiles k r s).card
    max ((Nat.factorial n)^(n^(2*r-2))) ((∑ j ∈ range (min s n+1), Nat.choose n j)^(n^(2*r-1))) ≤ S ∧
      S ≤ T ∧ T ≤ ∑ j ∈ range (limitSize k r s+1), (atomCount k r).choose j := by
  exact ⟨max_le (permutation_bank k p s) (erased_bank k (p+1) s),
    profiles_mono k (p+2) s,profile_upper k (p+1) s⟩

end PEqualNP.Outside.L_lib_25604_aux

theorem PEqualNP.Outside.L_lib_25604 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k q s : Nat), 3 ≤ q →
let T := Finset (Fin k)
  let profile := fun (G : Finset (T × T)) =>
  (Finset.univ : Finset (T × (Fin k → Fin q))).filter (fun test =>
    test.1.card ≤ s ∧ ∀ p ∈ G, ∃ x y : Fin q, x ≠ y ∧
      x ∉ (p.1 \ test.1).image test.2 ∧ y ∉ (p.2 \ test.1).image test.2)
  let all : Finset (Finset (T × T)) := Finset.univ
  let split := all.filter (fun G => ∃ side : T, ∀ p ∈ G,
  p.1 ⊆ side ∧ Disjoint p.2 side ∧ p.1.card = q-1 ∧ p.2.card = q-1)
  let small := (split.image profile).card
  let total := (all.image profile).card
  let a := 2*q-2
  let n := k/a
  let choices := ∑ j ∈ Finset.range (min s n + 1), Nat.choose n j
  let B := Nat.choose k q + (Nat.choose k (q-1))^2
  let R := min B ((s+1) * (q*k^(q-1) + a*k^(a-1)))
  max ((Nat.factorial n)^(n^(a-2))) (choices^(n^(a-1))) ≤ small ∧
  small ≤ total ∧ total ≤ ∑ j ∈ Finset.range (R+1), Nat.choose B j := by
  intro k q s hq
  obtain ⟨d,rfl⟩ : ∃ d : Nat, q=d+3 := ⟨q-3,by omega⟩
  intro T profile all split small total a n choices B R
  let r := d+2
  open PEqualNP.Outside.L_lib_25604_aux in
  have hp (G : EdgeSet k) : profile G = GraphProfile (q:=r+1) s G := by
    ext t
    rw [mem_graphProfile]
    simp only [profile,Finset.mem_filter,Finset.mem_univ,true_and]
    have he (U : T) :
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
         (U \ t.1).image t.2) = seen t U := by
      ext c
      simp only [seen,Finset.mem_image]
      apply exists_congr
      intro x
      refine and_congr ?_ Iff.rfl
      exact (@Finset.mem_sdiff (Fin k) (fun a b => Classical.propDecidable (a=b)) _ _ _).trans
        Finset.mem_sdiff.symm
    simp only [he,PEqualNP.Outside.L_lib_25604_aux.pass] <;> rfl
  open PEqualNP.Outside.L_lib_25604_aux in
  have hs : split = (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      (Finset.univ : Finset (EdgeSet k)).filter (Split r)) := by
    ext G
    simp only [split,all,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  open PEqualNP.Outside.L_lib_25604_aux in
  have hsmall : small = (smallProfiles k r s).card := by
    unfold small smallProfiles
    apply congrArg Finset.card
    rw [funext hp,hs]
    ext x
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and] <;> rfl
  open PEqualNP.Outside.L_lib_25604_aux in
  have htotal : total = (allProfiles k r s).card := by
    unfold total allProfiles
    apply congrArg Finset.card
    rw [funext hp]
    ext x
    simp only [Finset.mem_image]
    rfl
  have ha : a=2*r := by dsimp [a,r]; omega
  have hn : n=k/(2*r) := by unfold n; rw [ha]
  have hB : B=PEqualNP.Outside.L_lib_25604_aux.atomCount k r := rfl
  have hR : R=PEqualNP.Outside.L_lib_25604_aux.limitSize k r s := by
    unfold R PEqualNP.Outside.L_lib_25604_aux.limitSize
    rw [hB,ha]
    rfl
  simp only [hsmall,htotal,choices,hn,ha,hB,hR]
  exact PEqualNP.Outside.L_lib_25604_aux.solve k d s
