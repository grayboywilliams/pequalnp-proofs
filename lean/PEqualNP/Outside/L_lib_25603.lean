import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25603_aux

abbrev V (k : ℕ) := Finset (Fin k)
abbrev QSet (k q : ℕ) := {S : V k // S.card = q}
abbrev Test (k q : ℕ) := V k × (Fin k → Fin q)

def Rainbow {k q : ℕ} (t : Test k q) (U : V k) : Prop :=
  (U \ t.1).image t.2 = Finset.univ

noncomputable def Behavior {k q : ℕ} (s : ℕ) (G : Finset (V k)) : Finset (Test k q) :=
  by classical exact Finset.univ.filter (fun t => t.1.card ≤ s ∧ ∀ U ∈ G, ¬ Rainbow t U)

noncomputable def Profile {k q : ℕ} (s : ℕ) (A : Finset (QSet k q)) : Finset (Test k q) :=
  Behavior s (A.image Subtype.val)

theorem mem_profile {k q s : ℕ} {A : Finset (QSet k q)} {t : Test k q} :
    t ∈ Profile s A ↔ t.1.card ≤ s ∧ ∀ U ∈ A, ¬ Rainbow t U.val := by
  classical
  simp only [Profile,Behavior,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨hs,h⟩
    exact ⟨hs,fun U hu => h U.val ⟨U,hu,rfl⟩⟩
  · rintro ⟨hs,h⟩
    exact ⟨hs,fun U ⟨W,hW,e⟩ => e ▸ h W hW⟩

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

theorem uniformize {k q s : ℕ} (G : Finset (V k)) : ∃ A : Finset (QSet k q), Behavior s G = Profile s A := by
  classical
  let A : Finset (QSet k q) := Finset.univ.filter (fun S => ∃ U ∈ G, S.val ⊆ U)
  refine ⟨A,?_⟩
  ext t
  rw [mem_profile]
  simp only [Behavior,Finset.mem_filter,Finset.mem_univ,true_and,A]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro h S ⟨U,hu,hS⟩ hs
    exact h U hu ((rainbow_q t U).mpr ⟨S,hS,hs⟩)
  · intro h U hu hr
    obtain ⟨S,hS,hs⟩ := (rainbow_q t U).mp hr
    exact h S ⟨U,hu,hS⟩ hs

theorem full_image {k q s : ℕ} :
    (Finset.univ : Finset (Finset (V k))).image (Behavior (q:=q) s) =
      (Finset.univ : Finset (Finset (QSet k q))).image (Profile s) := by
  classical
  ext x
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨G,rfl⟩
    obtain ⟨A,hA⟩ := uniformize (s:=s) G
    exact ⟨A,hA.symm⟩
  · rintro ⟨A,rfl⟩
    exact ⟨A.image Subtype.val,rfl⟩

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
    have hd (a b : ℕ) (hb : b<k/q) : (a*(k/q)+b)/(k/q)=a := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt hb,zero_add]
    have hr (a b : ℕ) (hb : b<k/q) : (a*(k/q)+b)%(k/q)=b := by
      simp [Nat.add_mod,Nat.mod_eq_of_lt hb]
    exact Prod.ext (Fin.ext (by simpa [hd _ _ p.2.isLt,hd _ _ r.2.isLt] using congrArg (·/(k/q)) h₀))
      (Fin.ext (by simpa [hr _ _ p.2.isLt,hr _ _ r.2.isLt] using congrArg (·%(k/q)) h₀))

private def tile {k q : ℕ} (f : Fin q → Fin (k/q)) : QSet k q :=
  let g := fun j => grid (k:=k) (q:=q) (j,f j)
  ⟨Finset.univ.image g,by
    have hi : Function.Injective g := fun i j h => congrArg Prod.fst (grid.injective h)
    rw [Finset.card_image_of_injective _ hi]
    simp⟩

private theorem tile_mem {k q : ℕ} (f : Fin q → Fin (k/q)) (j : Fin q) (i : Fin (k/q)) :
    grid (j,i) ∈ (tile f).val ↔ f j=i := by
  simp only [tile,Finset.mem_image,Finset.mem_univ,true_and,Function.Embedding.apply_eq_iff_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨i,rfl,h⟩
    exact h
  · intro h
    exact ⟨j,rfl,h⟩

private theorem tile_inj {k q : ℕ} : Function.Injective (tile (k:=k) (q:=q)) := by
  intro f g h
  funext j
  have he : grid (j,f j) ∈ (tile f).val := (tile_mem f j (f j)).mpr rfl
  rw [h] at he
  exact ((tile_mem g j (f j)).mp he).symm

private theorem lower_from_inj {k q s : ℕ} {A : Type} [Fintype A]
    (build : A → Finset (QSet k q)) (h : Function.Injective (Profile s ∘ build)) :
    Fintype.card A ≤ ((Finset.univ : Finset (Finset (QSet k q))).image (Profile s)).card := by
  classical
  let f (a : A) : ↥((Finset.univ : Finset (Finset (QSet k q))).image (Profile s)) :=
    ⟨Profile s (build a),Finset.mem_image.mpr ⟨build a,Finset.mem_univ _,rfl⟩⟩
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f (fun a b e => h (congrArg Subtype.val e))

private theorem protected_tile {k q : ℕ} (f : Fin q → Fin (k/q)) (x : Fin k) :
    x ∈ (tile f).val ↔ ∃ i : Fin q, grid (i,f i)=x := by
  simp [tile]

private theorem tile_unique {k q : ℕ} (f : Fin q → Fin (k/q)) (a : Fin q) (b : Fin (k/q)) :
    grid (a,b) ∈ (tile f).val → f a=b := (tile_mem f a b).mp

private theorem injective_profile_from_test {k q s : ℕ} {A : Type} (G : A → Finset (QSet k q))
    (tests : ∀ a b : A, a ≠ b → ∃ t : Test k q, (t ∈ Profile s (G a) ↔ t ∉ Profile s (G b))) :
    Function.Injective (Profile s ∘ G) := by
  intro a b h
  by_contra hn
  obtain ⟨t,ht⟩ := tests a b hn
  change Profile s (G a) = Profile s (G b) at h
  rw [h] at ht
  tauto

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

private theorem erase_bank_lower (k q₀ s : ℕ) :
    (∑ j ∈ Finset.range (min s (k/(q₀+1))+1), Nat.choose (k/(q₀+1)) j)^((k/(q₀+1))^q₀) ≤
      ((Finset.univ : Finset (Finset (QSet k (q₀+1)))).image (Profile s)).card := by
  classical
  let q := q₀+1
  let m := k/q
  let A := {S : V m // S.card ≤ s}
  let Config := (Fin q₀ → Fin m) → A
  let endP : Fin q := Fin.last q₀
  let E (F : Config) : Finset (QSet k q) :=
    (Finset.univ.filter (fun f : Fin q → Fin m => f endP ∈ (F (f ∘ Fin.castSucc)).val)).image tile
  let erase (S : V m) : V k := S.image (fun i => grid (q:=q) (endP,i))
  let colours (a : Fin q₀ → Fin m) (x : Fin k) : Fin q :=
    if H : ∃ i : Fin q₀, grid (Fin.castSucc i,a i) = x then (Classical.choose H).castSucc else endP
  have at_prefix (a : Fin q₀ → Fin m) (i : Fin q₀) (j : Fin q) (b : Fin m) :
      colours a (grid (j,b)) = i.castSucc ↔ j = i.castSucc ∧ b=a i := by
    unfold colours
    split
    next H =>
      have h := (grid (k:=k) (q:=q)).injective (Classical.choose_spec H)
      have hp := congrArg Prod.fst h
      have hs := congrArg Prod.snd h
      exact ⟨fun he => ⟨hp.symm.trans he,by rw [← Fin.castSucc_injective _ he]; exact hs.symm⟩,
        fun he => hp.trans he.1⟩
    next H =>
      constructor
      · intro hh
        exact (Fin.castSucc_ne_last i hh.symm).elim
      · rintro ⟨rfl,rfl⟩
        exact (H ⟨i,rfl⟩).elim
  have at_end (a : Fin q₀ → Fin m) (b : Fin m) : colours a (grid (endP,b)) = endP := by
    unfold colours
    split
    · rename_i h
      obtain ⟨i,hi⟩ := h
      exact (Fin.castSucc_ne_last i (congrArg Prod.fst (grid.injective hi))).elim
    · rfl
  have ca (a : Fin q₀ → Fin m) (S : V m) (j : Fin q) (b : Fin m) :
      grid (j,b) ∈ erase S ↔ j=endP ∧ b ∈ S := by
    simp only [erase,Finset.mem_image,Function.Embedding.apply_eq_iff_eq,Prod.mk.injEq]
    constructor
    · rintro ⟨i,hi,h,hes⟩
      exact ⟨h.symm,hes ▸ hi⟩
    · rintro ⟨rfl,h⟩
      exact ⟨b,h,rfl,rfl⟩
  let T (a : Fin q₀ → Fin m) (S : V m) : Test k q := (erase S,colours a)
  have cardErase (S : V m) : (erase S).card = S.card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (grid.injective h))
  have rainbow (a : Fin q₀ → Fin m) (S : V m) (f : Fin q → Fin m) :
      Rainbow (T a S) (tile f).val ↔ (f ∘ Fin.castSucc)=a ∧ f endP ∉ S := by
    constructor
    · intro h
      have witness (j : Fin q) : ∃ i : Fin q,
          grid (i,f i) ∉ erase S ∧ colours a (grid (i,f i)) = j := by
        obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_univ j)
        obtain ⟨i,hi⟩ := (protected_tile f x).mp (Finset.mem_sdiff.mp hx).1
        exact ⟨i,hi.symm ▸ (Finset.mem_sdiff.mp hx).2,hi.symm ▸ he⟩
      have ha : (f ∘ Fin.castSucc) = a := by
        funext i
        obtain ⟨j,_,hj⟩ := witness i.castSucc
        obtain ⟨rfl,he⟩ := (at_prefix a i j (f j)).mp hj
        exact he
      obtain ⟨j,hn,hj⟩ := witness endP
      have he : j=endP := by
        induction j using Fin.lastCases with
        | last => rfl
        | cast i =>
          have hf := congrFun ha i
          have h' := (at_prefix a i i.castSucc (f i.castSucc)).mpr ⟨rfl,hf⟩
          exact (Fin.castSucc_ne_last i (h'.symm.trans hj)).elim
      refine ⟨ha,fun hm => hn ((ca a S j (f j)).mpr ⟨he,he.symm ▸ hm⟩)⟩
    · rintro ⟨hA,hR⟩
      apply Finset.eq_univ_of_forall
      intro j
      refine Finset.mem_image.mpr ⟨grid (j,f j),Finset.mem_sdiff.mpr ⟨(tile_mem _ _ _).mpr rfl,?_⟩,?_⟩
      · intro hj
        obtain ⟨hj,hm⟩ := (ca a S _ _).mp hj
        exact hR (hj ▸ hm)
      · induction j using Fin.lastCases with
        | last => exact at_end a _
        | cast i => exact (at_prefix a i i.castSucc _).mpr ⟨rfl,congrFun hA i⟩
  have test_iff (F : Config) (a : Fin q₀ → Fin m) (S : V m) (hS : S.card ≤ s) :
      T a S ∈ Profile s (E F) ↔ (F a).val ⊆ S := by
    rw [mem_profile]
    constructor
    · intro ht b hb
      by_contra hn
      let f : Fin q → Fin m := Fin.snoc a b
      have he : f ∘ Fin.castSucc = a := by funext i; simp [f]
      have he' : f endP = b := by simp [f,endP]
      have hh : tile f ∈ E F := Finset.mem_image.mpr ⟨f,by simp [he,he',hb],rfl⟩
      exact ht.2 _ hh ((rainbow _ _ _).mpr ⟨he,by rwa [he']⟩)
    · intro ht
      refine ⟨by simpa [T,cardErase] using hS,?_⟩
      intro U hU hr
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨hL,hR⟩ := (rainbow _ _ _).mp hr
      have hb := (Finset.mem_filter.mp hf).2
      rw [hL] at hb
      exact hR (ht hb)
  have inj : Function.Injective (Profile s ∘ E) := by
    intro F G h
    change Profile s (E F) = Profile s (E G) at h
    funext a
    apply Subtype.ext
    apply Finset.Subset.antisymm
    · apply (test_iff F a (G a).val (G a).property).mp
      exact h.symm ▸ (test_iff G a (G a).val (G a).property).mpr Finset.Subset.rfl
    · apply (test_iff G a (F a).val (F a).property).mp
      exact h ▸ (test_iff F a (F a).val (F a).property).mpr Finset.Subset.rfl
  have h := lower_from_inj E inj
  simpa [Config,A,Fintype.card_fun,Fintype.card_fin,finite_choice_count,m,q] using h

private theorem matching_bank_lower (k q₀ s : ℕ) :
    (Nat.factorial (k/(q₀+2)))^((k/(q₀+2))^q₀) ≤
      ((Finset.univ : Finset (Finset (QSet k (q₀+2)))).image (Profile s)).card := by
  classical
  let q := q₀+2
  let m := k/q
  let Config := (Fin q₀ → Fin m) → Equiv.Perm (Fin m)
  let L : Fin q := (Fin.last q₀).castSucc
  let R : Fin q := Fin.last (q₀+1)
  let pre (i : Fin q₀) := i.castSucc.castSucc
  have hL : L ≠ R := Fin.castSucc_ne_last _
  have hPL (i : Fin q₀) : pre i ≠ L := fun h => (Fin.castSucc_ne_last i) (Fin.castSucc_injective _ h)
  have hPR (i : Fin q₀) : pre i ≠ R := Fin.castSucc_ne_last _
  have casesQ (j : Fin q) : (∃ i, pre i=j) ∨ j=L ∨ j=R := by
    induction j using Fin.lastCases with
    | last => exact Or.inr (Or.inr rfl)
    | cast i =>
      induction i using Fin.lastCases with
      | last => exact Or.inr (Or.inl rfl)
      | cast i => exact Or.inl ⟨i,rfl⟩
  let G (F : Config) : Finset (QSet k q) :=
    (Finset.univ.filter (fun f : Fin q → Fin m => f R = F (f ∘ pre) (f L))).image tile
  let colours (a : Fin q₀ → Fin m) (x y : Fin m) (v : Fin k) : Fin q :=
    if h : ∃ i : Fin q₀, grid (pre i,a i)=v then pre (Classical.choose h)
    else if v=grid (L,x) ∨ v=grid (R,y) then L else R
  have pref_colour (a : Fin q₀ → Fin m) (x y : Fin m) (j : Fin q) (z : Fin m) (i : Fin q₀) :
      colours a x y (grid (j,z)) = pre i ↔ j=pre i ∧ z=a i := by
    unfold colours
    split
    next h =>
      have he := grid.injective (Classical.choose_spec h)
      have hp := congrArg Prod.fst he
      have hz := congrArg Prod.snd he
      constructor
      · intro hc
        have he' := Fin.castSucc_injective _ (Fin.castSucc_injective _ hc)
        exact ⟨hp.symm.trans hc,he' ▸ hz.symm⟩
      · rintro ⟨h,_⟩
        exact hp.trans h
    next h =>
      constructor
      · intro hh
        split at hh
        · exact (hPL i hh.symm).elim
        · exact (hPR i hh.symm).elim
      · rintro ⟨rfl,rfl⟩
        exact (h ⟨i,rfl⟩).elim
  have last_colour (a : Fin q₀ → Fin m) (x y z : Fin m) :
      colours a x y (grid (L,z)) = (if z=x then L else R) ∧
      colours a x y (grid (R,z)) = (if z=y then L else R) := by
    have h₁ : ¬ ∃ i : Fin q₀, grid (pre i,a i)=grid (L,z) := by
      rintro ⟨i,h⟩
      exact hPL i (congrArg Prod.fst (grid.injective h))
    have h₂ : ¬ ∃ i : Fin q₀, grid (pre i,a i)=grid (R,z) := by
      rintro ⟨i,h⟩
      exact hPR i (congrArg Prod.fst (grid.injective h))
    simp only [colours,dite_eq_right h₁,dite_eq_right h₂]
    simp [hL,hL.symm,Function.Embedding.apply_eq_iff_eq,Prod.mk.injEq]
  let T (a : Fin q₀ → Fin m) (x y : Fin m) : Test k q := (∅,colours a x y)
  have rainbow (a : Fin q₀ → Fin m) (x y : Fin m) (f : Fin q → Fin m) :
      Rainbow (T a x y) (tile f).val ↔
        f ∘ pre = a ∧ ((f L=x ∧ f R≠y) ∨ (f L≠x ∧ f R=y)) := by
    let col := colours a x y
    change ((tile f).val \ ∅).image col = Finset.univ ↔ _
    rw [Finset.sdiff_empty]
    constructor
    · intro h
      have get (j : Fin q) : ∃ i, col (grid (i,f i))=j := by
        obtain ⟨v,hv,he⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_univ j)
        obtain ⟨i,hi⟩ := (protected_tile f v).mp hv
        exact ⟨i,hi.symm ▸ he⟩
      have ha : f ∘ pre = a := by
        funext i
        obtain ⟨j,hj⟩ := get (pre i)
        obtain ⟨rfl,he⟩ := (pref_colour a x y j (f j) i).mp hj
        exact he
      have hp (j : Fin q) (hj : j=L ∨ j=R) : ∃ i, (i=L ∨ i=R) ∧ col (grid (i,f i))=j := by
        obtain ⟨i,hi⟩ := get j
        rcases casesQ i with ⟨z,rfl⟩ | ho
        · have el := (pref_colour a x y (pre z) (f (pre z)) z).mpr ⟨rfl,congrFun ha z⟩
          exact (hj.elim (fun e => hPL z (el.symm.trans (hi.trans e)))
            (fun e => hPR z (el.symm.trans (hi.trans e)))).elim
        · exact ⟨i,ho,hi⟩
      obtain ⟨i,hi,he⟩ := hp L (Or.inl rfl)
      obtain ⟨j,hj,he'⟩ := hp R (Or.inr rfl)
      have hl := (last_colour a x y (f L)).1
      have hr := (last_colour a x y (f R)).2
      refine ⟨ha,?_⟩
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact (hL (he.symm.trans he')).elim
      · left
        change col (grid (L,f L)) = L at he
        change col (grid (R,f R)) = R at he'
        rw [show col (grid (L,f L)) = _ from hl] at he
        rw [show col (grid (R,f R)) = _ from hr] at he'
        refine ⟨?_,?_⟩
        · by_contra hn
          rw [ite_eq_right hn] at he
          exact hL he.symm
        · intro h'
          rw [ite_eq_left h'] at he'
          exact hL he'
      · right
        change col (grid (R,f R)) = L at he
        change col (grid (L,f L)) = R at he'
        rw [show col (grid (R,f R)) = _ from hr] at he
        rw [show col (grid (L,f L)) = _ from hl] at he'
        refine ⟨?_,?_⟩
        · intro h'
          rw [ite_eq_left h'] at he'
          exact hL he'
        · by_contra hn
          rw [ite_eq_right hn] at he
          exact hL he.symm
      · exact (hL (he.symm.trans he')).elim
    · rintro ⟨ha,ho⟩
      have hl := (last_colour a x y (f L)).1
      have hr := (last_colour a x y (f R)).2
      have show_colour (p : Fin q) : ∃ i, col (grid (i,f i))=p := by
        rcases casesQ p with ⟨i,rfl⟩ | rfl | rfl
        · exact ⟨pre i,(pref_colour a x y _ _ i).mpr ⟨rfl,congrFun ha i⟩⟩
        · rcases ho with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
          · exact ⟨L,by simpa [h₁] using hl⟩
          · exact ⟨R,by simpa [h₂] using hr⟩
        · rcases ho with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
          · exact ⟨R,by simpa [h₂] using hr⟩
          · exact ⟨L,by simpa [h₁] using hl⟩
      apply Finset.eq_univ_of_forall
      intro p
      obtain ⟨i,hi⟩ := show_colour p
      exact Finset.mem_image.mpr ⟨_,(tile_mem f i _).mpr rfl,hi⟩
  have fit (F : Config) (a : Fin q₀ → Fin m) (i : Fin m) : T a i (F a i) ∈ Profile s (G F) := by
    apply mem_profile.mpr
    refine ⟨Nat.zero_le _,?_⟩
    intro U hU hR
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨ha,he⟩ := (rainbow _ _ _ _).mp hR
    have hE := (Finset.mem_filter.mp hf).2
    rw [ha] at hE
    · rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact h₂ (hE.trans (congrArg (F a) h₁))
      · exact h₁ ((F a).injective (hE.symm.trans h₂))
  have inj : Function.Injective (Profile s ∘ G) := by
    intro F H he
    change Profile s (G F) = Profile s (G H) at he
    funext a
    apply Equiv.ext
    intro i
    by_contra hn
    let v : Fin q → Fin m := Fin.snoc (Fin.snoc a i) (H a i)
    have hp : v ∘ pre = a := by funext j; simp [v,pre]
    have hl : v L = i := by simp [v,L]
    have hr : v R = H a i := by simp [v,R]
    have hv : tile v ∈ G H := Finset.mem_image.mpr ⟨v,by simp [hp,hl,hr],rfl⟩
    have hProfile : T a i (F a i) ∈ Profile s (G H) := he ▸ fit F a i
    exact (mem_profile.mp hProfile).2 _ hv
      ((rainbow _ _ _ _).mpr ⟨hp,Or.inl ⟨hl,fun h => hn (h.symm.trans hr)⟩⟩)
  have h := lower_from_inj G inj
  simpa [Config,Fintype.card_fun,Fintype.card_fin,Fintype.card_perm,m,q] using h

private theorem private_tests {k q s : ℕ} (A : Finset (QSet k q)) :
    ∃ B : Finset (QSet k q), Profile s B = Profile s A ∧
      ∀ U ∈ B, ∃ t : Test k q, t.1.card ≤ s ∧ Rainbow t U.val ∧
        ∀ W ∈ B, W ≠ U → ¬ Rainbow t W.val := by
  classical
  let C := A.powerset.filter (fun B => Profile s B = Profile s A)
  have hNE : C.Nonempty := ⟨A,by simp [C]⟩
  obtain ⟨B,hB,hMin⟩ := C.exists_min_image Finset.card hNE
  have hb : B ⊆ A ∧ Profile s B = Profile s A := by simpa [C] using hB
  refine ⟨B,hb.2,?_⟩
  intro U hU
  have hne : Profile s (B.erase U) ≠ Profile s B := by
    intro e
    have hc : B.erase U ∈ C := by
      simp only [C,Finset.mem_filter,Finset.mem_powerset]
      exact ⟨(Finset.erase_subset _ _).trans hb.1,e.trans hb.2⟩
    have hC := hMin _ hc
    exact (Nat.not_le_of_lt (Finset.card_lt_card (Finset.erase_ssubset hU))) hC
  have hs : Profile s B ⊆ Profile s (B.erase U) := by
    intro t ht
    obtain ⟨he,ht⟩ := mem_profile.mp ht
    exact mem_profile.mpr ⟨he,fun W hW => ht W (Finset.mem_erase.mp hW).2⟩
  have he : ∃ t ∈ Profile s (B.erase U), t ∉ Profile s B := by
    by_contra! h
    exact hne (Finset.Subset.antisymm h hs)
  obtain ⟨t,ht,ht'⟩ := he
  obtain ⟨hT,hP⟩ := mem_profile.mp ht
  have heT : Rainbow t U.val := by
    by_contra huv
    apply ht'
    refine mem_profile.mpr ⟨hT,fun W hW => ?_⟩
    by_cases hw : W=U
    · exact hw.symm ▸ huv
    · exact hP W (Finset.mem_erase.mpr ⟨hw,hW⟩)
  exact ⟨t,hT,heT,fun W hW hn => hP W (Finset.mem_erase.mpr ⟨hn,hW⟩)⟩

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

private noncomputable def profiles (k q s : ℕ) : Finset (Finset (Test k q)) :=
  (Finset.univ : Finset (Finset (QSet k q))).image (Profile s)

private def limited {α : Type} [Fintype α] [DecidableEq α] (r : ℕ) : Finset (Finset α) :=
  Finset.univ.filter (fun B => B.card ≤ r)

private theorem upper_limited (k q s : ℕ) (hq : 0 < q) :
    (profiles k q s).card ≤ (limited (α := QSet k q) (Nat.choose k q - Nat.choose (k-(s+1)) q)).card := by
  classical
  let R := Nat.choose k q - Nat.choose (k-(s+1)) q
  have hsub : profiles k q s ⊆ (limited (α:=QSet k q) R).image (Profile s) := by
    intro p hp
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨B,hB,hW⟩ := private_tests (s:=s) A
    exact Finset.mem_image.mpr ⟨B,by simp [limited,R,witness_rank hq B hW],hB⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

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

private theorem ecard_upper (k q s : ℕ) (hq : 0 < q) :
    (profiles k q s).card ≤ ∑ j ∈ Finset.range ((Nat.choose k q - Nat.choose (k-(s+1)) q)+1),
      Nat.choose (Nat.choose k q) j := by
  have h := upper_limited k q s hq
  rw [limited_count _ (by rw [qsets_card]; exact Nat.sub_le _ _),qsets_card] at h
  exact h

private theorem isolating {k q s : ℕ} (hq : 0 < q) (hk : k ≤ s+q) (U : QSet k q) :
    ∃ t : Test k q, t.1.card ≤ s ∧ ∀ V : QSet k q, Rainbow t V.val ↔ V = U := by
  classical
  let E : V k := Finset.univ\U.val
  let f : ↥U.val ≃ Fin q := Finset.equivFinOfCardEq U.property
  let colour (i : Fin k) : Fin q := if h : i ∈ U.val then f ⟨i,h⟩ else ⟨0,hq⟩
  refine ⟨(E,colour),?_,?_⟩
  · have h := U.property
    change E.card ≤ s
    rw [show E=Finset.univ\U.val from rfl,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_fin,h]
    omega
  · intro W
    have hleft : W.val\E = W.val ∩ U.val := by ext i; simp [E]
    change ((W.val\E).image colour = Finset.univ) ↔ W=U
    rw [hleft]
    constructor
    · intro h
      have hcard := (Finset.card_image_le (f:=colour) (s:=W.val∩U.val))
      rw [h,Finset.card_univ,Fintype.card_fin] at hcard
      have hle : U.val.card ≤ (W.val ∩ U.val).card := by rwa [U.property]
      have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hle
      have hSub : U.val ⊆ W.val := he ▸ Finset.inter_subset_left
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hSub (by rw [W.property,U.property])).symm
    · rintro rfl
      rw [Finset.inter_self]
      apply Finset.eq_univ_of_forall
      intro j
      exact Finset.mem_image.mpr ⟨(f.symm j).val,(f.symm j).property,by
        simp [colour,(f.symm j).property]⟩

private theorem profile_inj {k q s : ℕ} (hq : 0 < q) (hk : k ≤ s+q) :
    Function.Injective (Profile (k:=k) (q:=q) s) := by
  classical
  intro A B e
  ext U
  obtain ⟨t,ht,hs⟩ := isolating hq hk U
  have H (C : Finset (QSet k q)) : t ∈ Profile s C ↔ U ∉ C := by
    rw [mem_profile]
    simp [ht,hs]
  rw [← not_iff_not,(H A).symm,e,H]

private theorem exact_count (k q s : ℕ) (hq : 0 < q) :
    (profiles k q s).card = 2^(Nat.choose k q) ↔ k ≤ s+q := by
  classical
  constructor
  · intro h
    by_contra! hn
    have hpos : 0 < Nat.choose (k-(s+1)) q := Nat.choose_pos (by omega)
    have hb : Nat.choose k q - Nat.choose (k-(s+1)) q < Nat.choose k q := by
      have hk : 0 < Nat.choose k q := Nat.choose_pos (by omega)
      omega
    have he : (limited (α:=QSet k q) (Nat.choose k q - Nat.choose (k-(s+1)) q)) ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,?_⟩
      intro e
      have hmem : (Finset.univ : Finset (QSet k q)) ∈
          limited (α:=QSet k q) (Nat.choose k q - Nat.choose (k-(s+1)) q) := e.symm ▸ Finset.mem_univ _
      simp only [limited,Finset.mem_filter,Finset.mem_univ,true_and,Finset.card_univ,qsets_card] at hmem
      omega
    have h := (upper_limited k q s hq).trans_lt (Finset.card_lt_card he)
    simp only [Finset.card_univ,Fintype.card_finset,qsets_card] at h
    omega
  · intro hk
    rw [profiles,Finset.card_image_of_injective _ (profile_inj hq hk),Finset.card_univ,
      Fintype.card_finset,qsets_card]

private theorem both_lower (k q s : ℕ) (hq : 2 ≤ q) :
    max ((Nat.factorial (k/q))^((k/q)^(q-2)))
      ((∑ j ∈ Finset.range (min s (k/q)+1), Nat.choose (k/q) j)^((k/q)^(q-1))) ≤
      (profiles k q s).card := by
  apply max_le
  · obtain ⟨q₀,rfl⟩ : ∃ t, q=t+2 := ⟨q-2,by omega⟩
    simpa [profiles] using matching_bank_lower k q₀ s
  · obtain ⟨q₀,rfl⟩ : ∃ t, q=t+1 := ⟨q-1,by omega⟩
    simpa [profiles] using erase_bank_lower k q₀ s

private theorem behavior_mem {k q s : ℕ} {G : Finset (V k)} {t : Test k q} :
    t ∈ Behavior s G ↔ t.1.card ≤ s ∧ ∀ U ∈ G, ¬ Rainbow t U := by
  classical
  simp [Behavior]

private theorem raw_match (k q s : ℕ) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      ((Finset.univ : Finset (Finset (V k))).image (fun (G : Finset (V k)) =>
        (Finset.univ : Finset (Test k q)).filter (fun test =>
          test.1.card ≤ s ∧ ∀ U ∈ G, ((U \ test.1).image test.2) ≠ Finset.univ))).card) =
      (profiles k q s).card := by
  have hE (G : Finset (V k)) :
      (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
        (Finset.univ : Finset (Test k q)).filter (fun test =>
          test.1.card ≤ s ∧ ∀ U ∈ G, ((U \ test.1).image test.2) ≠ Finset.univ)) = Behavior s G := by
    ext t
    rw [behavior_mem]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Rainbow]
    refine and_congr_right fun _ => ?_
    have hD (U : V k) :
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
          (U \ t.1).image t.2) = (U\t.1).image t.2 := by
      ext i
      simp [Finset.mem_image,Finset.mem_sdiff]
    simp_rw [hD]
  simp only [hE]
  have hX :
      @Finset.image (Finset (V k)) (Finset (Test k q)) (fun a b => Classical.propDecidable (a=b))
        (Behavior s) Finset.univ = Finset.univ.image (Behavior s) := by ext t; simp
  rw [hX, full_image]
  rfl

end PEqualNP.Outside.L_lib_25603_aux

theorem PEqualNP.Outside.L_lib_25603 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k q s : Nat), 2 ≤ q →
let T := Finset (Fin k)
  let behavior := fun (G : Finset T) =>
  (Finset.univ : Finset (T × (Fin k → Fin q))).filter (fun test =>
    test.1.card ≤ s ∧ ∀ U ∈ G, ((U \ test.1).image test.2) ≠ Finset.univ)
  let count := ((Finset.univ : Finset (Finset T)).image behavior).card
  let m := k/q
  let B := Nat.choose k q
  let R := B - Nat.choose (k-(s+1)) q
  let choices := ∑ j ∈ Finset.range (min s m + 1), Nat.choose m j
  max ((Nat.factorial m)^(m^(q-2))) (choices^(m^(q-1))) ≤ count ∧
  count ≤ (∑ j ∈ Finset.range (R+1), Nat.choose B j) ∧
  (count = 2^B ↔ k ≤ s+q) := by
  dsimp only
  intro k q s hq
  rw [L_lib_25603_aux.raw_match]
  exact ⟨L_lib_25603_aux.both_lower k q s hq,L_lib_25603_aux.ecard_upper k q s (by omega),
    L_lib_25603_aux.exact_count k q s (by omega)⟩
