import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25601_aux

open Finset
open scoped BigOperators

abbrev Subsets (n : ℕ) := Finset (Fin n)

def Closed {α : Type} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ F, X ∩ Y ∈ F ∧ X ∪ Y ∈ F

def Slice {α : Type} (F : Finset (Finset α)) (d : ℕ) : Finset (Finset α) :=
  F.filter (fun X => X.card = d)

lemma mem_slice {α : Type} {F : Finset (Finset α)} {d : ℕ} {X : Finset α} :
    X ∈ Slice F d ↔ X ∈ F ∧ X.card = d := Finset.mem_filter

lemma slice_univ_card (n d : ℕ) :
    (Slice (univ : Finset (Subsets n)) d).card = n.choose d := by
  rw [show Slice (univ : Finset (Subsets n)) d = (univ : Subsets n).powersetCard d by
    ext X; simp [mem_slice,Finset.mem_powersetCard]]
  simp

lemma diff_image_closed {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    (hF : Closed F) (U : Finset α) : Closed (F.image (· \ U)) := by
  intro X hX Y hY
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hX
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hY
  refine ⟨mem_image.mpr ⟨A ∩ B,(hF A hA B hB).1,?_⟩,
    mem_image.mpr ⟨A ∪ B,(hF A hA B hB).2,?_⟩⟩
  · ext x; simp only [mem_sdiff,mem_inter]; tauto
  · ext x; simp only [mem_sdiff,mem_union]; tauto

lemma diff_recover {α : Type} [DecidableEq α] (X U : Finset α) :
    (X \ U) ∪ (X ∩ U) = X := by
  ext x
  simp only [mem_sdiff,mem_union,mem_inter]
  tauto

lemma bottom_member {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    (hF : Closed F) (hn : F.Nonempty) : ∃ U ∈ F, ∀ X ∈ F, U ⊆ X := by
  obtain ⟨U,hU,hmin⟩ := F.exists_min_image Finset.card hn
  refine ⟨U,hU,fun X hX => ?_⟩
  have e : U ∩ X = U :=
    eq_of_subset_of_card_le inter_subset_left (hmin _ (hF U hU X hX).1)
  exact e ▸ inter_subset_right

lemma top_member {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    (hF : Closed F) (hn : F.Nonempty) : ∃ U ∈ F, ∀ X ∈ F, X ⊆ U := by
  obtain ⟨U,hU,hmax⟩ := F.exists_max_image Finset.card hn
  refine ⟨U,hU,fun X hX => ?_⟩
  have e : U = U ∪ X :=
    eq_of_subset_of_card_le subset_union_left (hmax _ (hF U hU X hX).2)
  exact e.symm ▸ subset_union_right

lemma choose_plus_cases (m d t : ℕ) (hd : 0 < d) :
    m.choose t + (if d ≤ t then m.choose (t-d) else 0) ≤ (m+d).choose t := by
  rw [Nat.add_choose_eq]
  let f (u : ℕ × ℕ) := m.choose u.1 * d.choose u.2
  change m.choose t + _ ≤ ∑ u ∈ Finset.HasAntidiagonal.antidiagonal t, f u
  have h0 : (t,0) ∈ Finset.HasAntidiagonal.antidiagonal t := by simp
  by_cases h : d ≤ t
  · rw [if_pos h]
    have h1 : (t-d,d) ∈ Finset.HasAntidiagonal.antidiagonal t := by
      simp [Finset.HasAntidiagonal.mem_antidiagonal,Nat.sub_add_cancel h]
    have hn : (t,0) ≠ (t-d,d) := fun he => by have := congrArg Prod.snd he; omega
    have hs : ({(t,0),(t-d,d)} : Finset (ℕ × ℕ)) ⊆ Finset.HasAntidiagonal.antidiagonal t := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact h0
      · exact h1
    have e := sum_le_sum_of_subset_of_nonneg (f := f) hs (fun _ _ _ => Nat.zero_le _)
    simpa [sum_insert,hn,f] using e
  · rw [if_neg h,add_zero]
    have e := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) h0
    simpa [f] using e

lemma choose_shift (m t d : ℕ) : m.choose t ≤ (m+d).choose (t+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    exact ih.trans (by
      change (m+d).choose (t+d) ≤ (m+d+1).choose (t+d+1)
      rw [Nat.choose_succ_succ']
      exact Nat.le_add_right _ _)

theorem even_slice {α : Type} [DecidableEq α] (S : Finset α) (F : Finset (Finset α)) (t : ℕ)
    (hF : Closed F) (hsub : ∀ X ∈ F, X ⊆ S) (he : ∀ X ∈ F, X.card % 2 = 0)
    (hz : ∅ ∈ F) : (Slice F (2*t)).card ≤ (S.card/2).choose t := by
  classical
  induction S using Finset.strongInduction generalizing F t with
  | H S ih =>
    let A := F.filter (fun X => X.Nonempty)
    by_cases hA : A.Nonempty
    · obtain ⟨U,hu,hmin⟩ := A.exists_min_image Finset.card hA
      have hUF : U ∈ F := (mem_filter.mp hu).1
      have hUne : U.Nonempty := (mem_filter.mp hu).2
      have hUS : U ⊆ S := hsub U hUF
      have hUpar := he U hUF
      let d := U.card/2
      have hdc : U.card = 2*d := by dsimp [d]; omega
      have hd : 0 < d := by have := card_pos.mpr hUne; omega
      have all_or_none (X : Finset α) (hx : X ∈ F) : X ∩ U = ∅ ∨ U ⊆ X := by
        by_cases hZ : (X ∩ U).Nonempty
        · right
          have hI : X ∩ U ∈ A := mem_filter.mpr ⟨(hF X hx U hUF).1,hZ⟩
          have e := eq_of_subset_of_card_le inter_subset_right (hmin _ hI)
          exact e ▸ inter_subset_left
        · exact Or.inl (not_nonempty_iff_eq_empty.mp hZ)
      let S' := S \ U
      let F' := F.image (· \ U)
      let m := S'.card/2
      have hS' : S' ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
        obtain ⟨u,hu⟩ := hUne
        intro e
        exact (mem_sdiff.mp (e.symm ▸ hUS hu)).2 hu
      have hs' (X : Finset α) (hx : X ∈ F') : X ⊆ S' := by
        obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
        intro y hy'
        exact mem_sdiff.mpr ⟨hsub Y hy (mem_sdiff.mp hy').1,(mem_sdiff.mp hy').2⟩
      have he' (X : Finset α) (hx : X ∈ F') : X.card % 2 = 0 := by
        obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
        have Ypar := he Y hy
        rcases all_or_none Y hy with hn | hh
        · have HC := card_sdiff_add_card_inter Y U
          rw [hn,card_empty,add_zero] at HC
          omega
        · have HC := card_sdiff_add_card_eq_card hh
          omega
      have hz' : ∅ ∈ F' := mem_image.mpr ⟨∅,hz,by simp⟩
      have IHcnt (u : ℕ) : (Slice F' (2*u)).card ≤ m.choose u :=
        ih S' hS' F' u (diff_image_closed hF U) hs' he' hz'
      have hSize : m+d = S.card/2 := by
        have e := card_sdiff_add_card_eq_card hUS
        change S'.card + U.card = S.card at e
        dsimp [m]
        omega
      let H := Slice F (2*t)
      let L := H.filter (fun X => X ∩ U = ∅)
      let R := H.filter (fun X => ¬X ∩ U = ∅)
      have hsum : L.card + R.card = H.card := card_filter_add_card_filter_not _
      have hL : L.card ≤ m.choose t := by
        have inj : Set.InjOn (· \ U) (↑L : Set (Finset α)) := by
          intro X hx Y hy e
          have hh (Z : Finset α) (hz : Z ∈ L) : Z \ U = Z := by
            have H := diff_recover Z U
            rw [(mem_filter.mp hz).2,union_empty] at H
            exact H
          exact (hh X hx).symm.trans (e.trans (hh Y hy))
        have sub : L.image (· \ U) ⊆ Slice F' (2*t) := by
          intro X hx
          obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
          obtain ⟨hy,h₀⟩ := mem_filter.mp hy
          obtain ⟨hy,hc⟩ := mem_slice.mp hy
          have e := card_sdiff_add_card_inter Y U
          rw [h₀,card_empty,add_zero] at e
          exact mem_slice.mpr ⟨mem_image.mpr ⟨Y,hy,rfl⟩,e.trans hc⟩
        exact (card_image_of_injOn inj).symm.le.trans ((card_le_card sub).trans (IHcnt t))
      have full (X : Finset α) (hx : X ∈ R) : U ⊆ X := by
        obtain ⟨hx,hne⟩ := mem_filter.mp hx
        exact (all_or_none X (mem_slice.mp hx).1).resolve_left hne
      have hR : R.card ≤ if d ≤ t then m.choose (t-d) else 0 := by
        by_cases hdt : d ≤ t
        · rw [if_pos hdt]
          have inj : Set.InjOn (· \ U) (↑R : Set (Finset α)) := by
            intro X hx Y hy e
            have eX : (X\U) ∪ U = X := by
              simpa [inter_eq_right.mpr (full X hx)] using diff_recover X U
            have eY : (Y\U) ∪ U = Y := by
              simpa [inter_eq_right.mpr (full Y hy)] using diff_recover Y U
            exact eX.symm.trans ((congrArg (· ∪ U) e).trans eY)
          have sub : R.image (· \ U) ⊆ Slice F' (2*(t-d)) := by
            intro X hx
            obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
            obtain ⟨hY,hc⟩ := mem_slice.mp (mem_filter.mp hy).1
            have h := card_sdiff_add_card_eq_card (full Y hy)
            exact mem_slice.mpr ⟨mem_image.mpr ⟨Y,hY,rfl⟩,by omega⟩
          exact (card_image_of_injOn inj).symm.le.trans ((card_le_card sub).trans (IHcnt (t-d)))
        · rw [if_neg hdt]
          have e : R = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro X hx
            have h := card_le_card (full X hx)
            have hX := (mem_slice.mp (mem_filter.mp hx).1).2
            omega
          simp [e]
      rw [← hSize,← show H.card = (Slice F (2*t)).card from rfl,← hsum]
      exact (Nat.add_le_add hL hR).trans (choose_plus_cases m d t hd)
    · have hZero (X : Finset α) (hx : X ∈ F) : X = ∅ :=
        not_nonempty_iff_eq_empty.mp (fun hn => hA ⟨X,mem_filter.mpr ⟨hx,hn⟩⟩)
      by_cases ht : t = 0
      · subst t
        have H : Slice F (2*0) ⊆ {∅} := fun X hx => mem_singleton.mpr (hZero X (mem_slice.mp hx).1)
        simpa using card_le_card H
      · have E : Slice F (2*t) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro X hx
          obtain ⟨hF,hc⟩ := mem_slice.mp hx
          rw [hZero X hF,card_empty] at hc
          omega
        simp [E]

lemma bounded_slice (n p t : ℕ) (hp : p ≤ 1) (F : Finset (Subsets n)) (hF : Closed F)
    (he : ∀ X ∈ F, X.card % 2 = p) :
    (Slice F (2*t+p)).card ≤ (n/2-(if p=1 ∧ n%2=0 then 1 else 0)).choose t := by
  classical
  by_cases hNE : F.Nonempty
  · obtain ⟨U,hu,hbot⟩ := bottom_member hF hNE
    obtain ⟨V,hv,htop⟩ := top_member hF hNE
    let m := U.card/2
    let d := V.card/2
    let G := F.image (· \ U)
    let S := V \ U
    have Upar := he U hu
    have Vpar := he V hv
    have UV : U ⊆ V := hbot V hv
    have Uc : U.card = 2*m+p := by dsimp [m]; omega
    have Vc : V.card = 2*d+p := by dsimp [d]; omega
    have eqS : S.card/2 + m = d := by
      have e := card_sdiff_add_card_eq_card UV
      change S.card + U.card = V.card at e
      omega
    have dBound : d ≤ n/2-(if p=1 ∧ n%2=0 then 1 else 0) := by
      have hfull : V.card ≤ n := by simpa using card_le_univ V
      split
      · rename_i h
        obtain ⟨hp',hn⟩ := h
        omega
      · omega
    by_cases hm : m ≤ t
    · have gClosed : Closed G := diff_image_closed hF U
      have gSub (X : Subsets n) (hx : X ∈ G) : X ⊆ S := by
        obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
        intro x hx
        exact mem_sdiff.mpr ⟨htop Y hy (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
      have gParity (X : Subsets n) (hx : X ∈ G) : X.card % 2 = 0 := by
        obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
        have H := card_sdiff_add_card_eq_card (hbot Y hy)
        have hY := he Y hy
        omega
      have gEmpty : ∅ ∈ G := mem_image.mpr ⟨U,hu,by simp⟩
      have inj : Set.InjOn (· \ U) (↑(Slice F (2*t+p)) : Set (Subsets n)) := by
        intro X hx Y hy e
        have hX := hbot X (mem_slice.mp hx).1
        have hY := hbot Y (mem_slice.mp hy).1
        have eX : (X\U) ∪ U = X := by simpa [inter_eq_right.mpr hX] using diff_recover X U
        have eY : (Y\U) ∪ U = Y := by simpa [inter_eq_right.mpr hY] using diff_recover Y U
        exact eX.symm.trans ((congrArg (· ∪ U) e).trans eY)
      have sub : (Slice F (2*t+p)).image (· \ U) ⊆ Slice G (2*(t-m)) := by
        intro X hx
        obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
        obtain ⟨hy,hc⟩ := mem_slice.mp hy
        have H := card_sdiff_add_card_eq_card (hbot Y hy)
        exact mem_slice.mpr ⟨mem_image.mpr ⟨Y,hy,rfl⟩,by omega⟩
      have e := even_slice S G (t-m) gClosed gSub gParity gEmpty
      have hShift := choose_shift (S.card/2) (t-m) m
      rw [eqS,Nat.sub_add_cancel hm] at hShift
      exact (card_image_of_injOn inj).symm.le.trans
        ((card_le_card sub).trans (e.trans (hShift.trans (Nat.choose_le_choose _ dBound))))
    · have E : Slice F (2*t+p) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro X hx
        obtain ⟨hx,hc⟩ := mem_slice.mp hx
        have H := card_le_card (hbot X hx)
        omega
      simp [E]
  · rw [not_nonempty_iff_eq_empty.mp hNE]
    simp [Slice]

def mid (n : ℕ) : ℕ := (n/2+1)/2

lemma mid_bound (n : ℕ) : mid n ≤ n/2 := by unfold mid; omega

def cutSize (n p : ℕ) : ℕ :=
  if p=0 then 2*mid n else if n%2=1 then n-2*mid n else 2*mid n-1

def cutCap (n p : ℕ) : ℕ :=
  if p=1 ∧ n%2=0 then (n/2-1).choose (mid n-1) else (n/2).choose (mid n)

lemma cutSize_parity (n p : ℕ) (hn : 0 < n) (hp : p ≤ 1) : cutSize n p % 2 = p := by
  have h := mid_bound n
  unfold cutSize mid at *
  split
  · omega
  · split <;> omega

lemma cutCap_pos (n p : ℕ) : 0 < cutCap n p := by
  have h := mid_bound n
  unfold cutCap
  split <;> exact Nat.choose_pos (by omega)

lemma complement_sa {n : ℕ} {F : Finset (Subsets n)} (hF : Closed F) :
    Closed (F.image (fun X => (univ : Subsets n) \ X)) := by
  intro X hx Y hy
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hy
  refine ⟨mem_image.mpr ⟨A ∪ B,(hF A hA B hB).2,?_⟩,
    mem_image.mpr ⟨A ∩ B,(hF A hA B hB).1,?_⟩⟩
  · ext x; simp <;> tauto
  · ext x; simp <;> tauto

lemma cut_piece_bound (n p : ℕ) (hn : 0 < n) (hp : p ≤ 1) (F : Finset (Subsets n))
    (hF : Closed F) (he : ∀ X ∈ F, X.card % 2 = p) :
    (Slice F (cutSize n p)).card ≤ cutCap n p := by
  have hj := mid_bound n
  by_cases h0 : p=0
  · subst p
    simpa [cutSize,cutCap] using bounded_slice n 0 (mid n) (by omega) F hF he
  have h1 : p=1 := by omega
  subst p
  by_cases h : n%2=1
  · let f (X : Subsets n) := (univ : Subsets n) \ X
    have hf : Function.Injective f := by
      intro X Y eq
      ext x
      have H := Iff.of_eq (congrArg (fun Z : Subsets n => x∈Z) eq)
      simpa [f] using not_congr H
    let G := F.image f
    have H (X : Subsets n) : (f X).card = n-X.card := by
      simp [f,card_sdiff_of_subset (subset_univ X)]
    have hpar (X : Subsets n) (hx : X ∈ G) : X.card % 2 = 0 := by
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
      have hy' := he Y hy
      have bnd : Y.card ≤ n := by simpa using card_le_univ Y
      rw [H]
      omega
    have e := bounded_slice n 0 (mid n) (by omega) G (complement_sa hF) hpar
    have sub : (Slice F (cutSize n 1)).image f ⊆ Slice G (2*mid n+0) := by
      intro X hx
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hy,hc⟩ := mem_slice.mp hy
      refine mem_slice.mpr ⟨mem_image.mpr ⟨Y,hy,rfl⟩,?_⟩
      rw [H,hc]
      simp only [cutSize,one_ne_zero,if_false,h,if_true]
      omega
    have ne : ¬n%2=0 := by omega
    rw [cutCap,if_neg (fun E => ne E.2)]
    have l := (card_image_of_injective (Slice F (cutSize n 1)) hf).symm.le.trans (card_le_card sub)
    exact l.trans (by simpa using e)
  · have hh : n%2=0 := by omega
    have hp : 1 ≤ mid n := by unfold mid; omega
    have E : cutSize n 1 = 2*(mid n-1)+1 := by simp [cutSize,h]; omega
    rw [E,cutCap,if_pos ⟨rfl,hh⟩]
    simpa [hh] using bounded_slice n 1 (mid n-1) (by omega) F hF he

lemma cut_ratio (n p : ℕ) (hn : 0 < n) (hp : p ≤ 1) :
    n.choose (2*mid n) * cutCap n p ≤ n.choose (cutSize n p) * (n/2).choose (mid n) := by
  have hj := mid_bound n
  by_cases h0 : p=0
  · subst p; simp [cutSize,cutCap]
  have h1 : p=1 := by omega
  subst p
  by_cases h : n%2=1
  · have ne : ¬n%2=0 := by omega
    simp [cutSize,cutCap,h,ne,Nat.choose_symm (show 2*mid n ≤ n by omega)]
  · have hh : n%2=0 := by omega
    let j := mid n
    let m := n/2
    have jpos : 0 < j := by dsimp [j,mid]; omega
    have mpos : 0 < m := by omega
    have two : n = 2*m := by omega
    have s1 : 2*j-1+1=2*j := by omega
    have s2 : j-1+1=j := by omega
    have s3 : m-1+1=m := by omega
    have e := Nat.choose_succ_right_eq n (2*j-1)
    have f := Nat.add_one_mul_choose_eq (m-1) (j-1)
    rw [s1] at e
    rw [s2,s3] at f
    rw [cutSize,if_neg one_ne_zero,if_neg h,cutCap,if_pos ⟨rfl,hh⟩]
    change n.choose (2*j) * (m-1).choose (j-1) ≤ n.choose (2*j-1) * m.choose j
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2*j by omega)
    calc
      _ = (n.choose (2*j) * (2*j)) * (m-1).choose (j-1) := by ring
      _ = n.choose (2*j-1) * (n-(2*j-1)) * (m-1).choose (j-1) := by rw [e]
      _ ≤ n.choose (2*j-1) * (2*m) * (m-1).choose (j-1) := by
        rw [← two]
        gcongr
        omega
      _ = n.choose (2*j-1) * (2*(m * (m-1).choose (j-1))) := by ring
      _ = _ := by rw [f]; ring

def leftCount (n t : ℕ) := n.choose (2*t)
def rightCount (n t : ℕ) := (n/2).choose t

lemma ratio_step (n t : ℕ) (ht : t < n/2) :
    leftCount n (t+1) * rightCount n t * (2*t+1) =
      leftCount n t * rightCount n (t+1) * (2*(n/2-t)-1+2*(n%2)) := by
  let m := n/2
  let d := m-t
  let c := 2*d-1+2*(n%2)
  have dp : 0 < d := by omega
  have h0 := Nat.choose_succ_right_eq n (2*t)
  have h1 := Nat.choose_succ_right_eq n (2*t+1)
  have e : 2*t+1+1=2*(t+1) := by omega
  rw [e] at h1
  have hL : leftCount n (t+1) * (2*(t+1)) * (2*t+1) =
      leftCount n t * ((n-2*t)*(n-(2*t+1))) := by
    unfold leftCount
    rw [h1]
    rw [mul_right_comm _ _ (2*t+1),h0]
    ring
  have hR : rightCount n (t+1)*(t+1)=rightCount n t*d :=
    Nat.choose_succ_right_eq m t
  have fact : (n-2*t)*(n-(2*t+1))=(2*d)*c := by
    by_cases h : n%2=0
    · have f0 : n-2*t=2*d := by dsimp [d,m]; omega
      have f1 : n-(2*t+1)=2*d-1 := by dsimp [d,m]; omega
      simp [f0,f1,c,h]
    · have h' : n%2=1 := by omega
      have f0 : n-2*t=2*d+1 := by dsimp [d,m]; omega
      have f1 : n-(2*t+1)=2*d := by dsimp [d,m]; omega
      have f2 : c=2*d+1 := by dsimp [c]; omega
      rw [f0,f1,f2,mul_comm]
  change leftCount n (t+1) * rightCount n t * (2*t+1) =
    leftCount n t * rightCount n (t+1) * c
  refine Nat.eq_of_mul_eq_mul_right (show 0 < 2*d by omega) ?_
  calc
    (leftCount n (t+1) * rightCount n t * (2*t+1)) * (2*d) =
        leftCount n (t+1) * (2*(rightCount n t*d)) * (2*t+1) := by ring
    _ = leftCount n (t+1) * (2*(t+1)) * (2*t+1) * rightCount n (t+1) := by
      rw [← hR]; ring
    _ = (leftCount n t * rightCount n (t+1) * c) * (2*d) := by
      rw [hL,fact]; ring

def rat (n t : ℕ) : ℚ := (leftCount n t : ℚ) / (rightCount n t : ℚ)

lemma right_pos {n t : ℕ} (h : t ≤ n/2) : 0 < rightCount n t :=
  Nat.choose_pos h

lemma rat_up {n t : ℕ} (ht : t < mid n) : rat n t ≤ rat n (t+1) := by
  have hn := mid_bound n
  have hb : t < n/2 := ht.trans_le hn
  have hc : 2*t+1 ≤ 2*(n/2-t)-1+2*(n%2) := by unfold mid at ht; omega
  have H := ratio_step n t hb
  have le : leftCount n t * rightCount n (t+1) ≤ leftCount n (t+1) * rightCount n t := by
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2*t+1 by omega)
    rw [H]
    exact Nat.mul_le_mul_left _ hc
  unfold rat
  have p₀ : (0 : ℚ) < (rightCount n t : ℚ) := by exact_mod_cast right_pos hb.le
  have p₁ : (0 : ℚ) < (rightCount n (t+1) : ℚ) := by exact_mod_cast right_pos hb
  exact (div_le_div_iff₀ p₀ p₁).mpr (by exact_mod_cast le)

lemma rat_down {n t : ℕ} (ht : mid n ≤ t) (hb : t < n/2) : rat n (t+1) ≤ rat n t := by
  have hc : 2*(n/2-t)-1+2*(n%2) ≤ 2*t+1 := by unfold mid at ht; omega
  have H := ratio_step n t hb
  have le : leftCount n (t+1) * rightCount n t ≤ leftCount n t * rightCount n (t+1) := by
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2*t+1 by omega)
    rw [H]
    exact Nat.mul_le_mul_left _ hc
  unfold rat
  have p₀ : (0 : ℚ) < (rightCount n t : ℚ) := by exact_mod_cast right_pos hb.le
  have p₁ : (0 : ℚ) < (rightCount n (t+1) : ℚ) := by exact_mod_cast right_pos hb
  exact (div_le_div_iff₀ p₁ p₀).mpr (by exact_mod_cast le)

lemma peak_ratio (n t : ℕ) (ht : t ≤ n/2) :
    leftCount n t * rightCount n (mid n) ≤ leftCount n (mid n) * rightCount n t := by
  have peak : rat n t ≤ rat n (mid n) := by
    by_cases h : t ≤ mid n
    · have aux (j : ℕ) (hl : t ≤ j) : j ≤ mid n → rat n t ≤ rat n j := by
        induction j,hl using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ j _ ih =>
          intro ht
          exact (ih (by omega)).trans (rat_up ht)
      exact aux _ h le_rfl
    · have aux (j : ℕ) (hl : mid n ≤ j) : j ≤ n/2 → rat n j ≤ rat n (mid n) := by
        induction j,hl using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ j hl ih =>
          intro ht
          exact (rat_down hl ht).trans (ih (by omega))
      exact aux _ (by omega) ht
  unfold rat at peak
  have p₀ : (0 : ℚ) < (rightCount n t : ℚ) := by exact_mod_cast right_pos ht
  have p₁ : (0 : ℚ) < (rightCount n (mid n) : ℚ) := by exact_mod_cast right_pos (mid_bound n)
  have h := (div_le_div_iff₀ p₀ p₁).mp peak
  exact_mod_cast h

abbrev Word {b : ℕ} (w : Fin b → ℕ) := (i : Fin b) → Subsets (w i)

def Legal {b : ℕ} {w : Fin b → ℕ} (p : Fin b → ℕ) (X : Word w) : Prop :=
  ∀ i, (X i).card % 2 = p i

def flip {b : ℕ} {w : Fin b → ℕ} (P X : Word w) : Word w :=
  fun i => symmDiff (X i) (P i)

def meetP {b : ℕ} {w : Fin b → ℕ} (P X Y : Word w) : Word w :=
  fun i => ((X i ∩ Y i) \ P i) ∪ ((X i ∪ Y i) ∩ P i)

def joinP {b : ℕ} {w : Fin b → ℕ} (P X Y : Word w) : Word w :=
  fun i => ((X i ∪ Y i) \ P i) ∪ ((X i ∩ Y i) ∩ P i)

def FlipClosed {b : ℕ} {w : Fin b → ℕ} (P : Word w) (F : Finset (Word w)) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ F, meetP P X Y ∈ F ∧ joinP P X Y ∈ F

def hits {α I : Type} [Fintype I] [DecidableEq α] (F : I → Finset α) (x : α) : ℕ :=
  (Finset.univ.filter (fun i => x ∈ F i)).card

def Cover {b : ℕ} {w : Fin b → ℕ} (p : Fin b → ℕ) (r l : ℕ) : Prop :=
  ∃ (P : Word w) (F : Fin r → Finset (Word w)),
    (∀ j, ∀ X ∈ F j, Legal p X) ∧ (∀ j, FlipClosed P (F j)) ∧
      ∀ X : Word w, Legal p X → l ≤ hits F X

lemma flip_twice {b : ℕ} {w : Fin b → ℕ} (P X : Word w) :
    flip P (flip P X) = X := by
  funext i
  ext x
  simp only [flip,Finset.mem_symmDiff]
  tauto

lemma flip_inj {b : ℕ} {w : Fin b → ℕ} (P : Word w) : Function.Injective (flip P) :=
  (show Function.Involutive (flip P) from flip_twice P).injective

lemma flip_meet {b : ℕ} {w : Fin b → ℕ} (P X Y : Word w) :
    flip P (meetP P X Y) = fun i => flip P X i ∩ flip P Y i := by
  funext i
  ext x
  simp only [flip,meetP,Finset.mem_symmDiff,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union]
  tauto

lemma flip_join {b : ℕ} {w : Fin b → ℕ} (P X Y : Word w) :
    flip P (joinP P X Y) = fun i => flip P X i ∪ flip P Y i := by
  funext i
  ext x
  simp only [flip,joinP,Finset.mem_symmDiff,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union]
  tauto

lemma diff_parity {n : ℕ} (X P : Subsets n) :
    (symmDiff X P).card % 2 = (X.card+P.card) % 2 := by
  have dis : Disjoint (X\P) (P\X) := Finset.disjoint_left.mpr fun x h h' =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h').1
  have e := Finset.card_union_of_disjoint dis
  change (symmDiff X P).card = (X\P).card+(P\X).card at e
  have h₁ := Finset.card_sdiff_add_card_inter X P
  have h₂ := Finset.card_sdiff_add_card_inter P X
  rw [Finset.inter_comm P X] at h₂
  omega

def flippedParity {b : ℕ} {w : Fin b → ℕ} (P : Word w) (p : Fin b → ℕ) : Fin b → ℕ :=
  fun i => (p i + (P i).card) % 2

lemma parity_flip {b : ℕ} {w : Fin b → ℕ} (P : Word w) (p : Fin b → ℕ)
    {X : Word w} (h : Legal p X) : Legal (flippedParity P p) (flip P X) := by
  intro i
  have hx := h i
  change (symmDiff (X i) (P i)).card % 2 = _
  rw [diff_parity]
  dsimp [flippedParity]
  omega

lemma parity_unflip {b : ℕ} {w : Fin b → ℕ} (P : Word w) (p : Fin b → ℕ)
    (hp : ∀ i, p i ≤ 1) {X : Word w} (h : Legal (flippedParity P p) X) : Legal p (flip P X) := by
  have H := parity_flip P (flippedParity P p) h
  intro i
  have hx := H i
  have hi := hp i
  dsimp [flippedParity] at hx
  omega

lemma double_hits {α I : Type} [DecidableEq α] [Fintype I] (S : Finset α) (F : I → Finset α) :
    (∑ X ∈ S, hits F X) = ∑ j, (S ∩ F j).card := by
  calc
    _ = ∑ X ∈ S, ∑ j : I, if X ∈ F j then 1 else (0 : ℕ) := by
      simp only [hits,Finset.sum_boole,Nat.cast_id]
    _ = ∑ j : I, ∑ X ∈ S, if X ∈ F j then 1 else (0 : ℕ) := Finset.sum_comm
    _ = _ := by
      simp only [Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro j _
      congr 1

lemma hits_of_image {α β I : Type} [DecidableEq α] [DecidableEq β] [Fintype I]
    (f : α → β) (hf : Function.Injective f) (F : I → Finset α) (X : α) :
    hits (fun j => (F j).image f) (f X) = hits F X := by
  unfold hits
  congr 1
  ext i
  simp [hf.eq_iff]

def Layer {b : ℕ} (w d : Fin b → ℕ) : Finset (Word w) :=
  Fintype.piFinset (fun i => Slice (univ : Finset (Subsets (w i))) (d i))

lemma mem_layer {b : ℕ} {w d : Fin b → ℕ} {X : Word w} :
    X ∈ Layer w d ↔ ∀ i, (X i).card = d i := by
  simp [Layer,Fintype.mem_piFinset,mem_slice]

lemma card_layer {b : ℕ} (w d : Fin b → ℕ) :
    (Layer w d).card = ∏ i, (w i).choose (d i) := by
  simp only [Layer,Fintype.card_piFinset,slice_univ_card]

def aProd {b : ℕ} (w : Fin b → ℕ) := ∏ i, leftCount (w i) (mid (w i))
def bProd {b : ℕ} (w : Fin b → ℕ) := ∏ i, rightCount (w i) (mid (w i))
def bitSize {b : ℕ} (w : Fin b → ℕ) := ∑ i, w i

lemma bprod_pos {b : ℕ} (w : Fin b → ℕ) : 0 < bProd w :=
  Finset.prod_pos (fun i _ => right_pos (mid_bound (w i)))

lemma bank_lbound {b : ℕ} {w p : Fin b → ℕ} (hw : ∀ i, 0 < w i) (hp : ∀ i, p i ≤ 1)
    {r l : ℕ} (H : Cover (w:=w) p r l) : l * aProd w ≤ r * bProd w := by
  classical
  obtain ⟨P,F,hF,hC,hcov⟩ := H
  let q := flippedParity P p
  let G (j : Fin r) := (F j).image (flip P)
  let S := Layer w (fun i => cutSize (w i) (q i))
  let C := ∏ i : Fin b, cutCap (w i) (q i)
  have hq (i : Fin b) : q i ≤ 1 := by dsimp [q,flippedParity]; omega
  have hEach (X : Word w) (hX : X ∈ S) : l ≤ hits G X := by
    have hX' : Legal q X := fun i => by rw [(mem_layer.mp hX) i]; exact cutSize_parity _ _ (hw i) (hq i)
    have H := hcov _ (parity_unflip P p hp hX')
    have e := hits_of_image (flip P) (flip_inj P) F (flip P X)
    rw [flip_twice] at e
    exact e.symm ▸ H
  have hPiece (j : Fin r) : (S ∩ G j).card ≤ C := by
    let J (i : Fin b) := (G j).image (fun X => X i)
    have cJ (i : Fin b) : Closed (J i) := by
      intro X hX Y hY
      obtain ⟨U,hU,eU⟩ := mem_image.mp hX
      obtain ⟨V,hV,eV⟩ := mem_image.mp hY
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hU
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hV
      obtain ⟨hM,hJ⟩ := hC j _ hA _ hB
      refine ⟨mem_image.mpr ⟨flip P (meetP P A B),mem_image.mpr ⟨_,hM,rfl⟩,?_⟩,
        mem_image.mpr ⟨flip P (joinP P A B),mem_image.mpr ⟨_,hJ,rfl⟩,?_⟩⟩
      · change flip P (meetP P A B) i = X ∩ Y
        rw [flip_meet,← eU,← eV]
      · change flip P (joinP P A B) i = X ∪ Y
        rw [flip_join,← eU,← eV]
    have pJ (i : Fin b) (X : Subsets (w i)) (hX : X ∈ J i) : X.card % 2 = q i := by
      obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
      obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hY
      exact parity_flip P p (hF j Z hZ) i
    have hSub : S ∩ G j ⊆ Fintype.piFinset (fun i => Slice (J i) (cutSize (w i) (q i))) := by
      intro X hX
      obtain ⟨hx,hg⟩ := mem_inter.mp hX
      exact Fintype.mem_piFinset.mpr fun i =>
        mem_slice.mpr ⟨mem_image.mpr ⟨X,hg,rfl⟩,mem_layer.mp hx i⟩
    apply (card_le_card hSub).trans
    rw [Fintype.card_piFinset]
    exact Finset.prod_le_prod' (fun i _ => cut_piece_bound _ _ (hw i) (hq i) _ (cJ i) (pJ i))
  have inc : l * S.card ≤ r * C := calc
    _ = ∑ X ∈ S, l := by simp [nsmul_eq_mul,mul_comm]
    _ ≤ ∑ X ∈ S, hits G X := Finset.sum_le_sum hEach
    _ = ∑ j, (S ∩ G j).card := double_hits S G
    _ ≤ ∑ _j : Fin r, C := Finset.sum_le_sum (fun j _ => hPiece j)
    _ = _ := by simp [nsmul_eq_mul]
  have ratios : aProd w * C ≤ S.card * bProd w := by
    rw [card_layer]
    unfold aProd leftCount bProd rightCount C
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' (fun i _ => cut_ratio _ _ (hw i) (hq i))
  have cp : 0 < C := Finset.prod_pos (fun i _ => cutCap_pos _ _)
  refine Nat.le_of_mul_le_mul_right ?_ cp
  calc
    (l * aProd w) * C = l * (aProd w * C) := by ring
    _ ≤ l * (S.card * bProd w) := Nat.mul_le_mul_left _ ratios
    _ = (l * S.card) * bProd w := by ring
    _ ≤ (r*C) * bProd w := Nat.mul_le_mul_right _ inc
    _ = _ := by ring

def pairEmbed (n : ℕ) : Fin (n/2) × Fin 2 ↪ Fin n where
  toFun t := ⟨2*t.1.val+t.2.val,by have := t.1.isLt; have := t.2.isLt; omega⟩
  inj' := by
    intro x y e
    have h : 2*x.1.val+x.2.val=2*y.1.val+y.2.val := congrArg Fin.val e
    have := x.2.isLt
    have := y.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def pairSet (n : ℕ) (T : Subsets (n/2)) : Subsets n :=
  (T ×ˢ (univ : Finset (Fin 2))).map (pairEmbed n)

lemma pairSet_card (n : ℕ) (T : Subsets (n/2)) : (pairSet n T).card = 2*T.card := by
  simp [pairSet,Finset.card_product,mul_comm]

lemma pairSet_inj (n : ℕ) : Function.Injective (pairSet n) := by
  intro S T h
  have e := Finset.map_injective (pairEmbed n) h
  ext x
  have he := congrArg (fun U : Finset (Fin (n/2) × Fin 2) => (x,0) ∈ U) e
  simpa only [Finset.mem_product,mem_univ,and_true] using Iff.of_eq he

lemma pairSet_inter (n : ℕ) (S T : Subsets (n/2)) : pairSet n (S ∩ T) = pairSet n S ∩ pairSet n T := by
  simp only [pairSet,← Finset.map_inter]
  congr 1
  ext x
  simp

lemma pairSet_union (n : ℕ) (S T : Subsets (n/2)) : pairSet n (S ∪ T) = pairSet n S ∪ pairSet n T := by
  simp only [pairSet,← Finset.map_union]
  congr 1
  ext x
  simp

abbrev halves {b : ℕ} (w : Fin b → ℕ) : Fin b → ℕ := fun i => w i/2
abbrev PermBank {b : ℕ} (w : Fin b → ℕ) := (i : Fin b) → Equiv.Perm (Fin (w i))

def permute {b : ℕ} {w : Fin b → ℕ} (σ : PermBank w) (X : Word w) : Word w :=
  fun i => (X i).map (σ i).toEmbedding

lemma permute_inj {b : ℕ} {w : Fin b → ℕ} (σ : PermBank w) : Function.Injective (permute σ) := by
  intro X Y e
  exact funext fun i => (Finset.map_injective (σ i).toEmbedding) (congrFun e i)

lemma permute_same_layer {b : ℕ} {w d : Fin b → ℕ} (σ : PermBank w) (X : Word w) :
    permute σ X ∈ Layer w d ↔ X ∈ Layer w d := by
  simp [permute,mem_layer]

def pairWord {b : ℕ} {w : Fin b → ℕ} (σ : PermBank w) (X : Word (halves w)) : Word w :=
  permute σ (fun i => pairSet (w i) (X i))

lemma pairWord_inj {b : ℕ} {w : Fin b → ℕ} (σ : PermBank w) : Function.Injective (pairWord σ) := by
  intro X Y he
  have e := permute_inj σ he
  funext i
  exact pairSet_inj _ (congrFun e i)

lemma pairWord_card {b : ℕ} {w : Fin b → ℕ} (σ : PermBank w) (X : Word (halves w)) (i : Fin b) :
    (pairWord σ X i).card = 2*(X i).card := by
  simp [pairWord,permute,pairSet_card]

def plainBank {b : ℕ} {w : Fin b → ℕ} (σ : PermBank w) : Finset (Word w) :=
  univ.image (pairWord σ)

lemma plain_parity {b : ℕ} {w : Fin b → ℕ} (σ : PermBank w) (X : Word w) (hX : X ∈ plainBank σ) :
    Legal (fun _ => 0) X := by
  obtain ⟨Y,_,rfl⟩ := mem_image.mp hX
  intro i
  change (pairWord σ Y i).card % 2 = 0
  rw [pairWord_card]
  omega

lemma plain_closed {b : ℕ} {w : Fin b → ℕ} (σ : PermBank w)
    (X : Word w) (hX : X ∈ plainBank σ) (Y : Word w) (hY : Y ∈ plainBank σ) :
    (fun i => X i ∩ Y i) ∈ plainBank σ ∧ (fun i => X i ∪ Y i) ∈ plainBank σ := by
  obtain ⟨A,_,rfl⟩ := mem_image.mp hX
  obtain ⟨B,_,rfl⟩ := mem_image.mp hY
  refine ⟨mem_image.mpr ⟨fun i => A i ∩ B i,mem_univ _,?_⟩,
    mem_image.mpr ⟨fun i => A i ∪ B i,mem_univ _,?_⟩⟩
  · funext i
    simp [pairWord,permute,pairSet_inter,Finset.map_inter]
  · funext i
    simp [pairWord,permute,pairSet_union,Finset.map_union]

def fullSlice {b : ℕ} (w t : Fin b → ℕ) : Finset (Word w) :=
  Layer w (fun i => 2*t i)

def aProf {b : ℕ} (w t : Fin b → ℕ) := ∏ i, leftCount (w i) (t i)
def bProf {b : ℕ} (w t : Fin b → ℕ) := ∏ i, rightCount (w i) (t i)

lemma fullSlice_card {b : ℕ} (w t : Fin b → ℕ) : (fullSlice w t).card = aProf w t :=
  card_layer _ _

lemma plain_layer_count {b : ℕ} {w : Fin b → ℕ} (σ : PermBank w) (t : Fin b → ℕ) :
    (fullSlice w t ∩ plainBank σ).card = bProf w t := by
  have h : fullSlice w t ∩ plainBank σ = (Layer (halves w) t).image (pairWord σ) := by
    ext X
    constructor
    · intro hX
      obtain ⟨hX,hP⟩ := mem_inter.mp hX
      obtain ⟨Y,_,rfl⟩ := mem_image.mp hP
      refine mem_image.mpr ⟨Y,mem_layer.mpr (fun i => ?_),rfl⟩
      have E := mem_layer.mp hX i
      rw [pairWord_card] at E
      omega
    · intro hX
      obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
      exact mem_inter.mpr ⟨mem_layer.mpr (fun i => by rw [pairWord_card,mem_layer.mp hY i]),
        mem_image.mpr ⟨Y,mem_univ _,rfl⟩⟩
  rw [h,Finset.card_image_of_injective _ (pairWord_inj σ),card_layer]
  rfl

lemma permute_set {α : Type} [Fintype α] [DecidableEq α] (S T : Finset α) (h : S.card=T.card) :
    ∃ σ : Equiv.Perm α, S.map σ.toEmbedding = T := by
  classical
  let f : ↥S ≃ ↥T := Fintype.equivOfCardEq (by simpa using h)
  let g : {x : α // x ∉ S} ≃ {x : α // x ∉ T} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl]; simpa using congrArg (Fintype.card α - ·) h)
  let eS := Equiv.sumCompl (· ∈ S)
  let eT := Equiv.sumCompl (· ∈ T)
  let σ := eS.symm.trans ((Equiv.sumCongr f g).trans eT)
  have at_sub (x : ↥S) : σ x.val = (f x).val := by
    change eT (Equiv.sumCongr f g (eS.symm x.val)) = _
    rw [show eS.symm x.val = Sum.inl x from Equiv.sumCompl_symm_apply_of_pos x.property]
    rfl
  refine ⟨σ,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    change σ x ∈ T
    rw [at_sub (⟨x,hx⟩ : ↥S)]
    exact (f ⟨x,hx⟩).property
  · intro hy
    let x := f.symm (⟨y,hy⟩ : ↥T)
    exact mem_map.mpr ⟨x.val,x.property,(at_sub x).trans (congrArg Subtype.val (f.apply_symm_apply _))⟩

def permInd {b : ℕ} {w : Fin b → ℕ} (ξ : PermBank w) : PermBank w ≃ PermBank w where
  toFun σ i := (σ i).trans (ξ i)
  invFun σ i := (σ i).trans (ξ i).symm
  left_inv σ := by funext i; apply Equiv.ext; intro x; exact (ξ i).symm_apply_apply _
  right_inv σ := by funext i; apply Equiv.ext; intro x; exact (ξ i).apply_symm_apply _

lemma permute_piece {b : ℕ} {w : Fin b → ℕ} (ξ σ : PermBank w) :
    (plainBank σ).image (permute ξ) = plainBank (permInd ξ σ) := by
  unfold plainBank
  rw [Finset.image_image]
  congr 1
  funext X i
  change ((pairSet (w i) (X i)).map (σ i).toEmbedding).map (ξ i).toEmbedding =
    (pairSet (w i) (X i)).map ((σ i).trans (ξ i)).toEmbedding
  rw [Finset.map_map]
  rfl

lemma hits_reindex {α I J : Type} [DecidableEq α] [Fintype I] [Fintype J]
    (e : I ≃ J) (F : J → Finset α) (X : α) : hits (fun i => F (e i)) X = hits F X := by
  unfold hits
  let S := (univ : Finset I).filter (fun i => X ∈ F (e i))
  let T := (univ : Finset J).filter (fun j => X ∈ F j)
  have he : S.map e.toEmbedding = T := by
    ext j
    simp only [S,T,mem_map,mem_filter,mem_univ,true_and,Equiv.toEmbedding_apply]
    exact ⟨fun ⟨i,hi,hi'⟩ => hi' ▸ hi,fun hj => ⟨e.symm j,by simpa using hj,e.apply_symm_apply j⟩⟩
  change S.card = T.card
  rw [← he,card_map]

lemma hits_layer_constant {b : ℕ} {w d : Fin b → ℕ} {X Y : Word w}
    (hx : X ∈ Layer w d) (hy : Y ∈ Layer w d) :
    hits plainBank X = hits plainBank Y := by
  classical
  have en (i : Fin b) := permute_set (X i) (Y i)
    ((mem_layer.mp hx i).trans (mem_layer.mp hy i).symm)
  choose ξ h using en
  have ee : permute ξ X = Y := funext h
  have e := hits_of_image (permute ξ) (permute_inj ξ) plainBank X
  simp_rw [permute_piece,ee] at e
  exact e.symm.trans (hits_reindex (permInd ξ) plainBank Y)

lemma uniform_incidence {b : ℕ} {w t : Fin b → ℕ} {X : Word w} (hX : X ∈ fullSlice w t) :
    hits plainBank X * aProf w t = Fintype.card (PermBank w) * bProf w t := by
  calc
    _ = ∑ _Y ∈ fullSlice w t, hits plainBank X := by
      simp [fullSlice_card,nsmul_eq_mul,mul_comm]
    _ = ∑ Y ∈ fullSlice w t, hits plainBank Y := by
      apply sum_congr rfl
      intro Y hY
      exact hits_layer_constant hX hY
    _ = ∑ σ : PermBank w, (fullSlice w t ∩ plainBank σ).card := double_hits _ _
    _ = _ := by simp [plain_layer_count,nsmul_eq_mul]

lemma permBank_pos {b : ℕ} (w : Fin b → ℕ) : 0 < Fintype.card (PermBank w) :=
  Fintype.card_pos_iff.mpr ⟨fun i => Equiv.refl (Fin (w i))⟩

lemma aProf_pos {b : ℕ} {w t : Fin b → ℕ} (h : ∀ i, t i ≤ w i/2) : 0 < aProf w t :=
  Finset.prod_pos (fun i _ => Nat.choose_pos (by have := h i; omega))

lemma exact_bank {b : ℕ} {w p : Fin b → ℕ} (hw : ∀ i, 0 < w i) (hp : ∀ i, p i ≤ 1) :
    ∃ r l : ℕ, 0 < l ∧ Cover (w:=w) p r l ∧ r*bProd w=l*aProd w := by
  classical
  let j (i : Fin b) := mid (w i)
  let P : Word w := fun i => if p i=0 then ∅ else {⟨0,hw i⟩}
  have pP : Legal p P := by
    intro i
    have h := hp i
    by_cases hi : p i=0
    · simp [P,hi]
    · have hi' : p i=1 := by omega
      simp [P,hi,hi']
  have pFlip (i : Fin b) : flippedParity P p i = 0 := by
    have e := pP i
    unfold flippedParity
    omega
  have zero_eq : flippedParity P p = fun _ => 0 := funext pFlip
  have ne : (fullSlice w j).Nonempty := card_pos.mp (by
    rw [fullSlice_card]
    exact aProf_pos (fun i => mid_bound (w i)))
  obtain ⟨X,hX⟩ := ne
  let r := Fintype.card (PermBank w)
  let l := hits plainBank X
  have eq : l * aProd w = r * bProd w := uniform_incidence hX
  have lpos : 0 < l := by
    have h := Nat.mul_pos (permBank_pos w) (bprod_pos w)
    rw [← eq] at h
    exact Nat.pos_of_ne_zero (fun e => by simp [e] at h)
  let e := (Fintype.equivFin (PermBank w)).symm
  let F (i : Fin r) := (plainBank (e i)).image (flip P)
  refine ⟨r,l,lpos,⟨P,F,?_,?_,?_⟩,eq.symm⟩
  · intro i Z hZ
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hZ
    apply parity_unflip P p hp
    rw [zero_eq]
    exact plain_parity _ _ hY
  · intro i U hU V hV
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hU
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hV
    obtain ⟨hM,hJ⟩ := plain_closed (e i) A hA B hB
    refine ⟨mem_image.mpr ⟨_,hM,?_⟩,mem_image.mpr ⟨_,hJ,?_⟩⟩
    · apply flip_inj P
      rw [flip_twice,flip_meet,flip_twice,flip_twice]
    · apply flip_inj P
      rw [flip_twice,flip_join,flip_twice,flip_twice]
  · intro Y hY
    let Z := flip P Y
    have pZ : Legal (fun _ => 0) Z := zero_eq ▸ parity_flip P p hY
    let t (i : Fin b) := (Z i).card/2
    have hZ : Z ∈ fullSlice w t := mem_layer.mpr (fun i => by
      have e := pZ i
      change (Z i).card % 2 = 0 at e
      dsimp [t]
      omega)
    have hb (i : Fin b) : t i ≤ w i/2 := by
      have h : (Z i).card ≤ w i := by simpa using card_le_univ (Z i)
      dsimp [t]
      omega
    have eqZ : hits plainBank Z * aProf w t = r * bProf w t := uniform_incidence hZ
    have eY := hits_of_image (flip P) (flip_inj P) (fun i => plainBank (e i)) Z
    rw [flip_twice,hits_reindex] at eY
    change hits F Y = hits plainBank Z at eY
    rw [eY]
    have rat : aProf w t * bProd w ≤ aProd w * bProf w t := by
      unfold aProf bProd aProd bProf
      rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod' (fun i _ => peak_ratio _ _ (hb i))
    have hpos : 0 < aProf w j * aProf w t :=
      Nat.mul_pos (aProf_pos (fun i => mid_bound (w i))) (aProf_pos hb)
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    change l*(aProd w*aProf w t) ≤ hits plainBank Z*(aProd w*aProf w t)
    calc
      _ = (l*aProd w)*aProf w t := by ring
      _ = r*(aProf w t*bProd w) := by rw [eq]; ring
      _ ≤ r*(aProd w*bProf w t) := Nat.mul_le_mul_left _ rat
      _ = (r*bProf w t)*aProd w := by ring
      _ = (hits plainBank Z*aProf w t)*aProd w := by rw [eqZ]
      _ = _ := by ring

section Round

variable {α : Type} [DecidableEq α] {r l : ℕ}

def missed (F : Fin r → Finset α) (S : Finset α) (L : List (Fin r)) : Finset α :=
  L.foldl (fun S j => S \ F j) S

lemma mem_missed {F : Fin r → Finset α} {S : Finset α} {L : List (Fin r)} {x : α} :
    x ∈ missed F S L ↔ x ∈ S ∧ ∀ j ∈ L, x ∉ F j := by
  induction L generalizing S with
  | nil => simp [missed]
  | cons j L ih =>
    change x ∈ missed F (S \ F j) L ↔ _
    rw [ih]
    simp only [Finset.mem_sdiff,List.forall_mem_cons]
    tauto

lemma step_bound (F : Fin r → Finset α) (S : Finset α) (hr : 0 < r) (hlr : l ≤ r)
    (hh : ∀ x ∈ S, l ≤ hits F x) :
    ∃ j : Fin r, r*(S\F j).card ≤ (r-l)*S.card := by
  have hne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0,hr⟩,mem_univ _⟩
  obtain ⟨i,_,hMax⟩ := (univ : Finset (Fin r)).exists_max_image (fun i => (S ∩ F i).card) hne
  have h : l*S.card ≤ r*(S ∩ F i).card := calc
    _ = ∑ _x ∈ S,l := by simp [nsmul_eq_mul,mul_comm]
    _ ≤ ∑ x ∈ S,hits F x := sum_le_sum hh
    _ = ∑ j,(S ∩ F j).card := double_hits _ _
    _ ≤ ∑ _j : Fin r,(S ∩ F i).card := sum_le_sum hMax
    _ = _ := by simp [nsmul_eq_mul]
  have h₁ := congrArg (r * ·) (card_sdiff_add_card_inter S (F i))
  rw [Nat.mul_add] at h₁
  have h₂ : (r-l)*S.card + l*S.card = r*S.card := by
    rw [← Nat.add_mul,Nat.sub_add_cancel hlr]
  exact ⟨i,by omega⟩

lemma greedy_power (F : Fin r → Finset α) (S : Finset α) (hr : 0 < r) (hlr : l ≤ r)
    (hh : ∀ x ∈ S, l ≤ hits F x) (t : ℕ) :
    ∃ L : List (Fin r), L.length=t ∧ r^t*(missed F S L).card ≤ (r-l)^t*S.card := by
  induction t generalizing S with
  | zero => exact ⟨[],rfl,by simp [missed]⟩
  | succ t ih =>
    obtain ⟨j,hj⟩ := step_bound F S hr hlr hh
    obtain ⟨L,hL,h⟩ := ih (S\F j) (fun x hx => hh x (mem_sdiff.mp hx).1)
    refine ⟨j::L,by simp [hL],?_⟩
    change r^(t+1)*(missed F (S\F j) L).card ≤ (r-l)^(t+1)*S.card
    calc
      _ = r*(r^t*(missed F (S\F j) L).card) := by rw [pow_succ]; ring
      _ ≤ r*((r-l)^t*(S\F j).card) := Nat.mul_le_mul_left _ h
      _ = (r-l)^t*(r*(S\F j).card) := by ring
      _ ≤ (r-l)^t*((r-l)*S.card) := Nat.mul_le_mul_left _ hj
      _ = _ := by rw [pow_succ]; ring

lemma half_power (r l : ℕ) (hl : 0 < l) (hlr : l ≤ r) : 2*(r-l)^(r/l) ≤ r^(r/l) := by
  let k := r/l
  let d := r-l
  have hk : 0 < k := Nat.div_pos hlr hl
  by_cases hd : d=0
  · change 2*d^k ≤ r^k
    simp [hd,Nat.ne_of_gt hk]
  have hdp : (0:ℚ) < (d:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have h₀ : d ≤ k*l := by
    have e := Nat.mod_add_div r l
    have hm := Nat.mod_lt r hl
    change r%l+l*k=r at e
    rw [mul_comm l k] at e
    dsimp [d]
    omega
  let z := (l:ℚ)/(d:ℚ)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have h₁ : (1:ℚ) ≤ (k:ℚ)*z := by
    unfold z
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hdp).mpr
    rw [one_mul]
    exact_mod_cast h₀
  have H : (2:ℚ) ≤ (1+z)^k :=
    (show (2:ℚ) ≤ 1+(k:ℚ)*z by linarith).trans (one_add_mul_le_pow (by linarith) k)
  have eq : 1+z=(r:ℚ)/(d:ℚ) := by
    dsimp [z]
    have e : d+l=r := Nat.sub_add_cancel hlr
    have e' : (d:ℚ)+(l:ℚ)=(r:ℚ) := by exact_mod_cast e
    field_simp
    linarith
  rw [eq,div_pow] at H
  have hn := (le_div_iff₀ (pow_pos hdp k)).mp H
  exact_mod_cast hn

lemma greedy_half (F : Fin r → Finset α) (S : Finset α) (hl : 0 < l) (hlr : l ≤ r)
    (hh : ∀ x ∈ S, l ≤ hits F x) :
    ∃ L : List (Fin r), L.length=r/l ∧ 2*(missed F S L).card ≤ S.card := by
  have hr := hl.trans_le hlr
  obtain ⟨L,hL,h⟩ := greedy_power F S hr hlr hh (r/l)
  refine ⟨L,hL,?_⟩
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < r^(r/l) from Nat.pow_pos hr)
  calc
    r^(r/l)*(2*(missed F S L).card) = 2*(r^(r/l)*(missed F S L).card) := by ring
    _ ≤ 2*((r-l)^(r/l)*S.card) := Nat.mul_le_mul_left _ h
    _ = (2*(r-l)^(r/l))*S.card := by ring
    _ ≤ r^(r/l)*S.card := Nat.mul_le_mul_right _ (half_power r l hl hlr)

lemma greedy_phases (F : Fin r → Finset α) (S : Finset α) (hl : 0 < l) (hlr : l ≤ r)
    (hh : ∀ x ∈ S, l ≤ hits F x) (t : ℕ) :
    ∃ L : List (Fin r), L.length=t*(r/l) ∧ 2^t*(missed F S L).card ≤ S.card := by
  induction t generalizing S with
  | zero => exact ⟨[],by simp,by simp [missed]⟩
  | succ t ih =>
    obtain ⟨J,hJ,h₁⟩ := greedy_half F S hl hlr hh
    obtain ⟨L,hL,h₂⟩ := ih (missed F S J) (fun _ hx => hh _ (mem_missed.mp hx).1)
    refine ⟨J++L,by simp only [List.length_append,hJ,hL,Nat.succ_mul]; omega,?_⟩
    have eq : missed F S (J++L) = missed F (missed F S J) L := List.foldl_append ..
    rw [eq,pow_succ]
    calc
      _ = 2*(2^t*(missed F (missed F S J) L).card) := by ring
      _ ≤ 2*(missed F S J).card := Nat.mul_le_mul_left _ h₂
      _ ≤ _ := h₁

end Round

lemma word_size {b : ℕ} (w : Fin b → ℕ) : Fintype.card (Word w) = 2^bitSize w := by
  simp only [Fintype.card_pi,Fintype.card_finset,Fintype.card_fin,bitSize,Finset.prod_pow_eq_pow_sum]

lemma round_bank {b : ℕ} {w p : Fin b → ℕ} (hw : ∀ i, 0 < w i) (hp : ∀ i, p i ≤ 1)
    {r l : ℕ} (hl : 0 < l) (cov : Cover (w:=w) p r l) (heq : r*bProd w = l*aProd w) :
    ∃ s, Cover (w:=w) p s 1 ∧ s*bProd w ≤ (bitSize w+1)*aProd w := by
  classical
  obtain ⟨P,F,hF,hC,hCov⟩ := cov
  let X₀ : Word w := fun i => if p i=0 then ∅ else {⟨0,hw i⟩}
  have hx : Legal p X₀ := by
    intro i
    have hh := hp i
    by_cases h : p i=0
    · simp [X₀,h]
    · have h' : p i=1 := by omega
      simp [X₀,h,h']
  have hle : l ≤ r := by
    refine (hCov X₀ hx).trans ?_
    simpa only [hits,card_univ,Fintype.card_fin] using
      (card_le_univ ((univ : Finset (Fin r)).filter (fun j => X₀ ∈ F j)))
  let U : Finset (Word w) := univ.filter (Legal p)
  have hU : ∀ X ∈ U, l ≤ hits F X := fun X hX => hCov X (mem_filter.mp hX).2
  obtain ⟨L,hL,hMiss⟩ := greedy_phases F U hl hle hU (bitSize w+1)
  have hN : U.card ≤ 2^bitSize w := (card_le_univ U).trans_eq (word_size w)
  have stop : missed F U L = ∅ := by
    by_contra hn
    have hp : 0 < (missed F U L).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    have hI := (Nat.mul_le_mul_left (2^(bitSize w+1)) (show 1 ≤ (missed F U L).card from hp)).trans hMiss
    rw [mul_one,pow_succ] at hI
    have hn : 0 < 2^bitSize w := by positivity
    omega
  let s := L.length
  let G (j : Fin s) := F (L.get j)
  refine ⟨s,⟨P,G,fun j => hF (L.get j),fun j => hC (L.get j),?_⟩,?_⟩
  · intro X hx
    have hX : X ∈ U := mem_filter.mpr ⟨mem_univ _,hx⟩
    have hex : ∃ j ∈ L, X ∈ F j := by
      by_contra! hn
      have H := mem_missed.mpr ⟨hX,hn⟩
      rw [stop] at H
      exact Finset.notMem_empty _ H
    obtain ⟨j,hJ,hx⟩ := hex
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hJ
    refine card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change X ∈ F (L.get i)
    rwa [hi]
  · have hs : s*l ≤ (bitSize w+1)*r := by
      change L.length*l ≤ _
      rw [hL,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    refine Nat.le_of_mul_le_mul_right ?_ hl
    calc
      _ = (s*l)*bProd w := by ring
      _ ≤ ((bitSize w+1)*r)*bProd w := Nat.mul_le_mul_right _ hs
      _ = _ := by rw [Nat.mul_assoc,heq]; ring

theorem solve {b : ℕ} (w p : Fin b → ℕ) (hw : ∀ i, 0 < w i) (hp : ∀ i, p i ≤ 1) :
    (∀ r l, 0 < l → Cover (w:=w) p r l → l*aProd w ≤ r*bProd w) ∧
    (∃ r l, 0 < l ∧ Cover (w:=w) p r l ∧ r*bProd w = l*aProd w) ∧
    ∃ r, Cover (w:=w) p r 1 ∧ r*bProd w ≤ (bitSize w+1)*aProd w := by
  obtain ⟨r,l,hl,hC,he⟩ := exact_bank hw hp
  exact ⟨fun _ _ _ h => bank_lbound hw hp h,⟨r,l,hl,hC,he⟩,round_bank hw hp hl hC he⟩

end PEqualNP.Outside.L_lib_25601_aux

theorem PEqualNP.Outside.L_lib_25601 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (b : Nat) (width : Fin b → Nat) (syndrome : Fin b → Bool), (∀ i, 0 < width i) →
let W := (i : Fin b) → Finset (Fin (width i))
  let legal := fun (X : W) => ∀ i, decide ((X i).card % 2 = 1) = syndrome i
  let cover := fun (r l : Nat) => ∃ (P : W) (F : Fin r → Finset W),
  (∀ j, ∀ X ∈ F j, legal X) ∧
  (∀ j, ∀ X ∈ F j, ∀ Y ∈ F j,
    (fun i => (((X i ∩ Y i) \ P i) ∪ ((X i ∪ Y i) ∩ P i))) ∈ F j ∧
    (fun i => (((X i ∪ Y i) \ P i) ∪ ((X i ∩ Y i) ∩ P i))) ∈ F j) ∧
  ∀ X : W, legal X → l ≤ (Finset.univ.filter (fun j : Fin r => X ∈ F j)).card
  let middle := fun (n : Nat) => (n/2+1)/2
  let A := ∏ i : Fin b, Nat.choose (width i) (2*middle (width i))
  let B := ∏ i : Fin b, Nat.choose (width i/2) (middle (width i))
  let N := ∑ i : Fin b, width i
  (∀ r l : Nat, 0 < l → cover r l → l*A ≤ r*B) ∧
(∃ r l : Nat, 0 < l ∧ cover r l ∧ r*B = l*A) ∧
∃ r : Nat, cover r 1 ∧ r*B ≤ (N+1)*A := by
  intro b w syndrome hw W legal cover middle A B N
  let p (i : Fin b) : Nat := if syndrome i then 1 else 0
  have hp (i : Fin b) : p i ≤ 1 := by unfold p; split <;> omega
  have hLegal (X : W) : legal X ↔ PEqualNP.Outside.L_lib_25601_aux.Legal p X := by
    unfold legal PEqualNP.Outside.L_lib_25601_aux.Legal
    apply forall_congr'
    intro i
    cases h : syndrome i
    · simp [p,h,decide_eq_false_iff_not]
    · simp [p,h]
  have hCover (r l : Nat) : cover r l ↔ PEqualNP.Outside.L_lib_25601_aux.Cover (w:=w) p r l := by
    unfold cover PEqualNP.Outside.L_lib_25601_aux.Cover
    apply exists_congr
    intro P
    apply exists_congr
    intro F
    have hMeet (X Y : W) :
        (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
         fun i => (((X i ∩ Y i) \ P i) ∪ ((X i ∪ Y i) ∩ P i))) =
        PEqualNP.Outside.L_lib_25601_aux.meetP P X Y := by
      funext i
      ext x
      simp only [PEqualNP.Outside.L_lib_25601_aux.meetP,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union]
    have hJoin (X Y : W) :
        (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
         fun i => (((X i ∪ Y i) \ P i) ∪ ((X i ∩ Y i) ∩ P i))) =
        PEqualNP.Outside.L_lib_25601_aux.joinP P X Y := by
      funext i
      ext x
      simp only [PEqualNP.Outside.L_lib_25601_aux.joinP,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union]
    have hHits (X : W) :
        (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
         (Finset.univ.filter (fun j : Fin r => X ∈ F j)).card) =
        PEqualNP.Outside.L_lib_25601_aux.hits F X := by
      unfold PEqualNP.Outside.L_lib_25601_aux.hits
      congr 1
      ext j
      simp only [Finset.mem_filter]
    simp only [hLegal,hMeet,hJoin,hHits,PEqualNP.Outside.L_lib_25601_aux.FlipClosed] <;> rfl
  simp only [hCover]
  exact PEqualNP.Outside.L_lib_25601_aux.solve w p hw hp
