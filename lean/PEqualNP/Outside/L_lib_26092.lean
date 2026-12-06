import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26092_aux

private def occurrence (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (c v : ℕ) : Prop :=
  ∃ p, p<len c ∧ lit c p / 2=v

private def score (lit : ℕ → ℕ → ℕ) (A : ℕ → Bool) (c p : ℕ) :=
  A (lit c p / 2) != (lit c p % 2 == 1)

private def good (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p, p<len c ∧ ∃ q, q<len c ∧ score lit A c p≠score lit A c q

private def certified (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ)
    (A : ℕ → Bool) (F : Finset ℕ) (c : ℕ) : Prop :=
  ∃ p, p<len c ∧ lit c p / 2∉F ∧ ∃ q, q<len c ∧ lit c q / 2∉F ∧ score lit A c p≠score lit A c q

private theorem certified_transfer {len : ℕ → ℕ} {lit : ℕ → ℕ → ℕ}
    {A B : ℕ → Bool} {F U : Finset ℕ} (hs : U ⊆ F) (hEq : ∀ v ∉ F, B v=A v) {c : ℕ}
    (h : certified len lit A F c) : certified len lit B U c := by
  obtain ⟨p,hp,hP,q,hq,hQ,hneq⟩ := h
  refine ⟨p,hp,fun h => hP (hs h),q,hq,fun h => hQ (hs h),?_⟩
  simpa only [score,hEq _ hP,hEq _ hQ] using hneq

private theorem append_values (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (M : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ v∈M, occurrence len lit (f v) v)
    (A B : ℕ → Bool) (ha : ∀ v∈M, good len lit A (f v)) :
    ∃ D : ℕ → Bool, (∀ v∉M,D v=B v) ∧ ∀ v∈M, good len lit D (f v) := by
  classical
  have build (r : ℕ) (F : Finset ℕ) (hr : F.card=r) (hFM : F ⊆ M) (C : ℕ → Bool)
      (hC : ∀ v∉M,C v=B v)
      (hF : ∀ v∈M, v∉F → certified len lit C F (f v)) :
      ∃ D : ℕ → Bool, (∀ v∉M,D v=B v) ∧ ∀ v∈M, good len lit D (f v) := by
    induction r using Nat.strong_induction_on generalizing F C with
    | ind r ih =>
      by_cases hq : ∃ v∈F, ∃ q, q<len (f v) ∧ lit (f v) q / 2∉F
      · obtain ⟨v,hv,q,hq,hQ⟩ := hq
        obtain ⟨p,hp,hP⟩ := hf v (hFM hv)
        let h : Bool := Bool.not (score lit C (f v) q != (lit (f v) p % 2 == 1))
        let C' := Function.update C v h
        have agreement (x : ℕ) (hx : x∉F) : C' x=C x := by
          have hne : x≠v := fun he => hx (by rwa [he])
          exact Function.update_of_ne hne h C
        have hnew : certified len lit C' (F.erase v) (f v) := by
          refine ⟨p,hp,by rw [hP]; simp,q,hq,fun hh => hQ (Finset.mem_of_mem_erase hh),?_⟩
          change (C' (lit (f v) p / 2) != (lit (f v) p % 2 == 1)) ≠ score lit C' (f v) q
          rw [hP,show C' v=h from Function.update_self _ _ _]
          have hEq : score lit C' (f v) q=score lit C (f v) q := by
            unfold score; rw [agreement _ hQ]
          rw [hEq]
          have hN : ∀ a b : Bool, (Bool.not (a != b) != b) ≠ a := by decide
          exact hN (score lit C (f v) q) (lit (f v) p % 2 == 1)
        apply ih (F.erase v).card (by rw [←hr]; exact Finset.card_erase_lt_of_mem hv)
          (F.erase v) rfl ((Finset.erase_subset _ _).trans hFM) C'
        · intro x hx
          exact (agreement x (fun he => hx (hFM he))).trans (hC x hx)
        · intro x hx hx'
          by_cases he : x=v
          · subst x; exact hnew
          · have hh : x∉F := fun hm => hx' (Finset.mem_erase.mpr ⟨he,hm⟩)
            exact certified_transfer (Finset.erase_subset _ _) agreement (hF x hx hh)
      · let D (v : ℕ) := if v∈F then A v else C v
        refine ⟨D,fun v hv => by simp [D,show v∉F from fun h => hv (hFM h),hC v hv],?_⟩
        intro v hv
        by_cases h : v∈F
        · obtain ⟨p,hp,q,hq',hn⟩ := ha v hv
          have hm (i : ℕ) (hi : i<len (f v)) : lit (f v) i / 2∈F :=
            Classical.byContradiction (fun hz => hq ⟨v,h,i,hi,hz⟩)
          exact ⟨p,hp,q,hq',by simpa only [score,D,if_pos (hm p hp),if_pos (hm q hq')] using hn⟩
        · have hD (v : ℕ) (hv : v∉F) : D v=C v := if_neg hv
          obtain ⟨p,hp,_,q,hq,_,hne⟩ := certified_transfer (Finset.Subset.refl F) hD (hF v hv h)
          exact ⟨p,hp,q,hq,hne⟩
  exact build M.card M rfl (by rfl) B (fun _ _ => rfl) (fun _ hv hc => (hc hv).elim)

private theorem tight_vars (U : Finset ℕ) (nb : ℕ → Finset ℕ) (hU : U.Nonempty)
    (hn : ∀ u∈U,(nb u).Nonempty) (hu : (U.biUnion nb).card ≤ U.card) :
    ∃ W : Finset ℕ, W ⊆ U ∧ W.Nonempty ∧
      W.card=(W.biUnion nb).card ∧
      ∀ S : Finset ℕ, S ⊆ W → S.card ≤ (S.biUnion nb).card := by
  classical
  let Q := U.powerset.filter (fun T => T.Nonempty ∧ (T.biUnion nb).card≤T.card)
  have hQ : Q.Nonempty := ⟨U,by simp [Q,hU,hu]⟩
  obtain ⟨W,hW,hmin⟩ := Finset.exists_min_image Q Finset.card hQ
  obtain ⟨hWU,hWN,hWnum⟩ := (show W ⊆ U ∧ W.Nonempty ∧ (W.biUnion nb).card≤W.card from by
    simpa [Q] using hW)
  have mono (A B : Finset ℕ) (h : A ⊆ B) : A.biUnion nb ⊆ B.biUnion nb := by
    intro c hc
    obtain ⟨v,hv,he⟩ := Finset.mem_biUnion.1 hc
    exact Finset.mem_biUnion.2 ⟨v,h hv,he⟩
  have strict (S : Finset ℕ) (hS : S ⊆ W) (hNe : S.Nonempty) (hcar : S.card<W.card) :
      S.card < (S.biUnion nb).card := by
    by_contra he
    have hQ' : S ∈ Q := by simp [Q,hS.trans hWU,hNe,show (S.biUnion nb).card≤S.card by omega]
    have := hmin S hQ'
    omega
  have hnb : (W.biUnion nb).Nonempty := by
    obtain ⟨v,hv⟩ := hWN
    obtain ⟨d,hd⟩ := hn v (hWU hv)
    exact ⟨d,Finset.mem_biUnion.2 ⟨v,hv,hd⟩⟩
  have hle : W.card ≤ (W.biUnion nb).card := by
    obtain ⟨v,hv⟩ := hWN
    have hF := Finset.card_erase_add_one hv
    by_cases h : (W.erase v).Nonempty
    · have hf := strict _ (Finset.erase_subset _ _) h (by omega)
      have hh := Finset.card_le_card (mono _ _ (Finset.erase_subset v W))
      omega
    · have hzero : (W.erase v).card=0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 h)
      have hp := Finset.card_pos.2 hnb
      omega
  refine ⟨W,hWU,hWN,by omega,?_⟩
  intro S hS
  by_cases hE : S=W
  · rwa [hE]
  by_cases h : S.Nonempty
  · have hcar : S.card<W.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hS,hE⟩)
    exact (strict S hS h hcar).le
  · simp [Finset.not_nonempty_iff_eq_empty.1 h]

private theorem find_matching (W : Finset ℕ) (nb : ℕ → Finset ℕ)
    (hEq : W.card=(W.biUnion nb).card)
    (hHall : ∀ S : Finset ℕ, S ⊆ W → S.card ≤ (S.biUnion nb).card) :
    ∃ f : ℕ → ℕ, (∀ v∈W,f v∈nb v) ∧ ∀ c∈W.biUnion nb, ∃ v∈W,f v=c := by
  classical
  have hh (A : Finset (↥W)) : A.card ≤ (A.biUnion (fun i : ↥W => nb i)).card := by
    have h := hHall (A.image Subtype.val) (by
      intro i hi
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hi
      exact v.property)
    rw [Finset.card_image_of_injective A Subtype.coe_injective] at h
    have he : (A.image Subtype.val).biUnion nb=A.biUnion (fun v : ↥W => nb v) := by
      ext d
      simp [Finset.mem_biUnion]
    rwa [he] at h
  obtain ⟨g,hg,hng⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun i : ↥W => nb i)).1 hh
  let I := (Finset.univ : Finset (↥W)).image g
  have hs : I ⊆ W.biUnion nb := by
    intro d hd
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.1 hd
    exact Finset.mem_biUnion.2 ⟨v,v.property,hng v⟩
  have hc : I.card=W.card := by
    simp [I,Finset.card_image_of_injective _ hg]
  have he : I=W.biUnion nb := Finset.eq_of_subset_of_card_le hs (by rw [hc,hEq])
  let f (v : ℕ) := if hv : v∈W then g ⟨v,hv⟩ else 0
  refine ⟨f,fun v hv => by rw [show f v=g ⟨v,hv⟩ from dif_pos hv]; exact hng _,?_⟩
  intro d hd
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp (he ▸ hd : d∈I)
  exact ⟨v,v.property,by simpa [f,v.property] using hv⟩


theorem meetsAtLeast (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (n m : ℕ) (U : Finset ℕ)
    (hn : ∀ v < n, ∃ c < m, occurrence len lit c v)
    (hbad : ¬ ∃ A, ∀ c < m, good len lit A c)
    (hmin : ∀ c < m, ∃ A, ∀ d < m, d≠c → good len lit A d)
    (hU : U ⊆ Finset.range n) :
    U.card ≤ ((Finset.range m).filter (fun c =>
      ∃ p ∈ Finset.range (len c), lit c p/2 ∈ U)).card := by
  classical
  let nb (v : ℕ) := (Finset.range m).filter (fun c => occurrence len lit c v)
  have eq : U.biUnion nb = (Finset.range m).filter (fun c =>
      ∃ p ∈ Finset.range (len c), lit c p/2 ∈ U) := by
    ext c
    constructor
    · intro h
      obtain ⟨v,hv,hc⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hc,⟨p,hp,he⟩⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨hc,p,Finset.mem_range.mpr hp,he.symm ▸ hv⟩
    · intro h
      obtain ⟨hc,⟨p,hp,hv⟩⟩ := Finset.mem_filter.mp h
      exact Finset.mem_biUnion.mpr ⟨_,hv,Finset.mem_filter.mpr ⟨hc,p,Finset.mem_range.mp hp,rfl⟩⟩
  rw [← eq]
  by_contra! hcut
  have hUN : U.Nonempty := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hcut)
  obtain ⟨u,hu⟩ := hUN
  let U' := U.erase u
  have hnB (v : ℕ) (hv : v∈U') : (nb v).Nonempty := by
    obtain ⟨c,hc,hoc⟩ := hn v (Finset.mem_range.mp (hU (Finset.mem_of_mem_erase hv)))
    exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc,hoc⟩⟩
  obtain ⟨c,hc,hcu⟩ := hn u (Finset.mem_range.mp (hU hu))
  have hnb : c∈U.biUnion nb := Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc,hcu⟩⟩
  have hUp : U'.Nonempty := by
    have e := Finset.card_erase_add_one hu
    have hp := Finset.card_pos.mpr ⟨c,hnb⟩
    exact Finset.card_pos.mp (by change 0<(U.erase u).card; omega)
  have ht : (U'.biUnion nb).card≤U'.card := by
    have hmono : U'.biUnion nb ⊆ U.biUnion nb := by
      intro c' hm
      obtain ⟨x,hx,hcx⟩ := Finset.mem_biUnion.mp hm
      exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_of_mem_erase hx,hcx⟩
    have hle := Finset.card_le_card hmono
    have hcard : U'.card+1=U.card := Finset.card_erase_add_one hu
    omega
  obtain ⟨W,hW,hwN,hEq,hHall⟩ := tight_vars U' nb hUp hnB ht
  obtain ⟨f,hf,hsur⟩ := find_matching W nb hEq hHall
  let J := W.biUnion nb
  have hJN : J.Nonempty := Finset.card_pos.mp (hEq ▸ Finset.card_pos.mpr hwN)
  have hJrange : J ⊆ Finset.range m := by
    intro d hd
    obtain ⟨w,hw,hdw⟩ := Finset.mem_biUnion.mp hd
    exact (Finset.mem_filter.mp hdw).1
  obtain ⟨j,hj⟩ := hJN
  obtain ⟨B,hB⟩ := hmin j (Finset.mem_range.mp (hJrange hj))
  have fOcc (v : ℕ) (hv : v∈W) : occurrence len lit (f v) v := (Finset.mem_filter.mp (hf v hv)).2
  have fIn (v : ℕ) (hv : v∈W) : f v∈J := Finset.mem_biUnion.mpr ⟨v,hv,hf v hv⟩
  by_cases hfull : J=Finset.range m
  · obtain ⟨A,hA⟩ := hmin c hc
    have ue : u∉W := fun he => (Finset.mem_erase.mp (hW he)).1 rfl
    have hcc : c∈J := hfull.symm ▸ Finset.mem_range.mpr hc
    obtain ⟨v,hv,ef⟩ := hsur c hcc
    obtain ⟨p,hp,hpu⟩ := hcu
    let N := W.erase v
    have fN (w : ℕ) (hw : w∈N) : f w≠c := by
      have hwW := Finset.mem_of_mem_erase hw
      have hcEq : Set.InjOn f {k | k∈W} := by
        have hm : Set.MapsTo f {k | k∈W} {k | k∈J} := fun k hk => fIn k hk
        have hs : Set.SurjOn f {k | k∈W} {k | k∈J} := fun k hk => by
          obtain ⟨p,hp,hq⟩ := hsur k hk
          exact ⟨p,hp,hq⟩
        let fw (k : ↥W) : ↥J := ⟨f k.val,fIn k.val k.property⟩
        have sur : Function.Surjective fw := by
          intro d
          obtain ⟨k,hk,he⟩ := hsur d.val d.property
          exact ⟨⟨k,hk⟩,Subtype.ext he⟩
        have card : Fintype.card (↥W)=Fintype.card (↥J) := by simpa using hEq
        have injective : Function.Injective fw :=
          (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq card)).mpr sur
        intro x hx y hy hxy
        have zz := injective (show fw ⟨x,hx⟩ = fw ⟨y,hy⟩ from Subtype.ext hxy)
        exact congrArg Subtype.val zz
      exact fun h => (Finset.mem_erase.mp hw).1 (hcEq hwW hv (h.trans ef.symm))
    have ha (w : ℕ) (hw : w∈N) : good len lit A (f w) :=
      hA _ (Finset.mem_range.mp (hJrange (fIn w (Finset.mem_of_mem_erase hw)))) (fN w hw)
    have hnc : v∉N := by simp [N]
    have hnu : u∉N := fun h => ue (Finset.mem_of_mem_erase h)
    obtain ⟨q,hq,hqv⟩ := fOcc v hv
    rw [ef] at hq hqv
    let t := score lit A c p
    let z := (!t) != (lit c q%2==1)
    let D := Function.update A v z
    obtain ⟨Y,hY,hYs⟩ := append_values len lit N f
      (fun w hw => fOcc w (Finset.mem_of_mem_erase hw)) A D ha
    have uv : u≠v := fun e => ue (e.symm ▸ hv)
    have vp : score lit Y c p = t := by
      unfold t
      unfold score
      rw [hpu,hY u hnu]
      unfold D
      rw [Function.update_of_ne uv]
    have vq : score lit Y c q = !t := by
      unfold score
      rw [hqv,hY v hnc]
      unfold D
      rw [Function.update_self]
      unfold z
      have law : ∀ a b : Bool, (((!a) != b) != b) = !a := by decide
      exact law _ _
    have cg : good len lit Y c := ⟨p,hp,q,hq,by rw [vp,vq]; cases t <;> decide⟩
    exact hbad ⟨Y,fun k hk => by
      have hkk : k∈J := hfull.symm ▸ Finset.mem_range.mpr hk
      obtain ⟨w,hw,e⟩ := hsur k hkk
      by_cases ew : w=v
      · subst w
        rw [ef] at e
        exact e ▸ cg
      · exact e ▸ hYs w (Finset.mem_erase.mpr ⟨ew,hw⟩)⟩
  · obtain ⟨c,hc,hout⟩ : ∃ c, c < m ∧ c∉J := by
      by_contra! hn
      exact hfull (Finset.Subset.antisymm hJrange (fun i hi => hn i (Finset.mem_range.mp hi)))
    obtain ⟨A,hA⟩ := hmin c hc
    have ag (v : ℕ) (hv : v∈W) : good len lit A (f v) :=
      hA _ (Finset.mem_range.mp (hJrange (fIn v hv))) (fun he => hout (he ▸ fIn v hv))
    obtain ⟨D,hD,hsat⟩ := append_values len lit W f fOcc A B ag
    apply hbad
    refine ⟨D,fun d hd => ?_⟩
    by_cases hin : d∈J
    · obtain ⟨v,hv,rfl⟩ := hsur d hin
      exact hsat v hv
    · have hol (p : ℕ) (hp : p<len d) : lit d p/2∉W := by
        exact fun he => hin (Finset.mem_biUnion.mpr ⟨_,he,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd,p,hp,rfl⟩⟩)
      obtain ⟨p,hp,q,hq,hh⟩ := hB d hd (fun he => hin (he ▸ hj))
      exact ⟨p,hp,q,hq,by simpa only [score,hD _ (hol p hp),hD _ (hol q hq)] using hh⟩

end PEqualNP.Outside.L_lib_26092_aux

theorem PEqualNP.Outside.L_lib_26092 :
    ∀ (Cl : List (List ℕ)) (n : ℕ) (U : Finset ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) →
  (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) →
  (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d) →
  U ⊆ Finset.range n →
  U.card ≤ ((Finset.range m).filter (fun c => ∃ p ∈ Finset.range (len c), lit c p / 2 ∈ U)).card := by
  intro Cl n U m len lit nae hn hb hm hU
  exact PEqualNP.Outside.L_lib_26092_aux.meetsAtLeast len lit n m U hn hb hm hU
