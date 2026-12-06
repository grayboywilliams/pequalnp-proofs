import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26102_aux

def unpackNumeral (chunks : List ℕ) : ℕ :=
  chunks.foldl (fun v d => (v <<< 48) + d) 0



private def image (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  2 * (f (x / 2) / 2) + (f (x / 2) % 2 + x % 2) % 2

private def value (A : ℕ → Bool) (x : ℕ) : Bool :=
  A (x / 2) != (x % 2 == 1)

private def pull (A : ℕ → Bool) (f : ℕ → ℕ) (i : ℕ) : Bool :=
  value A (f i)

private theorem value_image (A : ℕ → Bool) (f : ℕ → ℕ) (x : ℕ) :
    value A (image f x) = value (pull A f) x := by
  let y := f (x / 2)
  have h₁ : (2 * (y / 2) + (y % 2 + x % 2) % 2) / 2 = y / 2 := by omega
  have h₂ : (2 * (y / 2) + (y % 2 + x % 2) % 2) % 2 =
      (y % 2 + x % 2) % 2 := by omega
  change (A ((2 * (y / 2) + (y % 2 + x % 2) % 2) / 2) !=
      ((2 * (y / 2) + (y % 2 + x % 2) % 2) % 2 == 1)) =
      ((A (y / 2) != (y % 2 == 1)) != (x % 2 == 1))
  rw [h₁,h₂]
  rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with hy | hy <;>
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx | hx <;>
    cases h : A (y / 2) <;> simp [h,hy,hx]

private def good (A : ℕ → Bool) (xs : List ℕ) : Prop :=
  ∃ p, p < xs.length ∧ ∃ q, q < xs.length ∧ value A (xs.getD p 0) ≠ value A (xs.getD q 0)

private theorem good_preimage (A : ℕ → Bool) (f : ℕ → ℕ) (xs : List ℕ)
    (h : good A (xs.map (image f))) : good (pull A f) xs := by
  obtain ⟨p,hp,q,hq,hd⟩ := h
  simp only [List.length_map] at hp hq
  have getImage (j : ℕ) (hj : j < xs.length) :
      (xs.map (image f)).getD j 0 = image f (xs.getD j 0) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getElem_map,List.getD_eq_getElem _ _ hj]
  rw [getImage p hp,getImage q hq,value_image,value_image] at hd
  exact ⟨p,hp,q,hq,hd⟩

private theorem main (Cl Cp : List (List ℕ)) (f : ℕ → ℕ)
    (minimal : ∀ c : ℕ, c < Cl.length → ∃ A : ℕ → Bool, ∀ d : ℕ,
      d < Cl.length → d ≠ c → good A (Cl.getD d []))
    (bad : ¬∃ A : ℕ → Bool, ∀ c : ℕ, c < Cp.length → good A (Cp.getD c []))
    (onto : ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < Cl.length ∧
      (Cp.getD c []).map (image f) = Cl.getD d []) :
    (∀ d : ℕ, d < Cl.length → ∃ c : ℕ, c < Cp.length ∧
      (Cp.getD c []).map (image f) = Cl.getD d []) ∧ Cl.length ≤ Cp.length := by
  classical
  have hits (d : ℕ) (hd : d < Cl.length) :
      ∃ c : ℕ, c < Cp.length ∧ (Cp.getD c []).map (image f) = Cl.getD d [] := by
    by_contra notHit
    obtain ⟨A,hA⟩ := minimal d hd
    apply bad
    refine ⟨pull A f,fun c hc => ?_⟩
    obtain ⟨i,hi,he⟩ := onto c hc
    have ne : i ≠ d := fun e => notHit ⟨c,hc,he.trans (congrArg (fun j => Cl.getD j []) e)⟩
    exact good_preimage A f _ (he.symm ▸ hA i hi ne)
  have unique (i j : Fin Cl.length) (e : Cl.getD i.val [] = Cl.getD j.val []) : i = j := by
    by_contra ne
    have nd : j.val ≠ i.val := fun e => ne (Fin.ext e.symm)
    obtain ⟨A,hA⟩ := minimal i.val i.isLt
    have g : good A (Cl.getD i.val []) := e.symm ▸ hA j.val j.isLt nd
    apply bad
    refine ⟨pull A f,fun c hc => ?_⟩
    obtain ⟨k,hk,he⟩ := onto c hc
    apply good_preimage A f _
    rw [he]
    by_cases E : k = i.val
    · simpa only [E] using g
    · exact hA k hk E
  choose c cs using fun i : Fin Cl.length => hits i.val i.isLt
  let pick (i : Fin Cl.length) : Fin Cp.length := ⟨c i,(cs i).1⟩
  have inj : Function.Injective pick := by
    intro i j h
    have e : c i = c j := congrArg Fin.val h
    apply unique
    rw [←(cs i).2,←(cs j).2,e]
  exact ⟨hits,by simpa using Fintype.card_le_of_injective pick inj⟩

def F : List (List ℕ) := [[0, 6, 10], [0, 7, 8], [0, 9, 10], [1, 2, 4], [2, 5, 8], [3, 4, 6], [3, 5, 10], [7, 8, 10]]
def deletionMasks : List ℕ := [0, 21, 24, 1, 5, 3, 7, 11]
def properMasks : List ℕ := [(unpackNumeral [6823047, 36309678707712, 447155216646, 1650676727912, 31366700204416, 92358983556231, 36309678707712, 447155216646, 1650676727912, 31366700204416, 92358983556231, 36309678707712, 447155216646, 1650676727912, 31366700204416, 92358983556231, 36309678707712, 447155216646, 1650676727912, 31366700204416, 92358983556231, 36309678707712, 447155216646, 1650676727912, 31366700204416, 92358983556231, 36309678707712]), (unpackNumeral [106404351075, 63558865708824, 217916110997570, 18159689988029, 263311698563204, 36532160535783, 45399189792024, 217916111048307, 172516909303345, 154356968198276, 36461224301733, 9079837958400, 0, 1623601, 154357799482268, 254093590367331, 9079837958622, 272395138697282, 18159679164019, 172516644115092, 181525822934115, 226995948960024, 217916110997570, 18159678081618, 163436529062020, 36283883716608]), (unpackNumeral [177340585125, 9079837958639, 136197569329614, 127117730335314, 163436529062020, 36532160535783, 27239513875224, 217916110997570, 18159676999217, 154360293334247, 62849503368357, 9079837958400, 0, 2706002, 163436529062020, 37312459110333, 63558865708841, 81718541617218, 18159679164019, 172516367020428, 108958055500899, 9079837958424, 217916111048307, 172516910385746, 163436529062020, 36283883716608]), (unpackNumeral [37474339, 207817291080637, 2455918329090, 65765138848278, 199704895428277, 177482445010337, 118034672230763, 2455918329090, 65765138825787, 228851913472976, 39296167228833, 118034672230763, 99053583035226, 24969353042112, 54477417136177, 153944928039308, 3404838571011, 190490571178157, 70415250664768, 11905660698634, 233096880337292, 3404838571011, 27213744046872, 211319034981696, 11905660698634, 233099371743956, 744103793664]), (unpackNumeral [676896, 181419591868581, 99878191590234, 236069143117834, 92499183929940, 35894565712929, 118037893357931, 44361098496, 11356441238230, 198055628035764, 36743445894176, 181419591868581, 99878191590234, 236069143174858, 103270976506461, 260196323658452, 744934265856, 244960740550110, 222504751050097, 152643149066634, 233100202892780, 182376296475813, 190703172059309, 124841076252362, 103270976506461, 260196323658452, 744934265856]), (unpackNumeral [130151324, 254020504755431, 8529597228807, 213252053600193, 267855216493043, 172516081529756, 254020504755431, 6603515104006, 1650006361601, 140926651859328, 48425857024044, 12120422886411, 6603515104006, 1650006403049, 267855226989043, 172518768505756, 254708370611431, 184623256364967, 257232518752233, 267855226989043, 172516052140032, 25794969600, 6603512217606, 1649267443201, 140737488748928, 100761600, 25794969600])]


def len (c : ℕ) : ℕ := (F.getD c []).length
def code (c p : ℕ) : ℕ := (F.getD c []).getD p 0
def var (c p : ℕ) : ℕ := code c p/2

def shape : Prop := ∀ c : Fin 8, len c.val=3 ∧
  ∀ p : Fin 3, var c.val p.val < 6 ∧
    ∀ q : Fin 3, q ≠ p → var c.val q.val ≠ var c.val p.val

theorem shape_ok : shape := by unfold shape; decide +kernel

theorem rows_distinct : ∀ c d : Fin 8,F.getD c.val []=F.getD d.val [] → c=d := by decide +kernel

theorem vars_used : ∀ v : Fin 6,∃ c : Fin 8,∃ p : Fin 3,var c.val p.val=v.val := by
  decide +kernel

theorem F_len : F.length=8 := rfl

def packBits (a : ℕ→Bool) : ℕ→ℕ
  | 0 => 0
  | n+1 => if a n then 2^n + packBits a n else packBits a n

theorem packBits_lt (a : ℕ→Bool) (n : ℕ) : packBits a n < 2^n := by
  induction n with
  | zero => simp [packBits]
  | succ n ih =>
    rw [packBits,pow_succ]
    split <;> omega

theorem packBits_apply (a : ℕ→Bool) (n i : ℕ) (hi : i<n) : (packBits a n).testBit i = a i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hn := packBits_lt a n
    by_cases h : i=n
    · subst i
      have h0 := Nat.testBit_eq_false_of_lt hn
      cases hb : a n
      · simpa [packBits,hb] using h0
      · simp [packBits,hb,Nat.testBit_two_pow_add_eq,h0]
    · have hlt : i<n := by omega
      cases hb : a n
      · simpa [packBits,hb] using ih hlt
      · simpa [packBits,hb,Nat.testBit_two_pow_add_gt hlt (packBits a n)] using ih hlt

def bitRead (a : ℕ) : ℕ→Bool := a.testBit

def distinctPair (P : ℕ→Bool) (c : ℕ) : Bool :=
  ((P 0) != (P 1)) || ((P 0) != (P 2))

theorem distinctPair_iff (P : ℕ→Bool) (c : ℕ) (hc : c<8) :
    distinctPair P c=true ↔ ∃ p<len c,∃ q<len c,P p≠P q := by
  have hl := (shape_ok ⟨c,hc⟩).1
  rw [show len c=3 from hl]
  simp only [distinctPair,Bool.or_eq_true,bne_iff_ne]
  constructor
  · rintro (h|h)
    · exact ⟨0,by decide,1,by decide,h⟩
    · exact ⟨0,by decide,2,by decide,h⟩
  · rintro ⟨p,hp,q,hq,hneq⟩
    by_contra h
    push Not at h
    interval_cases p <;> interval_cases q <;> simp_all <;> aesop

theorem F_unsat_checked : ∀ a : Fin 64,
    ∃ c : Fin 8, distinctPair (fun p => value (bitRead a.val) (code c.val p)) c.val=false := by
  decide +kernel

theorem F_bad : ¬ ∃ a : ℕ→Bool, ∀ c<F.length, good a (F.getD c []) := by
  rintro ⟨A,hA⟩
  let a : Fin 64 := ⟨packBits A 6,packBits_lt A 6⟩
  obtain ⟨c,hc⟩ := F_unsat_checked a
  obtain ⟨p,hp,q,hq,hd⟩ := hA c.val (by rw [F_len]; exact c.isLt)
  have hread (j : ℕ) (hj : j<len c.val) : value (bitRead a.val) (code c.val j) = value A (code c.val j) := by
    have hJ : j<3 := by simpa only [(shape_ok c).1] using hj
    have hv : code c.val j/2<6 := (shape_ok c).2 ⟨j,hJ⟩ |>.1
    unfold value bitRead
    rw [packBits_apply A 6 _ hv]
  have h := (distinctPair_iff (fun j => value (bitRead a.val) (code c.val j)) c.val c.isLt).mpr
    ⟨p,hp,q,hq,by rwa [hread p hp,hread q hq]⟩
  rw [hc] at h
  contradiction

theorem F_deletions_checked : ∀ (c d : Fin 8), d≠c →
    distinctPair (fun p => value (bitRead (deletionMasks.getD c.val 0)) (code d.val p)) d.val=true := by
  decide +kernel

theorem F_min : ∀ c<F.length,∃ A : ℕ→Bool,∀ d<F.length,d ≠ c → good A (F.getD d []) := by
  intro c hc
  refine ⟨bitRead (deletionMasks.getD c 0),fun d hd he => ?_⟩
  rw [F_len] at hc hd
  exact (distinctPair_iff _ _ hd).mp (F_deletions_checked ⟨c,hc⟩ ⟨d,hd⟩
    (fun h => he (congrArg Fin.val h)))

def owns (x c : ℕ) : Bool := (List.range 3).any (fun p => var c p==x)

def proper (x : ℕ) (g : ℕ→Bool) : Bool :=
  ((List.range 8).any (fun c => g c && owns x c)) &&
  ((List.range 8).any (fun c => !g c && owns x c))

def flipValue (A : ℕ→Bool) (x : ℕ) (g : ℕ→Bool) (c p : ℕ) : Bool :=
  value A (code c p) != (g c && (var c p==x))

def packedModel (x m : ℕ) : ℕ := (properMasks.getD x 0 >>> (5*m)) % 32

set_option maxRecDepth 14000 in
set_option maxHeartbeats 7000000 in
theorem no_split_checked : ∀ (x : Fin 6) (m : Fin 256), proper x.val (bitRead m.val)=true →
    ∀ c : Fin 8,
      distinctPair (flipValue (bitRead (packedModel x.val m.val)) x.val (bitRead m.val) c.val) c.val=true := by
  intro x
  fin_cases x <;> decide +kernel

theorem proper_semantic {x : ℕ} {g : ℕ→Bool}
    (h₁ : ∃ c<8, g c=true ∧ ∃ p<len c,var c p=x)
    (h₂ : ∃ c<8, g c=false ∧ ∃ p<len c,var c p=x) : proper x g=true := by
  simp only [proper,Bool.and_eq_true,List.any_eq_true,List.mem_range,owns,beq_iff_eq]
  obtain ⟨c,hc,hg,p,hp,he⟩ := h₁
  obtain ⟨d,hd,hG,q,hq,hE⟩ := h₂
  refine ⟨⟨c,hc,hg,p,?_,he⟩,⟨d,hd,by simp [hG],q,?_,hE⟩⟩
  · simpa only [(shape_ok ⟨c,hc⟩).1] using hp
  · simpa only [(shape_ok ⟨d,hd⟩).1] using hq

theorem flipped_hasModel {x : ℕ} (hx : x<6) {g : ℕ→Bool} (h : proper x g=true) :
    ∃ A : ℕ→Bool, ∀ c<8,∃ p<len c,∃ q<len c,flipValue A x g c p ≠ flipValue A x g c q := by
  let m : Fin 256 := ⟨packBits g 8,packBits_lt g 8⟩
  have hag (c : ℕ) (hc : c<8) : bitRead m.val c=g c := packBits_apply g 8 c hc
  have hp : proper x (bitRead m.val)=true := by
    simp only [proper,Bool.and_eq_true,List.any_eq_true,List.mem_range] at h ⊢
    obtain ⟨⟨p,hp,he⟩,⟨q,hq,hf⟩⟩ := h
    exact ⟨⟨p,hp,by rwa [hag p hp]⟩,⟨q,hq,by rwa [hag q hq]⟩⟩
  let A := bitRead (packedModel x m.val)
  refine ⟨A,fun c hc => ?_⟩
  have he := no_split_checked ⟨x,hx⟩ m hp ⟨c,hc⟩
  change distinctPair (flipValue A x (bitRead m.val) c) c=true at he
  obtain ⟨p,hp,q,hq,hd⟩ := (distinctPair_iff _ _ hc).mp he
  refine ⟨p,hp,q,hq,?_⟩
  simpa only [flipValue,hag c hc] using hd


def Sq (C : List (List ℕ)) : Prop :=
  (∀ c<C.length,∀ p<(C.getD c []).length,(C.getD c []).getD p 0/2<C.length) ∧
  (∀ v<C.length,∃ c<C.length,∃ p<(C.getD c []).length,(C.getD c []).getD p 0/2=v)

theorem F_shape (c : ℕ) (hc : c<F.length) :
    (len c=2 ∨ len c=3) ∧
      ∀ p<len c,var c p<6 ∧ ∀ q<p,var c q≠var c p := by
  rw [F_len] at hc
  let d : Fin 8 := ⟨c,hc⟩
  have h := shape_ok d
  have hlen : len c=3 := h.1
  refine ⟨Or.inr hlen,fun p hp => ?_⟩
  have hp' : p<3 := by rwa [hlen] at hp
  obtain ⟨hb,hd⟩ := h.2 ⟨p,hp'⟩
  refine ⟨hb,fun q hq => ?_⟩
  exact hd ⟨q,by omega⟩ (fun e => by have := congrArg Fin.val e; change q=p at this; omega)

theorem F_uses : ∀ v<6,∃ c<F.length,∃ p<len c,var c p=v := by
  intro v hv
  obtain ⟨c,p,h⟩ := vars_used ⟨v,hv⟩
  exact ⟨c.val,by rw [F_len]; exact c.isLt,p.val,by rw [(shape_ok c).1]; exact p.isLt,h⟩

theorem read_not_low (C : List ℕ) (p : ℕ) (h : p<C.length) (f : ℕ→ℕ) :
    (C.map (image f)).getD p 0 = image f (C.getD p 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h),List.getElem_map,List.getD_eq_getElem _ _ h]

theorem image_var (f : ℕ→ℕ) (l : ℕ) : image f l/2=f (l/2)/2 := by
  unfold image
  omega

theorem read_flip (A : ℕ→Bool) (f : ℕ→ℕ) (u l : ℕ) :
    value (fun v => pull A f v != (v==u)) l =
      (value A (image f l) != (l/2==u)) := by
  rw [value_image]
  exact (show ∀ a b c : Bool, ((a != b) != c)=((a != c) != b) by decide) _ _ _

theorem no_fold (C : List (List ℕ)) (f : ℕ→ℕ) (hSz : C.length≤F.length)
    (hSq : Sq C)
    (hBad : ¬∃ A : ℕ→Bool,∀ c<C.length,good A (C.getD c []))
    (hMaps : ∀ c<C.length,∃ d<F.length,(C.getD c []).map (image f)=F.getD d []) :
    False := by
  classical
  obtain ⟨hits,hLower⟩ := main F C f F_min hBad hMaps
  have hSize : C.length=8 := by rw [F_len] at hLower hSz; omega
  let L := fun c : Fin C.length => C.getD c.val []
  choose dest hDest using fun c : Fin C.length => hMaps c.val c.isLt
  let dst (c : Fin C.length) : Fin 8 := ⟨dest c,by rw [←F_len]; exact (hDest c).1⟩
  have hMaps' (c : Fin C.length) : (L c).map (image f)=F.getD (dst c).val [] := (hDest c).2
  have dst_surj : Function.Surjective dst := by
    intro d
    obtain ⟨c,hc,he⟩ := hits d.val (by rw [F_len]; exact d.isLt)
    refine ⟨⟨c,hc⟩,rows_distinct _ _ ?_⟩
    exact (hMaps' ⟨c,hc⟩).symm.trans he
  have dst_inj : Function.Injective dst :=
    ((Fintype.bijective_iff_surjective_and_card dst).mpr ⟨dst_surj,by simp [hSize]⟩).1
  have get_map (c : Fin C.length) (p : ℕ) (hp : p<(L c).length) :
      image f ((L c).getD p 0)=code (dst c).val p := by
    have he := read_not_low (L c) p hp f
    rw [hMaps' c] at he
    exact he.symm
  have lengths (c : Fin C.length) : (L c).length=len (dst c).val := by
    simpa only [List.length_map,len] using congrArg List.length (hMaps' c)
  have get_var (c : Fin C.length) (p : ℕ) (hp : p<(L c).length) :
      f ((L c).getD p 0/2)/2=var (dst c).val p := by
    have h := congrArg (fun j : ℕ => j/2) (get_map c p hp)
    rwa [image_var] at h
  have var_bound (v : Fin C.length) : f v.val/2<6 := by
    obtain ⟨c,hc,p,hp,he⟩ := hSq.2 v.val v.isLt
    have hx := get_var ⟨c,hc⟩ p hp
    have he' : (L ⟨c,hc⟩).getD p 0/2=v.val := he
    rw [he'] at hx
    rw [hx]
    exact ((F_shape _ (by rw [F_len]; exact (dst ⟨c,hc⟩).isLt)).2 p (by
      rw [←lengths ⟨c,hc⟩]; exact hp)).1
  let vp (v : Fin C.length) : Fin 6 := ⟨f v.val/2,var_bound v⟩
  have notInj : ¬Function.Injective vp := by
    intro h
    have hc := Fintype.card_le_of_injective vp h
    simpa [hSize] using hc
  obtain ⟨u,v,huv,hne⟩ := Function.not_injective_iff.mp notInj
  let x := (vp u).val
  have hvx : f v.val/2=x := congrArg Fin.val huv.symm
  let mark (d : ℕ) : Bool := decide (∃ c : Fin C.length, (dst c).val=d ∧
    ∃ p<(L c).length,(L c).getD p 0/2=u.val)
  obtain ⟨a,ha,ip,hip,hiu⟩ := hSq.2 u.val u.isLt
  obtain ⟨b,hb,iq,hiq,hiv⟩ := hSq.2 v.val v.isLt
  let ia : Fin C.length := ⟨a,ha⟩
  let ib : Fin C.length := ⟨b,hb⟩
  have hasLeft (c : Fin C.length) (p : ℕ) (hp : p<(L c).length)
      (he : (L c).getD p 0/2=u.val) : mark (dst c).val=true :=
    decide_eq_true ⟨c,rfl,p,hp,he⟩
  have same_row_unique (c : Fin C.length) (p q : ℕ) (hp : p<(L c).length) (hq : q<(L c).length)
      (he : var (dst c).val p=var (dst c).val q) : p=q := by
    have hh := shape_ok (dst c)
    have hp' : p<3 := by rwa [lengths c,hh.1] at hp
    have hq' : q<3 := by rwa [lengths c,hh.1] at hq
    by_contra hne
    exact (hh.2 ⟨q,hq'⟩).2 ⟨p,hp'⟩ (fun h => hne (congrArg Fin.val h)) he
  have hasRight (c : Fin C.length) (p : ℕ) (hp : p<(L c).length)
      (he : (L c).getD p 0/2=v.val) : mark (dst c).val=false := by
    apply decide_eq_false
    rintro ⟨d,hd,q,hq,hQu⟩
    have hc : d=c := dst_inj (Fin.ext hd)
    subst d
    have h := get_var c p hp
    have h' := get_var c q hq
    rw [he,hvx] at h
    rw [hQu] at h'
    change x=var (dst c).val q at h'
    have hP := same_row_unique c p q hp hq (h.symm.trans h')
    apply hne
    apply Fin.ext
    rw [←hQu,←he,hP]
  have markproper : proper x mark=true := by
    apply proper_semantic
    · refine ⟨(dst ia).val,(dst ia).isLt,hasLeft ia ip hip hiu,ip,by rwa [←lengths ia],?_⟩
      have h := get_var ia ip hip
      change (L ia).getD ip 0/2=u.val at hiu
      rw [hiu] at h
      exact h.symm
    · refine ⟨(dst ib).val,(dst ib).isLt,hasRight ib iq hiq hiv,iq,by rwa [←lengths ib],?_⟩
      have h := get_var ib iq hiq
      change (L ib).getD iq 0/2=v.val at hiv
      rw [hiv,hvx] at h
      exact h.symm
  obtain ⟨A,hA⟩ := flipped_hasModel (vp u).isLt markproper
  let B (w : ℕ) := pull A f w != (w==u.val)
  have flip_bit (c : Fin C.length) (p : ℕ) (hp : p<(L c).length) :
      ((L c).getD p 0/2==u.val) = (mark (dst c).val && (var (dst c).val p==x)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,Bool.and_eq_true]
    constructor
    · intro he
      have h := get_var c p hp
      rw [he] at h
      exact ⟨hasLeft c p hp he,h.symm⟩
    · rintro ⟨hm,hx⟩
      change decide _ = true at hm
      obtain ⟨d,hd,q,hq,hQu⟩ := of_decide_eq_true hm
      have hc : d=c := dst_inj (Fin.ext hd)
      subst d
      have hx' := get_var c q hq
      rw [hQu] at hx'
      have h := same_row_unique c p q hp hq (hx.trans hx')
      rwa [h]
  have equalValues (c : Fin C.length) (p : ℕ) (hp : p<(L c).length) :
      value B ((L c).getD p 0) = flipValue A x mark (dst c).val p := by
    unfold B flipValue
    rw [read_flip,get_map c p hp,flip_bit c p hp]
  apply hBad
  refine ⟨B,fun c hc => ?_⟩
  let j : Fin C.length := ⟨c,hc⟩
  obtain ⟨p,hp,q,hq,he⟩ := hA (dst j).val (dst j).isLt
  rw [←lengths j] at hp hq
  exact ⟨p,hp,q,hq,by rwa [equalValues j p hp,equalValues j q hq]⟩


theorem ordered_impossible (C : List (List ℕ)) (g : ℕ → ℕ)
    (he : C.length = F.length)
    (hMaps : ∀ c < C.length, (C.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c [])
    (hs : Sq C)
    (hb : ¬ ∃ A, ∀ c < C.length, good A (C.getD c [])) : False := by
  let f (v : ℕ) := 2 * g v
  apply no_fold C f (Nat.le_of_eq he) hs hb
  intro c hc
  refine ⟨c,he ▸ hc,?_⟩
  have map_eq (l : ℕ) : image f l = 2 * g (l / 2) + l % 2 := by
    unfold image f
    omega
  have mf : image f = fun l => 2 * g (l / 2) + l % 2 := funext map_eq
  rw [mf]
  exact hMaps c hc

end PEqualNP.Outside.L_lib_26102_aux

theorem PEqualNP.Outside.L_lib_26102 :
    ¬ (∀ (Cl : List (List ℕ)) (n : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let cutting : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F g =>
    Cp.length = F.length ∧ ∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c []
  n ≤ 6 →
  (∀ c : ℕ, c < Cl.length → (((Cl.getD c []).length = 2 ∨ (Cl.getD c []).length = 3) ∧
     (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
        (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) →
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) →
  bad Cl → minl Cl → Cl.length = n + 2 →
  ∃ (Cp : List (List ℕ)) (g : ℕ → ℕ), cutting Cp Cl g ∧ sq Cp ∧ bad Cp) := by
  intro H
  obtain ⟨C,g,⟨he,hMaps⟩,hs,hb⟩ := H L_lib_26102_aux.F 6 (by decide)
    L_lib_26102_aux.F_shape L_lib_26102_aux.F_uses L_lib_26102_aux.F_bad L_lib_26102_aux.F_min rfl
  exact L_lib_26102_aux.ordered_impossible C g he hMaps hs hb
