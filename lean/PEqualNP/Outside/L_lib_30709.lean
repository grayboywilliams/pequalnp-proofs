import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30709_aux

private abbrev Edges := Finset (Fin 7 × Fin 7)

private def edgeAt (i : Fin 21) : Fin 7 × Fin 7 :=
  (#[ (0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),
      (2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6) ][i.val]?).getD (0,1)

private theorem edge_ord :
    ∀ i, (edgeAt i).1 < (edgeAt i).2 := by decide +kernel

private theorem edge_inj : Function.Injective edgeAt := by
  change ∀ i j : Fin 21, edgeAt i=edgeAt j → i=j
  decide +kernel

private def Decode (a : ℕ) : Edges :=
  ((Finset.univ : Finset (Fin 21)).filter (fun i => a.testBit i.val = true)).image edgeAt

private theorem decode_bit (a : ℕ) (i : Fin 21) : edgeAt i ∈ Decode a ↔ a.testBit i.val = true := by
  simp only [Decode,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,h,e⟩
    exact edge_inj e ▸ h
  · intro h
    exact ⟨i,h,rfl⟩

private theorem decode_inj {a b : ℕ} (ha : a < 2^21) (hb : b < 2^21) (he : Decode a = Decode b) :
    a=b := by
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p<21
  · let i : Fin 21 := ⟨p,hp⟩
    apply Bool.eq_iff_iff.mpr
    change a.testBit i.val=true ↔ b.testBit i.val=true
    rw [← decode_bit a i, ← decode_bit b i, he]
  · have h := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 21≤p)
    rw [Nat.testBit_eq_false_of_lt (ha.trans_le h), Nat.testBit_eq_false_of_lt (hb.trans_le h)]

private def gr (ES : Edges) (u v : Fin 7) : Bool := decide ((u,v)∈ES ∨ (v,u)∈ES)
private abbrev Colours := Fin 7 → Option (Fin 3)
private abbrev Graph := Fin 7 → Fin 7 → Bool

private def free {n : ℕ} (g : Fin n → Fin n → Bool) (col : Fin n → Option (Fin 3))
    (v : Fin n) : List (Fin 3) :=
  (List.finRange 3).filter (fun k => decide (∀ w, g v w = true → col w ≠ some k))

private def deg {n : ℕ} (g : Fin n → Fin n → Bool) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => g v w = true)).card

private def place {n : ℕ} (g : Fin n → Fin n → Bool) (st : (Fin n → Option (Fin 3)) × Bool)
    (v : Fin n) : (Fin n → Option (Fin 3)) × Bool :=
  match free g st.1 v with
  | [] => (st.1,false)
  | k::_ => (Function.update st.1 v (some k),st.2)

private def badStep {n : ℕ} (g : Fin n → Fin n → Bool) (st : (Fin n → Option (Fin 3)) × Bool) :
    (Fin n → Option (Fin 3)) × Bool :=
  let key := fun col v => ((free g col v).length * n + (n - 1 - deg g v)) * n + v.val
  match List.argmin (key st.1) ((List.finRange n).filter (fun v => st.1 v = none)) with
  | none => st
  | some v => place g st v

private def badAlg {n : ℕ} (g : Fin n → Fin n → Bool) : Bool :=
  ((List.range n).foldl (fun st (_ : ℕ) => badStep g st)
    (((fun _ => none) : Fin n → Option (Fin 3)), true)).2

private def mask (a : ℕ) : ℕ := a % 2^21

private def colour (a : ℕ) (i : Fin 7) : Fin 3 :=
  Fin.ofNat 3 (a / 2^21 / 3^i.val)

private def edgeIndex (u v : Fin 7) : ℕ :=
  let T := #[#[21,0,1,2,3,4,5],#[0,21,6,7,8,9,10],#[1,6,21,11,12,13,14],
    #[2,7,11,21,15,16,17],#[3,8,12,15,21,18,19],#[4,9,13,16,18,21,20],
    #[5,10,14,17,19,20,21]]
  ((T[u.val]?.getD #[])[v.val]?).getD 21

private def raw (m : ℕ) (u v : Fin 7) : Bool := m.testBit (edgeIndex u v)

private theorem idx_edge :
    ∀ i : Fin 21, edgeIndex (edgeAt i).1 (edgeAt i).2=i.val ∧
      edgeIndex (edgeAt i).2 (edgeAt i).1=i.val := by decide +kernel

private theorem idx_cover :
    ∀ u v : Fin 7, u ≠ v → ∃ i : Fin 21, i.val = edgeIndex u v ∧
      (edgeAt i=(u,v) ∨ edgeAt i=(v,u)) := by decide +kernel

private theorem idx_diag : ∀ u : Fin 7, edgeIndex u u = 21 := by decide +kernel

private theorem raw_eq {m : ℕ} (hm : m<2^21) : raw m = gr (Decode m) := by
  funext u v
  apply Bool.eq_iff_iff.mpr
  simp only [raw,gr,decide_eq_true_eq]
  constructor
  · intro h
    by_cases he : u=v
    · subst v
      rw [idx_diag,Nat.testBit_eq_false_of_lt hm] at h
      contradiction
    · obtain ⟨i,hi,he'⟩ := idx_cover u v he
      have hM := (decode_bit m i).mpr (hi.symm ▸ h)
      exact he'.elim (fun e => Or.inl (e ▸ hM)) (fun e => Or.inr (e ▸ hM))
  · rintro (h|h)
    · obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
      have hB := (Finset.mem_filter.mp hi).2
      have hI := (idx_edge i).1
      rw [e] at hI
      exact hI.symm ▸ hB
    · obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
      have hB := (Finset.mem_filter.mp hi).2
      have hI := (idx_edge i).2
      rw [e] at hI
      exact hI.symm ▸ hB

private def encodeRow (m : ℕ) (v : Fin 7) : ℕ :=
  (List.finRange 7).foldr (fun w s => if raw m v w then 2^w.val ||| s else s) 0

private theorem row_bit (m : ℕ) (v : Fin 7) (p : ℕ) :
    (encodeRow m v).testBit p = true ↔ ∃ w : Fin 7, w.val=p ∧ raw m v w=true := by
  have h (L : List (Fin 7)) :
      (L.foldr (fun w s => if raw m v w then 2^w.val ||| s else s) 0).testBit p=true ↔
        ∃ w∈L, w.val=p ∧ raw m v w=true := by
    induction L with
    | nil => simp
    | cons w L ih =>
      rw [List.foldr_cons]
      by_cases ha : raw m v w=true
      · rw [ite_eq_left ha,Nat.testBit_lor]
        simp only [Nat.testBit_two_pow, Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
        constructor
        · rintro (hp|⟨u,hu,hp,hr⟩)
          · exact ⟨w,Or.inl rfl,hp,ha⟩
          · exact ⟨u,Or.inr hu,hp,hr⟩
        · rintro ⟨u,hu,hp,hr⟩
          rcases hu with rfl|hu
          · exact Or.inl hp
          · exact Or.inr ⟨u,hu,hp,hr⟩
      · rw [ite_eq_right ha,ih]
        constructor
        · rintro ⟨u,hu,hp,hr⟩
          exact ⟨u,List.mem_cons_of_mem _ hu,hp,hr⟩
        · rintro ⟨u,hu,hp,hr⟩
          rcases List.mem_cons.mp hu with rfl|hu
          · contradiction
          · exact ⟨u,hu,hp,hr⟩
  simpa only [encodeRow,List.mem_finRange,true_and] using h (List.finRange 7)

private theorem row_land (m : ℕ) (v : Fin 7) (s : ℕ) :
    encodeRow m v &&& s = 0 ↔ ∀ w, raw m v w=true → s.testBit w.val=false := by
  constructor
  · intro h w hw
    have hb := congrArg (fun a : ℕ => a.testBit w.val) h
    have hr := (row_bit m v w.val).mpr ⟨w,rfl,hw⟩
    simpa [Nat.testBit_land,hr] using hb
  · intro h
    apply Nat.zero_of_testBit_eq_false
    intro p
    rw [Nat.testBit_land]
    cases hp : (encodeRow m v).testBit p
    · simp
    · obtain ⟨w,rfl,hw⟩ := (row_bit m v p).mp hp
      simp [h w hw]

private abbrev Mark := Fin 3 → ℕ

private def Marks (s : Mark) (col : Colours) : Prop :=
  ∀ k w, (s k).testBit w.val = true ↔ col w = some k

private def mark (s : Mark) (k : Fin 3) (w : Fin 7) : Mark :=
  fun i => if i=k then s i ||| 2^w.val else s i

private theorem marks_update {s : Mark} {col : Colours} (hs : Marks s col)
    {w : Fin 7} (hw : col w=none) (k : Fin 3) : Marks (mark s k w) (Function.update col w (some k)) := by
  intro i u
  by_cases h : u=w
  · subst u
    by_cases he : i=k
    · subst i
      simp [mark,Nat.testBit_lor,Nat.testBit_two_pow]
    · have hn : (s i).testBit w.val ≠ true := by
        intro hh
        have e := (hs i w).mp hh
        rw [hw] at e
        contradiction
      simp [mark,he,Ne.symm he,Bool.eq_false_iff.mpr hn]
  · have hv : w.val≠u.val := fun e => h (Fin.ext e.symm)
    by_cases he : i=k
    · subst i
      simpa only [mark,ite_true,Function.update_of_ne h,Nat.testBit_lor,
        Nat.testBit_two_pow,hv,decide_false,Bool.or_false] using hs k u
    · simpa only [mark,ite_eq_right he,Function.update_of_ne h] using hs i u

private def fastFree (m : ℕ) (s : Mark) (v : Fin 7) : List (Fin 3) :=
  (List.finRange 3).filter (fun k => decide (encodeRow m v &&& s k = 0))

private theorem fast_free {m : ℕ} {s : Mark} {col : Colours} (h : Marks s col) (v : Fin 7) :
    fastFree m s v = free (raw m) col v := by
  unfold fastFree free
  congr 1
  funext k
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,row_land]
  exact forall_congr' fun w => imp_congr_right fun _ => by
    exact (Bool.eq_false_iff).trans (not_congr (h k w))

private def remaining (s : Mark) (v : Fin 7) : Bool :=
  (List.finRange 3).all (fun k => !(s k).testBit v.val)

private theorem remain {s : Mark} {col : Colours} (h : Marks s col) (v : Fin 7) :
    remaining s v = decide (col v = none) := by
  apply Bool.eq_iff_iff.mpr
  simp only [remaining,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq]
  constructor
  · intro h₁
    cases hc : col v
    · rfl
    · rename_i k
      have hv := (h k v).mpr hc
      simpa [hv] using h₁ k
  · intro h₁ k
    have hn : (s k).testBit v.val = true → False := by
      intro hv
      have he := (h k v).mp hv
      rw [h₁] at he
      contradiction
    cases hB : (s k).testBit v.val
    · rfl
    · exact (hn hB).elim

private def degreeFast (m : ℕ) (v : Fin 7) := ((List.finRange 7).filter (raw m v)).length

private theorem fast_degree (m : ℕ) (v : Fin 7) : degreeFast m v = deg (raw m) v := by
  let L := (List.finRange 7).filter (raw m v)
  have he : L.toFinset = (Finset.univ.filter fun w => raw m v w=true) := by
    ext w
    simp [L]
  have hh := List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter (raw m v))
  change L.toFinset.card = L.length at hh
  rw [he] at hh
  exact hh.symm

private def fastStep (m : ℕ) (st : Mark × Bool) : Mark × Bool :=
  let key (v : Fin 7) := ((fastFree m st.1 v).length * 7 + (7-1-degreeFast m v))*7+v.val
  match List.argmin key ((List.finRange 7).filter (remaining st.1)) with
  | none => st
  | some v =>
    match fastFree m st.1 v with
    | [] => (st.1,false)
    | k::_ => (mark st.1 k v,st.2)

private theorem fast_step (m : ℕ) (s : Mark × Bool) (t : Colours × Bool)
    (h : Marks s.1 t.1) (hf : s.2=t.2) :
    Marks (fastStep m s).1 (badStep (raw m) t).1 ∧ (fastStep m s).2=(badStep (raw m) t).2 := by
  unfold fastStep badStep
  dsimp only
  have hr : remaining s.1 = (fun v => decide (t.1 v=none)) := funext (remain h)
  rw [hr]
  simp_rw [fast_free h,fast_degree]
  let key (v : Fin 7) := ((free (raw m) t.1 v).length*7+(7-1-deg (raw m) v))*7+v.val
  let todo := (List.finRange 7).filter (fun v => t.1 v=none)
  cases he : List.argmin key todo with
  | none =>
    have he' : List.argmin (fun v : Fin 7 => ((free (raw m) t.1 v).length*7+(7-1-deg (raw m) v))*7+v.val)
        ((List.finRange 7).filter (fun v => t.1 v=none)) = none := he
    simp only [he']
    exact ⟨h,hf⟩
  | some v =>
    have he' : List.argmin (fun v : Fin 7 => ((free (raw m) t.1 v).length*7+(7-1-deg (raw m) v))*7+v.val)
        ((List.finRange 7).filter (fun v => t.1 v=none)) = some v := he
    have hm : v∈todo := List.argmin_mem (f := key) (by simp [he])
    have hun := of_decide_eq_true (List.mem_filter.mp hm).2
    simp only [he',place]
    cases hh : free (raw m) t.1 v with
    | nil => exact ⟨h,rfl⟩
    | cons k rest => exact ⟨marks_update h hun k,hf⟩

private def fast (m : ℕ) : Bool :=
  ((List.range 7).foldl (fun st (_ : ℕ) => fastStep m st) (((fun _=>0) : Mark),true)).2

private theorem fast_eq (m : ℕ) : fast m = badAlg (raw m) := by
  have invariant (L : List ℕ) (s : Mark × Bool) (t : Colours × Bool)
      (h : Marks s.1 t.1) (hf : s.2=t.2) :
      (L.foldl (fun st _ => fastStep m st) s).2 =
        (L.foldl (fun st _ => badStep (raw m) st) t).2 := by
    induction L generalizing s t with
    | nil => exact hf
    | cons a L ih =>
      obtain ⟨h',hf'⟩ := fast_step m s t h hf
      exact ih _ _ h' hf'
  exact invariant _ _ _ (by intro k w; simp) rfl

private def verify (a : ℕ) : Bool :=
  let E := raw (mask a)
  decide (∀ i j, E i j = true → colour a i ≠ colour a j) && !(fast (mask a))

-- Low 21 bits are the edge mask; the remaining bits give a base-three colouring.
private def cert : List ℕ :=
  [4479630641, 4479630889, 4492219314, 4492219764, 4492223402, 4492224108, 4492276596, 4492277170,
   4479703857, 4479704601, 4492289434, 4492289628, 4492309356, 4492310186, 4492318044, 4492318362,
   4479740713, 4479741209, 4366580913, 4366581285, 4379167666, 4379167992, 4379173798, 4379174508,
   4026875049, 4026875173, 4039461802, 4039462136, 4039463846, 4039464308, 4291140721, 4291141155,
   3951406185, 3951406371, 3724915813, 3724915875, 2422587890, 2762326762, 2649080678, 1233503450,
   1120257366, 440780366, 2649082659, 1233505369, 2762330787, 1120261205, 2422596003, 440788045,
   2510691188, 2510691576, 2850433900, 2850434296, 2498114036, 2837852908, 2686858150, 1309029596,
   2686860069, 1309031577, 2498120184, 2837859064, 1321618268, 1321618330, 4291206707, 4291206769,
   2850465202, 3951471923, 3271994985, 2762396339, 1120327253, 2837895729, 1158077969, 2422661555,
   2422661618, 2158420468, 2384912888, 1743184618, 2837897964, 2724651768, 4140229492, 3423003562,
   4253476088, 610723158, 3970360668, 3630622068, 1158079894, 440854093, 440854094, 308733582,
   4272350874, 3253135018, 421979918, 1101457174, 4159104806, 4272352793, 3253136937, 1101461013,
   4159108645, 2510755498, 3611762033, 4291239467, 3951504683, 3951504745, 2082951666, 2498187764,
   2384941560, 2762429099, 2762429162, 1818710764, 2724680440, 3460780908, 4102509490, 4253504760,
   1120359765, 1120359766, 648500630, 3932640666, 3592902066, 271013454, 4310128220, 3290912364,
   478631566, 422008590, 1101485846, 4159133478, 3932642585, 3592903985, 2422694315, 440886605,
   2498193705, 478637321, 422016269, 4159141157, 4159165987, 4159169827, 4379421432, 4379422130,
   4366850737, 4366851605, 4379436438, 4379436636, 2510887672, 2510888308, 2498308600, 3360238956,
   3360239018, 2963879284, 3869855068, 2498318836, 3347665644, 2951304052, 3857274076, 3706279318,
   3347667625, 3706281237, 4291403315, 4291403377, 2963908018, 3781801139, 3158947429, 2932460339,
   1233768025, 2951338545, 1384766993, 2422858163, 2422858226, 2158617076, 2385109496, 4253672184,
   1630135142, 2951340908, 2611602292, 3196707750, 724165850, 3857310940, 3744064760, 4140426612,
   1384768922, 441050701, 441050702, 308930190, 1214899866, 4272547498, 422176526, 4159301398,
   3140085542, 1214901785, 4272549417, 4159305237, 3140089381, 3020565914, 3020567958, 3007994521,
   3007994645, 4291467889, 4291468819, 2422907378, 3272254186, 3159008102, 2913641394, 3781862618,
   3668616534, 441099854, 3272256105, 3668618515, 3159011941, 3781866643, 2913647153, 1422573073,
   2932525657, 2932525843, 2706035285, 2706035347, 2422923667, 441115213, 2511017626, 2592807793,
   4291501595, 2083205618, 2498441716, 2385195512, 4253758200, 3159044965, 3159044966, 1667969958,
   2913678250, 2573939634, 3781899419, 3781899482, 799749340, 3744150776, 1422603612, 4102763954,
   271267406, 1252734556, 4310382188, 478885518, 422262542, 4159387414, 3140171558, 2913680169,
   2573941553, 2932558619, 2932558681, 2422956443, 441148237, 2498455833, 478898953, 422277901,
   4159402773, 4159419923, 4159431443, 4379651878, 4379660054, 4367086245, 4367086741, 2511146790,
   3612155121, 4178386471, 3725407399, 3725407461, 2083342834, 2158840308, 2498578936, 3347925740,
   2649574183, 2649574246, 1932348268, 2611825524, 4102900658, 1233997017, 1233997018, 4140649844,
   3706539414, 875384218, 3593293234, 271404622, 4310519388, 3291303532, 309153422, 1215123098,
   4272770730, 479022862, 3706543253, 3593297073, 2196595111, 328033485, 309161101, 4272778409,
   2498588837, 479032453, 3725436007, 3725436131, 2649606755, 2511212310, 2593004273, 4178451991,
   2083400178, 2158897652, 2498636280, 3272485609, 3272485610, 4140706676, 2687380390, 1894656938,
   2574134194, 1309551836, 3668847895, 3668847958, 913190236, 3631099252, 4102958514, 271461966,
   1252929116, 4310576748, 309210766, 4272828058, 3253612202, 479080206, 2687384229, 2574138033,
   2706264727, 2706264789, 2196660631, 328098509, 309226125, 4272843417, 2498654357, 479097477,
   3668880467, 2706293335, 2706293459, 2196709735, 328148171, 271526987, 2196717911, 328155851,
   271534667, 4291789411, 4291789907, 2423234659, 441427011, 2423242835, 441434691, 3700465268,
   3926957688, 3700465330, 3964706488, 3926957874, 3964706612, 2851122796, 2964371052, 3870346844,
   3983595100, 3687899636, 3914392056, 2838553324, 2951799660, 3857769692, 3971016028, 3367036558,
   3480282894, 3687901617, 3964725688, 3367038477, 3964727052, 3914396081, 3964727732, 3480286733,
   3964728972, 4040236714, 4040251022, 4027673001, 4027673869, 2964428458, 3952192811, 3952192873,
   3782325419, 3159471461, 2932984619, 894553433, 3914453496, 2763117227, 2763117290, 1819398892,
   2725368568, 1630655334, 1932645228, 2951861108, 3197227942, 724686042, 3857831132, 3744584952,
   1121047893, 1121047894, 649188758, 875681178, 3933328818, 3461469804, 1385289370, 3480344334,
   1102173974, 3140605734, 875683097, 3933330737, 2951866665, 1385295113, 3480352013, 3140613413,
   3021086362, 3021092494, 3008522649, 3008523021, 3983709850, 1913826153, 3952258331, 3914510840,
   1743958762, 2838672108, 2725425912, 3159536485, 3159536486, 1668461478, 1894953898, 2914169778,
   3782390939, 3782391002, 800240860, 3744642296, 611497302, 913487196, 3971134836, 1158854038,
   1423095388, 3423778474, 3480401678, 1102231318, 3140663078, 1894955817, 2914171697, 2933050139,
   2933050201, 2763182747, 1121112917, 3971148057, 3423791881, 3480417037, 1102246677, 3612545522,
   3914535416, 2763199210, 3159561062, 2914194346, 3782415578, 1121129814, 3933410714, 3329431118,
   3480426254, 3612547441, 3927120248, 3329433099, 3927121674, 3952290153, 3952291083, 3159568741,
   3782423691, 2914203945, 1423129865, 2933082457, 2933082891, 1121145173, 2763215499, 3933427993,
   3461569289, 2027118925, 2027118987, 3480449293, 3914559881, 3914568049, 3927150962, 3480458763,
   3927152202, 3480466699, 3480474379, 3480477963, 3914588489, 4040433446, 4040445710, 4027871653,
   4027872397, 2851376934, 3272912105, 3669273895, 3725898919, 3725898981, 3688155636, 1744095978,
   1819593452, 2838809336, 2650065703, 2650065766, 1932839788, 2612317044, 3423914922, 1234488537,
   1234488538, 611634518, 3971272028, 3631533428, 649383318, 875875738, 3933523378, 3461664364,
   3367292558, 1215614618, 3254046378, 1158991638, 2706690727, 668259541, 649387157, 3933527217,
   3367300237, 3254054057, 2838818981, 1159001221, 3725956199, 3725956323, 2650130787, 2851475214,
   3612744177, 3612744178, 1744181994, 1819679468, 2838895352, 3461749612, 2687900582, 1895177130,
   2574654386, 1310072028, 611720534, 913710428, 3971358068, 649469334, 3933609370, 3593870770,
   3329629711, 3329629774, 1253449308, 3291881068, 3424001706, 1159077654, 1914055145, 3499502863,
   2687908261, 1895184809, 668357077, 1857442447, 649484693, 3933624729, 2027315599, 2027315661,
   2838917261, 1159098757, 2706805351, 668374227, 611753043, 668385747, 1857471055, 611764563,
   3329694795, 2027372879, 2027373003, 3952574819, 3952575563, 2763493475, 1121424451, 2763505739,
   1121435971, 3021479702, 3021483790, 3008917909, 3008918157, 3870854934, 3688409588, 3273173737,
   3273173738, 1631103846, 2952309612, 2612570996, 1668852646, 1895345066, 2914560946, 725134554,
   800632028, 3858279672, 3669536023, 3669536086, 913878364, 3631787380, 1385737626, 1423486556,
   3367546510, 1215868570, 3254300330, 3197677350, 1687728869, 3726161047, 1668856485, 2914564785]

private def chunk (i : Fin 38) : List ℕ := (cert.drop (16*i.val)).take 16

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk_checks : ∀ i : Fin 38, (chunk i).all verify = true := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_flat : ((List.finRange 38).map chunk).flatten = cert := by decide +kernel

private theorem cert_ok : cert.all verify = true := by
  apply List.all_eq_true.mpr
  intro x hx
  rw [← chunk_flat] at hx
  obtain ⟨C,hC,hx⟩ := List.mem_flatten.mp hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hC
  exact List.all_eq_true.mp (chunk_checks i) x hx

private def increasing : List ℕ → Bool
  | x::y::xs => decide (x < y) && increasing (y::xs)
  | _ => true

private theorem increasing_chain (L : List ℕ) :
    increasing L = true → L.IsChain (· < ·) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases L with
    | nil => simp
    | cons y L =>
      intro h
      rw [increasing,Bool.and_eq_true,decide_eq_true_eq] at h
      exact List.isChain_cons_cons.mpr ⟨h.1,ih h.2⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert_increasing : increasing (cert.map mask) = true := by decide +kernel

private theorem cert_nodup : (cert.map mask).Nodup :=
  (List.isChain_iff_pairwise.mp (increasing_chain _ cert_increasing)).imp (fun h => ne_of_lt h)

private theorem cert_len : cert.length = 608 := by decide +kernel

private def upper : Edges := Finset.univ.filter (fun e : Fin 7 × Fin 7 => e.1<e.2)

private theorem decode_upper (a : ℕ) : Decode a ⊆ upper := by
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge_ord _⟩

private theorem lower (T : Finset Edges) (ht : ∀ E : Edges, E ⊆ upper →
    (∃ c : Fin 7 → Fin 3, ∀ i j, gr E i j = true → c i ≠ c j) → badAlg (gr E)=false → E∈T) :
    608 ≤ T.card := by
  let imgs := (cert.map mask).map Decode
  have hg : imgs.Nodup := (List.nodup_map_iff_inj_on cert_nodup).mpr fun a ha b hb h =>
    decode_inj
      (by obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha; exact Nat.mod_lt _ (by decide))
      (by obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb; exact Nat.mod_lt _ (by decide))
      h
  have hsub : imgs.toFinset ⊆ T := by
    intro E hE
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hE)
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
    have hv := List.all_eq_true.mp cert_ok d hd
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hv
    rw [fast_eq] at hv
    rw [raw_eq (m := mask d) (Nat.mod_lt d (by decide : 0<2^21))] at hv
    have hfail : badAlg (gr (Decode (mask d))) = false := by
      cases h : badAlg (gr (Decode (mask d))) <;> simp [h] at hv ⊢
    exact ht _ (decode_upper _) ⟨colour d,hv.1⟩ hfail
  have hcard := Finset.card_le_card hsub
  simpa only [List.toFinset_card_of_nodup hg,imgs,List.length_map,cert_len] using hcard

end PEqualNP.Outside.L_lib_30709_aux

theorem PEqualNP.Outside.L_lib_30709 :
    ¬ (∀ n : ℕ,
  let gr : Finset (Fin n × Fin n) → Fin n → Fin n → Bool := fun ES u v => decide ((u, v) ∈ ES ∨ (v, u) ∈ ES)
  let free : (Fin n → Fin n → Bool) → (Fin n → Option (Fin 3)) → Fin n → List (Fin 3) := fun g col v =>
    (List.finRange 3).filter (fun k => decide (∀ w, g v w = true → col w ≠ some k))
  let deg : (Fin n → Fin n → Bool) → Fin n → ℕ := fun g v => (Finset.univ.filter (fun w => g v w = true)).card
  let place : (Fin n → Fin n → Bool) → (Fin n → Option (Fin 3)) × Bool → Fin n →
      (Fin n → Option (Fin 3)) × Bool := fun g st v =>
    (match free g st.1 v with
      | [] => (st.1, false)
      | k :: _ => (Function.update st.1 v (some k), st.2))
  let run : (Fin n → Fin n → Bool) → ((Fin n → Option (Fin 3)) → Fin n → ℕ) → Bool := fun g key =>
    ((List.range n).foldl (fun (st : (Fin n → Option (Fin 3)) × Bool) (_ : ℕ) =>
      (match List.argmin (key st.1) ((List.finRange n).filter (fun v => st.1 v = none)) with
        | none => st
        | some v => place g st v)) (((fun _ => none) : Fin n → Option (Fin 3)), true)).2
  let G0 : (Fin n → Fin n → Bool) → Bool := fun g =>
    run g (fun col v => (free g col v).length * n + v.val)
  let G0deg : (Fin n → Fin n → Bool) → Bool := fun g =>
    run g (fun col v => ((free g col v).length * n + (n - 1 - deg g v)) * n + v.val)
  let SL : (Fin n → Fin n → Bool) → Bool := fun g =>
    let ord : List (Fin n) := (List.range n).foldl (fun (st : List (Fin n)) (_ : ℕ) =>
      (match List.argmin (fun v => (Finset.univ.filter (fun w => g v w = true ∧ w ∉ st)).card * n + v.val)
          ((List.finRange n).filter (fun v => v ∉ st)) with
        | none => st
        | some v => st ++ [v])) ([] : List (Fin n));
    (ord.reverse.foldl (place g) (((fun _ => none) : Fin n → Option (Fin 3)), true)).2
  let col3 : Finset (Fin n × Fin n) → Prop := fun ES =>
    ∃ c : Fin n → Fin 3, ∀ u v, gr ES u v = true → c u ≠ c v
  let good : ℕ := ((Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)).powerset.filter col3).card
  let fails : ((Fin n → Fin n → Bool) → Bool) → ℕ := fun F =>
    ((Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)).powerset.filter
      (fun ES => col3 ES ∧ F (gr ES) = false)).card;
  (n = 5 → good = 958) ∧ (n = 6 → good = 27554) ∧ (n = 7 → good = 1457047) ∧
  (n ≤ 5 → fails G0 = 0) ∧ (n = 6 → fails G0 = 164) ∧ (n = 7 → fails G0 = 30870) ∧
  (n ≤ 6 → fails G0deg = 0) ∧ (n = 7 → fails G0deg = 607) ∧
  (n = 6 → fails SL = 136) ∧ (n = 7 → fails SL = 31355)) := by
  intro h
  obtain ⟨_,_,_,_,_,_,_,hdeg,_,_⟩ := h 7
  have hc := hdeg rfl
  apply (by decide : ¬ (608 ≤ 607))
  rw [← hc]
  apply L_lib_30709_aux.lower
  intro E hE hcol hbad
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE,hcol,?_⟩
  dsimp only [L_lib_30709_aux.badAlg,L_lib_30709_aux.badStep,L_lib_30709_aux.free,
    L_lib_30709_aux.deg,L_lib_30709_aux.gr,L_lib_30709_aux.place] at hbad
  dsimp only
  convert hbad using 1
  congr 1
