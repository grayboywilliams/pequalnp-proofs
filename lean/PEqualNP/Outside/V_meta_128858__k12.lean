import PEqualNP.Defs

-- SPDX-License-Identifier: Apache-2.0
-- Generic checker adapted from public proof V_meta_125790__k9 in pequalnp-proofs.
-- Instance data and circuit generated independently.

namespace PEqualNP.Outside.V_meta_128858__k12_aux

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

def stockWord (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem projectBuilds {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots values : List Nat} (builds : WordBuilds mask roots values) :
    WordBuilds cut (roots.map (· &&& cut)) (values.map (· &&& cut)) := by
  induction values generalizing roots with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨projectGate submask builds.1, ih builds.2⟩

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

theorem agreesAvailable {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (av : AvailableWord mask bank word) : AgreesAt i j word := by
  rcases av with rfl | rfl | h
  · simp [AgreesAt]
  · exact m
  · exact all _ h

theorem agreesGate {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (gate : GateWord mask bank word) : AgreesAt i j word := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · simp only [AgreesAt, Nat.testBit_xor] at m ⊢
    rw [m, show a.testBit i = a.testBit j from agreesAvailable m all ha]
  · subst word
    simp only [AgreesAt, Nat.testBit_and]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]
  · subst word
    simp only [AgreesAt, Nat.testBit_or]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]

theorem agreesBuilds {i j mask : Nat} {roots values : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ roots, AgreesAt i j w)
    (builds : WordBuilds mask roots values)
    (av : AvailableWord mask (values ++ roots) word) : AgreesAt i j word := by
  induction values generalizing roots with
  | nil => exact agreesAvailable m all av
  | cons v vs ih =>
    have vg := agreesGate m all builds.1
    have hc : ∀ w ∈ v :: roots, AgreesAt i j w := by
      intro w h
      rcases List.mem_cons.mp h with rfl | mem
      · exact vg
      · exact all _ mem
    apply ih hc builds.2
    rcases av with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by
        simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using h))

theorem buildsMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Nat} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

theorem buildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem gateBuildsIndex {mask : Nat} (bank values : List Nat)
    (legal : ∀ i, i < values.length →
      GateWord mask (bank ++ values.take i) (values.getD i 0)) :
    WordBuilds mask bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons v vs ih =>
    have first := legal 0 (by simp)
    have tail : ∀ i, i < vs.length →
        GateWord mask ((bank ++ [v]) ++ vs.take i) (vs.getD i 0) := by
      intro i hi
      simpa [List.take_succ_cons, List.append_assoc] using
        legal (i + 1) (by simpa using hi)
    refine ⟨by simpa using first, buildsWeaken ?_ (ih (bank ++ [v]) tail)⟩
    intro w mem
    exact Or.inr (Or.inr (by simpa [or_comm] using mem))

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Nat}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha



def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Nat}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'

theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

theorem liveAgrees {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem toNatMasked (v : BitVec rows) : Masked (fullMask rows) v.toNat := by
  unfold Masked fullMask
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Nat) : Nat → Finset (Nat) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Nat} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

theorem supplyMore {m g : Nat} {n l s} (le : n ≤ l) (h : buildable m g n s) : buildable m g l s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

abbrev maskedFlat (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m


def flatSet (m : Nat) (s : Finset (Nat)) := s.filter (maskedFlat m)
def visibleWords (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m

theorem flIns {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Nat) (s : Finset (Nat)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Nat) (s : Finset (Nat)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Nat) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

theorem flBoth {m a b : Nat} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Nat} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,supplyPool ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

theorem availableB_spec {mask : Nat} {bank : List Nat} {v : Nat} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuilds mask bank
      (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) &&
          recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: replayRecipes mask needed recipes ((w &&& mask) :: bank)
      else replayRecipes mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGate_spec (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _

theorem flatCountCard (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]

theorem buildsAppend {mask : Nat} {roots first second : List Nat}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Nat) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Nat} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

theorem boundClosesSound {state : (Nat × List Nat × List (Nat × Nat × Nat))} {bound : (Nat × List Nat × Nat × Nat)}
    (known : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := replayRecipes cut (recipeNeeded cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - flatCount cut ws < minimum then
      if (recipeStart cut stock ws).length + (fuel - flatCount cut ws) < minimum then
        if (recipeNeeded cut stock ws history).length + (fuel - flatCount cut ws) < minimum then
          (replay.length + (fuel - flatCount cut ws) < minimum) &&
            ws.all (fun w => availableB cut (replay ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuild live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableWords build supply
  have both := buildsAppend (replayRecipesBuilds cut _ history.reverse stock) built
  have hit : AvailableWord cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact availableWeaken (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega

theorem knownClosesSound {bounds : List (Nat × List Nat × Nat × Nat)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (known : Known bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask target state) :
    knownCloses target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (boundCloses target state bound || knownCloses target bounds state) = false
    rw [boundClosesSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeNot (f : (Fin rows → Bool)) : encodePoint (fun j => !f j) = ~~~encodePoint f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, encodeBit f ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
  simp [hi]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem maskBit {i : Nat} (hi : i < rows) : (fullMask rows).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelMask (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex (fullMask rows) = fullMask rows := by
  have all : (fun i => (fullMask rows).testBit (sourceIndex i).val) = fun _ => true := by
    funext i
    exact maskBit (sourceIndex i).isLt
  have bits : encodePoint (fun _ : Fin rows => true) = BitVec.allOnes rows := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp [hi]
  simp [relabel, all, pointWord, bits, fullMask]

theorem relabelNot (sourceIndex : Fin rows → Fin rows) (a : Nat) :
    relabel sourceIndex (fullMask rows ^^^ a) = fullMask rows ^^^ relabel sourceIndex a := by
  have eq : (fun i => (fullMask rows ^^^ a).testBit (sourceIndex i).val) =
      fun i => !a.testBit (sourceIndex i).val := by
    funext i
    simp [Nat.testBit_xor, maskBit (sourceIndex i).isLt]
  simp only [relabel, eq, pointWord, encodeNot, notNat]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem lowerRelabel (sourceIndex : Fin rows → Fin rows) {bank roots : List Nat}
    {src dst : Nat} {minimum : Nat}
    (old : Lower (fullMask rows) bank src minimum)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord (fullMask rows) bank (relabel sourceIndex w)) :
    Lower (fullMask rows) roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) (relabelMask sourceIndex)
    (relabelNot sourceIndex) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rw [goal]
  exact old

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem lowerRelabelMasked (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

theorem extendKnownRelabel (sourceIndex : Fin rows → Fin rows) {bounds : List (Nat × List Nat × Nat × Nat)}
    {source destination : (Nat × List Nat × Nat × Nat)} (old : Known bounds) (mem : source ∈ bounds)
    (budget : destination.2.2.1 = source.2.2.1)
    (masks : relabel sourceIndex destination.1 = source.1)
    (goal : relabel sourceIndex destination.2.2.2 = source.2.2.2)
    (supply : ∀ w ∈ destination.2.1,
      AvailableWord source.1 source.2.1 (relabel sourceIndex w)) :
    Known (destination :: bounds) := by
  apply extendKnown old
  rw [budget]
  exact lowerRelabelMasked sourceIndex (old _ mem) masks goal supply

theorem relabelToNatBound (sourceIndex : Fin rows → Fin rows) (word : Nat) :
    Masked (fullMask rows) (relabel sourceIndex word) := toNatMasked _

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

theorem kw_step (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

def KWPartition (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)

theorem liveDirected {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

namespace PackedRect

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

def full : ℕ := 22300745198530623141535718272648361505980415

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := 5445847423328601499764522166702896582657

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.bnd {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → q < 144 := h.2.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2


theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

end PackedRect

def witnessWord (w : (Nat × Nat × Nat)) : Nat := w.1

def essentialB (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    witnessWord entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    simpa [hw, AgreesAt] using h
  have agree := liveAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

theorem essentialWordsIn {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map witnessWord).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequired (List.all_eq_true.mp ok entry mem) sub live

theorem essentialLower {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (bound : minimum ≤ (witnesses.map witnessWord).toFinset.card - 1) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have card := Finset.card_le_card (essentialWordsIn ok sub live)
  have size := (liveWordSize live).2
  omega

theorem essentialLift {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : properWord cut (target &&& cut))
    (supplies : ∀ w ∈ stock, AvailableWord cut cutStock (w &&& cut))
    (known : Lower cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (flatSet cut (witnesses.map witnessWord).toFinset).card) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have subW := essentialWordsIn ok sub live
  have subFlat : flatSet cut (witnesses.map witnessWord).toFinset ⊆ flatSet cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬maskedFlat cut target := by simpa [maskedFlat, properWord] using cutProper
  obtain ⟨n, budget, built⟩ := maskedBuild live cut submask pf
  have starts : ∀ w ∈ projectedStock cut S, AvailableWord cut cutStock w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys,len,built',out⟩ := buildableWords built starts
  have lower := known ys built' out
  omega

def unpackWitnesses (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes

def DagAuto (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal


def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩

theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩

theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩

theorem mixStepLinear (move : (List (Nat × Nat) × List (Nat × Nat))) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih

def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩

theorem mixMoveLinear (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

def permuteAxes (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0

theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Nat} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩

theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Nat} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Nat} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem maskedTransfer {mask w : Nat} {select : Fin rows → Fin rows}
    (same : relabel select mask = mask) (hw : Masked mask w) :
    Masked mask (relabel select w) := by
  unfold Masked at *
  rw [← same, ← relabelAnd, hw]

theorem liveMaskedImage {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Nat} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      rw [relabelXor, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht

def dagMoveWords (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

def chartRow (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]

def chartWord (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := chartBits w chart.val

def ChartOK (goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

def chartCheck (goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : chartCheck goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b)%12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Nat).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

def dagForceWord {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Nat) (cont : Nat → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagBoundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStart mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosure mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipes mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)

theorem dagBoundClosesEq (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagKnownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]


def dagAllowedRoot (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat))) (parent token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto-1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m state.2.1

def dagPartition (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail

theorem dagPartitionLive {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same


def dagForceCache (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl

def dagHighest (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := liveAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, AgreesAt] using pair)
    simp [AgreesAt, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := liveDirected live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair

def dagLocal (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

def dagKept (ws : List Nat) (op keep x y : Nat) : List Nat :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl


def dagTagBases (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

theorem dagMask64Bit (i : Nat) : (fullMask 64).testBit i = decide (i < 64) := by
  rw [fullMask, Nat.testBit_two_pow_sub_one]

def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 64) ||| (tail <<< 64)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 64)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (64*a)) ||| (if right then 0 else 1 <<< (64*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 64 && Nat.blt n 64 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 64) :
    (dagPackWords ws).testBit (64*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 64) ||| (dagPackWords ws <<< 64)).testBit (64*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [dagMask64Bit, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 64 ≤ 64*i.succ+row := by omega
      have offset : 64*i.succ+row-64 = 64*i+row := by omega
      have past : ¬ 64*i.succ+row < 64 := by omega
      simp [crossed, offset, dagMask64Bit, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (64*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 64)).testBit (64*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 64 ≤ 64*i.succ := by omega
      have offset : 64*i.succ-64 = 64*i := by omega
      simp [crossed, offset, ih hi]

def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        dagCountSigns true full tags (fun tight =>
          let visit := fun a b op retains =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 retains (fun keep =>
                        let token := gateToken a b op keep
                        if dagTooWide n state.1 token then true else
                          let directed := dagSizeFloor n op keep == (state.1-1)+1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Nat} {ws : List Nat} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, fit, hz, tight, sep, noCut]

theorem dagInsertLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega

theorem dagKeepMem {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : dagPackedPair mask goal (dagPackWords ws) (dagLaneMarks ws.length)
      (dagOmitted a b left right) out directed pairs = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted a b left right).testBit (64*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (64*j)).testBit (64*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 64*j ≠ 64*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (64*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 64) :
      ((signal >>> j) &&& marks).testBit (64*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (64*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (64*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (dagSizeFloor state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,insertWord out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Nat).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep = (fuel-1)+1 at exactBudget
    unfold dagSizeFloor at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)

theorem dagChildAt {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem readWordMasked {mask : Nat} {ws : List Nat}
    (all : ∀ w ∈ ws, Masked mask w) (i : Nat) : Masked mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [Masked]
  | some w => exact all w (List.mem_of_getElem? h)

theorem childStateData {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : AvailableWord mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : Masked mask z := by
    apply maskedGate masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other

def DagMovesOK (mask goal : Nat) (width : Nat) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w


def dagMoves (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) : Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Nat} {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Nat} {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (dagMoveRecordOK mask goal) = true) :
    DagMovesOK mask goal width (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      dagMoveRecordSpec (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, dagAutoFromMove left right bm gm basis mm mg⟩

theorem dagLinked {mask goal : Nat} {width count : Nat} {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRef count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination,saved,hd,eq,finish.1,?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select,auto,agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))

theorem dagAllNodes {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      (dagTrace mask stock fuel forest) moves links sample tags) = true):
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart cut count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock fuel forest) moves links sample tags) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have openRoot := dagLocalOpen goalMask chartOK v (cutOpen _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := unpack data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)

def projectDAGStock (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

def dagShift (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (word : Nat) : Nat :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Nat → Nat → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (i : Nat) :
    dagShift mask move (2 ^ i) = if mask.testBit i then mixMove move (2^i) else 0 := by
  have select : 2 ^ i &&& mask = if mask.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.true_and]
      cases mask.testBit i <;> simp
    · cases h : mask.testBit i <;> simp [Nat.testBit_and, Nat.testBit_two_pow, same, h]
  rw [dagShift, select]
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [mixMoveLinear]
    simp

theorem dagShiftUniqueSpec {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {n : Nat} {occupied : Nat}
    (ok : dagShiftUnique mask move n occupied = true) :
    (∀ j < n, ∀ b, (dagShift mask move (2^j)).testBit b = true → occupied.testBit b = false) ∧
    (∀ j < n, ∀ k < n, ∀ b, (dagShift mask move (2^j)).testBit b = true →
      (dagShift mask move (2^k)).testBit b = true → j = k) := by
  induction n generalizing occupied with
  | zero => simp
  | succ n ih =>
    let col := mixMove move (2^n)
    change (if mask.testBit n then dagForceWord col (fun w =>
      Nat.beq (w &&& occupied) 0 && dagForceWord (occupied ||| w) (dagShiftUnique mask move n))
      else dagShiftUnique mask move n occupied) = true at ok
    cases active : mask.testBit n
    · simp [active,dagForceWordEq] at ok
      obtain ⟨existing,unique⟩ := ih ok
      have dead : dagShift mask move (2^n) = 0 := by simp [dagShiftBasis,active]
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · simp [same,dead] at h
        · exact existing j (by omega) b h
      · intro j hj k hk b a c
        by_cases e : j = n
        · simp [e,dead] at a
        by_cases e' : k = n
        · simp [e',dead] at c
        exact unique j (by omega) k (by omega) b a c
    · simp only [active,ite_true,dagForceWordEq,Bool.and_eq_true] at ok
      have disjoint := Nat.beq_eq.mp ok.1
      obtain ⟨existing,unique⟩ := ih ok.2
      have colEq : dagShift mask move (2^n) = col := by simp [dagShiftBasis,active,col]
      have old {j b : Nat} (hj : j < n) (h : (dagShift mask move (2^j)).testBit b = true) :
          occupied.testBit b = false ∧ col.testBit b = false := by
        simpa [Nat.testBit_or, Bool.or_eq_false_iff] using existing j hj b h
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · rw [same,colEq] at h
          have bit := congrArg (fun w => Nat.testBit w b) disjoint
          simpa [Nat.testBit_and,h] using bit
        · exact (old (by omega) h).1
      · intro j hj k hk b a c
        by_cases e : j = n
        · by_cases e' : k = n
          · exact e.trans e'.symm
          · rw [e,colEq,(old (by omega) c).2] at a
            contradiction
        by_cases e' : k = n
        · rw [e',colEq,(old (by omega) a).2] at c
          contradiction
        exact unique j (by omega) k (by omega) b a c

theorem dagShiftGates {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {width : Nat}
    (bounded : Masked (fullMask width) mask) (checked : dagShiftUnique mask move width 0 = true) :
    (∀ a b, dagShift mask move (a &&& b) = dagShift mask move a &&& dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ||| b) = dagShift mask move a ||| dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ^^^ b) = dagShift mask move a ^^^ dagShift mask move b) := by
  let f := dagShift mask move
  have lin := dagShiftLinear mask move
  have uniq {j k i : Nat} (hj : (f (2^j)).testBit i = true) (hk : (f (2^k)).testBit i = true) : j = k := by
    have within {m : Nat} (a : (f (2^m)).testBit i = true) : m < width := by
      by_contra! big
      have eq := congrArg (fun w => Nat.testBit w m) bounded
      have zero : mask.testBit m = false := by
        simpa [Masked,fullMask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
      simp [f,dagShiftBasis,zero] at a
    exact (dagShiftUniqueSpec checked).2 j (within hj) k (within hk) i hj hk
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, lin, lin, lin]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact ⟨⟨j,hj.1,h⟩,⟨j,hj.2,h⟩⟩
    · rintro ⟨⟨j,hj,q⟩,⟨k,hk,r⟩⟩
      have same := uniq q r
      subst k
      exact ⟨j,by simp [Nat.testBit_and,hj,hk],q⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [lin (a ||| b) i, Nat.testBit_or, Bool.or_eq_true, lin a i, lin b i]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ⟨j,(left | right),same⟩
      · exact Or.inl ⟨j,left,same⟩
      · exact Or.inr ⟨j,right,same⟩
    · rintro (⟨j,left,same⟩ | ⟨j,right,same⟩)
      · exact ⟨j,Or.inl left,same⟩
      · exact ⟨j,Or.inr right,same⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    have l := lin a i
    have r := lin b i
    have v := lin (a ^^^ b) i
    cases pa : (f a).testBit i <;> cases pb : (f b).testBit i
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      have disj : a.testBit j = true ∨ b.testBit j = true := by
        rw [Nat.testBit_xor] at hj
        cases aj : a.testBit j <;> cases bj : b.testBit j <;> simp [aj,bj] at hj ⊢
      rcases disj with da | db
      · have := l.mpr ⟨j,da,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this
      · have := r.mpr ⟨j,db,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := r.mp pb
      have notA : a.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := l.mpr ⟨j,yes,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this)
      exact ⟨j,by simp [Nat.testBit_xor,notA,hj],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := l.mp pa
      have notB : b.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := r.mpr ⟨j,yes,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this)
      exact ⟨j,by simp [Nat.testBit_xor,hj,notB],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      obtain ⟨a',ha,q⟩ := l.mp pa
      obtain ⟨b',hb,r⟩ := r.mp pb
      have ea := uniq h q
      have eb := uniq h r
      rw [← ea] at ha
      rw [← eb] at hb
      simp [Nat.testBit_xor,ha,hb] at hj

def dagShiftCheck (width mask goal oldMask oldGoal : Nat) (stock old : List Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableB oldMask old (dagShift mask move w))

theorem dagShiftLower {width mask goal oldMask oldGoal : Nat} {stock old : List Nat} {min : Nat}
    (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (origin : Lower oldMask old oldGoal min)
    (ok : dagShiftCheck width mask goal oldMask oldGoal stock old move = true) :
    Lower mask stock goal min := by
  simp only [dagShiftCheck,Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨bounded,unique⟩,masks⟩,goals⟩,supply⟩ := ok
  obtain ⟨andG,orG,xorG⟩ := dagShiftGates bounded unique
  have zero : dagShift mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [dagShiftLinear]
    simp
  apply lowerMap (dagShift mask move) zero masks (fun w => by rw [xorG,masks]) andG orG (suppliesOfCheck supply)
  rwa [goals]

def moveSchedule (stages : Array (List (Nat × Nat) × List (Nat × Nat))) (indices : List Nat) : (List (List (Nat × Nat) × List (Nat × Nat))) :=
  List.rec [] (fun i _ rest => stages[i]?.getD ([],[]) :: rest) indices

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

def hcsCheckPow (p : Nat → Bool) : Nat → Nat → Bool
  | 0, s => p s
  | k + 1, s => hcsCheckPow p k s && hcsCheckPow p k (s + 2 ^ k)

theorem hcsCheckPow_spec {p : Nat → Bool} {k s i : Nat}
    (h : hcsCheckPow p k s = true) (lo : s ≤ i) (hi : i < s + 2 ^ k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have e : i = s := by omega
    simpa [hcsCheckPow, e] using h
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true] at h
    by_cases hlt : i < s + 2 ^ k
    · exact ih h.1 lo hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi; omega)

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

theorem hcsEvalWord {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) 
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hev : ∀ x, C.eval (List.ofFn x) = f x) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let y : Fin n → Bool := fun k => j.testBit k.val
  have hbank : raw.map (fun v => v.getLsbD j) = List.ofFn y :=
    beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hfg : goal.getLsbD j = f y :=
    beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj : (C.wires (List.ofFn y)).getD C.output false = f y := hev y
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn y)).getD C.output false = f y at hevj
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (claim : Lower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := hcsEvalWord raw goal f hRaw hGoal C hfan hev
  have av : AvailableWord (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ t := hsz
  omega

abbrev GuidedState := Nat × List Nat × List (Nat × Nat × Nat)
abbrev GuidedBounds := List (Nat × List Nat × Nat × Nat)
abbrev GuidedLinks := Nat → Nat → Option (Nat × Nat)
abbrev GuidedChart := Option ({ rows : List Nat // rows.length = 24 })

def dagLookupFast (index data iw sb tb db kb trials : Nat) : GuidedLinks := fun i token =>
  dagForceWord (unpack index iw i) (fun entry =>
    dagForceWord (entry >>> sb) (fun start =>
      let size := unpack entry sb 0
      let width := tb + db + kb
      (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
        (fun _ next lo hi =>
          if Nat.blt lo hi then
            dagForceWord ((lo+hi)/2) (fun mid =>
              dagForceWord (unpack data width mid) (fun word =>
                dagForceWord (unpack word tb 0) (fun key =>
                  if Nat.beq token key then some (unpack (word >>> tb) db 0, word >>> (tb+db))
                  else if Nat.blt token key then next lo mid else next (mid+1) hi)))
          else none) trials) start (start+size)))

def dagGateSlot (token : Nat) : Nat :=
  let a := token / (12*64)
  let b := token / 12 % 64
  let op := token / 4 % 3
  4*b*(b-1) + 2*b + 8*a + (if Nat.beq op 2 then 0 else 4*op) + token % 4

def dagUnpackGuides (isolated falls both iw fw : Nat) (links : GuidedLinks) : GuidedLinks := fun i token =>
  match links i (if Nat.beq i 0 then token else dagGateSlot token) with
  | some (idx, 1) => some (unpack isolated 28 idx, 1)
  | some (idx, 2) => some (unpack falls 24 idx, 2)
  | some (idx, 3) =>
    let c := unpack both (iw + fw) idx
    some (unpack isolated 28 (unpack c iw 0) ||| (unpack falls 24 (c >>> iw) <<< 28), 3)
  | other => other

def dagSignAt (w p n : Nat) (sign : Bool) : Prop :=
  w.testBit p = sign ∧ w.testBit n = !sign

theorem dagBinPositive {a b p n : Nat} {d : Bool} (h : dagSignAt (binWord d a b) p n true) :
    dagSignAt a p n true ∨ dagSignAt b p n true := by
  cases d
  · by_cases ha : a.testBit n = false
    · exact Or.inl (and_cu a b p n h.1 h.2 (by simp [ha]))
    · exact Or.inr (and_cv a b p n h.1 h.2 (by cases e : a.testBit n <;> simp_all))
  · by_cases ha : a.testBit p = true
    · exact Or.inl (or_cu a b p n h.1 h.2 ha)
    · exact Or.inr (or_cv a b p n h.1 h.2 (by cases e : a.testBit p <;> simp_all))

theorem dagBinSigned {a b p n : Nat} {d sign : Bool} (h : dagSignAt (binWord d a b) p n sign) :
    dagSignAt a p n sign ∨ dagSignAt b p n sign := by
  cases sign
  · have swapped : dagSignAt (binWord d a b) n p true := ⟨h.2, h.1⟩
    rcases dagBinPositive swapped with ha | hb
    · exact Or.inl ⟨ha.2, ha.1⟩
    · exact Or.inr ⟨hb.2, hb.1⟩
  · exact dagBinPositive h

theorem dagNotSigned {mask a p n : Nat} {sign : Bool}
    (mp : mask.testBit p = true) (mn : mask.testBit n = true)
    (h : dagSignAt (mask ^^^ a) p n sign) : dagSignAt a p n (!sign) := by
  cases sign <;> cases ap : a.testBit p <;> cases an : a.testBit n <;>
    simp_all [dagSignAt, Nat.testBit_xor]

theorem dagReadOnce {mask goal k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (tight : S.card + t = k + 1) :
    ∃ sign : Nat → Bool, ∀ p n,
      mask.testBit p = true → mask.testBit n = true →
      goal.testBit p = true → goal.testBit n = false →
      ∃ w ∈ S, dagSignAt w p n (sign w) := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨_, rfl, _⟩ := live
    exact ⟨fun _ => true, fun p n _ _ hp hn => ⟨goal, by simp, hp, hn⟩⟩
  | succ k ih =>
    rcases live with ⟨u,U,a,rfl,rfl,_,hf,tail⟩ | ⟨U,a,b,d,rfl,_,_,ab,hf,tail⟩
    · let z := mask ^^^ a
      have noZ : z ∉ U := fun h => hf (Finset.mem_insert_of_mem h)
      have size := (liveWordSize tail).2
      change (insert z U).card + u ≤ k + 1 at size
      rw [Finset.card_insert_of_notMem noZ] at size
      have noA : a ∉ U := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        omega
      rw [Finset.card_insert_of_notMem noA] at tight
      obtain ⟨sign, hsign⟩ := ih tail (by
        change (insert z U).card + u = k + 1
        rw [Finset.card_insert_of_notMem noZ]
        omega)
      refine ⟨fun w => if w = a then !sign z else sign w, ?_⟩
      intro p n mp mn hp hn
      obtain ⟨w, mem, hit⟩ := hsign p n mp mn hp hn
      rcases Finset.mem_insert.mp mem with rfl | other
      · exact ⟨a, Finset.mem_insert_self .., by simpa using dagNotSigned mp mn hit⟩
      · exact ⟨w, Finset.mem_insert_of_mem other, by
          simpa [show w ≠ a from fun h => noA (h ▸ other)] using hit⟩
    · let z := binWord d a b
      have noZ : z ∉ U := fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have size := (liveWordSize tail).2
      change (insert z U).card + t ≤ k + 1 at size
      rw [Finset.card_insert_of_notMem noZ] at size
      have noB : b ∉ U := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        have := Finset.card_insert_le a U
        omega
      have noA : a ∉ insert b U := by
        intro h
        rw [Finset.insert_eq_of_mem h, Finset.card_insert_of_notMem noB] at tight
        omega
      rw [Finset.card_insert_of_notMem noA, Finset.card_insert_of_notMem noB] at tight
      obtain ⟨sign, hsign⟩ := ih tail (by
        change (insert z U).card + t = k + 1
        rw [Finset.card_insert_of_notMem noZ]
        omega)
      refine ⟨fun w => if w = a ∨ w = b then sign z else sign w, ?_⟩
      intro p n mp mn hp hn
      obtain ⟨w, mem, hit⟩ := hsign p n mp mn hp hn
      rcases Finset.mem_insert.mp mem with rfl | other
      · rcases dagBinSigned hit with ha | hb
        · exact ⟨a, Finset.mem_insert_self .., by simpa using ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), by simpa using hb⟩
      · have na : w ≠ a := fun h => noA (Finset.mem_insert_of_mem (h ▸ other))
        have nb : w ≠ b := fun h => noB (h ▸ other)
        exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem other), by simpa [na, nb] using hit⟩

def dagRises (w p n : Nat) : Bool := !w.testBit p || w.testBit n

theorem dagRisesSpec {w p n : Nat} : dagRises w p n = true ↔ (w.testBit p = true → w.testBit n = true) := by
  cases e : w.testBit p <;> simp [dagRises, e]

theorem dagBinRises {a b p n : Nat} {d : Bool} (ha : dagRises a p n = true)
    (hb : dagRises b p n = true) : dagRises (binWord d a b) p n = true := by
  apply dagRisesSpec.mpr
  cases d
  · simp only [binWord, Bool.false_eq_true, ite_false, Nat.testBit_and, Bool.and_eq_true]
    exact fun h => ⟨dagRisesSpec.mp ha h.1, dagRisesSpec.mp hb h.2⟩
  · simp only [binWord, ite_true, Nat.testBit_or, Bool.or_eq_true]
    exact fun h => h.elim (fun h => Or.inl (dagRisesSpec.mp ha h)) (fun h => Or.inr (dagRisesSpec.mp hb h))

theorem dagOneNotChain {mask goal p n q m k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (one : t ≤ 1)
    (mp : mask.testBit p = true) (mn : mask.testBit n = true)
    (mq : mask.testBit q = true) (mm : mask.testBit m = true)
    (hp : goal.testBit p = true) (hn : goal.testBit n = false)
    (hq : goal.testBit q = true) (hm : goal.testBit m = false)
    (rise : ∀ w ∈ S, dagRises w p n = true ∧ dagRises w n q = true ∧ dagRises w q m = true) : False := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨_, rfl, _⟩ := live
    have h := (rise goal (by simp)).1
    simp [dagRises, hp, hn] at h
  | succ k ih =>
    rcases live with ⟨u,U,a,rfl,rfl,_,_,tail⟩ | ⟨U,a,b,d,rfl,_,_,_,_,tail⟩
    · have eq : u = 0 := by omega
      subst u
      have fall (i j : Nat) (hi : goal.testBit i = true) (hj : goal.testBit j = false)
          (other : ∀ w ∈ U, dagRises w i j = true) :
          dagSignAt (mask ^^^ a) i j true := by
        obtain ⟨w, mem, hi', hj'⟩ := liveDirected tail hi hj
        rcases Finset.mem_insert.mp mem with rfl | mem
        · exact ⟨hi', hj'⟩
        · have e := other w mem
          simp [dagRises, hi', hj'] at e
      have f₁ := dagNotSigned (sign := true) mp mn (fall p n hp hn (fun w h =>
        (rise w (Finset.mem_insert_of_mem h)).1))
      have f₂ := dagNotSigned (sign := true) mq mm (fall q m hq hm (fun w h =>
        (rise w (Finset.mem_insert_of_mem h)).2.2))
      have e := (rise a (Finset.mem_insert_self ..)).2.1
      have an : a.testBit n = true := f₁.2
      have aq : a.testBit q = false := f₂.1
      simp [dagRises, an, aq] at e
    · apply ih tail one
      intro w mem
      rcases Finset.mem_insert.mp mem with rfl | other
      · have ha := rise a (Finset.mem_insert_self ..)
        have hb := rise b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
        exact ⟨dagBinRises ha.1 hb.1, dagBinRises ha.2.1 hb.2.1, dagBinRises ha.2.2 hb.2.2⟩
      · exact rise w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem other))

def dagRowsOK (mask goal p n q m : Nat) : Bool :=
  (mask.testBit p && mask.testBit n && mask.testBit q && mask.testBit m) &&
    (goal.testBit p && (goal.testBit n == false) && goal.testBit q && (goal.testBit m == false))

def dagIsolated (mask goal code : Nat) (ws : List Nat) : Bool :=
  let p := unpack code 6 0
  let n := unpack code 6 1
  let q := unpack code 6 2
  let m := unpack code 6 3
  let w := ws.getD (code >>> 24) 0
  dagRowsOK mask goal p n q m &&
    (w.testBit p && (w.testBit n == false) && (w.testBit q == false) && w.testBit m) &&
    ws.all (fun v => v == w || ((v.testBit p == v.testBit n) && (v.testBit q == v.testBit m)))

def dagChain (mask goal code : Nat) (ws : List Nat) : Bool :=
  let p := unpack code 6 0
  let n := unpack code 6 1
  let q := unpack code 6 2
  let m := unpack code 6 3
  dagRowsOK mask goal p n q m &&
    ws.all (fun w => dagRises w p n && dagRises w n q && dagRises w q m)

theorem dagIsolatedSound {mask goal code k t : Nat} {ws : List Nat}
    (live : LiveWord mask goal k t ws.toFinset)
    (noShare : t ≠ 0 → ws.toFinset.card + t = k + 1) :
    dagIsolated mask goal code ws = false := by
  apply Bool.eq_false_iff.mpr
  intro checked
  let p := unpack code 6 0
  let n := unpack code 6 1
  let q := unpack code 6 2
  let m := unpack code 6 3
  let w := ws.getD (code >>> 24) 0
  change (dagRowsOK mask goal p n q m &&
    (w.testBit p && (w.testBit n == false) && (w.testBit q == false) && w.testBit m) &&
    ws.all (fun v => v == w || ((v.testBit p == v.testBit n) && (v.testBit q == v.testBit m)))) = true at checked
  simp only [dagRowsOK, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨mp,mn⟩,mq⟩,mm⟩,⟨⟨⟨hp,hn⟩,hq⟩,hm⟩⟩,
    ⟨⟨⟨wp,wn⟩,wq⟩,wm⟩⟩,same⟩ := checked
  have eqs (v : Nat) (hv : v ∈ ws.toFinset) (ne : v ≠ w) :
      v.testBit p = v.testBit n ∧ v.testBit q = v.testBit m := by
    have h := List.all_eq_true.mp same v (List.mem_toFinset.mp hv)
    simpa [ne] using h
  have posNot : t ≠ 0 := by
    intro zero
    subst t
    obtain ⟨v,hv,vq,vm⟩ := liveDirected live hq hm
    by_cases h : v = w
    · rw [h, wq] at vq
      contradiction
    · have e := (eqs v hv h).2
      simp [vq, vm] at e
  obtain ⟨sign, choose⟩ := dagReadOnce live (noShare posNot)
  obtain ⟨a,ha,sa⟩ := choose p n mp mn hp hn
  obtain ⟨b,hb,sb⟩ := choose q m mq mm hq hm
  have wa : a = w := by
    by_contra ne
    have e := (eqs a ha ne).1
    cases h : sign a <;> simp [dagSignAt, h, e] at sa
  have wb : b = w := by
    by_contra ne
    have e := (eqs b hb ne).2
    cases h : sign b <;> simp [dagSignAt, h, e] at sb
  rw [wa] at sa
  rw [wb] at sb
  have clash := sa.1.trans sb.1.symm
  simp [wp,wq] at clash

theorem dagChainSound {mask goal code k t : Nat} {ws : List Nat}
    (live : LiveWord mask goal k t ws.toFinset)
    (checked : dagChain mask goal code ws = true) : ¬ t ≤ 1 := by
  intro one
  let p := unpack code 6 0
  let n := unpack code 6 1
  let q := unpack code 6 2
  let m := unpack code 6 3
  change (dagRowsOK mask goal p n q m &&
    ws.all (fun w => dagRises w p n && dagRises w n q && dagRises w q m)) = true at checked
  simp only [dagRowsOK, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,mq⟩,mm⟩,⟨⟨⟨hp,hn⟩,hq⟩,hm⟩⟩,rise⟩ := checked
  apply dagOneNotChain live one mp mn mq mm hp hn hq hm
  intro w mem
  obtain ⟨⟨a,b⟩,c⟩ := by simpa only [Bool.and_eq_true] using
    (List.all_eq_true.mp rise w (List.mem_toFinset.mp mem))
  exact ⟨a,b,c⟩

def dagSignCloses (mask goal kind code : Nat) (state : GuidedState) : Bool :=
  let fuel := state.1
  let ws := state.2.1
  if Nat.beq kind 1 then (ws.length == fuel) && dagIsolated mask goal code ws
  else if Nat.beq kind 2 then (ws.length == fuel) && dagChain mask goal code ws
  else if Nat.beq kind 3 then (ws.length + 1 == fuel) && dagChain mask goal (code >>> 28) ws &&
    dagIsolated mask goal (unpack code 28 0) ws
  else false

theorem dagSignClosesSound {mask goal kind code : Nat} {state : GuidedState}
    (viable : WordViable mask goal state) : dagSignCloses mask goal kind code state = false := by
  obtain ⟨fuel,ws,path⟩ := state
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change ws.Nodup at nd
  change LiveWord mask goal k t ws.toFinset at live
  have size := (liveWordSize live).2
  have card := List.toFinset_card_of_nodup nd
  rw [card] at size
  change k ≤ fuel at cap
  apply Bool.eq_false_iff.mpr
  intro checked
  simp only [dagSignCloses] at checked
  split at checked
  · obtain ⟨width, isolated⟩ := Bool.and_eq_true_iff.mp checked
    have wide := beq_iff_eq.mp width
    have sound := dagIsolatedSound (code := code) live (fun pos => by rw [card]; omega)
    rw [sound] at isolated
    contradiction
  · split at checked
    · obtain ⟨width, chain⟩ := Bool.and_eq_true_iff.mp checked
      have wide := beq_iff_eq.mp width
      exact dagChainSound live chain (by omega)
    · split at checked
      · obtain ⟨w, isolated⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨width, chain⟩ := Bool.and_eq_true_iff.mp w
        have wide := beq_iff_eq.mp width
        have two := dagChainSound live chain
        have sound := dagIsolatedSound (code := unpack code 28 0) live (fun _ => by rw [card]; omega)
        rw [sound] at isolated
        contradiction
      · contradiction

def dagActualLinks (entries : GuidedLinks) : GuidedLinks := fun i token =>
  match entries i token with
  | some (dst, 0) => some (dst, 0)
  | _ => none

def dagUsedBounds (bounds : GuidedBounds) (bits : Nat) : GuidedBounds :=
  List.rec (motive := fun _ => Nat → GuidedBounds) (fun _ => [])
    (fun b _ next bits => if Nat.beq (bits &&& 1) 0 then next (bits >>> 1)
                          else b :: next (bits >>> 1)) bounds bits

theorem dagUsedBoundsSub (bounds : GuidedBounds) (bits : Nat) : dagUsedBounds bounds bits ⊆ bounds := by
  induction bounds generalizing bits with
  | nil => simp [dagUsedBounds]
  | cons b tail ih =>
    intro x h
    change x ∈ (if Nat.beq (bits &&& 1) 0 then dagUsedBounds tail (bits >>> 1)
                else b :: dagUsedBounds tail (bits >>> 1)) at h
    split at h
    · exact List.mem_cons_of_mem _ (ih _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ h)

theorem dagUsedBoundsSound {mask goal bits : Nat} {bounds : GuidedBounds} {state : GuidedState}
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask goal state) :
    dagKnownCloses goal (dagUsedBounds bounds bits) state = false := by
  rw [dagKnownClosesEq]
  exact knownClosesSound (fun b h => known b (dagUsedBoundsSub bounds bits h))
    (fun b h => submasks b (dagUsedBoundsSub bounds bits h)) viable

def dagGuidedRef (mask goal count : Nat) (states : Nat → Option GuidedState)
    (entries : GuidedLinks) (i token : Nat) (state : GuidedState) : Bool :=
  match entries i token with
  | some (dst, 0) => dagRef count states #[] (fun _ _ => some (dst, 0)) i token state
  | some (code, kind) => dagForceWord code (fun concrete => dagSignCloses mask goal kind concrete state)
  | _ => false

theorem dagGuidedLink {mask goal count i token : Nat}
    {states : Nat → Option GuidedState} {entries : GuidedLinks} {state : GuidedState}
    (viable : WordViable mask goal state)
    (ok : dagGuidedRef mask goal count states entries i token state = true) :
    dagRef count states #[] (dagActualLinks entries) i token state = true := by
  cases e : entries i token with
  | none => simp [dagGuidedRef, e] at ok
  | some entry =>
    obtain ⟨code, kind⟩ := entry
    cases kind with
    | zero => simpa [dagGuidedRef, dagRef, dagActualLinks, e] using ok
    | succ kind => simp [dagGuidedRef, e, dagForceWordEq, dagSignClosesSound viable] at ok

def dagForceHistory (history : List (Nat × Nat × Nat))
    (use : List (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun step _ next k =>
      dagForceWord step.1 (fun z => dagForceWord step.2.1 (fun x => dagForceWord step.2.2 (fun y =>
        next (fun tail => k ((z,x,y)::tail)))))) history) use

theorem dagForceHistoryEq (history : List (Nat × Nat × Nat))
    (use : List (Nat × Nat × Nat) → Bool) : dagForceHistory history use = use history := by
  induction history generalizing use with
  | nil => rfl
  | cons step tail ih =>
    obtain ⟨z,x,y⟩ := step
    change dagForceWord z (fun a => dagForceWord x (fun b => dagForceWord y (fun c =>
      dagForceHistory tail (fun rest => use ((a,b,c)::rest))))) = _
    simp only [dagForceWordEq, ih]

def dagGuidedNode (mask goal count : Nat) (chart : GuidedChart) (bounds : GuidedBounds)
    (states : Nat → Option GuidedState) (entries : GuidedLinks) (active : Nat → Nat)
    (sample : Nat × Nat) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagForceHistory history (fun recipes =>
        dagStateOK mask forced && dagCheckChildren mask goal chart (dagKnownCloses goal (dagUsedBounds bounds (active i)))
          (dagGuidedRef mask goal count states entries (i+1)) (fuel, forced, recipes) sample (tags i)))

theorem dagGuidedAll {mask goal width count : Nat} {chart : GuidedChart} {bounds : GuidedBounds}
    {states : Nat → Option GuidedState} {entries : GuidedLinks} {active : Nat → Nat} {sample : Nat × Nat}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (verified : treeBlock 0 count (dagGuidedNode mask goal count chart bounds states entries active sample tags) = true) :
    ∀ cap i saved, i < count → states i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  have autos : DagMovesOK mask goal width #[] := by intro i m h; simp at h
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining,words,history⟩
    let s : GuidedState := (remaining,words,history)
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagGuidedNode mask goal count chart bounds states entries active sample tags i = true at checked
    simp only [dagGuidedNode, stateEq, dagForceWordsEq, dagForceHistoryEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := checked.2
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    rcases wordProgress scanned.1.1 viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using scanned.1.2
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have accepted := dagChildAt checked.2 ha legal eval goalMask cv nd
      (dagLocalOpen goalMask chartOK cv (dagUsedBoundsSound known submasks cv))
    have r := dagGuidedLink cv accepted
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ := dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerGuided {mask goal width fuel count : Nat} {stock : List Nat} {chart : GuidedChart}
    {states : Nat → Option GuidedState} {entries : GuidedLinks} {active : Nat → Nat}
    {sample : Nat × Nat} {tags : Nat → List (Nat × Nat)}
    {bounds : GuidedBounds} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask) (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count states #[] (dagActualLinks entries) 0) stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagGuidedNode mask goal count chart bounds states entries active sample tags) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have v : WordViable mask goal state := ⟨(rootWordSublist stock token).nodup stockNd,k,t,fits,still⟩
  have closed : dagKnownCloses goal bounds state = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks v
  have openRoot := dagLocalOpen goalMask chartOK v closed
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count states #[] (dagActualLinks entries) 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  have autos : DagMovesOK mask goal width #[] := by intro i m h; simp at h
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact dagGuidedAll maskBounds goalMask chartOK known submasks nodeCheck fuel i s hi restore cap k t fits plan

theorem dagCutsSubset {mask : Nat} {bs : List (Nat × List Nat × Nat × Nat)}
    (h : bs.all (fun b => mask &&& b.1 == b.1) = true) :
    ∀ b ∈ bs, mask &&& b.1 = b.1 :=
  fun b hb => beq_iff_eq.mp (List.all_eq_true.mp h b hb)

def sBase : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def sGoal : Nat := 0xfffffdf533a031f5

def s0Mask : Nat := 0x5050505
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [1, 3, 4]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0StockWords, 5, s0Goal)
def s0Witnesses := unpackWitnesses s0StockWords [4106, 263178, 524304]
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : Nat × Nat := (0x30120c02810100c068100a00040301001048040a, 9)
def s0Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x228241804182821282418 0x688400698402 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b939554110007 4 3 5 2 2 3) (i - 0) t)
def s0Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s0Tags := dagTraceTags s0Mask 9 (dagTagBases s0StockWords 0x693e803 0x5b963b3 9) 4 s0Data
def s0States := dagTrace s0Mask s0StockWords 4 s0Data
def s0Active : Nat → Nat := fun i => unpack 0x0 1 i
def s0Check := dagGuidedNode s0Mask s0Goal 1 s0Chart s0Cuts s0States s0Links s0Active s0Sample s0Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 1 s0States #[] (dagActualLinks s0Links) 0) s0StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 1 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Blocks : treeBlock 0 1 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s1Mask : Nat := 0x3000300030003
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 4, 5]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1StockWords, 4, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [1, 262160, 548880]
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s1Sample : Nat × Nat := (0x180846011188846010000400001188444021, 8)
def s1Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s1Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s1Tags := dagTraceTags s1Mask 8 (dagTagBases s1StockWords 0xf3f222 0xa15ae7 8) 3 s1Data
def s1States := dagTrace s1Mask s1StockWords 3 s1Data
def s1Active : Nat → Nat := fun i => unpack 0x0 1 i
def s1Check := dagGuidedNode s1Mask s1Goal 1 s1Chart s1Cuts s1States s1Links s1Active s1Sample s1Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 1 s1States #[] (dagActualLinks s1Links) 0) s1StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 1 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Blocks : treeBlock 0 1 s1Check = true := s1Block0
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s2Mask : Nat := 0x3030303
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 3, 4]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2StockWords, 4, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [1, 274448, 524304]
def s2Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x30003, 0), (0x3000300, 24)], [])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 4 :=
  dagShiftLower (width := 64) s2Move s1Stock (by decide +kernel)

def s3Mask : Nat := 0xc0c0c0c0
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 3, 4]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3StockWords, 4, s3Goal)
def s3Witnesses := unpackWitnesses s3StockWords [11798, 265230, 527382]
def s3Cuts : List (Nat × List Nat × Nat × Nat) := []
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s3Sample : Nat × Nat := (0x38580c0e0b8782e0f030582e160383c2e1f, 8)
def s3Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s3Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s3Tags := dagTraceTags s3Mask 8 (dagTagBases s3StockWords 0x3500b7 0xad7313 8) 3 s3Data
def s3States := dagTrace s3Mask s3StockWords 3 s3Data
def s3Active : Nat → Nat := fun i => unpack 0x0 1 i
def s3Check := dagGuidedNode s3Mask s3Goal 1 s3Chart s3Cuts s3States s3Links s3Active s3Sample s3Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 1 s3States #[] (dagActualLinks s3Links) 0) s3StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 1 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Blocks : treeBlock 0 1 s3Check = true := s3Block0
theorem s3Known : Known s3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s3Known _ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s4Mask : Nat := 0xf000f00
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 4]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4StockWords, 4, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [4105, 266250, 537097]
def s4Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x8000400, 4), (0x200, 13), (0x800, 19)], [(0x1000000, 17), (0x4000000, 11), (0x2000100, 2)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 4 :=
  dagShiftLower (width := 64) s4Move s3Stock (by decide +kernel)

def s5Mask : Nat := 0xf0f0f0f
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 3, 4]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5StockWords, 7, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [1, 266250, 525322, 786448]
def s5Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s2Fact, s4Fact]
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s5Sample : Nat × Nat := (0x321a0c84c320b0c04430090400404010c804301a0c86c100a0402404120c8443209010280403, 17)
def s5Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x1418282025948232824180418282348225922824181282418 0x6d90406d92486d90422482826d8040 0x6d2240 3 3 (fun i t =>
  (dagLookupFast 0x931801 0x76cdc18e3370ed4c536e24db9a5b2500f 8 4 6 3 2 4) (i - 0) t)
def s5Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 13 0x24b201e (i - 0)
def s5Tags := dagTraceTags s5Mask 17 (dagTagBases s5StockWords 0xf9c67efb00827c28c 0xd0cc5479b83a6fead 17) 6 s5Data
def s5States := dagTrace s5Mask s5StockWords 6 s5Data
def s5Active : Nat → Nat := fun i => unpack 0xf 3 i
def s5Check := dagGuidedNode s5Mask s5Goal 2 s5Chart s5Cuts s5States s5Links s5Active s5Sample s5Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 2 s5States #[] (dagActualLinks s5Links) 0) s5StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 2 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Blocks : treeBlock 0 2 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s2Stock) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 7 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s5Known _ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s6Mask : Nat := 0x330033
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 2, 4]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6StockWords, 4, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [1, 264705, 524304]
def s6Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x20001, 0), (0x100000, 13), (0x2, 15), (0x200010, 28), (0x20, 43)], [(0x10000, 15)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 4 :=
  dagShiftLower (width := 64) s6Move s1Stock (by decide +kernel)

def s7Mask : Nat := 0x33003300330033
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 2, 4, 5]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7StockWords, 6, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [1, 264705, 524304, 811024]
def s7Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s1Fact]
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s7Sample : Nat × Nat := (0x180440a21028500a111a05062211288462110a8502a11100840814, 12)
def s7Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x10405150515040 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x31 0x7c400f 3 2 5 1 2 2) (i - 0) t)
def s7Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 5 0x1e (i - 0)
def s7Tags := dagTraceTags s7Mask 12 (dagTagBases s7StockWords 0x8f28dc7ad77c 0x462b9d289d76 12) 5 s7Data
def s7States := dagTrace s7Mask s7StockWords 5 s7Data
def s7Active : Nat → Nat := fun i => unpack 0x3 2 i
def s7Check := dagGuidedNode s7Mask s7Goal 1 s7Chart s7Cuts s7States s7Links s7Active s7Sample s7Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s7Witnesses (dagRef 1 s7States #[] (dagActualLinks s7Links) 0) s7StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block0 : treeBlock 0 1 s7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Blocks : treeBlock 0 1 s7Check = true := s7Block0
theorem s7Known : Known s7Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s6Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 6 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s7Known _ s7Roots s7Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s8Mask : Nat := 0x33333333
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 2, 3, 4]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8StockWords, 6, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [1, 264705, 536592, 786448]
def s8Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x330033, 0), (0x33003300, 24)], [])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 6 :=
  dagShiftLower (width := 64) s8Move s7Stock (by decide +kernel)

def s9Mask : Nat := 0xffffffff
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 2, 3, 4]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9StockWords, 9, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [1, 266250, 526849, 787466, 1048592]
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s8Fact]
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s9Sample : Nat × Nat := (0x381a0e058380e0c87c301e0c0502e1e0b86c2e0f0b80c2a160a84c2a10068381a0b06078100a038380e0b030500c12030280c0302040080e0e86c3a0f0e07c30110c0402e120687c1814060240e1f038580e13028500a11028243a1e01048040a00040301a0a87c180e0c86c2a110383c0e030b87c1a0f0e0500c0e0100c32110e0783a1f040242e160b84c2a14068240c160c8240814, 67)
def s9Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x25958657d741810c259704187d71418386224851520c2515251524815152480515248338641815150c205970c21248515024851537d7418558625910c251500c259747d7418 0x3cd2593c50427c50483c70c24592487c50423882595822887984027984153c50407cd2487c5040798400 0x6bb0d65a74ba0ceb65aa90866230944820118884200 5 4 (fun i t =>
  (dagLookupFast 0x9ef80f66d4cd444250031001 0x5d679584d3f8ca671d6c34cfd73bde7189b4c4d90bd8299096415759e56134f611d8434cfd73bdc7189b4c4f391602f58a44257854d678d84b5d2d3e14a43f90ed337ced91a54485181d401759df613574d4d247410d737dcd91ad5aa76a0402c10a596163656812195767658555d553551d23f40ed5b7d6d952dd4a14a550874910429389d164358cd5f353cd1f2bfc8ef3b70adb32d08a31a5c48418ac227001020001f 12 5 7 5 2 5) (i - 0) t)
def s9Data : Nat → Nat × Nat := fun i =>
  decodeNode 2 14 0x30e192c4c993144c52008407c (i - 0)
def s9Tags := dagTraceTags s9Mask 67 (dagTagBases s9StockWords 0x7ffc003f0046ca772fc07807dc08b0cf15c7feffe7ff0dfcdf40f01f808e181cc3209ff30319fc2fc57a 0x6f9c8cafdf6eca775bb87e4f161af5a714fd4aa163690cbcd57efdfbbcce3bdedb208e9113cb582fcdaa 67) 8 s9Data
def s9States := dagTrace s9Mask s9StockWords 8 s9Data
def s9Active : Nat → Nat := fun i => unpack 0x3fdf 2 i
def s9Check := dagGuidedNode s9Mask s9Goal 7 s9Chart s9Cuts s9States s9Links s9Active s9Sample s9Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 7 s9States #[] (dagActualLinks s9Links) 0) s9StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 7 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Blocks : treeBlock 0 7 s9Check = true := s9Block0
theorem s9Known : Known s9Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 9 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s10Mask : Nat := 0x505050505050505
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [1, 3, 4, 5]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10StockWords, 6, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [4106, 263178, 524304, 807946]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 6 := by
  apply essentialLift (witnesses := s10Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel

def s11Mask : Nat := 0xcccc
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 2, 3]
def s11Fact : Nat × List Nat × Nat × Nat := (s11Mask, s11StockWords, 4, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [1027, 265731, 525322]
def s11Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x4040, 1), (0x404, 4), (0x8080, 16), (0x808, 19)], [])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 4 :=
  dagShiftLower (width := 64) s11Move s3Stock (by decide +kernel)

def s12Mask : Nat := 0xc0c00000c0c
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 3, 5]
def s12Fact : Nat × List Nat × Nat × Nat := (s12Mask, s12StockWords, 4, s12Goal)
def s12Witnesses := unpackWitnesses s12StockWords [1027, 263178, 545802]
def s12Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0xc0000000c00, 6)], [(0xc0000000c, 2)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 4 :=
  dagShiftLower (width := 64) s12Move s1Stock (by decide +kernel)

def s13Mask : Nat := 0x888800008888
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [2, 3, 5]
def s13Fact : Nat × List Nat × Nat × Nat := (s13Mask, s13StockWords, 4, s13Goal)
def s13Witnesses := unpackWitnesses s13StockWords [3587, 265743, 546315]
def s13Cuts : List (Nat × List Nat × Nat × Nat) := []
def s13Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s13Sample : Nat × Nat := (0x56231583c560b1383c0e031783c0e0b1388c0e0f, 9)
def s13Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s13Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s13Tags := dagTraceTags s13Mask 9 (dagTagBases s13StockWords 0x7ab903f 0x409daa9 9) 3 s13Data
def s13States := dagTrace s13Mask s13StockWords 3 s13Data
def s13Active : Nat → Nat := fun i => unpack 0x0 1 i
def s13Check := dagGuidedNode s13Mask s13Goal 1 s13Chart s13Cuts s13States s13Links s13Active s13Sample s13Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Roots : dagCheckRoots s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s13Witnesses (dagRef 1 s13States #[] (dagActualLinks s13Links) 0) s13StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block0 : treeBlock 0 1 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Blocks : treeBlock 0 1 s13Check = true := s13Block0
theorem s13Known : Known s13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s13Known _ s13Roots s13Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s13StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s14Mask : Nat := 0xcccc0000cccc
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 2, 3, 5]
def s14Fact : Nat × List Nat × Nat × Nat := (s14Mask, s14StockWords, 6, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [1027, 265731, 525322, 807946]
def s14Cuts : List (Nat × List Nat × Nat × Nat) := [s11Fact, s12Fact, s13Fact]
def s14Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s14Sample : Nat × Nat := (0x1703c560f1383c4c23038380e0b0380c04031703856231582c5e0f030384e231108c0e0f, 16)
def s14Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x8eb3c7 0x3c70c2 0x0 1 1 (fun i t =>
  (dagLookupFast 0x31 0x5c9a0f 3 2 5 1 2 2) (i - 0) t)
def s14Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 5 0x1e (i - 0)
def s14Tags := dagTraceTags s14Mask 16 (dagTagBases s14StockWords 0xf0f6c0f0be9d6e75 0x1046ecb9e899f777 16) 5 s14Data
def s14States := dagTrace s14Mask s14StockWords 5 s14Data
def s14Active : Nat → Nat := fun i => unpack 0x7 3 i
def s14Check := dagGuidedNode s14Mask s14Goal 1 s14Chart s14Cuts s14States s14Links s14Active s14Sample s14Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Roots : dagCheckRoots s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) s14Witnesses (dagRef 1 s14States #[] (dagActualLinks s14Links) 0) s14StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block0 : treeBlock 0 1 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Blocks : treeBlock 0 1 s14Check = true := s14Block0
theorem s14Known : Known s14Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s13Stock) s12Stock) s11Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 6 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s14Known _ s14Roots s14Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s14StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s15Mask : Nat := 0xf000f000f000f00
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 1, 4, 5]
def s15Fact : Nat × List Nat × Nat × Nat := (s15Mask, s15StockWords, 6, s15Goal)
def s15Witnesses := unpackWitnesses s15StockWords [4105, 266250, 537097, 807946]
def s15Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0xc0000000c00, 0)], [(0x300000003000000, 18), (0xc0000000c000000, 12), (0x30000000300, 6)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 6 :=
  dagShiftLower (width := 64) s15Move s14Stock (by decide +kernel)

def s16Mask : Nat := 0xf0f0f0f0f0f0f0f
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 1, 3, 4, 5]
def s16Fact : Nat × List Nat × Nat × Nat := (s16Mask, s16StockWords, 9, s16Goal)
def s16Witnesses := unpackWitnesses s16StockWords [1, 266250, 525322, 786448, 1070090]
def s16Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s10Fact, s15Fact]
def s16Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s16Sample : Nat × Nat := (0x1d86876131d02c740a1c88464131888c62131506850211402844211102840100c84c32100c028102900028760b1d06c721b1c06860291586c561a15824320b0c048300b0406810101986c641a1588450090c8a4321a0c06c30090c0446229150a4540b1508c64121984c32091c0a464231888440210100c60100402404121d06866231502862111d86c321b0402830100c0687229000403211158a4560b1588c040a1108c5029, 74)
def s16Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x42828eb241828236d9a6b22594820259482086b6d90a6b6d9048225926d9a6b16d986b4282418141828216d9a6b22828eb06d9a6b12824180418282348225932828eb448225922824183282418 0x8eb2596d90486d9042459248a6b0426d82486d80406d8042a6b0c22882594822886984026d9040 0xc55b2888092c11caa7431808a24018080200 5 4 (fun i t =>
  (dagLookupFast 0xfbfe8f7664abeb61e5ebfc678bd15a1cf3263e80f001 0x6b4504d57250c6411424454d96b05a8101c404900e4029008400da365ac101cded98b114c19a1567761c566d593563f30a562468354df7b64ad52b14ab74ac4a7759c4a6f28a627189a644988a5a0d8b660c17ac5c7d20d48292035adc536dcc252ddaad1295297424442c48a4427688c8015d8433904a43190be40e92b644c1120406500a4021037d8d91b142b73ac4295021d67110fd43810a402503654714964229036547149642290b70ad93a94c950a1427421c505d313423f48a8c17404420738040d929c4839037ccd91b142b5029ca71117c85900b042873718db1b1c2b7029c2941a41673117105838b0c2b009020001f 11 4 7 5 2 4) (i - 0) t)
def s16Data : Nat → Nat × Nat := fun i =>
  decodeNode 4 16 0x92d100dd92c1620192c9314931a13151314192c4620402a13142008101f0 (i - 0)
def s16Tags := dagTraceTags s16Mask 74 (dagTagBases s16StockWords 0x3fff07f83c1fbd3e13bff039f1ccfc7e4ddd03e38f7bfcfee60abf79f49818e0e03e49e80fb2c0c53c2b10c817178 0x29410400a1a3c1012bc5870ecbc686059db02c2a3ffdb7dc60abb35f7aabedec61e49ee879bd4976d2efefe9717b 74) 8 s16Data
def s16States := dagTrace s16Mask s16StockWords 8 s16Data
def s16Active : Nat → Nat := fun i => unpack 0x1fff6ffdbaff 3 i
def s16Check := dagGuidedNode s16Mask s16Goal 15 s16Chart s16Cuts s16States s16Links s16Active s16Sample s16Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Roots : dagCheckRoots s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) s16Witnesses (dagRef 15 s16States #[] (dagActualLinks s16Links) 0) s16StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block0 : treeBlock 0 15 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Blocks : treeBlock 0 15 s16Check = true := s16Block0
theorem s16Known : Known s16Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s15Stock) s10Stock) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 9 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s16Known _ s16Roots s16Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s16StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s17Mask : Nat := 0xcc00cc00cc00cc
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 2, 4, 5]
def s17Fact : Nat × List Nat × Nat × Nat := (s17Mask, s17StockWords, 6, s17Goal)
def s17Witnesses := unpackWitnesses s17StockWords [1027, 265731, 525330, 812050]
def s17Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0xcc00cc00cc00cc, 2)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 6 :=
  dagShiftLower (width := 64) s17Move s7Stock (by decide +kernel)

def s18Mask : Nat := 0xcc00cc
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 2, 4]
def s18Fact : Nat × List Nat × Nat × Nat := (s18Mask, s18StockWords, 4, s18Goal)
def s18Witnesses := unpackWitnesses s18StockWords [1027, 265731, 525330]
def s18Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x400000, 11), (0x8, 13), (0x800040, 26), (0x80, 41)], [(0x40000, 17), (0x80004, 2)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 4 :=
  dagShiftLower (width := 64) s18Move s1Stock (by decide +kernel)

def s19Mask : Nat := 0xcccccccc
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 2, 3, 4]
def s19Fact : Nat × List Nat × Nat × Nat := (s19Mask, s19StockWords, 6, s19Goal)
def s19Witnesses := unpackWitnesses s19StockWords [1027, 265731, 525322, 787474]
def s19Cuts : List (Nat × List Nat × Nat × Nat) := [s11Fact, s18Fact, s3Fact]
def s19Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s19Sample : Nat × Nat := (0x2e1e0b86c2e0f038580e1301048040a0380c0c0e0383c2e160100c2e13030582e1f, 15)
def s19Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x5970c2 0x7c70c27c70c6 0x0 1 1 (fun i t =>
  (dagLookupFast 0x39 0xb1c0d000f 3 2 6 1 2 2) (i - 0) t)
def s19Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 5 0x1e (i - 0)
def s19Tags := dagTraceTags s19Mask 15 (dagTagBases s19StockWords 0xe02a0003e7bfcb5 0xdc2fc586c39b4ad 15) 5 s19Data
def s19States := dagTrace s19Mask s19StockWords 5 s19Data
def s19Active : Nat → Nat := fun i => unpack 0x7 3 i
def s19Check := dagGuidedNode s19Mask s19Goal 1 s19Chart s19Cuts s19States s19Links s19Active s19Sample s19Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Roots : dagCheckRoots s19Mask s19Goal s19Chart (dagKnownCloses s19Goal s19Cuts) s19Witnesses (dagRef 1 s19States #[] (dagActualLinks s19Links) 0) s19StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block0 : treeBlock 0 1 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Blocks : treeBlock 0 1 s19Check = true := s19Block0
theorem s19Known : Known s19Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s18Stock) s11Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 6 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s19Known _ s19Roots s19Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s19StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s20Mask : Nat := 0xcccccccccccccccc
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 2, 3, 4, 5]
def s20Fact : Nat × List Nat × Nat × Nat := (s20Mask, s20StockWords, 9, s20Goal)
def s20Witnesses := unpackWitnesses s20StockWords [1027, 265731, 525322, 787474, 1070090]
def s20Cuts : List (Nat × List Nat × Nat × Nat) := [s17Fact, s19Fact, s14Fact]
def s20Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s20Sample : Nat × Nat := (0x1f8687c1f1f058761a1b86c6c1a1b0385e0e1580c4e0f130380c0f010387e1e1f83c6e1f1b878661b1906864161904c5e1f1703c560f150384c161100c2e0a1f86c761f1d06c6c1e1980c561b150684c230b8680e1f0382c741e1908c5c1e0388c0e0e1508c0e160b82c0e03030480e13150282e1e0b86c64121582c2e0e0100c2e120b83c0e0f1d86c6c16170387e1f1f07866131783c0c0a1d0685623010482e1f0b8584e231988c040a0b84c0c0e030584423, 80)
def s20Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x8f358618c259708c259727d78ea30c259720c259718eb7d713868eb17d78ea47d78eb05978c237868f313978c223970c227c68f313970c235970c225970c208eb7d717d78eb35868f305970c215970c245868f300c259710c259727d78eb37d78eb 0x3c70f35822aa7d75b68f34d74d75867c70e23c70c27c70e63c70c67c70c67d74867d74f33865976820c77d75867c70c2 0x3ed59eb50a45b6cb5d847579b8da00e06434d82c750a14ca45018880200 5 4 (fun i t =>
  (dagLookupFast 0x8545f507a19c336e919ee603d575531530e49190cc38d4ccb295094823108251e146a716242f500d8001 0x1e56112bf655449e811fb9b2235ec6880b7816361de838c86d90bed156417982bcac2257449e811c91b2235ea6880b7796361de638c86d90bec1564179429b2c2256747ad871d8aa50aecb08d5fc28e34e468e9cfd11b9436465a8ca6012c02144178829204a405d006900438037586e6cd4bd50e775844ae893d4a39236446aa4b5b0ef21c5236a45c60aa90b0c15d9611aba34fc68c9cffa9b2335804a887710e2413481fa0352008500e8b0895d127a147447fccd911ae233425a889790e211bdc34884f889200bc8148025002e7044402956129b38114c14e01f82c3657669ed8ff79b33356c4ae07470e3313701fa839b80ee006ab0d4d949a292b5238a42902c20364e66a0b100fa91c6634d0490852104420684036ac21574e9e851d09fec368c6ba0cd096eb2c424ba48c60e211bd434904f409200b121480045802058406c9ccd095a82452389c69389210a4210841d941216842c0c96122aa146427ca4d921a212c4848807100d2016402a24510092011ce2080392ac31514c9c94d980884104a149c1d52c2a365438a4652ac26464a6c9471388ae365e5eb8716842c0056b0951959b252c08549c495002058507c80d9399a91c4e349c490852100ccb0995d327a647427f94d931a87334c5a849430e261b0a34904c189250bc8148024103a005400259631abe34fc68f84fca9b633526678cb7092911cc636406b0898d12c4163c2b004e00514062004080001f 14 5 8 5 2 5) (i - 0) t)
def s20Data : Nat → Nat × Nat := fun i =>
  decodeNode 5 17 0x61c064b0325946290c9649880263c13140b10380782c40b008580684c6120121629131008c784650401e100888020203e0 (i - 0)
def s20Tags := dagTraceTags s20Mask 80 (dagTagBases s20StockWords 0xffe7ffeff1c8260fec61fe07f81f89821d6dc9a8f186078e6148220bac00ef7786591e77d977b1ce99c7c51cce375b7965e8 0x10a800000461fc05fc4f6d44dc4dcb8adf7fe79f6f523b3bb914637f97c505541137a18648d34f2ed6ab4ab96569 80) 8 s20Data
def s20States := dagTrace s20Mask s20StockWords 8 s20Data
def s20Active : Nat → Nat := fun i => unpack 0x1fd67fe791cf24933f 3 i
def s20Check := dagGuidedNode s20Mask s20Goal 23 s20Chart s20Cuts s20States s20Links s20Active s20Sample s20Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Roots : dagCheckRoots s20Mask s20Goal s20Chart (dagKnownCloses s20Goal s20Cuts) s20Witnesses (dagRef 23 s20States #[] (dagActualLinks s20Links) 0) s20StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block0 : treeBlock 0 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block16 : treeBlock 16 7 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Blocks : treeBlock 0 23 s20Check = true := (@treeBlock_merge 0 16 7 s20Check s20Block0 s20Block16)
theorem s20Known : Known s20Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s14Stock) s19Stock) s17Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 9 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s20Known _ s20Roots s20Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s20StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s21Mask : Nat := 0x50505050
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [1, 3, 4]
def s21Fact : Nat × List Nat × Nat × Nat := (s21Mask, s21StockWords, 5, s21Goal)
def s21Witnesses := unpackWitnesses s21StockWords [6158, 265230, 526356]
def s21Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0x50505050, 4)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 5 :=
  dagShiftLower (width := 64) s21Move s0Stock (by decide +kernel)

def s22Mask : Nat := 0xf0f0f0f0
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 1, 3, 4]
def s22Fact : Nat × List Nat × Nat × Nat := (s22Mask, s22StockWords, 6, s22Goal)
def s22Witnesses := unpackWitnesses s22StockWords [10772, 268302, 527374, 788500]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 6 := by
  apply essentialLift (witnesses := s22Witnesses) (cut := s21Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s21StockWords) (by decide +kernel)
  · exact s21Stock
  · decide +kernel

def s23Mask : Nat := 0xff000000ff00
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 1, 2, 5]
def s23Fact : Nat × List Nat × Nat × Nat := (s23Mask, s23StockWords, 6, s23Goal)
def s23Witnesses := unpackWitnesses s23StockWords [4105, 266250, 530953, 807946]
def s23Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0xcc000000cc00, 0)], [(0x330000003300, 6)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 6 :=
  dagShiftLower (width := 64) s23Move s14Stock (by decide +kernel)

def s24Mask : Nat := 0x5050505050505050
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [1, 3, 4, 5]
def s24Fact : Nat × List Nat × Nat × Nat := (s24Mask, s24StockWords, 6, s24Goal)
def s24Witnesses := unpackWitnesses s24StockWords [6158, 265230, 526356, 809998]
def s24Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0x5050505050505050, 4)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 6 :=
  dagShiftLower (width := 64) s24Move s10Stock (by decide +kernel)

def s25Mask : Nat := 0xa000a000a000a00
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [1, 4, 5]
def s25Fact : Nat × List Nat × Nat × Nat := (s25Mask, s25StockWords, 4, s25Goal)
def s25Witnesses := unpackWitnesses s25StockWords [12827, 274953, 546315]
def s25Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x80000000800, 0)], [(0x200000002000000, 18), (0x800000008000000, 12), (0x20000000200, 6)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 4 :=
  dagShiftLower (width := 64) s25Move s13Stock (by decide +kernel)

def s26Mask : Nat := 0xa0a0a0a0a0a0a0a
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [1, 3, 4, 5]
def s26Fact : Nat × List Nat × Nat × Nat := (s26Mask, s26StockWords, 6, s26Goal)
def s26Witnesses := unpackWitnesses s26StockWords [12827, 274961, 537097, 808459]
def s26Cuts : List (Nat × List Nat × Nat × Nat) := [s25Fact]
def s26Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s26Sample : Nat × Nat := (0x721b18884561b0c8a432130c82c661b1984c62291582c32091884456291c8a4761b1988c56230c844321b, 19)
def s26Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x16d9a6b0a6b6d9 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x28301 0xf66e105000f 6 3 6 1 2 3) (i - 0) t)
def s26Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 5 0x27e (i - 0)
def s26Tags := dagTraceTags s26Mask 19 (dagTagBases s26StockWords 0xe3df9bf6eef1bb91a5c 0x508d95624edbb8d7a1d 19) 5 s26Data
def s26States := dagTrace s26Mask s26StockWords 5 s26Data
def s26Active : Nat → Nat := fun i => unpack 0x1 1 i
def s26Check := dagGuidedNode s26Mask s26Goal 2 s26Chart s26Cuts s26States s26Links s26Active s26Sample s26Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Roots : dagCheckRoots s26Mask s26Goal s26Chart (dagKnownCloses s26Goal s26Cuts) s26Witnesses (dagRef 2 s26States #[] (dagActualLinks s26Links) 0) s26StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block0 : treeBlock 0 2 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Blocks : treeBlock 0 2 s26Check = true := s26Block0
theorem s26Known : Known s26Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s25Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 6 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s26Known _ s26Roots s26Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s26StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s27Mask : Nat := 0xffffffffffffffff
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 1, 2, 3, 4, 5]
def s27Fact : Nat × List Nat × Nat × Nat := (s27Mask, s27StockWords, 12, s27Goal)
def s27Witnesses := unpackWitnesses s27StockWords [1, 266250, 526849, 787466, 1048592, 1332234]
def s27Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s16Fact, s20Fact, s5Fact, s8Fact, s22Fact, s23Fact, s17Fact, s10Fact, s15Fact, s24Fact, s19Fact, s14Fact, s7Fact, s26Fact]
def s27Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 23, 25, 43, 0, 6, 7, 8, 13, 21, 24, 28, 20, 35, 41, 9, 10, 14, 15, 16, 17, 22, 31, 33], rfl⟩
def s27Sample : Nat × Nat := (0x1b07c62091688444120e06c38100c884321e0c03c04130100400111c8046c1a15024440a0b80c100f0108c7c0f17878540f068780c030282c04101f868602314028300b0b82808161d82c6a1f180481001020287c0e198445e1b040380a0e1b8785e0b1682432100a8780e0a0103800141d868540b0e028301b0686c18091783840230c8282a120303c7c1a100401a0a0406804161e8786621100042e140e03c320f0b84468161208444030c07c2a1a1b86c4c161c0686416130384a230603c301219068541a038480a091580c580e0c80462010c0a4540e0a86c10101d07c661b03050442102840181e1c86c38160c0787e1e040a40a211586c2e0b1904c2e0e0387c7e1b1884c7e0f1804460290a858781e1707854290c84c741b0e8286603100a42a0f1383c000a1c82460141683c48141d0780a011888c0e231308c0c121b078300a1703c54230e07c3009140840c0a0c8a460210e8382e1a0a84c0e0e0c87c560f0687c0e0b0e82c72210c868180a158240810000045829158841a0e0605050090e06864230c82c3014068a41a0b0283c7c1f020383a1a0e0387a1f0a87c0a14028447029038586e1f1d87c5e1f188a464120384c30110b8780e03128a43a1e0b86c2a101b0582e0f0b8486010150280403128843a1b1582c100a1d0683010010281a090402404120c8245c0e0c06868141888466131d86c3a0f1588c180e0c86c0010158a47c1e0383c3814100840c0e0e0781a0f0a8444e23188445e0f1988c0c160b87c2a140b85872291f87c44230c8445a290b84c3a1f140a40814, 256)
def s27Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x658687133d78eb28c251577d7418550c3d753d750c37d751823d750c524851505187d734187d704597d742828eb33d750c43d750c5504259650425913c78eb650625953c741857c741822595861515a4810605970a485151a485152a4851507dda6a27d7518241838640c251547d751c051c7d700c651500c851510c8515458c25905150c8538c259024c515124c515478c25913cc515186059737d751c57d750c4586a6b45868711a6b7d9025858755872584587258125858722585875586871358725847d745922484151248415424851537d7458738641830c2515438704810483872048387086059747d750d55862580258586458625847d78eb18eb7d708eb7d717d78eb37d78eb27d78eb450c3d7450625923c78eb550625943c741847dda6b138c86b358c87107dd86b07dd86a27dd26b087158c0a6a7cd0a6b7cd12595862a6b7dd186b7dd32595861a6b3cd27dd86a27dda6a17dd86a00c7288458c87122880c7186b7d7438c258378c2580a6a7dd1a6b7cd12880c717dda6a1a6b7dd324851563c78eb758625937dd86b141838647d750c37d745927d750c27d745810c251520c251500c251514183c637d750d458725927d7459124851522485150248515538641867d7418641838624187d7086b7d747c741837dda6b558c87127dd86b0515a484515248351524837d750c2415248141524804152483386418438641833c74186386418041838635150c233c740843c740804083c7458624825150c215150c245150c205150c208eb3c714187d718eb3c7086b7dd058625927dda6b025958617dd86b33c78eb35862590a6b7dd17dda6b27d741807dda6b23c641833c641823c741853c641804183c6049524825152481515248051524837d741843c78eb458625957d741847d741853c78eb658625904187d75586259 0x4f1068471062a71455a710453cd2687cd2786d925c7cd25c5822987cc5048eb2483cd2486d84346d8065a584556d824d8f14550c22be8eb24d3c04348eb25d4555047c50712404308e22988c22984d55047d55047d547158638d3c50623c50797c50736d80473c50683cd2792c04366d906d4d551c6d804d6d926d8c041c7d90476d9457240432a48298a682987c50587d55367d550ca6828c6d84062482ba4d92485802aaa6b0424d550c4d54063c50733c50596d9067a594576d904d7d5473a6a2886984063c70e2a6b0e24d55062482aa0402ba4d926b8c04184d9048a6b0c22482be45926f4d924da6b0d745924d455506a6b8e23c50486d904c7980477d55063c50706d94557d55056d80457c50707cd2583c50603c50726d90667c50683c50588e22884822887c50627c50486984027c70e23c70c24592487d75867c40603c40405840487c40425040427c40407c70c23c5064a6b8e63cd27c3cd24c3c50763c505c7c506c3c504c2482ae3c70f645926e84041c4d924c3c825c3c50747cd26c3cd25c7c504c7c70e63c70c651824c7c50663c50467c70c63c50426d90467c50643c50447cd24c7c50466d90457c50447cd2487c50425822aa580288a5945579843279843038c25938825c79843679840c7d84067d74f37984048c22887c84047d54307d54007cd268a482827c50607d54027d74827984347984063c50715822ae58028c7d54367d540c7d74b6a6b8f37c84057d54077d74877d54347d54057d74867d54043c50407c50407c84007d73cd5954715973cd38827958006b78c40058628828007548006d28825d28004548004579842079c5155972d97d84316800457d840038007338005978825938451759547968006728005768004d48004d7984226800477984085954734800477d84337d84086c00477d840279c5173820f350006b4000672820d740004d3845157884007984337884317884027c824058628d5863cd7882403800715820eb58028d6d90653804156d924d7984375954596d9047515473382497515459a6b0c77984357984177d84353c82597d84157d841779841558228d79843138825979840058228c7d54063cd259582288798402 0xa3167e6d29559481ca37ab940851fc24fd6122524b1a04800115c807a0728b9420fe0e807ab128d119541dea065b6305b14541f07e6783008499cf4f25b06507f8f008e8f367053f821fc0c5a0414674633d09e4ecf3427929571f948f8a5070140801fbfcfca360793e50a01e020f008513c7f282cd01747e14087ec1bf20df6a0b33f58c1be941f306f6507c2805d19ee0ae21e7b0f1ec18f60e17007a9fbd100ea807b003c3719698cb4af33f78a03c901e27e193f0cd2bbd00c07ef03f3d9fbbcfca4a07b5077053b42910342b09761fbacfd9e6aea40409ba9e0dd2a0e83f6c9faae0dcea00240732833501ca7ee43f71a838941c2a01740670033465986a1706700337cfd4f4ca7a56f1fb7501574c67a5611fb38fd9d4acc400b9fb71014e80d03f67a02ad017080023f6d1fb34fdb280bd3f531f361016a80d7406b28354fda87ed34048a8348fda20cc6506320341419e7e783f3c9faacfd707ea640531fb39419aa0cc3f3e518b0199614020a5a9fb2818f14678400a20205019280143f642828d41727ec74052202920d8c7ec55033163120d86a0c250609fa89414498c03f511fa90fd467ea13f5fc1afa0d1d06bd5048822f011760210505d2800478ea1014160809ae410d20a79393d4e9ea5cca0875045a832ae6d7136a69c5bcda226865327c97538d1e1f102347818530a284214808a30429041e0493426511428839e468a324b43c32c8acc10f686141a3d899ec11660a7b4b539b9e068286e78524d022692ccb18b28c3d45ac62d6112af893c4526a24f610781428c3ab814c0c665863c8319c08eb0a10850c801ed04200c19023a8c9ed295a7e673f561f9d4fcb47e103f3303152114804a3194d03288002000658332c126920a29460803ca319e00050019803ac01ed182f00a74640a31e11c288ca600524028e01348c108032bfaadf554fa9a7d02a39ed1cca7e79473c22a691ce68c024654a3944b0a28e671e32a3aa0054e048119530c1e4014a0078005202a8c1544029a40508214810f20278064d042801536089f054dbda78053a289c044d8419408a4329b4a4d0014814a20051033c8114414f43499043f18a6415160a7e174c03221c4f82661083fbd1f9e4faf07c78413c1fdccfce67d753e0a221d104e47a7436391fc0cfc067a713f03a2808fa3e973a449d25878f8e07f083e041e8e0f40a886f3e801f1b8f40c7a6d4ab1a5134f8c09335491aa21a910d28868378c24d35106a924d450022464fa2c7c1b488022170dca68400418ca2168fa0c7c163e2ca0cdd200a8f1e470f234190c08820641039e8b0f80c7f043d001f06904108c0845821f811143c891e3e9ca106906347c18440a22060f8a48708430421404fc107a143d099e85cfa347a4b3e1ba0811080883043f811f864f4947a0441001fcf4fc7a7a2a3e94a08b0f45a605033a80094032a075500ba8204fd007e7f053f029f404f8007b403d0419500f280783e288214408a280603c3b8f1d800029819053a829d008646a140016001b414b40a100412259d028e604054a01111cc14e40a540838821c000c22c6f3530831b818da086c0636041b01cd8086c003580998200a26560829899a924062869043404140c4c828630834099a120ca0a51083396198b4ca4c5226292399518a48c5145320018c10c40a6100300297c78043c5e0604221740004325c182d8216810041003162a0995810aa1059432c0a15c20aa2655422b0003064aa825406298314c20a60e5304298014900a47e513e0280014100a060505028110824861240331299940c802642c322784890247c664e0b2685130c8961601220080094289412490a241911cc88c64450b220590cd08414410a0f851002c7c143f0a1f058f42c78143b091d050b8c8721615091c058dc2c6c14350b1a1a0cc286412150a18050c42c60162f0b06058b8285a162c0916050ac280012000a15190a4c82264150b141909cc84c640604000301c104a082431000a03cbc0c5e012f0717000680a1005141185004280e58062c0295814a802522226011307894424020240391018883e44002003918188c3c4600220e90814800e0a06050e0286c780c3c1a06040306410300817010b00018641c3015060a0303818260812040880840200c100e1607820301010020e14048982c481a200c10058782c38101a0a06048302420120e0904048001c280c14080a028601c2c0c16010b0285014240408040101830081402020000 8 9 (fun i t =>
  if Nat.blt i 480 then
    if Nat.blt i 240 then
      if Nat.blt i 96 then
        if Nat.blt i 48 then
          (dagLookupFast 0xe93fa02e5978e4df27554d38f32eca17052be1af42b99ececb306be7ad169ada39a8a29daa722982644e8f8e24d82b5e917149a3162356ed4fe124d48090ab4090f093a10d692cc8a2822b07c71b2039a00ec001 0xc5e8240b8140b794017143259c5d5840b574014f4014b4323bc593640135c23334000fc5c0740b5840b3640bb440aaa40b5840a5540b3640bb440aa240b8240b36c5b8240b8140b7943259c5a5840b5740b5343237c593603982038810357902d71028690375903658034570315302c4f026470244302f3702e3602b3501e2d01c2902a1c0161b00d19404584013600c18c4da5c369dc068d40459c585840857407534044340037c013640029c572800b100280a404b4408aa404584315540136c56b4408abc4daa414a3c3673c066340459c555840857c54554075340443c4d3a41a37c013680529c53280260a405b440892401584154600a320232a4308243036c528242e81c5158c503642e29c4f280230ac35b4404b3c4d8ac3482c4d68c01588054bc4e4ac4c3e0092a022220241c40b58c4b8240981c0678c0d5840947c4a360200a42cb442aa242c824293600818c49b442db3c46a2c4882c477cc064101f40c453640229c0028c37200071001e0a428b442292428824226801b660192a4268242658c4482427814207942659c435842057c4236c4128c402401b0a4238242358c3f82420814207942259c3e5842057c3d36c3c280190ac3bb4422b3422abc368a42383c3a8242281c366001a5ec3958c384ac37460182201c1c405b44058240158c35b4404b3400ab40583c3482404814037d4056540259c015840243c00420160a40583c3382404814037d4056dc1f6440259c32584024bc2b4ac1946c2e36c251cc338241981c21684046141959c31584194bc2a4ac18464073f4053bc2d36c241c4050fc050ac1e0740401402b4406aa406924068a419824018041f7c408604075c4004a40049c2848c1544400364001c400114000e4000ac328240181c1d684066141e59c31584014bc1d424013f41d3bc2c36c231cc30114000fc040ac2f0340001c2e82408814067940459c2d5840857407534044b40037c2c3640031c2730c221c4008241678416684195841c524154241b39406364062c4061c4060d4060a40603c2b824148140679c207840669c206041a59c2a584145741453c295280e47c264540043c1c3a40037c2836c1424c271cc26194000b00f0ac1408c0300c2582408814067900c6840459c2458408574075300a4240037c23360082cc221c408364011cc1b7340837c21364133541731408214061dc1d1c4060fc200e00c004048241368401364152cc1f8240881c1b60c1e58c1d3680929c1c28c1a2400a0a4108240e704105840d1cc198241181c1670c1858c1752c151c4000fc140e0080001482c1281c137900b60c105901358c1257c1153c10430093a0123701136c0f2900e28007240101c00d0a00300c0e82409814097940a59c0d5840957c0c36c0b28c0ab440ab340aabc068a40b83c098240a81c0660c0858c074ac063e0052240459c0558408574075340037c0436c032840583c0282404814037d40259c0158c004a0032207c8207b8107479062710276107a59078580715706d530614f058430253f0213b068370633605e350522903a2801d250172105a1c01513006110290a00405002013df823da813b67935d711f4613ce593c2583a157386533504f31a431c43f1a63b3733736036339352d6292232818525174213241c162130de0d2030a0ca0507d01001000003f 14 5 8 10 2 5) (i - 0) t
        else
          (dagLookupFast 0x828b800a7d4b7b0977cd774272d26dd46b896b026a0467c95f62599754165010499a490243d5400f395b34d23403334332c232812fcb2d892c452b052a4329c2290322d922031dd11562118f0f880d880a0e07c9050b04c10481030602430009 0x30eb4426cf06a2c360b067cc19045f40e20d90929d84a02b0a4ca0f878242e050b7d42dd53259e19610b53dcd4b5b36e1e090b8142d853259e15610b53dc9490b3f4c8ef5a364c887868242e050b614c967855842d4d0b3fd64db70231760b7c81df1e78459171637c57df14f7c4be0cdc5b36df0c44b300a8710b36410af0eb4426cd09a3c1a49048bc36090979411874a58d852b0646c190b7c36424b50525c408c590a414270e8242607827b425e70678425c508614296781584253f6142420fd043be00d90935d84a10025df0710413c48470e82426050979c19e10a59c35610957dfcdb612842cd9382b42e08555a42cd9002bdfa090a81429e77d7842d6767584295f0836d8c830eb4426cd09abc1aa909a3c1a49008b42a0f0d82426076d7c425e7616c425a70668c199c5766c19920561815776c584255d023fdf0d9092dc18ac562a408970f23c1c34540a408277b0814c190b83dea090a81429f74b7c429e50a71d2dbd1a694dd950b59dd5610a574091d2343dccd90a35d2ccd022dcacaf6a1c4086f681adea0b0d80429e50a71465a7095848d0f793ddc8d90a35c34cd192dca8ad0b1d10c71191bd9c690b17de0490b0f4642d3705db20b6d73489770d36424d5092dd84ad1825db871091bd84650613c8044420a418276308d2e090981425e76d78425c509694618777584253d0947db515183fdb0d90935db4d11825dd893711c4246f6d194604f2911104293609d9821350142ed1002bdd6090a81429e50a71419a77460c25610a574293f6c4d4691f6c3adc0d90a35db0cd002dca0af5c1c4006f5c1a4002f738242a076e78429c50b59dc9610a53dc5490a4fdb9350a4bdc0d90b1dda473651ad2e090981dbded0979d85e10971d85a106614296762584255f6d524253e003f800ef6c36424d50025db871091bd84650013c9844480a400276308400074b82426050979d85e36168429670d584255f6d524252d0947d8516003bdb0db6b1cc9844470ad8c210b5842c71061942d610b1c418650b3646cad0a5842e090a70121b8465a42cd90a3411cc9002b400643c1811409328242e01325842cf53236464cd3227428550b0442e090a7342cd90b1c458650b82429e10b5842c711c194c8d91b33428013258418490a58428710611daa090a81429e44278429c5066942d6443584295c41524293d15474550d0b3b100e75c36428d5002dda471001b03c643f0d4002d00050f80d0b5842c710619da2090a81429e76378d91810b59d9d610a57d994a2c43428ff633dd70db651cc506763110f0005182d8607617913de36171d85a75761d89645058d855f61531394b614fd851c4a45d850f533fd38ec4d37130db6135c0097382112c73611b12467001303844440b0f42b00090ec236005c00053283d7e090b8142df50b79411c5056d4c9675e5842d5d2c4f4a12f5b36414d7253342ed10aa142d610a4d421150b3642c7108194cad10bb242dfd0b77411bd32584c8d90433d7e090b8142de504714c9675d5842d5d2c4f4a12d323bd68d90535c90cd050f42ed10aa942d610a5642cd90a334a8ad0b1c418650bb442ac90aad42a890b8242d610a4d4c5150b3642c71081942e09338242ed10aa20ccc8322a42c71071942d610b1c4186532b442ea9328242e010b554a5353236400cc3006 16 6 8 8 2 6) (i - 48) t
      else
        if Nat.blt i 144 then
          (dagLookupFast 0x979093518f508cca89cc841782867f8c7ccb7c42798b790277087547711170826f8467a062945a61535c4ed24899478446c3440b3dd93d03385330de2fc42e072c47255c248322c7218520c31a5a15d2120f0f8a0f0208d9064a021101c10007 0xefe091981ed5a1046146567bd584652fb94aea919073f414efb61c4143f580ac781d040140ad106aa41a49068a46609018047df1086041d71004a401248b4820d11001c40045000e4002bbe82406070468419851e59ef561014bc7509013f474ec881cef045000fc742bbb03400050082459a1166046561064d4d4e9063341871061a418290082459e11668465611c52455091b39418d9062c41835060a4180fba82452050679ed1e10669ed1811a59ee56114574514fb85280d1f03454010faf3a400dc8b36c0c9303194002c8a0ac0c23260047a09017047961014a510350607ede090881419e7b36841167b6584215d0753eb9090037220dba82ceb5cd0837ed4d9133545cc5082141877041c4183fb40eecc010582421a3b28242207b180eb5808558ec1571d36954a7af28eb093ae0a40209060aeae094181ea963a95220c71000fc0c3ba8004116758584215d0753400df1d36c98a09082e9a07a779219808f5923963a657e954fa443210e88d37230dba329224a0822421c28810050167a2584fe0fa182e81807f22326d39eb3e7eacbd9227e28c88331e0b9e81e75f79c6d2eda0b86426d80995c31964c558e6d2cc14a2cd18b14225cf8943a310d8af2c2b49ca12624c90912320088bf1c280587e0ec2a0c7982c3a070e7dc39e70e6dd59a73565e41646758c395f0e4b1452b4947ced0c5d36cd4b4142b0e4730a1742ad781b44268f06a14267f069d4266d098fc1a35088b4121d0a59e056109574254d094fc19350943420ff4d3d410ed0a37d28d90935424a761284b4952221df0710413c4844380a428170ab442acf81b242a8d0493e6a2b0d7fe29ed0a79e29df0d6b411a75567cd18f5c584292f624a48d0f9a3ec1ceb8436414b7102b0dc710b17c1c39050b414153283e3a090b8142dd77a744f5c5286d42da53265e1d613c4fccd350b47d7cd932314c8a53c1b4f05c7982c36070d79d61a70d61c25646658c355f0d4b1412b4847ce90f0d3fc24ec5c36cd0b4132bc3494361cc245f090fc082f3409cd0178101429276c48400ad0b1c42d610b1c418670d584253d0947450ff6c36db871091b4004f26111d82900091ded306a9c1a95098fd863b068d1d6312287c356306564253d143f1b0db0633424a76128c189c4f26d188d2221df0710013c4c44350a428150b5842c710819c3a090981d85e10971421870d58e4d49094f4251f6145420ff8f36db871091b4104f12111cc290409410070eb4c1acb99ad426af06a24266d088be06090965d859306631c989045dc35639352e4945094fe2535083fd50f78f36424a76128488877c1c4104f12110d0290a05410050bb4db1210b3641caf0e82426078a58e49374a1cd8458330ae62093281e5d63964de5473940e0c8030eb4426cd09a3c1a89099b41e2f8a82e4e03927f425c50761d29636142db5044e401c0d90935c18d06f32c189d0725e44906e22df0710313c4444310a40c076c94418ad0b1c429610956424cf74264ec8d0a1c418450bb4426290767db121072b42ed36c48400af90b442acc6caa42a8d00931ae2b0982e3e034a7c429e51a69c19806a5ce21544d4adb1244c48d15173941e0cd9022d048ac2f1c1a447070e4082d3283e3a090b8142dd51e71479b50b694c99786584793f324d42d1f5e364c8c78d2b4c8a5231b4085f8e8242e051e7142da785584793f314d42d1f5d364c8c7092b4c8851e1d48c6d3a0fe36090a81429e50669c25610a574e51f7036400b7302bdb121002b19e0b4a81d29e70169d29875c59199634a57d292f0147c050f4a3fc20ec5b36c04b4112bd28942e1cc205c6511c203f010be30278b05190050a59c356109574254d0943428df4a36424a761280b42b0eb4426af06aa4268f0673c198d0a59e29610957e255509534250d0a37d28d90929d84a02c0a42d634b82426076178c35610947e20d8600a 16 6 8 8 2 6) (i - 96) t
        else
          if Nat.blt i 192 then
            (dagLookupFast 0xcc1312fc292eb0b90ed67afb2b64ad06a86a79686c9f1664c978e44d8f1220e8231eaf7435bca69ad94960a55f255154e34e2d1af412ceeb37a0d452dbc93224808c323008631f907a21aa056a140c36d07b000f 0x411611346404dbb318d3697369dc1a350459c1561085741d4d0443f3cf90037c04d90029d5ca086102f82904b444e490458404db56b4422ad14a3f662b3673c198d0459c1561085741d4d0443468df0136814a753282f0293cb4412688544416d104b2422694b7f40561004eeb8abeab4412cf9eb2d3648ba82fbdff01588152f4e4ae7d1884222e47102b4db120832a400710b58fba090981c35610947db0d8b60a40ad11982521a10036ea063edb452acf2a82fb1f3ce60c1904b5402dcd90229c00a082102d02923b448aa9229a48e092270cfed120b3482af36aacda492283fae092081cd9a38c58cf128b21c416d1058240563eab4412cd00ab4160fe98241205037d415950259c05610243c0108b00a416d1058240563e818f06d104b3402ad0583c0a09048140df505754096704584094fc0522b8d803064160f338241205037d415d7d8684096732584094fe652f84db1f19416d104b242229047f40ded0573421a09d66479613752410e904364108104194100f33824660504614656731584654f2a5241cfd053bed8d90521d6067e70340ad1068a466091f7c469a1086040144a750400d90019cca090181419851e59cc5610153c1119013f290dbbc23c74650082459811958419551a46418d90634418b10619402091678465611c52455191b39418d906194180fe68246a07e578419c53759ca9611a53f914a614ff8d35004bf54f8a73640074a61cf8c6be212c981d1e8247961014e404cd0607412090458404dbe18242205067941167b6584215d0753ecd190037290d8a3192b20bdf81f81e4ab592a963df57f794fdd4b270f8a9372a0dbdc31294c0a21c2041f0eb4426cd09abc1a490a83c36090981c19a34a58d852b06464116705584215d07534110fd93e400dfdb36400a75728f682905b442249088a479611a4a45cf89d2641071048244d811e36468c1081cf62091379f5de11471420dc9d3644cd7d63345cc5082946877041c94c5fd516ecc2bd4b4422afd3aa4528fcf8a411649e584215fd25541d4d0443468df01369a0a7d128f38909c0cf402bcdb4f32289a22f2ed09840f282bc98249e052659f21614759f1d63c6b451ecfc48a51a0fc582f1180965e254890583c0a09048140df505654096701584090fc342f082905b4416090158f06d104b3402ad0583c0a09048140df5056d4096704584092fc04a248710583efe09048140df5056dec9910259ef961024bee92bab46edc7105b4412c9089242229047f40ded056b215891e5846929173e410e9041c41039040a 14 5 8 8 2 5) (i - 144) t
          else
            (dagLookupFast 0x880087c187c08781870283107ed17e037d047ac976d0740b73c1728570c76e0b689665cb624e5f4c5cca5a8957cb554a53094e924e804e804d844d804d024c824b454a0549c1494243d63d9935a02e5d279b20db1d4e185412d60a2306100018 0x1dc703b04075ac25338909051f1c23e300ef58910951f1163e2147c3d4a67520cda441847c2b8f8471f47076850ea00e5d04851e7963847c691feb08512f95a5729458f887cb4db951847c2d1f657c84707a058f10a1d21082161041b2011c40904811610f1b0e710e510484de50ab88e65842a97c9cd9099aa511de4c3843a0b91bcf2471218b1c912f81a1f25372166dc8cd79118f0329e423a42070810b8e8161ca15c22d10259f18b2e0725c1e0b903ff0370e0cb11e94f8fa971e36408b1c76090440f1c584109e388738dda24ab3e3505c65f38c248e148e2e39c5ad11659f14aae23248f60f8ac171170e06d1c4d6382a9712362c30458204acbc910692bcb256d60ab2b952532969643d1c72230e3432a26e534d8a218917301c05a37ca4888e0d81715a1628429285af10b447f668166f814970f8249ce3c09a386ac70849c1c39c42d11fd9a059bd4525c3a0b853a21971d42c9c316383a4ea246c1a383302b5081f0fb447f668066f80c925083e1d04805c780b470b58e0c93c051b250e70db447f668feaf824925083e19048fe07823470b58e12a48fe0f854147869e00c1c24db8293f00241a6219842b845a204b340157c0e2902c1f078240903c0dc381b070658e0aa5a82a5202cea25847cae820ff809b20025e0839c0c37030023fb447d148fe09203fa3f58480948fcd90213a0a0ae05688facf505923eab47d468222d20418d68247cf3a89611f2bea055e026dc00a12512f041ce061b81803815a2008b1a68181801202c8d158480b3a89611fc1ea182d40c034178679124083d45048fa0780ac7004247e068fe0c66410ddb4dfb67bf6af7fc98d78ad43063720b7ec0eff69dfac2355806a2e0db581b295bf91c691f0ce3a1b46c3609c66920a00a196008f2d77e5a205b349f5e8f27f2b4d6ea96da925b36392741efb8249cebbd9d376b863f6cd96d1b19937c2c6ea4ed82922b12360a289044de46d838c11e77205ec4099881311025e205b149f5a8f275024d6059817528812484f4821e8246ee8889b123322076040ab88156102a720549156908151902a288f4440a6c828c11f942052040a1a8140f7e5a219b3c0b358164902c5a1983d7b04865d75cba62a70dd6d9b159101b0a3c5ddeeb1ba53b01248aa48c048d8091447226f136c1a61a84a11e10e3411c041b8080d0280a4eee401c8803310062200bc43368806c90fd721a9a435248122901c320274404e630dc85bb768c6a404b08093901248a9484048c8091446a22023640446808837dda201b3c0335b6e490045a1e83d7b04805d700b86016cc02d0805850eaee2c58c029d81124542460146c088a23110601b64a30df446808874608ef90d40403be2d10259a00ab40b07bde090240a037d40aea80967162c20253de8a5bc0d80806202b440d3481a49034521982400ee869c10d3424d5c400b08015500272004914e9080119002288b444006c800d10016202b440d5481a69034921982438f8855c10ab621568436b68016100272003640068800bc53172002c40056228a9000fa000d40007bdad10d59a00abcaf548026f2bc96578a46f07ae6090d40a1a7ddeaf9001c70037a026dca6d19399368b020259186b18011b1e216f436c0067800b360138a526d8649b008c44912021d184398006b308b6f31243d688068900cd21e82402f0805d100b820158402ac8054452282014e4029a22131260fa0007de568812cd00558be9adb5248160f78c120481406fa2f1c05cb66d068404b2301605a270b24ad948dbc0d8581a0ae2f1445db08b049158872a 16 6 8 9 2 6) (i - 192) t
    else
      if Nat.blt i 336 then
        if Nat.blt i 288 then
          (dagLookupFast 0xb3c6bc9ad8e9aea0367658efa0997bb5d6c740dc656c2d8f15d355124db51cd4038eca3910da532a0c432e94ba02e04b4225408c41ea464b1900621170c3ef0e883240c803010b0828207941c106840890184003 0xe970485604933c206714a2b249d6092292154f1e29c8552d2f9d92339e7c6c80074530e2000f23e1a802090b3c219584bca481935291f2063640c38818690cac2554e40c39d22092940f44784bab3d1d63a5297294e4a4971f11f9ca2f453623a384702b9c842008242cf0859c10cac25a5240c9a3b5190d9ca063640c3496c55030520603432b08193475232060ae9205d220a3e40f447840ce3d11a10330c8359e8eb1d194a3e27f394d400971f11f9ca2c7c3f1d27d1f0efa29b2001d234388004f9c892000fe721a464290004f3908e860680007718014382e6d02505e39cb8f3969e84b2509639b2993e522769e4b93782a5f36471d08dc7d0c9e9b705292503a47873828d91b1ae0a2e4604b60058a50a40b07d06090240a037d408f3ca1e102baa0259e80b08095d1ea9a0537dc26dd06090cc0a0479432b3cfd610caba3d5340a76814df5b1b20521e7a3e865610aa72061c405688660928bc200362280dd020900c0a017943cb3cfd6100abf2656402a6804dc521b73e0722d05cd6079e3cf3571e7ab2455639aabf3b53e6a9e3953b8f25913372246dc5cd789188ae1d14439c0e979d4ef1895408b3cc961042ba075340896800df831b20031e7261cd4739c5a208ab43547cddcf8c35a0459e64b08215d03a9a044be06848dcdf831b47a31e6c61c44a39a8e70316d6504869d50236a0459e66b08215d03a9a044b46e6fcc4da3f98f2e30e5039b616109aba144f4106fcd0d9099aa17314105286874850e107172002c39c2b594120881434f28116773ac2085740ea68112d1b9b9093620c623fcc0730e10d06e6705b9d610d29a044b40877cc8e7981b47e31e5a61c9c710f2c21e36402388e4451d4123a5843c6c960ac850873182402f28698484ac2014be606dc98739788a134420a1484c1904371041c410308b440838310510209048b56a3fda47aa28f52441a0a443a47c6c8f4ce8b5923f2c213468f48bc8d123e9b1030a8f411c8c192b220f0101e61494c190d2c2184e4346c860c07e95a1a1c1f4168542878042378246af08dd611aa90fc4d46e6c3e475288e0ef1a20224400187c050f71c4ac203f41a42414847b8f8e11f1a07f2c47c568f8a3221287e1b488308f85695ca23e8e0f60a8f8103e130760c0f7761d6643cc887d080f8101ee6c958792b26253181f304955b87aad0f64c1d4303b060798025182438e0945610aa50f2394a26c870c12a0fa511c1d8003c040758525306 14 5 8 9 2 5) (i - 240) t
        else
          (dagLookupFast 0xbb22cb1b016a10a49e76e9b9264594a62767c6dcf16a4d90c5fa553649d9070400cd563500ca53204c613180c60300ca8c2984a03280088c18cc5e217805c116085230fa82e809901c504180a302800810184003 0x3a7c12398140ce3d39611ca7f2f4e4003baf070a84170681e0ce3d1587b32c94f58e0ca7c193c84277064be0c7e448db831894e23c083a2a073af89f388241103cc963831b76528e1168812cf81cd20493e0f04811a781b470658ebca5d712b990e2051be3034530610285edd0a40b0481601022fa1e584087a810710206f388241103d91efb0bc20869408b252963b1a520847e468c8110f831b2040bdbe148660881b87625a40039ce2090440a0459e64b1c18d9024120578408b084d19021ca01364b62a820290401f388241103d85e10438a0861408b3cc9610427f034d40896820ff919f2043be0c6c81074a30e20413e06248103fa181a0401dbe01c6ed23d59f5daaebb348024e3f41f1a82ec0f9d79d23d38f0370e6ede525bbae3647a69204d11e997afac70527290388086f9b8d14718e6e24514410105edc0a4d907d6e091bbef527c908f3d21dd1bb8f2e704d8dbd3d610125f4b364046bd20d3a4162021ddcc39d6e0ba3c021979432e3d39610ca5f5a3d4326e49cd90c9af473443263d1cb3ac92263214323b8a8713607f420dea2e7d1cda3e1af443346a5bcb0b0930e2061be8835d10490305ee50a49ab0934d93519a182c4c2389706935892350a46a07d61610c2ba184f4d48e860ffab9b4882deac5686097aa922351d280389686fab0ca1813eaa248d43c928521809ea8108d407a9807528246b028d5e7a8bc25a7146ad3d41624427f464d46a8fca91ba81b2352de5459ca8909f911241c46a37d286ba30924d0bdc815d3e091bc0a067940ce3d3583a72c47d57e8aaa8dd3f90a773e364006bd14d3a2962001d14e3899e21333d0fe6e9096886aca4256c7caa8f9451f2689e41488748f8d1ca59a41ac48852e8ca11f11a3e228fb448f8831f4d8968e47c1a8f825184290cd613a884ccf44c1ba01861360c26a184d9989aa2265224c704866010cbc1385f432b04dcf50c9b21934432589908d0c8e1340d258144ac712b081320690905211ee4239c7c708f8d04c562442513036910611f470950547c08e91051f207a43df4478e88e0819a49cac93358e8ca51f11c97a347c43e8a6c4a471000df391ae72248002f71852556e1ec984b04095ac25638432b04a939030e2198225af04a5d87a3874c5a40066470c88c952001cdc41898e090cc0219584c27a864d90c93a621f43208871cd0c9b21c3442c3898561309b21c2c4c2388702930c121c784c2b087138929521c1c4366c9508d300012210242b086560901f20600 14 5 8 9 2 5) (i - 288) t
      else
        if Nat.blt i 384 then
          (dagLookupFast 0x8c9d18862d243b084d501460203fe37e8afa95dbd398f6e28d4bd9f532aa6486c90190131275f96b83959baac351629d2d305256544f080c8e5e1ba830f459c0aa492d4239040b47e18e0e189c2e1852507f30a2e0cbc0c6800c 0xf776891acfdcd522c9bf5d24a020fdd4122c71f5cd1ed137dc1b7122ff5c582c873dbda7b6b44fd67ed60bda0e247b5f6768916af6254a45a748eb3b1d6122aba2d3ff606debca10012fb21ce221beb82b1b00246b448f549162923412465848e94918d90213a461c44415e9ed122d9ec4b248b57b12890445a47832f5048218763ac2083ff606debca3d90e7030df5c158d803d8da6a08a2f04491e0f63c17b058f5e85eb82bd6da247b3f575491a0fd641184b4f5367ea6acc1557aa93f53165ee2b62c198382f5303ea9a7d4b0979602eeb860560bfa56fe472fa8c5f114c01b0df272ec485f87067070b10a2ea008f2d77e5a205b349f5fc0a991e4bf968e49d07ea20bd3be24e6df4ad9e39a3cf8e6ea0adf968866cfcd5579a9240b168660f5ec16c77c432dbe91b3c6b420361478bb809635124f8a39f3c388f03f748579407f5168806cfccd5799924011687a0f5ec179980402dbe499100b0fa658f3a39e8847008520459f34b08215d3e29a04434006fe64d90014f9828f2e1481167cd2c2085740ea68110d001bf993640053e60a3cb85702b4d4165a8288b6a079c0af4f68916cf62556c4a248f07b1e0b623c20583c05048120501bea056d404b3e99610125fa14a00645e6c71015a206aa40d4481a490cc121c7c40cf0855910dada00584006c8007d000520003f4b68852cfcc55798a240127e62290d41fa482428fbe8df3cc3c47869f40ce80997c8ae7a258f426de80afd00ca020b2d215e8023000024083d4505a81a3cfda204b340157e5e8bcbc920583f3d048120501bef9778f20c880967ceac79c56f168de6cd8580578fa5408b3e6961042ba075340876800dfcc9b20021f3041e5c03cb5a204b3f2b65e3e2bca417937ff24b126d0fc8a17900af1d6892acfc6c178c7cf16005ced37fd9f89ab2e1445962bc54197282dff03e21f4b7bc16e74f0cca59173c3ac971582d8ac5ad4b7f21968422c67c5a8d8b3939660a15e01e0a0caec173881edcfbc21d79c3890e70e10dbda964a82c71b53286a5c6d3f8b2591636e1063b0474560e204b5e65688228d0d4ff859d4092fc62550449a048f408b3cc961042ba0753408968211f91a320443e30828dcdf831b47a31e6c60928b51614f351c4082e8102f6f857848241103c9603c1aaf66368fc63cb4c3938e782b440967ccac9024df258ae64ffdb5ef83b9a0471e4ae1cc9bc85b77076beccb11f94fa12923d4be3075cf4d90298f182040a3a2ac710287f320d2be1898e0fb4412637deb6f898de5153aa0369478cbd05611e29a3c434786f8ccd91e16a3c29f024fe060b92b420461eceb11f94fa12978046e7a6c27400aec171a81e64e3cc987a72c94f58e34a65094b8d27f154bed67fc1cec8a9b70731e0e4380874550e70713e0e1e57037a3ac47c4f4348fdcd1bbf8e2001b40017b8c2b9152f37952b529c69610d23f2446eba5e504bb8a13f3c1c4002e8002f7005204584269c820738ec120881410d3c7163bf292084fec69a8211fbea31581c40837d8c690205f7c0ae7168822ad0449f186b2aed5cc963b62920847e468dc81079a8e2041740817b7c2bbdc124881ef4b1de473bc0b7770a4ef049dd61392327636434609c8bca0172731c4e6149cc0fbb41272814e4f29c987baac2723fee07c9ccdcaa1b27225ee0489cc87ba0e77316ee42a4fc53b88527301ede01dbad103d9a07a3e454481e4fb6c176c8040ed3c89a3b4ac7364aec0924f923b59b75c2f40e5bc88b0aa95722242a645cec710185ede0aed5688decd004df458ae9d05da5f11bb8f2170e06c1d7d449ea8713492266c80874548e23a83ed104879f50f3cf317843cea879a7a02c21e53e9e8a878df191b2022ded104879e50cb4f3f5843ca7d39151d1da1e37c626c864b51d10f671f 15 5 8 9 2 5) (i - 336) t
        else
          if Nat.blt i 432 then
            (dagLookupFast 0xa836965a3166ef9b06625959a52288e1f76782de007709dc0758dc497085ba46c91aa469899c562a584360857e25d916a657994e852894054d9534146b51434120fe33744da1350c9dc1ec45b0112c2eb06a800d 0x79fb4fe7648126fcbc97f27ffd4dfe7563c5a36f036f2069c78bfce160b91cfe369f9e2bf8417ef6cfdc39fb6d3f62c28a4bfd695fa871025af9ab44db3e8123fcd2c2083ffce7de64d94414fe828fd239e3c4b8186f970ac9a0198403c75a2008b35481e2c2b4f806a282d40ffc05611f21f0042f3815f9ad3cd591c3b4dff6670acb7fc9eff8b3571470608e03feff6935ad06b19cdfac1bb4b35e946a4f8bb9d1bd362c85838c9cd4121ae1c1a81c2e028d3807e5b4e0565f92b94351fcb92fc505c6dd12736fa56c324d5f89612725fa54a49c87edd0bdb20fdc36f1c59c6c9fe88e24e17dda15f96d10cd1ea26b322d5ed507ed9b78d2ce344ff40710c8be2a0a34719f3c2b815a1a162f3815f92d3e4d97c9aa4953661cf3ed0e78c12e321bbb003e9057e2b4fc71467888c48e7e2b432091f38705b8571bb4e308265d038b857e158fc039f7e0920c0fdb58fbca5f742bee5a24ab3fb705f69f3822498f4833471f3470cc8171d82410d2658290241202b432c91e96d100499974832a15a8a091f3cea068e086dc607f03007d982480f3f6163eb9b71d27ddc15f6609203cfd6364806bc709fea8e70a1ac1a15f620b36057d78248103f59612027fd41cfaab09013fea0e0e21516c15c2960c94170081e00e2645638027f00473206c63c73800d8e10d31c14634205a80202b4fa6708002bd2da20093f40cfef07fd00c98b0af401180001015a2068afa445f46d12559fcfaa40137f420bce4024a71f94d062563ce26f174af9c6ded09fe68e78b1ae2e2a2d02be6417cbb430ee5f2800d2da7c9b334555e266cd2411a08033ef9f25c4c33019d582d89a66d2b7f21994423268263100ce1b6fe2931451bf884be9017c1f3303858c4870069880adfc0a2cc01405afc8b448d668f66d2349fa792f631df1a0be03a24e71f6ee1ed9bfe22c71649f766d8fc73d6857c8b4d8b648f66d2349ec792f8b05efdd3dab7fc358e2a93b1d1bdd1b6a128dd639eb02b6281fc7b4f7d2db156140a3a473fd887df08db8a13fb91cc6c15eac03e35a246b345337ec24be2c122971f60d1f056389a4fb046d1839f12d12359fc2aaf6524a020fe1c17b268f82b1ef54bdc1b7c0b448f67efaa90049faf8af7f04869a7d7b07bc45f7a6dc149fd79263c0a 14 5 8 9 2 5) (i - 384) t
          else
            (dagLookupFast 0xca039012eecdd42ba03720ac67d356a48948068a1d101a2014306840cfc39e073422660cc4298811c55f513d066db2d129592a710471c8620fc41ccb34945d30ba012d2250239446240c4018802d105a0088b110022002480012 0xfe260fc26406221d51c495108a7b48a7ad47caa878a2878928788a1de82878808787b8a67448c5c1dd588a6524064d87c4a8784549842879368141c8781987c0d0fb0c1d40a87808800001d9261d31c1d20a1d11c1da068848287c7087c681d9588884a45245883368883087c2b87c2387d1c87c111d00a87c088b6008a7b447cb2878a2878928788a1db828a67487c6c43e6be106a87867881588a65287845879368b51c8780e87c0d1d80c1cf0a87808800001d5a01d3540f9481cc220f72e1d558495380f6141d12e1d2101d1581d3824966a1d0144956e0f526494181d6b4415981ce841d46e1cf320f4264151882c020f3260f22e1cc00451b4493b241ca24159245182415744066f4156c1cb5b4515841c524154d4894145439451364511c415150f11448e0d4150a1ca03e0fb4e0eb2414abe0ca24149b87893e068a1e08241475e0b741df72d986fd736cde86787865e0d58da3524144fde84d878471dc45deb39e023641a21dfc1c8781b1d719d360d0e80c1cd0b1c90ae060887805c5300405b44088a4058241e580e62ee0a22e09b4d97b2408ab415a34089be05921c782d9c7741575d976fd356ce0858408574084fd974ddea4145137d9d3649235dca2c42c29c221cd35150e5140bc0a40837e07364133541731408214141dd991c8510fe060ee05001f3b41f2b2cccabe04a3ccc9b1c58a1ef821a077e04751ed7316f6f1ea6ccff651e663d9a591ee58ccc57e0353ccc4f1e94dcff43cff3b1ad3a1ac39e02371eb36e01351e2291c82818624daa211e71c10f0d0e40c1c60acff050bb00e00b4dffb14059bdf19aded99da88286575df774d8e68db164cf858d964ed0849d9f36cea1cde60a405b5d8ab441aa74059740493d99588514bdf64adfa36d952cd1827df31cc9e0ad9a00e00b44059bd9a92df958d944ed0749ca2460ba1cdffb444b93df836d932cd2027ca024df21ccef0ada8b4d99b24019bd9992dec6fc2c58d924ed0649d0146d9d36c011cc2e8240881de980dfb68dfe58dfd55c2c3687b31dfc30c221ccf8b4404b3dfab2de992df982df87fdee70c2c5887b53df552cf0361be0c865ee851ec851cc488bc85199cff9848a9187b588514d89b4687a4143e3e1bc1c8511acff1885112cff108050a467888a7b441ab28a7ad4909a48f8a1ba828a67c48b68814368783389d2c87c2743e241b71c8781a878128000a8a7b4878b28789a48f8a8786f1b61c8781a878121b7a01b654455321b12a451b4415b2415924896f45136415344152f4402c48e1f4151c1b40d8a7b4878b24149a878928786f8786748d5f814368782b89d2487c1f1b21c878121b10a8780880000df7b4df6b28789b41a93de88a1b96fdeb67df5361b833d912cd1f27d00241b51d1b31c41a1bdf41a1b012c4e0a 15 6 8 10 2 6) (i - 432) t
  else
    if Nat.blt i 720 then
      if Nat.blt i 576 then
        if Nat.blt i 528 then
          (dagLookupFast 0xa2db3d466d6caf69507233a396c5ac88970a3a038bdb678d4ebb1d32371b6c10cbe58a6b00a5d56b33d5e42a4c4d7a8fd900f9c7d36546a14ca51731287049b88c38ed619a02f9c55508910fca1c9838086a306780b0c0968009 0xe358243f8143f7940671e345843f574514fe333ae283640035d3e2f4001dc5c1c21182e2f81e2f79d9d712105920f58e2f57d9d4fd9d4be323b20636d9d351122f0c01d02e1ce310f20e07d9ca9d9ca1d979143f59e2d584405744053d9c4e4084743f37e2f364002d02d0ae2eb4d9cb2440abd9caa440a3d9c9a40893e3082d9c7744075d9767df363e2d5844057d9c5540847d974543f37e2f36d9c3444a2d02c0a450b44014940b1ce2eb4440b3d9caad9ca240093e2d82d9c80d9c7049269e2c58d9c45df34120a3602b0a48383e2b82450814507d404794057548359e2a58402574a05340537c5b36e2728e2b82450814047948359e2958419574a0534833b40537c5a36e262840521e2a82450814017948359e2958401574015340137c5936e2528e2811e27824088140679e1f7040459e26584085740753c224a40037e2536ddd34c221cce80020882dd481dd479c2271e245920758dd457dd453c224fcf04be233720636dcd35db831cf01d02a1c2050e222822218121d7920c711f5692205921e5821b572175320b4f1c6471ae432123720d36209351882d17e292041c1661b111150bf0b0290a40459c05584085747c534044340037c043640029c0328ce80a40583c0282404814037d4056dcd36040259e22584024bc004a20222e1e1cde91cd8f12d030dc4d00c02b443da7cc7a5d9aa1d329e40597ca29540587d8a8541959cbd58419574194bda44a43d434073f4053be1836d9a2cd322740525e081c405174050fc050a40505d9a0344783cc782cc4784457143d5ddb21cd3a0dc3600e22b4d99a9401a7d99a1d069e4019744c8741e59cbd58401574014bd9946401434013f41d3bc2c36d992cd062740025d9d1c40117de3114000fc010a44c05d03a5d3a9dd188d40459d325840857407534044340037d063640029d3928d350a40459e185840857493534044b40037c2c3640031c2730c221cdfb7340837e21364133541731408294061dc2c1c40617e2016e1f0ade9a5db29dd04951fb8440459e185840857407534044b40037c2c3640031c2730c221c1fa0244083ca28243e79ca0684055dd0436d181fc0600400b4493a940699406964195841c5241546406364061c4061a406154060ac00b4e0ea9414a74009fd9899d3996d989141a59da4584145741453da3524144f87847d9845e063e41a3b40037de3364003540021c271c4001bd9819d9812d390d1f70ad9808c5700e1eb4d97a9408a7dcfa142c9fd9799d359640459e085840857407534084fe05464044340037d9d364003542c29c221cd971ad35150be0a201b41f2a9ccca7200a51a2a1daa9f1fe9d170991fc96cff8f1f88dd9a591ff58ccc57e0353ccc4fcff431c53ecff3bda2371fd36d8935d89291f628daa211f91c165121100d1f50acff050bd00e1db4d02a941aa7da7a5d389e4059740583cbf82404814037d40479e19774056d40565df164ded6343759da85849f578654be0f4adcb4643d43c2e36d382710e26e091c40517c560a40459d9a584085747c534044349337d993647c29e0e28d970a4087f404584013647c284080a40459c055840857407534044340037c043640029e1728e0a0ae1db4404b341aab1f18a40583c0282404814037d4056ddf064437591ec581e54b1e04a10c261f0221c71ccbfb4d9ab2404a3e0792c028241a7dcc77bd9a77d32744056dca26b4055dd8a5bcbd588524be0d4a43d43e1836d322710b26e081c40517c050a40505da7b4445b3cc4aacc4a24459bcc782cc480cc478445711df4018722db21cd370dc360043ab44018a43a8210948c043c41e364582bda8b4d99b2401ab401a3d999241a8b1ec82d9977d06744016dcbd5840157d9955dec41c2c36d06271082649e25d9d1c40117e1c11c010ad38b4408ab414a3e1b73e1a6340459d3258408574075340443def3a41a37d063687a29d7328d350ae19b4414a341a37d993685129de828d970a40459e185840857407534044b40037c2c3640031c2730c221cc2eb4408ab41aa3db273d046b1e85a40459e185840857407534044bdee4243737c2c3687b31dfc30c221cca28243e79d0436d181fc0600404984044c106404003c1e41c42c10104481e4b442c8410326865ee47cec851dc851c4851bc1e5b48a6a6400a187a9e878968519142c8e85282851774086885167ccc6648a5b8795887b368512bccc2a87a1f1021e8780d1e30a8510880500495661011e1cc0a437b4435aa47c8a437824357c1dd6f437581db330ff26e17221d61d4511c1e112e168249c81e147849c71e155849c4fe131ce120de1100 15 5 8 10 2 5) (i - 480) t
        else
          (dagLookupFast 0x838f7f907ccb798d764d730d6f8e6d49698f67c76646640962085bd95a46594456ca55c4528d514550834dcb475a464444c64346408b37e333912cdb290f260c22101d921c8416d715851541140510cd0f850f020e430c4807d2048d0288000a 0x45083e568243f81e527c43f79452714526dd0f5843f574024fe4e3640235d482f4021de491ce5682d0a8043f7941971d0e58e553de4d3641935d472f43f2dd0a2b4191de481c45d0f22b0ae5408e5382e507344665d0a36440354682de401c4061bd44154060b2350ae528244081e50784407146869e51584404f46847e4c1c4681bd541545c0b2340ad0f8243f8143f7940671d0e5843f574524fe4f3ad0b3640035d452f4001dc6c1ce4e8243f81e407845059e4d58e4c524524b43f47e4045d0b36c6b1cc270ee390ad48824a381d447845259d4758d5452e4b4e4a34b87c3fd393dd45362371cd390722a0040082416784195845c52406454a33e40636406194060a402b4406aa4068a4198245c7c4526c400674a360400582372e4002bc03224000a40008e4a0640a82409734163d40a3640a1c416114160740a824097840a5840a1c45c1145c074008241678416604195845c524064540636406194060a4008241678416604195845c5240636406194060ae4982409814097923578409714066140a59e485840957234524094f4094722f454523fc6c364093540025c6b1c4091b22d192331103e0a40009c6308232074a45f43f3d450364192f40a1c43f0740a5840a1c406114060743f59230584404f8784787843e401c4001bd39154000b22f0a40a5840a1c406114060743f59d0a584404f4404b878478784343f1de471c4001b40017d39154000b22d0a43f3d450364192f40a1c41916419584554e4061c43f5922b584404f4554745543e391c4001b22a154000b03e0ae460423e82e4481e447923c78e4471d9869d0a5923d58e445723b52e444fe4547e4543e443f22e3d23a36e4435da02d2391cda01b23815e441322c112360b2310a229004403d43f364192740a0a44059227588783fe431cd390dc610044059e42588783fe411cd390dc610043f83d0a8287869d00602265ee4036d0527d002422522da019c610a2d5822d3812cc792c8782b2712a7691f6612d1592cd582c7572c3532b9522b04f2a14728745283431c83f1af3b2b8372b3362af3518a2517f212a81c2821b27719168131170d2670b2420a23f0922808224050c10103a00e3f8321f82e2e81e2e7de2e79e0971d9f6de385921158e2e57dd14fdbb4b20836d9f351162fcf21d0391c43fb5e2db4440a3d9ca14409f4409bd9c9940893d97914048fdf38de2d58440574404fd9c4d40847df34143f37e2f364403544a2d44629dd41c4041bd35154040b0380ae3fb4e2db243fa34049be2d7fe2d77e086f210584804be243640535d3d2f4051d0371ce080e48383e368245081463794a07548365e2b5843c57d415143c37c5f3643c2921f82e2d81e2d79e08712165920f58e2d57dd04fdba4be3e3b20736d9e351152fcf11d0361cd9e0fe3db4d9ca9d9c99dcf914468fdb98de2d58d9c564404f4154721536d9c33db927dd41c4001bd3c154000b0350a450b44408ae3c8840b1ce2eb4d9cb2e3bad440abd9ca24409b4089321c82d9c6fd9c6740465df363e2d584404fd9c4d40847df241e2f36dd41c4041bd35154040b0340ae2e824a269dd436d35270330a40a82e3a824506921936d7728e240ae2eb4d9ca24409b40793d9c3321a32d8b2b2182add41c4031bd3b154030b0310a483b4483584195143236214184809540b1c450364192f40b1c214584404f41547e391c4001b114154000b0300ae38b443fb3215aa43fa34009b21682e2f8043f794517120a55dce4de2336402351132f4021d02f1ce370e2130648383e36824508141e7941e7548365e2a5841e57d405141e37c5e364a129e3519483b4450b24507f41e774835841e514323641e20e36824508141e79e295841e57d3f5141e37c5d3643a21e3419 16 6 8 10 2 6) (i - 528) t
      else
        if Nat.blt i 624 then
          (dagLookupFast 0xbc0f7412dc3584dae0b5716a03cf53971f21363a2440d83930215e28bbc27588e80dba5b6836a8ad015866af0755a2a7112a92387458683210211ec63d027808d861a0433826508ca0194032026304c01958a1e342f344468022 0x43f8244078440704002b400274001940a0a43f3d450364192f40b1c419581d04e406454062b4061c4060a43f5926d584404f4404b1cf471b64343f1de391c4001b4001726c154000b0470ae393641b2dd4c2741b0b0460a4403d43f36419274191940b0a440592695882c3fe601cce20de4607c630043f8327582440792737026f6e1cd691b56526a5ae393626e3426b324022d1282724019229184020b0440acf3042680245083e5f8243f81e5d7c43f79451714516de355843f574024fe5b3640235d4b2f4021dc6a1c43fb44409e44099493914158d43f58440524404d4154143f3643f1c4151540a0a43f8243f1f40a0a43e03450b443fb225a7a43f774516f2643c450364512f4502740b1c440154510e43f044508245041450364612f4502740b1c440154610e43f044a45f43f3d450364192f40b1ce5f8225d8043f7941971e34582623de4d36419351272f250274191d0431c4191724b154620f45005261044468d40a0a41c4543f1c41c1540a0a450364192f40b1ce5e8225e734466525d364403541c2de391c4061b126154060b0420a43fb44006340a0a4508243f80450364612f40b1c43f8243f3643f1c41c1540a0ae5d8244081259784407141c6925a584404f41c47e5a1c41c1b1241541c0b0410a440a94069143f58440524404e43f3640a0a43fb4440b2440aa440a24409a43f8244074406674156343f5b43f58440524154543f3943f3640a0a43e0343fb440041e5c3840a0ae5b8243f81e39784067145059e4d58e5a524514f4514b45043e5841e28364001dc691c40017e5715e590ee390443f774546f4503645f2f4402440b1c4151243f364602740a0ae583641b351232f43f2541b1d0401c45413252004503d43236450592505848e4f48e4b4001d03f1c1212e24e8212014419821ca701b46c24d6040036400344002f11f2e400244001f4001c400004403d43f364192740b0a2462624a822450c247062465841958245464060a4405924b5843e4f2493f2483be571c400132440d4000103c00266822658125f7925c78257711f769263592605825b57258522564f1c9471b3432533b2513920e362553518b2d2541c1691b11e1524f0d0c20b03d0a24c0524303402b4406aa4068a419824357c4006f45d6441460400584003311d26c03224001c4198241570415684556440036400344002f4002c4002711c264001c4000ae4602da5b4414b3400abd98aa400a3d989ad988a41a83da48241481da37c41479de8704146d87869da067e066041a5ddf45cda25840257da03ecf436da034d052f4022dda02bda024d051f11b1e2411c2400ada003c0000 15 6 8 10 2 6) (i - 576) t
        else
          if Nat.blt i 672 then
            (dagLookupFast 0x8bcf113606e3ed07a5af481e80bce1784ce275be3360e69d2cb45858ae72591eaf955e0a8b95140a1892db223c438687010b1a0493a346d38c6a176b2ae04dc086a8f0e1c8c32b449e057e098a0cb419001cb0342050c0a0000a 0x4a55f4a4584a53d4a436419274a5114a80a4a6784a6684a5584a6524a64d28a394a5364a51c4a61913a0d4a50a4a5084340043fb4440b24a5ad29eac440aa4409a43e8a4a58929d884407f4407c2927a4407728c672896343f584403de633c43f36440331392743e2443f1c43f1a4401140a0a87808864044a4824a5804a5704a4584a53d4a4364a533138274a6244a41c4a41a4a6124a5114a80a298044a60043f8244080440704a55f43f5843f36440331372743e2443f1c43f1a40a0a297041362613526298904a788297664405e1344846422e7782440812948044079e6e70419694406129b5fe735844057419474403f29a3de66364403527a334192d13327440252611c4191b2301a44013e76114190bc620a29909296054400143f824405f4a53d43f364192740a0ad018243e75e63734475d440372943643e358782587821e431c40613d440d40601c610043f8244080440704a55f4403d43f36466274401140a0ae6a8243e81e757be637843e71e636845a61440592925843e4f8a63f8a63be701c43613d460d43601c6d00dd88244081e747b44079d01704066943f59e7358440578794787943e503ae6f364002dd45274000bc6c0ae728244081e717be4378e43704066943f59e6658e70528144781443e6f36e391c4001be401a4000bc6e0ac270444037e6e3643e35e633043e2d8782587821d011c43e1b40613e430a40609d440340601c61004a68813126406222721c49510130268a7b447cb28a7ad8a7a5878a2878928788a28d828a6744066f87c6c28c588a6528784d48b3a48a3987936878248141c8781987c0d12f0c2710a878088000028a888db5e8a7b4878b28a7ad878aa8789a48f8a289828787f8a67c48b6848a6787958814368783389d2c87c2743e242701c8781a878128000a800002a082d008129f7bd007929378d007128e68d986129c5929558d005729152d004f28b3f2883b29036d0035da02528f1cd001b27919da01312e0d26f0ada00922e08c000104a00e611cd390dc6100e401cd39152850ae4336d002c2862a40225d051fda0072840640201c6100e6db443eb3d00aad00a2d009ad00924008b44083e4282e637cd007843e75d007043e69d006787861d0158d004ee6136da023da01fda01126e0a40209e4408c610043f83e6c8244081e6a7c440758a7698a765dd85840247e673640229d48274020bc4b0ae6c82e428044079e427041969e6858e6b3d43f37e66364192d41929d472743f2126d1c4191bd0a1ad00124190bc0d0a88105d0182e637343e6d4475de423687825e611c4060fd440d40601c6100e6a8243e81e637843e71e636845a61e695843e4f8a63f4401de651c436134360fd460d43601c6d00dd8824408144079d017040669e68584405787947e503a43f37e64364002d40029d45274000bc6c0ae67824408144079e6178e62704066943f59e665844057e65524404fe614d8b5474403fe64364002de391c4001be471ac6b0ac030444037e423643e35e633043e298782587821d011c40613e620a40605d440340601c61004a55f4403d43f36419274401140a0a4405927a5843e4f43e4b8783f8783b4401de611c400134000fd390d40001c6100d488287c8140679d4478d4470406694066188359d475887c57d465287c4fd394d87c471d84687c3fd393dd45364002d40025d392326c1c4001bd391a40013d3912ce30ace30028182d0081d007927f78d007127b68d9861e425928058d005727e52d004fd004bd0047279451d73f1b83b27d36d0035da025e611d27c1cda013da00f2780d26b0ada00922c08c0001049004a55f4403d43f364192740a0a43f5f4505843f5626d54419494193322b322522240b1c419162691443f032760243f824406f415672746343f584404d1d4451b74143f1c12d1540a0a12b2e272824955a12a1443f59261584404f2714727043e391c4001b129154000b0480a 15 5 8 10 2 5) (i - 624) t
          else
            (dagLookupFast 0xaa0da457a209a0479d0d9a8a9612934b920591c190858d4d8854848f7f167d0879cd7807774374ca720b6b5b6a446650628f60885d8c581653d152074add484a44503fd23d0b3853348f2f942998241620cd1b17190814d1118d07e703d0000f 0xe908243e794a961e863643e2dd002b4a925d591f2520a4a909e540846001c78002d0822c980e4279e4271da4692b658dbf432cf3d2ad36e423528033da42d142272751d2601cda41b23d1ad0a172ce12d0a0fcb90b0500ae8f05dbe85d0045dbe1fd001925f0a40009e440840001c6100d014dd0133e5e1c4001be531a4000bc6c0ae6345da33de632be701c43e1be631941813d510d25e0a41809e500843501c6d00e663644035e42334192dd472725d1c4191bd0a1a4190bc0d0a2cb822ca73dbe5d2c936d0035d002d2932be0c252ac1cd001b27f19d98131410d25c0ad980923c08c570104f00e6db443e934148bda05bd0045d001925b0a41409e440841a01c6100e6d8241461e6136d361fc610040a82e8e82450692c536d7828e8d0ae6db4d00a243e9b4148bd00332c632da0232c422e431c41413d360d41a01c6100e6c824407944071e6a6f43569e8c5844057e6a5643547e8a46e853644035e6a334352dd5227e5d1c4351be521a44d0bc4b0ae6c82e6980440794407143569e7a3644035e69334352dd502725a1c4351be511a44d0bc770a44083e698243e7143e69e6367418614405de693643e3543e2de632b41825e701c43e1be631941813d510d2590a41809e500843501c6d00e8c824407943569e84364352dd502744d0bc6c0ae6a8243e79e63704186144037e65364182543521d511fda3112bb1043501c6d0040a8240978409332bc32418234091c4181140a5840a1c41811e52584404f4694743f1de8b1c4691b46917d55154180b2bc0ae8a8246979e4f7045069418372bd364692dd5528e4f192bb18e830a2c282e6381e63792c078e6371e6369da3612c158e634fe63472a345da33f2bf36e63352be34da3252ba242ab1ce631b27e19da31313e0d2580ada30923b08cf50104e00dd8b4400934020b04d0ae898243f8143f79dd87743771e5264e825843f57dd8554024fd4f49e353640235d0f344021dc751ce898243f8143f7941971e8868e815843f57e68554194fd4e49e343641935d0e344191dc091ce883643e3541825e801c40613d4d0d40601c7400e52824407143569e6360e504de5033e331c4351be4f1ae631244d0bc6c0a2b782d0181d0179d0171de3692b5602b658d0157d014f2904de02472b43a2aa36d013527d33da22d13d2720e1cda21b23a1a0c30b04c0ad00a9d0091d988944059e425843e53e6352d004e43e47d00454143fd0136d00192570a40009e4408c6100e6a8243e81e637841861e69584183fc6d00e6db4d00b243eabd00aad00a2d009a43e934148be618243e75e63742b172d006743e65d985fdf65be4258e635243e47d00454143fde83dd0136d00194400b2560a41409e4408c6100e6db443e934008bd0067da039d00192550a40209e4408c610045083e878243f7de857c43f79e72774377146c6de82584804be5b3640235e4e344021dc731ce7f16e8782e668043f7941971e81584804be663d45037e4d3641935e4d3445031e8624450214191dc721ce7e1646c0fe7073e663644035e43334352de391c4061be401a4060bc6e0ae2004e85824408144079e70784407143569e7a584404fe704d43547e84364352de832ce5a1c4351be4c1a44d0bc710ae7d04e828243f8143f7940671e8060e815843f57e6f554374fe283640035d0b344001dc701ce7c16e7f8241a81e207840671e206843759e7e5841a53e7d528144fc274d4004bdfc42e7c364001de591cc271ae7b12c270ac03002ae82e43812ac78e4371c2769e7a592ad58e43532ab52e434f28f4de434bdfc47df5432aa36dbd29e391d2541ccf41b2391ae4017cf40b04b0a2a904d00a9d0099d988944059e425843e57e635243e4fd004628e448783f8783bd013643e3540025e431cd001a27b1840013d390d40001c61004a6784a5584a6524a64d4a645467394a5364a51c4a6194670d4a50a4a5084340043fb4440b2440aa4409a43e8a4a5892a68843f824407f4407c2a47a440774406f1de671ba6343f584403d43f364403313c2743f1c43f1a40a0a43f8244080440704a55f4403d43f364662740a0ae6a8243e81e757be637843e71e636845a61440592a45843e4f8a63f8a63be701c43613d460d43601c6d008a7b4878b2878aa8789a4148a881828787f8a67c8786f48b68879582741c4521ae6db443eb3d00b2e79ad43eabd00aad00a243e9bd00928788b440832a582e637443e71d006f87861de85f8785d2a25be4258d0055e63522a35043e4fd004d8783f1dc3d1b939d0136e431c43e1bd00198781313b0d2730a87809e440880001c610043f83e778244081e6a7c440798a7698a765e785cdd8584405740247e72364022dd48274020bc4b0a4a58329e824a679e75744a6718a7618a75de74364a63540225e711c40213d480d40201c6f00 16 6 8 10 2 6) (i - 672) t
    else
      if Nat.blt i 864 then
        if Nat.blt i 768 then
          (dagLookupFast 0xe98dbd5b7a06f40db0fb30f5c2e84dc8238822fc55e45b8916c16ce2d981ae154b468e250469e0b3c027414b8c931121163c1c50a88870435ec73acb7094d825a0432c5630abe217812b1042ce6c64c8410e11b98205c2278011 0x44059276588783f8783b40001c610030a82ca0813097bca07930378ca071ccc613065930458ca04f2ff42ccc3fcff3b30236ca0352fe28d89253011ccff131490dc9e0105700d04362fc2a4ab25d5c1f2fb064ab01c060044083ca282d01584a55f4403d43f364042740a0a440592f85843e4f43e4b4083f4043b4401de9e1c404134040fd030d40401c060044083ca28243e7943e75ca0682f766851618515d44037e9e364022540221d371fcff072e10640201c060043f83e9d824408140469dd85840247d3827c0e0ae9d82ca28040469e6858e424add636e4230d322743f21c0d0ad0182ca23643c25d610dc0600dd8824408140169e685840147e6436d0627c7f0a43f59dd65844057e6436e6130e42588783fe611cd390dc6100e4258d38824088140679d617840459d325840857d2346d0636d39302f582ca081ca0792f378ccc61ca2592f458ca057ca04bccc3f2f2362f028d89252f11c2ef162ee0d056004a55f43f364042740a0a450584194940b1c2e91443f032ec02e9c364aa2dd62274aa0b0550a440592e95843f832eb82440791e3691bc652ea5ae9c364022d148274020b0540a2e80240a82409682e46640a364092c2e22a40023400074a45f43f3d450364042f40a1c40a5840a1c4081143f592e5584404f4084740443e9b1c4041bd03154040b2e40a40a5840a1c4081143f59ca1584404f4404b408474044343f1de9a1c4041b40417d03154040b2e20a45083e998243f79851718516dcfd602e35ee983640235d372fcfd242e1224021d2e61cccdb4404b3400ab40583d8a8240481cff5cd9958da0421471e0d31445083d108243f8143f794056dd0f5843f57d0d36d382fe971cd108243f79d0e58d0a42d0c36d322fe481cd0a164050fd0f8243f8143f79d0e5843f57d0b36d062fe961cd0d8243f8145059d0c58d0b36d38824088140459d3258d0636e9782409814097940a59e485840957e963604528d0a580450a2de82cfd81cfd79cfd71ca1592dd58cfd57cfd4fcff432dc36cfd352d8202db1c2da152d90a18d04319b4ca0b3ca0ab316aaca0a331192d898bca28331782ca0813157cca0793126cca06930d6830b672fd662fa641e2611bb5d31458ca057cfe3f31336ca02d2f92c2f62b2ed2acfe251441f0d90d2e70acfe092e0082df072d7060ce03c9b0105200e93832d082e6d81e6d7d2c27ce6d79e6d712a06fe0f69df765dd8592b758e6d57da547dc0432ae36e6d3528133da52d143272661cda51b23e1acf60b0510ae695843e4f4143fe701c41413e950d41a01c6d00440b5e42b443e9fe639e2d49c43e9bd009943e93d009147c8be0e8941a87df685e4258e635243e4fd004d43e47d00454143fdf639d013644721e431c43e1bd001941413d360d2650a41409e440841a01c6100e6a8243e6941861e6345e63194400b2640a41809e50084400543501e9400e93b4e42b2440a34409b41a932c17ae4277e426fe0d672d23ce7a3644035e423341a2dd422743f1d2631c41a1bd0a1a43f174370bc620ae0d04e89824806de9267e875843f57e6c554634fd5b49e5f3646335e5634e902c4631dc7a1c46c17e9282440794407143569e663644035e6b334352dd5a2743f1d2621c4351be551a43f1744d0bc790ae9104 15 6 8 10 2 6) (i - 720) t
        else
          if Nat.blt i 816 then
            (dagLookupFast 0x9b2b2ebe506c88c8f1115c61e6c1d0805af7c9d9b39cb70d6dc2daa73429670acc8d942b1c65deeb1d15b4281b4cda95251799fd93d9073bcdf41a0f338458f4a75132e22dc3f347830de9166c27a83aa858e075e07b80a2800a 0xea0b4440b3440a3d04a240793eb882d048040769e6f58e434ae70492ab48e9c36d042f4072deb72c32f2add41c4030bc7c0aead04e82b443fb34009be808aeb682e6f7c43771d0460e6f512aa50dc149e23364021dc831ceac1648383eb5824507d41e7941e7545069e2a5848353e824541e37c8636eb0304802deb58241e7945069e295848353eb4454833b41e37c8536eaf304802d43a21e828243f8140671eb4584394f4001dc701ce7c1632c82e6f81c2c71e6f61eb35932b58e6f53c2c4fc2c4be6f3f20636d0b3132a23c2c1d05b1c32616eb21340583eb182404814037d40575c2e6c40259eb05840253e7f52ddf4ee2736c2e1ceb18241981e21704046141959eaf5841953e7e52ddb4e4073f4053be263640521c2d1ce1811c050aeb08240181c2c704066141e59eaf5840153c2c4a4013fe2536e7c23c2c1cc040a32882de981eae791fa68dfe5932758de957ead53dfa4b1be42eac3732636ea8312a9301992c2051c0100a003003388233781332791f96933659334583305732e533204b1e7471bd4332d3732936313312a8301982d180292041c0da170c40b05a0a32504e9db4440ab40593dd882d0270ea05843c47d0841ccd1943c0bc0e0ae9db4440abca29a40593dd658ca24e43c47d0741d8a1943c0bc0d0add8b4440abd019a40193e6f58d014e40147d0641d99194010bc4a0aea0b4440b3d049a40493dd68240469e6f58e4352d044aeab1c4051b4050bc7c0adfa04ca25843e4f4083fd0136d041c40413d030d40401c0600d02b44af8b30e404ae01c0600ca282d0158d0042eab364052dd32274050b0590accdb4404b3d8a82d9958ea74214c1e323b4ca0b3ca0a331f92cff8b32282ca079cff61321583124a31e462fa4232036ca02d31d2cd862514b1f31c0ad860931b070d403c9c010580043fb5e9db4440b3e6aae440abd029a30a98865938658fdd8824408144e69ea0582f54c44e47d1b41ccd192de1844e0bc0e0aeaa8243e7943861ea9364aa25d621f4aa01c7800e9db4ca2b2440abca29a41993e6882dd6584404fca24eca24d2f44c41947d1a41d0a27ca11f2eb1c4191be991ad8a192dd18ca115ca01231810ca10d4190bc0d0a85205d01b444787ca25843e57ca046303448513fd04362f32a40025d5d1f40001c0600e6ab4e63aa43ea34ad8be70364ad25d601f46f01c6d00dd8b4440b3440abd019a40093e688244081d01703026e87969e6f58d014e2f24c40247d5f41d99192dc184020bc6c0aea0b4440b3d04aad049a4009343f83dd682e707ce437444071d0470d046f3016ed046c87b6987b65e6f58d0927e9c1c4021be981a2db184020bc7c0aea804e4336d00344ac25d5e1f30e18ea7114ac01c6100ca0a944059ca25843e5743e4f8513f8513bd013643e3540025d041c40013d5d0d40001c06004a5584a64d404394a5364a6284a51c4080d4340043fb4440b2440aa43e8a4a5893108843f8244077404674056343f584404a43f364042740a0a40401c6100d02b443eb3ca0b2ea6ad43eabca0aaca0a243e9b4088b4408330f8243e71d006430e62408614045dca25843e4fca04d4083fccc3dcff39d0136d0028d041c40413d030d40401c06004a5894405f43f584404e2f84c41941405192e5184401140a0a4408330c8243e79851618515dd0436ca02c2f72a40225d371fcff072e30640201c060043f83ea482440794046940565ea55cdd8584405740247ea0364052dd38274050bc0e0a4a583308824a671408614045de74364a63540225e9f1c40413d640d40401c82004a55f4a4584a53d4a436404274a80a4a6784a64d4a642404394a5364a6284a51c4080d4340043fb4440b24a5ad308ac440aa43e8a4a58930788440774406c3006a404674056343f584404a4403d43f364042743e2440a0a40408404044a4824a5804a4584a54a4a53d4a436404274a6244a80a40404ea48244081ea2804407940469440613055fea158440572764a419474403fea33ddd6364052d14a27440254050bc810a4050940505d018243e75e63734475d44037ea23643e3543c2543c21d041c43c13d610d43c01c0600dd88244081e747b440794016943f59ea158440574014740143e6f364012dd06274010bc800aea08244081e9f7bd04784086943f59dd658e434a4084740443e6f364040bc7c0ade9044a55f4403d43f364042740a0a440593005843e4f4083f4043be431c40413d630d40401c6100 15 5 8 10 2 5) (i - 768) t
          else
            (dagLookupFast 0xe2b3691d1c732ac82704eb942de3b22eb69a4ca7cb9d8e55185fe02a7d1df407c09f007b09e257805d84729dca07189c416f11b446a19a61680d9e1660d80c5aad3f646c8e3c2d5c9501b505c810b428d0338006 0xd01a9d999143f59e6858d01564404b401474403fe2f1cd0111c4a0a4470935ba934ca117089ca25935f58ca057ca0533534eca043ccc3fd013735e36ca0292b228d892520c0a06200d02a5ccd8d43f83ecb8244081d027f4407d4406d40469e196743f59dd8584404be6d4a48647e2e1cc0e0a44059ca25843e5743e5343e4344037d013643e29d0028d9c0a44081ec87f4407d4406d43f59ec7584404be614ae301c440b5ca2b443ea343e9f43e8f4088bcff3944037d013643e29d002844a25d9c0ac0600ecbb4ca2b2ca2a240493eca8a4407dca27b4406dca26bd9a67d8a63ec6584404be424ae2d1cc8a0adcc8245081ec958d02b443eb3ca0a24b28bca282ca0804b2612b1403453235722c0600d02b4ca09a4b18bec858ca05243e43ec539d9c0ac8900dd8b4d01b2440abd01aad01a2401934408bec7824406dd9967d9963ec65840147d9945e2f1cd0111c4a0a4470944037ca23643e35ca03343e3143e294401dd011c43e17d0016d9c0aca28240461c0600ccdb4404b3cffb241aabccc8a40583d8a8240481ec57f4037d4056dccc6843759d99588514bdf64adf31c35cb435bb2ca0ab359aaca0a33539accc8b35a8234a77ca07535673ca0653526316f5f3515bca25935858ca05735555ca053ca043ccc3f1e93dd01373543634434ca0292b028dc92520b0a06100e9db4d02ae49f933416accd63dd8584404be6d4ae2e1cc0e0ae9db441993ca26b3406ad8a63e2d1cc0d0a34d8cd9c0a34b62d9c0ad02b4ca0aa4928b3454cc0600e2c1c33f26ec01fd9c0ac0600dd8b440093ec48a33e48d994120a1cc880a34572d9c0aec30aca282ca06840461c0600e6c8240469dd858c4b0ae6c8240469e423333d1c4051bc0d0ac6100dd88240169c880a40b1c33d58408470600a34182d008133f78ec26134058d0047ec23f33e362ef1933c0aec10905f00ccdb4404b3ec0aaccc8ad8a82ccc68cc460d99584024bda04adf31c34fb4ca0b334caa347a2d898b34e8234a803497c34470e016134858ca043343423424133b4016c3d33a3934636ca0292af282090a05e00ebf8333582ea081ea07dea075c2e71cf86de825932c58ea0532ae52ddc4fdc44b20836d0d31cf81d05d1c3281643fb5eb8b4440a34409fd049d44097d0495408934048f43f59dd65844057440534404b4084740443dfa4143f37e6f3644031e433044a2d44629dd41c43f174040bc7c0ade904ebfb443fb3dd6b24049bebe8add67feb87bdd67340471e186fdf96beb35843f53e7a524804be9b3ae243645031e9b204051dc841cdfe164050f48383eb5824507de877c463794a0754506948365e2b58483534834343c37c8736eb13043c2d43c2933582dd681e1871dd661eb65932b58dd6532ad52ddb4fdc34bdd63fd0c3b20736d0c31d0c21cf71d05c1c32716cf713cf70fe66584404f41a47e391c4001b4000bc6e0ac2704d04a5d049533394dd65841a47d042f2ac2edc227dd41c43f174000bc7c0aeae04e72824408140869dd658e70524404fe434d40847ebd1c4041b4040bc6e0aebc04ea0b4440ab40893d046b3316add658d045240847df841dd41c43f174040bc7c0ade904ebb8245081eba58eb91ce8d16e240a 14 5 8 10 2 5) (i - 816) t
      else
        if Nat.blt i 912 then
          (dagLookupFast 0xe217b833623ea48d20b9e1b303634bb6c1575a907d182a08b3d126a44c05958b1e36265c2c8828d0405fe2bf427e02f811ea1b5de61a8aa65387240c40207628dc419c7308c5920a24114c20883c146450ac71484260c18d000c 0xee28243f794747145037ee1364743547431d702f4721d38f1c2bb02ee0b4417abede9a48393407593905841747d22422ba1eede1938e18eb70ad8eb444ab3d8d82da236da0281550cd8b0aedf8248371e9758d7b4aedc36e8e28ebb1ce3a0aedf8248371c0d58d7a4aeba1ce978240981c0d58edb362c5282190ad7b8244881d7a58d791cd780ed770038b82ede81ede6938a58ede47389363882837e1c2c40e32f0a218003a0b4ca0b3ca0a339ba2ca09be038b39f8239d8039c7fca071e036137d582c342315412b94039936ca0353983439733391322fa27e032538d2438c23387221771f32e1cd88131520d2170ac9d0106d00e89b4dd8b2dd8ae43fab4379bd0292db18edd87fdd874dd8732b772de26fdc66be825844e4fd6a49e3836dd82b44e1dc901cda71aeda16e89b443fab4199be8892e68732b672dc56beb6584194fd4e49ca246216364191dc091ccc71a4000bc6c0a38394dc78d2151c4000b06c0add882401694010bc8f0add8b440193ec48a3816ad9963e2f1c4010bc8f0add8824b569edd36d0627c4a0aedc8245071edb36d7930eb91cdd8b4d01aa440a341f93d015537f54da24537e44e6f3641f2dd692741f0bc4a0ae8858ec45643e4f4143fec4332b526e801c40013d450d4000106b00d02b443e9b4088bd041c40413d030d40401c0600db1b440793ca08a2b4484030b06a0aca282dd8b440093362484020b0690a4020bc070ad0282da7b4445b3cc78237662edab4ed98ae371c385b4d01b3382aad01a3da29337c8a384823808037d7cd0179e026937b6037a5c346552b84a314492b34819c451814132d36d872d15127379242121c378113770e0c60b0680a3750837404ed88336f82dd881dd875da871da86ddd869d0f6532c58da84f15049dd84721136d0f313692bd0f29cfb1d0671ced01becf1743fb5ec6b4440a3d01a14409740193d99914018fd998d4408bec65844057d015540147d9941e6f364012dd062744025e2f1c43f17d01114010bc4a0a44709ed8b4ec6b243fab41e9bec67fcbd6feb35841e4fd6649210364503141e1dc5c1ced70eeb58243a79d687345071e365848353e894d4834343a37c8e36480354b42936f82e6881cbd71e686932b58cbd4f14f49e684720f36d0e313682bd0e21cbd1d0661cdac1bed60fecc8de68584405741a47e6f364002dd45274000bc4a0aece04dd8b4440a340193e6f364012dd06274010bc4a0ad0fb441d9bd018ae323641d1dc081ced512dd8b4440b340093e688249e69c4a0ae898243f8145871e82584024fd4f494021dc8d1ce898243f8141971eb4584194fd4e494191dc091c36982d0181d0179de36936858d0157e1c4732a36da22d14e27cfa0b0650ad0fb44009b4021dc081ced48244081ed358ed241ed10aed0b4447b3447abdac82447813656aeb258d5f41c8c0aecd04ecfb444c9bece92ecc8ae3136cf91cecd1a4000bc6c0a362484020b0640a372823718135e791fd6936d613705936e58354573214b1eb471bf4336c3f36b3b329361712d14d2736a2520d1c0db17367113660f0c50b0630a364093630536101d9a9143f59e68584404be424a419474403f43f3be2d1c43f0fc0d0a40509 15 6 8 10 2 6) (i - 864) t
        else
          if Nat.blt i 960 then
            (dagLookupFast 0xef13d1379637089dd11b2234a6e7c6c0bd6c56a2dd3c2a50b441a764ccc8929d1f1a3a1468388150821fc53ccb7884ee0dcc434946396a5891ac1fce3b126c28ce29513298249287670dc417902a144a288050c100c300840004 0xef15f3c04c3bf3c2ca26d041c40713d220d40701c0600ca2953ba94cc58dca2492c948cc541dd6364192dd1a27e2d1c43f174190bc0d0adbe85dbe1fef00a4000940001c6100ca28243e79ca06885161d043640225d371f40201c0600e6636440354192dd4727dd51c4191b4190bc0d0add5584404f41547e391c4001bd7f154000b0760a3ba58d004fd0047de83f383363331cd001bda01315a0d3b90ada009c000107500cc582cc460dc7584474bdbe4adb91c3c1b43b2a93bea534c99ca08f3bc8e3bb8d3b88c1a289da9873b7853bd583ad56ca04fe043f3823634733ca0292cc28316272c826da9211821f3321cd89131590d21d0acfd05c9f0107400e9d8244079d027740469eed63eef584404be6d4a4bc43ea0364052dd382744025eee1c43f1743f0f4050bc0e0a440094050544001dd8b444097e6d963a894d02914058fccd8dd02863b584ecb82d027cd027b44079d027740469dff63dd8584404be6d4a44643ea0364052dd3827e2e1c43f174050bc0e0a40401c61003b38cd9c0a4400540401c06003ac8ce1985e3b0a4400540401c990044083d028243e65408614405de3c0a4400540401c9a00dd8b440493ec48a3b08821c1c43f174050bc810aecbb4440a340493ca26b3a76ad8a63dd6364052dd3227e2d1c43f174050bc0d0aeec043a640ec039d9c0a440054bb01c060040401eeb0043fb44046340a0ae6db43acac43e934088bec15bd00453ab0a4040940401c6100ca28243e7940461d043640525d181f40501c0600e9d82e6a7c4407940469dd858e72364052dd1d274050bc0e0ae9d824407940469dd636440354052dd1c273a51c4051b4050bc0d0a43c01c6100450364042f40b1c3a5584404f40847ebd1c4041b158154040b0730a3a882d00813a678d0071ec2613a75839e52d004fd00472ff45ec23f381363311cd001bec1131570d3a40aec109eea0107200ccdb4404b3ec0aaccc8ad8a82ccc68cc460d99584024bda04adf31c3b4b43b2b23b1adca0ab3ada2ca09bccc8b3af8234a6fca0653aa643a9633a3621a05fcff5d3a25b3ae5839d5239c51ca04f3554dccc3f1c03938036ca0292c728da9213301ccff131560d21b0acfd05c9e0107100e9db4d02b2d02b1440a340393dd882e6d6ce6a6b2c26aecb5844057d02563965440347ee046d8e4538b44db141ea03644f2dd6e27e2e1c44f0bc0e0ae9db4ca2aa440a3403932c16aca25539554d8d4538a44eb83644f2dd6d2744f0bc8a0ae6a82e637843e7147161e701c4ba13d7e0d4ba01c9300d02b4ca0a243e9b4718b39e62d041c4ba13d6c0d4ba01c9300d02b44b08b393324b901c9200440b5ca2b443e9b4178b44087ca258ca05643e4f4173fd0136d0028e63272c026d041c40713d220dd9c0a40701c0600ee982ecbb4440a3407932bf48e9c364032dd6b274030b0700a39a02d02b443eabca09a4178b44059e9e584173f4073bee8392be26ee71138e1040701c0600ca282d0136d0028d9c0ae9d82d02774b869d3841dd836e6d30e2e1cc0e0ae9d824b869ee658d3241c8a0aee658ee555edd36e6130dd41cd02824b761ee536ee41fc9200d388240881d3258ee455d2346d0636d3630d351c39682ca081ee361395583934dee33f394363921f37f1c2c61621a0a06f0040ab4409a22bd404093338f32417234091c4071140a8240a36472232bc14 15 6 8 10 2 6) (i - 912) t
          else
            (dagLookupFast 0x5956a43b3e2a6c44acb82cced61acbb4066704c81980430005f82ba15720ab4c46c07950e439a882f18532ca0192c51f98381c48a084303b4001c0000000 0x3d9833cd823b4813a07d35c793236d1f3691c365385593725834f573194b2d54a1a54718443338361732d161272221c0dd170c90b07c0aee989440814407d44079ca2774406d4046940565d8a6343f59ec658440574404be424a48647446434403f43f3beb8364052dd322744025e2d1c43f1743f0f4050bc810a4050940505ca282ca08043e71414612d440d041c41413d850d41a01c0600ca28243e7940461d043640525d181f40501c060040583d8a82404814037d4056def56843759d99584be4bdf64adf31cca2b53deb4ca0a33b2a1ca09f3dd9dca09b35b99ca08f3dc8dccc8b1f289cff873db85ca2593d858ca057ca053ca04f3594dca043ccc3fcff3b1c239d013737136ca035ca0292d328dc925da9213371ccff131600d2210acfd05c9e0107b00ecbb1e9dad43fabecba9e9d9d4059bcbf99e0095ed88243f75e93744806dd0268db164ebf5843c4fd8249e3f364503143c1dc0a1cccd1a43c17de616440a7ca2a5440a3ca2a144097ca29540493d9a914058fd8a8dec6584404be424a44643dd6364052dd3227e2d1c43f174050bc810a40505d9a04eca4debe1c40413d250d40401c9a0046d01c0600d02b44178b3d6402d22640701c9a00db1b4440a340493e9b364052dd18274050bc070a3d31ee9b364052dd18274050bc070accdb4de6b4404b3d9ab2e0792e078ad8a82eec7fed7588524be0d4a15f26e081c3d9b4ca2b33d8b2ca2a3d9a933d78a3ae7f39f7bca279358773226bd9a691ee671c16337058ca24b2d14acc5433d53e3d43a33636d8a2d15e273d2242201cca1173d10e0c80b07a0a3d008d8a053cf04e898336f82e9d81e9d752d074de571dc86de9d69d106533558cfc4f15d49e9d4721f36d1031d1029cfc1d0791ccfc1bcfc17d8a8ddd6364052dd32274050bc0d0ad9a04e6c824407946d69e66364ab2def4274ab0bc0d0ae9db4440a3407933cb6aef3632cf48dd6364032dd6b274030bc0d0aef204d10b443fab4059bd0c5843c4fd0749e3e36ca12043c1dc091ccc50ee9d8240469c8a0ae9db440593d8a413c840c0d0ad10b443fab4059bd0e82ca174ca15cd0c5843c4fd074943c1dc091cca10ecfcb4405abcf758d9446d0741c340ad8a04cfcb44059bd9a9ad9a924058bd9a8aed68285275e8f74ef268cc55ccf758d074915c48d8a3ed9e36ca120c021cd8a1a09e00d9a674050bc810a3cd823bd8135f791ff693cc613845936e5834e573174b2cd4a1a447183433ca3f3c93b334361722d15b273c72521e1c0dc173c60f0c70b0780a3c5093c4053c301d01492cb48dc741e3d1c43f174020b0770a 15 6 8 10 2 6) (i - 960) t)
def s27Data : Nat → Nat × Nat := fun i =>
  if Nat.blt i 512 then
    if Nat.blt i 256 then
      if Nat.blt i 128 then
        if Nat.blt i 64 then
          decodeNode 10 23 0xc87c00d0f86281d80203c009076326009e8815310c2a61c854c380a92861524dc2a3140643280c92661500403049685492c0a8c861518dc2a3158546200a8628010c502802180431409806e0118802218a046028088066010c502019803c3140780560118801818a0360400606280c80a01801380431405803e013d100761c00e92d01d2580398800718a01e32601c6280380200c02100e3140280640380200801500e01d00805002803c020140060090080100080fc00 (i - 0)
        else
          decodeNode 10 23 0x140fe01a1f801200bd1002621804c39009e883cb0e0029280ea3141d86903aa50c0218a0e633c1c926e0124b06e3140dc0281b9266013138690270d203e1a403a34a4b4027a20c8c3819003a32002464496004643008c6e010c50601980be62b009e882db0e05b4960b66200086282c8ccc021a00a632814c0782a8c50530080a6327009e881db0e03b4a10769320ed25a1da4b03b3100763350ec63a1d99004531408a03c114018228c543b61c07c9420f92641f00c43e (i - 64)
      else
        if Nat.blt i 192 then
          decodeNode 10 23 0x3100fc3142f869c3f0c50bc1a10fcf442e4c405c8cf87e4961683142d86605a0c50b419b0fc6202c86643f0c50b01950fc92c2b864a3f3d10a261c944c3828925a5124b0a249614c620298c4c5124b0a318e9466202886483f0c687e0270fcc382712584e80609c0210fc02826807c3f0cc09801b0fc0402540504a80c87e0150fc6202480523f3d108161c902c3820525a40a4b08149611431422864c40a4b08818a1020422058704280c88131010602a2040104080a07e (i - 128)
        else
          decodeNode 10 23 0x61c1d2c383f00207ea4b0fc1949d201c3e9e887a8070f84961ee6343d40787a8c54e90041e60313c8628748070f061c1d40303b8628750070ec61c1d60083a8024748c68e500e1cec38398628728cd8df1999be620388c60708cacdf1939be0190064a065bd10cb61c19692c32cc64658c94cb027196f443580846580f8cb1981a603632d870688100cf01419e03232c05465bd10cc00419600f0064a03f3d147e7a20fcc391f98703f24b07e61c184620308c643f30e0c0 (i - 192)
    else
      if Nat.blt i 384 then
        if Nat.blt i 320 then
          decodeNode 10 23 0x1427e9324612588c3d113c31ba3004c4e98729781053401aa683404d46689a80653461c25e0104c98709824b13019b25e6354612849480712c61c2566364a92809498851861c23e94247c65092a4c91f018a3e01c4898709080d92000ca3e620460c408e0c511c18f2306204646288c8079183131bef4444987089004114496a2492c448c406f8d0cdf19b9bef4439402086b0e0e54961ca01c429870849880e500820ef4440c03882bd110418a20631b39403c80004100 (i - 256)
        else
          decodeNode 10 23 0x3192ea6205d466cba8cd5750272eaf445e8084ba80a17801f2ea02a5d4010ba809c019282c6f4458d870b1a539634a12c693e58c660b6a4d9634992c692c58c628b48cc963192ac631458c09cb180f96301b2c601f005e886fb10cdf00c2bec3937de88ae00655c61c1be6485692866f98815831e2ae93737c650a9a4b1540142a693337d25a6fbd114e61c29c0295392586f8c714c3199bec38528c80a298814518e28a620518038a2989cdf7a2230c384612848c188140 (i - 320)
      else
        if Nat.blt i 448 then
          decodeNode 10 23 0x61c34e0186f9258d39881bc319b4ef446e8c82d818a5b04a636c9346d8c42d80065b43103606206c4628d88079b031934e62069c684d38d05a702734e3306a806cd380a9a700434e0330064a0c33d11861a4346c4e618678d0b1098661f30c028679870c324b18631930c030664018cc98818631832a630658628ca8cc986198b0cf44635870c6a4b18d31031a314634024c68cc18618a316326619870c48c518649e30e04261805600c941757a22eac4e5d5870baa4b175 (i - 384)
        else
          decodeNode 10 23 0x61c3ea9497d5258fa9929f50243f400c7e8c40fa8d25f518a3ee3267d4628fa810c0192838af4e71409cf800a1f07a238ac3871527ae2bd11ec49638a63e714c6ae280f1e831038a33d7164a0f1c941e418a3c632771403cf0bd11c949e392f44775870ee8cd5c97a23b0010769870ec8061d818eb93250739870ea9901ce7a23a001c749870e88c61d031439c04873862ae48021cc01eb9400d728628e48c99c57a238e31471409ce280dc0192834ef4e69de88d3b105a7 (i - 448)
  else
    if Nat.blt i 768 then
      if Nat.blt i 640 then
        if Nat.blt i 576 then
          decodeNode 10 23 0x9c48f448a587114a50a2949945292c8a4c41148c662931246e3158a52851924ca3200ec640118c862914b0e22f18a45e0358a46291680762961c4543198a801114804a2461c44e04089405112803e24193002f448118870230e6047a243ec38811287023d121c49bc086288612590c8ca218499c08f4484d89d09b0e21400842692d811e890730e60e61c41c01183925902190e0431bc0892c828c57023d120561c40a92c8140350298820418a00202880a4a0fab125f5 (i - 512)
        else
          decodeNode 10 23 0x4a14f09329e12593c1882781a14f0c389e866b3c00667818ec4800c9d9e89340cf6743214d0f449c866f380cce703204d062a9a1871360c666c3144d003c9a18713480326818ac48f4490d8872180d26461cc8603598401d30b0e2434a1c8693d9752592ea50a4349bc86c389652852ca4ca43321c8663790cc5721988243019c8600894806321b0e25000cc86f4493808526803e4361c488f4492806f2200ce4400848ec3891866d22806644006c86314890c41200c5240 (i - 576)
      else
        if Nat.blt i 704 then
          decodeNode 10 23 0x49657462aae92595d8c52bc18e57602aae92651224b6247a2568c38ad00855a00cab44964486438912795898de24315c48f44aa587154a50aa949955292caa401d549882241a1c4804ca99e895130e2a449854403da8866f123d128861ed10f48a740994eb0e688020d2c035a580274b0d32971a052e00fa598714424b2944a1510c38a492654424b288310510342a21e894630e28c01bd1004ca29e894480ce8819ac48328a1062942804284199c4831f891e893c30e278 (i - 640)
        else
          decodeNode 10 23 0x1995fc326bf86816b8ca2fb0085f633eb5c6556bb0e2f81a05ee329b5de897730e2ee4a15dc92cbb8c41770c9aee18d5dc019bb86516b8032ec7a25d003cba1871748032e818a5ae620b85871720c52e40205c2314b8805170804ad7008daef44b618716c24b2d83105b0319b606296c009ad80085ae327005e89122522d4621c48034b49873123d12ce01ad9c01eb3987112250e247a259293db2525964a50a2449bc48628b112596280a2c4499c48f44ae98715d250aba (i - 704)
    else
      if Nat.blt i 896 then
        if Nat.blt i 832 then
          decodeNode 10 23 0x4a167892ccf18719e8c533c198674031ce8c5600bd1325621e4ac39c95e899ab0e325324666943c94c7998a4df2519465e933c9525b92bd132a61c654029ca925992bd132661c64c92cc9801d92988001928636f44c6d8718da4b31b1a7636336c6c6558d8c531b008e363330064a16b8073187a25aec4eb5d87d6bb0e2d74965ae63eb5c69d6b8133107a261c33cc386856bbd130c1a0daef44bf987b7f3d230702660ec39bf808382b0e2fe4a15fc92cbf8c417f30e300 (i - 768)
        else
          decodeNode 10 23 0x49a6fc334df987dba013b740216e803edd0055ba00777400d6e833cdd8025ba003b74496802f44d85887b0b0e7617a26dec38d84087b080df61019ec202bd85e89b430e36800eec201bd84c79b2804f61007ec2630d88013b0a4b00161c6bc92cd78c8600c943517a76a2f44d4589da8b0e3510146ae93dd4526ba8a4b3513276a233dd4407ba898dc01928674f44ce8691a6b13b3a19e696c42ce987d9d30e33a4a767492cce9279a2990b3a199674331ce9e899e30e33c (i - 832)
      else
        if Nat.blt i 960 then
          decodeNode 10 23 0x1a77ec49edd871db8d2bb71a4f6ec38ee4629dc8d23b7024f6e943004091dac943a21a4766f4ee89e93d10133b07a2744c38e8929dd13d23ab18a75633ee8867bd13d13a461c748942e91871d28c53a419e74403de8926e00c943877a270e33ce79885c3b107874a770e00ce69259c398ab87314f0ef44e49871c924b39231af24025e48c51c3b0e38e31071e31ce38055c380a7877a2710c38e21259c40c9b8801470e9330064a1ba3d1374324706c4edd0c79c0b10b74 (i - 896)
        else
          decodeNode 10 23 0x7a2003250f6d293ed8d27db024fb6c430064a1e7bd3bcf02779e330f5806de780cbcf0127a602af3c035e7804bcf00779ec39005e89e1810fc331e796037f0c067e18cc3c8015f8601bf0c027e1803fc3004f86c380064a1db98d3bf (i - 960)
def s27Tags := dagTraceTags s27Mask 256 (dagTagBases s27StockWords 0xf00f1c38e73830c63873f33534929f75afaac90449941117c226a817a321e1d2cf8c9036e6262c3437cec60eb0f1dfcf4ca333e8e00f1796d9fc4c2fc94aafac2f8a5e2c959c3fa5a3088d3b61fa147e0a81fa8ef9fbd71311027db8fb4c41b6ac049ba34d7b0b9d26e738d08b5574e2635ea4f39568ffed2ff8c11451df5e9d9067bd628731b08c549363a13c13f435209ec4550884100f6cbb2a51a3917ac863088aa2c37f22b1358610ec92977c8b6a7002ffe8c2e5efafd8e123ea87efbc 0x220020100000004010201002040c011080384b004184801082008002222121529d540a6163266616e4cfc780fbf2baec0586206a242915ef79ec4c4d8d4a9eadc9875eaecdfbbfada30eab53b1bb7576fa83b6dfb95aff978b927bb8db9c499681805e0144e2c08867496811297064e06782a09e00613bcf0930001451dc5e8599c5ffbfedf3befde35fffb1b1f3fcef72bfe4ffb04e7f8f6dbb7a59f99d7acceafaf594d31817481bba186eb48fbf1dea78fb2fcb96f1b7b691e1a3eaa7e9fe 256) 11 s27Data
def s27States := dagTrace s27Mask s27StockWords 11 s27Data
def s27Active : Nat → Nat := fun i => unpack 0xf07de07bf07703ee001c83b906722ee095c9bb80f722ce55dd83bd07783ee411c003904720ae411d023914728cec15e8239547028e001e13b9565a08f41dc0238253c1ee014d02ba05302ee011c023807704ae0ddc13b824784ee011c13b825304ae890f87ba05700ae094c02aa05740ae07dc023a0f7208e814c82382c7c3ee071c0fb80c50fee1394a3384e709ca071527281c701800314063e0f7c18f411f063e0c7c18e831d07ba04744ae89dd12ba24709cf031c06381f701ef49dc2fb82c705ef031e07b8177418e001d063a047008e011c06380c7448e1b9c0638047018e0b5e063c0c7068e035c0638007089e1a3c20784370b6e11de313d667818f135c373a6e7085bd15c2eb842708ee119c22f857708ae15dea2b847708ee919c2f3846548c7935c229845308a6915c02ba45708a6155c2338007860f4d1c003800704a60d1c12b8347c18f8f1f1e38207008e031c103c125824f0c9e092800740ee015c02be357c0ee8d9c2f38157c1ce815c05b805721ae41dd86bb0d7872e014e05b8015a3ee095e8f380d7012e025c04b8005002a411c002008700aec31c143a01441ae035c043857580af01dc3f38094012a025425a84e508ea939c25384f349e606142529014222e015c08a819703ae065c04a0094012e025004a809781cf025e023e0c7850f0a1e043c0d7810e025c00980d701a6090c02980530086014c021825314a6014c02980530586138606040c301ae035c0638053018e030406000c00182030c06382c701ae031c06b82c3018e196c26386f309c6084c0218253018e0b1e1908203012600460fb80d401ae17cc06b80930126004400880c70000010000100000000000006b805100a6031004980d70526024c0200007008e000000000d3012611c6028405300a61bcc05880d100e2035406b84b70162024004881910122034006b801001ae0000003800001ae035c04b8096012e015c048859701ae025c06b824400ae011004a00d715ae01440288853258e031400880d700be0b5c063829701ae015006b8097012e000004900d7012a00000410000000000000000096012e025e0fb81d781ae024c069805301ae035e149c2938205031c00880948801001204b80900120024c0480091012a065804b80930120164c0d885930006001c84390c7200e401c863c277218e5396842d0c7218e031c13b805501ae431c0438047018e035c043840f294e031ca738007200e0a1e0938007000e10be07bd077808f03df063c3070a4b0896183e07701af034e843c007806f03de0fbc42783ef551e07bc1f7c18f0c1e393c527860fc1de02a000003ad575e03041f3818e020802005d300c00000000000009e2000000000920000000000000000100005806b0000002c020806bc0d3a3cf421e033c0070aef159caa385470a8e0d9c1a381568aae01020298571000000000ab001000ae00000a801770aa6571ea23c1470bee0d5c1bb81f722ee151e03bc04784af09de12bc277a0ee119e17be247828e1d9e133c347c287011b123e243c1ef815e02be25786af815f02be057058f0b0e17bd0c7818f011e023a5b74b8f97dc2e3a3870bae161c163e1c74bee17df2fb81e503ee8fdc0fba587826f059f1f385f78b6e455c2ab857703af05dc16bc3f342af469e113876787cf049c003c307828f4d1c0039147000e094c1a3a21604ae0d1f0638222478f8f1f1e38207008e031c103e047c6ae001814381d7850e00981c3c3970426010c12982020186031c163814087ae0000120000000000000000000000840000000000000040a4c06280000000000006b01d7000e084c0410086012c00000000000012c0a5e0810196852600980cb02930406001c8038096070e0a1c003c307860f001e003c107a28f000e081c0470000000000000000085411c0004002820400000000000000400000000000000000000000046000000000030000000000000000000000000000014043800f041e803c007068f085a1abc347470e001d29bb5574bae8c5f2e9a3174aee17ddaf3817786ae0d9c0ca0197036a06dd0f3a19743ae945e29bc5478a8f971f2e3c10701ae035e2e980c7ab0f569e293d5c78a8e451c8c38147c78f80572abd5878b8e071d0e395878a4f461e083c107860f041e183c307040e001e1818003820f041e083a11703ef07de1a1810703ee559eabb815703ef161c2d3c5f783ef041e083c12782cf049e0b3c127008e001a0918007824f00bc8a181678087019e093c1274a6f95de28380078a0f551c003800706ee8015029c547402a815e2a3c0f70bca071f2e3e37781ee4ddc163e5c7000e011c06380c7000e143c293a4170aa6159e083c107860f041e02be557010e169402ac0d7032f165c009804300a6031c16380c78606024c24880d5012e015604840d7000a20440428095012e025004bc0940b26000c003c587ab0e401ea83d5872b0a4714ac38095a10e021c28785872a0f041c0039187020e461c083d5872a0a15962a3a1140aae461c0a3c587810b961c2c2a5a5cb0f561e293c125820b0596082c127000904060829105024b44160a29105028b0415292e517824f071c0038007 15 i
def s27Check := dagGuidedNode s27Mask s27Goal 992 s27Chart s27Cuts s27States s27Links s27Active s27Sample s27Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Roots : dagCheckRoots s27Mask s27Goal s27Chart (dagKnownCloses s27Goal s27Cuts) s27Witnesses (dagRef 992 s27States #[] (dagActualLinks s27Links) 0) s27StockWords 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block0 : treeBlock 0 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block16 : treeBlock 16 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block32 : treeBlock 32 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block48 : treeBlock 48 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block64 : treeBlock 64 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block80 : treeBlock 80 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block96 : treeBlock 96 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block112 : treeBlock 112 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block128 : treeBlock 128 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block144 : treeBlock 144 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block160 : treeBlock 160 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block176 : treeBlock 176 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block192 : treeBlock 192 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block208 : treeBlock 208 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block224 : treeBlock 224 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block240 : treeBlock 240 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block256 : treeBlock 256 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block272 : treeBlock 272 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block288 : treeBlock 288 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block304 : treeBlock 304 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block320 : treeBlock 320 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block336 : treeBlock 336 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block352 : treeBlock 352 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block368 : treeBlock 368 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block384 : treeBlock 384 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block400 : treeBlock 400 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block416 : treeBlock 416 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block432 : treeBlock 432 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block448 : treeBlock 448 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block464 : treeBlock 464 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block480 : treeBlock 480 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block496 : treeBlock 496 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block512 : treeBlock 512 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block528 : treeBlock 528 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block544 : treeBlock 544 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block560 : treeBlock 560 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block576 : treeBlock 576 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block592 : treeBlock 592 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block608 : treeBlock 608 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block624 : treeBlock 624 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block640 : treeBlock 640 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block656 : treeBlock 656 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block672 : treeBlock 672 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block688 : treeBlock 688 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block704 : treeBlock 704 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block720 : treeBlock 720 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block736 : treeBlock 736 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block752 : treeBlock 752 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block768 : treeBlock 768 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block784 : treeBlock 784 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block800 : treeBlock 800 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block816 : treeBlock 816 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block832 : treeBlock 832 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block848 : treeBlock 848 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block864 : treeBlock 864 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block880 : treeBlock 880 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block896 : treeBlock 896 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block912 : treeBlock 912 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block928 : treeBlock 928 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block944 : treeBlock 944 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block960 : treeBlock 960 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block976 : treeBlock 976 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Blocks : treeBlock 0 992 s27Check = true := (@treeBlock_merge 0 496 496 s27Check (@treeBlock_merge 0 240 256 s27Check (@treeBlock_merge 0 112 128 s27Check (@treeBlock_merge 0 48 64 s27Check (@treeBlock_merge 0 16 32 s27Check s27Block0 (@treeBlock_merge 16 16 16 s27Check s27Block16 s27Block32)) (@treeBlock_merge 48 32 32 s27Check (@treeBlock_merge 48 16 16 s27Check s27Block48 s27Block64) (@treeBlock_merge 80 16 16 s27Check s27Block80 s27Block96))) (@treeBlock_merge 112 64 64 s27Check (@treeBlock_merge 112 32 32 s27Check (@treeBlock_merge 112 16 16 s27Check s27Block112 s27Block128) (@treeBlock_merge 144 16 16 s27Check s27Block144 s27Block160)) (@treeBlock_merge 176 32 32 s27Check (@treeBlock_merge 176 16 16 s27Check s27Block176 s27Block192) (@treeBlock_merge 208 16 16 s27Check s27Block208 s27Block224)))) (@treeBlock_merge 240 128 128 s27Check (@treeBlock_merge 240 64 64 s27Check (@treeBlock_merge 240 32 32 s27Check (@treeBlock_merge 240 16 16 s27Check s27Block240 s27Block256) (@treeBlock_merge 272 16 16 s27Check s27Block272 s27Block288)) (@treeBlock_merge 304 32 32 s27Check (@treeBlock_merge 304 16 16 s27Check s27Block304 s27Block320) (@treeBlock_merge 336 16 16 s27Check s27Block336 s27Block352))) (@treeBlock_merge 368 64 64 s27Check (@treeBlock_merge 368 32 32 s27Check (@treeBlock_merge 368 16 16 s27Check s27Block368 s27Block384) (@treeBlock_merge 400 16 16 s27Check s27Block400 s27Block416)) (@treeBlock_merge 432 32 32 s27Check (@treeBlock_merge 432 16 16 s27Check s27Block432 s27Block448) (@treeBlock_merge 464 16 16 s27Check s27Block464 s27Block480))))) (@treeBlock_merge 496 240 256 s27Check (@treeBlock_merge 496 112 128 s27Check (@treeBlock_merge 496 48 64 s27Check (@treeBlock_merge 496 16 32 s27Check s27Block496 (@treeBlock_merge 512 16 16 s27Check s27Block512 s27Block528)) (@treeBlock_merge 544 32 32 s27Check (@treeBlock_merge 544 16 16 s27Check s27Block544 s27Block560) (@treeBlock_merge 576 16 16 s27Check s27Block576 s27Block592))) (@treeBlock_merge 608 64 64 s27Check (@treeBlock_merge 608 32 32 s27Check (@treeBlock_merge 608 16 16 s27Check s27Block608 s27Block624) (@treeBlock_merge 640 16 16 s27Check s27Block640 s27Block656)) (@treeBlock_merge 672 32 32 s27Check (@treeBlock_merge 672 16 16 s27Check s27Block672 s27Block688) (@treeBlock_merge 704 16 16 s27Check s27Block704 s27Block720)))) (@treeBlock_merge 736 128 128 s27Check (@treeBlock_merge 736 64 64 s27Check (@treeBlock_merge 736 32 32 s27Check (@treeBlock_merge 736 16 16 s27Check s27Block736 s27Block752) (@treeBlock_merge 768 16 16 s27Check s27Block768 s27Block784)) (@treeBlock_merge 800 32 32 s27Check (@treeBlock_merge 800 16 16 s27Check s27Block800 s27Block816) (@treeBlock_merge 832 16 16 s27Check s27Block832 s27Block848))) (@treeBlock_merge 864 64 64 s27Check (@treeBlock_merge 864 32 32 s27Check (@treeBlock_merge 864 16 16 s27Check s27Block864 s27Block880) (@treeBlock_merge 896 16 16 s27Check s27Block896 s27Block912)) (@treeBlock_merge 928 32 32 s27Check (@treeBlock_merge 928 16 16 s27Check s27Block928 s27Block944) (@treeBlock_merge 960 16 16 s27Check s27Block960 s27Block976))))))
theorem s27Known : Known s27Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s26Stock) s7Stock) s14Stock) s19Stock) s24Stock) s15Stock) s10Stock) s17Stock) s23Stock) s22Stock) s8Stock) s5Stock) s20Stock) s16Stock) s9Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 12 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s27Known _ s27Roots s27Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s27StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446741828307792373 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0xfffffdf533a031f5
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s27Stock
  have size := hcsLower (n := 6) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h
  exact size

open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [2, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [15, 16]⟩], 17⟩
end PEqualNP.Outside.V_meta_128858__k12_aux

open PEqualNP.Outside.V_meta_128858__k12_aux in
theorem PEqualNP.Outside.V_meta_128858__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446741828307792373 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446741828307792373 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
