import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25812_aux

open Finset
open scoped Classical BigOperators Matrix

private abbrev Q := ZMod 2
private abbrev Pos {C : Type} (k : C → ℕ) := Σ c, Fin (k c)

private def turn {C : Type} {k : C → ℕ} (e : Pos k) : Pos k :=
  ⟨e.1,finRotate (k e.1) e.2⟩

private def faceOf {C F : Type} {k : C → ℕ} {l : F → ℕ}
    (i : Pos l ≃ Pos k) (e : Pos k) : F := (i.symm e).1

private def bit (b : Bool) : Q := if b then 1 else 0
private def natBit (b : Bool) : ℕ := if b then 1 else 0

private theorem bit_inj : Function.Injective bit := by
  intro a b
  cases a <;> cases b <;> decide +kernel

private theorem bit_surj (x : Q) : ∃ b, bit b = x := by
  fin_cases x
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

private theorem q_add_self (x : Q) : x+x=0 := by
  have h : (2 : Q)=0 := by decide +kernel
  linear_combination x*h

private theorem q_swap {x y : Q} : x+y=0 ↔ x=y := by
  constructor
  · intro h
    calc x = x+(y+y) := by rw [q_add_self,add_zero]
         _ = (x+y)+y := (add_assoc _ _ _).symm
         _ = y := by rw [h,zero_add]
  · rintro rfl
    exact q_add_self x

private theorem bit_same (a b s t : Bool) :
    bit ((a != s) == (b != t)) = bit (s == t) + (bit a + bit b) := by
  cases a <;> cases b <;> cases s <;> cases t <;> decide +kernel

private theorem bit_same' (s t : Bool) :
    bit (s == t) = 1 + (bit s + bit t) := by
  cases s <;> cases t <;> decide +kernel

private theorem rotate_val {k : ℕ} (i : Fin k) :
    (finRotate k i).val = (i.val+1) % k := by
  cases k with
  | zero => exact i.elim0
  | succ k =>
    rw [finRotate_apply,Fin.val_add_one]
    by_cases h : i = Fin.last k
    · simp [h]
    · have hi := i.isLt
      have hn : i.val ≠ k := fun he => h (Fin.ext he)
      rw [ite_eq_right h,Nat.mod_eq_of_lt (by omega)]

private theorem sum_rot {k : ℕ} (f : Fin k → Q) :
    ∑ i, (f i + f (finRotate k i)) = 0 := by
  rw [sum_add_distrib,Equiv.sum_comp (finRotate k) f,q_add_self]

private theorem bits_card {T : Type} [Fintype T] (f : T → Bool) :
    ∑ e, bit (f e) = ((univ.filter (fun e => f e = true)).card : Q) := by
  rw [←sum_boole (R:=Q) (fun e => f e = true) univ]
  apply sum_congr rfl
  intro e _
  cases h : f e <;> simp [bit,h]

private theorem bits_nat {T : Type} [Fintype T] (f : T → Bool) :
    ∑ e, natBit (f e) = (univ.filter (fun e => f e = true)).card := by
  calc
    _ = ∑ e, (if f e = true then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro e _
      cases h : f e <;> simp [natBit,h]
    _ = _ := by simpa only [Nat.cast_id] using sum_boole (R:=ℕ) (fun e => f e = true) univ

private theorem q_mod {s t : ℕ} : (s : Q) = (t : Q) ↔ s % 2 = t % 2 := by
  constructor
  · intro h
    have h' := congrArg ZMod.val h
    simpa [ZMod.val_natCast] using h'
  · intro h
    rw [←ZMod.natCast_mod s 2,←ZMod.natCast_mod t 2,h]

section PlaneAlgebra
variable {C V F : Type} [Fintype C] [Fintype F] [Fintype V]
variable {k : C → ℕ} {l : F → ℕ}

private noncomputable def incident (i : Pos l ≃ Pos k) : Matrix (Pos k) (C ⊕ F) Q :=
  fun p v => (if v = .inl p.1 then 1 else 0) + (if v = .inr (faceOf i p) then 1 else 0)

private theorem incident_apply (i : Pos l ≃ Pos k) (f : C ⊕ F → Q) (e : Pos k) :
    (incident i).mulVecLin f e = f (.inl e.1) + f (.inr (faceOf i e)) := by
  classical
  simp [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,incident,add_mul,sum_add_distrib,
    ite_mul]

private theorem clause_sum (i : Pos l ≃ Pos k) (g : Pos k → Q) (c : C) :
    (incident i)ᵀ.mulVecLin g (.inl c) = ∑ p : Fin (k c), g ⟨c,p⟩ := by
  classical
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,incident,
    Sum.inl_ne_inr,ite_false,add_zero,ite_mul,one_mul,zero_mul]
  rw [Fintype.sum_sigma]
  trans ∑ j : C, if c=j then ∑ p : Fin (k j),g ⟨j,p⟩ else 0
  · apply sum_congr rfl
    intro j _
    by_cases e : c=j <;> simp [e]
  · simp

private theorem face_sum (i : Pos l ≃ Pos k) (g : Pos k → Q) (a : F) :
    (incident i)ᵀ.mulVecLin g (.inr a) = ∑ t : Fin (l a),g (i ⟨a,t⟩) := by
  classical
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,incident,
    Sum.inr_ne_inl,ite_false,zero_add,ite_mul,one_mul,zero_mul]
  rw [←Equiv.sum_comp i]
  simp only [faceOf,Equiv.symm_apply_apply,Fintype.sum_sigma]
  trans ∑ j : F, if a=j then ∑ p : Fin (l j),g (i ⟨j,p⟩) else 0
  · apply sum_congr rfl
    intro j _
    by_cases e : a=j <;> simp [e]
  · simp

private def changes (v : Pos k → V) : (V → Q) →ₗ[Q] (Pos k → Q) where
  toFun A e := A (v e) + A (v (turn e))
  map_add' A B := by ext e; simp; ring
  map_smul' a A := by ext e; simp [mul_add]

private theorem ker_dimension {J T : Type} [Fintype J] [Nonempty J]
    (L : (J → Q) →ₗ[Q] (T → Q))
    (h : ∀ A, L A = 0 ↔ ∀ j j', A j = A j') : Module.finrank Q L.ker = 1 := by
  let v : J := Classical.choice inferInstance
  let eqv : Q ≃ₗ[Q] L.ker :=
    { toFun := fun x => ⟨fun _ => x, LinearMap.mem_ker.mpr ((h _).2 (fun _ _ => rfl))⟩
      invFun := fun f => f.val v
      left_inv := by intro x; rfl
      right_inv := by
        intro f
        apply Subtype.ext
        funext j
        exact (h f.val).mp (LinearMap.mem_ker.mp f.property) v j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  simpa using eqv.finrank_eq.symm

-- Vertex differences lie in the kernel of the clause/face incidence map.
-- The Euler equality makes their dimensions equal.
private theorem realize {i : Pos l ≃ Pos k} {v : Pos k → V} [Nonempty V] [Nonempty C]
    (euler : Fintype.card C + Fintype.card V + Fintype.card F = Fintype.card (Pos k)+2)
    (link : ∀ a (t : Fin (l a)),v (turn (i ⟨a,t⟩)) = v (i ⟨a,finRotate (l a) t⟩))
    (connV : ∀ A : V → Q, (∀ e, A (v e) = A (v (turn e))) → ∀ j j',A j=A j')
    (connD : ∀ A : C ⊕ F → Q, (∀ e : Pos k,A (.inl e.1)=A (.inr (faceOf i e))) →
      ∀ j j',A j=A j')
    (g : Pos k → Q)
    (cg : ∀ c : C, ∑ p : Fin (k c),g ⟨c,p⟩ = 0)
    (fg : ∀ a : F, ∑ t : Fin (l a),g (i ⟨a,t⟩) = 0) :
    ∃ A : V → Q, ∀ e, A (v e) + A (v (turn e)) = g e := by
  classical
  let M := incident i
  let L := changes v
  have kL : Module.finrank Q L.ker = 1 := by
    apply ker_dimension
    intro A
    constructor
    · intro h
      apply connV
      intro e
      exact q_swap.mp (congrFun h e)
    · intro h
      funext e
      exact q_swap.mpr (h _ _)
  have kM : Module.finrank Q M.mulVecLin.ker = 1 := by
    apply ker_dimension
    intro A
    constructor
    · intro h
      apply connD
      intro e
      rw [←q_swap,←incident_apply i A e]
      exact congrFun h e
    · intro h
      funext e
      rw [incident_apply]
      exact q_swap.mpr (h _ _)
  have inc : L.range ≤ Mᵀ.mulVecLin.ker := by
    rintro _ ⟨A,rfl⟩
    apply LinearMap.mem_ker.mpr
    ext u
    rcases u with c | a
    · rw [clause_sum]
      exact sum_rot (fun p : Fin (k c) => A (v ⟨c,p⟩))
    · rw [face_sum]
      change (∑ t : Fin (l a), (A (v (i ⟨a,t⟩)) + A (v (turn (i ⟨a,t⟩))))) = 0
      simp_rw [link]
      exact sum_rot (fun p : Fin (l a) => A (v (i ⟨a,p⟩)))
  have dimA := L.finrank_range_add_finrank_ker
  have dimM := M.mulVecLin.finrank_range_add_finrank_ker
  have dimT := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
  have rk : Module.finrank Q Mᵀ.mulVecLin.range = Module.finrank Q M.mulVecLin.range :=
    Matrix.rank_transpose M
  rw [kL,Module.finrank_pi] at dimA
  rw [kM,Module.finrank_pi,Fintype.card_sum] at dimM
  rw [rk,Module.finrank_pi] at dimT
  have eq : L.range = Mᵀ.mulVecLin.ker :=
    Submodule.eq_of_le_of_finrank_le inc (by omega)
  have gmem : g ∈ Mᵀ.mulVecLin.ker := by
    apply LinearMap.mem_ker.mpr
    ext u
    rcases u with c | a
    · rw [clause_sum]; exact cg c
    · rw [face_sum]; exact fg a
  rw [←eq] at gmem
  obtain ⟨A,h⟩ := gmem
  exact ⟨A,congrFun h⟩

private theorem card_clause (k : ℕ) (hk : k=2 ∨ k=3) (t : Fin k → Bool) :
    (univ.filter (fun p => t p = t (finRotate k p))).card =
      if (∃ p q : Fin k, t p ≠ t q) then k-2 else k := by
  rcases hk with rfl | rfl
  · revert t
    decide +kernel
  · revert t
    decide +kernel

private def select (v : Pos k → V) (sig : Pos k → Bool) (A : V → Bool) (e : Pos k) : Bool :=
  (A (v e) != sig e) == (A (v (turn e)) != sig (turn e))

private def sign (sig : Pos k → Bool) (e : Pos k) : Bool :=
  sig e == sig (turn e)

private def sameCount (i : Pos l ≃ Pos k) (sig : Pos k → Bool) (a : F) : ℕ :=
  (univ.filter (fun t : Fin (l a) => sign sig (i ⟨a,t⟩) = true)).card

private def clauseCount (B : Pos k → Bool) (c : C) : ℕ :=
  (univ.filter (fun p : Fin (k c) => B ⟨c,p⟩ = true)).card

private def faceCount (i : Pos l ≃ Pos k) (B : Pos k → Bool) (a : F) : ℕ :=
  (univ.filter (fun t : Fin (l a) => B (i ⟨a,t⟩) = true)).card

private def Good (v : Pos k → V) (sig : Pos k → Bool) (A : V → Bool) (c : C) : Prop :=
  ∃ p q : Fin (k c), (A (v ⟨c,p⟩) != sig ⟨c,p⟩) ≠ (A (v ⟨c,q⟩) != sig ⟨c,q⟩)

private theorem select_count (v : Pos k → V) (sig : Pos k → Bool) (A : V → Bool)
    (c : C) (hk : k c=2 ∨ k c=3) :
    clauseCount (select v sig A) c = (if Good v sig A c then k c-2 else k c) := by
  let T (p : Fin (k c)) := A (v ⟨c,p⟩) != sig ⟨c,p⟩
  have h := card_clause (k c) hk T
  have e : (univ.filter (fun p => T p = T (finRotate (k c) p))).card =
      clauseCount (select v sig A) c := by congr 1
  rw [←e]
  by_cases g : Good v sig A c
  · rw [ite_eq_left g]
    rw [ite_eq_left (show ∃ p q, T p ≠ T q from g)] at h
    exact h
  · rw [ite_eq_right g]
    rw [ite_eq_right (show ¬∃ p q, T p ≠ T q from g)] at h
    exact h

private theorem selection_parity (i : Pos l ≃ Pos k) (v : Pos k → V) (sig : Pos k → Bool)
    (link : ∀ a (t : Fin (l a)),v (turn (i ⟨a,t⟩)) = v (i ⟨a,finRotate (l a) t⟩))
    (A : V → Bool) (a : F) :
    faceCount i (select v sig A) a % 2 = sameCount i sig a % 2 := by
  apply q_mod.mp
  rw [faceCount,sameCount,←bits_card,←bits_card]
  simp only [select,bit_same]
  rw [sum_add_distrib]
  change (∑ t : Fin (l a), bit (sign sig (i ⟨a,t⟩))) +
    (∑ t : Fin (l a), (bit (A (v (i ⟨a,t⟩))) + bit (A (v (turn (i ⟨a,t⟩)))))) = _
  simp_rw [link]
  rw [sum_rot (fun t : Fin (l a) => bit (A (v (i ⟨a,t⟩)))),add_zero]

private theorem selection_realize {i : Pos l ≃ Pos k} {v : Pos k → V} [Nonempty V] [Nonempty C]
    (euler : Fintype.card C + Fintype.card V + Fintype.card F = Fintype.card (Pos k)+2)
    (link : ∀ a (t : Fin (l a)),v (turn (i ⟨a,t⟩)) = v (i ⟨a,finRotate (l a) t⟩))
    (connV : ∀ A : V → Q, (∀ e, A (v e) = A (v (turn e))) → ∀ j j',A j=A j')
    (connD : ∀ A : C ⊕ F → Q, (∀ e : Pos k,A (.inl e.1)=A (.inr (faceOf i e))) → ∀ j j',A j=A j')
    (arity : ∀ c, k c=2 ∨ k c=3) (sig B : Pos k → Bool)
    (cg : ∀ c, clauseCount B c = k c-2)
    (fg : ∀ a, faceCount i B a % 2 = sameCount i sig a % 2) :
    ∃ A : V → Bool, ∀ c, Good v sig A c := by
  let g (e : Pos k) := bit (B e) + bit (sign sig e)
  have c0 (c : C) : ∑ p : Fin (k c), g ⟨c,p⟩ = 0 := by
    have h : ∑ p : Fin (k c),bit (sign sig ⟨c,p⟩) = (k c : Q) := by
      simp only [sign,bit_same',sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,turn]
      rw [Equiv.sum_comp (finRotate (k c)) (fun p : Fin (k c) => bit (sig ⟨c,p⟩))]
      simp [add_assoc,q_add_self]
    change (∑ p : Fin (k c), (bit (B ⟨c,p⟩) + bit (sign sig ⟨c,p⟩))) = 0
    rw [sum_add_distrib,h,bits_card]
    change (clauseCount B c : Q) + (k c : Q) = 0
    rw [cg,q_swap]
    exact q_mod.mpr (by rcases arity c with hh | hh <;> rw [hh] <;> decide)
  have f0 (a : F) : ∑ p : Fin (l a),g (i ⟨a,p⟩) = 0 := by
    change (∑ p : Fin (l a), (bit (B (i ⟨a,p⟩)) + bit (sign sig (i ⟨a,p⟩)))) = 0
    rw [sum_add_distrib,bits_card,bits_card,q_swap]
    exact q_mod.mpr (fg a)
  obtain ⟨a,ha⟩ := realize euler link connV connD g c0 f0
  choose A hA using fun p => bit_surj (a p)
  have eh : select v sig A = B := by
    funext e
    apply bit_inj
    rw [select,bit_same,hA,hA,ha]
    change bit (sign sig e) + (bit (B e) + bit (sign sig e)) = bit (B e)
    rw [add_left_comm,q_add_self,add_zero]
  refine ⟨A,fun c => ?_⟩
  have eq := select_count v sig A c (arity c)
  rw [eh,cg] at eq
  by_contra no
  rw [ite_eq_right no] at eq
  rcases arity c with hh | hh <;> omega

end PlaneAlgebra

section Barriers
variable {W : Type} [Fintype W]

private def Pairs (s : Finset W) (f : W → W) : Prop :=
  ∀ x ∈ s, f x ∈ s ∧ f (f x) = x ∧ f x ≠ x

private theorem pairing (s : Finset W) :
    s.card % 2 = 0 ↔ ∃ f, Pairs s f := by
  classical
  have go (n : ℕ) : ∀ s : Finset W, s.card = n → (s.card % 2 = 0 ↔ ∃ f, Pairs s f) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hn
      by_cases hz : s = ∅
      · subst s
        exact ⟨fun _ => ⟨id,by simp [Pairs]⟩,by simp⟩
      obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hz
      have shrink (y : W) (hy : y ∈ s) (hne : y ≠ x) :
          ((s.erase x).erase y).card + 2 = s.card := by
        have h₁ := card_erase_add_one hx
        have h₂ := card_erase_add_one (mem_erase.mpr ⟨hne,hy⟩ : y ∈ s.erase x)
        omega
      constructor
      · intro he
        obtain ⟨y,hy⟩ : (s.erase x).Nonempty := card_pos.mp (by
          have := card_erase_add_one hx
          have := card_pos.mpr (show s.Nonempty from ⟨x,hx⟩)
          omega)
        obtain ⟨hne,hys⟩ := mem_erase.mp hy
        let S := (s.erase x).erase y
        have hc : S.card+2=s.card := shrink y hys hne
        obtain ⟨f,hf⟩ := (ih S.card (by omega) S rfl).mp (by omega)
        let g (z : W) := if z = x then y else if z = y then x else f z
        refine ⟨g,?_⟩
        intro z hz
        by_cases zx : z=x
        · subst z
          simp [g,hne,hys]
        by_cases zy : z=y
        · subst z
          simp [g,hne,hx,Ne.symm hne]
        have hm : z ∈ S := mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,hz⟩⟩
        obtain ⟨hfS,hff,hfn⟩ := hf z hm
        obtain ⟨fy,ff⟩ := mem_erase.mp hfS
        obtain ⟨fx,fs⟩ := mem_erase.mp ff
        simpa [g,zx,zy,fx,fy] using (show f z ∈ s ∧ f (f z) = z ∧ f z ≠ z from ⟨fs,hff,hfn⟩)
      · rintro ⟨f,hf⟩
        obtain ⟨hy,eq,ne⟩ := hf x hx
        let S := (s.erase x).erase (f x)
        have hc : S.card+2=s.card := shrink (f x) hy ne
        have hS : Pairs S f := by
          intro z hz
          obtain ⟨zy,h₁⟩ := mem_erase.mp hz
          obtain ⟨zx,h₂⟩ := mem_erase.mp h₁
          obtain ⟨fs,ie,fn⟩ := hf z h₂
          have fx : f z ≠ x := fun e => zy (by rw [←ie,e])
          have fy : f z ≠ f x := fun e => zx (by rw [←ie,e,eq])
          exact ⟨mem_erase.mpr ⟨fy,mem_erase.mpr ⟨fx,fs⟩⟩,ie,fn⟩
        have := (ih S.card (by omega) S rfl).mpr ⟨f,hS⟩
        omega
  exact go _ s rfl

private def Near (G : SimpleGraph W) (a b : W) (f : W → W) : Prop :=
  ∀ x, x ≠ a → x ≠ b → f x ≠ a ∧ f x ≠ b ∧ f (f x) = x ∧ G.Adj x (f x)

private theorem even_near {G : SimpleGraph W} {a b : W} {f : W → W} (ne : a ≠ b) (h : Near G a b f) :
    Fintype.card W % 2 = 0 := by
  classical
  let S : Finset W := (univ.erase a).erase b
  have eq : S.card+2=Fintype.card W := by
    have h₁ := card_erase_add_one (mem_univ (α:=W) a)
    have h₂ := card_erase_add_one (mem_erase.mpr ⟨ne.symm,mem_univ b⟩ : b ∈ (univ : Finset W).erase a)
    rw [card_univ] at h₁
    dsimp only [S]
    omega
  have he := (pairing S).mpr ⟨f,by
    intro x hx
    simp only [S,mem_erase,mem_univ,and_true] at hx ⊢
    obtain ⟨a',b',eq,he⟩ := h x hx.2 hx.1
    exact ⟨⟨b',a'⟩,eq,he.ne.symm⟩⟩
  omega

private abbrev Cut (G : SimpleGraph W) (U : Set W) := (⊤ : G.Subgraph).deleteVerts U

private def outside {G : SimpleGraph W} {U : Set W} (x : W) (h : x ∉ U) : (Cut G U).verts :=
  ⟨x,by simpa [SimpleGraph.Subgraph.deleteVerts_verts] using h⟩

private theorem cut_not_mem {G : SimpleGraph W} {U : Set W} {w : W} (h : w ∈ (Cut G U).verts) :
    w ∉ U := by
  rw [SimpleGraph.Subgraph.deleteVerts_verts] at h
  exact h.2

private def Comp {G : SimpleGraph W} {U : Set W} (c : (Cut G U).coe.ConnectedComponent) (x : W) : Prop :=
  ∃ h : x ∉ U, (Cut G U).coe.connectedComponentMk (outside x h) = c

private theorem class_inj {G : SimpleGraph W} {U : Set W}
    {c d : (Cut G U).coe.ConnectedComponent} {x : W}
    (h : Comp c x) (h' : Comp d x) : c = d :=
  h.choose_spec.symm.trans h'.choose_spec

private theorem class_link {G : SimpleGraph W} {U : Set W}
    {c : (Cut G U).coe.ConnectedComponent} {x y : W}
    (hx : Comp c x) (hy : y ∉ U) (e : G.Adj x y) : Comp c y := by
  obtain ⟨hu,he⟩ := hx
  refine ⟨hy,?_⟩
  have hi : (Cut G U).coe.Adj (outside x hu) (outside y hy) := by
    change (Cut G U).Adj x y
    simpa [SimpleGraph.Subgraph.deleteVerts_adj,hu,hy] using e
  exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hi).symm.trans he

private noncomputable def classSet {G : SimpleGraph W} {U : Set W}
    (c : (Cut G U).coe.ConnectedComponent) : Finset W := univ.filter (Comp c)

private theorem class_mem {G : SimpleGraph W} {U : Set W} {c : (Cut G U).coe.ConnectedComponent} {x : W} :
    x ∈ classSet c ↔ Comp c x := by simp [classSet]

private theorem class_card {G : SimpleGraph W} {U : Set W} (c : (Cut G U).coe.ConnectedComponent) :
    (classSet c).card = c.supp.ncard := by
  classical
  let e : {x : W // Comp c x} ≃ c.supp :=
    { toFun := fun x => ⟨outside x.val x.property.choose,
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 x.property.choose_spec⟩
      invFun := fun x => ⟨x.val.val,by
        have h : x.val.val ∉ U := cut_not_mem x.val.property
        exact ⟨h,(SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 x.property⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  rw [←Nat.card_coe_set_eq,Nat.card_congr e.symm,Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun x => class_mem (x:=x))).symm

private theorem comp_leak {G : SimpleGraph W} {U : Set W} {a b : W} {f : W → W}
    (h : Near G a b f) (c : (Cut G U).coe.oddComponents)
    (na : ¬Comp c.val a) (nb : ¬Comp c.val b) :
    ∃ y, Comp c.val y ∧ f y ∈ U := by
  by_contra! no
  have hpair : Pairs (classSet c.val) f := by
    intro x hx
    have hg := class_mem.mp hx
    have nr : x ≠ a := fun he => na (he ▸ hg)
    have ns : x ≠ b := fun he => nb (he ▸ hg)
    obtain ⟨_,_,e,adj⟩ := h x nr ns
    exact ⟨class_mem.mpr (class_link hg (no x hg) adj),e,adj.ne.symm⟩
  have hc := (pairing _).mpr ⟨f,hpair⟩
  have oddC : Odd c.val.supp.ncard := c.property
  rw [class_card] at hc
  exact (Nat.not_odd_iff_even.mpr (Nat.even_iff.mpr hc)) oddC

-- Charge each odd component to a distinct deleted vertex or to an exposed port.
private theorem tight_cut {G : SimpleGraph W} {U : Set W} {a b : W} {f : W → W}
    (hV : G.IsTutteViolator U) (hab : a ≠ b) (h : Near G a b f) :
    ∃ c d : (Cut G U).coe.oddComponents,
      Comp c.val a ∧ Comp d.val b ∧ c ≠ d ∧
      (∀ x ∈ U, ¬ Comp c.val (f x)) ∧ (Cut G U).coe.oddComponents.ncard = U.ncard+2 := by
  classical
  let O := (Cut G U).coe.oddComponents
  have total : Nat.card (Cut G U).verts + U.ncard = Fintype.card W := by
    rw [SimpleGraph.Subgraph.deleteVerts_verts]
    simp only [SimpleGraph.Subgraph.verts_top,Nat.card_coe_set_eq]
    rw [show (Set.univ \ U) = Uᶜ from by ext x; simp]
    simpa [Set.ncard_univ,Nat.card_eq_fintype_card,add_comm] using Set.ncard_add_ncard_compl U
  have odd_eq := (Cut G U).coe.odd_ncard_oddComponents
  have ev := even_near hab h
  have lt : U.ncard < O.ncard := hV
  have two : U.ncard+2 ≤ O.ncard := by
    change Odd O.ncard ↔ Odd (Nat.card (Cut G U).verts) at odd_eq
    rw [Nat.odd_iff,Nat.odd_iff] at odd_eq
    omega
  let select (c : O) (na : ¬Comp c.val a) (nb : ¬Comp c.val b) : W :=
    (comp_leak h c na nb).choose
  have sel (c : O) (na : ¬Comp c.val a) (nb : ¬Comp c.val b) :
      Comp c.val (select c na nb) ∧ f (select c na nb) ∈ U := (comp_leak h c na nb).choose_spec
  let g (c : O) : U ⊕ Bool :=
    if na : Comp c.val a then .inr false
    else if nb : Comp c.val b then .inr true
    else .inl ⟨f (select c na nb),(sel c na nb).2⟩
  have inj : Function.Injective g := by
    intro c d eq
    by_cases ca : Comp c.val a
    · have da : Comp d.val a := by
        by_contra no
        by_cases db : Comp d.val b <;> simp [g,ca,no,db] at eq
      exact Subtype.ext (class_inj ca da)
    by_cases da : Comp d.val a
    · by_cases cb : Comp c.val b <;> simp [g,ca,da,cb] at eq
    by_cases cb : Comp c.val b
    · have db : Comp d.val b := by
        by_contra no
        simp [g,ca,da,cb,no] at eq
      exact Subtype.ext (class_inj cb db)
    by_cases db : Comp d.val b
    · simp [g,ca,da,cb,db] at eq
    have hh : f (select c ca cb) = f (select d da db) := by simpa [g,ca,da,cb,db] using eq
    have selinv (e : O) (na : ¬Comp e.val a) (nb : ¬Comp e.val b) :
        f (f (select e na nb)) = select e na nb := by
      have near := h (select e na nb) (fun he => na (he ▸ (sel e na nb).1))
        (fun he => nb (he ▸ (sel e na nb).1))
      exact near.2.2.1
    have ee := congrArg f hh
    rw [selinv c ca cb,selinv d da db] at ee
    exact Subtype.ext (class_inj (ee ▸ (sel c ca cb).1) (sel d da db).1)
  have card : Nat.card (U ⊕ Bool) = U.ncard+2 := by
    rw [Nat.card_sum,Nat.card_coe_set_eq]
    simp [Nat.card_eq_fintype_card]
  have ge := Nat.card_le_card_of_injective g inj
  rw [card,Nat.card_coe_set_eq] at ge
  have exactCard : O.ncard = U.ncard+2 := by omega
  have surj : Function.Surjective g := by
    letI := Fintype.ofFinite O
    letI := Fintype.ofFinite U
    apply (Finite.injective_iff_surjective_of_equiv ?_).1 inj
    apply Fintype.equivOfCardEq
    rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,card,Nat.card_coe_set_eq,exactCard]
  obtain ⟨c,hc⟩ := surj (.inr false)
  obtain ⟨d,hd⟩ := surj (.inr true)
  have ca : Comp c.val a := by
    by_contra hx
    by_cases hy : Comp c.val b <;> simp [g,hx,hy] at hc
  have da : ¬Comp d.val a := by
    intro hx
    simp [g,hx] at hd
  have db : Comp d.val b := by
    by_contra hy
    simp [g,da,hy] at hd
  refine ⟨c,d,ca,db,fun he => by subst d; exact da ca,?_,exactCard⟩
  intro x hx hit
  obtain ⟨j,hj⟩ := surj (.inl ⟨x,hx⟩)
  have ja : ¬Comp j.val a := by intro he; simp [g,he] at hj
  have jb : ¬Comp j.val b := by intro he; simp [g,ja,he] at hj
  have ee : f (select j ja jb)=x := by simpa [g,ja,jb] using hj
  have jinv : f x = select j ja jb := by
    rw [←ee]
    exact (h _ (fun he => ja (he ▸ (sel j ja jb).1))
      (fun he => jb (he ▸ (sel j ja jb).1))).2.2.1
  have ce := class_inj hit (jinv.symm ▸ (sel j ja jb).1)
  exact ja (ce ▸ ca)

end Barriers

section PortGraph
variable {C F : Type} [Fintype C] [Fintype F]
variable {k : C → ℕ} {l : F → ℕ}

private abbrev Center (k : C → ℕ) := {c : C // k c = 3}
private def Extra (l s : F → ℕ) (a : F) : Prop := (l a+s a) % 2 = 1
private abbrev Nodes (k : C → ℕ) (l s : F → ℕ) := Pos k ⊕ (Center k ⊕ {a : F // Extra l s a})

private def compatible (i : Pos l ≃ Pos k) (s : F → ℕ) : Nodes k l s → Nodes k l s → Prop
  | .inl p,.inl q => faceOf i p = faceOf i q
  | .inl p,.inr (.inl c) => p.1 = c.val
  | .inr (.inl c),.inl p => p.1 = c.val
  | .inl p,.inr (.inr a) => faceOf i p = a.val
  | .inr (.inr a),.inl p => faceOf i p = a.val
  | .inr (.inr a),.inr (.inr b) => a.val = b.val
  | _,_ => False

private def netGraph (i : Pos l ≃ Pos k) (s : F → ℕ) : SimpleGraph (Nodes k l s) where
  Adj x y := x ≠ y ∧ compatible i s x y
  symm := ⟨by rintro (x | (x | x)) (y | (y | y)) ⟨h,e⟩ <;> exact ⟨h.symm,by simpa [compatible,eq_comm] using e⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def regionOf (i : Pos l ≃ Pos k) (s : F → ℕ) (B : Pos k → Bool) : Nodes k l s → C ⊕ F
  | .inl p => if B p then .inl p.1 else .inr (faceOf i p)
  | .inr (.inl c) => .inl c.val
  | .inr (.inr a) => .inr a.val

private def keep (S : Finset (Pos k)) : Nodes k l s → Prop
  | .inl p => p ∉ S
  | .inr _ => True

private noncomputable def bag (i : Pos l ≃ Pos k) (s : F → ℕ) (B : Pos k → Bool)
    (S : Finset (Pos k)) (g : C ⊕ F) : Finset (Nodes k l s) :=
  univ.filter (fun x => regionOf i s B x = g ∧ keep S x)

private theorem bag_mem (i : Pos l ≃ Pos k) (s : F → ℕ) (B : Pos k → Bool)
    (S : Finset (Pos k)) (g : C ⊕ F) (x : Nodes k l s) :
    x ∈ bag i s B S g ↔ regionOf i s B x = g ∧ keep S x := by simp [bag]

private noncomputable def positions (B : Pos k → Bool) (S : Finset (Pos k)) (c : C) : Finset (Fin (k c)) :=
  univ.filter (fun p => B ⟨c,p⟩ = true ∧ ⟨c,p⟩ ∉ S)

private def embedClause (l s : F → ℕ) (c : C) : Fin (k c) ↪ Nodes k l s :=
  ⟨fun p => .inl ⟨c,p⟩,fun _ _ h => by simpa only [Sum.inl.injEq,Sigma.mk.inj_iff,heq_eq_eq,true_and] using h⟩

private def embedFace (i : Pos l ≃ Pos k) (s : F → ℕ) (a : F) : Fin (l a) ↪ Nodes k l s :=
  ⟨fun t => .inl (i ⟨a,t⟩),fun _ _ h => by
    have e := i.injective (Sum.inl.inj h)
    simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using e⟩

private noncomputable def clauseCenter (l s : F → ℕ) (c : C) : Finset (Nodes k l s) :=
  if h : k c = 3 then {.inr (.inl ⟨c,h⟩)} else ∅

private noncomputable def faceDummy (k : C → ℕ) (l s : F → ℕ) (a : F) : Finset (Nodes k l s) :=
  if h : Extra l s a then {.inr (.inr ⟨a,h⟩)} else ∅

private theorem at_clause (i : Pos l ≃ Pos k) (s : F → ℕ) (B : Pos k → Bool)
    (S : Finset (Pos k)) (c : C) :
    bag i s B S (.inl c) = (positions B S c).map (embedClause l s c) ∪ clauseCenter l s c := by
  ext x
  rw [bag_mem,mem_union]
  rcases x with ⟨d,p⟩ | (d | a)
  · have out : (Sum.inl ⟨d,p⟩ : Nodes k l s) ∉ clauseCenter l s c := by
      unfold clauseCenter
      split <;> simp
    simp only [out,or_false,regionOf,keep]
    by_cases e : d=c
    · subst d
      rw [show (Sum.inl ⟨c,p⟩ : Nodes k l s) = embedClause l s c p from rfl,mem_map']
      cases h : B ⟨c,p⟩ <;> simp [h,positions]
    · have out' : (Sum.inl ⟨d,p⟩ : Nodes k l s) ∉ map (embedClause l s c) (positions B S c) := by
        intro h
        obtain ⟨q,_,hq⟩ := mem_map.mp h
        exact e (congrArg Sigma.fst (Sum.inl.inj hq)).symm
      cases h : B ⟨d,p⟩ <;> simp [h,out',e]
  · have out : (Sum.inr (.inl d) : Nodes k l s) ∉ map (embedClause l s c) (positions B S c) := by
      intro h
      obtain ⟨t,_,ht⟩ := mem_map.mp h
      change (Sum.inl ⟨c,t⟩ : Nodes k l s) = .inr (.inl d) at ht
      cases ht
    simp only [out,false_or,regionOf,keep,Sum.inl.injEq,and_true]
    by_cases e : d.val=c
    · subst c
      simp [clauseCenter,d.property]
    · unfold clauseCenter
      split <;> simp [Subtype.ext_iff,e]
  · have out : (Sum.inr (.inr a) : Nodes k l s) ∉ map (embedClause l s c) (positions B S c) := by
      intro h
      obtain ⟨t,_,ht⟩ := mem_map.mp h
      change (Sum.inl ⟨c,t⟩ : Nodes k l s) = .inr (.inr a) at ht
      cases ht
    simp only [out,false_or,regionOf,Sum.inr_ne_inl,false_and]
    unfold clauseCenter
    split <;> simp

private theorem at_face (i : Pos l ≃ Pos k) (s : F → ℕ) (B : Pos k → Bool)
    (S : Finset (Pos k)) (sel : ∀ e ∈ S, B e = true) (a : F) :
    bag i s B S (.inr a) =
      (univ.filter (fun t : Fin (l a) => B (i ⟨a,t⟩) = false)).map (embedFace i s a) ∪
        faceDummy k l s a := by
  ext x
  rw [bag_mem,mem_union]
  rcases x with p | (c | a')
  · obtain ⟨⟨j,t⟩,rfl⟩ := i.surjective p
    have out : (Sum.inl (i ⟨j,t⟩) : Nodes k l s) ∉ faceDummy k l s a := by
      unfold faceDummy
      split <;> simp
    simp only [out,or_false,regionOf,keep,faceOf,Equiv.symm_apply_apply]
    by_cases e : j=a
    · subst j
      rw [show (Sum.inl (i ⟨a,t⟩) : Nodes k l s) = embedFace i s a t from rfl,mem_map']
      have hrem : B (i ⟨a,t⟩) = false → i ⟨a,t⟩ ∉ S :=
        fun h hm => by rw [sel _ hm] at h; contradiction
      cases h : B (i ⟨a,t⟩) <;> simp [h,hrem]
    · have out' : (Sum.inl (i ⟨j,t⟩) : Nodes k l s) ∉
          map (embedFace i s a) (univ.filter (fun t => B (i ⟨a,t⟩) = false)) := by
        intro h
        obtain ⟨u,_,hu⟩ := mem_map.mp h
        exact e (congrArg Sigma.fst (i.injective (Sum.inl.inj hu))).symm
      cases h : B (i ⟨j,t⟩) <;> simp [h,e,out']
  · have out : (Sum.inr (.inl c) : Nodes k l s) ∉
        map (embedFace i s a) (univ.filter (fun t => B (i ⟨a,t⟩) = false)) := by
      intro h
      obtain ⟨t,_,ht⟩ := mem_map.mp h
      change (Sum.inl (i ⟨a,t⟩) : Nodes k l s) = .inr (.inl c) at ht
      cases ht
    simp only [out,false_or,regionOf,Sum.inl_ne_inr,false_and]
    unfold faceDummy
    split <;> simp
  · have out : (Sum.inr (.inr a') : Nodes k l s) ∉
        map (embedFace i s a) (univ.filter (fun t => B (i ⟨a,t⟩) = false)) := by
      intro h
      obtain ⟨t,_,ht⟩ := mem_map.mp h
      change (Sum.inl (i ⟨a,t⟩) : Nodes k l s) = .inr (.inr a') at ht
      cases ht
    simp only [out,false_or,regionOf,keep,Sum.inr.injEq,and_true]
    by_cases e : a'.val=a
    · subst a
      simp [faceDummy,a'.property]
    · unfold faceDummy
      split <;> simp [Subtype.ext_iff,e]

private theorem card_bag_clause (i : Pos l ≃ Pos k) (s : F → ℕ) (B : Pos k → Bool)
    (S : Finset (Pos k)) (c : C) :
    (bag i s B S (.inl c)).card = (positions B S c).card + (if k c=3 then 1 else 0) := by
  rw [at_clause]
  rw [card_union_of_disjoint,card_map]
  · unfold clauseCenter
    split <;> simp
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,_,rfl⟩ := mem_map.mp hx
    unfold clauseCenter at hy
    split at hy <;> simpa [embedClause] using hy

private theorem card_bag_face (i : Pos l ≃ Pos k) (s : F → ℕ) (B : Pos k → Bool)
    (S : Finset (Pos k)) (sel : ∀ e ∈ S, B e = true) (a : F) :
    (bag i s B S (.inr a)).card + faceCount i B a = l a + (if Extra l s a then 1 else 0) := by
  rw [at_face i s B S sel,card_union_of_disjoint,card_map]
  · have h : (univ.filter (fun t : Fin (l a) => B (i ⟨a,t⟩) = false)).card + faceCount i B a = l a := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (l a))))
        (fun t => B (i ⟨a,t⟩) = true)
      simpa [faceCount,add_comm,Bool.not_eq_true] using h
    unfold faceDummy
    split <;> simp_all only [card_singleton,card_empty] <;> omega
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,_,rfl⟩ := mem_map.mp hx
    unfold faceDummy at hy
    split at hy <;> simpa [embedFace] using hy

private theorem close_bag (i : Pos l ≃ Pos k) (s : F → ℕ) (B : Pos k → Bool)
    (S : Finset (Pos k)) (bound : ∀ c, (positions B S c).card ≤ 1)
    {x y : Nodes k l s} {z : C ⊕ F} (hx : x ∈ bag i s B S z) (hy : y ∈ bag i s B S z) (ne : x ≠ y) :
    (netGraph i s).Adj x y := by
  have hX := (bag_mem i s B S z x).1 hx
  have hY := (bag_mem i s B S z y).1 hy
  refine ⟨ne,?_⟩
  rcases x with p | (c | a) <;> rcases y with q | (d | b)
  · cases ep : B p <;> cases eq : B q <;>
      simp only [regionOf,ep,eq,Bool.false_eq_true,ite_true,ite_false,keep,compatible] at hX hY ⊢
    · exact Sum.inr.inj (hX.1.trans hY.1.symm)
    · exact (Sum.inr_ne_inl (hX.1.trans hY.1.symm)).elim
    · exact (Sum.inl_ne_inr (hX.1.trans hY.1.symm)).elim
    · obtain ⟨c,p⟩ := p
      obtain ⟨d,q⟩ := q
      have e : c=d := Sum.inl.inj (hX.1.trans hY.1.symm)
      subst d
      have M (r : Fin (k c)) (h₁ : B ⟨c,r⟩ = true) (h₂ : (⟨c,r⟩ : Pos k) ∉ S) :
          r ∈ positions B S c := mem_filter.mpr ⟨mem_univ _,h₁,h₂⟩
      have e := card_le_one.mp (bound c) p (M p ep hX.2) q (M q eq hY.2)
      exact (ne (congrArg (fun t : Fin (k c) => Sum.inl (⟨c,t⟩ : Pos k)) e)).elim
  · cases ep : B p <;> simp only [regionOf,ep,compatible,Bool.false_eq_true,ite_true,ite_false] at hX hY ⊢
    · exact (Sum.inr_ne_inl (hX.1.trans hY.1.symm)).elim
    · exact Sum.inl.inj (hX.1.trans hY.1.symm)
  · cases ep : B p <;> simp only [regionOf,ep,compatible,Bool.false_eq_true,ite_true,ite_false] at hX hY ⊢
    · exact Sum.inr.inj (hX.1.trans hY.1.symm)
    · exact (Sum.inl_ne_inr (hX.1.trans hY.1.symm)).elim
  · cases eq : B q <;> simp only [regionOf,eq,compatible,Bool.false_eq_true,ite_true,ite_false] at hX hY ⊢
    · exact (Sum.inl_ne_inr (hX.1.trans hY.1.symm)).elim
    · exact Sum.inl.inj (hY.1.trans hX.1.symm)
  · have e : c.val=d.val := Sum.inl.inj (hX.1.trans hY.1.symm)
    exact (ne (congrArg (fun u : Center k => Sum.inr (Sum.inl u)) (Subtype.ext e))).elim
  · exact Sum.inl_ne_inr (hX.1.trans hY.1.symm)
  · cases eq : B q <;> simp only [regionOf,eq,compatible,Bool.false_eq_true,ite_true,ite_false] at hX hY ⊢
    · exact Sum.inr.inj (hY.1.trans hX.1.symm)
    · exact (Sum.inr_ne_inl (hX.1.trans hY.1.symm)).elim
  · exact Sum.inr_ne_inl (hX.1.trans hY.1.symm)
  · exact Sum.inr.inj (hX.1.trans hY.1.symm)

private theorem patch_near (i : Pos l ≃ Pos k) (s : F → ℕ) (B : Pos k → Bool)
    (p q : Pos k) (S : Finset (Pos k)) (hS : S={p,q})
    (even : ∀ z, (bag i s B S z).card % 2 = 0) (bound : ∀ c, (positions B S c).card ≤ 1) :
    ∃ f, Near (netGraph i s) (.inl p) (.inl q) f := by
  classical
  choose f hf using fun z => (pairing (bag i s B S z)).mp (even z)
  let g (x : Nodes k l s) := f (regionOf i s B x) x
  have neKeep (x : Nodes k l s) : keep S x ↔ x ≠ .inl p ∧ x ≠ .inl q := by
    rcases x with x | x <;> simp [hS,keep]
  refine ⟨g,?_⟩
  intro x hp hq
  let z := regionOf i s B x
  have hx : x ∈ bag i s B S z := (bag_mem _ _ _ _ _ _).2 ⟨rfl,(neKeep x).2 ⟨hp,hq⟩⟩
  obtain ⟨hy,hyx,ne⟩ := hf z x hx
  have e := (bag_mem _ _ _ _ _ _).1 hy
  obtain ⟨npa,npb⟩ := (neKeep _).1 e.2
  refine ⟨npa,npb,?_,close_bag i s B S bound hx hy ne.symm⟩
  dsimp only [g]
  change f (regionOf i s B (f z x)) (f z x) = x
  rw [e.1,hyx]

private theorem local_near (i : Pos l ≃ Pos k) (s : F → ℕ) (arity : ∀ c, k c=2 ∨ k c=3)
    (B : Pos k → Bool) (c : C) (p q : Fin (k c)) (pq : p ≠ q)
    (counts : ∀ d, clauseCount B d = (if d=c then k d else k d-2))
    (parities : ∀ a, faceCount i B a % 2 = s a % 2) :
    ∃ f, Near (netGraph i s) (.inl ⟨c,p⟩) (.inl ⟨c,q⟩) f := by
  classical
  let r : Pos k := ⟨c,p⟩
  let t : Pos k := ⟨c,q⟩
  let S : Finset (Pos k) := {r,t}
  have all : (univ.filter (fun u : Fin (k c) => B ⟨c,u⟩ = true)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp only [card_univ,Fintype.card_fin]
    exact (by simpa [clauseCount] using (counts c).symm.le)
  have yes (u : Fin (k c)) : B ⟨c,u⟩=true := by
    have H : u ∈ univ.filter (fun u : Fin (k c) => B ⟨c,u⟩ = true) := all.symm ▸ mem_univ u
    exact (mem_filter.mp H).2
  have sel (u : Pos k) (hu : u ∈ S) : B u = true := by
    simp only [S,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact yes p
    · exact yes q
  have cnt (d : C) : (positions B S d).card = k d-2 := by
    by_cases e : d=c
    · subst d
      have eq : positions B S c = ((univ : Finset (Fin (k c))).erase p).erase q := by
        ext u
        simp [positions,S,r,t,yes,mem_erase,Sigma.mk.inj_iff,and_comm]
      rw [eq,card_erase_of_mem (mem_erase.mpr ⟨pq.symm,mem_univ q⟩),
        card_erase_of_mem (mem_univ p),card_univ,Fintype.card_fin]
      omega
    · have eq : positions B S d = univ.filter (fun u : Fin (k d) => B ⟨d,u⟩ = true) := by
        ext u
        simp [positions,S,r,t,Sigma.mk.inj_iff,e]
      rw [eq]
      simpa [clauseCount,e] using counts d
  refine patch_near i s B r t S rfl ?_ (fun d => by rw [cnt]; rcases arity d with h | h <;> omega)
  rintro (d | a)
  · rw [card_bag_clause,cnt]
    rcases arity d with h | h <;> simp [h]
  · have h := card_bag_face i s B S sel a
    have p := parities a
    by_cases h' : Extra l s a
    · rw [ite_eq_left h'] at h
      unfold Extra at h'
      omega
    · rw [ite_eq_right h'] at h
      unfold Extra at h'
      omega

private theorem perfect_selection (i : Pos l ≃ Pos k) (s : F → ℕ) (arity : ∀ c, k c=2 ∨ k c=3)
    (M : (netGraph i s).Subgraph) (pm : M.IsPerfectMatching) :
    ∃ B, (∀ c, clauseCount B c = k c-2) ∧ (∀ a, faceCount i B a % 2 = s a % 2) := by
  classical
  choose f hf uniq using (SimpleGraph.Subgraph.isPerfectMatching_iff.mp pm)
  have inv (x : Nodes k l s) : f (f x) = x := (uniq (f x) x (hf x).symm).symm
  have inj : Function.Injective f := Function.LeftInverse.injective inv
  have adj (x : Nodes k l s) : (netGraph i s).Adj x (f x) := M.adj_sub (hf x)
  let B (e : Pos k) : Bool :=
    match f (.inl e) with
    | .inr (.inl _) => true
    | _ => false
  have bchar (e : Pos k) : B e = true ↔ ∃ c : Center k, f (.inl e) = .inr (.inl c) := by
    unfold B
    rcases f (.inl e) with e' | (c | a) <;> simp
  have centered {e : Pos k} {c : Center k} (h : f (.inl e) = .inr (.inl c)) : e.1 = c.val := by
    have e' := (adj (.inl e)).2
    rwa [h] at e'
  refine ⟨B,?_,?_⟩
  · intro c
    rcases arity c with h₂ | h₃
    · have hE : (univ.filter (fun p : Fin (k c) => B ⟨c,p⟩ = true))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨d,hd⟩ := (bchar _).mp (mem_filter.mp hp).2
        have hh := centered hd
        have he := d.property
        rw [←hh,h₂] at he
        contradiction
      simp [clauseCount,hE,h₂]
    · let d : Center k := ⟨c,h₃⟩
      let x : Nodes k l s := .inr (.inl d)
      have hx := (adj x).2
      generalize h : f x = y at hx
      rcases y with ⟨j,t⟩ | (y | y)
      · have hj : j = c := hx
        subst j
        have e : f (.inl ⟨c,t⟩) = x := by rw [←h,inv]
        have eq : (univ.filter (fun p : Fin (k c) => B ⟨c,p⟩ = true))={t} := by
          ext p
          simp only [mem_filter,mem_univ,true_and,mem_singleton]
          constructor
          · intro hp
            obtain ⟨w,hw⟩ := (bchar _).mp hp
            have ew : w=d := Subtype.ext (centered hw).symm
            subst w
            have H := inj (hw.trans e.symm)
            simpa only [Sum.inl.injEq,Sigma.mk.inj_iff,heq_eq_eq,true_and] using H
          · rintro rfl
            exact (bchar _).mpr ⟨d,e⟩
        simp [clauseCount,eq,h₃]
      · exact False.elim hx
      · exact False.elim hx
  · intro a
    have paired : Pairs (bag i s B ∅ (.inr a)) f := by
      intro x hx
      have h₀ := ((bag_mem i s B ∅ (.inr a) x).1 hx).1
      refine ⟨(bag_mem i s B ∅ (.inr a) _).2 ⟨?_,?_⟩,inv x,(adj x).ne.symm⟩
      · have h₁ := (adj x).2
        have h₂ := inv x
        generalize he : f x = y at h₁ h₂ ⊢
        rcases x with p | (c | b) <;> rcases y with q | (d | b')
        all_goals simp only [regionOf,compatible] at h₀ h₁ ⊢
        · have ep : B p = false := by
            cases hh : B p <;> simp_all
          have eq : B q = false := by simp [B,h₂]
          simp [ep] at h₀
          simp [eq,←h₁,h₀]
        · have ep : B p = true := (bchar _).mpr ⟨d,he⟩
          simp [ep] at h₀
        · have ep : B p = false := by
            cases hh : B p <;> simp_all
          simpa [ep,←h₁] using h₀
        · simp at h₀
        · have eq : B q = false := by simp [B,h₂]
          simpa [eq,h₁] using h₀
        · simpa [←h₁] using h₀
      · rcases f x with w | w <;> simp [keep]
    have even := (pairing _).mpr ⟨f,paired⟩
    have h := card_bag_face i s B ∅ (fun _ h => (notMem_empty _ h).elim) a
    by_cases hE : Extra l s a
    · rw [ite_eq_left hE] at h
      unfold Extra at hE
      omega
    · rw [ite_eq_right hE] at h
      unfold Extra at hE
      omega

private theorem different_position (arity : ∀ c, k c=2 ∨ k c=3) (c : C) (p : Fin (k c)) :
    ∃ q : Fin (k c), p ≠ q := by
  have h : 2 ≤ k c := by rcases arity c with e | e <;> omega
  let x : Fin (k c) := ⟨0,by omega⟩
  let y : Fin (k c) := ⟨1,by omega⟩
  by_cases e : p=x
  · exact ⟨y,fun he => by
      have H : (0:ℕ)=1 := congrArg Fin.val (e.symm.trans he)
      omega⟩
  · exact ⟨x,e⟩

private def side (i : Pos l ≃ Pos k) (s : F → ℕ) : Nodes k l s → Option F
  | .inl p => some (faceOf i p)
  | .inr (.inl _) => none
  | .inr (.inr a) => some a.val

private theorem separated_faces (i : Pos l ≃ Pos k) (s : F → ℕ) {U : Set (Nodes k l s)}
    (cent : ∀ c : Center k, (Sum.inr (Sum.inl c) : Nodes k l s) ∈ U)
    {x y : Nodes k l s} (hx : x ∉ U) (hy : y ∉ U) (hadj : (netGraph i s).Adj x y) :
    side i s x = side i s y := by
  have h := hadj.2
  rcases x with p | (c | a) <;> rcases y with q | (d | b)
  all_goals first
  | exact (hx (cent _)).elim
  | exact (hy (cent _)).elim
  | exact congrArg some h
  | exact (congrArg some h).symm

private theorem face_part {i : Pos l ≃ Pos k} {s : F → ℕ} {U : Set (Nodes k l s)}
    (cent : ∀ c : Center k, (Sum.inr (Sum.inl c) : Nodes k l s) ∈ U)
    {o : (Cut (netGraph i s) U).coe.ConnectedComponent} {x y : Nodes k l s}
    (hx : Comp o x) (hy : Comp o y) : side i s x = side i s y := by
  let H := Cut (netGraph i s) U
  have known (p : H.verts) : p.val ∉ U := cut_not_mem p.property
  have useful {p q : H.verts} (A : H.coe.Adj p q) : side i s p.val = side i s q.val := by
    have A' : H.Adj p.val q.val := A
    exact separated_faces i s cent (known p) (known q) (H.adj_sub A')
  obtain ⟨hx,h₁⟩ := hx
  obtain ⟨hy,h₂⟩ := hy
  have he := h₁.trans h₂.symm
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp he
  have walkLabel {u v : H.verts} (w : H.coe.Walk u v) : side i s u.val = side i s v.val := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (useful h).trans ih
  exact walkLabel w

private theorem cut_profile (i : Pos l ≃ Pos k) (s : F → ℕ) (arity : ∀ c, k c=2 ∨ k c=3)
    (faces : ∀ a, 0 < l a) [Nonempty C]
    (noneMatch : ¬ ∃ M : (netGraph i s).Subgraph, M.IsPerfectMatching)
    (repairs : ∀ (c : C) (p q : Fin (k c)), p ≠ q →
      ∃ f, Near (netGraph i s) (.inl ⟨c,p⟩) (.inl ⟨c,q⟩) f) :
    (Fintype.card F = Fintype.card (Center k)+2) ∧ (∀ a, s a % 2 = 1) := by
  classical
  let G := netGraph i s
  obtain ⟨U,hU⟩ : ∃ U, G.IsTutteViolator U := by
    by_contra! no
    exact noneMatch (SimpleGraph.tutte.mpr no)
  let H := Cut G U
  let O := H.coe.oddComponents
  have endpoints (c : C) (p q : Fin (k c)) (ne : p ≠ q) :
      ∃ f, Near G (.inl ⟨c,p⟩) (.inl ⟨c,q⟩) f ∧
      ∃ j j' : O, Comp j.val (.inl ⟨c,p⟩) ∧ Comp j'.val (.inl ⟨c,q⟩) ∧ j ≠ j' ∧
        (∀ x ∈ U, ¬Comp j.val (f x)) ∧ O.ncard = U.ncard+2 := by
    obtain ⟨f,h⟩ := repairs c p q ne
    have n : (Sum.inl (⟨c,p⟩ : Pos k) : Nodes k l s) ≠ .inl ⟨c,q⟩ := by
      intro e
      exact ne (Fin.ext (congrArg (fun z : Pos k => z.2.val) (Sum.inl.inj e)))
    exact ⟨f,h,tight_cut hU n h⟩
  have ports (z : Pos k) : ∃ j : O, Comp j.val (.inl z) := by
    obtain ⟨c,p⟩ := z
    obtain ⟨q,hq⟩ := different_position arity c p
    obtain ⟨f,hn,j,j',hp,hq,nj,_⟩ := endpoints c p q hq
    exact ⟨j,hp⟩
  have portOut (z : Pos k) : (Sum.inl z : Nodes k l s) ∉ U := (ports z).choose_spec.choose
  have centers (c : Center k) : (Sum.inr (Sum.inl c) : Nodes k l s) ∈ U := by
    by_contra no
    let p : Fin (k c.val) := ⟨0,by rw [c.property]; decide⟩
    obtain ⟨q,hq⟩ := different_position arity c.val p
    obtain ⟨f,hn,j,j',hp,hq',ne,_⟩ := endpoints c.val p q hq
    have ep : G.Adj (.inl ⟨c.val,p⟩) (.inr (.inl c)) := ⟨by simp,rfl⟩
    have eq : G.Adj (.inl ⟨c.val,q⟩) (.inr (.inl c)) := ⟨by simp,rfl⟩
    exact ne (Subtype.ext (class_inj (class_link hp no ep) (class_link hq' no eq)))
  let rep (a : F) : Pos k := i ⟨a,⟨0,faces a⟩⟩
  have repFace (a : F) : faceOf i (rep a) = a := by simp [rep,faceOf]
  have dummies (a : {a : F // Extra l s a}) : (Sum.inr (Sum.inr a) : Nodes k l s) ∉ U := by
    intro h
    let e := rep a.val
    obtain ⟨q,hq⟩ := different_position arity e.1 e.2
    obtain ⟨f,hn,j,j',hp,hq',ne,no,_⟩ := endpoints e.1 e.2 q hq
    let x : Nodes k l s := .inr (.inr a)
    have p : Comp j.val (.inl e) := hp
    have bad := no x h
    have ha := (hn x (by simp [x]) (by simp [x])).2.2.2
    generalize E : f x = y at ha bad
    rcases y with w | (c | b)
    · have eq : faceOf i w = a.val := ha.2
      by_cases hwe : w = e
      · subst w
        exact bad p
      · exact bad (class_link p (portOut w) ⟨by simp [Ne.symm hwe],(repFace a.val).trans eq.symm⟩)
    · exact False.elim ha.2
    · exact ha.1 (congrArg (fun v : {a : F // Extra l s a} => Sum.inr (Sum.inr v)) (Subtype.ext ha.2))
  let ofFace (a : F) : O := (ports (rep a)).choose
  have atRep (a : F) : Comp (ofFace a).val (.inl (rep a)) := (ports (rep a)).choose_spec
  have Ueq : U = Set.range (fun c : Center k => (Sum.inr (Sum.inl c) : Nodes k l s)) := by
    ext x
    rcases x with e | (c | a)
    · simp [portOut e]
    · exact ⟨fun _ => ⟨c,rfl⟩,fun _ => centers c⟩
    · simp [dummies a]
  have Ucard : U.ncard = Fintype.card (Center k) := by
    rw [Ueq,Set.ncard_range_of_injective (show Function.Injective
      (fun c : Center k => (Sum.inr (Sum.inl c) : Nodes k l s)) from fun _ _ e => Sum.inl.inj (Sum.inr.inj e))]
    exact Nat.card_eq_fintype_card
  have comp_spec (a : F) (x : Nodes k l s) :
      Comp (ofFace a).val x ↔ side i s x = some a := by
    constructor
    · intro hx
      simpa [side,repFace] using face_part centers hx (atRep a)
    · intro hx
      rcases x with w | (c | b)
      · have eq : faceOf i w = a := Option.some.inj hx
        by_cases h : w=rep a
        · rw [h]; exact atRep a
        · exact class_link (atRep a) (portOut w) ⟨by simpa using Ne.symm h,(repFace a).trans eq.symm⟩
      · simp [side] at hx
      · have eq : b.val = a := Option.some.inj hx
        exact class_link (atRep a) (dummies b) ⟨by simp,(repFace a).trans eq.symm⟩
  have fnInj : Function.Injective ofFace := by
    intro a b e
    have h : Comp (ofFace b).val (.inl (rep a)) := e ▸ atRep a
    have eq := (comp_spec b _).1 h
    simpa [side,repFace] using eq
  have fnSurj : Function.Surjective ofFace := by
    intro j
    obtain ⟨x,hx⟩ := j.val.exists_rep
    have out : x.val ∉ U := cut_not_mem x.property
    have c : Comp j.val x.val := ⟨out,hx⟩
    generalize e : x.val = y at c out
    rcases y with p | (b | a)
    · exact ⟨faceOf i p,Subtype.ext (class_inj ((comp_spec _ _).2 rfl) c)⟩
    · exact (out (centers b)).elim
    · exact ⟨a.val,Subtype.ext (class_inj ((comp_spec _ _).2 rfl) c)⟩
  have cardF : Fintype.card F = O.ncard := by
    rw [←Nat.card_eq_fintype_card,←Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective ofFace ⟨fnInj,fnSurj⟩)
  refine ⟨?_,?_⟩
  · let c : C := Classical.choice inferInstance
    have h : 0 < k c := by rcases arity c with e | e <;> omega
    let p : Fin (k c) := ⟨0,h⟩
    obtain ⟨q,hn⟩ := different_position arity c p
    obtain ⟨f,_,j,j',_,_,_,_,card⟩ := endpoints c p q hn
    rw [cardF,card,Ucard]
  · intro a
    let B : Pos k → Bool := fun _ => false
    have hSet : classSet (ofFace a).val = bag i s B ∅ (.inr a) := by
      ext x
      rw [class_mem,comp_spec,bag_mem]
      rcases x with p | (c | b) <;> simp [regionOf,side,B,keep]
    have odd : Odd (classSet (ofFace a).val).card := by
      rw [class_card]
      exact (ofFace a).property
    have hcard := card_bag_face i s B ∅ (fun _ h => (notMem_empty _ h).elim) a
    have zero : faceCount i B a = 0 := by simp [faceCount,B]
    rw [←hSet,zero,add_zero] at hcard
    rw [Nat.odd_iff,hcard] at odd
    by_cases he : Extra l s a
    · rw [ite_eq_left he] at odd
      unfold Extra at he
      omega
    · rw [ite_eq_right he] at odd
      unfold Extra at he
      omega

end PortGraph


private theorem balanced :
    ∀ (Cl : List (List ℕ)) (n : ℕ) (Fa : List (List (List ℕ))),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let fl : ℕ → ℕ := fun a => (Fa.getD a []).length
  let fk : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 0 0
  let fi : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 1 0
  let fj : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 2 0
  let nx : ℕ → ℕ → ℕ := fun a t => (t + 1) % fl a
  let same : ℕ → ℕ := fun a =>
    ∑ t ∈ Finset.range (fl a), (if lit (fk a t) (fi a t) % 2 = lit (fk a t) (fj a t) % 2 then (1 : ℕ) else 0)
  (∀ c : ℕ, c < m → ((len c = 2 ∨ len c = 3) ∧
     (∀ p : ℕ, p < len c → (lit c p / 2 < n ∧ (∀ q : ℕ, q < p → lit c q / 2 ≠ lit c p / 2))))) →
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) →
  (∀ a : ℕ, a < Fa.length → (0 < fl a ∧ (∀ t : ℕ, t < fl a →
     (fk a t < m ∧ fi a t < len (fk a t) ∧ fj a t = (fi a t + 1) % len (fk a t) ∧
      lit (fk a t) (fj a t) / 2 = lit (fk a (nx a t)) (fi a (nx a t)) / 2)))) →
  (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → ∃ a : ℕ, a < Fa.length ∧ ∃ t : ℕ, t < fl a ∧ fk a t = c ∧ fi a t = p) →
  (∀ a : ℕ, a < Fa.length → ∀ t : ℕ, t < fl a → ∀ b : ℕ, b < Fa.length → ∀ s : ℕ, s < fl b →
     fk a t = fk b s → fi a t = fi b s → (a = b ∧ t = s)) →
  (∀ g : ℕ → ℕ → Bool,
     (∀ a : ℕ, a < Fa.length → ∀ t : ℕ, t < fl a → g (fk a t) (fj a t) = g (fk a (nx a t)) (fi a (nx a t))) →
     ∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → ∀ d : ℕ, d < m → ∀ q : ℕ, q < len d →
       lit c p / 2 = lit d q / 2 → g c p = g d q) →
  (∀ f : ℕ → Bool,
     (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → f (lit c p / 2) = f (lit c 0 / 2)) →
     ∀ v : ℕ, v < n → f v = f 0) →
  (m + n + Fa.length = (∑ c ∈ Finset.range m, len c) + 2) →
  (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) →
  (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d) →
  (n = m ∧ (∀ a : ℕ, a < Fa.length → same a % 2 = 1)) := by

  open L_lib_25812_aux Finset in
  classical
  intro Cl n Fa m len lit nae fl fk fi fj nx same hcl hused hface hcov huniq hcycles hconn heuler hunsat hmin
  have hm : 0 < m := by
    by_contra! no
    exact hunsat ⟨fun _ => false,fun c hc => False.elim (by omega)⟩
  let C := Fin m
  let F := Fin Fa.length
  let V := Fin n
  let k (c : C) := len c.val
  let l (a : F) := fl a.val
  have arity (c : C) : k c = 2 ∨ k c = 3 := (hcl _ c.isLt).1
  have hp (c : C) : 0 < k c := by rcases arity c with e | e <;> omega
  have hl (a : F) : 0 < l a := (hface _ a.isLt).1
  have hn : 0 < n := by
    have h := (hcl 0 hm).2 0 (hp ⟨0,hm⟩)
    omega
  letI : Nonempty C := ⟨⟨0,hm⟩⟩
  letI : Nonempty V := ⟨⟨0,hn⟩⟩
  have raw (a : F) (t : Fin (l a)) := (hface _ a.isLt).2 _ t.isLt
  let corner (x : Pos l) : Pos k :=
    ⟨⟨fk x.1.val x.2.val,(raw x.1 x.2).1⟩,⟨fi x.1.val x.2.val,(raw x.1 x.2).2.1⟩⟩
  let i : Pos l ≃ Pos k := Equiv.ofBijective corner ⟨by
      rintro ⟨a,t⟩ ⟨b,s⟩ e
      have hk := congrArg (fun x : Pos k => x.1.val) e
      have hi := congrArg (fun x : Pos k => x.2.val) e
      obtain ⟨ha,ht⟩ := huniq _ a.isLt _ t.isLt _ b.isLt _ s.isLt hk hi
      have E : a=b := Fin.ext ha
      subst b
      have E : t=s := Fin.ext ht
      subst s
      rfl,
    by
      rintro ⟨c,p⟩
      obtain ⟨a,ha,t,ht,eqc,eqp⟩ := hcov _ c.isLt _ p.isLt
      refine ⟨⟨⟨a,ha⟩,⟨t,ht⟩⟩,?_⟩
      apply Sigma.ext
      · exact Fin.ext eqc
      · have H : ∀ {u v : Pos k}, u.1 = v.1 → u.2.val = v.2.val → HEq u.2 v.2 := by
          rintro ⟨x,u⟩ ⟨y,v⟩ e e'
          dsimp only at e e'
          subst y
          exact heq_of_eq (Fin.ext e')
        exact H (Fin.ext eqc) eqp⟩
  let vtx (e : Pos k) : V := ⟨lit e.1.val e.2.val / 2,(hcl _ e.1.isLt).2 _ e.2.isLt |>.1⟩
  let sig (e : Pos k) : Bool := lit e.1.val e.2.val % 2 == 1
  let s (a : F) := same a.val
  have literalJ (a : F) (t : Fin (l a)) :
      (turn (i ⟨a,t⟩)).2.val = fj a.val t.val := by
    change (finRotate _ (corner ⟨a,t⟩).2).val = _
    exact (rotate_val _).trans (raw a t).2.2.1.symm
  have link (a : F) (t : Fin (l a)) : vtx (turn (i ⟨a,t⟩)) = vtx (i ⟨a,finRotate (l a) t⟩) := by
    apply Fin.ext
    change lit (fk a.val t.val) (turn (i ⟨a,t⟩)).2.val / 2 =
      lit (fk a.val (finRotate (l a) t).val) (fi a.val (finRotate (l a) t).val) / 2
    rw [literalJ,rotate_val]
    exact (raw a t).2.2.2
  have euler : Fintype.card C + Fintype.card V + Fintype.card F = Fintype.card (Pos k)+2 := by
    simp only [C,V,F,Fintype.card_fin,Fintype.card_sigma]
    simp only [Fintype.card_fin,k,Fin.sum_univ_eq_sum_range]
    exact heuler
  have connV (A : V → Q) (adj : ∀ e, A (vtx e) = A (vtx (turn e))) (u v : V) : A u = A v := by
    have advance (c : C) (p : ℕ) (hp' : p < k c) :
        A (vtx ⟨c,⟨p,hp'⟩⟩) = A (vtx ⟨c,⟨0,hp c⟩⟩) := by
      induction p with
      | zero => rfl
      | succ p ih =>
        let e : Pos k := ⟨c,⟨p,by omega⟩⟩
        have h : turn e = ⟨c,⟨p+1,hp'⟩⟩ := by
          change (⟨c,finRotate (k c) e.2⟩ : Pos k) = ⟨c,⟨p+1,hp'⟩⟩
          congr 1
          apply Fin.ext
          rw [rotate_val,Nat.mod_eq_of_lt (show e.2.val+1 < k c from hp')]
        rw [←h,←adj e]
        exact ih (by omega)
    let T (j : ℕ) : Bool := if hj : j < n then decide (A ⟨j,hj⟩ = A v) else false
    have Tfin (j : V) : T j.val = decide (A j = A v) := by
      rcases j with ⟨j,hj⟩
      rw [show T j = _ from dite_eq_left hj]
    have across (c : ℕ) (hc : c < m) (p : ℕ) (hq : p < len c) :
        T (lit c p / 2) = T (lit c 0 / 2) := by
      change T (vtx ⟨⟨c,hc⟩,⟨p,hq⟩⟩).val = T (vtx ⟨⟨c,hc⟩,⟨0,hp ⟨c,hc⟩⟩⟩).val
      rw [Tfin,Tfin,advance ⟨c,hc⟩ p hq]
    have eq := (hconn T across u.val u.isLt).trans (hconn T across v.val v.isLt).symm
    rw [Tfin,Tfin] at eq
    exact of_decide_eq_true (eq.trans (by simp))
  have connD (A : C ⊕ F → Q) (adj : ∀ e : Pos k, A (.inl e.1) = A (.inr (faceOf i e)))
      (u v : C ⊕ F) : A u = A v := by
    have across (e d : Pos k) (hv : vtx e = vtx d) : A (.inl e.1) = A (.inl d.1) := by
      let T (c p : ℕ) : Bool := if hc : c < m then decide (A (.inl ⟨c,hc⟩) = A (.inl d.1)) else false
      have Tfin (c : C) (p : ℕ) : T c.val p = decide (A (.inl c) = A (.inl d.1)) := by
        rcases c with ⟨c,hc⟩
        exact dite_eq_left hc
      have along (a : ℕ) (ha : a < Fa.length) (t : ℕ) (ht : t < fl a) :
          T (fk a t) (fj a t) = T (fk a (nx a t)) (fi a (nx a t)) := by
        let f : F := ⟨a,ha⟩
        let p : Fin (l f) := ⟨t,ht⟩
        let q := finRotate (l f) p
        have hq : q.val = nx a t := rotate_val p
        have eqc : A (.inl (i ⟨f,p⟩).1) = A (.inl (i ⟨f,q⟩).1) := by
          rw [adj (i ⟨f,p⟩),adj (i ⟨f,q⟩)]
          simp [faceOf]
        have hidx : (i ⟨f,q⟩).1.val = fk a (nx a t) := congrArg (fk a) hq
        rw [←hidx]
        change T (i ⟨f,p⟩).1.val (fj a t) = T (i ⟨f,q⟩).1.val (fi a (nx a t))
        rw [Tfin (i ⟨f,p⟩).1 (fj a t),Tfin (i ⟨f,q⟩).1 (fi a (nx a t)),eqc]
      have eq := hcycles T along e.1.val e.1.isLt e.2.val e.2.isLt d.1.val d.1.isLt d.2.val d.2.isLt
        (congrArg Fin.val hv)
      rw [Tfin e.1 e.2.val,Tfin d.1 d.2.val] at eq
      exact of_decide_eq_true (eq.trans (by simp))
    have onto (z : V) : ∃ e : Pos k, vtx e = z := by
      obtain ⟨c,hc,p,hp',e⟩ := hused _ z.isLt
      exact ⟨⟨⟨c,hc⟩,⟨p,hp'⟩⟩,Fin.ext e⟩
    choose occ ho using onto
    let f (x : V) := A (.inl (occ x).1)
    have atOcc (e : Pos k) : f (vtx e) = A (.inl e.1) := across _ e (ho (vtx e))
    have con (e : Pos k) : f (vtx e) = f (vtx (turn e)) := by rw [atOcc,atOcc]; rfl
    let z : V := ⟨0,hn⟩
    have all (w : C ⊕ F) : A w = f z := by
      rcases w with c | a
      · let e : Pos k := ⟨c,⟨0,hp c⟩⟩
        exact (atOcc e).symm.trans (connV f con _ _)
      · let t : Fin (l a) := ⟨0,hl a⟩
        let e := i ⟨a,t⟩
        have hf : faceOf i e = a := by simp [e,faceOf]
        exact (hf ▸ (adj e).symm).trans ((atOcc e).symm.trans (connV f con _ _))
    exact (all u).trans (all v).symm
  have parity_sign (a : F) : sameCount i sig a = s a := by
    change (univ.filter (fun t : Fin (l a) => sign sig (i ⟨a,t⟩) = true)).card = s a
    rw [←bits_nat]
    let count (t : ℕ) : ℕ :=
      if lit (fk a.val t) (fi a.val t) % 2 = lit (fk a.val t) (fj a.val t) % 2 then 1 else 0
    have each (t : Fin (l a)) : natBit (sign sig (i ⟨a,t⟩)) = count t.val := by
      let x := lit (fk a.val t.val) (fi a.val t.val)
      let y := lit (fk a.val t.val) (fj a.val t.val)
      unfold natBit sign sig
      rw [literalJ]
      change (if ((x % 2 == 1) == (y % 2 == 1)) = true then 1 else 0) =
        (if x % 2 = y % 2 then 1 else 0)
      have mod2 (x y : ℕ) : ((x % 2 == 1) == (y % 2 == 1)) = true ↔ x % 2 = y % 2 := by
        simp only [beq_iff_eq]
        constructor
        · intro e
          by_contra h
          obtain h₁ | h₁ : x % 2 = 0 ∨ x % 2 = 1 := by omega
          · have h₂ : y % 2 = 1 := by omega
            simp [h₁,h₂] at e
          · have h₂ : y % 2 = 0 := by omega
            simp [h₁,h₂] at e
        · intro e
          rw [e]
      by_cases h : x % 2 = y % 2
      · rw [ite_eq_left ((mod2 x y).2 h),ite_eq_left h]
      · rw [ite_eq_right (fun he => h ((mod2 x y).1 he)),ite_eq_right h]
    simp_rw [each]
    exact Fin.sum_univ_eq_sum_range count (l a)
  have agrees (A : ℕ → Bool) (B : V → Bool) (ab : ∀ j : V,A j.val = B j) (c : C) :
      nae A c.val ↔ Good vtx sig B c := by
    change (∃ p : ℕ, p < len c.val ∧ ∃ q : ℕ, q < len c.val ∧ _) ↔ _
    constructor
    · rintro ⟨p,hp',q,hq,e⟩
      refine ⟨⟨p,hp'⟩,⟨q,hq⟩,?_⟩
      simpa only [vtx,sig,←ab] using e
    · rintro ⟨p,q,e⟩
      change (B (vtx ⟨c,p⟩) != sig ⟨c,p⟩) ≠ (B (vtx ⟨c,q⟩) != sig ⟨c,q⟩) at e
      rw [←ab,←ab] at e
      exact ⟨p.val,p.isLt,q.val,q.isLt,e⟩
  have unsat : ¬∃ B : V → Bool, ∀ c, Good vtx sig B c := by
    rintro ⟨B,good⟩
    let A (j : ℕ) := if h : j < n then B ⟨j,h⟩ else false
    refine hunsat ⟨A,fun c hc => ?_⟩
    exact (agrees A B (fun ⟨j,hj⟩ => dite_eq_left hj) ⟨c,hc⟩).mpr (good ⟨c,hc⟩)
  have noMatch : ¬ ∃ M : (netGraph i s).Subgraph, M.IsPerfectMatching := by
    rintro ⟨M,pm⟩
    obtain ⟨B,hc,hf⟩ := perfect_selection i s arity M pm
    exact unsat (selection_realize euler link connV connD arity sig B hc (fun a => parity_sign a ▸ hf a))
  have repairs (c : C) (p q : Fin (k c)) (h : p ≠ q) :
      ∃ f, Near (netGraph i s) (.inl ⟨c,p⟩) (.inl ⟨c,q⟩) f := by
    obtain ⟨A,hA⟩ := hmin _ c.isLt
    let B (j : V) := A j.val
    have other (d : C) (dc : d≠c) : Good vtx sig B d :=
      (agrees A B (fun _ => rfl) d).mp (hA _ d.isLt (fun h => dc (Fin.ext h)))
    have notC : ¬Good vtx sig B c := by
      intro yes
      refine unsat ⟨B,fun d => ?_⟩
      by_cases de : d=c
      · exact de.symm ▸ yes
      · exact other d de
    refine local_near i s arity (select vtx sig B) c p q h (fun d => ?_) (fun a => ?_)
    · rw [select_count vtx sig B d (arity d)]
      by_cases dc : d=c
      · subst d
        simp [notC]
      · simp [dc,other d dc]
    · rw [←parity_sign]
      exact selection_parity i vtx sig link B a
  obtain ⟨cc,allOdd⟩ := cut_profile i s arity hl noMatch repairs
  have nn : Fintype.card (Pos k) = 2 * Fintype.card C + Fintype.card (Center k) := by
    have ce : Fintype.card (Center k) =
        (univ.filter (fun c : C => k c=3)).card :=
      Fintype.card_of_subtype _ (fun c => by simp)
    rw [ce,Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ = ∑ c : C, (2+(if k c=3 then 1 else 0) : ℕ) := by
        apply sum_congr rfl
        intro c _
        rcases arity c with h | h <;> simp [h]
      _ = _ := by
        simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
        rw [Nat.mul_comm (Fintype.card C) 2]
        congr 1
        simpa only [Nat.cast_id] using sum_boole (R:=ℕ) (fun c : C => k c=3) univ
  rw [nn,cc] at euler
  have hv : Fintype.card V = Fintype.card C := by omega
  exact ⟨by simpa [V,C] using hv,fun a ha => allOdd ⟨a,ha⟩⟩


end PEqualNP.Outside.L_lib_25812_aux

theorem PEqualNP.Outside.L_lib_25812 :
    ∀ (Cl : List (List ℕ)) (n : ℕ) (Fa : List (List (List ℕ))),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let fl : ℕ → ℕ := fun a => (Fa.getD a []).length
  let fk : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 0 0
  let fi : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 1 0
  let fj : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 2 0
  let nx : ℕ → ℕ → ℕ := fun a t => (t + 1) % fl a
  let same : ℕ → ℕ := fun a =>
    ∑ t ∈ Finset.range (fl a), (if lit (fk a t) (fi a t) % 2 = lit (fk a t) (fj a t) % 2 then (1 : ℕ) else 0)
  (∀ c : ℕ, c < m → ((len c = 2 ∨ len c = 3) ∧
     (∀ p : ℕ, p < len c → (lit c p / 2 < n ∧ (∀ q : ℕ, q < p → lit c q / 2 ≠ lit c p / 2))))) →
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) →
  (∀ a : ℕ, a < Fa.length → (0 < fl a ∧ (∀ t : ℕ, t < fl a →
     (fk a t < m ∧ fi a t < len (fk a t) ∧ fj a t = (fi a t + 1) % len (fk a t) ∧
      lit (fk a t) (fj a t) / 2 = lit (fk a (nx a t)) (fi a (nx a t)) / 2)))) →
  (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → ∃ a : ℕ, a < Fa.length ∧ ∃ t : ℕ, t < fl a ∧ fk a t = c ∧ fi a t = p) →
  (∀ a : ℕ, a < Fa.length → ∀ t : ℕ, t < fl a → ∀ b : ℕ, b < Fa.length → ∀ s : ℕ, s < fl b →
     fk a t = fk b s → fi a t = fi b s → (a = b ∧ t = s)) →
  (∀ g : ℕ → ℕ → Bool,
     (∀ a : ℕ, a < Fa.length → ∀ t : ℕ, t < fl a → g (fk a t) (fj a t) = g (fk a (nx a t)) (fi a (nx a t))) →
     ∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → ∀ d : ℕ, d < m → ∀ q : ℕ, q < len d →
       lit c p / 2 = lit d q / 2 → g c p = g d q) →
  (∀ f : ℕ → Bool,
     (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → f (lit c p / 2) = f (lit c 0 / 2)) →
     ∀ v : ℕ, v < n → f v = f 0) →
  (m + n + Fa.length = (∑ c ∈ Finset.range m, len c) + 2) →
  (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) →
  (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d) →
  6 ≤ (∑ a ∈ Finset.range Fa.length, (if fl a = 2 then (1 : ℕ) else 0)) +
      2 * (∑ c ∈ Finset.range m, (if len c = 2 then (1 : ℕ) else 0)) := by

  intro Cl n Fa m len lit nae fl fk fi fj nx same hcl hused hface hcov huniq hcycles hconn heuler hunsat hmin
  classical
  have model : n = m := by
    exact (L_lib_25812_aux.balanced Cl n Fa hcl hused hface hcov huniq hcycles hconn heuler hunsat hmin).1
  have lower (a : ℕ) (ha : a < Fa.length) : 2 ≤ fl a := by
    have hpos := (hface a ha).1
    by_contra! h
    have h1 : fl a=1 := by omega
    obtain ⟨hk,hi,hj,he⟩ := (hface a ha).2 0 (by omega)
    have hz : nx a 0=0 := by simp [nx,h1]
    rw [hz] at he
    have hne : fi a 0≠fj a 0 := by
      obtain hh | hh := (hcl _ hk).1
      · rw [hj,hh]
        omega
      · rw [hj,hh]
        omega
    have hj' : fj a 0 < len (fk a 0) := by
      rw [hj]
      exact Nat.mod_lt _ (by omega)
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact ((hcl _ hk).2 _ hj').2 _ hlt he.symm
    · exact ((hcl _ hk).2 _ hi).2 _ hlt he
  have total : (∑ a ∈ Finset.range Fa.length, fl a) = ∑ c ∈ Finset.range m, len c := by
    let A := (Finset.range Fa.length).sigma (fun a => Finset.range (fl a))
    let C := (Finset.range m).sigma (fun c => Finset.range (len c))
    let f (p : Sigma (fun _ : ℕ => ℕ)) := (⟨fk p.1 p.2,fi p.1 p.2⟩ : Sigma (fun _ : ℕ => ℕ))
    have image : A.image f=C := by
      ext p
      rcases p with ⟨c,i⟩
      simp only [Finset.mem_image,A,C,Finset.mem_sigma,Finset.mem_range]
      constructor
      · rintro ⟨⟨a,t⟩,⟨ha,ht⟩,h⟩
        have a₁ : fk a t=c := congrArg Sigma.fst h
        have a₂ : fi a t=i := congrArg Sigma.snd h
        obtain ⟨e₁,e₂,_,_⟩ := (hface a ha).2 t ht
        exact ⟨a₁ ▸ e₁,(a₁ ▸ a₂ ▸ e₂)⟩
      · rintro ⟨hc,hi⟩
        obtain ⟨a,ha,t,ht,e₁,e₂⟩ := hcov c hc i hi
        exact ⟨⟨a,t⟩,⟨ha,ht⟩,by simp [f,e₁,e₂]⟩
    have inj : Set.InjOn f (↑A : Set (Sigma (fun _ : ℕ => ℕ))) := by
      rintro ⟨a,t⟩ ha ⟨b,s⟩ hb h
      have e₁ : fk a t=fk b s := congrArg Sigma.fst h
      have e₂ : fi a t=fi b s := congrArg Sigma.snd h
      simp only [Finset.mem_coe,A,Finset.mem_sigma,Finset.mem_range] at ha hb
      obtain ⟨E,F⟩ := huniq a ha.1 t ha.2 b hb.1 s hb.2 e₁ e₂
      simp [E,F]
    have eq := Finset.card_image_iff.mpr inj
    rw [image] at eq
    simpa only [A,C,Finset.card_sigma,Finset.card_range] using eq.symm
  let short := ∑ c ∈ Finset.range m, (if len c=2 then (1:ℕ) else 0)
  let digons := ∑ a ∈ Finset.range Fa.length, (if fl a=2 then (1:ℕ) else 0)
  let corners := ∑ c ∈ Finset.range m, len c
  have sumCls : corners + short=3*m := by
    unfold corners short
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ c ∈ Finset.range m, (3:ℕ) := by
        apply Finset.sum_congr rfl
        intro c hc
        rcases (hcl c (Finset.mem_range.mp hc)).1 with h|h <;> simp [h]
      _ = _ := by simp [Nat.mul_comm]
  have sumFace : 3*Fa.length ≤ corners+digons := by
    unfold corners digons
    rw [← total,← Finset.sum_add_distrib]
    calc
      _ = ∑ a ∈ Finset.range Fa.length, (3:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a ha
        have h := lower a (Finset.mem_range.mp ha)
        by_cases x : fl a=2
        · simp [x]
        · simp [x]; omega
  change m+n+Fa.length=corners+2 at heuler
  change 6≤digons+2*short
  omega
