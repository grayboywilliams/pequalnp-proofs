import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26054_aux

private abbrev Form := List (List ℕ)

private def literal (A : ℕ → Bool) (l : ℕ) : Bool :=
  A (l / 2) != (l % 2 == 1)

private def Satisfies (F : Form) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    literal A ((F.getD c []).getD p 0) ≠ literal A ((F.getD c []).getD q 0)

private def SatB (F : Form) (A : ℕ → Bool) (c : ℕ) : Bool :=
  (List.range (F.getD c []).length).any fun p =>
    (List.range (F.getD c []).length).any fun q =>
      literal A ((F.getD c []).getD p 0) != literal A ((F.getD c []).getD q 0)

private theorem sat_iff (F : Form) (A : ℕ → Bool) (c : ℕ) : SatB F A c = true ↔ Satisfies F A c := by
  simp [SatB,Satisfies,List.any_eq_true,List.mem_range,bne_iff_ne]

private inductive Decision
  | leaf (c : ℕ)
  | ask (v : ℕ) (lo hi : Decision)

private def agrees (F : Form) (c : ℕ) (known : List (ℕ × Bool)) (b : Bool) :=
  (F.getD c []).all fun l => known.contains (l / 2,b != (l % 2 == 1))

private def verify (F : Form) : Decision → List (ℕ × Bool) → Bool
  | .leaf c, known => decide (c < F.length) && (agrees F c known false || agrees F c known true)
  | .ask v lo hi, known => verify F lo ((v,false)::known) && verify F hi ((v,true)::known)

private theorem leaf_bad (F : Form) (A : ℕ → Bool) (c : ℕ) (known : List (ℕ × Bool)) (b : Bool)
    (h : agrees F c known b = true) (hk : ∀ e ∈ known, A e.1 = e.2) : ¬Satisfies F A c := by
  have hval (p : ℕ) (hp : p < (F.getD c []).length) : literal A ((F.getD c []).getD p 0) = b := by
    let l := (F.getD c []).getD p 0
    have hl : l ∈ F.getD c [] := by
      unfold l
      rw [List.getD_eq_getElem _ _ hp]
      exact List.getElem_mem _
    have hb := List.all_eq_true.mp h l hl
    have he := hk (l / 2,b != (l % 2 == 1)) (List.contains_iff_mem.mp hb)
    change A (l / 2) = (b != (l % 2 == 1)) at he
    change literal A l = b
    unfold literal
    rw [he]
    cases b <;> cases (l % 2 == 1) <;> decide
  exact fun ⟨p,hp,q,hq,hne⟩ => hne ((hval p hp).trans (hval q hq).symm)

private theorem decision_bad (F : Form) (A : ℕ → Bool) (d : Decision)
    (known : List (ℕ × Bool)) (h : verify F d known = true) (hk : ∀ e ∈ known, A e.1 = e.2) :
    ∃ c, c < F.length ∧ ¬Satisfies F A c := by
  induction d generalizing known with
  | leaf c =>
    simp only [verify,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    exact ⟨c,h.1,h.2.elim (fun h => leaf_bad _ _ _ _ _ h hk) (fun h => leaf_bad _ _ _ _ _ h hk)⟩
  | ask v lo hi hlo hhi =>
    simp only [verify,Bool.and_eq_true] at h
    cases hv : A v
    · exact hlo _ h.1 (fun e he => (List.mem_cons.mp he).elim (fun hh => hh.symm ▸ hv) (hk e))
    · exact hhi _ h.2 (fun e he => (List.mem_cons.mp he).elim (fun hh => hh.symm ▸ hv) (hk e))

private def F : Form := [[0, 6, 8], [0, 10, 12], [2, 6, 10], [2, 8, 12], [4, 6, 12], [4, 8, 10], [0, 2, 14], [0, 4, 16], [2, 4, 18], [14, 16, 18]]
private def Ws : List ℕ := [157, 142, 149, 141, 204, 180, 135, 263, 440, 7]
private def cert : Decision := (.ask 0 (.ask 1 (.ask 2 (.ask 3 (.ask 4 (.leaf 0) (.ask 5 (.leaf 2) (.ask 6 (.leaf 4) (.ask 7 (.leaf 6) (.ask 8 (.leaf 7) (.ask 9 (.leaf 8) (.leaf 9))))))) (.ask 4 (.ask 5 (.leaf 5) (.ask 6 (.leaf 3) (.ask 7 (.leaf 6) (.ask 8 (.leaf 7) (.ask 9 (.leaf 8) (.leaf 9)))))) (.ask 5 (.ask 6 (.leaf 1) (.ask 7 (.leaf 6) (.ask 8 (.leaf 7) (.ask 9 (.leaf 8) (.leaf 9))))) (.ask 6 (.ask 7 (.leaf 6) (.ask 8 (.leaf 7) (.ask 9 (.leaf 8) (.leaf 9)))) (.ask 7 (.leaf 6) (.ask 8 (.leaf 7) (.ask 9 (.leaf 8) (.leaf 9)))))))) (.ask 3 (.ask 4 (.leaf 0) (.ask 5 (.leaf 2) (.leaf 5))) (.ask 4 (.ask 5 (.ask 6 (.leaf 1) (.leaf 4)) (.ask 6 (.leaf 3) (.leaf 4))) (.ask 5 (.ask 6 (.leaf 1) (.leaf 4)) (.leaf 5))))) (.ask 2 (.ask 3 (.ask 4 (.leaf 0) (.ask 5 (.ask 6 (.leaf 1) (.leaf 3)) (.ask 6 (.leaf 4) (.leaf 3)))) (.ask 4 (.ask 5 (.leaf 5) (.leaf 2)) (.ask 5 (.ask 6 (.leaf 1) (.leaf 3)) (.leaf 2)))) (.ask 3 (.ask 4 (.leaf 0) (.ask 5 (.ask 6 (.leaf 1) (.leaf 3)) (.leaf 5))) (.ask 4 (.ask 5 (.ask 6 (.leaf 1) (.leaf 4)) (.leaf 2)) (.ask 5 (.ask 6 (.leaf 1) (.leaf 3)) (.leaf 2)))))) (.ask 1 (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf 2) (.ask 6 (.leaf 3) (.leaf 1))) (.ask 5 (.leaf 2) (.ask 6 (.leaf 4) (.leaf 1)))) (.ask 4 (.ask 5 (.leaf 5) (.ask 6 (.leaf 3) (.leaf 1))) (.leaf 0))) (.ask 3 (.ask 4 (.ask 5 (.leaf 2) (.ask 6 (.leaf 3) (.leaf 1))) (.ask 5 (.leaf 2) (.leaf 5))) (.ask 4 (.ask 5 (.ask 6 (.leaf 3) (.leaf 4)) (.ask 6 (.leaf 3) (.leaf 1))) (.leaf 0)))) (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf 5) (.ask 6 (.leaf 4) (.leaf 1))) (.ask 5 (.ask 6 (.leaf 4) (.leaf 3)) (.ask 6 (.leaf 4) (.leaf 1)))) (.ask 4 (.ask 5 (.leaf 5) (.leaf 2)) (.leaf 0))) (.ask 3 (.ask 4 (.ask 5 (.ask 6 (.ask 7 (.ask 8 (.ask 9 (.leaf 9) (.leaf 8)) (.leaf 7)) (.leaf 6)) (.ask 7 (.ask 8 (.ask 9 (.leaf 9) (.leaf 8)) (.leaf 7)) (.leaf 6))) (.ask 6 (.ask 7 (.ask 8 (.ask 9 (.leaf 9) (.leaf 8)) (.leaf 7)) (.leaf 6)) (.leaf 1))) (.ask 5 (.ask 6 (.ask 7 (.ask 8 (.ask 9 (.leaf 9) (.leaf 8)) (.leaf 7)) (.leaf 6)) (.leaf 3)) (.leaf 5))) (.ask 4 (.ask 5 (.ask 6 (.ask 7 (.ask 8 (.ask 9 (.leaf 9) (.leaf 8)) (.leaf 7)) (.leaf 6)) (.leaf 4)) (.leaf 2)) (.leaf 0))))))
private theorem check : verify F cert [] = true := by decide +kernel
private theorem sizes : ∀ c : Fin 10, (F.getD c.val []).length = 3 := by decide
private def var (c : Fin 10) (p : Fin 3) := (F.getD c.val []).getD p.val 0 / 2
private theorem occ : ∀ v : Fin 10, ∃ c : Fin 10, ∃ p : Fin 3, var c p = v.val := by decide +kernel
private theorem bound : ∀ (c : Fin 10) (p : Fin 3), var c p < 10 := by decide +kernel
private theorem distinct : ∀ (c : Fin 10) (p q : Fin 3), q.val < p.val → var c q ≠ var c p :=
  by decide +kernel
private theorem linear (c : Fin 10) :
    ∀ (d : Fin 10) (p q r s : Fin 3), d.val < c.val → q.val < p.val →
      ¬ (var c p = var d r ∧ var c q = var d s) := by
  fin_cases c <;> decide +kernel
private theorem minimal : ∀ c d : Fin 10, d ≠ c →
    SatB F (fun i => (Ws.getD c.val 0).testBit i) d.val = true := by decide +kernel

end PEqualNP.Outside.L_lib_26054_aux

theorem PEqualNP.Outside.L_lib_26054 : ¬ (¬ (∃ (Cl : List (List ℕ)) (n : ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  9 ≤ n ∧
  n ≤ 10 ∧
  m = n ∧
  (∀ c : ℕ, c < m → ((len c = 3) ∧
     (∀ p : ℕ, p < len c → (lit c p / 2 < n ∧ (∀ q : ℕ, q < p → lit c q / 2 ≠ lit c p / 2))))) ∧
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) ∧
  (∀ c : ℕ, c < m → ∀ d : ℕ, d < c → ∀ p : ℕ, p < len c → ∀ q : ℕ, q < p → ∀ r : ℕ, r < len d → ∀ s : ℕ, s < len d →
     ¬ (lit c p / 2 = lit d r / 2 ∧ lit c q / 2 = lit d s / 2)) ∧
  (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) ∧
  (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d))) := by
  open L_lib_26054_aux in
  intro H
  apply H
  refine ⟨F,10,by decide,by decide,rfl,?_,?_,?_,?_,?_⟩
  · intro c hc
    let i : Fin 10 := ⟨c,hc⟩
    refine ⟨sizes i,fun p hp => ?_⟩
    let j : Fin 3 := ⟨p,hp.trans_eq (sizes i)⟩
    exact ⟨bound i j,fun q hq => distinct i j ⟨q,hq.trans j.isLt⟩ hq⟩
  · intro v hv
    obtain ⟨c,p,e⟩ := occ ⟨v,hv⟩
    exact ⟨c.val,c.isLt,p.val,p.isLt.trans_eq (sizes c).symm,e⟩
  · intro c hc d hd p hp q hq r hr s hs
    let i : Fin 10 := ⟨c,hc⟩
    let j : Fin 10 := ⟨d,hd.trans hc⟩
    let p' : Fin 3 := ⟨p,hp.trans_eq (sizes i)⟩
    let q' : Fin 3 := ⟨q,hq.trans p'.isLt⟩
    let r' : Fin 3 := ⟨r,hr.trans_eq (sizes j)⟩
    let s' : Fin 3 := ⟨s,hs.trans_eq (sizes j)⟩
    exact linear i j p' q' r' s' hd hq
  · rintro ⟨A,hA⟩
    obtain ⟨c,hc,hn⟩ := decision_bad F A cert [] check (by simp)
    exact hn (hA c hc)
  · intro c hc
    refine ⟨fun i => (Ws.getD c 0).testBit i,fun d hd hne => ?_⟩
    exact (sat_iff _ _ _).mp (minimal ⟨c,hc⟩ ⟨d,hd⟩ (fun e => hne (congrArg Fin.val e)))
