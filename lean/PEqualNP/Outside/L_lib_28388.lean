import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28388_aux

open PEqualNP.Library

abbrev swapped (M : OracleTM2) : OracleTM2 := { M with yes := M.no, no := M.yes }

abbrev mapped (M : OracleTM2) (g : Bool → Bool) : OracleTM2 :=
  { M with queryBit := g ∘ M.queryBit }

def pull (g : Bool → Bool) (A : Language Bool) : Language Bool :=
  {y : List Bool | y.map g ∈ A}

lemma swapped_step (M : OracleTM2) (A : Language Bool) : (swapped M).step A = M.step Aᶜ := by
  classical
  funext c
  change Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ at c
  simp only [OracleTM2.step, swapped]
  let y := (c.stk M.kq).reverse.map M.queryBit
  by_cases h : y ∈ A
  · have hn : y ∉ Aᶜ := by intro hz; exact hz h
    dsimp only [y] at h hn
    rw [ite_eq_left h, ite_eq_right hn]
  · have hn : y ∈ Aᶜ := h
    dsimp only [y] at h hn
    rw [ite_eq_right h, ite_eq_left hn]

lemma mapped_step (M : OracleTM2) (A : Language Bool) (g : Bool → Bool) :
    (mapped M g).step A = M.step (pull g A) := by
  classical
  funext c
  change Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ at c
  simp only [OracleTM2.step, mapped]
  let q := (c.stk M.kq).reverse
  have h : (q.map M.queryBit ∈ pull g A) = (q.map (g ∘ M.queryBit) ∈ A) := by
    apply propext
    change (q.map M.queryBit).map g ∈ A ↔ _
    rw [List.map_map]
  by_cases he : q.map M.queryBit ∈ pull g A
  · have ha : q.map (g ∘ M.queryBit) ∈ A := (h ▸ he)
    dsimp only [q] at he ha
    rw [ite_eq_left he, ite_eq_left ha]
  · have ha : q.map (g ∘ M.queryBit) ∉ A := h ▸ he
    dsimp only [q] at he ha
    rw [ite_eq_right he, ite_eq_right ha]

lemma swap_dec {α Γ : Type} {A : Language Bool} {e : α → List Γ} {S : Set α}
    (h : OracleDecidableInPolyTime Aᶜ e S) : OracleDecidableInPolyTime A e S := by
  obtain ⟨p,f,M,ei,eo,mem,run⟩ := h
  refine ⟨p,f,swapped M,ei,eo,mem,fun a => ?_⟩
  rw [swapped_step]
  exact run a

lemma map_dec {α Γ : Type} {A : Language Bool} {e : α → List Γ} {S : Set α}
    (g : Bool → Bool) (h : OracleDecidableInPolyTime (pull g A) e S) :
    OracleDecidableInPolyTime A e S := by
  obtain ⟨p,f,M,ei,eo,mem,run⟩ := h
  refine ⟨p,f,mapped M g,ei,eo,mem,fun a => ?_⟩
  rw [mapped_step]
  exact run a

def flip : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

lemma output_flip {α Γ : Type} {A : Language Bool} {e : α → List Γ} {S : Set α}
    (h : OracleDecidableInPolyTime A e S) : OracleDecidableInPolyTime A e Sᶜ := by
  obtain ⟨p,f,M,ei,eo,mem,run⟩ := h
  refine ⟨p,(fun a => !f a),M,ei,eo.trans flip,?_,?_⟩
  · intro a
    simp only [Set.mem_compl_iff,mem,Bool.not_eq_true',Bool.not_eq_true]
  · intro a
    have eflip : (Computability.encodeBool (!f a)).map (eo.trans flip).symm =
        (Computability.encodeBool (f a)).map eo.symm := by
      change [eo.symm (!!f a)] = [eo.symm (f a)]
      rw [Bool.not_not]
    rw [eflip]
    exact run a

lemma oracleP_swap (A : Language Bool) : OracleP Aᶜ ⊆ OracleP A :=
  fun _ h => swap_dec h

lemma oracleNP_swap (A : Language Bool) : OracleNP Aᶜ ⊆ OracleNP A := by
  intro L h
  obtain ⟨R,p,hR,hr⟩ := h
  exact ⟨R,p,swap_dec hR,hr⟩

lemma oracleP_map (A : Language Bool) (g : Bool → Bool) : OracleP (pull g A) ⊆ OracleP A :=
  fun _ h => map_dec g h

lemma oracleNP_map (A : Language Bool) (g : Bool → Bool) : OracleNP (pull g A) ⊆ OracleNP A := by
  intro L h
  obtain ⟨R,p,hR,hr⟩ := h
  exact ⟨R,p,map_dec g hR,hr⟩

lemma pull_invol (A : Language Bool) : pull Bool.not (pull Bool.not A) = A := by
  ext y
  change ((y.map Bool.not).map Bool.not ∈ A) ↔ y ∈ A
  have h : List.map Bool.not (List.map Bool.not y) = y := by
    induction y with
    | nil => rfl
    | cons b l ih => simp [ih]
  rw [h]

lemma p_compl (A : Language Bool) : OracleP Aᶜ = OracleP A :=
  Set.Subset.antisymm (oracleP_swap A) (by simpa only [compl_compl] using oracleP_swap Aᶜ)

lemma np_compl (A : Language Bool) : OracleNP Aᶜ = OracleNP A :=
  Set.Subset.antisymm (oracleNP_swap A) (by simpa only [compl_compl] using oracleNP_swap Aᶜ)

lemma p_invol (A : Language Bool) : OracleP (pull Bool.not A) = OracleP A :=
  Set.Subset.antisymm (oracleP_map A Bool.not) (by
    simpa only [pull_invol] using oracleP_map (pull Bool.not A) Bool.not)

lemma np_invol (A : Language Bool) : OracleNP (pull Bool.not A) = OracleNP A :=
  Set.Subset.antisymm (oracleNP_map A Bool.not) (by
    simpa only [pull_invol] using oracleNP_map (pull Bool.not A) Bool.not)

end PEqualNP.Outside.L_lib_28388_aux

theorem PEqualNP.Outside.L_lib_28388 :
    ∀ A : Language Bool,
  PEqualNP.Library.OracleP Aᶜ = PEqualNP.Library.OracleP A ∧
  PEqualNP.Library.OracleNP Aᶜ = PEqualNP.Library.OracleNP A ∧
  (∀ g : Bool → Bool,
    PEqualNP.Library.OracleP ({y : List Bool | y.map g ∈ A} : Language Bool) ⊆ PEqualNP.Library.OracleP A ∧
    PEqualNP.Library.OracleNP ({y : List Bool | y.map g ∈ A} : Language Bool) ⊆ PEqualNP.Library.OracleNP A) ∧
  PEqualNP.Library.OracleP ({y : List Bool | y.map (fun b : Bool => !b) ∈ A} : Language Bool) =
    PEqualNP.Library.OracleP A ∧
  PEqualNP.Library.OracleNP ({y : List Bool | y.map (fun b : Bool => !b) ∈ A} : Language Bool) =
    PEqualNP.Library.OracleNP A ∧
  (∀ L : Language Bool, L ∈ PEqualNP.Library.OracleP A → Lᶜ ∈ PEqualNP.Library.OracleP A) ∧
  (PEqualNP.Library.OracleP A = PEqualNP.Library.OracleNP A →
    ∀ L : Language Bool, L ∈ PEqualNP.Library.OracleNP A → Lᶜ ∈ PEqualNP.Library.OracleNP A) := by
  intro A
  open L_lib_28388_aux in
  refine ⟨p_compl A,np_compl A,fun g => ⟨oracleP_map A g,oracleNP_map A g⟩,
    p_invol A,np_invol A,fun L h => output_flip h,?_⟩
  intro eq L h
  rw [←eq] at h ⊢
  exact L_lib_28388_aux.output_flip h
