import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP/Outside/V_meta_125399__k14.lean (bose317), Apache-2.0.
   Compact completion covers follow bose317's V_meta_125443__k15.lean.
   The projection/extension certificate below is generated independently. -/
namespace PEqualNP.Outside.V_meta_124019__k13_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def vbs : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => vbs k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, vbs k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, vbs k (insert z av))
def vai : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => vai u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, vai u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, vai u (insert z av0) av)
def vhg (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def vbj (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, vhg bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vm : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', vbj bop uop s z s' ∧ vm zs s'
variable {bop uop goal}
theorem vcw {k n : ℕ} {av : Finset α} (h : vbs bop uop goal k av) (hle : k ≤ n) :
    vbs bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem vcm {k : ℕ} {av1 av2 : Finset α} (h : vbs bop uop goal k av1) (hsub : av1 ⊆ av2) :
    vbs bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem vbb {u : ℕ} {av0 av1 av2 : Finset α}
    (h : vai bop uop u av0 av1) (hsub : av2 ⊆ av1) : vai bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vet {u m : ℕ} {av0 av : Finset α}
    (hr : vai bop uop u av0 av) (hb : vbs bop uop goal m av) :
    vbs bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using vcm hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vcy {u : ℕ} {av0 av : Finset α} (h : vai bop uop u av0 av) :
    vai bop uop (u + 1) av0 av := Or.inl h
theorem vdf {u : ℕ} {av0 av : Finset α} (h : vai bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    vai bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem vdg {u : ℕ} {av0 av : Finset α} (h : vai bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    vai bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : vai bop uop u av0 s) (hs : vbj bop uop s z s') :
    vai bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact vbb (vdf hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact vbb (vdg hr ha hz) (Finset.insert_subset_insert z hsub)
theorem vd6 {k : ℕ} {av : Finset α} (h : vbs bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, vm bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) :
    vbs bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, vcm hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, vcm hb hsub⟩)
theorem v7 {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem vcb (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := v7 htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end Live
section Por
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)
def ved (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, vhg bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vbk : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', ved bop uop ls s z s' ∧ vbk z zs s'
variable {bop uop goal}
theorem vo {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : vbk bop uop goal ls zs s) :
    vm bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : vbj bop uop s0 z1 s1) (h2 : vbj bop uop s1 z2 s2)
    (hnot : ¬ ved bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, vbj bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, vbj bop uop s0 z2 sm ∧ vbj bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]
def ve7 : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ ve7 xs ys)
  | _, _ => False
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : ve7 xs ys) :
    ve7 (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ ve7 ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def v2 (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, vbj bop uop s0 z sm ∧ v2 bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : v2 bop uop p s0 s1) (h2 : v2 bop uop q s1 s2) :
    v2 bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : v2 bop uop p s0 s1) (h2 : vbj bop uop s1 z s2) :
    v2 bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : v2 bop uop p s0 s1) (h2 : vm bop uop goal q s1) :
    vm bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : v2 bop uop p s0 s) :
    vai bop uop p.length av0 s := by
  have h0 : vai bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      vai bop uop u av0 s1 → v2 bop uop p s1 s2 → vai bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vm bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, vm bop uop goal ys s') → ¬ ve7 ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      v2 bop uop pfx s0 s →
      vm bop uop goal sfx s →
      vbk bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : ved bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, v2 bop uop prev_rev.reverse s0 s_prev ∧ vbj bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, v2 bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, v2 bop uop L s_cur s_prev ∧ vbj bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold v2 at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold v2 at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, vbj bop uop s_cur u sm ∧ v2 bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : vai bop uop prev_rev.reverse.length av0 s' :=
            vbb (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : vm bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : vbs bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : vbs bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            vet hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := vd6 hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : vm bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : ve7 ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : v2 bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem vd8 {k : ℕ} {av0 : Finset ℕ} (h : vbs bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, vbk bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := vd6 h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vm bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vm bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vm bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, vm bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor
end Por
section Lists
theorem vb {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem vak {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma vhe {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma vy (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma v9 (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma vfi (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def ve (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma vdw (x l : ℕ) : ve x l = (x / 64 ^ l) % 64 := by
  unfold ve
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma vx (x : ℕ) : ve x 0 = x % 64 := by rw [vdw]; simp
lemma vw (x l : ℕ) : ve x (l + 1) = ve (x / 64) l := by
  rw [vdw, vdw, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma vas (x y l : ℕ) : ve (x &&& y) l = ve x l &&& ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vca (x y l : ℕ) : ve (x ||| y) l = ve x l ||| ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vcn : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, ve x l + ve y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, ve (x + y) l = ve x l + ve y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [vx] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, ve (x / 64) l + ve (y / 64) l < 64 := fun l hl => by
      simpa [vw] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [vx, vx, vx, hmod]
      | succ l => rw [vw, vw, vw, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vh : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, ve y l ≤ ve x l) →
    x - y < 64 ^ L ∧ ∀ l < L, ve (x - y) l = ve x l - ve y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [vx] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, ve (y / 64) l ≤ ve (x / 64) l := fun l hl => by
      simpa [vw] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, ve b l ≤ ve a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [vx] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [vw] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [vx, vx, vx, hmod]
    | succ l => rw [vw, vw, vw, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def vj : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * vj L
def v0 (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * v0 K rest
lemma vad : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& vj L = vj L ↔ ∀ l < L, 32 ≤ ve x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [vj]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold vj
    have hm : (32 + 64 * vj L) % 64 = 32 := by omega
    have hd : (32 + 64 * vj L) / 64 = vj L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [vx]; exact h0
      | succ l => rw [vw]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [vx] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [vw] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma vbv (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    v0 K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, ve (v0 K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [v0], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold v0
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [vx]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [vw]
        have hdiv : ((32 + K - p.2) + 64 * v0 K rest) / 64 = v0 K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vag {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma vgw {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma vf1 {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma vav {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def vp (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma vha (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma vq (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v4 (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma vbn {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma vat {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma vcz {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : vp M' av (a &&& M')) (hb : vp M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    vp M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [vq] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, vq]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [v4] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, vat (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, vat (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma vc0 {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : vp M' av (a &&& M')) (hz : z ∈ uopM M a) :
    vp M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [vbn hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def vf (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma vv (M' w : ℕ) : vf M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold vf; simp
theorem vaj {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      vm (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, vp M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => vf M' w = true)).card ≤ zs.length ∧
        vbs (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : vf M' target = false := by
      cases h : vf M' target
      · rfl
      · rcases (vv M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => vf M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, vp M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => vf M' w = true)).card ≤
          (rest.filter (fun w => vf M' w = true)).card +
          (if vf M' a = true then 1 else 0) + (if vf M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => vf M' w = true))
          (rest.filter (fun w => vf M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => vf M' w = true)).card ≤
            (if vf M' a = true then 1 else 0) + (if vf M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => vf M' w = true)).card =
          (rest.filter (fun w => vf M' w = true)).card + (if vf M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : vf M' a = true → vf M' b = true → vf M' z = true := by
        intro hfa hfb
        rw [vv] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [vq]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [v4]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : vf M' a = true ∨ vf M' b = true ∨ vf M' z = true
      · have hz_in : vp M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (vv M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vq, h0]; left; simp
              · rw [v4, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vq, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [v4, h1, Nat.or_comm, vat (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vv M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vq, h0]; left; simp
              · rw [v4, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vq, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [v4, h1, vat (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vv M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vp M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : vf M' a <;> cases hfb : vf M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : vf M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : vf M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : vf M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases vcz av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vp M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, vp M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : vf M' z = vf M' a := by
        rw [hzeq, Bool.eq_iff_iff, vv, vv, vbn hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => vf M' w = true)).card ≤
          (rest.filter (fun w => vf M' w = true)).card + (if vf M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if vf M' a = true then {a} else ∅)
          (rest.filter (fun w => vf M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => vf M' w = true)).card =
          (rest.filter (fun w => vf M' w = true)).card + (if vf M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : vf M' a = true
      · have hz_in : vp M' av (z &&& M') := by
          rcases (vv M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vp M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases vc0 hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vp M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, vp M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩
end MaskOps
section Encoding
def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l
theorem vef (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega
def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)
lemma veq {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma v6 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, vef, veq]
lemma v5 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, vef, veq]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v6, v6, v6]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v6, v6, v6]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v5, v5, v5]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v5, v5, v5]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v6, v6]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v5, v5]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def vaw (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma vda (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ vaw M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [vaw, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
end Encoding
abbrev W : Type := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))
abbrev W.tt (w : W) : ℕ := w.1.1.1
abbrev W.lo (w : W) : ℕ := w.1.1.2
abbrev W.hi (w : W) : ℕ := w.1.2.1
abbrev W.s0 (w : W) : ℕ := w.1.2.2
abbrev W.s1 (w : W) : ℕ := w.2.1.1
abbrev W.a (w : W) : ℕ := w.2.1.2
abbrev W.b (w : W) : ℕ := w.2.2.1
abbrev W.c (w : W) : ℕ := w.2.2.2
section Wmk
variable (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ)
theorem W.tt_mk : W.tt (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x0 := rfl
theorem W.lo_mk : W.lo (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x1 := rfl
theorem W.hi_mk : W.hi (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x2 := rfl
theorem W.s0_mk : W.s0 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x3 := rfl
theorem W.s1_mk : W.s1 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x4 := rfl
theorem W.a_mk : W.a (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x5 := rfl
theorem W.b_mk : W.b (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x6 := rfl
theorem W.c_mk : W.c (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x7 := rfl
end Wmk
abbrev St : Type := ℕ × ℕ × List W
abbrev St.ls (s : St) : ℕ := s.1
abbrev St.pz (s : St) : ℕ := s.2.1
abbrev St.ws (s : St) : List W := s.2.2
section FastEval
def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem vf6 (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem vcd (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def vhd (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def vf3 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : vhd ls a b s = true := by
  unfold vhd; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : vf3 ls a s = true := by
  unfold vf3; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def vz (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem vb1 (d : Bool) : vz d [] = 0 := rfl
theorem vao (d : Bool) (w : W) (ws : List W) : vz d (w :: ws) = (wsep d w) ||| vz d ws := rfl
theorem vff (d : Bool) (l1 l2 : List W) : vz d (l1 ++ l2) = vz d l1 ||| vz d l2 := by
  induction l1 with
  | nil => simp [vb1]
  | cons x xs ih => simp [vao, ih, Nat.or_assoc]
theorem vc9 (d : Bool) (ws : List W) (r : ℕ) :
    (vz d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [vb1]
  | cons w ws ih => simp [vao, ih]
def vb7 (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (vz true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws
def vdu (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (vb7 m60 ws 0 0) true (Nat.beq (vz false ws) m60)
def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws
theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp
def va5 (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem ver {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    va5 cell z ws = true := by
  unfold va5; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]
def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc
theorem vi7 (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def vc6 (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem vdv (target : ℕ) (ws : List W) : vc6 target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [vc6]; rfl
    | cons _ _ => simp [vc6]
def vb4 (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def vdo (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws
def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem vi6 (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def vdm (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (vdu m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (vz false c) m60))
    chkT
def vlp (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (vz d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vdm m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vdm m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vdm m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (vdm m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))
def vlq (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vlp m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (va5 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vlq cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (vhd ls a.tt b.tt tt)
def vih (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut
def vii (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (vih cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def vlr (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (vz d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vdm m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (vdm m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def vls (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vlr m60 guard d maxNext sz next a preCut pre post tt pz0)
        (va5 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vls cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (vf3 ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def vhf (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (vc6 target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (vii cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (vii cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (vz false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def vgj (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vc6 target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vb4 target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vdo cell target ngoal ws)
            (fun k2 _ => vhf cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def vcq (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (vz false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if vdu m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem vgp (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    vdm m60 chkT chkS next ls pz c = (vcq m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold vdm vcq; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (vz false c) m60 <;> cases vdu m60 c <;> simp
def vbi (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !vhd ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va5 cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor pmCut (vz d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then vcq m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then vcq m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then vcq m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then vcq m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def vbm (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    vbi cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    vbi cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    vbm cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def van (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    vbm cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    van cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def vc7 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !vf3 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va5 cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (vz d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then vcq m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then vcq m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def vgy (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    vc7 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    vgy cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def vgx (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (vz false st0.ws) m60 then van cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    van cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    vgy cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma vec {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem vi3 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (vbi cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne vlq vlp vbi rOfW
  simp only [vf6, brec, vi7, vcd, vgp]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases vhd ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va5 cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vec, hd, Bool.and_assoc]
  · cases vhd ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va5 cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vec, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      vih cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (vbm cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (vih cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [vf6, brec, brec, ih, vi3, vi3]
    simp only [vbm, List.any_append]
    cases (vbi cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (vbi cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      vii cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (van cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (vii cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (vih cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [vf6, brec, ih, bInner_eq]
    simp only [van, List.any_append]
    cases (vbm cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (vc7 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne vls vlr vc7
  simp only [vf6, brec, vi7, vcd, vgp]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases vf3 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases va5 cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, vec, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vgy cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [vgy, List.any_append]
    cases (vc7 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem vgz (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    vhf cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (vc6 target st0.ws || (vgx cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold vhf vgx
  simp only [vf6, vcd, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (vz false st0.ws) m60 <;> simp
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def vbe (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (vz (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then vdu m60 l else true)
end FastEval
section Soundness
def vea (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, ve x l ≤ 1 ∧ (ve x l = 1 → P l)
def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  vea w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  vea w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : vea w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : vea w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc
lemma vab {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    vea w.c lanes.length (fun l => vf (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ vav hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, vca]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := vgw ha1 hb1
  refine ⟨h1, fun he => (vv _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma vaz {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v6, v5]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbz {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v6, v5]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbd {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, v6, v5]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [vq, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨vav ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [vca]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vgw u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vq]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨vag ha.hb.1, fun l hl => ?_⟩
    rw [vas]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vf1 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vq, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [v4, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨vag ha.ha.1, fun l hl => ?_⟩
    rw [vas]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vf1 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v4, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨vav ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [vca]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vgw u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v4]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, vat (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, vat (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨⟨⟨M ^^^ a.tt, lo⟩, ⟨hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [W.tt_mk, W.lo_mk, W.hi_mk, W.s0_mk, W.s1_mk, W.a_mk, W.b_mk, W.c_mk]
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v6, v5]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbn (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbn (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      ve (a.c &&& b.c) l ≤ ve zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vas, vca]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp
lemma vep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma v8 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    vz true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vc9, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [vbd (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [vbd (hwf w hw)] at hwr; simp [hr] at hwr
lemma vam {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    vz false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := v7 h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [vc9, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := vcb (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (vep M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [vaz (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [vaz (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), vm (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := v7 htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := vcb (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (vep M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases vep M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases vep M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := vcb (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (vep M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma vdy {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (vz true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, v9, v9]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, vc9, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [vbd (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [vbd (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [vbd (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      vb7 (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, v9]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (vz true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (vb7 (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (vb7 (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (vb7 (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (vb7 (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, vf6, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [v9, Nat.testBit_lor, vaz hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [v9, Nat.testBit_lor, vy, vbz hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [v9, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [v9, Nat.testBit_lor, vaz hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [v9, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [v9, Nat.testBit_lor, vy, vbz hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [v9, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, v9, Nat.testBit_lor, vaz hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [v9, Nat.testBit_lor, vy, vbz hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := vdy rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [v9, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [v9, Nat.testBit_lor, vaz hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, v9, Nat.testBit_lor, vy, vbz hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := vdy rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, vcd, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := vdy rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := vdy rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma vbh {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    vdu (2 ^ pairs.length - 1) ws = true := by
  unfold vdu; rw [brec]
  by_cases h0 : Nat.beq (vz false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := v7 h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := vam hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma vb5 {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    vb4 target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := vak hnd h
    simp [vb4, vcd, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [vb4, vcd, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [vb4, vcd, Bool.or_eq_true, Nat.beq_eq, vy]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [vb4, vcd, Bool.or_eq_true, Nat.beq_eq, v9]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := vak hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [vb4, vcd, hx, hae]
lemma vde {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    vdo M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := vb5 hnd h h1
    cases ws with
    | nil => simp [vb4] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [vdo, vb4] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [vb4, vcd, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [vdo, vf6, vcd, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [vb4] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := v7 h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [vdo, vcd, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [vdo, vf6, vcd, Bool.or_eq_true, Nat.beq_eq, vy, v9, vfi]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [vdo, vf6, vcd, Bool.or_eq_true, Nat.beq_eq, vy, v9]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
def vl (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => ve w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    vl ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => vf (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [vl]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (vab hwf_w).2 l hl
    simp only [vl, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => vf (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : vf (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold vl at iht; omega
    · have hc0 : ve w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def vbq (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    ve pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      vai (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, vp M_l av (w.tt &&& M_l)) ∧
      ve pz l + lb_l + vl ws l = 32 + u + k
lemma va6 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbs (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbq avM_fn lanes k pz ws)
    (htr : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& vj lanes.length = vj lanes.length := by
  rw [vad lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, vp (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := vaj hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := vet hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (vcw hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ vbi cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (vz d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ vbi cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (vz d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ vbm cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vbm, List.mem_append, List.reverse_nil, vb1, v9, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vbm, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vao, v9, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ vbi cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (vz d l0)) (vz d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ vbi cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (vz d l0)) (vz d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ van cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, van, List.mem_append, List.reverse_nil, vb1, v9, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, van, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, vao, v9, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ vc7 cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (vz d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ vgy cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vgy, List.mem_append, List.reverse_nil, vb1, v9, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vgy, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vao, v9, Nat.or_assoc] using hc
lemma veu {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : vl l1 l = vl l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : vbq avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ ve pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    vbq avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧
      ve pz0 l + ve nw.c l = ve pz l + ve (a.c &&& b.c) l) := by
  have hac_bl := vab hwf_a
  have hbc_bl := vab hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := vag hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact vav (vav hwf_a.ha.1 hwf_b.ha.1) (vag hwf_a.hb.1)
    · exact vav (vag hwf_a.ha.1) (vav hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, ve nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vas, vca]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, ve (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [vas]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (vf1 h1 h2).1
  have hadd := vcn lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := vh lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, ve ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ ve ((pz + (a.c &&& b.c)) - nw.c) l ∧
      ve ((pz + (a.c &&& b.c)) - nw.c) l + ve nw.c l = ve pz l + ve (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : ve (a.c &&& b.c) l ≤ ve nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vai (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), vp M_l av' (w.tt &&& M_l)) ∧
        ve ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + vl (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vl ws l = ve a.c l + ve b.c l + vl r l := by
      rw [veu hperm l]; simp only [vl, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : vl (nw :: r) l = ve nw.c l + vl r l := by
      simp only [vl, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : ve a.c l = 0 ∧ ve b.c l = 0
    · rcases vcz av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, vcy hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [vas, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vdf hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [vas, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : ve a.c l = 1 ∨ ve b.c l = 1 := by omega
      have hz_in : vp (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (vv _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vq, h0]; left; simp
            · rw [v4, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vq, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [v4, h1, Nat.or_comm, vat (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (vv _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vq, h0]; left; simp
            · rw [v4, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vq, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [v4, h1, vat (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [vas] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := vh lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vl (nw :: b :: r) l = ve b.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vh lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vl (nw :: a :: r) l = ve a.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vh lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := vh lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vl (nw :: a :: b :: r) l = ve a.c l + ve b.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : vbq avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ ve pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    vbq avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧ ve pz0 l = ve pz l - ve a.c l) := by
  have hac_bl := vab hwf_a
  have hsub0 := vh lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vai (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), vp M_l av' (w.tt &&& M_l)) ∧
        ve (pz - a.c) l + lb_l + vl (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vl ws l = ve a.c l + vl r l := by
      rw [veu hperm l]; simp only [vl, List.map_cons, List.sum_cons]
    have hsum_nwr : vl (nw :: r) l = ve a.c l + vl r l := by
      simp only [vl, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : ve a.c l = 0
    · rcases vc0 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, vcy hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vdg hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : ve a.c l = 1 := by omega
      have hz_in : vp (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, vbn (hL_sub _ hmem)]
        rcases (vv _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := vh lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vl (nw :: a :: r) l = ve a.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma vgr {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbs (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbq avM_fn lanes (k + 3) pz ws)
    (hpor : vbk (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ vgx M (2 ^ pairs.length - 1) (vj lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        vbq avM_fn lanes (k + 2) c.pz c.ws ∧
        vbk (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := vo hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := vak hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := vo htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := v7 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ ve pz l :=
      (vad lanes.length pz hinv.1).mp (va6 hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := vj lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ vcq m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold vcq; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := vbh hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := vam hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → vz d cws = m60) →
          ∃ c ∈ van M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              vbq avM_fn lanes (k + 2) c.pz c.ws ∧
              vbk (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : va5 M z ws = true :=
          ver hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : vhd ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨⟨⟨z, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, za⟩, ⟨zb, zc⟩⟩⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : vbq avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := va6 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [vad lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (vad lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : ve cpz l ≤ ve pz0 l := by
            rw [hcpz_eq]
            have hac_bl := vab hwf_a; have hbc_bl := vab hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ ve pz0 j := by
              intro j hj
              have hq : ve pz0 j + ve nw.c j = ve pz j + ve (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (vab hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(vh lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(vh lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := vh lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := vh lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : vz d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (vz d l0)) (vz d l1)) (vz d post) = vz d r := by
          simp [r, vff, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ vbi M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (vz d l0)) (vz d l1)) r post isOr := by
          unfold vbi
          have hpor' : vhd ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vy, v9, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, vy, v9, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : va5 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vy, v9, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (vz d l0)) (vz d l1)) (vz d post)) (if d then zs1 else zs0) =
              wsep d nw ||| vz d r := by
            rw [hbase_cut, v9, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (vz d l0)) (vz d l1)) (vz d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| vz d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, vy, v9, vfi] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| vz d r) m60 = true := by simpa [Nat.beq_eq, vao] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| vz d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, v9, ← hcut, vao, vao]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (vz d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| vz d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, v9, ← hcut, vao, vao]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (vz d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ van M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ van M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold vgx; simp only [vi6]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → vz false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact vam hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vhe hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (vha M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := vam hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vhe hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => v8 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (vha M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => v8 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : va5 M z ws = true :=
        ver hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : vf3 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨⟨⟨z, m60 ^^^ a.lo⟩, ⟨m60 ^^^ a.hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := va6 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [vad lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (vad lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := vab hwf_a
          have hsa := vh lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : vz true cws = m60 := v8 hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (vz true l0)) (vz true post) = vz true r := by
        simp [r, vff]
      have hun : ⟨z, cpz, cws⟩ ∈ vc7 M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (vz true l0)) r post := by
        unfold vc7
        have hpor' : vf3 ls a.tt (Nat.xor M a.tt) = true := by simpa [vfi, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : va5 M (Nat.xor M a.tt) ws = true := by simpa [vfi, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (vz true l0)) (vz true post)) a.s1 = wsep true nw ||| vz true r := by
          rw [hbase_cut, v9, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| vz true r) m60 = true := by simpa [Nat.beq_eq, vao] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ vgy M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ vgy M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold vgx; simp only [vi6]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩
theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbs (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbq avM_fn lanes k pz ws →
      vbk (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vgj M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vak hnd hpor
    simp [vgj, vdv, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vb5 hnd (vo hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vde hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vo hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change vhf M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vgj M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ls pz ws = true
        have hst := vgz M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vgj M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vdv, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vgr hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def vap (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * vap tt rest
def vaq (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * vaq tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vea (vap tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [vap], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vap
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vx]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vap tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vy] using he
      | succ l =>
        rw [vw]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vap tt rest) / 64 =
            vap tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vea (vaq tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [vaq], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vaq
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vx]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vaq tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vy] using he
      | succ l =>
        rw [vw]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vaq tt rest) / 64 =
            vaq tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma ve8 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, ve (sumC ws) l = vl ws l ∧ vl ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, vl, vdw], by simp [vl]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := vab hwf_w
    have hadd := vcn lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change ve (w.c + sumC rest) l = ve w.c l + vl rest l ∧
      ve w.c l + vl rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def vcv : ℕ := 68719476735
def vg : ℕ := 24724971
lemma hCELL_def : vcv = 2 ^ NM - 1 := by decide +kernel
lemma vbo (r : ℕ) : vcv.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def va2 : ℕ := 25
def vd : ℕ := 33554431
lemma vhb : vd = 2 ^ va2 - 1 := by decide +kernel
lemma vco (r : ℕ) : vd.testBit r = decide (r < va2) := by
 rw [vhb, Nat.testBit_two_pow_sub_one]

def vig : List (Fin 5 × Fin 5) := [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def veo : List (List Bool) := vig.map oneRow
def vb8 : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def avM (M : ℕ) : Finset ℕ := (vb8.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vdl (M k : ℕ) : Prop := ¬ vbs (bopM M) (uopM M) (vg &&& M) k (avM M)
def vfe (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (vap w.tt lanes) && Nat.beq w.b (vaq w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := vap w lanes
  let b := vaq w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def vbg : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then vbg xs acc else vbg xs (x :: acc)
lemma ve6 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : vfe M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold vfe at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, vy, v9, vfi] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem vaf (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, vef, getD_map_row]
theorem vf5 {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem vf4 {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]
theorem vf2 (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem vib {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vaf, vaf, vf2]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (vf5 h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [vf4 (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vaf, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (vf5 h)]; exact hi)
  · rw [vf4 (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = va2) (i r : ℕ) (hr : va2 ≤ r) :
    (beh W i).testBit r = false := by
  rw [vaf, vf4 (by omega)]; rfl
lemma vhc {x : ℕ} (hx : ∀ r, va2 ≤ r → x.testBit r = false) : x &&& vd = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, vco]
  by_cases h : r < va2 <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma vik {x : ℕ} (hx : ∀ r, va2 ≤ r → x.testBit r = false) : x ||| vd = vd := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, vco]
  by_cases h : r < va2 <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def vic (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem vc5 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = va2) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < va2 → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (va2 ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vaf, vf2]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (vf5 h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = va2) (av : Finset ℕ) (hinv : ∀ i, vp vd av (beh W i))
    (g : Gate) (hg : vic g) :
    ∃ z, (vp vd av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM vd a b) ∨
        (∃ a ∈ av, z ∈ uopM vd a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, va2 ≤ r → vd.testBit r = false := fun r hr => by rw [vco]; simp; omega
  have hmk' : ∀ r, r < va2 → vd.testBit r = true := fun r hr => by rw [vco]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vc5 hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), vc5 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vc5 hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), vc5 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vaf, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), vc5 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vaf, GateOp.eval], hi i r⟩
    · refine ⟨vd ^^^ beh W i, ?_, vc5 hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vaf, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, vc5 hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, vhc (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, vhc (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vaf, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, vc5 hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, vik (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, vik (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vaf, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨vd ^^^ beh W i, ?_, vc5 hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vaf, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def vf7 (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, vf7 gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [vf7]
  | cons g gs ih => intro W; show vf7 gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, vic g)
    (ht0 : vg ≠ 0) (ht1 : vg ≠ vd) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = va2 →
      (∀ i, vp vd av (beh W i)) → ∀ o, beh (vf7 gs W) o = vg →
      vbs (bopM vd) (uopM vd) vg gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = va2 := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, vp vd av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [vib hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, vp vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vib hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, vp vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vib hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : veo.length = va2 := by decide +kernel
lemma vi5 : ∀ w ∈ veo, w.length = 10 := by decide +kernel
lemma vcp : vg ≠ 0 ∧ vg ≠ vd ∧ vg &&& vd = vg := by decide +kernel
lemma hINP_cov : (List.range 10).all (fun i =>
    let x := beh veo i
    Nat.beq x 0 || Nat.beq x vd || (vb8.map (fun u => Nat.land u vd)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (vig.map (fun p => (24724971 : ℕ).testBit (5 * p.1.val + p.2.val))) = vg := by decide +kernel
def vau (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (vau i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [vau]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vau, if_pos h] using h
    · simp only [vau, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vau, if_pos h] using h.symm
    · simp only [vau, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold vau
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def vn : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => vau i j (vn xs w)
def vc8 : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (vc8 xs)
theorem vay (xs : List (Nat × Nat)) (w k : Nat) :
    (vn xs w).testBit k = w.testBit (vc8 xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (vn xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (vc8 xs).surjective k
  simpa only [vay] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    vn xs (a &&& b) = vn xs a &&& vn xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vay, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    vn xs (a ||| b) = vn xs a ||| vn xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vay, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    vn xs (a ^^^ b) = vn xs a ^^^ vn xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vay, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : vn xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [vay]
theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    vbs (bopM m) (uopM m) g k s →
    vbs (bopM (vn xs m)) (uopM (vn xs m))
      (vn xs g) k (s.image (vn xs)) := by
  let f := vn xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next
def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vbr (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbs (bopM M) (uopM M) (vg &&& M) k (avMA M A)
def ves : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: ves xs (am / 2) else ves xs (am / 2)
def inpA (am : ℕ) : List ℕ := ves vb8 am
theorem subRefute_of_all {M k : ℕ} (h : vbr M vb8 k) : vdl M k := h
def ven (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbk (bopM M) (uopM M) (vg &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : ven M A K []) :
    vbr M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vd8 hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vee (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def vbu (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := vaw M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (vbg raw []).map (mkW pairs lanes)
def vdt (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vaw M target (List.range NM)
  Nat.beq (Nat.land M vcv) M &&
  Nat.beq target (Nat.land vg M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (v0 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vg p.1) 0 && !Nat.beq (Nat.land vg p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vfe M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
def ve5 (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vaw M target (List.range NM)
  Nat.beq (Nat.land M vcv) M &&
  Nat.beq target (Nat.land vg M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (v0 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vg p.1) 0 && !Nat.beq (Nat.land vg p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vdt M target ngoal m60 guard binit K lanes inpw A =
      (ve5 M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vfe M (vaw M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vdn : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ vbg xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [vbg]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [vbg, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [vbg, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem vd7 : ∀ (xs acc : List ℕ), acc.Nodup → (vbg xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [vbg]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [vbg, if_pos hc]; exact ih acc h
    · rw [vbg, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem vdx (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (vbu M target lanes A).map W.tt =
      vbg ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem vgq {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    vfe M pairs lanes (mkW pairs lanes y) = true := by
  have e : vfe M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (vap y lanes) (vap y lanes) && Nat.beq (vaq y lanes) (vaq y lanes) &&
      Nat.beq (Nat.lor (vap y lanes) (vaq y lanes))
        (Nat.lor (vap y lanes) (vaq y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem vcc {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ vbu M target lanes A) :
    ∃ x ∈ A, w = mkW (vaw M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [vbu, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (vdn _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : ve5 M target ngoal m60 guard binit K lanes = true) :
    vdt M target ngoal m60 guard binit K lanes (vbu M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vdx]; exact vd7 _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vcc hw
    exact vgq (by rw [vy, vy, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbu M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vdx]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vdn _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vcc hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
def vhh : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: vhh n (Nat.div h 4096)
abbrev vil (h : ℕ) : List (ℕ × ℕ) := vhh 96 h

theorem vb3 : ∀ (L : List ℕ) (am : ℕ), (ves L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [ves]
    split_ifs
    · exact (vb3 xs (am / 2)).cons₂ x
    · exact (vb3 xs (am / 2)).cons x
lemma inpAll_cell_nodup : (vb8.map (· &&& vd)).Nodup := by decide +kernel
def vi4 (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms vd) Ms && !Nat.beq (Nat.land vg Ms) 0 &&
  !Nat.beq (Nat.land vg Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem vb2 {Ms Ks K m : ℕ} (h : vi4 Ms Ks K (inpA m) = true) (hL : vbr Ms (inpA m) Ks) :
    ven vd (inpA m) K (inpA m) := by
  unfold vi4 at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩ := h
  have hsub : Ms &&& vd = Ms := Nat.eq_of_beq_eq_true hsubb
  have ht0 : vg &&& Ms ≠ 0 := fun he => by simp [vy, he] at ht0b
  have ht1 : vg &&& Ms ≠ Ms := fun he => by simp [vy, he] at ht1b
  have hlen : K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks :=
    Nat.le_of_ble_eq_true hlenb
  have hcm : ∀ u : ℕ, (u &&& vd) &&& Ms = u &&& Ms := fun u => by
    rw [Nat.and_assoc, Nat.and_comm vd Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr := vo hpor
  have hinv : ∀ w ∈ S, vp Ms (avMA Ms (inpA m)) (w &&& Ms) := by
    intro w hw
    have hav := hS hw
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hav
    obtain ⟨⟨u, hu, rfl⟩, _, _⟩ := hav
    rw [hcm u]
    by_cases h0 : u &&& Ms = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& Ms = Ms
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), h0, h1⟩))
  obtain ⟨mc, hmc, hb⟩ := vaj (M := vd) (M' := Ms)
    (target := vg &&& vd) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => vf Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& vd)).Sublist (vb8.map (· &&& vd)) :=
      (List.filter_sublist.trans (vb3 vb8 m)).map _
    have hnd := inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f := (· &&& vd)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (vv _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK : mc ≤ Ks := by omega
  have hb2 := vcw hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vdt M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vbr p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => vee M req l && vbe m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ vbk (bopM M) (uopM M) (vg &&& M) 0 zs (l.map W.tt).toFinset) :
    ven M A K req := by
  unfold vdt at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, vfi,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vaw M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vda M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbs (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = vg &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    ve6 (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : vbk (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vo hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v7 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbv K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := ve8 hwf_l (by omega)
  have hsub_bi := vh lanes.length (v0 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbq (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact va6 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v8 hpairs hwf_l htr'
      rw [hl, vb1] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vbo] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vbo] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vaw, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : vbe m60 guard binit K l = true := by
    unfold vbe
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vy]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v8 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vam hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vbh hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vee M req l = true := by
    simp only [vee, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vee M req l && vbe m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (vaw vd vg (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (ve5 vd vg (Nat.xor vd vg) m60F 0 0 K [] &&
      (((vbu vd vg [] vb8).sublists.filter (vbe m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& vd)))) = true)
    (every : ∀ m ∈ masks, ven vd (inpA m) K (inpA m)) : vbr vd vb8 K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := vb8) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : vbe m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((vbu vd vg [] vb8).sublists.filter (vbe m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& vd) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := vcc (hlsub.subset hw)
    have htt : w.tt = y &&& vd := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [vy, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [vy, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev root (a:Nat):=ven vd (inpA a) 12 (inpA a)
def vij : List Nat := [495, 503, 507, 509, 510, 511, 751, 759, 763, 765, 766, 767, 879, 887, 891, 893, 894, 895, 943, 951, 955, 957, 958, 959, 975, 983, 987, 989, 990, 991, 1007, 1015, 1019, 1021, 1022, 1023]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈vij,root a):vdl vd 12 :=
 subRefute_of_all (coverTop (masks:=vij) (by decide +kernel) ha)
theorem refute_core (main_refute:vdl vd 12) (C : Circuit) (hF : ∀ g ∈ C.gates, vic g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (24724971 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, vp vd (avM vd) (beh veo i) := by
    intro i; by_cases h : i < 10
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh veo i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh veo i = vd
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond vi5 (Nat.le_of_not_lt h))
  have hfin : beh (vf7 C.gates veo) C.output = vg := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold veo; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := vcw (to_buildM C.gates hF vcp.1 vcp.2.1 10 veo (avM vd) vi5 hX_len hinv C.output hfin) hs
  rw [← vcp.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:vdl vd 12) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 10 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 5) =>
      (24724971 : ℕ).testBit (5 * u.val + v.val)) C) : 13 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_124019__k13_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_124019__k13_aux
namespace PEqualNP.Outside.V_meta_124019__k13_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E : Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: vhg (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ vhg (bopM E) (uopM E) (a.image f) w := by
  have nonflat (w:Nat) (hw:w &&& M=z) (nz:z≠0 ∧ z≠M): w≠0 ∧ w≠E := by
    constructor
    · intro e;subst w;simp at hw;exact nz.1 hw.symm
    · intro e;subst w;rw [Nat.and_comm,sub] at hw;exact nz.2 hw.symm
  rcases h with ⟨x,y,ne,rfl,h⟩ | ⟨x,rfl,h⟩
  · have hx :=ok x (by simp)
    have hy :=ok y (by simp)
    have diff:f x≠f y := by intro eq;rw [eq,hy] at hx;exact ne hx.symm
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    have go (w:Nat) (hw:w &&& M=z) (hh:w=f x &&& f y ∨ w=f x ||| f y):
        ∃ w,w &&& M=z ∧ vhg (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w :=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [vq,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [v4,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [vbn sub,hx,Finset.mem_singleton.mp hm]
    exact ⟨_,hw,Or.inr ⟨f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ hw nf⟩⟩⟩
lemma ext_trace {M E t:Nat} (sub:M &&& E=M) (zs:List Nat):
    ∀ (s:Finset Nat) (f:Nat → Nat), vm (bopM M) (uopM M) t zs s →
      (∀x∈s,f x &&& M=x) →
      ∃ y vs,y &&& M=t ∧ vs.length=zs.length ∧ vm (bopM E) (uopM E) y vs (s.image f) := by
  induction zs with
  | nil =>
    intro s f tr ok
    change s={t} at tr
    subst s
    exact ⟨f t,[],ok t (by simp),rfl,by simp [vm]⟩
  | cons z zs ih =>
    intro s f tr ok
    obtain ⟨s',⟨a,r,h,fresh,eq,rfl⟩,tr⟩:=tr
    have hr : r ⊆ s := by rw [eq]; exact Finset.subset_union_right
    obtain ⟨w,hw,hs⟩:=ext_gate sub h f (fun x hx=>ok x (eq ▸ Finset.mem_union_left _ hx))
    have hn:w∉s.image f:=by
      rintro hh
      obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hh
      have ee:=ok x hx
      rw [he,hw] at ee
      exact fresh (ee.symm ▸ hx)
    let g:=fun x=>if x=z then w else f x
    have gz:g z=w:=by simp [g]
    have gr:∀x∈r,g x=f x:=by
      intro x hx
      have hne:x≠z:=fun hh=>fresh (hh ▸ hr hx)
      simp [g,hne]
    have hg:∀x∈insert z r,g x &&& M=x:=by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|he
      · rw [gz,hw]
      · rw [gr _ he,ok _ (hr he)]
    obtain ⟨y,vs,hy,hl,hv⟩:=ih _ g tr hg
    have ee:r.image g=r.image f:=Finset.image_congr gr
    rw [Finset.image_insert,gz,ee] at hv
    exact ⟨y,w::vs,hy,by simp [hl],_,⟨a.image f,r.image f,hs,hn,by rw [eq,Finset.image_union],rfl⟩,hv⟩
def Ext (d:Nat):Nat:=2^(25+d)-1
def Y (j:Nat):Nat:=24724971+33554432*j
lemma ext_range (d y:Nat) (hy:y &&& vd=vg) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [vhb,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%33554432=24724971 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(33554432*2^d)=24724971+33554432*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 33554432 (2^d))
  have hb:=Nat.mod_lt y (show 0<33554432*2^d by positivity)
  refine ⟨y%(33554432*2^d)/33554432,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def vr (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbs (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def vf0 (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbk (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem vba {M K : ℕ} {A : List ℕ} (h : vf0 Q M A K []) :
    vr Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vd8 hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def va3 (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vaw M target (List.range NM)
  Nat.beq (Nat.land M vcv) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (v0 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vfe M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : va3 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vr Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vee M req l && vbe m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vgj M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vf0 Q M A K req := by
  unfold va3 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, vfi,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vaw M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vda M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbs (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = Q &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    ve6 (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : vbk (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vo hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v7 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbv K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := ve8 hwf_l (by omega)
  have hsub_bi := vh lanes.length (v0 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbq (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact va6 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v8 hpairs hwf_l htr'
      rw [hl, vb1] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vbo] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vbo] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vaw, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : vbe m60 guard binit K l = true := by
    unfold vbe
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vy]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v8 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vam hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vbh hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vee M req l = true := by
    simp only [vee, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vee M req l && vbe m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vgj M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem vcx (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => vee M [] l && p l) = L.filter p := by
  have h : (fun l => vee M [] l && p l) = p := by
    funext l; simp [vee]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : va3 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vr Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (vbe m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vgj M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vr Q M A K := by
  refine vba (prove_rootFreeV (req := []) hchk hL ?_)
  rw [vcx]; exact hRoots
def vb9 (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vaw M target (List.range NM)
  Nat.beq (Nat.land M vcv) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (v0 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    va3 Q M target ngoal m60 guard binit K lanes inpw A =
      (vb9 Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vfe M (vaw M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vd5 {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vb9 Q M target ngoal m60 guard binit K lanes = true) :
    va3 Q M target ngoal m60 guard binit K lanes (vbu M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vdx]; exact vd7 _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vcc hw
    exact vgq (by rw [vy, vy, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbu M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vdx]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vdn _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vcc hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem va {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : vb9 Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vr Q p.1 A (p.2 - 1))
    (hRoots : (((vbu M target lanes A).sublists.filter (vbe m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vgj M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vr Q M A K :=
  prove_submatAV (vd5 hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_124019__k13_aux
namespace PEqualNP.Outside.V_meta_124019__k13_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬vbs (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=vn (vil code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (vil code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤12 →
 ¬vm (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vlo (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (12≤k+(U.toFinset.filter (fun w=>vf m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vlo d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vlo,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv : ∀ w ∈ U.toFinset, vp m (avMA m U) (w &&& m) := by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=vaj sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (vcw hb (by omega))
lemma va4 (a d:Nat) (U:List Nat) (f:Nat → Nat)
    (sub:vd &&& Ext d=vd)
    (ok:(inpA a).all (fun w=> f (w &&& vd) &&& vd == w &&& vd)=true)
    (eq: (avMA vd (inpA a)).image f=U.toFinset)
    (all:∀j∈List.range (2^d),Cut d j U):root a:=by
 intro zs S hl hS req tr
 have es : S = avMA vd (inpA a) := by
   apply Finset.Subset.antisymm hS
   intro x hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx
   exact req w hw
 have hok:∀x∈S,f x &&& vd=x:=by
   intro x hx
   have hu:=hS hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hu
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hu
   exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (vo tr) hok
 have et:vg &&& vd=vg:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_124019__k13_aux
namespace PEqualNP.Outside.V_meta_124019__k13_aux
abbrev vfz:=Nat × Nat × List Nat
def vi8 (M T:Nat) (b:vfz):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ vr T b.1 b.2.2 b.2.1
def vid (M T:Nat) (b:vfz):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(vaw m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && vb9 T m t (m ^^^ t) q 0 0 k [] &&
 (((vbu m t [] b.2.2).sublists.filter (vbe q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !vgj m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:vfz} (h:vid M T b=true):vi8 M T b:=by
 simp only [vid,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,va hk vb hv⟩
def evB (b:vfz) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (vf b.1)).length)) &&
 words.all (fun x=>vf b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → vm (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma safeB {M T} {b:vfz} (h:vi8 M T b):Safe M T (evB b):=by
 intro k ws zs nd tr hl
 cases he:evB b k ws with
 | false=>rfl
 | true=>
  exfalso
  simp only [evB,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at he
  obtain ⟨hs,h0,h1,hb⟩:=h
  let xs:=ws.map W.tt
  have inv:∀x∈xs.toFinset,vp b.1 (avMA b.1 b.2.2) (x &&& b.1):=by
   intro x hx
   by_cases e:x &&& b.1=0
   · exact Or.inl e
   by_cases g:x &&& b.1=b.1
   · exact Or.inr (Or.inl g)
   rcases he.2 x (List.mem_toFinset.mp hx) with a|a
   · rcases (vv _ _).mp a with a|a <;> contradiction
   · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
       (List.mem_map.mpr ⟨_,a,by rw [Nat.and_assoc,Nat.and_self]⟩),e,g⟩))
  have eq: (xs.filter (vf b.1)).toFinset=xs.toFinset.filter (fun w=>vf b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (vf b.1))
  change (xs.filter (vf b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=vaj hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (vcw hv (by omega))
inductive vbt where
| leaf : vfz → vbt
| branch : Nat → vbt → vbt → vbt
def vbf (M T:Nat):vbt → Bool
| .leaf b => vid M T b
| .branch _ l r => vbf M T l && vbf M T r
def vi0 (x:Nat):vbt → vfz
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then vi0 x l else vi0 x r
lemma goodPick {M T} (t:vbt) (x:Nat) (h:vbf M T t=true):vi8 M T (vi0 x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [vbf,Bool.and_eq_true] at h
  simp only [vi0];split
  · exact il h.1
  · exact ir h.2
def vlk : vbt → List vfz
 | .leaf x => [x]
 | .branch _ a b => vlk a ++ vlk b
def vev (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vc6 target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vb4 target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vdo cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (vhf cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M target f) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbs (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbq avM_fn lanes k pz ws →
      vbk (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vev f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vak hnd hpor
    simp [vev, vdv, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vb5 hnd (vo hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vde hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vo hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive:=fun _=>Bool) (vhf M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vev f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (vo hpor) hle]
        dsimp only
        have hst := vgz M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vev f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vdv, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vgr hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va3 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vr Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vee M req l && vbe m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vev f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vf0 Q M A K req := by
  unfold va3 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, vfi,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vaw M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vda M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbs (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = Q &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    ve6 (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : vbk (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vo hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v7 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbv K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := ve8 hwf_l (by omega)
  have hsub_bi := vh lanes.length (v0 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbq (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact va6 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v8 hpairs hwf_l htr'
      rw [hl, vb1] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vbo] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vbo] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vaw, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : vbe m60 guard binit K l = true := by
    unfold vbe
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vy]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v8 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vam hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vbh hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vee M req l = true := by
    simp only [vee, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vee M req l && vbe m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vev f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va3 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vr Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (vbe m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vev f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vr Q M A K := by
  refine vba (prove_rootFreeVX (req := []) safe hchk hL ?_)
  rw [vcx]; exact hRoots
theorem vk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vb9 Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vr Q p.1 A (p.2 - 1))
    (hRoots : (((vbu M target lanes A).sublists.filter (vbe m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vev f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vr Q M A K :=
  prove_submatAVX safe (vd5 hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_124019__k13_aux
namespace PEqualNP.Outside.V_meta_124019__k13_aux
section
variable {Q:Nat}
end
def vfs (x:Nat):List Nat → Bool :=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):vfs x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (vfs x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool :=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (vfs x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (vf m)).length ∧
 (ws.map W.tt).all (fun x=>vf m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (vfs x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [vf6,vy] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=vf m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [vcd,vf]
   rw [hh,allowedBeq] at h
   cases hf:vf m w.tt with
   | true=>
     rw [hf] at h
     obtain ⟨hl,ok⟩:=ih _ h
     simp only [List.map_cons,List.filter_cons,hf,↓reduceIte,List.length_cons,List.all_cons,Bool.true_or,Bool.true_and,ok,and_true]
     change k - 1 ≤ _ at hl
     omega
   | false=>
     cases hg:pool.contains (w.tt &&& m) <;> rw [hf,hg] at h
     · contradiction
     · obtain ⟨hl,ok⟩:=ih _ h
       simp only [List.map_cons,List.filter_cons,hf,Bool.false_eq_true,↓reduceIte,List.all_cons,hg,Bool.false_or,Bool.true_and,ok,and_true]
       exact hl
def va9 (t:vbt) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=vi0 x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma vaa {M T} {t:vbt} (key:Nat → List W → Nat) (h:vbf M T t=true):
 Safe M T (va9 t key):=by
 intro k ws zs nd tr hl
 unfold va9
 rw [vf6]
 cases Nat.beq (key k ws) 0
 · let b:=vi0 (key k ws) t
   change scn b.1 b.2.2 ws (k-b.2.1)=false
   cases hh:scn b.1 b.2.2 ws (k-b.2.1)
   · rfl
   · have hv:=scn_ok _ _ _ _ hh
     have he:evB b k ws=true:=by
       simp only [evB,Bool.and_eq_true,Nat.ble_eq]
       exact ⟨by omega,hv.2⟩
     have hg:=safeB (goodPick t (key k ws) h) k ws zs nd tr hl
     rw [he] at hg;contradiction
 · rfl
def sumgrade (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
end PEqualNP.Outside.V_meta_124019__k13_aux

namespace PEqualNP.Outside.V_meta_124019__k13_aux
abbrev vgA0 : List Nat := [15,240,3840,4369,8738,18568]
abbrev vgA1 : List Nat := [15,240,3840,4369,9284,18568]
abbrev vgA2 : List Nat := [4103,8248,16832,585,1170,2340]
abbrev vgA3 : List Nat := [7,56,448,3584,4681,10532]
abbrev vgA4 : List Nat := [519,1080,2496,4169,8338,16676]
abbrev vgA5 : List Nat := [4103,8248,16832,36352,66121,132242,264484]
abbrev vgA6 : List Nat := [519,1080,73,146,292]
abbrev vgA7 : List Nat := [7,56,448,3584,4681,9362]
abbrev vgA8 : List Nat := [15,240,273,580,1160]
abbrev vgA9 : List Nat := [4103,8248,19968,585,1170,2340]
abbrev vgAa : List Nat := [4152,8640,19968,585,1170,2340]
abbrev vgAb : List Nat := [4111,8432,20224,33041,66082,132164,264328]
abbrev vgAc : List Nat := [259,524,1072,85,170]
abbrev vgAd : List Nat := [4111,8432,273,546,1092,2184]
abbrev vgAe : List Nat := [4336,12032,273,546,1092,2184]
abbrev vgAf : List Nat := [15,240,3840,61440,69905,139810,297096]
abbrev vjz : List Nat := [65551,131312,265984,4369,8738,17476,34952]
abbrev v3 : Nat := 1048575
abbrev var : Nat := 17043457
abbrev vax : Nat := 34359738367
abbrev va0 : Nat := 17043520
abbrev va1 : Nat := 272695312
abbrev va8 : Nat := 68173828
abbrev vbc : Nat := 7602176
abbrev vby : Nat := 486539264
abbrev vb6 : Nat := 17043456
abbrev vce : Nat := 9223372036854775807
abbrev vcf : Nat := 272629776
abbrev vcg : Nat := 272696336
abbrev vci : Nat := 5505024
abbrev vcj : Nat := 7077888
abbrev vck : Nat := 528347167
abbrev vcl : Nat := 390664203
abbrev vcr : Nat := 68719476735
abbrev vcs : Nat := 34086912
abbrev vct : Nat := 17043521
abbrev vc1 : Nat := 136348160
abbrev vc2 : Nat := 1152921504606846975
abbrev vc3 : Nat := 136347656
abbrev vdb : Nat := 4294967295
abbrev vdc : Nat := 272696320
abbrev vdd : Nat := 356586313
abbrev vdi : Nat := 18446744073709551615
abbrev vdj : Nat := 34086914
abbrev vdk : Nat := 494262109
abbrev vdp : Nat := 68174080
abbrev vdq : Nat := 17039361
abbrev vdr : Nat := 2883584
abbrev vds : Nat := 136348168
abbrev vd0 : Nat := 494262080
abbrev vd1 : Nat := 8126464
abbrev vd2 : Nat := 1064964
abbrev vd3 : Nat := 8521760
abbrev vd4 : Nat := 68173824
abbrev veg : Nat := 356586304
abbrev veh : Nat := 72057594037927935
abbrev vei : Nat := 469762048
abbrev vej : Nat := 460173339
abbrev vek : Nat := 494260253
abbrev vel : Nat := 452984832
abbrev vem : Nat := 136314888
abbrev vex : Nat := 18014398509481983
abbrev vey : Nat := 494141469
abbrev vez : Nat := 68157444
abbrev vfa : Nat := 357913920
abbrev vfb : Nat := 34905131040
abbrev vfc : Nat := 51130368
abbrev vfd : Nat := 268502016
abbrev vfj : Nat := 134251008
abbrev vfk : Nat := 34087040
abbrev vfl : Nat := 268501008
abbrev vfm : Nat := 323555339
abbrev vfn : Nat := 356585481
abbrev vfo : Nat := 255651855
abbrev vfp : Nat := 520093696
abbrev vfq : Nat := 34078722
abbrev vgc : Nat := 460175040
abbrev vgd : Nat := 323556032
abbrev vge : Nat := 511303710
abbrev vgf : Nat := 221564941
abbrev vgk : Nat := 136315392
abbrev vgl : Nat := 356585792
abbrev vgm : Nat := 356515849
abbrev vgn : Nat := 528220191
abbrev vgo : Nat := 503316480
abbrev vg2 : Nat := 356516672
abbrev vg3 : Nat := 520220703
abbrev vg4 : Nat := 272695296
abbrev vg5 : Nat := 390594571
abbrev vg6 : Nat := 272630784
abbrev vg7 : Nat := 357913941
abbrev vg8 : Nat := 477103900
abbrev vht : Nat := 36028797018963967
abbrev vhu : Nat := 142971416741920
abbrev vjb : Nat := 1125899906842623
abbrev vj0 : Nat := 9150170671482912
abbrev vgFullK : Nat := 12
abbrev ve9 := Nat × Nat × Nat

def vgCutEntryCheck (d K : Nat) (A : List Nat) (b : ve9) : Bool :=
  (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (A.toFinset.filter (fun w => vf b.1 w = true)).card)

def vdh (d K : Nat) (A : List Nat) (L : List ve9) : Bool :=
  L.all (vgCutEntryCheck d K A) &&
    (List.range (2^d)).all (fun j => L.any (fun b => Y j &&& b.1 == b.2.1))

lemma vah {d : Nat} {A : List Nat} {L : List ve9}
    (checked : vdh d vgFullK A L = true)
    (pairs : ∀ b ∈ L, V b.1 b.2.1 A b.2.2) :
    ∀ j ∈ List.range (2^d), Cut d j A := by
  simp only [vdh,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at checked
  intro j hj
  obtain ⟨b,hb,eq⟩:=checked.2 j hj
  apply vcut (m := b.1) (k := b.2.2)
  · unfold vlo
    rw [eq]
    exact checked.1 b hb
  · rw [eq]; exact pairs b hb

lemma vu {α : Type} {xs : List α} {p : α → Bool} {n d : Nat}
    (h : ((xs.drop d).take n).all p = true)
    (suffix : (xs.drop (d+n)).all p = true) :
    (xs.drop d).all p = true := by
  rw [← List.take_append_drop n (xs.drop d),List.all_append,h,List.drop_drop,suffix]
  rfl

abbrev vbw (M T K : Nat) (A : List Nat) (L : List (Nat × Nat)) :=
  let q := 2^(vaw M T (List.range NM)).length-1
  let guard := vj L.length
  let init := v0 K L
  (((vbu M T L A).sublists.filter (vbe q guard init K)).map
    (fun ws => (⟨0,Nat.sub init (sumC ws),ws⟩ : St)))

abbrev vbx (M bits guard K : Nat) (xs : List St) : List St :=
  xs.flatMap (vgx M bits guard (K-1))

abbrev vgFreeDone (M T bits guard K : Nat) (s : St) : Bool :=
  !vgj M T (M^^^T) bits guard K s.ls s.pz s.ws

theorem veb (f:Nat → List W → Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vc6 target s.ws) = true)
    (h2 : (L.flatMap (vgx cell m60 guard (k + 2))).all
      (fun (s : St) => !vev f cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vev f cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (vhf cell target m60 guard (k + 2) (vev f cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !vhf cell target m60 guard (k+2) (vev f cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
  rw [vgz]
  have hng : vc6 target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (vgx cell m60 guard (k + 2) s).any (fun c => vev f cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (vgx cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
abbrev vae (f : Nat → List W → Bool) (M T bits guard K : Nat) (s : St) :=
  !vev f M T (M^^^T) bits guard K s.ls s.pz s.ws
def vfy (f : vfz → Nat) (entries : List vfz) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ rest => Nat.lor (f x) (Nat.shiftLeft rest 31)) entries

def vgGrade31 (rep mask p q r s t hi w : Nat) : Nat :=
  stT (Nat.land mask (Nat.mul w rep)) fun v =>
  stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat =>
  stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
              (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun good =>
    Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 30))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat good)))) 25)

def vgPacked31 (rep mask p q r s t lb k : Nat) (ws : List W) : Nat :=
  Nat.land (Nat.shiftLeft rep 10)
    (Nat.sub (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
      (sumgrade (vgGrade31 rep mask p q r s t (Nat.shiftLeft rep 30)) ws))

def vb0 (tree : vbt) : Nat → List W → Nat :=
  let a := vlk tree
  let col := fun i => vfy (fun b => b.2.2.getD i 0) a
  stT (vfy (fun _ => 1) a) fun rep =>
  stT (vfy Prod.fst a) fun mask =>
  stT (col 0) fun p => stT (col 1) fun q => stT (col 2) fun r =>
  stT (col 3) fun s => stT (col 4) fun t =>
  stT (vfy (fun e => e.2.1) a) (vgPacked31 rep mask p q r s t)

def vgEarlyLoop (top rep mask p q r s t hi : Nat) : List W → Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat)
    (fun hits score => Nat.land (Nat.shiftRight hits (top - 10)) score)
    (fun w _ next hits score =>
      stT (Nat.land mask (Nat.mul w.tt rep)) fun v =>
      stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat =>
      stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun good =>
      stT (Nat.land hits (Nat.lor (Nat.lor flat good) (Nat.sub hi (Nat.xor v t)))) fun live =>
        Bool.rec (motive := fun _ => Nat)
          (next live (Nat.add score (Nat.shiftRight (Nat.land hi flat) top))) 0
          (Nat.beq live 0))

def va7 (top rep mask p q r s t lb kj : Nat) (ws : List W) : Nat :=
  stT (Nat.shiftLeft rep top) fun hi =>
    vgEarlyLoop top rep mask p q r s t hi ws hi (Nat.add lb (Nat.mul rep (Nat.sub 1024 kj)))

abbrev vac := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def vbl {α : Type} (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α)
    (d : vac) : α :=
  match d with
  | (a,b,c,e,g,h,i,j) => f a b c e g h i j

def vhq (pitch i : Nat) (d : vac) : vfz :=
  vbl (fun _ m a b c e g k =>
    let read := fun x => (Nat.shiftRight x (pitch*i)) &&& (Nat.shiftLeft 1 pitch - 1)
    (read m, read k, [read a, read b, read c, read e, read g].filter (· != 0))) d

def vcu (pitch : Nat) (d : vac) : Nat → Nat → Nat → vbt
  | 0, l, _ => .leaf (vhq pitch l d)
  | k+1, l, r =>
    if r ≤ l+1 then .leaf (vhq pitch l d)
    else
      let mid := (l+r)/2
      .branch (pitch*mid) (vcu pitch d k l mid) (vcu pitch d k mid r)

abbrev vbp (pitch count height : Nat) (d : vac) :=
  vcu pitch d height 0 count

lemma vgStock {m t k : Nat} {a b : List Nat}
    (sub : avMA m a ⊆ avMA m b) (h : V m t b k) : V m t a k := by
  intro trace
  exact h (vcm trace sub)
lemma vc (code : Nat) {m t m' t' k : Nat} {a b : List Nat}
    (h : V m' t' b k) (p : vt code m m' t t' a b = true) : V m t a k :=
  vtr code p h
lemma vi {m t k : Nat} {a b : List Nat}
    (h : decide (avMA m a ⊆ avMA m b) = true) (p : V m t b k) : V m t a k :=
  vgStock (of_decide_eq_true h) p
lemma vgU0 : V 520222656 385946560 [1984,126976,16781376,33562752,67125504,vfj] 8 := va (Q:=385946560) (M:=520222656) (A:=[1984,126976,16781376,33562752,67125504,vfj]) (K:=8) (target:=385946560) (ngoal:=134276096) (m60:=vjb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU1 : V 494143296 vg2 [1856,vbc,17039424,68157696,vgk] 7 := va (Q:=vg2) (M:=494143296) (A:=[1856,vbc,17039424,68157696,vgk]) (K:=7) (target:=vg2) (ngoal:=137626624) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU2 : V 453097152 318837440 [1728,110592,16781376,33562752,vfj] 7 := va (Q:=318837440) (M:=453097152) (A:=[1728,110592,16781376,33562752,vfj]) (K:=7) (target:=318837440) (ngoal:=134259712) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU3 : V 486659904 352392000 [1856,118784,16781376,67125504,vfj] 7 := vc 7670658651 vgU2 rfl
lemma vgU5 : V 4095 3930 vgA6 7 := va (Q:=3930) (M:=4095) (A:=vgA6) (K:=7) (target:=3930) (ngoal:=165) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU6 : V vfa vgl [1344,86016,vci,va0,vdp] 7 := vc 0xf0570950cd1111531851d920225b2882dd vgU5 rfl
lemma vgU7 : V 477218560 339804928 [1792,114688,7340032,vdp,vc1] 7 := va (Q:=339804928) (M:=477218560) (A:=[1792,114688,7340032,vdp,vc1]) (K:=7) (target:=339804928) (ngoal:=137413632) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU8 : V vd0 veg [1856,118784,vbc,va0,vdp,vc1] 9 := va (Q:=veg) (M:=vd0) (A:=[1856,118784,vbc,va0,vdp,vc1]) (K:=9) (target:=veg) (ngoal:=137675776) (m60:=vce) (guard:=133152) (binit:=137313) (lanes:=[(vfa,8),(477218560,8),(486659904,8)]) (by decide +kernel) (bc (vi rfl vgU6) (bc (vi rfl vgU7) (bc (vi rfl vgU3) vb))) (by decide +kernel)
lemma vj1 : V 323826880 323555520 [1216,77824,4980736,va0,vfk] 7 := va (Q:=323555520) (M:=323826880) (A:=[1216,77824,4980736,va0,vfk]) (K:=7) (target:=323555520) (ngoal:=271360) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU12 : V 392000960 390664640 [1472,94208,6029312,va0,vfk,vdp] 9 := va (Q:=390664640) (M:=392000960) (A:=[1472,94208,6029312,va0,vfk,vdp]) (K:=9) (target:=390664640) (ngoal:=1336320) (m60:=vht) (guard:=133152) (binit:=137313) (lanes:=[(323826880,8),(vfa,8),(374957440,8)]) (by decide +kernel) (bc (vi rfl vj1) (bc (vi rfl vgU6) (bc (vc 0xf0570950cd1111531991c520225b2882dd0d434600328928729a vgU5 rfl) vb))) (by decide +kernel)
lemma vie : V 425985600 289407552 [1600,6553600,17039424,vgk] 6 := va (Q:=289407552) (M:=425985600) (A:=[1600,6553600,17039424,vgk]) (K:=6) (target:=289407552) (ngoal:=136578048) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU16 : V vgc vgd [1728,110592,vcj,va0,vfk,vc1] 9 := va (Q:=vgd) (M:=vgc) (A:=[1728,110592,vcj,va0,vfk,vc1]) (K:=9) (target:=vgd) (ngoal:=136619008) (m60:=vc2) (guard:=545392672) (binit:=579217505) (lanes:=[(323826880,8),(453097152,8),(425985600,7),(460064448,8),(436315776,7)]) (by decide +kernel) (bc (vi rfl vj1) (bc (vi rfl vgU2) (bc (vi rfl vie) (bc (vc 0x1883143533d641761a vgU2 rfl) (bc (vc 110396687624795674 vie rfl) vb))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU17 : V 528349120 390665152 [1984,126976,vd1,va0,vfk,vdp,vc1] 11 := va (Q:=390665152) (M:=528349120) (A:=[1984,126976,vd1,va0,vfk,vdp,vc1]) (K:=11) (target:=390665152) (ngoal:=137683968) (m60:=0xffffffffffffffffffffffff) (guard:=vhu) (binit:=147439274047714) (lanes:=[(520222656,9),(494143296,8),(486659904,8),(511182720,8),(vd0,10),(511305600,10),(392000960,10),(vgc,10)]) (by decide +kernel) (bc (vi rfl vgU0) (bc (vi rfl vgU1) (bc (vi rfl vgU3) (bc (vc 0x1891c73143553d641761b659 vgU2 rfl) (bc (vi rfl vgU8) (bc (vc 0x1883143533953d641761a vgU8 rfl) (bc (vi rfl vgU12) (bc (vi rfl vgU16) vb)))))))) (by decide +kernel)
lemma vif : V 5506389 4194625 [21,1344,262209,1048836] 7 := va (Q:=4194625) (M:=5506389) (A:=[21,1344,262209,1048836]) (K:=7) (target:=4194625) (ngoal:=1311764) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU20 : V 7720989 4263945 [29,118784,266241,vd2,2129928] 7 := va (Q:=4263945) (M:=7720989) (A:=[29,118784,266241,vd2,2129928]) (K:=7) (target:=4263945) (ngoal:=3457044) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU21 : V 7722816 4264768 [1856,118784,266304,1065216,2130432] 7 := va (Q:=4264768) (M:=7722816) (A:=[1856,118784,266304,1065216,2130432]) (K:=7) (target:=4264768) (ngoal:=3458048) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vi1 : V 5592384 4264256 [1344,86016,266304,1065216] 6 := va (Q:=4264256) (M:=5592384) (A:=[1344,86016,266304,1065216]) (K:=6) (target:=4264256) (ngoal:=1328128) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vlt : V 7722845 4264777 [29,1856,118784,266305,1065220,2130440] 10 := va (Q:=4264777) (M:=7722845) (A:=[29,1856,118784,266305,1065220,2130440]) (K:=10) (target:=4264777) (ngoal:=3458068) (m60:=vdi) (guard:=vfb) (binit:=38177220770) (lanes:=[(5506389,8),(7720989,8),(7722816,8),(7341852,8),(6656025,7),(6657600,7)]) (by decide +kernel) (bc (vi rfl vif) (bc (vi rfl vgU20) (bc (vi rfl vgU21) (bc (vc 68723862 vif rfl) (bc (vc 1984141935052054 vi1 rfl) (bc (vc 8761443606 vi1 rfl) vb)))))) (by decide +kernel)
lemma vfr : V 5592384 4264256 [86016,vci,266304,1065216] 7 := va (Q:=4264256) (M:=5592384) (A:=[86016,vci,266304,1065216]) (K:=7) (target:=4264256) (ngoal:=1328128) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vlu : V 6657600 4264512 [102400,266304,2130432,6553600] 7 := vc 8761443606 vfr rfl
set_option maxRecDepth 10000 in
lemma vgU31 : V vfa vgl [86016,vci,352321536,va0,vdp] 8 := va (Q:=vgl) (M:=vfa) (A:=[86016,vci,352321536,va0,vdp]) (K:=8) (target:=vgl) (ngoal:=1328128) (m60:=vdb) (guard:=32) (binit:=32) (lanes:=[(5592384,8)]) (by decide +kernel) (bc (vi rfl vfr) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU33 : V 7722816 4264768 [118784,vbc,266304,1065216,2130432] 8 := va (Q:=4264768) (M:=7722816) (A:=[118784,vbc,266304,1065216,2130432]) (K:=8) (target:=4264768) (ngoal:=3458048) (m60:=vcr) (guard:=32) (binit:=32) (lanes:=[(5592384,8)]) (by decide +kernel) (bc (vi rfl vfr) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU35 : V 426088000 289477184 [102400,6553600,419430400,va0,vc1] 8 := va (Q:=289477184) (M:=426088000) (A:=[102400,6553600,419430400,va0,vc1]) (K:=8) (target:=289477184) (ngoal:=136610816) (m60:=vax) (guard:=32) (binit:=32) (lanes:=[(6657600,8)]) (by decide +kernel) (bc (vi rfl vlu) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU37 : V vd0 veg [118784,vbc,vby,va0,vdp,vc1] 10 := va (Q:=veg) (M:=vd0) (A:=[118784,vbc,vby,va0,vdp,vc1]) (K:=10) (target:=veg) (ngoal:=137675776) (m60:=vce) (guard:=545392672) (binit:=562436258) (lanes:=[(5592384,8),(6657600,8),(486659904,9),(477218560,9),(494143296,9)]) (by decide +kernel) (bc (vi rfl vfr) (bc (vi rfl vlu) (bc (vc 0x19d21125731b3d549c vgU31 rfl) (bc (vc 0x19d21125731b3d549c vgU33 rfl) (bc (vc 0x19121d25731b3d518949049c60d vgU35 rfl) vb))))) (by decide +kernel)
lemma vll : V 120669 70473 [1856,118784,4161,16644,33288] 7 := va (Q:=70473) (M:=120669) (A:=[1856,118784,4161,16644,33288]) (K:=7) (target:=70473) (ngoal:=50196) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vlv : V 5592405 4264257 [1344,86016,vci,266305,1065220] 7 := va (Q:=4264257) (M:=5592405) (A:=[1344,86016,vci,266305,1065220]) (K:=7) (target:=4264257) (ngoal:=1328148) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vi2 : V 116508 66312 [1792,114688,16644,33288] 6 := va (Q:=66312) (M:=116508) (A:=[1792,114688,16644,33288]) (K:=6) (target:=66312) (ngoal:=50196) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vlw : V 6656025 4263945 [102400,266241,2129928,6553600] 7 := vc 1984141935052054 vfr rfl
set_option maxRecDepth 10000 in
lemma vgU45 : V 7720989 4263945 [118784,vbc,266241,vd2,2129928] 8 := va (Q:=4263945) (M:=7720989) (A:=[118784,vbc,266241,vd2,2129928]) (K:=8) (target:=4263945) (ngoal:=3457044) (m60:=vax) (guard:=32) (binit:=32) (lanes:=[(6656025,8)]) (by decide +kernel) (bc (vi rfl vlw) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU46 : V 7722845 4264777 [1856,118784,vbc,266305,1065220,2130440] 10 := va (Q:=4264777) (M:=7722845) (A:=[1856,118784,vbc,266305,1065220,2130440]) (K:=10) (target:=4264777) (ngoal:=3458068) (m60:=vdi) (guard:=2233928386592) (binit:=2305919957154) (lanes:=[(120669,8),(5592405,8),(116508,7),(6656025,8),(5506389,7),(7341852,7),(7720989,9)]) (by decide +kernel) (bc (vi rfl vll) (bc (vi rfl vlv) (bc (vi rfl vi2) (bc (vi rfl vlw) (bc (vc 1152990769394711 vi2 rfl) (bc (vc 15388730391 vi2 rfl) (bc (vi rfl vgU45) vb))))))) (by decide +kernel)
lemma vlx : V 32767 3883 vgA7 8 := va (Q:=3883) (M:=32767) (A:=vgA7) (K:=8) (target:=3883) (ngoal:=28884) (m60:=veh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU50 : V 32767 2859 vgA7 8 := va (Q:=2859) (M:=32767) (A:=vgA7) (K:=8) (target:=2859) (ngoal:=29908) (m60:=veh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU52 : V 32767 2851 vgA7 8 := va (Q:=2851) (M:=32767) (A:=vgA7) (K:=8) (target:=2851) (ngoal:=29916) (m60:=vex) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU54 : V 65535 2199 [15,240,3840,4369,8738,17476] 8 := va (Q:=2199) (M:=65535) (A:=[15,240,3840,4369,8738,17476]) (K:=8) (target:=2199) (ngoal:=63336) (m60:=vc2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU56 : V v3 47255 [15,240,3840,61440,69905,139810,279620] 10 := va (Q:=47255) (M:=v3) (A:=[15,240,3840,61440,69905,139810,279620]) (K:=10) (target:=47255) (ngoal:=1001320) (m60:=0x7ffffffffffffffffffffffff) (guard:=vd3) (binit:=8788065) (lanes:=[(768955,9),(908765,9),(978670,9),(987135,9)]) (by decide +kernel) (bc (vc 0x990c31041451901c62072482962c930a34b39c40d44e4ae4cf51b46b59d43152d4d1593455 vlx rfl) (bc (vc 0x570820c31041711851c62072552882c930a35b38b3cc40d46d48e4cf41c56b3dd6104ae613 vgU50 rfl) (bc (vc 0x150410820c312d1441851c62132472882c931934a38b3cc42b44d3ce4cf4dc57159d4506ae4d14d6 vgU52 rfl) (bc (vc 0x31935b39c3dd40d44e48f4d042b46d4ae4f1 vgU54 rfl) vb)))) (by decide +kernel)
lemma vly : V 4095 995 [7,56,448,585,1170] 7 := va (Q:=995) (M:=4095) (A:=[7,56,448,585,1170]) (K:=7) (target:=995) (ngoal:=3100) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vj2 : V 4095 299 [7,56,448,585,1170] 7 := va (Q:=299) (M:=4095) (A:=[7,56,448,585,1170]) (K:=7) (target:=299) (ngoal:=3796) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vlz : V 477216796 339804168 [114688,7340032,vei,vc3,va1] 7 := va (Q:=339804168) (M:=477216796) (A:=[114688,7340032,vei,vc3,va1]) (K:=7) (target:=339804168) (ngoal:=137412628) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vl0 : V 65535 7047 [15,240,3840,4369,8738,17476] 9 := va (Q:=7047) (M:=65535) (A:=[15,240,3840,4369,8738,17476]) (K:=9) (target:=7047) (ngoal:=58488) (m60:=vdi) (guard:=vd3) (binit:=8788065) (lanes:=[(48059,8),(56797,8),(61166,8),(61695,8)]) (by decide +kernel) (bc (vc 0xab0c31041451961c620724829c2c930a34b3ae3cc4954973d949b3dd4ad3533f1 vly rfl) (bc (vc 0x705d0890cb11314c0151d708d25b0cf15108136d0c33c51423d60c63d91dc3eb26e1c41f13ca3c8 vlv rfl) (bc (vc 0x2b0410820c31161471481491592442852c632e34a38b3cc41d48f5115953d76ad6cd3f135b vj2 rfl) (bc (vc 0x1d0510970c50dc1501961c42192492882c131b34f35514334b14c26b32d36e17124d24e vlz rfl) vb)))) (by decide +kernel)
lemma vg9 : V 511 161 [7,56,73,146] 7 := va (Q:=161) (M:=511) (A:=[7,56,73,146]) (K:=7) (target:=161) (ngoal:=350) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vl1 : V 511 165 [7,56,73,146] 6 := va (Q:=165) (M:=511) (A:=[7,56,73,146]) (K:=6) (target:=165) (ngoal:=346) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU73 : V 4095 1193 [15,240,273,546,1092] 8 := va (Q:=1193) (M:=4095) (A:=[15,240,273,546,1092]) (K:=8) (target:=1193) (ngoal:=2902) (m60:=vax) (guard:=2080) (binit:=2145) (lanes:=[(3549,7),(3822,7)]) (by decide +kernel) (bc (vc 0x4e0820c31041541851c620726c2882c92d02d12d32d62972eb2ae2f1 vl1 rfl) (bc (vc 0x1404408504608e0411821c322c2472882c92902912932962572ab26e2b12ca2cb vl1 rfl) vb)) (by decide +kernel)
lemma vch : V 511 371 [7,56,73,146] 7 := va (Q:=371) (M:=511) (A:=[7,56,73,146]) (K:=7) (target:=371) (ngoal:=140) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU80 : V 255 229 [3,12,48,85] 5 := va (Q:=229) (M:=255) (A:=[3,12,48,85]) (K:=5) (target:=229) (ngoal:=26) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU82 : V 255 225 [7,56,73,18] 5 := va (Q:=225) (M:=255) (A:=[7,56,73,18]) (K:=5) (target:=225) (ngoal:=30) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjx : V 2047 1817 [7,56,448,585,146] 8 := va (Q:=1817) (M:=2047) (A:=[7,56,448,585,146]) (K:=8) (target:=1817) (ngoal:=230) (m60:=1073741823) (guard:=2080) (binit:=2210) (lanes:=[(1901,6),(1991,6)]) (by decide +kernel) (bc (vc 0x710820c31091441851cf18624728836c40e40a vgU80 rfl) (bc (vc 0xf110914b1841c51c624736c38e40f40a vgU82 rfl) vb)) (by decide +kernel)
lemma vjy : V 4095 1956 vgAc 8 := va (Q:=1956) (M:=4095) (A:=vgAc) (K:=8) (target:=1956) (ngoal:=2139) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vl2 : V 503439390 369164298 [30,122880,33562626,67125252,vfl] 8 := vc 0xf0460820c810409119010e21b25d29a2dc vjy rfl
lemma vlm : V vej vfm [27,110592,vcj,var,vdj,va1] 8 := va (Q:=vfm) (M:=vej) (A:=[27,110592,vcj,var,vdj,va1]) (K:=8) (target:=vfm) (ngoal:=136618000) (m60:=vc2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vl3 : V vey vgm [29,vbc,vdq,vez,vcf] 8 := vc 0x604f0820c810401119010e21b25d29a2dc11309519601708160b vjy rfl
set_option maxRecDepth 10000 in
lemma vl4 : V vg3 385945611 [31,126976,16781313,33562626,67125252,vfl] 9 := va (Q:=385945611) (M:=vg3) (A:=[31,126976,16781313,33562626,67125252,vfl]) (K:=9) (target:=385945611) (ngoal:=134275092) (m60:=vex) (guard:=32) (binit:=32) (lanes:=[(503439390,9)]) (by decide +kernel) (bc (vi rfl vl2) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU93 : V vek vfn [29,118784,vbc,var,va8,va1] 9 := va (Q:=vfn) (M:=vek) (A:=[29,118784,vbc,var,va8,va1]) (K:=9) (target:=vfn) (ngoal:=137674772) (m60:=vdi) (guard:=32) (binit:=32) (lanes:=[(vey,9)]) (by decide +kernel) (bc (vi rfl vl3) vb) (by decide +kernel)
lemma vj3 : V 255651840 117968896 [61440,3932160,vb6,vcs,vd4] 6 := va (Q:=117968896) (M:=255651840) (A:=[61440,3932160,vb6,vcs,vd4]) (K:=6) (target:=117968896) (ngoal:=137682944) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU95 : V 204521484 67108872 [12,49152,3145728,va8] 5 := va (Q:=67108872) (M:=204521484) (A:=[12,49152,3145728,va8]) (K:=5) (target:=67108872) (ngoal:=137412612) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vl5 : V 289739840 289476672 [69632,4456448,285212672,va0] 5 := va (Q:=289476672) (M:=289739840) (A:=[69632,4456448,285212672,va0]) (K:=5) (target:=289476672) (ngoal:=263168) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vln : V 87381 69953 [21,86016,4161,16644] 5 := va (Q:=69953) (M:=87381) (A:=[21,86016,4161,16644]) (K:=5) (target:=69953) (ngoal:=17428) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vji : V 5591061 4263937 [86016,vci,266241,vd2] 5 := va (Q:=4263937) (M:=5591061) (A:=[86016,vci,266241,vd2]) (K:=5) (target:=4263937) (ngoal:=1327124) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
def vhv : vbt := (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (53260288,4,[45056,vdr,vb6,vcs])) (.leaf (121434112,6,[61440,3932160,vcs,vd4,85217280]))) (.branch 93 (.leaf (121434112,6,[61440,3932160,vb6,vd4,102260736])) (.leaf (vfc,4,[12288,786432,vb6])))) (.branch 186 (.branch 155 (.leaf (vfc,4,[12288,786432,vcs])) (.leaf (53260288,4,[45056,vdr,19664896,vcs]))) (.branch 217 (.leaf (vfc,4,[12288,786432,17567744,vcs])) (.branch 248 (.leaf (53260288,4,[45056,vdr,vb6,34123776])) (.leaf (vfc,4,[12288,786432,vb6,34091008])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (53260288,4,[vdr,vb6,17084416,vcs])) (.leaf (85217285,5,[5,20480,1310725,va8]))) (.branch 372 (.leaf (85196805,3,[5,1310725,vez])) (.leaf (53260288,4,[45056,vb6,vcs,36446208])))) (.branch 465 (.branch 434 (.leaf (53260288,5,[vdr,2928640,vb6,vcs])) (.leaf (53260288,5,[45056,2928640,vb6,vcs]))) (.branch 496 (.leaf (36216842,4,[2621440,2621450,2662410,vdj])) (.branch 527 (.leaf (19173385,4,[36864,36873,2396169,var])) (.leaf (100687878,3,[6,24582,67125252])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK104 : vbf vfo 117968907 vhv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vjj : V vfo 117968907 [15,61440,3932160,var,vdj,va8] 9 := vk (Q:=117968907) (M:=vfo) (A:=[15,61440,3932160,var,vdj,va8]) (K:=9) (target:=117968907) (ngoal:=137682948) (m60:=vdi) (guard:=2233928386592) (binit:=2443359172834) (lanes:=[(255651840,7),(204521484,6),(251658255,6),(218157069,6),(221511693,6),(234938382,6),(238551054,6)]) (vaa (vb0 vhv) vgTreeOK104) (by decide +kernel) (bc (vi rfl vj3) (bc (vi rfl vgU95) (bc (vc 0xd0590930c729c40259b65d vl5 rfl) (bc (vc 0xd08f0d111019921b29c vln rfl) (bc (vc 0xd0930c111c39641908f59b vji rfl) (bc (vc 0x404d09311c34f3553c341a59b vji rfl) (bc (vc 0x1404d08f0d111619a21b29c095 vln rfl) vb))))))) (by decide +kernel)
def vhw : vbt := (.branch 403 (.branch 186 (.branch 93 (.branch 31 (.leaf (377085952,6,[122880,7864320,vcs,vd4,340869120])) (.branch 62 (.leaf (360042496,6,[118784,vbc,vb6,vd4,340869120])) (.leaf (53260288,4,[45056,vdr,vb6,vcs])))) (.branch 124 (.leaf (325955584,5,[110592,vcj,vb6,vcs,vg4])) (.branch 155 (.leaf (121434112,6,[61440,3932160,vcs,vd4,85217280])) (.leaf (98328,3,[24,65552]))))) (.branch 279 (.branch 217 (.leaf (6291480,3,[24,4194320])) (.branch 248 (.leaf (121434112,6,[61440,3932160,vb6,vd4,102260736])) (.leaf (394129408,7,[126976,vd1,vcs,85217280,340869120])))) (.branch 341 (.branch 310 (.leaf (394129408,7,[126976,vd1,vb6,102260736,340869120])) (.leaf (7864320,3,[1572864,5242880]))) (.branch 372 (.leaf (118784,3,[20480,81920])) (.leaf (352440320,4,[118784,83906560,335626240])))))) (.branch 589 (.branch 496 (.branch 434 (.leaf (vfc,4,[12288,786432,vcs])) (.branch 465 (.leaf (vfc,4,[12288,786432,vb6])) (.leaf (335659036,5,[28,114688,67125252,vfl])))) (.branch 527 (.leaf (342884380,5,[28,7340032,vez,vcf])) (.branch 558 (.leaf (53260288,5,[45056,vdr,vcs,vfc])) (.leaf (53260288,5,[45056,vdr,vb6,vfc]))))) (.branch 682 (.branch 620 (.leaf (342999068,6,[28,114688,7340032,va8,va1])) (.branch 651 (.leaf (325955584,6,[110592,vcj,vcs,vfc,vg4])) (.leaf (325955584,6,[110592,vcj,vb6,vfc,vg4])))) (.branch 744 (.branch 713 (.leaf (6291480,3,[4194320,6291456])) (.leaf (98328,3,[65552,98304]))) (.branch 775 (.leaf (374956032,5,[90112,5767168,vd4,340869120])) (.leaf (357912576,5,[86016,vci,vd4,340869120])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK105 : vbf vck vcl vhw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU105 : V vck vcl [31,126976,vd1,var,vdj,va8,va1] 11 := vk (Q:=vcl) (M:=vck) (A:=[31,126976,vd1,var,vdj,va8,va1]) (K:=11) (target:=vcl) (ngoal:=137682964) (m60:=0x7ffffffffffffffffffffffff) (guard:=vfb) (binit:=35995920546) (lanes:=[(503439390,9),(vej,9),(vey,9),(vg3,10),(vek,10),(vfo,10)]) (vaa (vb0 vhw) vgTreeOK105) (by decide +kernel) (bc (vi rfl vl2) (bc (vi rfl vlm) (bc (vi rfl vl3) (bc (vi rfl vl4) (bc (vi rfl vgU93) (bc (vi rfl vjj) vb)))))) (by decide +kernel)
lemma vgU107 : V 8253471 4788235 [31,126976,266241,532482,vd2,4259856] 8 := va (Q:=4788235) (M:=8253471) (A:=[31,126976,266241,532482,vd2,4259856]) (K:=8) (target:=4788235) (ngoal:=3465236) (m60:=veh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vj4 : V vgn vg5 [31,vfp,vdq,vfq,vez,vcf] 8 := va (Q:=vg5) (M:=vgn) (A:=[31,vfp,vdq,vfq,vez,vcf]) (K:=8) (target:=vg5) (ngoal:=137625620) (m60:=vex) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU109 : V vfo 117968907 [15,61440,251658240,var,vdj,va8] 8 := va (Q:=117968907) (M:=vfo) (A:=[15,61440,251658240,var,vdj,va8]) (K:=8) (target:=117968907) (ngoal:=137682948) (m60:=vdi) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU110 : V vej vfm [27,110592,vel,var,vdj,va1] 8 := va (Q:=vfm) (M:=vej) (A:=[27,110592,vel,var,vdj,va1]) (K:=8) (target:=vfm) (ngoal:=136618000) (m60:=vc2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU111 : V vge 373882890 [30,122880,vgo,vdj,va8,va1] 8 := va (Q:=373882890) (M:=vge) (A:=[30,122880,vgo,vdj,va8,va1]) (K:=8) (target:=373882890) (ngoal:=137420820) (m60:=vdi) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vjk : V 4095 1717 vgA8 7 := va (Q:=1717) (M:=4095) (A:=vgA8) (K:=7) (target:=1717) (ngoal:=2378) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vh5 : V vey vgm [29,vby,vdq,vez,vcf] 7 := va (Q:=vgm) (M:=vey) (A:=[29,vby,vdq,vez,vcf]) (K:=7) (target:=vgm) (ngoal:=137625620) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vin : V 32767 1661 vgA3 7 := va (Q:=1661) (M:=32767) (A:=vgA3) (K:=7) (target:=1661) (ngoal:=31106) (m60:=veh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU117 : V 7987230 4784138 [30,122880,532482,vd2,4259856] 6 := va (Q:=4784138) (M:=7987230) (A:=[30,122880,532482,vd2,4259856]) (K:=6) (target:=4784138) (ngoal:=3203092) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vfg : V vgf 83890185 [13,53248,218103808,var,va8] 6 := va (Q:=83890185) (M:=vgf) (A:=[13,53248,218103808,var,va8]) (K:=6) (target:=83890185) (ngoal:=137674756) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU119 : V 426086425 289476617 [25,102400,419430400,var,va1] 6 := va (Q:=289476617) (M:=426086425) (A:=[25,102400,419430400,var,va1]) (K:=6) (target:=289476617) (ngoal:=136609808) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vj5 : V 460062747 323485707 [27,vel,vdq,vfq,vcf] 6 := va (Q:=323485707) (M:=460062747) (A:=[27,vel,vdq,vfq,vcf]) (K:=6) (target:=323485707) (ngoal:=136577040) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vj6 : V 3993615 528395 [15,61440,266241,532482,vd2] 5 := va (Q:=528395) (M:=3993615) (A:=[15,61440,266241,532482,vd2]) (K:=5) (target:=528395) (ngoal:=3465220) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU122 : V 494260224 356585472 [118784,vby,vb6,vd4,vg4] 4 := va (Q:=356585472) (M:=494260224) (A:=[118784,vby,vb6,vd4,vg4]) (K:=4) (target:=356585472) (ngoal:=137674752) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU123 : V 511303680 373882880 [122880,vgo,vcs,vd4,vg4] 4 := va (Q:=373882880) (M:=511303680) (A:=[122880,vgo,vcs,vd4,vg4]) (K:=4) (target:=373882880) (ngoal:=137420800) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj7 : V 477102108 339738632 [28,vez,vcf,vei] 6 := vc 0x8f0d111021b25d29c0951160d7 vi2 rfl
lemma vjl : V 436314138 302055434 [26,106496,33562626,vfl] 5 := va (Q:=302055434) (M:=436314138) (A:=[26,106496,33562626,vfl]) (K:=5) (target:=302055434) (ngoal:=134258704) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vjm : V 6656025 4263945 [25,102400,266241,4259856] 5 := va (Q:=4263945) (M:=6656025) (A:=[25,102400,266241,4259856]) (K:=5) (target:=4263945) (ngoal:=2392080) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vio : V 79040 69824 [1216,77824,4160,8320] 4 := va (Q:=69824) (M:=79040) (A:=[1216,77824,4160,8320]) (K:=4) (target:=69824) (ngoal:=9216) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU134 : V 4527168 4264000 [1088,69632,4456448,266304] 4 := va (Q:=4264000) (M:=4527168) (A:=[1088,69632,4456448,266304]) (K:=4) (target:=4264000) (ngoal:=263168) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU136 : V 87360 69952 [86016,4160,16640] 4 := va (Q:=69952) (M:=87360) (A:=[86016,4160,16640]) (K:=4) (target:=69952) (ngoal:=17408) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU138 : V 83220 65792 [20,81920,16644] 4 := va (Q:=65792) (M:=83220) (A:=[20,81920,16644]) (K:=4) (target:=65792) (ngoal:=17428) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU143 : V 74880 65664 [1152,73728,8320] 3 := va (Q:=65664) (M:=74880) (A:=[1152,73728,8320]) (K:=3) (target:=65664) (ngoal:=9216) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU145 : V vek vfn [29,118784,vby,var,va8,va1] 9 := va (Q:=vfn) (M:=vek) (A:=[29,118784,vby,var,va8,va1]) (K:=9) (target:=vfn) (ngoal:=137674772) (m60:=vdi) (guard:=2080) (binit:=2209) (lanes:=[(vey,8),(477102108,7)]) (by decide +kernel) (bc (vi rfl vh5) (bc (vi rfl vj7) vb)) (by decide +kernel)
def vhk : vac := (0x1000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001,0x1cf0000110004404920123c73c001c50001c0136c06dc50001c6d36c000f1cf0003c73c001944001934534034d14000d0116406404590193c73c000d14d00d34534001d54001d3c73c00194400193c73c00194400193c73c001c50001c71400070f1cf0003c73c000b0cb0007550007401cf00000064064c00000c71400071d54001d3c73c000f1cf0003c73c03c04400113453403404590193c700000f1cf0002c32c000d14d00000060061945901900060060b0cb0002c32c000f1cf00038000039c00001c3800003800c300034000034f1cf0000c30c000049201245100044f1cf0000030c0018000018300000300440011,0xf0000100004000000120003c000000001c0006c000000001c0006c00001cf0000003c000000001900000034000000d0000006400000190003c000000000d04104000000001d0410400000000190410400000000190003c000000001c1040001010410000003c000000b00000000074000f0000000006440000040000007010400010003c00010410000000801000000110000001000190000410000000020000002c000104100000000060001900000000060000b0000002c000000f00000000038000001c08000038000300000000034000f0000000c00000000120000004410410000000c0000000018000000300000011,0x14500001100000001201204104000410000400104004410000404104000104100004104000104000100034000014000d00064000004100108208000104100124100001144001108208000104000108208000104001904104001040001041000040208200008208000208200004100074008200000004004c00000010400010410000404104000410f00004104004004000100000034001901910400000104100004104000410d0000004004000190190004004000cb0000410400010410000800000840000041000001000820000400000401cf000041040000012000410000402082000001040010000010100000100400010,0x18600000000000041001008208001040001001040040c10000c0820800020820000820800114400110410400410400010010400404100101041000090400093400000145000141041000104000102c300001040001008208001840001870000000410400010410000a08a00010400010010400000040040000000041000040410001d10410000618f0000820803c00000000410400400410011860000020820000822c000d0000000006004010410010000000010410000c30c00030c30001000001100000100000000000000001000001010410000c000000041001044000000410f000000000000000000000000000000000,0x10410001c00000001164001c00000045144000410f0001043c001900000010410010410000401144044044001938638000d00000000000001d0000003c00000194000103c00000190000002c32c001c00000071400000410f00014514000b00000041000040014500000064040000000070000001040001018618000f0000001043c01000000001043401004100103c000000410f0002c00000000000000000000104100100000000020820002c000000410400000000000000000000000000000000000000000208200000000000000000000000000f000000000000000000000000000000000000,0x3c000001c5000000000000000000006c00000000000003c00000000000003400000000000000000000000000003c00000000000000000000000000003c03c00000000000000000000000003c000000000000000000000f0000003c000000000000074000000000000000000000000000000000001d0000003c00000000000003c000000000000034000000000000000000000f00000000000000000000000000001900000000000000000000000000000f000000000000000000000000000000000000000000004104000000000000000000000000000000000000000000000000000000000000000,0x50000000c00000050000001800000060000001800000070000001800000060000001800000060000001800000050000001800000060000001c00000060000001000000070000001800000050000001800000050000001c00000070000001800000060000001800000050000001c00000050000001000000030000001800000070000001800000050000001800000030000001800000060000001000000060000001000000030000000c00000080000000c00000050000001400000070000001000000040000000c00000030000001000000070000001000000040000001000000060000000c00000030000000c0000003)
def vdz : Nat → List W → Nat := vbl (va7 29) vhk
def vc4 : vbt := vbp 30 65 7 vhk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK146 : vbf vck vcl vc4 = true := by decide +kernel
abbrev vgP146 : List (Nat × Nat) := [(8253471,9),(vgn,9),(vfo,9),(vej,9),(vge,9),(7188507,8),(vey,8),(528347136,8),(7987230,7),(vgf,7),(426086425,7),(460062747,7),(3993615,6),(494260224,5),(511303680,5),(511180830,8),(477102108,7),(255651840,7),(6922266,6),(425984025,6),(238608398,6),(798723,5),(5058560,5),(6815770,5),(7340060,5),(vfc,5),(218103821,5),(234881038,5),(98328,4),(vek,10)]
abbrev vjc := vbw vck vcl 11 [31,126976,vfp,var,vdj,va8,va1] vgP146
abbrev vd9 := vbx vck 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820 11 vjc
abbrev vew := vae (va9 vc4 vdz) vck vcl 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck146_0 : ((vd9.drop 0).take 8).all vew = true := by decide +kernel
abbrev vim := ((vd9.drop 8).take 1)
abbrev vg0 := vbx vck 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820 10 vim
abbrev vg1 := vae (va9 vc4 vdz) vck vcl 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested146_1_0 : ((vg0.drop 0).take 21).all vg1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested146_1_1 : (vg0.drop 21).all vg1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck146_1 : ((vd9.drop 8).take 1).all vew = true := veb (va9 vc4 vdz) vck vcl 137682964 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820 7 vim (by decide +kernel) (vu (xs:=vg0) (p:=vg1) (d:=0) vgNested146_1_0 vgNested146_1_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck146_2 : ((vd9.drop 9).take 7).all vew = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck146_3 : ((vd9.drop 16).take 12).all vew = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck146_4 : (vd9.drop 28).all vew = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved146 : vjc.all (vae (va9 vc4 vdz) vck vcl 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820 11) = true := veb (va9 vc4 vdz) vck vcl 137682964 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820 8 vjc (by decide +kernel) (vu (xs:=vd9) (p:=vew) (d:=0) vgCheck146_0 (vu (xs:=vd9) (p:=vew) (d:=8) vgCheck146_1 (vu (xs:=vd9) (p:=vew) (d:=9) vgCheck146_2 (vu (xs:=vd9) (p:=vew) (d:=16) vgCheck146_3 vgCheck146_4))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vj8 : V vck vcl [31,126976,vfp,var,vdj,va8,va1] 11 := vk (Q:=vcl) (M:=vck) (A:=[31,126976,vfp,var,vdj,va8,va1]) (K:=11) (target:=vcl) (ngoal:=137682964) (m60:=0x7ffffffffffffffffffffffff) (guard:=0x820820820820820820820820820820820820820820820) (binit:=0x8679a69a69a69a59659248e69a59249248e38e28a28a2) (lanes:=[(8253471,9),(vgn,9),(vfo,9),(vej,9),(vge,9),(7188507,8),(vey,8),(528347136,8),(7987230,7),(vgf,7),(426086425,7),(460062747,7),(3993615,6),(494260224,5),(511303680,5),(511180830,8),(477102108,7),(255651840,7),(6922266,6),(425984025,6),(238608398,6),(798723,5),(5058560,5),(6815770,5),(7340060,5),(vfc,5),(218103821,5),(234881038,5),(98328,4),(vek,10)]) (vaa vdz vgTreeOK146) (by decide +kernel) (bc (vi rfl vgU107) (bc (vi rfl vj4) (bc (vi rfl vgU109) (bc (vi rfl vgU110) (bc (vi rfl vgU111) (bc (vc 0x50480910c60070ce00d0502132572942d6 vjk rfl) (bc (vi rfl vh5) (bc (vc 0x1905309c0dd11715119b1d521625a2942d030334c389 vin rfl) (bc (vi rfl vgU117) (bc (vi rfl vfg) (bc (vi rfl vgU119) (bc (vi rfl vj5) (bc (vi rfl vj6) (bc (vi rfl vgU122) (bc (vi rfl vgU123) (bc (vc 0x1404d08f0d111019a21b25d29c0951160d7 vll rfl) (bc (vi rfl vj7) (bc (vc 30015943148341908636 vfg rfl) (bc (vc 20842923421 vjl rfl) (bc (vc 13308380189 vjm rfl) (bc (vc 30015943148341908636 vj6 rfl) (bc (vc 1975623789130772 vio rfl) (bc (vc 0x19428e30729340d417 vgU134 rfl) (bc (vc 88833802754618126998 vgU136 rfl) (bc (vc 56595104404689943 vgU138 rfl) (bc (vc 115155849565996052 vio rfl) (bc (vc 15027963375816389276 vio rfl) (bc (vc 88814939670671372956 vio rfl) (bc (vc 14366902338192 vgU143 rfl) (bc (vi rfl vgU145) vb)))))))))))))))))))))))))))))) vgSolved146
lemma vh6 : V 187478720 50860736 [45056,vdr,184549376,va0,vfk] 7 := va (Q:=50860736) (M:=187478720) (A:=[45056,vdr,184549376,va0,vfk]) (K:=7) (target:=50860736) (ngoal:=136617984) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vj9 : V 453097152 318837440 [110592,vel,16781376,33562752,vfd] 7 := va (Q:=318837440) (M:=453097152) (A:=[110592,vel,16781376,33562752,vfd]) (K:=7) (target:=318837440) (ngoal:=134259712) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU151 : V 494143296 vg2 [1856,vby,17039424,68157696,vgk] 7 := va (Q:=vg2) (M:=494143296) (A:=[1856,vby,17039424,68157696,vgk]) (K:=7) (target:=vg2) (ngoal:=137626624) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vka : V 6657600 4264512 [102400,266304,4260864,6553600] 6 := vc 0x19120a217390393516 vi1 rfl
set_option maxRecDepth 10000 in
lemma vkb : V 6923904 4784768 [106496,532608,4260864,6815744] 6 := vc 0x18a1d120819731434f3d5496 vi1 rfl
set_option maxRecDepth 10000 in
lemma vgs : V 7190208 4788928 [110592,vcj,266304,532608,4260864] 8 := va (Q:=4788928) (M:=7190208) (A:=[110592,vcj,266304,532608,4260864]) (K:=8) (target:=4788928) (ngoal:=2401280) (m60:=vax) (guard:=2080) (binit:=2145) (lanes:=[(6657600,7),(6923904,7)]) (by decide +kernel) (bc (vi rfl vka) (bc (vi rfl vkb) vb)) (by decide +kernel)
def vhx : vbt := (.branch 310 (.branch 155 (.branch 62 (.branch 31 (.leaf (74880,3,[66560,73728])) (.leaf (4457536,3,[4195328,4456448]))) (.branch 93 (.leaf (302064768,4,[73728,vfd,301989888])) (.branch 124 (.leaf (4457536,3,[262208,4456448])) (.leaf (289670208,4,[4456448,vg6,285212672]))))) (.branch 217 (.branch 186 (.leaf (74880,3,[8320,73728])) (.leaf (289670208,4,[4456448,17039424,285212672]))) (.branch 248 (.leaf (302064768,4,[73728,33562752,301989888])) (.branch 279 (.leaf (107648,3,[66560,106496])) (.leaf (6554688,3,[4195328,6553600])))))) (.branch 465 (.branch 372 (.branch 341 (.leaf (4793472,4,[73728,4260864,4718592])) (.leaf (4527168,4,[69632,4260864,4456448]))) (.branch 403 (.leaf (798912,4,[12288,266304,786432])) (.branch 434 (.leaf (798912,4,[12288,532608,786432])) (.leaf (4457536,3,[1088,4195328]))))) (.branch 527 (.branch 496 (.leaf (74880,3,[1152,66560])) (.leaf (798720,3,[12288,266240]))) (.branch 558 (.leaf (798720,3,[532480,786432])) (.branch 589 (.leaf (798912,4,[532608,786432,798720])) (.leaf (798912,4,[12288,266304,798720])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK159 : vbf vgc vgd vhx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vkc : V vgc vgd [110592,vcj,vel,va0,vfk,vdc] 10 := vk (Q:=vgd) (M:=vgc) (A:=[110592,vcj,vel,va0,vfk,vdc]) (K:=10) (target:=vgd) (ngoal:=136619008) (m60:=vc2) (guard:=vj0) (binit:=9445049218246818) (lanes:=[(187478720,8),(453097152,8),(443131520,8),(460064448,8),(6657600,7),(6923904,7),(425985600,7),(436315776,7),(7190208,9)]) (vaa (vb0 vhx) vgTreeOK159) (by decide +kernel) (bc (vi rfl vh6) (bc (vi rfl vj9) (bc (vc 0x1911dd20825735c3d618a4904d950e65b vgU151 rfl) (bc (vc 0x1883143533d641761a vj9 rfl) (bc (vi rfl vka) (bc (vi rfl vkb) (bc (vc 0x19120a21731939c19d48f516 vi1 rfl) (bc (vc 0x19d1d120825731a34f3d549c vi1 rfl) (bc (vi rfl vgs) vb))))))))) (by decide +kernel)
lemma vgU162 : V 65535 2965 vgA0 8 := va (Q:=2965) (M:=65535) (A:=vgA0) (K:=8) (target:=2965) (ngoal:=62570) (m60:=vce) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU164 : V 32767 2859 vgA3 7 := va (Q:=2859) (M:=32767) (A:=vgA3) (K:=7) (target:=2859) (ngoal:=29908) (m60:=veh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU166 : V 32767 2850 vgA3 7 := va (Q:=2850) (M:=32767) (A:=vgA3) (K:=7) (target:=2850) (ngoal:=29917) (m60:=vjb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU168 : V 65535 2197 vgA0 7 := va (Q:=2197) (M:=65535) (A:=vgA0) (K:=7) (target:=2197) (ngoal:=63338) (m60:=vht) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU170 : V 65535 2949 vgA0 7 := va (Q:=2949) (M:=65535) (A:=vgA0) (K:=7) (target:=2949) (ngoal:=62586) (m60:=vc2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vip : V 7720989 4263945 [29,118784,266241,2129928,4259856] 6 := va (Q:=4263945) (M:=7720989) (A:=[29,118784,266241,2129928,4259856]) (K:=6) (target:=4263945) (ngoal:=3457044) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
def vhl : vac := (0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,0x6061aaa80bba1a370073ff800dc1dcbba1a50ddd286ee8dc1dc6e00e370770680683b838e176070bb0038039bb838001980e00e060060dc1dc0c00c6e0ee286ee9bb83818018000cc206061bb838a1bba5dd0d0060603b838ddc1c37070,0x4040282800001a000070078000001c0001a0000d0000680001c0e000000070080080003800160000b00080080003800110020020400400001c040040000e00006800038000180000c000060000380001a0000d000060000380001c00070,0x60002a8001a000040040780001c00001a00000d0000680001c00e00e07000040040038000160010b10010010038000018008008060000001c00c000000ee0006e803800100100008800606003838001a00d0000040400b8081c00007000,0x12220022202070000aa800440441a00000d000808881c000220021101106800008808202204088003800038000000000e0000000001c000000000e0000068003803800000000002040403800021a2211d010000002202045c0411010,0x23a02110012cc800880882221a1011d086888440444400422072000000220208110000000000000888080000000000000000440440000022022080888888080000000000000000888088111048808000000380009101022020,0x9101022002355000881c89101040888204440881c80000000000000000380000000000000000001220200000000000000000cc0cc0000048088204441220200000000000000001220200000000000000000000000000000000,0x180000c0000c00004000020000180000c00006000030000180000a000060000200001800006000030000200001800006000040000180001800006000070000380001c00006000030000200001c0000c00006000018000180000c00003)
def vft : Nat → List W → Nat := vbl (va7 20) vhl
def ve0 : vbt := vbp 21 36 6 vhl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK176 : vbf v3 47253 ve0 = true := by decide +kernel
abbrev vgP176 : List (Nat × Nat) := [(1044735,9),(908765,8),(978670,8),(987135,8),(1048335,8),(749687,7),(855517,7),(908557,7)]
abbrev vjd := vbw v3 47253 10 vgAf vgP176
abbrev vi9 := vbx v3 0xffffffffffffffffffffffff vhu 10 vjd
abbrev vja := vae (va9 ve0 vft) v3 47253 0xffffffffffffffffffffffff vhu 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck176_0 : ((vi9.drop 0).take 28).all vja = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck176_1 : (vi9.drop 28).all vja = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved176 : vjd.all (vae (va9 ve0 vft) v3 47253 0xffffffffffffffffffffffff vhu 10) = true := veb (va9 ve0 vft) v3 47253 1001322 0xffffffffffffffffffffffff vhu 7 vjd (by decide +kernel) (vu (xs:=vi9) (p:=vja) (d:=0) vgCheck176_0 vgCheck176_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU176 : V v3 47253 vgAf 10 := vk (Q:=47253) (M:=v3) (A:=vgAf) (K:=10) (target:=47253) (ngoal:=1001322) (m60:=0xffffffffffffffffffffffff) (guard:=vhu) (binit:=156374970017953) (lanes:=[(1044735,9),(908765,8),(978670,8),(987135,8),(1048335,8),(749687,7),(855517,7),(908557,7)]) (vaa vft vgTreeOK176) (by decide +kernel) (bc (vc 0x2132552962d730934a38b3cc40d44e40f4d045b41c4dd62b46d42f4f1611 vgU162 rfl) (bc (vc 0x500820c31041711851c62072552882c930a35b38b40d46d48e4cf41955c59d42b4af551593 vgU164 rfl) (bc (vc 0x100410820c312d1441851c62132472882c931934a38b38c42b44d38e4cf51b55c59d47152f5515954d2 vgU166 rfl) (bc (vc 0x31935b39c3dd40d44e48f4d042b46d4af4f1 vgU168 rfl) (bc (vc 0x12b16f1b11d12052462872c830934a38b3cc3cd44e48f4d051b55c59d61352d5555964d74d24d9 vgU170 rfl) (bc (vc 0x4304404810d14f19005120c24228a20611935b21c2934552974d646d4ef2b170ba9d4eb vfg rfl) (bc (vc 0x1106f0970c50cd14a1931c12101482962c42d934738646b3434d54cc3714ed68e6c271b45c4d24dd vip rfl) (bc (vc 0x1106f0970c50c714a0c61c91d00c82962c43593932c12cf46b2c34d54cc4f136d68e6c271b45c712 vip rfl) vb)))))))) vgSolved176
lemma vgU178 : V 32767 2842 vgA3 8 := va (Q:=2842) (M:=32767) (A:=vgA3) (K:=8) (target:=2842) (ngoal:=29925) (m60:=vex) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU180 : V 65535 6261 vgA0 8 := va (Q:=6261) (M:=65535) (A:=vgA0) (K:=8) (target:=6261) (ngoal:=59274) (m60:=vce) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU182 : V 65535 7029 vgA0 8 := va (Q:=7029) (M:=65535) (A:=vgA0) (K:=8) (target:=7029) (ngoal:=58506) (m60:=vce) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU184 : V 65535 7045 vgA0 8 := va (Q:=7045) (M:=65535) (A:=vgA0) (K:=8) (target:=7045) (ngoal:=58490) (m60:=vce) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vkd : V vek vfn [29,118784,vby,var,vc3,va1] 8 := va (Q:=vfn) (M:=vek) (A:=[29,118784,vby,var,vc3,va1]) (K:=8) (target:=vfn) (ngoal:=137674772) (m60:=vdi) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU188 : V 32767 6939 vgA3 7 := va (Q:=6939) (M:=32767) (A:=vgA3) (K:=7) (target:=6939) (ngoal:=25828) (m60:=veh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU190 : V v3 112757 vgAf 10 := va (Q:=112757) (M:=v3) (A:=vgAf) (K:=10) (target:=112757) (ngoal:=935818) (m60:=0xfffffffffffffffffffffffff) (guard:=vfb) (binit:=37069658209) (lanes:=[(978670,9),(987135,9),(1044735,9),(1048335,9),(1048560,9),(908765,8)]) (by decide +kernel) (bc (vc 0x1b0410820c31151441851c62132472882c931934a38b3cc42b44d3ce4cf3d73dd46d4ef6f14dc vgU178 rfl) (bc (vc 0x31935b39c3dd40d44e48f4d042b46d4af4f1 vgU180 rfl) (bc (vc 0x2132552962d730934a38b3cc40d44e40f4d045b41c4dd62b46d42f4f1611 vgU182 rfl) (bc (vc 0x11615919b1dc2052462872c830934a38b3cc40d44e48f4d051341741d46b52d4ef4314515124d5 vgU184 rfl) (bc (vc 0x704a0880cb11d15101708521c0500d62c431934d39304115b44f4434d54c92ce04c06b16d4ef4711524c6 vkd rfl) (bc (vc 0x590820c31041571851c62072552882c930a35b38b3cc40d46d48e4cf4134dd3eb42f6f14d04d14dc vgU188 rfl) vb)))))) (by decide +kernel)
lemma vgU193 : V 4095 1370 [7,56,448,585,1316] 7 := va (Q:=1370) (M:=4095) (A:=[7,56,448,585,1316]) (K:=7) (target:=1370) (ngoal:=2725) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma viq : V 65535 19317 vgA0 9 := va (Q:=19317) (M:=65535) (A:=vgA0) (K:=9) (target:=19317) (ngoal:=46218) (m60:=vce) (guard:=2080) (binit:=2145) (lanes:=[(61166,8),(65295,8)]) (by decide +kernel) (bc (vc 0x2d0410820c311b1441851c62192472882c932b34a38b3cc3ef35d37138e3cf vgU193 rfl) (bc (vc 0x4304404504716b06d1ef21925b29c2dd3133553973d630934a3cc38b3063423883f1 vh5 rfl) vb)) (by decide +kernel)
lemma vke : V 65535 22645 vgA0 8 := va (Q:=22645) (M:=65535) (A:=vgA0) (K:=8) (target:=22645) (ngoal:=42890) (m60:=vdi) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vkf : V 511180830 373817354 [7864320,vgo,vfq,vez,vem] 7 := va (Q:=373817354) (M:=511180830) (A:=[7864320,vgo,vfq,vez,vem]) (K:=7) (target:=373817354) (ngoal:=137363476) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU206 : V 32767 11755 [31,992,1057,2114,4228,8720] 8 := va (Q:=11755) (M:=32767) (A:=[31,992,1057,2114,4228,8720]) (K:=8) (target:=11755) (ngoal:=21012) (m60:=vjb) (guard:=32) (binit:=32) (lanes:=[(30653,8)]) (by decide +kernel) (bc (vc 0x1406d0950d711615a1af1db21d25c2822ec30334438530938b34a14c1c634830737138d38e vkf rfl) vb) (by decide +kernel)
def vhy : vbt := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (12583552,3,[640,8389120])) (.leaf (12583836,6,[28,896,8389136,12583572]))) (.branch 93 (.leaf (12583808,3,[896,8389120])) (.leaf (656000,3,[640,524800])))) (.branch 186 (.branch 155 (.leaf (21120,3,[640,16896])) (.leaf (787200,3,[768,524800]))) (.branch 217 (.leaf (13238912,3,[640,8913408])) (.branch 248 (.leaf (25344,3,[768,16896])) (.leaf (12604032,3,[640,8405504])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (10257184,4,[819200,1082144,8913408])) (.leaf (10513216,4,[26624,2100032,8405504]))) (.branch 372 (.leaf (9175808,3,[768,8913408])) (.leaf (8413952,3,[768,8405504])))) (.branch 465 (.branch 434 (.leaf (3247104,4,[3072,98304,2164736])) (.leaf (3247104,4,[3072,98304,1082368]))) (.branch 496 (.leaf (3517440,5,[11264,360448,2164736,3247104])) (.branch 527 (.leaf (3517440,5,[11264,360448,1082368,3247104])) (.leaf (3247200,4,[3072,98304,2164832]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (3247200,4,[3072,98304,1082464])) (.leaf (12447584,7,[27648,884736,2165600,3247968,8929792]))) (.branch 651 (.leaf (12447584,7,[27648,884736,1083232,3247968,8929792])) (.leaf (9994257,4,[17,557056,8912912])))) (.branch 744 (.branch 713 (.leaf (10504210,4,[18,18432,8405008])) (.leaf (9994784,4,[544,557056,8913408]))) (.branch 775 (.leaf (10504768,4,[576,18432,8405504])) (.branch 806 (.leaf (24600,3,[24,16400])) (.leaf (786456,3,[24,524304])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (917532,4,[28,131076,524304])) (.leaf (851994,3,[65562,524304]))) (.branch 930 (.leaf (9175064,3,[24,8912912])) (.leaf (983070,4,[65566,131076,524304])))) (.branch 1023 (.branch 992 (.leaf (11562011,5,[27648,1049627,2099202,8405008])) (.leaf (12583836,5,[28,896,4194436,8389136]))) (.branch 1054 (.leaf (10512410,4,[26624,2099226,8405008])) (.branch 1085 (.leaf (12612508,6,[896,4223108,4223132,8405520])) (.leaf (12419099,5,[884736,1081345,2162715,8912912]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK208 : vbf 33554431 12142059 vhy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU208 : V 33554431 12142059 [31,992,31744,1015808,1082401,2164802,4329604,8929808] 11 := vk (Q:=12142059) (M:=33554431) (A:=[31,992,31744,1015808,1082401,2164802,4329604,8929808]) (K:=11) (target:=12142059) (ngoal:=21412372) (m60:=0x3ffffffffffffffffffffffffffffffffffffff) (guard:=545392672) (binit:=579479714) (lanes:=[(29223963,9),(29224800,9),(31359933,9),(31488990,9),(32506879,9)]) (vaa (vb0 vhy) vgTreeOK208) (by decide +kernel) (bc (vc 0xab17118818918a18b18d2ce1af2d03912d33944552d63974592da3ad5dd45c2c64475cf092acc5ec098 vlm rfl) (bc (vc 0x310480ab0ca10b14118218918418518d2ce1af2d03912d33944552d63974592da3ad5dd45c2c64475cf092acc5ec098 vlm rfl) (bc (vc 0x710820c31041451af1c62072482ac2d33153563973c941444a2cb40c36b38e5cf6105d2618 vke rfl) (bc (vc 0x310410820c310416f1851c62072482ac2c930a34b38c3d34144553d641746b3cd40e5cf610618 vke rfl) (bc (vc 0x2ad2ef33135039135339445535639744b34c38d5ce60fa92 vgU206 rfl) vb))))) (by decide +kernel)
lemma vgU215 : V 221565773 83891017 [13,832,53248,3407872,vct,vds] 8 := va (Q:=83891017) (M:=221565773) (A:=[13,832,53248,3407872,vct,vds]) (K:=8) (target:=83891017) (ngoal:=137674756) (m60:=veh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU216 : V vd0 veg [1856,118784,vbc,va0,vc1,vdc] 8 := va (Q:=veg) (M:=vd0) (A:=[1856,118784,vbc,va0,vc1,vdc]) (K:=8) (target:=veg) (ngoal:=137675776) (m60:=vce) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vkg : V 469878528 335610624 [1792,114688,vfj,vfd] 6 := va (Q:=335610624) (M:=469878528) (A:=[1792,114688,vfj,vfd]) (K:=6) (target:=335610624) (ngoal:=134267904) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgg : V 469878556 335610632 [28,1792,114688,134251016,268502032] 8 := va (Q:=335610632) (M:=469878556) (A:=[28,1792,114688,134251016,268502032]) (K:=8) (target:=335610632) (ngoal:=134267924) (m60:=vcr) (guard:=2080) (binit:=2145) (lanes:=[(469878528,7),(469763868,7)]) (by decide +kernel) (bc (vi rfl vkg) (bc (vc 0x9c0ca11618421929328359b59d vie rfl) vb)) (by decide +kernel)
lemma vgU220 : V vgf 83890185 [53248,3407872,218103808,var,va8] 7 := va (Q:=83890185) (M:=vgf) (A:=[53248,3407872,218103808,var,va8]) (K:=7) (target:=83890185) (ngoal:=137674756) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkh : V 357912597 356585473 [21,86016,vci,var,va1] 7 := vc 0xd09010e1811dd25b19939c41a4d7516 vh6 rfl
set_option maxRecDepth 10000 in
lemma vgU223 : V vek vfn [29,118784,vbc,var,vc3,va1] 9 := va (Q:=vfn) (M:=vek) (A:=[29,118784,vbc,var,vc3,va1]) (K:=9) (target:=vfn) (ngoal:=137674772) (m60:=vdi) (guard:=2080) (binit:=2145) (lanes:=[(vgf,8),(357912597,8)]) (by decide +kernel) (bc (vc 7047598334084374 vgU220 rfl) (bc (vi rfl vkh) vb)) (by decide +kernel)
lemma vgU225 : V vfa vgl [1344,86016,vci,va0,vdc] 7 := va (Q:=vgl) (M:=vfa) (A:=[1344,86016,vci,va0,vdc]) (K:=7) (target:=vgl) (ngoal:=1328128) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU226 : V 357827925 356516161 [21,1344,vci,17039425,272630800] 6 := va (Q:=356516161) (M:=357827925) (A:=[21,1344,vci,17039425,272630800]) (K:=6) (target:=356516161) (ngoal:=1311764) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU227 : V 352408917 352391489 [21,1344,86016,16781377,67125508] 6 := va (Q:=352391489) (M:=352408917) (A:=[21,1344,86016,16781377,67125508]) (K:=6) (target:=352391489) (ngoal:=17428) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vki : V 340788500 339738880 [20,1280,5242880,68157700] 5 := va (Q:=339738880) (M:=340788500) (A:=[20,1280,5242880,68157700]) (K:=5) (target:=339738880) (ngoal:=1049620) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU232 : V vg7 356585793 [21,1344,86016,vci,vct,vcg] 9 := va (Q:=356585793) (M:=vg7) (A:=[21,1344,86016,vci,vct,vcg]) (K:=9) (target:=356585793) (ngoal:=1328148) (m60:=vex) (guard:=vfb) (binit:=38177216673) (lanes:=[(vfa,8),(357827925,7),(357912597,8),(352408917,7),(335627540,6),(340788500,6)]) (by decide +kernel) (bc (vi rfl vgU225) (bc (vi rfl vgU226) (bc (vi rfl vkh) (bc (vc 37463462412613277 vgU227 rfl) (bc (vc 0x8521729538b40969d vki rfl) (bc (vc 9148668925597 vki rfl) vb)))))) (by decide +kernel)
def vhm : vac := (0x40000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001,0x24d34035101555545500055154055540051450001555500055501154055501401400001451465d00074001450060001c71154055501801801154054000051401144044060000071800061860001c700600018600600618018600000600600018600600000618000600,0x340000555000000540000555000014500000555000410000000015000014000000514000000740010400000000700000015000018000540000000014000000440000000700000018000000700000018000000600000600000000600000600000000600000600,0x4104004001501501500054054001500050050000104100050000054001501001000001041004100004001400000000410000055501001000104054000041000044000040000040000060000001c000400010400400410010400000400400010400400000410000400,0x20834020100104104100004104004140041040001041000000000104054100000000001401420800020000000000001c000540000000000010400400000000010400400600000610000410200008200000000000000000000000000000000000000000000000000000,0x20d340350010410410000410400410000000000015015000000010400410000000000000000410000400000000400010401040041000000000000000000000000000000000000000000000400010400000000000000000000000000000000000000000000000000000,0x41d000740000000000000010400410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1400000050000001400000060000001000000050000000c00000070000000c00000040000001c00000030000001800000060000000c00000040000000c00000040000001000000040000001800000030000000c00000030000000c00000030000000c0000003)
def vfu : Nat → List W → Nat := vbl (va7 29) vhm
def ve1 : vbt := vbp 30 28 5 vhm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK233 : vbf vdk vdd ve1 = true := by decide +kernel
abbrev vgP233 : List (Nat × Nat) := [(221565773,9),(vd0,9),(469878556,9),(vek,10),(vg8,9),(vg7,10)]
abbrev vje := vbw vdk vdd 11 [29,1856,118784,vbc,vct,vds,vcg] vgP233
abbrev vhi := vbx vdk 0x7ffffffffffffffffffffffff vfb 11 vje
abbrev vhr := vae (va9 ve1 vfu) vdk vdd 0x7ffffffffffffffffffffffff vfb 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck233_0 : ((vhi.drop 0).take 5).all vhr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck233_1 : ((vhi.drop 5).take 2).all vhr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck233_2 : (vhi.drop 7).all vhr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved233 : vje.all (vae (va9 ve1 vfu) vdk vdd 0x7ffffffffffffffffffffffff vfb 11) = true := veb (va9 ve1 vfu) vdk vdd 137675796 0x7ffffffffffffffffffffffff vfb 8 vje (by decide +kernel) (vu (xs:=vhi) (p:=vhr) (d:=0) vgCheck233_0 (vu (xs:=vhi) (p:=vhr) (d:=5) vgCheck233_1 vgCheck233_2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU233 : V vdk vdd [29,1856,118784,vbc,vct,vds,vcg] 11 := vk (Q:=vdd) (M:=vdk) (A:=[29,1856,118784,vbc,vct,vds,vcg]) (K:=11) (target:=vdd) (ngoal:=137675796) (m60:=0x7ffffffffffffffffffffffff) (guard:=vfb) (binit:=36012697762) (lanes:=[(221565773,9),(vd0,9),(469878556,9),(vek,10),(vg8,9),(vg7,10)]) (vaa vfu vgTreeOK233) (by decide +kernel) (bc (vi rfl vgU215) (bc (vi rfl vgU216) (bc (vi rfl vgg) (bc (vi rfl vgU223) (bc (vc 15388730391 vgg rfl) (bc (vi rfl vgU232) vb)))))) vgSolved233
lemma vfh : V vg8 339739400 [28,1792,vei,136315400,272630800] 8 := va (Q:=339739400) (M:=vg8) (A:=[28,1792,vei,136315400,272630800]) (K:=8) (target:=339739400) (ngoal:=137364500) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vir : V vey vgm [29,vby,vdq,vem,vcf] 6 := va (Q:=vgm) (M:=vey) (A:=[29,vby,vdq,vem,vcf]) (K:=6) (target:=vgm) (ngoal:=137625620) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vjn : V 477102108 339738632 [28,vei,vem,vcf] 5 := va (Q:=339738632) (M:=477102108) (A:=[28,vei,vem,vcf]) (K:=5) (target:=339738632) (ngoal:=137363476) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkj : V 5592405 4264257 [21,1344,86016,266305,4260880] 7 := vc 0x1b0950c910319d0d728531939340139c296 vh5 rfl
lemma vkk : V 65535 23339 vgA9 7 := va (Q:=23339) (M:=65535) (A:=vgA9) (K:=7) (target:=23339) (ngoal:=42196) (m60:=vce) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkl : V 5506389 4194625 [21,1344,262209,4195344] 6 := vc 0x90c110f18a290115293417 vi2 rfl
lemma vgU247 : V 798915 528579 [3,192,12288,266305,532610] 5 := va (Q:=528579) (M:=798915) (A:=[3,192,12288,266305,532610]) (K:=5) (target:=528579) (ngoal:=270336) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU249 : V 118813 69641 [118784,4097,16388,32776] 5 := va (Q:=69641) (M:=118813) (A:=[118784,4097,16388,32776]) (K:=5) (target:=69641) (ngoal:=49172) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU252 : V 323747859 323485699 [19,318767104,vdq,vfq,vcf] 5 := va (Q:=323485699) (M:=323747859) (A:=[19,318767104,vdq,vfq,vcf]) (K:=5) (target:=323485699) (ngoal:=262160) (m60:=16383) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU255 : V 494143325 356516681 [29,1856,vby,17039425,136315400,272630800] 9 := va (Q:=356516681) (M:=494143325) (A:=[29,1856,vby,17039425,136315400,272630800]) (K:=9) (target:=356516681) (ngoal:=137626644) (m60:=vce) (guard:=32) (binit:=32) (lanes:=[(vg8,9)]) (by decide +kernel) (bc (vi rfl vfh) vb) (by decide +kernel)
lemma vgU256 : V 7604061 4195145 [29,1856,262209,2097672,4195344] 7 := va (Q:=4195145) (M:=7604061) (A:=[29,1856,262209,2097672,4195344]) (K:=7) (target:=4195145) (ngoal:=3408916) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU258 : V 7722845 4264777 [29,1856,118784,266305,2130440,4260880] 9 := va (Q:=4264777) (M:=7722845) (A:=[29,1856,118784,266305,2130440,4260880]) (K:=9) (target:=4264777) (ngoal:=3458068) (m60:=vdi) (guard:=vd3) (binit:=9054305) (lanes:=[(7604061,8),(5592405,8),(5506389,7),(7341852,7)]) (by decide +kernel) (bc (vi rfl vgU256) (bc (vi rfl vkj) (bc (vi rfl vkl) (bc (vc 0xc910f290115296417 vi2 rfl) vb)))) (by decide +kernel)
def vhn : vac := (0x1000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001,0xc00000c01974074d24000d00060060060060001154054d24d00d34934034064001d01800070045555501800060001d01d01155500d24d00d00071c71800060001155555d64001d01001450045555575974074001450000071c71d65d01d01800060001450034900034045554001155500064075d01101554004514501101555545554001101554044044001100044d24d00d01155500d24034d01155500d24d00d01155555545554034934034045555501155501800001801801800044001545100045d64001d34934035c00070001145101144044000061800d24d00d00055500044001101101100d00000d00051400c00000c,0xc00000074000000d00000060000060000000054000000d00000034000001d00000070000001500000060000001d00001500000000d00001c00000060000000054000001d00001400000055500000074001040000000070000001d00000060000050004100004000054000054000000001d00000054000000500000054000054000000054000044000000044000000d00001500000000d00001500000000d00000054000054000000034000001500001500000001800001800000001500000044000001d00000034000070000001100000044000001800000000d00001500000001100001100000000d00001400000000c,0x400000400074074104000100040040020060000054000104100100034000004000100800070000054000800060000800800104100104100100001c70800020000001500104000100001450001554000074000001400000001c00104100100800020000410020800020004154000104100004074100001500000014500001500001500000001500004004000100004000d00000054000000034d000540001041001000015001041040000340000000555001041008000008010010000400010410000408200008000340008000200000440010400400000410001041001000041000400010010010001000001000410008000008,0x820020820000d00000000040040001040040504000504104004020001d01000040001500001000040000900901041000820d00800020820000000000054001040001001001040004104100934034000000000020820820800800000000000000034000000041040001041000020074800100104000500000100104104154000100104000000000000000024d00d00104100104004100105500820800800104105041040004104004001500001041000000000000000000044001144000001040001004104005000040001041001100000000000000820d008000410000000000000000008000008000000000000000,0x924024d20000800000000000000001050050d00000014114014040001001800060041041000000000001001001101500d00000d00041040000000000104105860001800000000041041004104004000000000041041d41001000000000000000034900000041540001154000040041000100514004104100100515041040001001040000000000000000104100100114500820020801041000820d00801041041041540020820020004104101055000000000000000000000000000000001144001120820020000000000000000000000000000000d000000000000000000000000000000000000000000000000000,0x1040040000000000000000000000000000000000000034000000060001800000000045145100000000000000000000000000000000000000000000001041055d00000000000000000000020820020000000000000001d41d01000000000000000000000000000000000000000000000001001040000000000000001500000000000000000000000000000820800800000000d00000000000000d00000001055041500000034000000041041000000000000000000000000000000000000001d000000340000340000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x30000001800000040000000c00000030000001400000060000001800000050000001000000070000000c00000050000001800000060000001400000030000001c00000070000000c00000070000001c00000030000001800000070000000c00000030000001400000050000001400000070000001800000040000001800000060000001800000030000000c00000060000001400000060000001400000060000001c00000060000001800000070000001400000030000000c00000040000001000000070000001c00000040000001000000040000000c00000060000001000000030000000c00000040000000c0000003)
def vfv : Nat → List W → Nat := vbl (va7 29) vhn
def ve2 : vbt := vbp 30 65 7 vhn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK259 : vbf vdk vdd ve2 = true := by decide +kernel
abbrev vgP259 : List (Nat × Nat) := [(vg8,9),(vek,9),(7720989,7),(vey,7),(477102108,6),(vg7,9),(5592405,8),(357827925,8),(221565773,8),(vd0,8),(5506389,7),(vgf,7),(vfa,7),(289738769,6),(340788500,6),(5592384,6),(218104653,6),(477103872,6),(494143325,10),(7722845,10)]
abbrev vjf := vbw vdk vdd 11 [29,1856,118784,vby,vct,vds,vcg] vgP259
abbrev vf8 := vbx vdk 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 11 vjf
abbrev vga := vae (va9 ve2 vfv) vdk vdd 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck259_0 : ((vf8.drop 0).take 2).all vga = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck259_1 : ((vf8.drop 2).take 9).all vga = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck259_2 : ((vf8.drop 11).take 10).all vga = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck259_3 : (vf8.drop 21).all vga = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved259 : vjf.all (vae (va9 ve2 vfv) vdk vdd 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 11) = true := veb (va9 ve2 vfv) vdk vdd 137675796 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 8 vjf (by decide +kernel) (vu (xs:=vf8) (p:=vga) (d:=0) vgCheck259_0 (vu (xs:=vf8) (p:=vga) (d:=2) vgCheck259_1 (vu (xs:=vf8) (p:=vga) (d:=11) vgCheck259_2 vgCheck259_3)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vkm : V vdk vdd [29,1856,118784,vby,vct,vds,vcg] 11 := vk (Q:=vdd) (M:=vdk) (A:=[29,1856,118784,vby,vct,vds,vcg]) (K:=11) (target:=vdd) (ngoal:=137675796) (m60:=0x7ffffffffffffffffffffffff) (guard:=0x820820820820820820820820820820) (binit:=0x8619659659649248e38e38a59248a2) (lanes:=[(vg8,9),(vek,9),(7720989,7),(vey,7),(477102108,6),(vg7,9),(5592405,8),(357827925,8),(221565773,8),(vd0,8),(5506389,7),(vgf,7),(vfa,7),(289738769,6),(340788500,6),(5592384,6),(218104653,6),(477103872,6),(494143325,10),(7722845,10)]) (vaa vfv vgTreeOK259) (by decide +kernel) (bc (vi rfl vfh) (bc (vi rfl vkd) (bc (vi rfl vip) (bc (vi rfl vir) (bc (vi rfl vjn) (bc (vc 0x1b0470950c910305d0d728531939340139c4d129631a vj4 rfl) (bc (vi rfl vkj) (bc (vc 0x90db10f18a00419929031d115293417 vll rfl) (bc (vc 0x530820c31171511841d52052462942d030735c3882c925a29d54e2d660a68b vin rfl) (bc (vc 0x1d0510950db11415a1811dc20d2422832d620435338e3c52463873d72902c828960a28f2cb vkk rfl) (bc (vi rfl vkl) (bc (vc 7047598334084374 vfg rfl) (bc (vc 0x110470c910b05d0d731939339c4db51631a vj5 rfl) (bc (vc 15010797594125128919 vgU247 rfl) (bc (vc 0x1b0c910f29031d115417 vgU249 rfl) (bc (vc 1984141935052054 vjm rfl) (bc (vc 0x1904a0930c111c19a21459b0dd vgU252 rfl) (bc (vc 0x490d710b05d2513553d635c65b vjl rfl) (bc (vi rfl vgU255) (bc (vi rfl vgU258) vb)))))))))))))))))))) vgSolved259
lemma vgU262 : V vey vgm [29,vby,vdq,vez,vem] 8 := va (Q:=vgm) (M:=vey) (A:=[29,vby,vdq,vez,vem]) (K:=8) (target:=vgm) (ngoal:=137625620) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkn : V 5592405 4264257 [21,86016,266305,4260880,vci] 8 := vc 0x1b0950c910319d0d728531939340139c296 vgU262 rfl
set_option maxRecDepth 10000 in
lemma vgU264 : V vg7 356585793 [21,86016,vci,352321536,vct,vcg] 9 := va (Q:=356585793) (M:=vg7) (A:=[21,86016,vci,352321536,vct,vcg]) (K:=9) (target:=356585793) (ngoal:=1328148) (m60:=vex) (guard:=32) (binit:=32) (lanes:=[(5592405,9)]) (by decide +kernel) (bc (vi rfl vkn) vb) (by decide +kernel)
lemma vgU266 : V vfa vgl [86016,vci,352321536,va0,vdc] 7 := va (Q:=vgl) (M:=vfa) (A:=[86016,vci,352321536,va0,vdc]) (K:=7) (target:=vgl) (ngoal:=1328128) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU267 : V 477218560 339804928 [114688,7340032,vei,vc1,vdc] 7 := va (Q:=339804928) (M:=477218560) (A:=[114688,7340032,vei,vc1,vdc]) (K:=7) (target:=339804928) (ngoal:=137413632) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vis : V 4095 3419 vgA6 7 := va (Q:=3419) (M:=4095) (A:=vgA6) (K:=7) (target:=3419) (ngoal:=676) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU270 : V vd0 veg [118784,vbc,vby,va0,vc1,vdc] 9 := va (Q:=veg) (M:=vd0) (A:=[118784,vbc,vby,va0,vc1,vdc]) (K:=9) (target:=veg) (ngoal:=137675776) (m60:=vce) (guard:=133152) (binit:=137313) (lanes:=[(vfa,8),(477218560,8),(486659904,8)]) (by decide +kernel) (bc (vi rfl vgU266) (bc (vi rfl vgU267) (bc (vc 0xd05908f0d111015d1dc20c24928825b08a1030c210b106 vis rfl) vb))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU271 : V 486659933 352392009 [29,1856,118784,16781377,134251016,268502032] 9 := va (Q:=352392009) (M:=486659933) (A:=[29,1856,118784,16781377,134251016,268502032]) (K:=9) (target:=352392009) (ngoal:=134267924) (m60:=vc2) (guard:=32) (binit:=32) (lanes:=[(469878556,9)]) (by decide +kernel) (bc (vi rfl vgg) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU274 : V 494143325 356516681 [29,vbc,vby,17039425,136315400,272630800] 9 := va (Q:=356516681) (M:=494143325) (A:=[29,vbc,vby,17039425,136315400,272630800]) (K:=9) (target:=356516681) (ngoal:=137626644) (m60:=vce) (guard:=32) (binit:=32) (lanes:=[(vg8,9)]) (by decide +kernel) (bc (vc 0x8f0d111021b25d29c0951160d7 vgg rfl) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU275 : V vdk vdd [29,118784,vbc,vby,vct,vds,vcg] 11 := va (Q:=vdd) (M:=vdk) (A:=[29,118784,vbc,vby,vct,vds,vcg]) (K:=11) (target:=vdd) (ngoal:=137675796) (m60:=0x7ffffffffffffffffffffffff) (guard:=vfb) (binit:=35995920482) (lanes:=[(5592405,9),(vg7,10),(469878556,9),(vd0,10),(486659933,10),(494143325,10)]) (by decide +kernel) (bc (vi rfl vkn) (bc (vi rfl vgU264) (bc (vc 0x8f0d111021b25d29c vgg rfl) (bc (vi rfl vgU270) (bc (vc 0xd08f0d111019921b25d29c vgU271 rfl) (bc (vi rfl vgU274) vb)))))) (by decide +kernel)
lemma vko : V 221565773 83891017 [13,832,53248,3407872,vct,68174084] 7 := va (Q:=83891017) (M:=221565773) (A:=[13,832,53248,3407872,vct,68174084]) (K:=7) (target:=83891017) (ngoal:=137674756) (m60:=veh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU281 : V vgn vg5 [31,vfp,vdq,vfq,vem,vcf] 7 := va (Q:=vg5) (M:=vgn) (A:=[31,vfp,vdq,vfq,vem,vcf]) (K:=7) (target:=vg5) (ngoal:=137625620) (m60:=vex) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU285 : V 7456540 4260616 [1792,114688,7340032,2130440,4260880] 6 := va (Q:=4260616) (M:=7456540) (A:=[1792,114688,7340032,2130440,4260880]) (K:=6) (target:=4260616) (ngoal:=3195924) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vkp : V 511180830 373817354 [30,vgo,vfq,vem,vcf] 6 := va (Q:=373817354) (M:=511180830) (A:=[30,vgo,vfq,vem,vcf]) (K:=6) (target:=373817354) (ngoal:=137363476) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU291 : V 7989150 4785034 [1920,122880,7864320,532610,2130440,4260880] 9 := va (Q:=4785034) (M:=7989150) (A:=[1920,122880,7864320,532610,2130440,4260880]) (K:=9) (target:=4785034) (ngoal:=3204116) (m60:=vdi) (guard:=vfb) (binit:=38177220769) (lanes:=[(7987230,8),(7456540,7),(5858710,7),(7866270,7),(91542,6),(116508,6)]) (by decide +kernel) (bc (vc 0x1704608c0c91030511961d00d425528f10e vj2 rfl) (bc (vi rfl vgU285) (bc (vc 0x905b0950d11031dd01728535c39648b4d9 vir rfl) (bc (vc 0x540950d71161da21b25d29c vkp rfl) (bc (vc 0x570950d11161dd21b29c345383 vjn rfl) (bc (vc 0x950d711621b25d29c3833c5404 vjn rfl) vb)))))) (by decide +kernel)
def vhz : vbt := (.branch 496 (.branch 248 (.branch 124 (.branch 62 (.branch 31 (.leaf (469876760,6,[114688,134250504,vfl,vei])) (.leaf (477102104,6,[7340032,vem,vcf,vei]))) (.branch 93 (.leaf (477216792,7,[114688,7340032,vc3,va1,vei])) (.leaf (73746,3,[65552,73728])))) (.branch 186 (.branch 155 (.leaf (98328,3,[65552,98304])) (.leaf (4792338,4,[73728,4259856,4718592]))) (.branch 217 (.leaf (6291480,3,[4194320,6291456])) (.leaf (6389784,4,[98304,4259856,6291456]))))) (.branch 372 (.branch 310 (.branch 279 (.leaf (302063634,4,[73728,vfl,301989888])) (.leaf (306782226,5,[73728,4718592,va1,301989888]))) (.branch 341 (.leaf (98328,3,[32776,98304])) (.leaf (6291480,3,[2097160,6291456])))) (.branch 434 (.branch 403 (.leaf (6389784,4,[98304,2129928,6291456])) (.leaf (73746,3,[8194,73728]))) (.branch 465 (.leaf (4792338,4,[73728,532482,4718592])) (.leaf (302063634,3,[73728,301998082])))))) (.branch 744 (.branch 620 (.branch 558 (.branch 527 (.leaf (306782226,4,[73728,4718592,302522370])) (.leaf (90130,4,[8194,73746,90112]))) (.branch 589 (.leaf (5857298,5,[90112,532482,1597442,5767168])) (.leaf (91538,5,[1408,8322,74898,90112])))) (.branch 682 (.branch 651 (.leaf (91520,5,[1408,8320,74880,90112])) (.leaf (302063634,4,[73728,33562626,301989888]))) (.branch 713 (.leaf (369188882,4,[90112,369106946,369172498])) (.leaf (369190290,5,[1408,90112,369107074,369173650]))))) (.branch 868 (.branch 806 (.branch 775 (.leaf (369190272,5,[1408,90112,369107072,369173632])) (.leaf (74898,3,[8322,73728]))) (.branch 837 (.leaf (5858706,6,[1408,90112,532610,4260880,5767168])) (.leaf (6922266,6,[106496,532482,2129928,4259856,6815744])))) (.branch 930 (.branch 899 (.leaf (477102104,6,[7340032,68157440,vcf,vei])) (.leaf (469876760,6,[114688,67125248,vfl,vei]))) (.branch 961 (.leaf (469763840,4,[134218240,268436480,vei])) (.leaf (503318400,4,[134218240,268436480,503316608])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK292 : vbf 511305630 373883786 vhz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU292 : V 511305630 373883786 [1920,122880,7864320,vgo,34087042,vds,vcg] 11 := vk (Q:=373883786) (M:=511305630) (A:=[1920,122880,7864320,vgo,34087042,vds,vcg]) (K:=11) (target:=373883786) (ngoal:=137421844) (m60:=0x7ffffffffffffffffffffffff) (guard:=2233928386592) (binit:=2303772731555) (lanes:=[(477216796,8),(469878556,9),(vg8,9),(238609294,8),(374957462,8),(vge,10),(7989150,10)]) (vaa (vb0 vhz) vgTreeOK292) (by decide +kernel) (bc (vi rfl vlz) (bc (vc 0x950d711621b25d29c3833c5404 vfh rfl) (bc (vc 0x950d711621b25d29c vfh rfl) (bc (vc 0x1a05909c0db18820a3143533963d5 vko rfl) (bc (vc 0x905b0950d11031dd01728535c39648b4d94c8054 vgU281 rfl) (bc (vc 0x1d04c0900c810415619111c21a25429505731b34b087 vl0 rfl) (bc (vi rfl vgU291) vb))))))) (by decide +kernel)
lemma vkq : V 32767 2842 [7,56,448,3584,5266,10532] 8 := va (Q:=2842) (M:=32767) (A:=[7,56,448,3584,5266,10532]) (K:=8) (target:=2842) (ngoal:=29925) (m60:=vex) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vkr : V 65535 2421 vgA1 7 := va (Q:=2421) (M:=65535) (A:=vgA1) (K:=7) (target:=2421) (ngoal:=63114) (m60:=vce) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vks : V 65535 2933 vgA1 7 := va (Q:=2933) (M:=65535) (A:=vgA1) (K:=7) (target:=2933) (ngoal:=62602) (m60:=vdi) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
def vh0 : vbt := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (330683,6,[176,2816,65809,264331])) (.leaf (2720,3,[160,2176]))) (.branch 93 (.leaf (24582,3,[16388,24576])) (.leaf (264864,4,[160,2720,264320])))) (.branch 186 (.branch 155 (.leaf (227079,6,[7,28672,69889,149252])) (.leaf (155654,4,[24576,24582,147460]))) (.branch 217 (.leaf (375728,6,[176,2816,47872,69904,297088])) (.branch 248 (.leaf (2992,4,[176,272,2176])) (.leaf (28679,4,[4097,16388,28672])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (330672,5,[176,2992,65808,264320])) (.leaf (225287,5,[28672,28679,69633,147460]))) (.branch 372 (.leaf (227079,7,[1792,28672,28679,69889,148484])) (.leaf (330683,7,[11,176,2992,65809,264328])))) (.branch 465 (.branch 434 (.leaf (330683,6,[11,187,2816,65809,264328])) (.leaf (330672,4,[2816,65808,264320,264368]))) (.branch 496 (.leaf (375728,5,[2816,45056,69904,297088,297136])) (.branch 527 (.leaf (66355,4,[3,51,768,65809])) (.leaf (78643,5,[3,51,768,12288,69905]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (2720,3,[2176,2560])) (.leaf (2992,4,[272,2176,2816]))) (.branch 651 (.leaf (57568,4,[16448,32896,57344])) (.leaf (57568,4,[224,16448,32896])))) (.branch 744 (.branch 713 (.leaf (24582,3,[6,16388])) (.leaf (28679,4,[7,4097,16388]))) (.branch 775 (.leaf (225399,6,[7,119,28672,69649,147524])) (.branch 806 (.leaf (227079,6,[7,1792,30464,69889,148484])) (.leaf (225287,4,[7,69633,147460,159748])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (225399,5,[7,112,69649,147524,159812])) (.leaf (227079,5,[7,69889,149252,161540]))) (.branch 930 (.leaf (330683,6,[176,2816,65809,264328,264331])) (.leaf (520207,6,[15,61440,147460,294920,364553])))) (.branch 1023 (.branch 992 (.leaf (512208,4,[208,53248,147520,295040])) (.leaf (330672,5,[176,65808,264320,327856]))) (.branch 1054 (.leaf (225287,5,[28672,69633,147460,225280])) (.branch 1085 (.leaf (462832,6,[240,3840,132160,197968,264320])) (.leaf (227191,6,[7,112,69905,149316,161604]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK306 : vbf v3 47477 vh0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vkt : V v3 47477 [15,240,3840,61440,69905,148548,297096] 10 := vk (Q:=47477) (M:=v3) (A:=[15,240,3840,61440,69905,148548,297096]) (K:=10) (target:=47477) (ngoal:=1001098) (m60:=0xfffffffffffffffffffffffff) (guard:=vj0) (binit:=10007929361672353) (lanes:=[(978670,9),(751479,8),(900027,8),(987135,8),(1044735,8),(1048335,8),(1048560,8),(751367,7),(854971,7)]) (vaa (vb0 vh0) vgTreeOK306) (by decide +kernel) (bc (vc 0x1b0410820c31311441851c622e2472882c931934a38b3cc42b44d48e4cf45c4ef45171045d4d3 vkq rfl) (bc (vc 0xd01041451861db2072482892d130a34b38c35d38d44e4af4cf4ee6eb4714d2 vin rfl) (bc (vc 0x70480910c910a14b01d04c0c110215010330434539b34d46f48e4cf4ee6eb4b14d24d3 vin rfl) (bc (vc 0x31935b39c3dd40d44e48f4d042b46e4af4f1 vkr rfl) (bc (vc 0x22b26f2b12d130934a38b3cc3cd44e48f4d06ae6db71c4dd4d24d3 vks rfl) (bc (vc 0x904a08c0cb11915b19d1dc3053463883c740d44f48e4d042b4ae46f4f1492 vkr rfl) (bc (vc 0x2b06f0910f110914a18c1cb1011421c41833053463883c73cd44f48e4d06ae6db71c4dd4d2 vks rfl) (bc (vc 0x1905c09b0c810b16b1ad0ef20d25010f2d12013441032472d34554d644a4ee10e0451714424d24c6 vfg rfl) (bc (vc 0xd0500970cf1011441ad1c321925c28a2db10b34716b04641346e4154d64084c22ce4f1 vfg rfl) vb))))))))) (by decide +kernel)
lemma vh7 : V 4095 1685 vgA8 7 := va (Q:=1685) (M:=4095) (A:=vgA8) (K:=7) (target:=1685) (ngoal:=2410) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU314 : V 65535 14999 vgA0 9 := va (Q:=14999) (M:=65535) (A:=vgA0) (K:=9) (target:=14999) (ngoal:=50536) (m60:=vce) (guard:=vd3) (binit:=9054369) (lanes:=[(65520,8),(56797,7),(61166,7),(61695,7)]) (by decide +kernel) (bc (vc 0x100510ab0ef1031441821c12072482862c530a34b38930c38d4954ee4974b138eacf4ec vh7 rfl) (bc (vc 0x1d0460970c50d904e1931c121c2542962c431b06c3833d540818b26b3c918c3b118d18a3cf1af vir rfl) (bc (vc 0x705d0970c50cd15c0161c420e2592932c11ec21b3833d54084eb3c92cf2f12543ca14c0513ef3c6 vir rfl) (bc (vc 0x1a05d09b0dc1021451831c421324928c28a3143573963d52ab32c3ef38b37138d38e3cf vkp rfl) vb)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vku : V 65535 27541 vgA1 9 := va (Q:=27541) (M:=65535) (A:=vgA1) (K:=9) (target:=27541) (ngoal:=37994) (m60:=vce) (guard:=vd3) (binit:=8788065) (lanes:=[(46967,8),(61695,8),(65295,8),(65520,8)]) (by decide +kernel) (bc (vc 0x190530810d011b1551831d121d2572852ee31c34438d35604914a34c14b1ab16d3af07118214f vh5 rfl) (bc (vc 0x21925b29c2dd30934a38b3cc32b36e3af3f1 vh7 rfl) (bc (vc 0x10d14f1901d12052462872c834a34b34c35d62b6ae6ef37168e6db vjk rfl) (bc (vc 0x1906d0930d510214b1852011442c73033463893cc41b31c3505ae38d42b39173139d34f58eb97 vly rfl) vb)))) (by decide +kernel)
lemma vgU326 : V 255 172 [7,56,9,100] 6 := va (Q:=172) (M:=255) (A:=[7,56,9,100]) (K:=6) (target:=172) (ngoal:=83) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU328 : V 255 161 [7,56,9,100] 5 := va (Q:=161) (M:=255) (A:=[7,56,9,100]) (K:=5) (target:=161) (ngoal:=94) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU330 : V 2047 1377 [7,56,448,73,804] 8 := va (Q:=1377) (M:=2047) (A:=[7,56,448,73,804]) (K:=8) (target:=1377) (ngoal:=670) (m60:=1073741823) (guard:=2080) (binit:=2209) (lanes:=[(2040,7),(1599,6)]) (by decide +kernel) (bc (vc 0xf0510950c11021431841c520624728835424e29726f231289 vgU326 rfl) (bc (vc 0x1941d521724728826f2b1 vgU328 rfl) vb)) (by decide +kernel)
lemma vgU338 : V 4095 3987 [15,240,273,546,1160] 5 := va (Q:=3987) (M:=4095) (A:=[15,240,273,546,1160]) (K:=5) (target:=3987) (ngoal:=108) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU340 : V 65535 64147 vgA0 9 := va (Q:=64147) (M:=65535) (A:=vgA0) (K:=9) (target:=64147) (ngoal:=1388) (m60:=vc2) (guard:=vd3) (binit:=9312353) (lanes:=[(46967,8),(56797,8),(61166,8),(61695,6)]) (by decide +kernel) (bc (vc 0x1905a09c0c50cd14e1901d12132542962d70c71483af0ca14b2150eb22c1492f114f14c vh6 rfl) (bc (vc 0xd0510900ce11914519c1da2132572962d40070ef38808a04b2152eb22c0490b11413821432c4 vh6 rfl) (bc (vc 0x1104d0900ce1171531961d420525929c2da06f0c738808a00b1553ab16c0c90f10812c238414f vh6 rfl) (bc (vc 0x2132542952d730934a38b3cc32b36c3af3f1 vgU338 rfl) vb)))) (by decide +kernel)
lemma vgU342 : V vg3 385945611 [31,126976,16781313,67125252,134250504,vfl] 8 := va (Q:=385945611) (M:=vg3) (A:=[31,126976,16781313,67125252,134250504,vfl]) (K:=8) (target:=385945611) (ngoal:=134275092) (m60:=vex) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU343 : V vgn vg5 [31,vd1,vdq,vez,vem,vcf] 8 := va (Q:=vg5) (M:=vgn) (A:=[31,vd1,vdq,vez,vem,vcf]) (K:=8) (target:=vg5) (ngoal:=137625620) (m60:=vex) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU344 : V vej vfm [27,110592,vcj,var,vc3,va1] 8 := va (Q:=vfm) (M:=vej) (A:=[27,110592,vcj,var,vc3,va1]) (K:=8) (target:=vfm) (ngoal:=136618000) (m60:=vc2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU345 : V 528347136 390664192 [126976,vd1,vb6,vd4,136347648,vg4] 7 := va (Q:=390664192) (M:=528347136) (A:=[126976,vd1,vb6,vd4,136347648,vg4]) (K:=7) (target:=390664192) (ngoal:=137682944) (m60:=veh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vit : V 187478027 50860043 [11,45056,vdr,var,vc3] 6 := va (Q:=50860043) (M:=187478027) (A:=[11,45056,vdr,var,vc3]) (K:=6) (target:=50860043) (ngoal:=136617984) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma viu : V 4095 3939 vgA6 6 := va (Q:=3939) (M:=4095) (A:=vgA6) (K:=6) (target:=3939) (ngoal:=156) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU350 : V 486659904 352392000 [1856,118784,16781376,vfj,vfd] 7 := va (Q:=352392000) (M:=486659904) (A:=[1856,118784,16781376,vfj,vfd]) (K:=7) (target:=352392000) (ngoal:=134267904) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkv : V 436314138 302055434 [26,106496,134250504,vfl] 6 := vc 20561559117166171 vkg rfl
lemma vkw : V 238608398 101187594 [14,57344,3670016,va8,vc3] 6 := va (Q:=101187594) (M:=238608398) (A:=[14,57344,3670016,va8,vc3]) (K:=6) (target:=101187594) (ngoal:=137420804) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vkx : V 4095 3987 vgA8 6 := va (Q:=3987) (M:=4095) (A:=vgA8) (K:=6) (target:=3987) (ngoal:=108) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vky : V 4095 2914 vgA6 7 := va (Q:=2914) (M:=4095) (A:=vgA6) (K:=7) (target:=2914) (ngoal:=1181) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vjo : V 4095 3044 vgAc 7 := va (Q:=3044) (M:=4095) (A:=vgAc) (K:=7) (target:=3044) (ngoal:=1051) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgh : V 4095 3723 [7,56,448,585,1316] 7 := va (Q:=3723) (M:=4095) (A:=[7,56,448,585,1316]) (K:=7) (target:=3723) (ngoal:=372) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU364 : V vge 373882890 [30,122880,7864320,va8,vc3,va1] 9 := va (Q:=373882890) (M:=vge) (A:=[30,122880,7864320,va8,vc3,va1]) (K:=9) (target:=373882890) (ngoal:=137420820) (m60:=vdi) (guard:=vd3) (binit:=9050209) (lanes:=[(503439390,8),(511180830,8),(374956054,8),(436314138,7)]) (by decide +kernel) (bc (vc 0x1004a0810c210315119b1dc21d0cf28e2da vky rfl) (bc (vc 0x150480820c610411619409721b25d29c2da vjo rfl) (bc (vc 0x140480890cd10714f11305709525929b2dd0d134500225a24c vgh rfl) (bc (vi rfl vkv) vb)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjp : V 65535 64147 vgA1 9 := va (Q:=64147) (M:=65535) (A:=vgA1) (K:=9) (target:=64147) (ngoal:=1388) (m60:=vc2) (guard:=vd3) (binit:=9050209) (lanes:=[(46967,8),(56251,8),(61166,8),(61695,7)]) (by decide +kernel) (bc (vc 0xce1041451861d12072482892d730a3af3cc31449532b4ad3f148f vgh rfl) (bc (vc 0xd0510ce10714b10f2132571552d40190ed11a3dd0490462eb06f27100a3cc3c10c2 vj1 rfl) (bc (vc 0x170480890c71111450c604408e2422832c132f38a3cc3944953ab4ad3f138d48f vgh rfl) (bc (vc 0x2132542952d730934a38b3cc32b36d3af3f1 vkx rfl) vb)))) (by decide +kernel)
lemma vkz : V 511 337 [7,56,73,164] 5 := va (Q:=337) (M:=511) (A:=[7,56,73,164]) (K:=5) (target:=337) (ngoal:=174) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vk0 : V 511 465 [7,56,73,164] 5 := va (Q:=465) (M:=511) (A:=[7,56,73,164]) (K:=5) (target:=465) (ngoal:=46) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjq : V 65535 55073 vgA1 9 := va (Q:=55073) (M:=65535) (A:=vgA1) (K:=9) (target:=55073) (ngoal:=10462) (m60:=vdi) (guard:=vj0) (binit:=10007999154890849) (lanes:=[(56251,8),(65520,8),(46967,7),(61166,7),(65295,7),(45175,6),(53435,6),(60942,6),(61152,6)]) (by decide +kernel) (bc (vc 0x404509000604700805600924229b2c330a36e38b48e4cf51331461566b32d6f165931a31c vgh rfl) (bc (vc 0x1b06e0960d010314b1861c91c11842c730234538848e4cf51351461566b62d6f165931c vgh rfl) (bc (vc 0xd04e0900c31131541961c62012422842cb21925c3ae2da1d51ca18c21b1ab22d1f1208 vit rfl) (bc (vc 0xd04e0900cf1131541961d52192422842c302b25c29b2da1061cc18b20a1ed1ae2311c9 vkw rfl) (bc (vc 0x405c09001610b16e1831c620125910d2d310239419a2c539538a20c39b1ab3ad231388 vit rfl) (bc (vc 0xd01041451861d621925a29b2dc3073483ae3094944954ab36d33148d vkz rfl) (bc (vc 0x900c31041451961c621925a29b2dc30736e3883894944954ab32d3b148d48e48f vk0 rfl) (bc (vc 0x1b0480c611c0ee1900562192472812c431a3423852494944954ab36d27130a38c48d vkz rfl) (bc (vc 0x1b06e0960d011c1481832192472812c431a3423852c94944954ab26d2f130a38c48d48e48f vk0 rfl) vb))))))))) (by decide +kernel)
def vho : vac := (0x1000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001,0x51c70001470001dc78001e1471c000068001a1470001d55d70001471c00155d70000130004cd3c000f30e00039458001671e00079c70001c71e0007892cb00071e78000c38000e5575c000d3c00001471c00002cb00030c00030001201230e0003800c300051658000c00000c30e0003802cb0000006806800180180004c04c00160164534c00140160165165805810c30001470001c04d30000004804800c3000,0x700000700000000001e0001c000000001a0410001c00170000001c00000170000000004c03c000000000038000001600000078000001c0000007802c000000078000000000e0005c00003c000000700000004100000000030001001000000038004100000058000000000c0000003800410000000006800000180000404c00000160004c0000000016000000580003000007000000013000000000480003000,0x1c00001040001041000040410400002000081040001005c00000070000005c000000100004104000f10400010400000610400010410000401e0000010410001041000003800000410400010400000071c000020800000c00000001200000e0000000c000010410000400000400e00000020b0000004004000100100004004000040040134c00000160160005800000c30000410001c0041000000400400041000,0x10410001060000082000081041000004000101400001c514500010410000104100001000040410000420800020410000420800078820001c10400010820b0002082000041000041041000041000000410400002c0000104000100000000104000100000000416400000000000104000100000000000000000000000000000000010010041040004004004016000001041000104000100410000000000000000000,0x410700000000000c00000e1401c000000000000000001451400014514000410400000000000924000f30000038000000041e00041070001030c00078000000041e40000c30000c41740000c30000010410000000000000000000000000030c000380000000000000000000000208000200000000000000000000000000000000000000410400010010010104100100000000000000000000000000000000000000,0x14514000000000000000000000000000000000000000000000000410000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410400400000000000000000000000000000000000000,0x50000001400000060000001400000040000001400000060000001400000070000001000000060000001800000050000001800000060000001c00000040000001400000060000001800000050000001800000040000001000000030000001800000030000001000000030000001400000030000000c00000030000000c00000040000001400000060000001c00000040000001000000040000000c0000003)
def vfw : Nat → List W → Nat := vbl (va7 29) vho
def ve3 : vbt := vbp 30 43 6 vho
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK384 : vbf vck vcl ve3 = true := by decide +kernel
abbrev vgP384 : List (Nat × Nat) := [(vg3,9),(vgn,9),(vej,9),(528347136,8),(187478027,7),(460062747,7),(323825683,8),(453095451,8),(436314138,7),(251719695,7),(255651840,7),(391999488,7),(vge,10),(391999511,10),(vfo,10)]
abbrev vjg := vbw vck vcl 11 [31,126976,vd1,var,va8,vc3,va1] vgP384
abbrev vf9 := vbx vck 0x7ffffffffffffffffffffffff 0x20820820820820820820820 11 vjg
abbrev vgb := vae (va9 ve3 vfw) vck vcl 0x7ffffffffffffffffffffffff 0x20820820820820820820820 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck384_0 : ((vf9.drop 0).take 6).all vgb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck384_1 : ((vf9.drop 6).take 1).all vgb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck384_2 : ((vf9.drop 7).take 12).all vgb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck384_3 : (vf9.drop 19).all vgb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved384 : vjg.all (vae (va9 ve3 vfw) vck vcl 0x7ffffffffffffffffffffffff 0x20820820820820820820820 11) = true := veb (va9 ve3 vfw) vck vcl 137682964 0x7ffffffffffffffffffffffff 0x20820820820820820820820 8 vjg (by decide +kernel) (vu (xs:=vf9) (p:=vgb) (d:=0) vgCheck384_0 (vu (xs:=vf9) (p:=vgb) (d:=6) vgCheck384_1 (vu (xs:=vf9) (p:=vgb) (d:=7) vgCheck384_2 vgCheck384_3)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk1 : V vck vcl [31,126976,vd1,var,va8,vc3,va1] 11 := vk (Q:=vcl) (M:=vck) (A:=[31,126976,vd1,var,va8,vc3,va1]) (K:=11) (target:=vcl) (ngoal:=137682964) (m60:=0x7ffffffffffffffffffffffff) (guard:=0x20820820820820820820820) (binit:=0x218619249248e39248e28a2) (lanes:=[(vg3,9),(vgn,9),(vej,9),(528347136,8),(187478027,7),(460062747,7),(323825683,8),(453095451,8),(436314138,7),(251719695,7),(255651840,7),(391999488,7),(vge,10),(391999511,10),(vfo,10)]) (vaa vfw vgTreeOK384) (by decide +kernel) (bc (vi rfl vgU342) (bc (vi rfl vgU343) (bc (vi rfl vgU344) (bc (vi rfl vgU345) (bc (vi rfl vit) (bc (vc 0x4a0960c21031571991dc21d0d32942da viu rfl) (bc (vc 0xd05110e1811c22854d765d vj1 rfl) (bc (vc 8091012091365095003 vgU350 rfl) (bc (vi rfl vkv) (bc (vc 0x590930cd35c3964db vit rfl) (bc (vc 0x590930cd35c3964db vkw rfl) (bc (vc 0x140570950ce11314d18f1d121925b29a2dd1480c60c500220b20c vkx rfl) (bc (vi rfl vgU364) (bc (vc 0xdb10415919a1d12132572952d43053463873dd2ca34d390 vjp rfl) (bc (vc 0x904a08c0cb1131541961d501905c0db09a3013423843c3 vjq rfl) vb))))))))))))))) vgSolved384
lemma vh8 : V 4095 3189 [15,240,290,580,1160] 8 := va (Q:=3189) (M:=4095) (A:=[15,240,290,580,1160]) (K:=8) (target:=3189) (ngoal:=906) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU389 : V 6123543 4788227 [23,94208,266241,532482,vd2] 8 := va (Q:=4788227) (M:=6123543) (A:=[23,94208,266241,532482,vd2]) (K:=8) (target:=4788227) (ngoal:=1335316) (m60:=vcr) (guard:=32) (binit:=32) (lanes:=[(5058579,8)]) (by decide +kernel) (bc (vc 0x208d0ce1031511941d3217 vch rfl) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU392 : V 5059795 4788419 [19,1216,77824,266305,4260880] 8 := va (Q:=4788419) (M:=5059795) (A:=[19,1216,77824,266305,4260880]) (K:=8) (target:=4788419) (ngoal:=271376) (m60:=vdb) (guard:=32) (binit:=32) (lanes:=[(5058579,8)]) (by decide +kernel) (bc (vc 0x504608d0ce0040511941d3217082003189 vch rfl) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU394 : V 6124992 4788672 [1472,94208,266304,1065216,4260864] 8 := va (Q:=4788672) (M:=6124992) (A:=[1472,94208,266304,1065216,4260864]) (K:=8) (target:=4788672) (ngoal:=1336320) (m60:=vax) (guard:=32) (binit:=32) (lanes:=[(5059776,8)]) (by decide +kernel) (bc (vc 0x1405308d0ce10b1511851c62171840821831c1188189 vch rfl) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vk2 : V 6125015 4788675 [23,1472,94208,266305,1065220,4260880] 10 := va (Q:=4788675) (M:=6125015) (A:=[23,1472,94208,266305,1065220,4260880]) (K:=10) (target:=4788675) (ngoal:=1336340) (m60:=vce) (guard:=vd3) (binit:=8788065) (lanes:=[(6030807,9),(6123543,9),(5059795,9),(6124992,9)]) (by decide +kernel) (bc (vc 0x30410d510415b1c52062572882dd48a4cc28948b613 vh8 rfl) (bc (vc 3664743375103191 vgU389 rfl) (bc (vi rfl vgU392) (bc (vi rfl vgU394) vb)))) (by decide +kernel)
lemma vgU397 : V 520222687 385946571 [31,1984,vfp,16781377,67125508,134251016,268502032] 9 := va (Q:=385946571) (M:=520222687) (A:=[31,1984,vfp,16781377,67125508,134251016,268502032]) (K:=9) (target:=385946571) (ngoal:=134276116) (m60:=0x7ffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vk3 : V vej vfm [27,vcj,vel,var,vc3,va1] 8 := va (Q:=vfm) (M:=vej) (A:=[27,vcj,vel,var,vc3,va1]) (K:=8) (target:=vfm) (ngoal:=136618000) (m60:=vc2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU399 : V 323826899 323555523 [19,1216,4980736,318767104,vct,vcg] 7 := va (Q:=323555523) (M:=323826899) (A:=[19,1216,4980736,318767104,vct,vcg]) (K:=7) (target:=323555523) (ngoal:=271376) (m60:=17592186044415) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU400 : V 443131546 306774666 [26,1664,6815744,436207616,vds,vcg] 7 := va (Q:=306774666) (M:=443131546) (A:=[26,1664,6815744,436207616,vds,vcg]) (K:=7) (target:=306774666) (ngoal:=136356880) (m60:=vex) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU401 : V 7190235 4788939 [27,1728,vcj,266305,2130440,4260880] 7 := va (Q:=4788939) (M:=7190235) (A:=[27,1728,vcj,266305,2130440,4260880]) (K:=7) (target:=4788939) (ngoal:=2401296) (m60:=vc2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU402 : V 392000960 390664640 [1472,6029312,385875968,va0,vdp,vdc] 7 := va (Q:=390664640) (M:=392000960) (A:=[1472,6029312,385875968,va0,vdp,vdc]) (K:=7) (target:=390664640) (ngoal:=1336320) (m60:=vht) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU403 : V 453097179 318837451 [27,1728,vel,16781377,134251016,268502032] 7 := va (Q:=318837451) (M:=453097179) (A:=[27,1728,vel,16781377,134251016,268502032]) (K:=7) (target:=318837451) (ngoal:=134259728) (m60:=vht) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU404 : V 2929355 529099 [11,704,vdr,266305,2130440] 6 := va (Q:=529099) (M:=2929355) (A:=[11,704,vdr,266305,2130440]) (K:=6) (target:=529099) (ngoal:=2400256) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU405 : V 3994560 529344 [960,3932160,266304,1065216,2130432] 6 := va (Q:=529344) (M:=3994560) (A:=[960,3932160,266304,1065216,2130432]) (K:=6) (target:=529344) (ngoal:=3465216) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU408 : V vd0 veg [1856,118784,vbc,va0,vdp,vdc] 8 := va (Q:=veg) (M:=vd0) (A:=[1856,118784,vbc,va0,vdp,vdc]) (K:=8) (target:=veg) (ngoal:=137675776) (m60:=vce) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU411 : V 374957462 373883266 [22,1408,90112,369098752,34087042,vcg] 7 := va (Q:=373883266) (M:=374957462) (A:=[22,1408,90112,369098752,34087042,vcg]) (K:=7) (target:=373883266) (ngoal:=1074196) (m60:=vex) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU414 : V 204522252 67109640 [12,768,49152,3145728,68174084] 6 := va (Q:=67109640) (M:=204522252) (A:=[12,768,49152,3145728,68174084]) (K:=6) (target:=67109640) (ngoal:=137412612) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU416 : V 520095680 385876928 [1984,16777280,33554560,67109120,268436480] 6 := va (Q:=385876928) (M:=520095680) (A:=[1984,16777280,33554560,67109120,268436480]) (K:=6) (target:=385876928) (ngoal:=134218752) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU418 : V 520093727 385875979 [31,16777217,33554434,67108868,268435472] 6 := va (Q:=385875979) (M:=520093727) (A:=[31,16777217,33554434,67108868,268435472]) (K:=6) (target:=385875979) (ngoal:=134217748) (m60:=2097151) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU420 : V 374956054 373882882 [90112,5767168,369098752,vdj,va8] 6 := va (Q:=373882882) (M:=374956054) (A:=[90112,5767168,369098752,vdj,va8]) (K:=6) (target:=373882882) (ngoal:=1073172) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU422 : V vgf 83890185 [13,53248,3407872,var,va8] 6 := va (Q:=83890185) (M:=vgf) (A:=[13,53248,3407872,var,va8]) (K:=6) (target:=83890185) (ngoal:=137674756) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU425 : V 494143296 vg2 [1856,vbc,17039424,68157696,vg6] 6 := va (Q:=vg2) (M:=494143296) (A:=[1856,vbc,17039424,68157696,vg6]) (K:=6) (target:=vg2) (ngoal:=137626624) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU428 : V 7987230 4784138 [30,7864320,vd2,2129928,4259856] 6 := va (Q:=4784138) (M:=7987230) (A:=[30,7864320,vd2,2129928,4259856]) (K:=6) (target:=4784138) (ngoal:=3203092) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU430 : V 4095 1890 [7,56,448,658,1316] 6 := va (Q:=1890) (M:=4095) (A:=[7,56,448,658,1316]) (K:=6) (target:=1890) (ngoal:=2205) (m60:=vcr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
def vh1 : vbt := (.branch 186 (.branch 93 (.branch 31 (.leaf (28384,4,[224,3584,9280,18560])) (.branch 62 (.leaf (3808,4,[1088,2176,3584])) (.leaf (28384,5,[3584,3808,9280,18560])))) (.branch 124 (.leaf (2827,4,[257,2056,2816])) (.branch 155 (.leaf (2992,4,[272,2176,2816])) (.leaf (23307,4,[2816,4363,18440]))))) (.branch 279 (.branch 217 (.leaf (3855,5,[257,1028,2056,3840])) (.branch 248 (.leaf (4080,5,[272,1088,2176,3840])) (.leaf (28384,4,[224,3584,9280,20096])))) (.branch 341 (.branch 310 (.leaf (3808,4,[224,1088,2176])) (.leaf (23472,6,[176,2992,4368,18560]))) (.branch 372 (.leaf (22784,3,[2304,4352])) (.leaf (2992,4,[176,272,2176]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK435 : vbf 65535 6771 vh1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma viv : V 65535 6771 vgA1 9 := vk (Q:=6771) (M:=65535) (A:=vgA1) (K:=9) (target:=6771) (ngoal:=58764) (m60:=vdi) (guard:=2233928386592) (binit:=2443358906530) (lanes:=[(56251,7),(61166,7),(65295,7),(65520,7),(37683,6),(46855,6),(46960,6)]) (vaa (vb0 vh1) vgTreeOK435) (by decide +kernel) (bc (vc 0x70590940d310915b0041d510b25d1062d730a36d3963dc00302b1ef3812f13cc30838d vgU425 rfl) (bc (vc 0x1705b08f0d510915918d1d310625a28e2d41ab29009629c1c32ed0ef1cb0311042470411cc245242 vj3 rfl) (bc (vc 0x170540950d610714112b1ef2052422832c431134f35030926d2862c82b124c vgU428 rfl) (bc (vc 0x1004f09c0ef10914b1861c31081852c23073442c141d4974ee5114b16ab31351b50db0e vgU430 rfl) (bc (vc 0xd0510ab0c50d915d1891932572952c600736d3af3cb0314ca3d43cc0c33c43c1 vl5 rfl) (bc (vc 0xd05108f0dc12b16e1b11cb2132571d52d434336f3c50462192ca1dd5422070c80d63c4b0e3ed3c9 vji rfl) (bc (vc 0x130550970db10d1471411c220f2492832d411134526f3cb3463592ca1dd3cc36b0f11ed3441ce3c8 vln rfl) vb))))))) (by decide +kernel)
def vhp : vac := (0x1000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001,0x5d55c00160165806c001b79e71e0175d55c01c71400004c001301a00068001459600051450001861800061a68001d7c078071e00068001a0130004d14510110114404405805806db65b00001459638000038001459638030e39a00001a58051600059458045145100045144068061a00069868071c71c01e79c78000f34f3ce38c38e51451401659458078071e79e01c01e38e00038e00c38e78071e78001c71c68001a00001c01c00e30e39e01c01e5805165804c04c000051401e01c78001e71e0006806800165160006d901b01a60069b00001b50051400001450078070079e00001e01b65b00e00000e01a61a01a00001a,0x5c000000058004000100001e0000005c000700000004000100800020000059600000050000060000001a0000007c000001e00000001a0000004c000001100000044000058000001b00000001610000010000001600000038800000800001600000058000001100000044000001a00000068000001c00000078000104f3c000038e00001400000058000001e78000001e00000038000000e00000078000001c00001a00000001c00000e38000001e00000058004004000001400000078000410400020020000410400004100100820020100001b00001400000050000000078000001e00104100000000e00820800000001a,0x155c00000165802000081041040001c51c010410000040001001000040000410400001450000820800020820000410010010400020000800100004044000001040040010010001b00000000410420000020000058000000e39000001000051600010410001100000041040020020800020820000030c00000c38000410410038000000010400000418010010410400400400e00000000038e00001e00000070020000800000400400410410000c00e000016000400400000410004004100008208000400400010410000208008010400408000008100104000004100100100104000004008208004000004010410008000008,0x410400040041004000102082080005c00001c10400004c000001a00000001041000010410001041000041040000514020020800040001001000041141001001100000040040020820800001041038000000000410410010411a0000001001040005904004504100004400006804100006904001041040041041000082083c410410410410400410410020020878c00c00c10400010400410400030e38000410440001000000c00c0082083840040040001061804c000000000000800820001041000068000001600000041001001a00001000001050000000000000020020020800000801041000800000801a000010000010,0x1041000160104006c000041e41000104104000000000000000000000000001041600000000001860000061a00000d34038030e0000000000000000000000000000000000000006d041000001400000000000001041020020e38000000040041000000000000000000000000000000000000000020820800820820000f00000820820e41441001059040040041041001001020800038800820810010410000c30c00000000000000000e00000800800810010410000000000000001401450001e0000000000000160160006c000001a00068000000000000000000000040040041000001001b00000000000001a01a000000000,0x41040000000000000000079e4100041041000000000000000000000000000000000000000000000000000000000104007800000000000000000000000000000000000000000006d145100000000000000000000000038000000000000000000000000000000000000000000000000000000000041c41001079040000000000e00000000000000000000078000001e00000000000000e00000020020820000000000000000000000000000000000000000000000000000000000001e00000001e01e0000000000000000006c001b00000000000000000000000000000078000078000000001b01b000000000000000000000000,0x60000001000000050000001800000060000001000000040000001000000050000001400000050000001400000060000001800000040000001000000040000001000000040000001c00000050000001000000050000001400000040000001400000040000001000000040000001000000040000001800000060000001c00000060000001400000050000001c00000070000001400000050000001c00000060000001000000050000001400000060000001800000040000000c00000070000001c00000040000001800000070000001800000040000001000000030000001c00000050000001c0000004000000180000004)
def vfx : Nat → List W → Nat := vbl (va7 29) vhp
def ve4 : vbt := vbp 30 65 7 vhp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK438 : vbf 528349151 390665163 ve4 = true := by decide +kernel
abbrev vgP438 : List (Nat × Nat) := [(520222687,10),(vej,9),(323826899,8),(443131546,8),(7190235,8),(392000960,8),(453097179,8),(2929355,7),(3994560,7),(5858710,9),(vgc,9),(511305600,9),(95703,8),(vg3,8),(528347136,8),(8253440,7),(51130563,7),(306783378,7),(1864135,7),(3993615,7),(374957462,10),(vge,10),(vfo,10)]
abbrev vjh := vbw 528349151 390665163 12 [31,1984,vd1,vfp,vct,68174084,vds,vcg] vgP438
abbrev vhj := vbx 528349151 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820 12 vjh
abbrev vhs := vae (va9 ve4 vfx) 528349151 390665163 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck438_0 : ((vhj.drop 0).take 5).all vhs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck438_1 : ((vhj.drop 5).take 5).all vhs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck438_2 : (vhj.drop 10).all vhs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved438 : vjh.all (vae (va9 ve4 vfx) 528349151 390665163 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820 12) = true := veb (va9 ve4 vfx) 528349151 390665163 137683988 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820 9 vjh (by decide +kernel) (vu (xs:=vhj) (p:=vhs) (d:=0) vgCheck438_0 (vu (xs:=vhj) (p:=vhs) (d:=5) vgCheck438_1 vgCheck438_2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk4 : V 528349151 390665163 [31,1984,vd1,vfp,vct,68174084,vds,vcg] 12 := vk (Q:=390665163) (M:=528349151) (A:=[31,1984,vd1,vfp,vct,68174084,vds,vcg]) (K:=12) (target:=390665163) (ngoal:=137683988) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=0x20820820820820820820820820820820820) (binit:=0x228a29659659649248e38e59649249248e2) (lanes:=[(520222687,10),(vej,9),(323826899,8),(443131546,8),(7190235,8),(392000960,8),(453097179,8),(2929355,7),(3994560,7),(5858710,9),(vgc,9),(511305600,9),(95703,8),(vg3,8),(528347136,8),(8253440,7),(51130563,7),(306783378,7),(1864135,7),(3993615,7),(374957462,10),(vge,10),(vfo,10)]) (vaa vfx vgTreeOK438) (by decide +kernel) (bc (vi rfl vgU397) (bc (vi rfl vk3) (bc (vi rfl vgU399) (bc (vi rfl vgU400) (bc (vi rfl vgU401) (bc (vi rfl vgU402) (bc (vi rfl vgU403) (bc (vi rfl vgU404) (bc (vi rfl vgU405) (bc (vc 0xf0490810db1021511901ca1031dd2842dc34c10711a1484cb505586514517355 vjy rfl) (bc (vc 482245124363 vk3 rfl) (bc (vc 0x18819d21125731435c39039620a48e31b50f61a vgU408 rfl) (bc (vc 0x140570950d111619a1dd21b29c302345383 vkf rfl) (bc (vc 0x1d0570850d108b1c120409031b3553834d935c04d4da vgU411 rfl) (bc (vc 0x1a08e0d419d21725130409c39039648331b50f601 vko rfl) (bc (vc 0x930cd21725135c3903964db50f vgU414 rfl) (bc (vc 0x705900801a20224d29335c4dd01b vgU416 rfl) (bc (vc 0x1705b08b0d11031dd35c4d9048 vgU418 rfl) (bc (vc 0x1405709511319a1dd21b302345383401 vgU420 rfl) (bc (vc 0x590930cd35c3964db vgU422 rfl) (bc (vc 0x805b08f0c910301d0d128531735c2904da50e302614 vl4 rfl) (bc (vc 0x1704a08b0cc10915a19b1dc11d0540950d631135038e viv rfl) (bc (vc 0x201a08e0d430409c39039648331b50f601 vjj rfl) vb))))))))))))))))))))))) vgSolved438
set_option maxRecDepth 10000 in
lemma vk5 : V 5059776 4788416 [77824,266304,4260864,4980736] 7 := vc 0x1405308d0ce10b1511c91d71080810c3142144 vch rfl
set_option maxRecDepth 10000 in
lemma vgU447 : V 7190208 4788928 [110592,vcj,266304,2130432,4260864] 8 := va (Q:=4788928) (M:=7190208) (A:=[110592,vcj,266304,2130432,4260864]) (K:=8) (target:=4788928) (ngoal:=2401280) (m60:=vax) (guard:=32) (binit:=32) (lanes:=[(5059776,8)]) (by decide +kernel) (bc (vi rfl vk5) vb) (by decide +kernel)
def vh2 : vbt := (.branch 434 (.branch 217 (.branch 93 (.branch 31 (.leaf (402654720,3,[268436480,402653184])) (.branch 62 (.leaf (6292992,3,[4195328,6291456])) (.leaf (99840,3,[66560,98304])))) (.branch 155 (.branch 124 (.leaf (408946176,4,[6291456,vg6,402653184])) (.leaf (402753024,4,[98304,vfd,402653184]))) (.branch 186 (.leaf (436209152,4,[268436480,402654720,436207616])) (.leaf (6817280,4,[4195328,6292992,6815744]))))) (.branch 310 (.branch 248 (.leaf (108032,3,[66560,106496])) (.branch 279 (.leaf (4457536,3,[262208,4456448])) (.leaf (798720,3,[12288,266240])))) (.branch 372 (.branch 341 (.leaf (6391296,4,[98304,4260864,6291456])) (.leaf (409044480,5,[98304,6291456,vdc,402653184]))) (.branch 403 (.leaf (443024896,5,[6815744,vg6,408946176,436207616])) (.leaf (4457536,3,[4195328,4456448])))))) (.branch 651 (.branch 527 (.branch 465 (.leaf (798720,3,[266240,786432])) (.branch 496 (.leaf (2928640,4,[266240,2129920,vdr])) (.leaf (436315648,5,[1536,106496,vfj,vfd])))) (.branch 589 (.branch 558 (.leaf (289670208,4,[4456448,vg6,285212672])) (.leaf (460064320,7,[vcj,vgk,vg6,289670208,vel]))) (.branch 620 (.leaf (443024896,5,[6815744,6817280,vgk,vg6])) (.leaf (408946176,5,[6291456,6292992,vgk,vg6]))))) (.branch 775 (.branch 713 (.branch 682 (.leaf (2929216,6,[266304,2130432,vdr,2928640])) (.leaf (436315648,6,[106496,vfj,167813632,436207616]))) (.branch 744 (.leaf (vfc,4,[12288,786432,vb6])) (.leaf (187433536,5,[2621952,vdr,vgk])))) (.branch 837 (.branch 806 (.leaf (436315648,4,[1536,134324736,vfd])) (.leaf (436315648,6,[106496,108032,vfj,vfd]))) (.branch 868 (.leaf (436315648,5,[134324736,vfd,268542976,436207616])) (.leaf (436315648,5,[106496,vfd,301990912,436207616])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK448 : vbf vgc vgd vh2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma viw : V vgc vgd [110592,vcj,vel,va0,vc1,vdc] 10 := vk (Q:=vgd) (M:=vgc) (A:=[110592,vcj,vel,va0,vc1,vdc]) (K:=10) (target:=vgd) (ngoal:=136619008) (m60:=vc2) (guard:=vhu) (binit:=147578876995746) (lanes:=[(5059776,8),(187478720,8),(443131520,8),(453097152,8),(460064448,8),(6923904,7),(436315776,7),(7190208,9)]) (vaa (vb0 vh2) vgTreeOK448) (by decide +kernel) (bc (vi rfl vk5) (bc (vc 0x130510900cd10e14f18a1cc21518b19b1dd15c08605a0074c8216594601 vgh rfl) (bc (vc 0x1911dd20825735c3d618a4904d950e65b vgU1 rfl) (bc (vc 0xd05908e0d111015d1cc21a24928829b08a1030c210b11c106 vis rfl) (bc (vc 0xf0570950cd1111531cc21b24928829d0da01c1191414ca09610410b vgU5 rfl) (bc (vc 0x1911dd25735c3d618a4904d9 vie rfl) (bc (vc 0x18819d25735c3d640a48e61a vie rfl) (bc (vi rfl vgU447) vb)))))))) (by decide +kernel)
lemma vk6 : V 4095 139 [7,56,448,585,1316] 6 := va (Q:=139) (M:=4095) (A:=[7,56,448,585,1316]) (K:=6) (target:=139) (ngoal:=3956) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vk7 : V 4095 163 vgA8 6 := va (Q:=163) (M:=4095) (A:=vgA8) (K:=6) (target:=163) (ngoal:=3932) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vk8 : V 65535 2707 vgA1 9 := va (Q:=2707) (M:=65535) (A:=vgA1) (K:=9) (target:=2707) (ngoal:=62828) (m60:=vc2) (guard:=vd3) (binit:=9054369) (lanes:=[(56251,8),(46967,7),(61166,7),(65295,7)]) (by decide +kernel) (bc (vc 0x304a00e0c71011490d41c514404b0552c83022ed3863cc4ab3ae32f5b14973cf3cd vh7 rfl) (bc (vc 0xce1041451861d12072482892d730a3af3cc31449532b4ad3f148f vk6 rfl) (bc (vc 0x170480890c71111450c604408e2422832c132f38a3cc3944953ab4ad3f138d48f vk6 rfl) (bc (vc 0x10d14e18f1d12052462872c83cc3d74ab4ed52f3f1 vk7 rfl) vb)))) (by decide +kernel)
lemma vgU461 : V 255 89 [7,56,18,100] 6 := va (Q:=89) (M:=255) (A:=[7,56,18,100]) (K:=6) (target:=89) (ngoal:=166) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU463 : V 255 117 [3,12,48,106] 5 := va (Q:=117) (M:=255) (A:=[3,12,48,106]) (K:=5) (target:=117) (ngoal:=138) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vh9 : V 2047 857 [7,56,448,146,804] 8 := va (Q:=857) (M:=2047) (A:=[7,56,448,146,804]) (K:=8) (target:=857) (ngoal:=1190) (m60:=1073741823) (guard:=2080) (binit:=2209) (lanes:=[(1599,7),(1901,6)]) (by decide +kernel) (bc (vc 0x1941d521724728826f2b1 vgU461 rfl) (bc (vc 0x710820c31091441851d51862472884ef59458a vgU463 rfl) vb)) (by decide +kernel)
lemma vgU490 : V 32767 2949 vgAd 8 := va (Q:=2949) (M:=32767) (A:=vgAd) (K:=8) (target:=2949) (ngoal:=29818) (m60:=vex) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU492 : V 65535 2842 vgA2 8 := va (Q:=2842) (M:=65535) (A:=vgA2) (K:=8) (target:=2842) (ngoal:=62693) (m60:=vc2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU496 : V 65535 3865 vgA2 8 := va (Q:=3865) (M:=65535) (A:=vgA2) (K:=8) (target:=3865) (ngoal:=61670) (m60:=vce) (guard:=2080) (binit:=2145) (lanes:=[(57287,7),(64950,7)]) (by decide +kernel) (bc (vc 0xd04f08e0c71011480d315521425929b2da1100a605611c4170c621d0c20cb2442ed26f10c231905089983267 vj3 rfl) (bc (vc 0x1b0430470d710114504e1c420825a2822c630a28938b3cc42b4af4dd50f51132d3d43f190d955993 vk7 rfl) vb)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU498 : V v3 47221 vjz 10 := va (Q:=47221) (M:=v3) (A:=vjz) (K:=10) (target:=47221) (ngoal:=1001354) (m60:=0x7ffffffffffffffffffffffff) (guard:=vd3) (binit:=8788065) (lanes:=[(782591,9),(917263,9),(1044206,9),(1031099,9)]) (by decide +kernel) (bc (vc 0xb0450820c808a14418114722d09b1502d730c34638334940e44d4a74cf53145a61546b4d16d971391d95291c4e5 vlx rfl) (bc (vc 0x11115a19b1dc2052462872c830934a38b3cc46648e4cf4a54f172749d vgU490 rfl) (bc (vc 0x110410820c31311441851c62262472882c931a34a38b3cc38d44e48f4d04a569c6a771b49d4d2 vgU492 rfl) (bc (vc 0xa70c310414519a1c62072482b12c930a34b39c3cc40d44e48f4d04e54a67114dd4924d3 vgU496 rfl) vb)))) (by decide +kernel)
lemma vjr : V 1023 551 [67,140,304,21,42] 7 := va (Q:=551) (M:=1023) (A:=[67,140,304,21,42]) (K:=7) (target:=551) (ngoal:=472) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU507 : V 511 299 [71,184,9,18,36] 5 := va (Q:=299) (M:=511) (A:=[71,184,9,18,36]) (K:=5) (target:=299) (ngoal:=212) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU509 : V 8191 4523 [519,1080,2496,73,146,292] 9 := va (Q:=4523) (M:=8191) (A:=[519,1080,2496,73,146,292]) (K:=9) (target:=4523) (ngoal:=3668) (m60:=4398046511103) (guard:=vd3) (binit:=9312353) (lanes:=[(7899,8),(8045,8),(8118,8),(5695,6)]) (by decide +kernel) (bc (vc 0x930c31041511851c62172472882c930a34d2943652a72e8371 vjr rfl) (bc (vc 0x30510041131421851d72062482872c930a34d2d42a52e73682b12cb34c vjr rfl) (bc (vc 0x110430440571931c12022482892c730a34d3542e53672a82f134b34c vjr rfl) (bc (vc 0x1931d42172472882e83092652a7331 vgU507 rfl) vb)))) (by decide +kernel)
lemma vgU516 : V 4095 2981 vgAc 7 := va (Q:=2981) (M:=4095) (A:=vgAc) (K:=7) (target:=2981) (ngoal:=1114) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU518 : V 65535 47898 vgA2 9 := va (Q:=47898) (M:=65535) (A:=vgA2) (K:=9) (target:=47898) (ngoal:=17637) (m60:=vce) (guard:=vd3) (binit:=8788065) (lanes:=[(48703,8),(57287,8),(64365,8),(64950,8)]) (by decide +kernel) (bc (vc 0x1951d62172472882c930a34b3a83cc31b35c3dd3253663f1 vgU5 rfl) (bc (vc 0xdd1251681841c52062472882c930a36638b3cc51b55c59559633138d3cf vky rfl) (bc (vc 0x680820c31261441851d620624729c2c830934a38b3cc51b3dd5955a53973f138d vjo rfl) (bc (vc 0x260410820e51031441951c520625b2872c830934a38b3cc39c55d5963683973b13ce3cf vgU516 rfl) vb)))) (by decide +kernel)
lemma vgU525 : V 1023 933 [67,140,304,21,42] 6 := va (Q:=933) (M:=1023) (A:=[67,140,304,21,42]) (K:=6) (target:=933) (ngoal:=90) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU528 : V 65535 60187 vgA2 9 := va (Q:=60187) (M:=65535) (A:=vgA2) (K:=9) (target:=60187) (ngoal:=5348) (m60:=vc2) (guard:=vfb) (binit:=37086701665) (lanes:=[(48703,8),(63195,8),(48182,7),(54979,7),(61805,7),(61432,7)]) (by decide +kernel) (bc (vc 0x18e1d02112472882c930a30b3a730c31d6656e633164d6da vis rfl) (bc (vc 0x509014e1861c321124b2e730838930c39d6656e63b164d6da6cf vis rfl) (bc (vc 0x3104a0960ef10715310e1d021105a2d731c1193a71dd2262c810406530504d22e201049 vie rfl) (bc (vc 0x704a0900ef13114e0131d621105929c2c930b16639709d2da0061c33880442c130538c90d3ae98f9a5067 vie rfl) (bc (vc 0x4b0820c31311441851d020625a21c2dd30734838934a42736639190d365 vgU525 rfl) (bc (vc 0x2604e0900c11021431841c52062472882c932528a38b41d6676d16f139a viu rfl) vb)))))) (by decide +kernel)
lemma vgU531 : V 65535 64282 vgA2 8 := va (Q:=64282) (M:=65535) (A:=vgA2) (K:=8) (target:=64282) (ngoal:=1253) (m60:=vc2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU536 : V 32767 31623 vgAd 7 := va (Q:=31623) (M:=32767) (A:=vgAd) (K:=7) (target:=31623) (ngoal:=1144) (m60:=vjb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vjs : V 65535 65305 vgA2 7 := va (Q:=65305) (M:=65535) (A:=vgA2) (K:=7) (target:=65305) (ngoal:=230) (m60:=vht) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU542 : V v3 1030261 vjz 10 := va (Q:=1030261) (M:=v3) (A:=vjz) (K:=10) (target:=1030261) (ngoal:=18314) (m60:=0x7ffffffffffffffffffffff) (guard:=vhu) (binit:=156373896276129) (lanes:=[(1044206,9),(778478,8),(882439,8),(912910,8),(983024,8),(1031099,8),(908557,7),(974288,7)]) (by decide +kernel) (bc (vc 0x1b0410820c31151441851c62132472882c931934a38b3cc40d44e3cf4d045745d4254e66e84714d2 vgU531 rfl) (bc (vc 0x250410820c311b1441851c62132552962d73193473883c940a44b3e84cc41d45c4f144f410451952 vgU5 rfl) (bc (vc 0x4708408e11315506b1ed2032492862d73022483853dd40a46638b4cc39955457138d69c6969119cf9e5 vgh rfl) (bc (vc 0x2508611b0a81a61d62132412852c331934938b3ca40845c3474cc41d5b138e44f4104d7 vjo rfl) (bc (vc 0x1605b09c0d31011421831c42052462872c830934a38b3cc42544d3ce4cf51945745d5263e84f1450512 vgU536 rfl) (bc (vc 0x930c31041451991c62072482962c930a34b39c3cc40d44e40f4d051745545d4e56a64284714d16924db vjs rfl) (bc (vc 0x670820c311a15d18e1d02042552852c630731b38838940a46548b4cc42655c5b160d49954f4d64574124e84d1 viu rfl) (bc (vc 0x1c06708e0d010115d1821c32042552852c63071db38842544a48b4cc46655a5b160d5593934d64174e84d1 viu rfl) vb)))))))) (by decide +kernel)
lemma vgU547 : V 4095 346 [7,56,448,658,1316] 6 := va (Q:=346) (M:=4095) (A:=[7,56,448,658,1316]) (K:=6) (target:=346) (ngoal:=3749) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vk9 : V 32767 2711 vgAd 9 := va (Q:=2711) (M:=32767) (A:=vgAd) (K:=9) (target:=2711) (ngoal:=30056) (m60:=veh) (guard:=vd3) (binit:=9054369) (lanes:=[(31675,8),(30583,7),(32221,7),(32494,7)]) (by decide +kernel) (bc (vc 0x4304d14714e2962cb38c4ab4ee3af5b198f997 vh7 rfl) (bc (vc 0x1904108d0c811b14318f0d121c2442902c62d335519625d2eb4ed34a1af5b104505722534720c989994 vfg rfl) (bc (vc 0x6d08408508d14e1901d12132542962d714f15519b1dc24c27192f982 vip rfl) (bc (vc 0x2e0450820c808d1830c90d32442812c72ca34b38c3db41c39439d54e5b13d74103919169af vgU547 rfl) vb)))) (by decide +kernel)
lemma vgU555 : V 65535 24491 vgA9 8 := va (Q:=24491) (M:=65535) (A:=vgA9) (K:=8) (target:=24491) (ngoal:=41044) (m60:=vht) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU557 : V 65535 23395 vgA9 8 := va (Q:=23395) (M:=65535) (A:=vgA9) (K:=8) (target:=23395) (ngoal:=42140) (m60:=vce) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU561 : V 4095 1529 [259,524,1216,85,170] 6 := va (Q:=1529) (M:=4095) (A:=[259,524,1216,85,170]) (K:=6) (target:=1529) (ngoal:=2566) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU563 : V 32767 5693 vgA7 6 := va (Q:=5693) (M:=32767) (A:=vgA7) (K:=6) (target:=5693) (ngoal:=27074) (m60:=veh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU565 : V 65535 22159 vgA9 6 := va (Q:=22159) (M:=65535) (A:=vgA9) (K:=6) (target:=22159) (ngoal:=43376) (m60:=vce) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU568 : V 511 253 [67,176,21,42] 5 := va (Q:=253) (M:=511) (A:=[67,176,21,42]) (K:=5) (target:=253) (ngoal:=258) (m60:=16383) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
def vh3 : vbt := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (2313,3,[9,2056])) (.leaf (816,3,[48,544]))) (.branch 93 (.leaf (39177,4,[9,34824,36864])) (.leaf (131888,4,[544,816,131120])))) (.branch 186 (.branch 155 (.leaf (3084,3,[12,2056])) (.leaf (376844,4,[16388,32776,65548]))) (.branch 217 (.leaf (13104,4,[48,8736,12288])) (.branch 248 (.leaf (204,3,[12,136])) (.leaf (406320,5,[8736,13104,131120,274432])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (2457,4,[9,144,2184])) (.leaf (196744,3,[136,65544]))) (.branch 372 (.leaf (819,4,[3,48,546])) (.leaf (423792,6,[8736,13104,17472,131184,290816])))) (.branch 465 (.branch 434 (.leaf (2730,4,[10,160,2184])) (.leaf (196744,3,[136,65544,131208]))) (.branch 496 (.leaf (423792,6,[4368,8736,26208,131184,290816])) (.branch 527 (.leaf (199338,6,[546,2730,65546,131232])) (.leaf (489335,6,[4369,17476,74279,131184,290816]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (196761,4,[17,136,65545,131224])) (.leaf (199065,6,[273,2184,131216,196761]))) (.branch 651 (.leaf (43690,4,[10,160,34952])) (.leaf (41130,4,[10,160,32904])))) (.branch 744 (.branch 713 (.leaf (498073,7,[4369,34952,65545,131216,430224])) (.leaf (199611,6,[2184,65819,66091,131248]))) (.branch 775 (.leaf (199065,5,[2184,65545,65817,131216])) (.branch 806 (.leaf (49164,3,[12,32776])) (.leaf (199338,5,[2184,65546,66090,196778])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (170,3,[10,136])) (.leaf (2730,4,[10,170,2184]))) (.branch 930 (.leaf (199338,5,[2184,2730,65546,196778])) (.leaf (199338,5,[2184,65546,131746,196778])))) (.branch 1023 (.branch 992 (.leaf (379916,5,[34824,52236,65548,313352])) (.leaf (199065,5,[273,2184,67721,131216,196761]))) (.branch 1054 (.leaf (199065,6,[273,2184,65545,67849])) (.branch 1085 (.leaf (199065,5,[273,2184,65545,131216])) (.leaf (199065,5,[273,2184,131216,133520]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK571 : vbf v3 375447 vh3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vla : V v3 375447 [65551,131312,323584,4369,8738,17476,34952] 10 := vk (Q:=375447) (M:=v3) (A:=[65551,131312,323584,4369,8738,17476,34952]) (K:=10) (target:=375447) (ngoal:=673128) (m60:=0xffffffffffffffffffffffff) (guard:=585610922974906400) (binit:=658812218536241249) (lanes:=[(1031099,9),(1044206,9),(723899,8),(1039837,8),(912910,7),(983024,7),(1013623,7),(723353,6),(895498,6),(904204,6)]) (vaa (vb0 vh3) vgTreeOK571) (by decide +kernel) (bc (vc 0xa50c31041451b11c62072482962c930a34b39c3cc40d44e48f4d045a59d6274514a9593454612 vgU555 rfl) (bc (vc 0x270410820c31251441851c62132472882c931934a38b3cc40d44e3cf4d055c59d431651569594456592 vgU557 rfl) (bc (vc 0x50480910c714415004324b2562ca35a38e1590464424a94cc4ef5b146739b3a56cf71c4abb57 vjk rfl) (bc (vc 0x650820c31041671851c62072542882c930a35a38b3cc40d44e48f41055c59d631451569593456592 vkk rfl) (bc (vc 0x1404808408210d15c19009121324b2c91193473833413864562c534c4695b165771a91d9929a5 vgU561 rfl) (bc (vc 0x1a0530940d610b14218818520c24318918630a3413873c442544e38d51051b59c62d45952b5b1415992a11 vgU563 rfl) (bc (vc 0xe71041451861d12072482892d730a34b38c3dd44e48f4d055a49c6255714a94d3614616 vgU565 rfl) (bc (vc 0x110590880c50cd14e1831812102542892c42c215a38728639745346925624b38c39c25d26b92f9929b1267 vjm rfl) (bc (vc 0x1a0410970c210d14e1901d12132432962c411914539c1861c74672084c924c25d265269271 vgU568 rfl) (bc (vc 0x80530910c50cd1411832542902c42d934738e28239d46729a25c54b58c59624f26b92fa31269 vjl rfl) vb)))))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vlb : V 32767 2711 vgAe 9 := va (Q:=2711) (M:=32767) (A:=vgAe) (K:=9) (target:=2711) (ngoal:=30056) (m60:=veh) (guard:=vd3) (binit:=9050209) (lanes:=[(31675,8),(32221,8),(32494,8),(30583,7)]) (by decide +kernel) (bc (vc 0xa04b0ab0c91031441a81c11470552c530234638c3d340d3e74ee4174313ce3cf3ef4d04d1 vh7 rfl) (bc (vc 0x60550890c310400e1c12542882c230a38c4174ad32b38d43198f9d14a8 vj2 rfl) (bc (vc 0x150460890c31140451881820ce2442872c130b38c4174ad32b38d43198f9d19a84a7 vj2 rfl) (bc (vc 0x1905a09b0c610d0ce18f1d12132542952c91100d619c10a1c52c21ed2830cb5b10042c79889ef vj3 rfl) vb)))) (by decide +kernel)
lemma vgU599 : V 32767 31111 vgAe 8 := va (Q:=31111) (M:=32767) (A:=vgAe) (K:=8) (target:=31111) (ngoal:=1656) (m60:=vex) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU601 : V 32767 31623 vgAe 8 := va (Q:=31623) (M:=32767) (A:=vgAe) (K:=8) (target:=31623) (ngoal:=1144) (m60:=vjb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU603 : V 65535 65379 vgAa 8 := va (Q:=65379) (M:=65535) (A:=vgAa) (K:=8) (target:=65379) (ngoal:=156) (m60:=281474976710655) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU605 : V 65535 64355 vgAa 8 := va (Q:=64355) (M:=65535) (A:=vgAa) (K:=8) (target:=64355) (ngoal:=1180) (m60:=vht) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU607 : V 65535 64291 vgAa 8 := va (Q:=64291) (M:=65535) (A:=vgAa) (K:=8) (target:=64291) (ngoal:=1244) (m60:=vc2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU610 : V v3 1030535 [65776,134912,323584,4369,8738,17476,34952] 10 := va (Q:=1030535) (M:=v3) (A:=[65776,134912,323584,4369,8738,17476,34952]) (K:=10) (target:=1030535) (ngoal:=18040) (m60:=0x7ffffffffffffffffffffff) (guard:=vfb) (binit:=37069658209) (lanes:=[(724991,9),(913663,9),(1031099,9),(1039837,9),(1044206,9),(724445,8)]) (by decide +kernel) (bc (vc 0x31a35b39c3dd40d44e4a94cf4274684f1 vgU599 rfl) (bc (vc 0x2142552962d730934a38b3cc40d46848e40f49b41c3dd6674a9431651 vgU601 rfl) (bc (vc 0x9a0c31041451b11c62072482962c930a34b39c3cc40d44e48f4d051b46859d427529491594495 vgU603 rfl) (bc (vc 0x570820c31041691851c62072552882c930a35b38b3cc40d44e48f4d041c5684dd667471656652 vgU605 rfl) (bc (vc 0x160410820c31281441851c62142472882c931a34a38b3cc40d44e48f51c4a959d4276b1511595 vgU607 rfl) (bc (vc 0x70540890c810114f1030c21042552862c531a35c2963d740a44b4a940e4513f169046671b927468 vgU5 rfl) vb)))))) (by decide +kernel)
lemma vgU621 : V 65535 427 vgA4 6 := va (Q:=427) (M:=65535) (A:=vgA4) (K:=6) (target:=427) (ngoal:=65108) (m60:=vc2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vjt : V 65535 501 vgA4 6 := va (Q:=501) (M:=65535) (A:=vgA4) (K:=6) (target:=501) (ngoal:=65034) (m60:=vce) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgt : V 4095 57 [67,140,304,533,1066] 4 := va (Q:=57) (M:=4095) (A:=[67,140,304,533,1066]) (K:=4) (target:=57) (ngoal:=4038) (m60:=vdb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgu : V 4095 185 [15,240,273,546,1160] 4 := va (Q:=185) (M:=4095) (A:=[15,240,273,546,1160]) (K:=4) (target:=185) (ngoal:=3910) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgi : V 511 44 [7,56,73,164] 3 := va (Q:=44) (M:=511) (A:=[7,56,73,164]) (K:=3) (target:=44) (ngoal:=467) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
def vh4 : vbt := (.branch 434 (.branch 217 (.branch 93 (.branch 31 (.leaf (437296,3,[35840,140336,264224])) (.branch 62 (.leaf (379712,3,[35328,82752,264448])) (.leaf (247488,3,[34304,82624,132224])))) (.branch 155 (.branch 124 (.leaf (418224,3,[16768,139440,262432])) (.leaf (433158,3,[35840,132098,268294]))) (.branch 186 (.leaf (239128,3,[34304,66056,140312])) (.leaf (414086,3,[16768,131202,266502]))))) (.branch 310 (.branch 248 (.leaf (367109,3,[35328,66049,268293])) (.branch 279 (.leaf (352616,3,[8232,82248,262432])) (.leaf (217283,3,[4099,82113,131202])))) (.branch 372 (.branch 341 (.leaf (340013,3,[8232,65545,266277])) (.leaf (208923,3,[4099,65545,139290]))) (.branch 403 (.leaf (511936,4,[36352,82880,132224,264448])) (.leaf (503352,4,[36352,66056,140344,264224])))))) (.branch 651 (.branch 527 (.branch 465 (.leaf (352616,3,[8232,65608,82248,262432])) (.branch 496 (.leaf (217283,3,[4099,65601,82113,131202])) (.leaf (418224,3,[8240,16768,131216,262432])))) (.branch 589 (.branch 558 (.leaf (414086,3,[4102,16768,131202,262404])) (.leaf (418224,3,[16768,131216,139440,262432]))) (.branch 620 (.leaf (340013,3,[8232,65545,262180,266277])) (.leaf (414086,3,[16768,131202,262404,266502]))))) (.branch 744 (.branch 682 (.leaf (208923,3,[4099,65545,131090,139290])) (.branch 713 (.leaf (437296,3,[8240,35840,132112,264224])) (.leaf (379712,3,[16704,35328,66112,264448])))) (.branch 806 (.branch 775 (.leaf (433158,3,[4102,35840,132098,264196])) (.leaf (418224,3,[8240,16768,139440,262432]))) (.branch 837 (.leaf (379712,3,[35328,66112,82752,264448])) (.leaf (247488,3,[34304,66112,82624,132224])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK649 : vbf v3 4011 vh4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU649 : V v3 4011 vgA5 9 := vk (Q:=4011) (M:=v3) (A:=vgA5) (K:=9) (target:=4011) (ngoal:=1044564) (m60:=0x7ffffffffffffffffffffffff) (guard:=0x20820820820820820820820820820820820) (binit:=0x259659659659249249249249249248a28a2) (lanes:=[(1012223,7),(1031743,7),(1040327,7),(1044472,7),(779992,5),(908101,5),(912232,5),(946614,5),(965686,5),(974214,5),(978352,5),(1003975,5),(1008120,5),(1023495,5),(1027640,5),(1036224,5),(733211,4),(741571,4),(763416,4),(771776,4),(864301,4),(876904,4),(891397,4)]) (vaa (vb0 vh4) vgTreeOK649) (by decide +kernel) (bc (vc 0x25929a2dd30a34b38c3e940d44e48f4d04264674a842b46c4af4f1 vgU621 rfl) (bc (vc 0x30410c61041a81d921a2492872c830a34b3a63cc40f44d48e4d059d4e74515a945346f5b1a97ad2aeb vjt rfl) (bc (vc 0x430d912815a1841c62052472892c830a36638b3cc40d44f48e4d059d4274d15a946f5b1a97ad2aeb vjt rfl) (bc (vc 0x1905a0a80c11021431841c52062472882c932634a38b3cc40d44e48f4d059d4674915a945446f5b1a97ad2aeb vjt rfl) (bc (vc 0x270680ac0c11021511831c42172452862dd3263473883c928a44b4af4cc3e962b6534f131439944f45a35234d vgt rfl) (bc (vc 0x680820e712c1511831d720424529d2c63073663883c92ca46f48b4cc3a962b6536713543d930f31031a35234d vgt rfl) (bc (vc 0x1c05d0af0c110e1451821d420624429a2c832638a3cb40346c4875ab62d6973a94b13119999d33a73a8 vgu rfl) (bc (vc 0x270410820e81031441ac1c52062512972dd3073483893e626f44a48b4cc4a962b6534f13d435965035a312 vgt rfl) (bc (vc 0x270410820e81031441ac1d121725d2852c63073483a63c936f44a48b4cc3e962b65347139465931234d vgt rfl) (bc (vc 0x1c0460820d710e09a1931c52012542882c430a2a73893cb42844744330c32b62d45069d3ac6b195145996f31b3923a638d vgu rfl) (bc (vc 0x1c05d0af0d41021931c12052572842c832634a3893cb4284433cc36b62d65069a6a93b131199930e6ac31b312 vgu rfl) (bc (vc 0x450e706c1511821c62042682972dd30a36638b3ef1c74494884cc3a962b6534f135445930f31045a vgt rfl) (bc (vc 0x270680ac0c11031451821c42062512972dd32634a38b3ef3474484894cc3a962b6534f131445934f35045a34d vgt rfl) (bc (vc 0x4408209c10e15d1931d42172452882c63032673a83c740944b3ca44c42b62d65069a3294719516993af32631bad232c38d vgu rfl) (bc (vc 0x1c05d0af0c11021441931d42172452862c83263433a83c740944a3cb42b62d65069a6a947131199938e6a731bad232c38d vgu rfl) (bc (vc 0x1c05d0af0d410e1571821c12042462852c83262a73833c740a44948b44c42b62d65069a4696b13114999d346831bad238d vgu rfl) (bc (vc 0x604408b0431011111931d420d25905a2ed2053423a83e920844746b50e5675b15176af6e670c6db55c45dad2555 vgi rfl) (bc (vc 0x404608b00d10e0511811c32142591da2ef1851a73823e93874484ac5135685b14576ad6e670c6db39c54fa9d51256b555 vgi rfl) (bc (vc 0x2d06f08b0c31011511931d420d2462d92263423a83c524844746b24950e5675b12ca65769a6e970c71b55c55045dad256c vgi rfl) (bc (vc 0x2d06f08b0cd10e1511811c32142441c62da2661273823c51c74484ac5135685b160a2d76996e970c3dc54fa9d51252b555 vgi rfl) (bc (vc 0x306f0c610e1931d422d25929a2cd2c23a83e940846c40950b5665b15176916e770c55ba9d56b555 vgi rfl) (bc (vc 0x2d06f08b10e1811d420325921a2d13263823e92c746c4884895135685b151768d6e770c54fa9d555 vgi rfl) (bc (vc 0x306f0cd10e1511931d422d24629a2c42c21273a83c524846c24950b5665b160a5176996e970c55b3dca9d56b555 vgi rfl) vb))))))))))))))))))))))) (by decide +kernel)
lemma vlc : V 8191 857 [519,1080,2496,4169,146,292] 8 := va (Q:=857) (M:=8191) (A:=[519,1080,2496,4169,146,292]) (K:=8) (target:=857) (ngoal:=7334) (m60:=4398046511103) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU653 : V v3 8107 vgA5 9 := va (Q:=8107) (M:=v3) (A:=vgA5) (K:=9) (target:=8107) (ngoal:=1040468) (m60:=0xfffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vix : V 4095 997 [7,568,1472,73,146,2340] 8 := va (Q:=997) (M:=4095) (A:=[7,568,1472,73,146,2340]) (K:=8) (target:=997) (ngoal:=3098) (m60:=vax) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU658 : V 32767 2297 [271,752,1041,2082,4164,8328] 7 := va (Q:=2297) (M:=32767) (A:=[271,752,1041,2082,4164,8328]) (K:=7) (target:=2297) (ngoal:=30470) (m60:=veh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU660 : V 65535 1003 vgA4 7 := va (Q:=1003) (M:=65535) (A:=vgA4) (K:=7) (target:=1003) (ngoal:=64532) (m60:=vdi) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU662 : V 65535 2255 vgA4 7 := va (Q:=2255) (M:=65535) (A:=vgA4) (K:=7) (target:=2255) (ngoal:=63280) (m60:=vce) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU665 : V v3 34429 vgA5 9 := va (Q:=34429) (M:=v3) (A:=vgA5) (K:=9) (target:=34429) (ngoal:=1014146) (m60:=0x7ffffffffffffffffffffffff) (guard:=vd3) (binit:=9050209) (lanes:=[(916333,8),(1031743,8),(1044472,8),(908101,7)]) (by decide +kernel) (bc (vc 0x50710810c80a71441502032462912c230b38d24c38a46e4894cf61a62d6ab6ec71b92f95c49da194a9965492 vgU658 rfl) (bc (vc 0x404508600704808901906f0b12412822c330b34c3a53ca40d44e48f4d04d165d69c6a966649a4a749b4ac4ad492b534ee vgU660 rfl) (bc (vc 0x190660ab0c11021431841c52062472882c932534a38b3cc40d44e48f4d04716a76e941c4ad42e4d14924d3 vgU662 rfl) (bc (vc 0x1904c09b0cb12b16d18d1c220f2410c61c319c3662102044134674154d640a4ee4091ef1b170790545da089119124e94e5 vfg rfl) vb)))) (by decide +kernel)
lemma vgU668 : V 32767 3044 [259,524,1072,2240,4181,8362] 7 := va (Q:=3044) (M:=32767) (A:=[259,524,1072,2240,4181,8362]) (K:=7) (target:=3044) (ngoal:=29723) (m60:=veh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU670 : V 32767 2981 [259,524,1072,2240,4181,8362] 7 := va (Q:=2981) (M:=32767) (A:=[259,524,1072,2240,4181,8362]) (K:=7) (target:=2981) (ngoal:=29786) (m60:=veh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU672 : V v3 47898 vgA5 9 := va (Q:=47898) (M:=v3) (A:=vgA5) (K:=9) (target:=47898) (ngoal:=1000677) (m60:=0x7ffffffffffffffffffffffff) (guard:=2080) (binit:=2145) (lanes:=[(916333,8),(982454,8)]) (by decide +kernel) (bc (vc 0x670820c31261441851d020624729c2c830934a38b40d46e48e4cf6a54d17296ad4af4db4f1 vgU668 rfl) (bc (vc 0x260410820e51031441b11c520625b2872c830934a38b3cc42d44d48e4cf4a76d172946e3ef49c490 vgU670 rfl) vb)) (by decide +kernel)
lemma viy : V 1023 403 [67,140,304,21,42] 7 := va (Q:=403) (M:=1023) (A:=[67,140,304,21,42]) (K:=7) (target:=403) (ngoal:=620) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma viz : V 1023 249 [67,140,304,21,554] 7 := va (Q:=249) (M:=1023) (A:=[67,140,304,21,554]) (K:=7) (target:=249) (ngoal:=774) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU678 : V 511 226 [71,184,9,18,36] 6 := va (Q:=226) (M:=511) (A:=[71,184,9,18,36]) (K:=6) (target:=226) (ngoal:=285) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU680 : V 511 210 [67,140,48,21,42] 6 := va (Q:=210) (M:=511) (A:=[67,140,48,21,42]) (K:=6) (target:=210) (ngoal:=301) (m60:=v3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vld : V 4095 1890 [519,1080,448,73,146,292] 8 := va (Q:=1890) (M:=4095) (A:=[519,1080,448,73,146,292]) (K:=8) (target:=1890) (ngoal:=2205) (m60:=vcr) (guard:=2080) (binit:=2145) (lanes:=[(3647,7),(3803,7)]) (by decide +kernel) (bc (vc 0x19b1dc21d2472882c92652a72f1 vgU678 rfl) (bc (vc 0x9b0c31041511851c621d2472882c939029c2652a72f1 vgU680 rfl) vb)) (by decide +kernel)
lemma vle : V v3 69527 vgAb 9 := va (Q:=69527) (M:=v3) (A:=vgAb) (K:=9) (target:=69527) (ngoal:=979048) (m60:=0xfffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vlf : V 16383 2987 [519,1080,448,73,2194,4388] 8 := va (Q:=2987) (M:=16383) (A:=[519,1080,448,73,2194,4388]) (K:=8) (target:=2987) (ngoal:=13396) (m60:=281474976710655) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vlg : V 8191 5327 [519,56,1472,2121,4242,292] 8 := va (Q:=5327) (M:=8191) (A:=[519,56,1472,2121,4242,292]) (K:=8) (target:=5327) (ngoal:=2864) (m60:=1099511627775) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU692 : V 16383 3939 [519,1080,448,2121,146,4388] 8 := va (Q:=3939) (M:=16383) (A:=[519,1080,448,2121,146,4388]) (K:=8) (target:=3939) (ngoal:=12444) (m60:=281474976710655) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vju : V 127 56 [19,12,37,10] 6 := va (Q:=56) (M:=127) (A:=[19,12,37,10]) (K:=6) (target:=56) (ngoal:=71) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU702 : V 8191 2915 [519,56,1472,73,2194,292] 8 := va (Q:=2915) (M:=8191) (A:=[519,56,1472,73,2194,292]) (K:=8) (target:=2915) (ngoal:=5276) (m60:=4398046511103) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vjv : V 255 165 [19,44,69,138] 6 := va (Q:=165) (M:=255) (A:=[19,44,69,138]) (K:=6) (target:=165) (ngoal:=90) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU712 : V v3 297077 vgAb 9 := va (Q:=297077) (M:=v3) (A:=vgAb) (K:=9) (target:=297077) (ngoal:=751498) (m60:=0xffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vjw : V 127 71 [19,12,37,10] 6 := va (Q:=71) (M:=127) (A:=[19,12,37,10]) (K:=6) (target:=71) (ngoal:=56) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vlh : V 1023 953 [3,12,112,149,298] 7 := va (Q:=953) (M:=1023) (A:=[3,12,112,149,298]) (K:=7) (target:=953) (ngoal:=70) (m60:=2097151) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgv : V 1023 748 [71,56,9,146,292] 7 := va (Q:=748) (M:=1023) (A:=[71,56,9,146,292]) (K:=7) (target:=748) (ngoal:=275) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU729 : V 1023 868 [67,12,176,277,554] 7 := va (Q:=868) (M:=1023) (A:=[67,12,176,277,554]) (K:=7) (target:=868) (ngoal:=155) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU733 : V v3 1046677 vgAb 8 := va (Q:=1046677) (M:=v3) (A:=vgAb) (K:=8) (target:=1046677) (ngoal:=1898) (m60:=0x7ffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU735 : V v3 1047429 vgAb 8 := va (Q:=1047429) (M:=v3) (A:=vgAb) (K:=8) (target:=1047429) (ngoal:=1146) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vli : V 65535 63047 vgAa 7 := va (Q:=63047) (M:=65535) (A:=vgAa) (K:=7) (target:=63047) (ngoal:=2488) (m60:=vc2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vlj : V 65535 65221 vgA4 7 := va (Q:=65221) (M:=65535) (A:=vgA4) (K:=7) (target:=65221) (ngoal:=314) (m60:=vht) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU745 : V v3 1047339 vgA5 7 := va (Q:=1047339) (M:=v3) (A:=vgA5) (K:=7) (target:=1047339) (ngoal:=1236) (m60:=0x7ffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU747 : V 33554431 33536149 [65551,131312,265984,585728,1052945,2105890,4211780,8423560] 10 := va (Q:=33536149) (M:=33554431) (A:=[65551,131312,265984,585728,1052945,2105890,4211780,8423560]) (K:=10) (target:=33536149) (ngoal:=18282) (m60:=0xffffffffffffffffffffffffffffffffff) (guard:=vj0) (binit:=9722056338450529) (lanes:=[(32968703,9),(33423119,9),(24577911,8),(24999687,8),(25065328,8),(28773307,8),(32235758,8),(32370190,8),(31448541,8)]) (by decide +kernel) (bc (vc 0x31935b39c3dd40d44e48f4e95105515925d35545a75e852b92d5ae5ef571916 vgU733 rfl) (bc (vc 0x1251691ab1ed2052462872c830934a38b3cc40d46748e4cf5105515925d36146a86d571671772e6995f1b98 vgU735 rfl) (bc (vc 0xa04408706910b14508809120c0060090173193673933dd0814423834eb50f54d50e5ef55065569a6f15546929ed6a856e55c vli rfl) (bc (vc 0xd512b16e1b11d12042452862d73073483893dd34a46748b4cc38d54e4cf5ef6106ad6d691b9dca149e54a9 vlj rfl) (bc (vc 0x1505a0a80e910b14818515120c24918625730a3473843dd3654424834c14cf54e5ef6104596936f145456b9926ae56d55b55c vli rfl) (bc (vc 0x80450970c20c71441712462952c332b3513ae3dd44d48f4e728c54b56f5ca6106ad6d691b4d29dca14a25a284a9498 vlj rfl) (bc (vc 0x270430490c61250c21881850dc2712962d33293413873c440c44b42e4ca52b44d58f5ce6106a661b72d59562f5d29d15d4599728598 vjs rfl) (bc (vc 0x2e0430490c61250e81b11d105c2422882c53293413873c428c46748b4ca52b54d58f5ce6106a64db72d4954ef6135547165dd vjs rfl) (bc (vc 0x690820c31041681851c62072552882c930a35b38b3cc40d44e48f4d056d5925d36145a76eb72f9165ae5d76316d991c5dd vgU745 rfl) vb))))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma sol495 : root 495 := vb2 (Ms:=33554400) (Ks:=11) (by decide +kernel) (vc 0x14714814914a14b14d2ce14f2d01512d31544552d61574592da15b5dc45d vgU17 rfl)
set_option maxRecDepth 10000 in
lemma sol503 : root 503 := vb2 (Ms:=980925) (Ks:=10) (by decide +kernel) (vc 0x1471c91ca1cb1cd1cf3501d13534553564d7 vlt rfl)
set_option maxRecDepth 10000 in
lemma sol507 : root 507 := vb2 (Ms:=1014750) (Ks:=10) (by decide +kernel) (vc 0x21c91ca1cb2d33153563973cc40d44f4d14d2 vlt rfl)
set_option maxRecDepth 10000 in
lemma sol509 : root 509 := vb2 (Ms:=31389600) (Ks:=10) (by decide +kernel) (vc 0x1471c91ca1cb1cd1cf3501d13534553564d74594db5dc45d vgU37 rfl)
set_option maxRecDepth 10000 in
lemma sol510 : root 510 := vb2 (Ms:=980925) (Ks:=10) (by decide +kernel) (vc 0x1471c91ca1cb1cd1cf3501d13534553564d7 vgU46 rfl)
abbrev vgExt511 : List Nat := [31,992,31744,1015808,32505856,34636833,69273666,138547332,277094664]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol511 : root 511 := va4 511 5 vgExt511 (fun w : Nat => if w = 1082401 then 34636833 else if w = 2164802 then 69273666 else if w = 4329604 then 138547332 else if w = 8659208 then 277094664 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vah (L:=[(1004468128,22562208,10),(1004438432,56099232,9),(738220054,134234114,7),(738940928,201932800,7),(906882048,269042688,8),(865894400,320339968,7),(873293824,336150528,7),(939525020,536871304,7),(638156819,571015171,7),(604003030,603996354,8),(704665248,671106208,7),(968885120,826278272,7)]) (by decide +kernel) (bc (vc 0x1d06e0950d611914119c1c22032442852d73063473883c942b44a48b4cc3cd45b4ce5cf4906514714d275491a9989eda1e9e7 vgU56 rfl) (bc (vc 0x1605909b0dc1131411951c22032442972dd32b36d3ae3c54463c74c83c947128a5cb4cc64d3d45ce3cf75091a9989d2a1ea28 vl0 rfl) (bc (vc 0xf0410820ce1031511ac1ed2312c43053066876c874995b99ca1e vg9 rfl) (bc (vc 0xe0410860d41020881ac0ad2312832cf31510c10940d4534450c74125846916d774b95b99ca1e9a6a27 vfr rfl) (bc (vc 0xd04e0900d11131541961d722b26c2812c22ae2c33842c53862c73882f164968a70b74c91a95b9dda1e vgU73 rfl) (bc (vc 0xe0410860d41020881ac0ad2312833043963cf41d49530948d5995d35876516d865774b91a9dca1ea28 vfr rfl) (bc (vc 0xe0410860d41020881ac0ad2312832cf3041152c93cc40d40711659069171774b95b9dda1ea28 vfr rfl) (bc (vc 0xa0710c11ad1c91c70cb0ee4885025846d571375799c9dda1e9e7a28 vif rfl) (bc (vc 0x940d31031571ab1ec2313c440540664768874991a95ba1e vch rfl) (bc (vc 0x110410820cf1031711841c520e2462ac2c730820c68a74b95ba1ea26 vjx rfl) (bc (vc 0x3106b0940d310b1421971c122c24330438640a30f40d1916486c774991a99ca1ea25 vch rfl) (bc (vc 0xa0710940d310b1571ab1c220120312c0dc21b1455c460621d5c82077499989d9a1ea28a27 vch rfl) vb)))))))))))))
set_option maxRecDepth 10000 in
lemma sol751 : root 751 := vb2 (Ms:=33553439) (Ks:=11) (by decide +kernel) (vc 0x28d2ce28f2d02912d32944552d62974592da29b5dc45d vgU105 rfl)
set_option maxRecDepth 10000 in
lemma sol759 : root 759 := vb2 (Ms:=33553439) (Ks:=11) (by decide +kernel) (vc 0x28d2ce28f2d02912d32944552d62974592da29b5dc45d vj8 rfl)
set_option maxRecDepth 10000 in
lemma sol763 : root 763 := vb2 (Ms:=33553439) (Ks:=11) (by decide +kernel) (vc 0x22942d33153563973ce40d44f2d029129a2d945b5dc2dd28c44b vj8 rfl)
set_option maxRecDepth 10000 in
lemma sol765 : root 765 := vb2 (Ms:=29224800) (Ks:=10) (by decide +kernel) (vc 0x14714820a20b20d2ce2d03912d33942d63975192da5dc51d vkc rfl)
set_option maxRecDepth 10000 in
lemma sol766 : root 766 := vb2 (Ms:=29223963) (Ks:=10) (by decide +kernel) (vc 0x70480ca10b10d2ce2d03912d33942d63975192da5dc51d vkc rfl)
abbrev vgExt767 : List Nat := [31,992,31744,1015808,32505856,34636833,69273666,138547332,285753872]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol767 : root 767 := va4 767 5 vgExt767 (fun w : Nat => if w = 1082401 then 34636833 else if w = 2164802 then 69273666 else if w = 4329604 then 138547332 else if w = 17318416 then 285753872 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vah (L:=[(1004467229,22561801,10),(1004438461,56099241,10),(939552796,134234120,7),(1003488189,290455977,9),(1038091230,291504586,9),(1041235967,369706475,11),(939525020,402653576,7),(839705600,537412608,7),(873293824,537477120,7),(906882048,638141440,8),(834695196,826294280,8)]) (by decide +kernel) (bc (vc 0x590820c310415c19d1eb22f2552852d73063473883c941644a48b4cc44d41b4ce5cf4906516714d375491a9989eda1e9a59e7a28 vgU176 rfl) (bc (vc 0x550820c31041451af1c62072482962d731935b39c3c942b44a48b4cc44d49d4ce5cf4506514f15d275491a9989eda1e9e7 vgU190 rfl) (bc (vc 0xf04e0850c60840911ac1ed2313023036c870774999c9dda1e vg9 rfl) (bc (vc 0x5b0820c31041451991c620724829c2dd32b36d3af3f150958a5cb50c64d5ce50f75091a9989d5a1e viq rfl) (bc (vc 0x1b0410820c31041591851c620724829c2dd32b36d3af3f154958a5cb58c65664d5ce58f7509579989daa1e9e6 viq rfl) (bc (vc 0x52b56c5ad5ef6316556966d771875991a95b99c9dda1e vgU208 rfl) (bc (vc 0xe04108f0c91151481ac14d0c72532ad14404608241424543124358a6d171774b99c9dda1e9e7a28 vfr rfl) (bc (vc 0xa0710881161ad0ae20d01128929034b38734300f4854c150248e59465571375791a9dda1ea25 vif rfl) (bc (vc 0xa07108e0d11101ad1ee2140042962c32c538138948b38750248858f69571375795b9dda1ea26 vif rfl) (bc (vc 0x1891cc1ab26c28d1ce2af1d03911d33941d63971f164768870b74a91a95b9dda1ea26 vgs rfl) (bc (vc 0x1104f0880c910717110e09d0db26c29c3021033015855c660461729860a74b9d9a1e vjx rfl) vb))))))))))))
set_option maxRecDepth 10000 in
lemma sol879 : root 879 := vb2 (Ms:=31389629) (Ks:=11) (by decide +kernel) (vc 0x1471c91ca1cb1cd1cf3501d13534553564d74594db5dc45d vgU233 rfl)
set_option maxRecDepth 10000 in
lemma sol887 : root 887 := vb2 (Ms:=31389629) (Ks:=11) (by decide +kernel) (vc 0x1471c91ca1cb1cd1cf3501d13534553564d74594db5dc45d vkm rfl)
set_option maxRecDepth 10000 in
lemma sol891 : root 891 := vb2 (Ms:=32472030) (Ks:=11) (by decide +kernel) (vc 0x21c91ca1cb2d33153563973cc40d44f4d14d23594db5dc35d64e vkm rfl)
set_option maxRecDepth 10000 in
lemma sol893 : root 893 := vb2 (Ms:=31389629) (Ks:=11) (by decide +kernel) (vc 0x1471c91ca1cb1cd1cf3501d13534553564d74594db5dc45d vgU275 rfl)
set_option maxRecDepth 10000 in
lemma sol894 : root 894 := vb2 (Ms:=32472030) (Ks:=11) (by decide +kernel) (vc 0x18818918a18b2ce30f2d031131445549631749a31b5dc61d vgU292 rfl)
abbrev vgExt895 : List Nat := [31,992,31744,1015808,32505856,34636833,69273666,142876936,285753872]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol895 : root 895 := va4 895 5 vgExt895 (fun w : Nat => if w = 1082401 then 34636833 else if w = 2164802 then 69273666 else if w = 8659208 then 142876936 else if w = 17318416 then 285753872 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vah (L:=[(1003517885,22037929,10),(1039074270,23658954,10),(906747616,101270752,9),(968913792,155206016,8),(968885148,289407368,8),(1003516957,424690697,9),(1039073310,426311690,9),(787987456,242287616,9),(806049814,537477122,8),(939553692,805323144,8),(718274573,676331529,7),(752877582,677380106,7),(906746903,906576899,9)]) (by decide +kernel) (bc (vc 0x5c0820c31041451991c62072482892eb30a34b38c3db41d46e4af4f150d58e5cf59065151265375491a9989d5a1e9a59e7 vkt rfl) (bc (vc 0x1c0410820c31041591851c620724829d2eb33135b3953d640944a48b4cc3ae3cd58e5cf45066f5915927549579989daa1ea26 vkt rfl) (bc (vc 0x2f0510930d512b1411821c322c2442852c63073573883c930a44b3b14cc31235464d68e70f75091a95b9dda1ea26a28 vgU314 rfl) (bc (vc 0x2e08f0d111016f1db21d25c2882f130334530450c5415895cb60a5c66176167559989d9a1e vfh rfl) (bc (vc 0x2e16f1c91ca1cb2f150c54159b5dc61d5865d66177559989d9a1e vfh rfl) (bc (vc 0x6b0820c310416f1b11d121925b2852dd3063473883ee39c50958a5cb50c64d38e50f75091a9989d5a1e9a5a27a28 vku rfl) (bc (vc 0x2b0410820c310416f1b11d121925b29c2dd31436e3953d61c54464873083923c958a5cb3cc65358d5ce3cf7509579989daa1ea28 vku rfl) (bc (vc 0x2b06c0ae0f118828d2ce2902cf2cb2d34144562d52c14425845c361265969a6db75c90c957998a1ea26 vjj rfl) (bc (vc 0xf0410820ce1031511941d521726f2b12c430530630744830970a74b9dda1e vgU330 rfl) (bc (vc 0x2e16f1c91ca1cb2f130f35031168c75b9819c6a1e vgg rfl) (bc (vc 0x20130c11141571ab1ec2310dc1195055c46485c774991a998a1e vch rfl) (bc (vc 0x130c11141571ab1ec2310dc11a5455c46885c774995b998a1e vch rfl) (bc (vc 0xeb10416c1af1d12132542852c63073573883c938a44b3f138c51235564d68e70f75091a95b9dda1e9659e6 vgU340 rfl) vb))))))))))))))
set_option maxRecDepth 10000 in
lemma sol943 : root 943 := vb2 (Ms:=33553439) (Ks:=11) (by decide +kernel) (vc 0x28d2ce28f2d02912d32944552d62974592da29b5dc45d vk1 rfl)
set_option maxRecDepth 10000 in
lemma sol951 : root 951 := vb2 (Ms:=777975) (Ks:=10) (by decide +kernel) (vc 0x14714814924b24d2ce24f2513d3254455257 vk2 rfl)
set_option maxRecDepth 10000 in
lemma sol955 : root 955 := vb2 (Ms:=33554431) (Ks:=12) (by decide +kernel) (vc 0x14714814914a14b14d2ce14f2d01512d31544552d61574592da15b5dc45d vk4 rfl)
set_option maxRecDepth 10000 in
lemma sol957 : root 957 := vb2 (Ms:=29224800) (Ks:=10) (by decide +kernel) (vc 0x14714820a20b20d2ce2d03912d33942d63975192da5dc51d viw rfl)
set_option maxRecDepth 10000 in
lemma sol958 : root 958 := vb2 (Ms:=29223963) (Ks:=10) (by decide +kernel) (vc 0x70480ca10b10d2ce2d03912d33942d63975192da5dc51d viw rfl)
abbrev vgExt959 : List Nat := [31,992,31744,1015808,32505856,34636833,71438468,142876936,285753872]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol959 : root 959 := va4 959 5 vgExt959 (fun w : Nat => if w = 1082401 then 34636833 else if w = 4329604 then 71438468 else if w = 8659208 then 142876936 else if w = 17318416 then 285753872 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vah (L:=[(906746903,607235,9),(906724087,34144483,9),(872437782,67125250,7),(806027990,269025474,8),(839502867,537478147,8),(839502848,571032576,7),(838880275,805323779,7),(1006633950,805306826,8),(906746903,906576899,9),(787987456,712049664,9)]) (by decide +kernel) (bc (vc 0xeb10416d1af1d12132542852c63073573883c938a44b3f138c51235564d68e70f75091a95b9dda1e9659e6 vk8 rfl) (bc (vc 0xd31041451861c72152482942d732b36d3af3c940a44b43144c3d23d164d68e70f75091a95b9dda1e viv rfl) (bc (vc 0xf0460850ce0840511ac1ed2312c330268870774995b9dda1e vg9 rfl) (bc (vc 0x170410820d51031711841c52142462af40744841270a74b9dda1ea28 vh9 rfl) (bc (vc 0xd0471130491cc06b26c2911cb02f3713973ce12556865071674a11aa1ea01a05 vgs rfl) (bc (vc 0xd0510940d310e1571ab1ec2312812c310c3823c438664770874991a9dda1e vch rfl) (bc (vc 0x50460940d30040571ab1ec2312822c330b34c38140f40e64870774991a9dda1e vch rfl) (bc (vc 0x2f0410820c310416d1851c62072482ae2f16896ca70b74c95b99c9dda1e9a69e7 vh8 rfl) (bc (vc 0xeb10416d1af1d12132542852c63073573883c938a44b3f138c51235564d68e70f75091a95b9dda1e9659e6 vjp rfl) (bc (vc 0x2b06d0ae0f11131541951d621925a2812c230334439b3c54064473c84493ca58b5cc3cd38e6cf75091c957998a1e9659a6a27 vjq rfl) vb)))))))))))
set_option maxRecDepth 10000 in
lemma sol975 : root 975 := vb2 (Ms:=33553439) (Ks:=11) (by decide +kernel) (vc 0x22942d33153563973ce40d44f2d029129a2d945b5dc2dd28c44b vk1 rfl)
set_option maxRecDepth 10000 in
lemma sol983 : root 983 := vb2 (Ms:=33554431) (Ks:=12) (by decide +kernel) (vc 0x214814914a14b1542d33153563973ce40d44f2d015115a2d945b5dc2dd14c446 vk4 rfl)
set_option maxRecDepth 10000 in
lemma sol987 : root 987 := vb2 (Ms:=777975) (Ks:=10) (by decide +kernel) (vc 0x214814924b2542d331534c3973ce40d44f251252 vk2 rfl)
set_option maxRecDepth 10000 in
lemma sol989 : root 989 := vb2 (Ms:=29224800) (Ks:=10) (by decide +kernel) (vc 0x14820a20b2142d33093563973ce40d2d051a2d95dc2dd50c viw rfl)
set_option maxRecDepth 10000 in
lemma sol990 : root 990 := vb2 (Ms:=29223963) (Ks:=10) (by decide +kernel) (vc 0x80470ca10b1142d33053563973ce40d2d051a2d95dc2dd50c viw rfl)
abbrev vgExt991 : List Nat := [31,992,31744,1015808,32505856,35719234,71438468,142876936,285753872]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol991 : root 991 := va4 991 5 vgExt991 (fun w : Nat => if w = 2164802 then 35719234 else if w = 4329604 then 71438468 else if w = 8659208 then 142876936 else if w = 17318416 then 285753872 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vah (L:=[(906746903,607235,9),(905993975,33572067,9),(637770752,67175424,7),(637541383,100664323,7),(805328565,268453025,8),(839502867,537478147,8),(839502848,571032576,7),(839483411,805896195,7),(1006633917,805306793,8),(906746903,906576899,9),(787987456,712049664,9)]) (by decide +kernel) (bc (vc 0x20eb10416d1af1d121325428a2c930b35738c3c61c54473b130851235564d68e70f75091a95b9dda1ea26a28 vk8 rfl) (bc (vc 0x20d31041851c721524828a2c930b35738c3f141432d42b3af35164d68e70f75091a95b9dda1e965 viv rfl) (bc (vc 0xf0540950ce1131511ac1ed2312862c430500b3c344231044d64768874991a95ba1e vg9 rfl) (bc (vc 0x1104d08f0d41021481ac16d2312972d311534c0263450c13462a564768974b75a0dba1ea0ea04 vfr rfl) (bc (vc 0x570820d51031441b11c521424628730838942f38d24f25170a74b9dda1e vh9 rfl) (bc (vc 0x704d1130091cc02b26c28828e06f2b13943cb12539756865071674a11aa1ea02a05 vgs rfl) (bc (vc 0x1104d0940d310e1571ab1ec2312862c404b10c3853c339038264770874991a9dda1e vch rfl) (bc (vc 0x60450940d30440171ab1ec2313c340241040164870774991a9dda1e vch rfl) (bc (vc 0x6f0820c31041451ad1c62072482ae2f16896ca70b74c95b99c9dda1e9e7 vh8 rfl) (bc (vc 0x20eb10416d1af1d121325428a2c930b35738c3c61c54473b130851235564d68e70f75091a95b9dda1ea26a28 vjp rfl) (bc (vc 0x2b06d0ae0f11131541951d621925a2862c530734839b3c24014432c429130a34958b5cc35238e6cf75091c957998a1e965a26a27 vjq rfl) vb))))))))))))
abbrev vgExt1007 : List Nat := [33554463,67109856,134249472,269451264,1082401,2164802,4329604,8659208,17318416]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol1007 : root 1007 := va4 1007 5 vgExt1007 (fun w : Nat => if w = 31 then 33554463 else if w = 992 then 67109856 else if w = 31744 then 134249472 else if w = 1015808 then 269451264 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vah (L:=[(803240926,23085514,10),(593516566,56639490,8),(794843862,90194114,9),(717238284,138412040,7),(973720595,537478147,9),(650117516,574620040,7),(796943128,620773640,8),(936248220,659030408,9),(778049734,677380290,8),(799042394,757088586,9),(911376549,810549409,8),(937329597,928514473,10)]) (by decide +kernel) (bc (vc 0x1d0410820c310415b1851c620724829c2c930a34b38c3e541a4664a74f154d58e5cf6105525935d97545d65d7a1e vgU498 rfl) (bc (vc 0x170490d51061311941dd05126f28f2c830234c28519a0ce54760454a74b916a1e vh9 rfl) (bc (vc 0x1b0470d310b1550451c121a2490542c830435738c3f142b32d05d16f54634260a60e38d6cf75091695199ca1e9a5 viv rfl) (bc (vc 0xf04e08408111c1511ac1ed23130508d15b5865c36475c874991a998a1e vg9 rfl) (bc (vc 0x8e0f11031511931d42172652842c53272e83863c738838964a6cb70c74d75ca1e vgU509 rfl) (bc (vc 0x1304a08408111c1571ab1c520222c0940b15c364768869874991a95ba1ea26 vch rfl) (bc (vc 0x2e0a516f20a20b2262f13503913a75dc61d6436895cf75b74ca1e vgg rfl) (bc (vc 0x1b0570810c210315c1951c42052462962dd3253663a83f14474884c929328a5cb60c64d4ce60f750a1e vgU518 rfl) (bc (vc 0x2f0460820db10f0ad1c322e25a28e2c83042b110d54558124954a6cb74c91695799ca1ea25a26a27 vh8 rfl) (bc (vc 0x3104109a0c210315c1841e62052462912c73253483893dd2a754a5cb60c38d68e54f3d9750a1e vgU528 rfl) (bc (vc 0x605b0820ef11500702d1c321926e2932f13c844429058121264928a70b74c91a9579dda1e9659e6 vh8 rfl) (bc (vc 0x550820c31041451a81c62072482962d731935b39c3c942544a48b4cc44d49d4ce5cf4506514d2754971766a1e vgU542 rfl) vb)))))))))))))
abbrev vgExt1015 : List Nat := [33554463,67109856,134249472,300941312,1082401,2164802,4329604,8659208,17318416]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol1015 : root 1015 := va4 1015 5 vgExt1015 (fun w : Nat => if w = 31 then 33554463 else if w = 992 then 67109856 else if w = 31744 then 134249472 else if w = 32505856 then 300941312 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vah (L:=[(705555483,607243,9),(638190228,34078848,7),(928678581,123207841,9),(705521690,134823946,8),(772428436,235421824,8),(1002302491,322520075,10),(704947209,536871945,7),(705217553,570967041,7),(604898204,604504456,8),(738298976,671155296,7)]) (by decide +kernel) (bc (vc 0xa50c31041671901d12132542852c631634738834938a34b38c31733164d6ce74f6da75ca1e vk9 rfl) (bc (vc 0xf0710820ce1511ac1c122d24428a1d51574434c61d264868774991a95ba1ea25 vg9 rfl) (bc (vc 0x5b0820e51041451991c621c2482a62dd32b36d3af3cd44e4b14cf50958a18c64364752864b75059a594512a1ea13 viq rfl) (bc (vc 0x2e04a08111c16f21428e2cb2c539d3f140948341b50c55358f65640651751175591a990a1ea27 vfh rfl) (bc (vc 0x2504f0810e71021511951c32172442a62f13053064474c821464968a6cb74c6dba1e vjy rfl) (bc (vc 0x990c310415a19d1e52292712852c63163473883c940a46748b4cc50d50e59c5cf4904d15925137545d79d59de vla rfl) (bc (vc 0x70710900c11160ed1ee20d28928834334b48550248e5846536d575791a99ca1ea27 vif rfl) (bc (vc 0x4d0940d31041571ab1ec2312823853c340f4104066476c874991a99ca1e vch rfl) (bc (vc 0x1104f0820c50c817118e0c12042472ac2560952174434864c925368a74b95ba1ea26 vjx rfl) (bc (vc 0xd06b0940d310e1421851d72312812c418c3c34061901911ec6886c774995b99ca1e vch rfl) vb)))))))))))
abbrev vgExt1019 : List Nat := [33554463,67109856,135233536,300941312,1082401,2164802,4329604,8659208,17318416]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol1019 : root 1019 := va4 1019 5 vgExt1019 (fun w : Nat => if w = 31 then 33554463 else if w = 992 then 67109856 else if w = 1015808 then 135233536 else if w = 32505856 then 300941312 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vah (L:=[(705555483,607243,9),(637555348,33570944,7),(929061590,123748546,9),(705487897,134759433,8),(772428436,235421824,8),(1002302491,322520075,10),(704981002,536936458,7),(705251346,571031554,7),(604009372,603996552,8),(738298976,671155296,7)]) (by decide +kernel) (bc (vc 0x20a50c31041671901d121325428a2c931634b38c1861c538734831733164d6ce74f6da75ca1e vk9 rfl) (bc (vc 0xf0710820ce1511ac1c122d24428a3031c61cd64868774991a95ba1ea25 vg9 rfl) (bc (vc 0x1b0410820e51041591851c621c2482a62cd2ce2dd3f142b54958a58c64364756858b750656a1e42d42f viq rfl) (bc (vc 0xa09011c16f20d02e2892f129334339b34b40f3454dd50c54e59465665764675591a981a1e9a5 vfh rfl) (bc (vc 0x2504f0810e71021511951c32172442a62f130710814d4454c64d221464968a6cb74c6dba1e vjy rfl) (bc (vc 0x20990c310415a19d1e522927128a2c931634b38c3c64054674874c850e59c5cf4105927547577589d5 vla rfl) (bc (vc 0xa0470960c111006d1ee2140f128e2cb2c54094835024885846536d575791a99ca1e vif rfl) (bc (vc 0x110410940d31041571ab1ec2312c334c38610e6476c874991a99ca1e vch rfl) (bc (vc 0x1104f0820c50c817118e0c12042472ac30324630968a74b95ba1ea26 vjx rfl) (bc (vc 0x2b06c0940d310e1451821d72312862c330b30c3c44013111cd6886c774995b99ca1e967 vch rfl) vb)))))))))))
abbrev vgExt1021 : List Nat := [33554463,67140608,135233536,300941312,1082401,2164802,4329604,8659208,17318416]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol1021 : root 1021 := va4 1021 5 vgExt1021 (fun w : Nat => if w = 31 then 33554463 else if w = 31744 then 67140608 else if w = 1015808 then 135233536 else if w = 32505856 then 300941312 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vah (L:=[(738975456,607456,9),(604216544,67175648,8),(671325408,134284512,8),(738840160,537478240,8),(738806336,604586048,7),(957907488,689438752,7),(738772512,671630368,7),(1039104960,1030308288,10)]) (by decide +kernel) (bc (vc 0x310510930d51271411821c32282442852c63073573883c930a44b3904cc31235468d6ce74f95b95c766a1e vlb rfl) (bc (vc 0x170540930d510f1471441c123126f2892c630334c10e3c840544231045168a74b95ba1e vh9 rfl) (bc (vc 0x1704d08f0d510e1441c123126f2852c828c0933c64094434504d12946ca74b99ca1e vh9 rfl) (bc (vc 0x14714822b24b24d2ce26c2f13913d33943e63975676906d674aa1ea0c vgs rfl) (bc (vc 0x1106c0940d310b1571861eb23124310a2c434c38138538218f6876c874995b99ca1e9a6 vch rfl) (bc (vc 0x2b05d0940d310b1971ec23124310a3c41015051991826c76c874999c9d5a1e9e7 vch rfl) (bc (vc 0x2b0510940d310b1971ec23124330a3823c430118d6886c774995b99ca1e vch rfl) (bc (vc 0x270710950d611b15c1811c220324429d2c53063473883d740944a48b4cc42844d3ce5cf6106694d175495a61875995e vgU610 rfl) vb)))))))))
abbrev vgExt1022 : List Nat := [33555424,67140608,135233536,300941312,1082401,2164802,4329604,8659208,17318416]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol1022 : root 1022 := va4 1022 5 vgExt1022 (fun w : Nat => if w = 992 then 33555424 else if w = 31744 then 67140608 else if w = 1015808 then 135233536 else if w = 32505856 then 300941312 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vah (L:=[(739109915,607243,9),(885010444,71303176,7),(952500236,138412040,7),(882911242,337641482,7),(949256201,403701769,7),(738839571,537478147,8),(891308050,622870530,7),(738771985,671630337,7),(834695196,826294280,8)]) (by decide +kernel) (bc (vc 0x930c31041681b11d12152542852c63273473883c938a38c3d63d768d6ce74f95b95c766a1e vlb rfl) (bc (vc 0xf05b0c61100d11ac1ed23130234500d35c0ce5815c45887077499579dda1e vg9 rfl) (bc (vc 0xf05b0c61150d11ac1ed23135c0160ce4424854920135815c45c87077499989dda1e vg9 rfl) (bc (vc 0xe0510860d71020881ac0ad2312832cf3040152d01264854da01c54d5685d34d668901870774b01b4dda1e4c1a14 vfr rfl) (bc (vc 0x110410860d71020881ac0ad2312833043453963cf3674954d948d4a85d34dc4c970774b35835da1ea14 vfr rfl) (bc (vc 0x704810b00904c02b26c10d04e12f0713913d33943e63975676906d674aa1ea02 vgs rfl) (bc (vc 0x110460940d31030571ab1ec2312c434c38111a54505d60268760874995b9d9a1e vch rfl) (bc (vc 0x60510940d31030171ab1ec23128530b3823c43016886c774995b99ca1e vch rfl) (bc (vc 0x1105b0c910613118e1dd0cf26c2903021880c529c00d5815c760429828a74b9d9a1ea28 vjx rfl) vb))))))))))
abbrev vgExt1023 : List Nat := [33554463,67109856,134249472,269451264,569376768,1074824225,2149648450,4299296900,8598593800,17197187600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol1023 : root 1023 := va4 1023 11 vgExt1023 (fun w : Nat => if w = 31 then 33554463 else if w = 992 then 67109856 else if w = 31744 then 134249472 else if w = 1015808 then 269451264 else if w = 32505856 then 569376768 else if w = 1082401 then 1074824225 else if w = 2164802 then 2149648450 else if w = 4329604 then 4299296900 else if w = 8659208 then 8598593800 else if w = 17318416 then 17197187600 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vah (L:=[(55788031584,20530272,9),(1308645045,33572001,8),(55788031584,87639136,9),(17874769920,157892608,8),(18007905280,290997248,8),(49103779245,542115241,9),(60926485272,620773640,8),(65225651100,658522504,9),(35108432192,673186112,7),(17650240064,201932864,7),(34556899356,188760072,8),(35208331273,806354953,7),(59953087200,1098449120,9),(52949536352,1141458016,8),(3803545611,1613824011,8),(2517304022,34144450,8),(52942372889,1394081801,8),(59818139360,2171618528,9),(53889060448,2215199840,8),(3803196427,2687501323,8),(20670172160,3221832704,7),(6510019022,4295033290,8),(38688280596,4328538112,6),(41875938311,6442451971,7),(43286096704,8657649984,8),(43227840512,8859418624,6),(11553538048,9128968192,6),(47274029084,12905889800,8),(18812502709,17201889441,8),(51573162644,17213423744,6),(25870467864,17246978312,6),(20435271699,18254200835,7),(66806905822,19327369674,9),(10938755392,2281701696,6),(64424510364,21474836872,7),(30161240960,25790775680,7),(38734397824,34363933056,6),(51674399744,34360280064,6),(39288046464,34984690048,7),(55969536000,38789529600,7),(60163097500,51573162376,7),(53956134930,53687697410,7),(38990419104,38923142304,7),(39212548736,34380710016,6),(43251966985,43218109449,7),(21642629780,21508407424,7),(39862672391,38788924419,7),(39246123028,38709248000,7),(66502718493,66493891593,10)]) (by decide +kernel) (bc (vc 0x2f07109a0e61271411821eb2172432842c531935d3863c740846c4a94c950a54b4e830c51668d6ce6cf7507917d28938d451b51c8d589ea5fa60b63 vgU649 rfl) (bc (vc 0x570820d51031441a61c52142462872e83083894253ac24f31164a68b6cc78d79a99ca5f vlc rfl) (bc (vc 0x2f07109a0e61271411821eb2172432842c531935d3863c740846c4a94c950a54b4e830c51668d6ce6cf7507917d28938d451b51c8d589ea5fa60b63 vgU653 rfl) (bc (vc 0xd04f0910d31151571991db21d2682a92c400536f0460814422ce4c34d25474c85496566ca74b88c99cb63 vix rfl) (bc (vc 0xd04f0910d31151571991db21d2682812ef2822833c42a94454c64474c844944a74b88cb63 vix rfl) (bc (vc 0x650820c31291441991c52062672872dc30834939b3e642b46d4ae4f150a58b5cc59564d38e5cf7507918128538d45da757758a5fae1ae2ba4 vgU665 rfl) (bc (vc 0x1b0510a50c210315c1b11d02052462a62dd32e34838936f0e75cb60c64164424774a84d88e8cf8da5e98d88deb22b23b24 vkq rfl) (bc (vc 0x1b06d0810c210315c1a71c42052462a92dd3073483893e642546e4af4f158a5cb60c64d38e58f7508118528938d481a75781881eae1ae2ae3ae4 vgU672 rfl) (bc (vc 0x280560930f111915c1811e52022692c33443cc3ce2055c621a2106875c87498ca5e65db9988deba4 viy rfl) (bc (vc 0x2704b08e0d11141571811e622824226f2c33843853866876c870988a6dbb63 viz rfl) (bc (vc 0x1004f0810c210315119b1dc21d2652a72f13043453065875c860964a5cb8ccba4 vld rfl) (bc (vc 0x560930c211915c1a51e82292713c33c45055c66477087498caba4 viy rfl) (bc (vc 0x2906c0990db1261421811c322724429a2dd33136f3953c64054474ab4c838a54958b4cc59638d4ce74f7917d08128938d47977a87ad81ea5f8a08a1b63 vle rfl) (bc (vc 0x130540a70ef1311421811d12172432882c732636c3893c52842d068a70b78c88d8ce89b8a889da5f8eab63b64 vlf rfl) (bc (vc 0x20ac0c310e1501991da21c2652a92eb3141131454043115085475c955554a74b78d7cca5f vlg rfl) (bc (vc 0x170410820d51031661841c52142462a52e832c40744841264a68b70c7cd69aaa0 vlc rfl) (bc (vc 0x530960c21031571991dc21d2652a82eb32f3713c43c54c65075c850964a50b78c88d8cea5fb63b64 vgU692 rfl) (bc (vc 0x2906c0990db1261411821c32272442852c630735d3883eb41a46d4af4f150954a58b38c41640d6ce6d574f7907d18128938d4a5fa60a61b63b64 vle rfl) (bc (vc 0x130540a70ef1311411821d12172432842c532636c3863c739038968a6cb7cc88d8ce89b89caa08ebb63b64 vlf rfl) (bc (vc 0xac0c310e1501991da21c2652842c53292c62eb5075485c954a74b78c7cd7dea5fa60 vlg rfl) (bc (vc 0x2704b08e0d11141571a61cd22826f0412c31d33853c21d038670a7877c88897aa7eb89db63 viz rfl) (bc (vc 0xd0470840811151570491c60432592a92ef0533964084454e839139d24f68c25b7cb80a95496c7eb961 vix rfl) (bc (vc 0xf0650810d110216d1b13033046458068c7ae1ba4 vju rfl) (bc (vc 0x450cd05915c1a51e82292712822c634c38b54f7877c98088ca7aa82c7ebba4 viy rfl) (bc (vc 0x160660a80ce1101511811d42022432972c43312c53862ee38748848939328f68a70b84c8cd71bb22ba4 vgU702 rfl) (bc (vc 0xf0650960d111316d1b101c3c20d91015040905c31187058468c7728ba4 vju rfl) (bc (vc 0xb06508a0d41161661ae1ef09a01c4014820d11035c41137057467c7848728769aa0b22 vjv rfl) (bc (vc 0x1004f0850c208815119b09c21d2652a72f130434130714d5865c360980b84a8cc86d82cba4 vld rfl) (bc (vc 0x804f0820d314715721b2442a82ef31d09108d26950914360651974c78b88a7ae89ea5fa63 vix rfl) (bc (vc 0xf0650820d110116d1b11c420824328a10b6458868c78aeba4 vju rfl) (bc (vc 0xb06508a0c11021661ae1ef203204645686847888b22b23 vjv rfl) (bc (vc 0x404608e0111021171a61cb22826f1d40933c30051c11e764a7887c988791a8ae7aa7eb viz rfl) (bc (vc 0x2c0410820c31041661851c62072482a72c930a34b38c3ed42546e4af4f164d68e6cf7d08118528938d481a81b81caa0aa2aa3aa4 vgU712 rfl) (bc (vc 0xb06508a0ef1101661831ee20118918e2c418210c6876c87c68456ad7db99caa0aa29ab vjv rfl) (bc (vc 0x310560860c210409c1a51c52012432a848b1d91e92538098478888ca86d8ee8ac8a18e3ba4 viy rfl) (bc (vc 0x2704b08e0d11141571a61c620424225d09c22f11b1c55c36011ca1d98098488878a886d8ac8a1b63 viz rfl) (bc (vc 0x904a09b0dc12616d1b11c11c25835c45858068c7ae1ba4 vjw rfl) (bc (vc 0x904a09b0dc12616d1b101104d2823813c44904c35944858868c74a78aeba4 vjw rfl) (bc (vc 0x1405d08e0d110b1571a81c620424212c09c23101b1c55c36016092597488078ca96f82981e964 vlh rfl) (bc (vc 0xe04f0910d41151571a71ed22f2712c13023033044453066c78088898caae1b63b64 vgv rfl) (bc (vc 0xe04f0810c31021571a71c42062452ad1d12551d41ef24b2316478498888ca91a8e2b63b64 vgv rfl) (bc (vc 0x1404108e0d11021571a81ec22f2712c33843853867077c88898caaa0b63b64 vlh rfl) (bc (vc 0xe04f0910d41151971c322d27128430131304b3c51ef44231044d1a76897088078ca95b82c9dd968964 vgv rfl) (bc (vc 0x904a09b0dc12616d1b11c300804429d58160260b7458068c7769ae1ba4 vjw rfl) (bc (vc 0x604f0910c31150171a71ed22f27128430b3410563c53144823d36497088478ca91a86885d924 vgv rfl) (bc (vc 0x2d04f0810cb1021511a51c322724426f3053066476c880988a81cae1b63 vgU729 rfl) (bc (vc 0x60440850540950171a71ed22f2712832c130234c38b40d40f6c77898088caa5fae1a64 vgv rfl) (bc (vc 0xe04f0820d41571a71ed22f27130131108409b14360664861d7498078ca91a82ca1ea24 vgv rfl) (bc (vc 0x710820c310415c19d1e522826b2852ee3063473883c942d44a48b4cc50d55b58e5cf6106515695125937547958168578988d989a9af8e781ea5fae18a2ae3 vgU747 rfl) vb))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgAll : vdl vd 12 := finish (bc sol495 (bc sol503 (bc sol507 (bc sol509 (bc sol510 (bc sol511 (bc sol751 (bc sol759 (bc sol763 (bc sol765 (bc sol766 (bc sol767 (bc sol879 (bc sol887 (bc sol891 (bc sol893 (bc sol894 (bc sol895 (bc sol943 (bc sol951 (bc sol955 (bc sol957 (bc sol958 (bc sol959 (bc sol975 (bc sol983 (bc sol987 (bc sol989 (bc sol990 (bc sol991 (bc sol1007 (bc sol1015 (bc sol1019 (bc sol1021 (bc sol1022 (bc sol1023 vb))))))))))))))))))))))))))))))))))))
def via : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[2,5]⟩,⟨.or,[3,6]⟩,⟨.and,[10,11]⟩,⟨.or,[7,12]⟩,⟨.or,[10,11]⟩,⟨.or,[1,14]⟩,⟨.or,[4,14]⟩,⟨.and,[13,15]⟩,⟨.or,[8,17]⟩,⟨.and,[16,18]⟩,⟨.or,[16,18]⟩,⟨.not,[19]⟩,⟨.and,[20,21]⟩],22⟩
end PEqualNP.Outside.V_meta_124019__k13_aux
theorem PEqualNP.Outside.V_meta_124019__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24724971 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24724971 (5 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_124019__k13_aux.via, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_124019__k13_aux.via], by decide,  by decide, by decide +kernel⟩, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_124019__k13_aux.lower PEqualNP.Outside.V_meta_124019__k13_aux.vgAll C hf rb hr
