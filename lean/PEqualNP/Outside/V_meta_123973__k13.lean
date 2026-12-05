import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP/Outside/V_meta_125399__k14.lean (bose317), Apache-2.0.
   Compact completion covers follow bose317's V_meta_125443__k15.lean.
   The projection/extension certificate below is generated independently. -/
namespace PEqualNP.Outside.V_meta_123973__k13_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def vbh : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => vbh k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, vbh k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, vbh k (insert z av))
def vaf : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => vaf u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, vaf u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, vaf u (insert z av0) av)
def vgr (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def va9 (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, vgr bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vl : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', va9 bop uop s z s' ∧ vl zs s'
variable {bop uop goal}
theorem vb7 {k n : ℕ} {av : Finset α} (h : vbh bop uop goal k av) (hle : k ≤ n) :
    vbh bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem vbz {k : ℕ} {av1 av2 : Finset α} (h : vbh bop uop goal k av1) (hsub : av1 ⊆ av2) :
    vbh bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem va3 {u : ℕ} {av0 av1 av2 : Finset α}
    (h : vaf bop uop u av0 av1) (hsub : av2 ⊆ av1) : vaf bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vd4 {u m : ℕ} {av0 av : Finset α}
    (hr : vaf bop uop u av0 av) (hb : vbh bop uop goal m av) :
    vbh bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using vbz hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vb9 {u : ℕ} {av0 av : Finset α} (h : vaf bop uop u av0 av) :
    vaf bop uop (u + 1) av0 av := Or.inl h
theorem vcs {u : ℕ} {av0 av : Finset α} (h : vaf bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    vaf bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem vct {u : ℕ} {av0 av : Finset α} (h : vaf bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    vaf bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : vaf bop uop u av0 s) (hs : va9 bop uop s z s') :
    vaf bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va3 (vcs hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va3 (vct hr ha hz) (Finset.insert_subset_insert z hsub)
theorem vdl {k : ℕ} {av : Finset α} (h : vbh bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, vl bop uop goal zs s := by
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
theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : vl bop uop goal zs s) :
    vbh bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, vbz hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, vbz hb hsub⟩)
theorem v6 {zs : List α} {s : Finset α} (h : vl bop uop goal zs s) :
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
    {zs : List α} {s : Finset α} (h : vl bop uop goal zs s) : ∃ w ∈ s, D w := by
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
theorem vbw (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : vl bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := v6 htl; rw [Finset.card_insert_of_notMem hzr] at ht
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
def vdq (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, vgr bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vbb : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', vdq bop uop ls s z s' ∧ vbb z zs s'
variable {bop uop goal}
theorem vn {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : vbb bop uop goal ls zs s) :
    vl bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : va9 bop uop s0 z1 s1) (h2 : va9 bop uop s1 z2 s2)
    (hnot : ¬ vdq bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, va9 bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, va9 bop uop s0 z2 sm ∧ va9 bop uop sm z1 s2) := by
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
def vel : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ vel xs ys)
  | _, _ => False
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : vel xs ys) :
    vel (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ vel ys xs := by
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
def v0 (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, va9 bop uop s0 z sm ∧ v0 bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : v0 bop uop p s0 s1) (h2 : v0 bop uop q s1 s2) :
    v0 bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : v0 bop uop p s0 s1) (h2 : va9 bop uop s1 z s2) :
    v0 bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : v0 bop uop p s0 s1) (h2 : vl bop uop goal q s1) :
    vl bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : v0 bop uop p s0 s) :
    vaf bop uop p.length av0 s := by
  have h0 : vaf bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      vaf bop uop u av0 s1 → v0 bop uop p s1 s2 → vaf bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vl bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, vl bop uop goal ys s') → ¬ vel ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      v0 bop uop pfx s0 s →
      vl bop uop goal sfx s →
      vbb bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : vdq bop uop (pfx.getLastD 0) s z2 s_next := by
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
        have hsplit : ∃ s_prev, v0 bop uop prev_rev.reverse s0 s_prev ∧ va9 bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, v0 bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, v0 bop uop L s_cur s_prev ∧ va9 bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold v0 at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold v0 at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, va9 bop uop s_cur u sm ∧ v0 bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : vaf bop uop prev_rev.reverse.length av0 s' :=
            va3 (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : vl bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : vbh bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : vbh bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            vd4 hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := vdl hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : vl bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : vel ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : v0 bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem vdn {k : ℕ} {av0 : Finset ℕ} (h : vbh bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, vbb bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := vdl h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vl bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vl bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vl bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, vl bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor
end Por
section Lists
theorem vc {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem vai {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma vgq {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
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
lemma vx (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma v8 (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma vex (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def ve (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma vde (x l : ℕ) : ve x l = (x / 64 ^ l) % 64 := by
  unfold ve
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma vw (x : ℕ) : ve x 0 = x % 64 := by rw [vde]; simp
lemma vv (x l : ℕ) : ve x (l + 1) = ve (x / 64) l := by
  rw [vde, vde, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma vap (x y l : ℕ) : ve (x &&& y) l = ve x l &&& ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vbv (x y l : ℕ) : ve (x ||| y) l = ve x l ||| ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vb0 : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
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
    have h0 : x % 64 + y % 64 < 64 := by simpa [vw] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, ve (x / 64) l + ve (y / 64) l < 64 := fun l hl => by
      simpa [vv] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [vw, vw, vw, hmod]
      | succ l => rw [vv, vv, vv, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vi : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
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
    have h0 : y % 64 ≤ x % 64 := by simpa [vw] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, ve (y / 64) l ≤ ve (x / 64) l := fun l hl => by
      simpa [vv] using hle (l + 1) (Nat.succ_lt_succ hl)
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
          have hhd : b % 64 ≤ a % 64 := by simpa [vw] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [vv] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [vw, vw, vw, hmod]
    | succ l => rw [vv, vv, vv, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def vj : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * vj L
def vz (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * vz K rest
lemma vaa : ∀ (L x : ℕ), x < 64 ^ L →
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
      | zero => rw [vw]; exact h0
      | succ l => rw [vv]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [vw] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [vv] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma vbj (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    vz K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, ve (vz K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [vz], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold vz
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [vw]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [vv]
        have hdiv : ((32 + K - p.2) + 64 * vz K rest) / 64 = vz K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vac {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma vga {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma vfa {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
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
lemma vas {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def vo (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma vgm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma vq (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v3 (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma vbd {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma vaq {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma vca {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : vo M' av (a &&& M')) (hb : vo M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    vo M' av (z &&& M') ∨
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
      · rw [v3] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, vaq (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, vaq (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma vcb {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : vo M' av (a &&& M')) (hz : z ∈ uopM M a) :
    vo M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [vbd hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def vf (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma vu (M' w : ℕ) : vf M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold vf; simp
theorem vah {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      vl (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, vo M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => vf M' w = true)).card ≤ zs.length ∧
        vbh (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : vf M' target = false := by
      cases h : vf M' target
      · rfl
      · rcases (vu M' target).mp h with h0 | h1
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
    have hinv_rest : ∀ w ∈ rest, vo M' av (w &&& M') := fun w hw =>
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
        rw [vu] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [vq]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [v3]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : vf M' a = true ∨ vf M' b = true ∨ vf M' z = true
      · have hz_in : vo M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (vu M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vq, h0]; left; simp
              · rw [v3, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vq, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [v3, h1, Nat.or_comm, vaq (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vu M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vq, h0]; left; simp
              · rw [v3, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vq, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [v3, h1, vaq (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vu M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vo M' av (w &&& M') := fun w hw =>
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
        rcases vca av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vo M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, vo M' (insert (z &&& M') av) (w &&& M') := by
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
        rw [hzeq, Bool.eq_iff_iff, vu, vu, vbd hsub]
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
      · have hz_in : vo M' av (z &&& M') := by
          rcases (vu M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vo M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases vcb hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vo M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, vo M' (insert (z &&& M') av) (w &&& M') := by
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
theorem vds (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
lemma vd1 {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma v5 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, vds, vd1]
lemma v4 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, vds, vd1]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v5, v5, v5]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v5, v5, v5]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v4, v4, v4]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v4, v4, v4]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v5, v5]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v4, v4]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def vat (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma vcj (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ vat M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [vat, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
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
theorem vff (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem vby (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def vgp (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def vfc (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : vgp ls a b s = true := by
  unfold vgp; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : vfc ls a s = true := by
  unfold vfc; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def vy (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem vbl (d : Bool) : vy d [] = 0 := rfl
theorem vam (d : Bool) (w : W) (ws : List W) : vy d (w :: ws) = (wsep d w) ||| vy d ws := rfl
theorem veu (d : Bool) (l1 l2 : List W) : vy d (l1 ++ l2) = vy d l1 ||| vy d l2 := by
  induction l1 with
  | nil => simp [vbl]
  | cons x xs ih => simp [vam, ih, Nat.or_assoc]
theorem vci (d : Bool) (ws : List W) (r : ℕ) :
    (vy d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [vbl]
  | cons w ws ih => simp [vam, ih]
def vbr (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (vy true tl) (fun suf =>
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
def vdc (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (vbr m60 ws 0 0) true (Nat.beq (vy false ws) m60)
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
def va0 (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem vd2 {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    va0 cell z ws = true := by
  unfold va0; simp only [brec, memW_eq]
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
theorem vhy (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def vbm (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem vdd (target : ℕ) (ws : List W) : vbm target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [vbm]; rfl
    | cons _ _ => simp [vbm]
def vbp (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def vc0 (cell target ngoal : ℕ) (ws : List W) : Bool :=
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
theorem vhx (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def vcy (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (vdc m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (vy false c) m60))
    chkT
def vj8 (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (vy d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vcy m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vcy m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vcy m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (vcy m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))
def vj9 (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vj8 m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (va0 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vj9 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (vgp ls a.tt b.tt tt)
def vhc (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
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
def vhd (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (vhc cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def vka (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (vy d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vcy m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (vcy m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def vkb (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vka m60 guard d maxNext sz next a preCut pre post tt pz0)
        (va0 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vkb cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (vfc ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def vgc (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (vbm target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (vhd cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (vhd cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (vy false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def vdi (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vbm target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbp target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vc0 cell target ngoal ws)
            (fun k2 _ => vgc cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def vb3 (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (vy false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if vdc m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem vf2 (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    vcy m60 chkT chkS next ls pz c = (vb3 m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold vcy vb3; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (vy false c) m60 <;> cases vdc m60 c <;> simp
def va8 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !vgp ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va0 cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor pmCut (vy d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then vb3 m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then vb3 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then vb3 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then vb3 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def vbc (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    va8 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    va8 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    vbc cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def vak (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    vbc cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    vak cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def vcg (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !vfc ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va0 cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (vy d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then vb3 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then vb3 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def vgb (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    vcg cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    vgb cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def vek (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (vy false st0.ws) m60 then vak cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    vak cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    vgb cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma vdp {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem vhu (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (va8 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne vj9 vj8 va8 rOfW
  simp only [vff, brec, vhy, vby, vf2]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases vgp ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va0 cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdp, hd, Bool.and_assoc]
  · cases vgp ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va0 cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdp, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      vhc cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (vbc cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (vhc cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [vff, brec, brec, ih, vhu, vhu]
    simp only [vbc, List.any_append]
    cases (va8 cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (va8 cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      vhd cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vak cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (vhd cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (vhc cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [vff, brec, ih, bInner_eq]
    simp only [vak, List.any_append]
    cases (vbc cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (vcg cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne vkb vka vcg
  simp only [vff, brec, vhy, vby, vf2]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases vfc ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases va0 cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, vdp, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vgb cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [vgb, List.any_append]
    cases (vcg cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem ve3 (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    vgc cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (vbm target st0.ws || (vek cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold vgc vek
  simp only [vff, vby, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (vy false st0.ws) m60 <;> simp
theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vbm target s.ws) = true)
    (h2 : (L.flatMap (vek cell m60 guard (k + 2))).all
      (fun (s : St) => !vdi cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vdi cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !vgc cell target m60 guard (k + 2) (vdi cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [ve3]
  have hng : vbm target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (vek cell m60 guard (k + 2) s).any (fun c => vdi cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (vek cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def va5 (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (vy (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then vdc m60 l else true)
end FastEval
section Soundness
def vdo (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, ve x l ≤ 1 ∧ (ve x l = 1 → P l)
def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  vdo w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  vdo w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : vdo w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : vdo w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc
lemma v9 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    vdo w.c lanes.length (fun l => vf (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ vas hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, vbv]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := vga ha1 hb1
  refine ⟨h1, fun he => (vu _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma vav {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v5, v4]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbk {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v5, v4]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma va4 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, v5, v4]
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
  · refine ⟨vas ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [vbv]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vga u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vq]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨vac ha.hb.1, fun l hl => ?_⟩
    rw [vap]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vfa u1 v1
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
  · rw [v3, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨vac ha.ha.1, fun l hl => ?_⟩
    rw [vap]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vfa u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v3, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨vas ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [vbv]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vga u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v3]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, vaq (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, vaq (by rw [Nat.and_assoc, Nat.and_self])]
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
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v5, v4]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbd (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbd (hL_sub _ hmem), hP he, Nat.xor_zero]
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
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vap, vbv]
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
lemma vd0 (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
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
lemma v7 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    vy true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vci, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [va4 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [va4 (hwf w hw)] at hwr; simp [hr] at hwr
lemma vaj {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    vy false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := v6 h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [vci, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := vbw (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (vd0 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [vav (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [vav (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), vl (bopM M) (uopM M) target zs s → s.card = zs.length →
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
    have htcard := v6 htl; rw [Finset.card_insert_of_notMem hzr] at htcard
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
        obtain ⟨w, hw, hd⟩ := vbw (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (vd0 M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases vd0 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
                rcases vd0 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
      obtain ⟨w, hw, hd⟩ := vbw (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (vd0 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma vdg {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (vy true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, v8, v8]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, vci, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va4 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va4 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [va4 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      vbr (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, v8]; apply Nat.eq_of_testBit_eq; intro r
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
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (vy true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (vbr (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (vbr (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (vbr (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (vbr (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, vff, brec]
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
        rw [v8, Nat.testBit_lor, vav hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [v8, Nat.testBit_lor, vx, vbk hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [v8, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [v8, Nat.testBit_lor, vav hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [v8, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [v8, Nat.testBit_lor, vx, vbk hwf_w]; simp [hr, hu1, hu2]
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
          · right; left; rw [v8, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, v8, Nat.testBit_lor, vav hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [v8, Nat.testBit_lor, vx, vbk hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := vdg rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
            · left; rw [v8, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [v8, Nat.testBit_lor, vav hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, v8, Nat.testBit_lor, vx, vbk hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := vdg rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, vby, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := vdg rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := vdg rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma va7 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    vdc (2 ^ pairs.length - 1) ws = true := by
  unfold vdc; rw [brec]
  by_cases h0 : Nat.beq (vy false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := v6 h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := vaj hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma vbq {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    vbp target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := vai hnd h
    simp [vbp, vby, ha]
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
        · rcases hz.1 with he | he <;> simp [vbp, vby, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [vbp, vby, Bool.or_eq_true, Nat.beq_eq, vx]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [vbp, vby, Bool.or_eq_true, Nat.beq_eq, v8]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := vai hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [vbp, vby, hx, hae]
lemma vcr {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    vc0 M target (M ^^^ target) ws = true := by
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
  · have hr1 := vbq hnd h h1
    cases ws with
    | nil => simp [vbp] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [vc0, vbp] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [vbp, vby, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [vc0, vff, vby, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [vbp] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := v6 h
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
            simp [vc0, vby, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [vc0, vff, vby, Bool.or_eq_true, Nat.beq_eq, vx, v8, vex]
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
            simp only [vc0, vff, vby, Bool.or_eq_true, Nat.beq_eq, vx, v8]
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
def vk (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => ve w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    vk ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => vf (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [vk]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (v9 hwf_w).2 l hl
    simp only [vk, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => vf (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : vf (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold vk at iht; omega
    · have hc0 : ve w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def vbf (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    ve pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      vaf (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, vo M_l av (w.tt &&& M_l)) ∧
      ve pz l + lb_l + vk ws l = 32 + u + k
lemma va1 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbf avM_fn lanes k pz ws)
    (htr : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& vj lanes.length = vj lanes.length := by
  rw [vaa lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, vo (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := vah hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := vd4 hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (vb7 hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ va8 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (vy d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ va8 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (vy d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ vbc cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vbc, List.mem_append, List.reverse_nil, vbl, v8, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vbc, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vam, v8, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ va8 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (vy d l0)) (vy d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ va8 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (vy d l0)) (vy d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ vak cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, vak, List.mem_append, List.reverse_nil, vbl, v8, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, vak, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, vam, v8, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ vcg cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (vy d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ vgb cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vgb, List.mem_append, List.reverse_nil, vbl, v8, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vgb, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vam, v8, Nat.or_assoc] using hc
lemma vd6 {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : vk l1 l = vk l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : vbf avM_fn lanes (k + 1) pz ws)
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
    vbf avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧
      ve pz0 l + ve nw.c l = ve pz l + ve (a.c &&& b.c) l) := by
  have hac_bl := v9 hwf_a
  have hbc_bl := v9 hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := vac hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact vas (vas hwf_a.ha.1 hwf_b.ha.1) (vac hwf_a.hb.1)
    · exact vas (vac hwf_a.ha.1) (vas hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, ve nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vap, vbv]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, ve (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [vap]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (vfa h1 h2).1
  have hadd := vb0 lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := vi lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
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
        vaf (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), vo M_l av' (w.tt &&& M_l)) ∧
        ve ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + vk (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vk ws l = ve a.c l + ve b.c l + vk r l := by
      rw [vd6 hperm l]; simp only [vk, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : vk (nw :: r) l = ve nw.c l + vk r l := by
      simp only [vk, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : ve a.c l = 0 ∧ ve b.c l = 0
    · rcases vca av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, vb9 hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [vap, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcs hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [vap, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : ve a.c l = 1 ∨ ve b.c l = 1 := by omega
      have hz_in : vo (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (vu _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vq, h0]; left; simp
            · rw [v3, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vq, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [v3, h1, Nat.or_comm, vaq (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (vu _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vq, h0]; left; simp
            · rw [v3, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vq, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [v3, h1, vaq (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [vap] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := vi lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vk (nw :: b :: r) l = ve b.c l + vk (nw :: r) l := by
      simp only [vk, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vi lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vk (nw :: a :: r) l = ve a.c l + vk (nw :: r) l := by
      simp only [vk, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vi lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := vi lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vk (nw :: a :: b :: r) l = ve a.c l + ve b.c l + vk (nw :: r) l := by
      simp only [vk, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : vbf avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ ve pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    vbf avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧ ve pz0 l = ve pz l - ve a.c l) := by
  have hac_bl := v9 hwf_a
  have hsub0 := vi lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vaf (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), vo M_l av' (w.tt &&& M_l)) ∧
        ve (pz - a.c) l + lb_l + vk (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vk ws l = ve a.c l + vk r l := by
      rw [vd6 hperm l]; simp only [vk, List.map_cons, List.sum_cons]
    have hsum_nwr : vk (nw :: r) l = ve a.c l + vk r l := by
      simp only [vk, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : ve a.c l = 0
    · rcases vcb (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, vb9 hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vct hr_av ha' hz', ?_, by omega⟩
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
      have hz_in : vo (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, vbd (hL_sub _ hmem)]
        rcases (vu _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
  · have hsa := vi lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vk (nw :: a :: r) l = ve a.c l + vk (nw :: r) l := by
      simp only [vk, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma vf4 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbf avM_fn lanes (k + 3) pz ws)
    (hpor : vbb (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ vek M (2 ^ pairs.length - 1) (vj lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        vbf avM_fn lanes (k + 2) c.pz c.ws ∧
        vbb (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := vn hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := vai hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := vn htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := v6 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ ve pz l :=
      (vaa lanes.length pz hinv.1).mp (va1 hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := vj lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ vb3 m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold vb3; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := va7 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := vaj hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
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
            (cws.map W.tt).toFinset = insert z rest → vy d cws = m60) →
          ∃ c ∈ vak M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              vbf avM_fn lanes (k + 2) c.pz c.ws ∧
              vbb (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have hfr : va0 M z ws = true :=
          vd2 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : vgp ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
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
        have hstep_inv' : vbf avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := va1 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [vaa lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (vaa lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : ve cpz l ≤ ve pz0 l := by
            rw [hcpz_eq]
            have hac_bl := v9 hwf_a; have hbc_bl := v9 hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ ve pz0 j := by
              intro j hj
              have hq : ve pz0 j + ve nw.c j = ve pz j + ve (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (v9 hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(vi lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(vi lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := vi lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := vi lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : vy d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (vy d l0)) (vy d l1)) (vy d post) = vy d r := by
          simp [r, veu, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ va8 M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (vy d l0)) (vy d l1)) r post isOr := by
          unfold va8
          have hpor' : vgp ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vx, v8, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, vx, v8, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : va0 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vx, v8, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (vy d l0)) (vy d l1)) (vy d post)) (if d then zs1 else zs0) =
              wsep d nw ||| vy d r := by
            rw [hbase_cut, v8, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (vy d l0)) (vy d l1)) (vy d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| vy d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, vx, v8, vex] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| vy d r) m60 = true := by simpa [Nat.beq_eq, vam] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| vy d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, v8, ← hcut, vam, vam]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (vy d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| vy d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, v8, ← hcut, vam, vam]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (vy d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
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
        have hmem_out : ⟨z, cpz, cws⟩ ∈ vak M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ vak M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold vek; simp only [vhx]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → vy false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact vaj hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vgq hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (vgm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := vaj hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vgq hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => v7 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (vgm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => v7 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : va0 M z ws = true :=
        vd2 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : vfc ls a.tt z = true := porOk1_of ls a.tt z (by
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
      have hcpz_gd : cpz &&& gd = gd := va1 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [vaa lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (vaa lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := v9 hwf_a
          have hsa := vi lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : vy true cws = m60 := v7 hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (vy true l0)) (vy true post) = vy true r := by
        simp [r, veu]
      have hun : ⟨z, cpz, cws⟩ ∈ vcg M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (vy true l0)) r post := by
        unfold vcg
        have hpor' : vfc ls a.tt (Nat.xor M a.tt) = true := by simpa [vex, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : va0 M (Nat.xor M a.tt) ws = true := by simpa [vex, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (vy true l0)) (vy true post)) a.s1 = wsep true nw ||| vy true r := by
          rw [hbase_cut, v8, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| vy true r) m60 = true := by simpa [Nat.beq_eq, vam] using hcut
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
      have hmem_un : ⟨z, cpz, cws⟩ ∈ vgb M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ vgb M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold vek; simp only [vhx]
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
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbf avM_fn lanes k pz ws →
      vbb (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vdi M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vai hnd hpor
    simp [vdi, vdd, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbq hnd (vn hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcr hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vn hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change vgc M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vdi M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ls pz ws = true
        have hst := ve3 M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vdi M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vdd, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vf4 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def van (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * van tt rest
def vao (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * vao tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdo (van tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [van], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold van
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vw]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * van tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vx] using he
      | succ l =>
        rw [vv]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * van tt rest) / 64 =
            van tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdo (vao tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [vao], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vao
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vw]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vao tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vx] using he
      | succ l =>
        rw [vv]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vao tt rest) / 64 =
            vao tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma vem {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, ve (sumC ws) l = vk ws l ∧ vk ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, vk, vde], by simp [vk]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := v9 hwf_w
    have hadd := vb0 lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change ve (w.c + sumC rest) l = ve w.c l + vk rest l ∧
      ve w.c l + vk rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def vb6 : ℕ := 68719476735
def vg : ℕ := 22658507
lemma hCELL_def : vb6 = 2 ^ NM - 1 := by decide +kernel
lemma vbe (r : ℕ) : vb6.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def vaw : ℕ := 25
def vd : ℕ := 33554431
lemma vgn : vd = 2 ^ vaw - 1 := by decide +kernel
lemma vb1 (r : ℕ) : vd.testBit r = decide (r < vaw) := by
 rw [vgn, Nat.testBit_two_pow_sub_one]

def vhb : List (Fin 5 × Fin 5) := [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def vdz : List (List Bool) := vhb.map oneRow
def vbt : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def avM (M : ℕ) : Finset ℕ := (vbt.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vcx (M k : ℕ) : Prop := ¬ vbh (bopM M) (uopM M) (vg &&& M) k (avM M)
def vet (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (van w.tt lanes) && Nat.beq w.b (vao w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := van w lanes
  let b := vao w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def va6 : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then va6 xs acc else va6 xs (x :: acc)
lemma vej {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : vet M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold vet at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, vx, v8, vex] at h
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
theorem vab (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, vds, getD_map_row]
theorem vfe {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem vfd {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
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
theorem vfb (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem vg5 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vab, vab, vfb]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (vfe h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [vfd (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vab, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (vfe h)]; exact hi)
  · rw [vfd (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = vaw) (i r : ℕ) (hr : vaw ≤ r) :
    (beh W i).testBit r = false := by
  rw [vab, vfd (by omega)]; rfl
lemma vgo {x : ℕ} (hx : ∀ r, vaw ≤ r → x.testBit r = false) : x &&& vd = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, vb1]
  by_cases h : r < vaw <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma vhf {x : ℕ} (hx : ∀ r, vaw ≤ r → x.testBit r = false) : x ||| vd = vd := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, vb1]
  by_cases h : r < vaw <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def vg7 (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem vce {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = vaw) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < vaw → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (vaw ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vab, vfb]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (vfe h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = vaw) (av : Finset ℕ) (hinv : ∀ i, vo vd av (beh W i))
    (g : Gate) (hg : vg7 g) :
    ∃ z, (vo vd av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM vd a b) ∨
        (∃ a ∈ av, z ∈ uopM vd a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, vaw ≤ r → vd.testBit r = false := fun r hr => by rw [vb1]; simp; omega
  have hmk' : ∀ r, r < vaw → vd.testBit r = true := fun r hr => by rw [vb1]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vce hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), vce hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vce hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), vce hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vab, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), vce hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vab, GateOp.eval], hi i r⟩
    · refine ⟨vd ^^^ beh W i, ?_, vce hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vab, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, vce hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, vgo (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, vgo (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vab, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, vce hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, vhf (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, vhf (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vab, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨vd ^^^ beh W i, ?_, vce hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vab, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def vfg (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, vfg gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [vfg]
  | cons g gs ih => intro W; show vfg gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, vg7 g)
    (ht0 : vg ≠ 0) (ht1 : vg ≠ vd) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = vaw →
      (∀ i, vo vd av (beh W i)) → ∀ o, beh (vfg gs W) o = vg →
      vbh (bopM vd) (uopM vd) vg gs.length av := by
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
    have hN' : (W.map (fun w => step w g)).length = vaw := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, vo vd av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [vg5 hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, vo vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vg5 hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, vo vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vg5 hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : vdz.length = vaw := by decide +kernel
lemma vhw : ∀ w ∈ vdz, w.length = 10 := by decide +kernel
lemma vb2 : vg ≠ 0 ∧ vg ≠ vd ∧ vg &&& vd = vg := by decide +kernel
lemma hINP_cov : (List.range 10).all (fun i =>
    let x := beh vdz i
    Nat.beq x 0 || Nat.beq x vd || (vbt.map (fun u => Nat.land u vd)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (vhb.map (fun p => (22658507 : ℕ).testBit (5 * p.1.val + p.2.val))) = vg := by decide +kernel
def var (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (var i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [var]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [var, if_pos h] using h
    · simp only [var, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [var, if_pos h] using h.symm
    · simp only [var, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold var
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def vm : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => var i j (vm xs w)
def vch : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (vch xs)
theorem vau (xs : List (Nat × Nat)) (w k : Nat) :
    (vm xs w).testBit k = w.testBit (vch xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (vm xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (vch xs).surjective k
  simpa only [vau] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    vm xs (a &&& b) = vm xs a &&& vm xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vau, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    vm xs (a ||| b) = vm xs a ||| vm xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vau, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    vm xs (a ^^^ b) = vm xs a ^^^ vm xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vau, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : vm xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [vau]
theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    vbh (bopM m) (uopM m) g k s →
    vbh (bopM (vm xs m)) (uopM (vm xs m))
      (vm xs g) k (s.image (vm xs)) := by
  let f := vm xs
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
def vbg (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbh (bopM M) (uopM M) (vg &&& M) k (avMA M A)
def vd3 : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: vd3 xs (am / 2) else vd3 xs (am / 2)
def inpA (am : ℕ) : List ℕ := vd3 vbt am
theorem subRefute_of_all {M k : ℕ} (h : vbg M vbt k) : vcx M k := h
def vdy (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbb (bopM M) (uopM M) (vg &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : vdy M A K []) :
    vbg M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdn hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vdr (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def vbi (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := vat M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (va6 raw []).map (mkW pairs lanes)
def vdb (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vat M target (List.range NM)
  Nat.beq (Nat.land M vb6) M &&
  Nat.beq target (Nat.land vg M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (vz K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vg p.1) 0 && !Nat.beq (Nat.land vg p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vet M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
def vei (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vat M target (List.range NM)
  Nat.beq (Nat.land M vb6) M &&
  Nat.beq target (Nat.land vg M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (vz K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vg p.1) 0 && !Nat.beq (Nat.land vg p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vdb M target ngoal m60 guard binit K lanes inpw A =
      (vei M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vet M (vat M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vcz : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ va6 xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [va6]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [va6, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [va6, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem vdm : ∀ (xs acc : List ℕ), acc.Nodup → (va6 xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [va6]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [va6, if_pos hc]; exact ih acc h
    · rw [va6, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem vdf (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (vbi M target lanes A).map W.tt =
      va6 ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem vf3 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    vet M pairs lanes (mkW pairs lanes y) = true := by
  have e : vet M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (van y lanes) (van y lanes) && Nat.beq (vao y lanes) (vao y lanes) &&
      Nat.beq (Nat.lor (van y lanes) (vao y lanes))
        (Nat.lor (van y lanes) (vao y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem vbx {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ vbi M target lanes A) :
    ∃ x ∈ A, w = mkW (vat M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [vbi, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (vcz _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vei M target ngoal m60 guard binit K lanes = true) :
    vdb M target ngoal m60 guard binit K lanes (vbi M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vdf]; exact vdm _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbx hw
    exact vf3 (by rw [vx, vx, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbi M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vdf]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vcz _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbx hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
def vgs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: vgs n (Nat.div h 4096)
abbrev vhg (h : ℕ) : List (ℕ × ℕ) := vgs 96 h

theorem vcf (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vbm target s.ws) = true)
    (h2 : (L.flatMap (vek cell m60 guard (k + 2))).all
      (fun (s : St) => !vdi cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vdi cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true :=
  expand_refute cell target ngoal m60 guard k L h1 h2
theorem vbo : ∀ (L : List ℕ) (am : ℕ), (vd3 L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [vd3]
    split_ifs
    · exact (vbo xs (am / 2)).cons₂ x
    · exact (vbo xs (am / 2)).cons x
lemma inpAll_cell_nodup : (vbt.map (· &&& vd)).Nodup := by decide +kernel
def vhv (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms vd) Ms && !Nat.beq (Nat.land vg Ms) 0 &&
  !Nat.beq (Nat.land vg Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem vbn {Ms Ks K m : ℕ} (h : vhv Ms Ks K (inpA m) = true) (hL : vbg Ms (inpA m) Ks) :
    vdy vd (inpA m) K (inpA m) := by
  unfold vhv at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩ := h
  have hsub : Ms &&& vd = Ms := Nat.eq_of_beq_eq_true hsubb
  have ht0 : vg &&& Ms ≠ 0 := fun he => by simp [vx, he] at ht0b
  have ht1 : vg &&& Ms ≠ Ms := fun he => by simp [vx, he] at ht1b
  have hlen : K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks :=
    Nat.le_of_ble_eq_true hlenb
  have hcm : ∀ u : ℕ, (u &&& vd) &&& Ms = u &&& Ms := fun u => by
    rw [Nat.and_assoc, Nat.and_comm vd Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr := vn hpor
  have hinv : ∀ w ∈ S, vo Ms (avMA Ms (inpA m)) (w &&& Ms) := by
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
  obtain ⟨mc, hmc, hb⟩ := vah (M := vd) (M' := Ms)
    (target := vg &&& vd) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => vf Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& vd)).Sublist (vbt.map (· &&& vd)) :=
      (List.filter_sublist.trans (vbo vbt m)).map _
    have hnd := inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f := (· &&& vd)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (vu _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK : mc ≤ Ks := by omega
  have hb2 := vb7 hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vdb M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vbg p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => vdr M req l && va5 m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ vbb (bopM M) (uopM M) (vg &&& M) 0 zs (l.map W.tt).toFinset) :
    vdy M A K req := by
  unfold vdb at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vx, vex,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vat M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcj M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    vej (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbb (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vn hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v6 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbj K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vem hwf_l (by omega)
  have hsub_bi := vi lanes.length (vz K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbf (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact va1 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v7 hpairs hwf_l htr'
      rw [hl, vbl] at h1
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
              rw [Nat.testBit_land, vbe] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vbe] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vat, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va5 m60 guard binit K l = true := by
    unfold va5
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vx]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v7 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vaj hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va7 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdr M req l = true := by
    simp only [vdr, List.all_eq_true, vx, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdr M req l && va5 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (vat vd vg (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (vei vd vg (Nat.xor vd vg) m60F 0 0 K [] &&
      (((vbi vd vg [] vbt).sublists.filter (va5 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& vd)))) = true)
    (every : ∀ m ∈ masks, vdy vd (inpA m) K (inpA m)) : vbg vd vbt K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := vbt) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : va5 m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((vbi vd vg [] vbt).sublists.filter (va5 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& vd) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := vbx (hlsub.subset hw)
    have htt : w.tt = y &&& vd := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [vx, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [vx, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev root (a:Nat):=vdy vd (inpA a) 12 (inpA a)
def vhe : List Nat := [495, 503, 507, 509, 510, 511, 751, 759, 763, 765, 766, 767, 879, 887, 891, 893, 894, 895, 943, 951, 955, 957, 958, 959, 975, 983, 987, 989, 990, 991, 1007, 1015, 1019, 1021, 1022, 1023]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈vhe,root a):vcx vd 12 :=
 subRefute_of_all (coverTop (masks:=vhe) (by decide +kernel) ha)
theorem refute_core (main_refute:vcx vd 12) (C : Circuit) (hF : ∀ g ∈ C.gates, vg7 g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (22658507 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, vo vd (avM vd) (beh vdz i) := by
    intro i; by_cases h : i < 10
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh vdz i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh vdz i = vd
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond vhw (Nat.le_of_not_lt h))
  have hfin : beh (vfg C.gates vdz) C.output = vg := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold vdz; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := vb7 (to_buildM C.gates hF vb2.1 vb2.2.1 10 vdz (avM vd) vhw hX_len hinv C.output hfin) hs
  rw [← vb2.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:vcx vd 12) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 10 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 5) =>
      (22658507 : ℕ).testBit (5 * u.val + v.val)) C) : 13 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_123973__k13_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_123973__k13_aux
namespace PEqualNP.Outside.V_meta_123973__k13_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E : Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: vgr (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ vgr (bopM E) (uopM E) (a.image f) w := by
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
        ∃ w,w &&& M=z ∧ vgr (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w :=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [vq,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [v3,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [vbd sub,hx,Finset.mem_singleton.mp hm]
    exact ⟨_,hw,Or.inr ⟨f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ hw nf⟩⟩⟩
lemma ext_trace {M E t:Nat} (sub:M &&& E=M) (zs:List Nat):
    ∀ (s:Finset Nat) (f:Nat → Nat), vl (bopM M) (uopM M) t zs s →
      (∀x∈s,f x &&& M=x) →
      ∃ y vs,y &&& M=t ∧ vs.length=zs.length ∧ vl (bopM E) (uopM E) y vs (s.image f) := by
  induction zs with
  | nil =>
    intro s f tr ok
    change s={t} at tr
    subst s
    exact ⟨f t,[],ok t (by simp),rfl,by simp [vl]⟩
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
def Y (j:Nat):Nat:=22658507+33554432*j
lemma ext_range (d y:Nat) (hy:y &&& vd=vg) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [vgn,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%33554432=22658507 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(33554432*2^d)=22658507+33554432*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 33554432 (2^d))
  have hb:=Nat.mod_lt y (show 0<33554432*2^d by positivity)
  refine ⟨y%(33554432*2^d)/33554432,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def vr (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbh (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def ve9 (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbb (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem va2 {M K : ℕ} {A : List ℕ} (h : ve9 Q M A K []) :
    vr Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdn hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vax (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vat M target (List.range NM)
  Nat.beq (Nat.land M vb6) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (vz K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vet M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vax Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vr Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vdr M req l && va5 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdi M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    ve9 Q M A K req := by
  unfold vax at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vx, vex,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vat M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcj M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    vej (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbb (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vn hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v6 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbj K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vem hwf_l (by omega)
  have hsub_bi := vi lanes.length (vz K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbf (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact va1 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v7 hpairs hwf_l htr'
      rw [hl, vbl] at h1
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
              rw [Nat.testBit_land, vbe] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vbe] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vat, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va5 m60 guard binit K l = true := by
    unfold va5
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vx]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v7 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vaj hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va7 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdr M req l = true := by
    simp only [vdr, List.all_eq_true, vx, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdr M req l && va5 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vdi M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem vb8 (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => vdr M [] l && p l) = L.filter p := by
  have h : (fun l => vdr M [] l && p l) = p := by
    funext l; simp [vdr]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : vax Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vr Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va5 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdi M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vr Q M A K := by
  refine va2 (prove_rootFreeV (req := []) hchk hL ?_)
  rw [vb8]; exact hRoots
def vbu (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vat M target (List.range NM)
  Nat.beq (Nat.land M vb6) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (vz K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vax Q M target ngoal m60 guard binit K lanes inpw A =
      (vbu Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vet M (vat M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vdk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vbu Q M target ngoal m60 guard binit K lanes = true) :
    vax Q M target ngoal m60 guard binit K lanes (vbi M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vdf]; exact vdm _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbx hw
    exact vf3 (by rw [vx, vx, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbi M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vdf]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vcz _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbx hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem va {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : vbu Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vr Q p.1 A (p.2 - 1))
    (hRoots : (((vbi M target lanes A).sublists.filter (va5 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdi M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vr Q M A K :=
  prove_submatAV (vdk hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_123973__k13_aux
namespace PEqualNP.Outside.V_meta_123973__k13_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬vbh (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=vm (vhg code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (vhg code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤12 →
 ¬vl (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vj7 (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (12≤k+(U.toFinset.filter (fun w=>vf m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vj7 d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vj7,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv : ∀ w ∈ U.toFinset, vo m (avMA m U) (w &&& m) := by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=vah sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (vb7 hb (by omega))
lemma vay (a d:Nat) (U:List Nat) (f:Nat → Nat)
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
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (vn tr) hok
 have et:vg &&& vd=vg:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_123973__k13_aux
namespace PEqualNP.Outside.V_meta_123973__k13_aux
abbrev ve8:=Nat × Nat × List Nat
def vhz (M T:Nat) (b:ve8):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ vr T b.1 b.2.2 b.2.1
def vg8 (M T:Nat) (b:ve8):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(vat m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && vbu T m t (m ^^^ t) q 0 0 k [] &&
 (((vbi m t [] b.2.2).sublists.filter (va5 q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !vdi m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:ve8} (h:vg8 M T b=true):vhz M T b:=by
 simp only [vg8,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,va hk vc hv⟩
def evB (b:ve8) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (vf b.1)).length)) &&
 words.all (fun x=>vf b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → vl (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma safeB {M T} {b:ve8} (h:vhz M T b):Safe M T (evB b):=by
 intro k ws zs nd tr hl
 cases he:evB b k ws with
 | false=>rfl
 | true=>
  exfalso
  simp only [evB,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at he
  obtain ⟨hs,h0,h1,hb⟩:=h
  let xs:=ws.map W.tt
  have inv:∀x∈xs.toFinset,vo b.1 (avMA b.1 b.2.2) (x &&& b.1):=by
   intro x hx
   by_cases e:x &&& b.1=0
   · exact Or.inl e
   by_cases g:x &&& b.1=b.1
   · exact Or.inr (Or.inl g)
   rcases he.2 x (List.mem_toFinset.mp hx) with a|a
   · rcases (vu _ _).mp a with a|a <;> contradiction
   · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
       (List.mem_map.mpr ⟨_,a,by rw [Nat.and_assoc,Nat.and_self]⟩),e,g⟩))
  have eq: (xs.filter (vf b.1)).toFinset=xs.toFinset.filter (fun w=>vf b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (vf b.1))
  change (xs.filter (vf b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=vah hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (vb7 hv (by omega))
inductive vdh where
| leaf : ve8 → vdh
| branch : Nat → vdh → vdh → vdh
def vd7 (M T:Nat):vdh → Bool
| .leaf b => vg8 M T b
| .branch _ l r => vd7 M T l && vd7 M T r
def vhr (x:Nat):vdh → ve8
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then vhr x l else vhr x r
lemma goodPick {M T} (t:vdh) (x:Nat) (h:vd7 M T t=true):vhz M T (vhr x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [vd7,Bool.and_eq_true] at h
  simp only [vhr];split
  · exact il h.1
  · exact ir h.2
def vjx : vdh → List ve8
 | .leaf x => [x]
 | .branch _ a b => vjx a ++ vjx b
def vd8 (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vbm target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbp target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vc0 cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (vgc cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M target f) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbf avM_fn lanes k pz ws →
      vbb (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vd8 f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vai hnd hpor
    simp [vd8, vdd, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbq hnd (vn hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcr hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vn hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive:=fun _=>Bool) (vgc M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vd8 f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (vn hpor) hle]
        dsimp only
        have hst := ve3 M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vd8 f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vdd, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vf4 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vax Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vr Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vdr M req l && va5 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd8 f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    ve9 Q M A K req := by
  unfold vax at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vx, vex,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vat M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcj M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    vej (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbb (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vn hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v6 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbj K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vem hwf_l (by omega)
  have hsub_bi := vi lanes.length (vz K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbf (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact va1 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v7 hpairs hwf_l htr'
      rw [hl, vbl] at h1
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
              rw [Nat.testBit_land, vbe] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vbe] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vat, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va5 m60 guard binit K l = true := by
    unfold va5
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vx]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v7 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vaj hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va7 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdr M req l = true := by
    simp only [vdr, List.all_eq_true, vx, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdr M req l && va5 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vd8 f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vax Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vr Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va5 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd8 f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vr Q M A K := by
  refine va2 (prove_rootFreeVX (req := []) safe hchk hL ?_)
  rw [vb8]; exact hRoots
theorem vba {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbu Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vr Q p.1 A (p.2 - 1))
    (hRoots : (((vbi M target lanes A).sublists.filter (va5 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd8 f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vr Q M A K :=
  prove_submatAVX safe (vdk hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_123973__k13_aux
namespace PEqualNP.Outside.V_meta_123973__k13_aux
section
variable {Q:Nat}
end
def ve2 (x:Nat):List Nat → Bool :=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):ve2 x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (ve2 x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool :=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (ve2 x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (vf m)).length ∧
 (ws.map W.tt).all (fun x=>vf m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (ve2 x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [vff,vx] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=vf m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [vby,vf]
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
def vc1 (t:vdh) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=vhr x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma vd5 {M T} {t:vdh} (key:Nat → List W → Nat) (h:vd7 M T t=true):
 Safe M T (vc1 t key):=by
 intro k ws zs nd tr hl
 unfold vc1
 rw [vff]
 cases Nat.beq (key k ws) 0
 · let b:=vhr (key k ws) t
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
end PEqualNP.Outside.V_meta_123973__k13_aux

namespace PEqualNP.Outside.V_meta_123973__k13_aux
abbrev vgA0 : List Nat := [519,1080,2496,4169,8338,16676]
abbrev vgA1 : List Nat := [7,56,73,146]
abbrev vgA2 : List Nat := [15,240,3840,4369,9284,18568]
abbrev vgA3 : List Nat := [4103,8248,16832,36352,66121,132242,264484]
abbrev vgA4 : List Nat := [15,240,3840,4369,8738,18568]
abbrev vgA5 : List Nat := [4336,12032,273,546,1092,2184]
abbrev vgN6 : Nat := 1048575
abbrev vgN7 : Nat := 34359738367
abbrev vgN8 : Nat := 5505024
abbrev vgN9 : Nat := 6029312
abbrev vgNa : Nat := 68157700
abbrev vgNb : Nat := 8126464
abbrev vgNc : Nat := 17043521
abbrev vgNd : Nat := 1152921504606846975
abbrev vgNe : Nat := 272696336
abbrev vgNf : Nat := 1048836
abbrev vb4 : Nat := 17043520
abbrev vcc : Nat := 34078850
abbrev vcd : Nat := 34087040
abbrev vcm : Nat := 136315400
abbrev vcn : Nat := 9223372036854775807
abbrev vco : Nat := 68174084
abbrev vcp : Nat := 486539264
abbrev vcq : Nat := 7602176
abbrev vcv : Nat := 528349151
abbrev vc2 : Nat := 385875968
abbrev vc3 : Nat := 34086912
abbrev vc4 : Nat := 7077888
abbrev vc5 : Nat := 520093696
abbrev vc6 : Nat := 16781377
abbrev vc7 : Nat := 17039425
abbrev vc8 : Nat := 503316480
abbrev vc9 : Nat := 357364619
abbrev vdj : Nat := 391906775
abbrev vdt : Nat := 452984832
abbrev vdu : Nat := 528349120
abbrev vdv : Nat := 357364608
abbrev vdw : Nat := 357302659
abbrev vdx : Nat := 2233928386592
abbrev ved : Nat := 374867350
abbrev vee : Nat := 68174080
abbrev vef : Nat := 356832009
abbrev veo : Nat := 477103900
abbrev vep : Nat := 68719476735
abbrev veq : Nat := 17043456
abbrev ver : Nat := 68173824
abbrev ves : Nat := 460175040
abbrev vey : Nat := 4294967295
abbrev vez : Nat := 419430400
abbrev ve0 : Nat := 494262109
abbrev ve1 : Nat := 34087042
abbrev vfp : Nat := 486659933
abbrev vfq : Nat := 134251016
abbrev vfr : Nat := 136347656
abbrev vfs : Nat := 392000983
abbrev vfw : Nat := 460173312
abbrev vfx : Nat := 136348168
abbrev vfy : Nat := 268502032
abbrev vfz : Nat := 290239104
abbrev vf0 : Nat := 340320266
abbrev vf1 : Nat := 357331331
abbrev vgf : Nat := 443129856
abbrev vgg : Nat := 18014398509481983
abbrev vgh : Nat := 357827925
abbrev vgi : Nat := 1073741823
abbrev vgj : Nat := 272630800
abbrev vgk : Nat := 511303710
abbrev vg0 : Nat := 34905131040
abbrev vg9 : Nat := 36028797018963967
abbrev vha : Nat := 1073401291
abbrev vhs : Nat := 72057594037927935
abbrev vht : Nat := 1125899906842623
abbrev vh6 : Nat := 26543381337595557081
abbrev vh7 : Nat := 18446744073709551615
abbrev vis : Nat := 281474976710655
abbrev vgFullK : Nat := 12
abbrev ven := Nat × Nat × Nat

def vgCutEntryCheck (d K : Nat) (A : List Nat) (b : ven) : Bool :=
  (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (A.toFinset.filter (fun w => vf b.1 w = true)).card)

def vcu (d K : Nat) (A : List Nat) (L : List ven) : Bool :=
  L.all (vgCutEntryCheck d K A) &&
    (List.range (2^d)).all (fun j => L.any (fun b => Y j &&& b.1 == b.2.1))

lemma vad {d : Nat} {A : List Nat} {L : List ven}
    (checked : vcu d vgFullK A L = true)
    (pairs : ∀ b ∈ L, V b.1 b.2.1 A b.2.2) :
    ∀ j ∈ List.range (2^d), Cut d j A := by
  simp only [vcu,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at checked
  intro j hj
  obtain ⟨b,hb,eq⟩:=checked.2 j hj
  apply vcut (m := b.1) (k := b.2.2)
  · unfold vj7
    rw [eq]
    exact checked.1 b hb
  · rw [eq]; exact pairs b hb

lemma vh {α : Type} {xs : List α} {p : α → Bool} {n d : Nat}
    (h : ((xs.drop d).take n).all p = true)
    (suffix : (xs.drop (d+n)).all p = true) :
    (xs.drop d).all p = true := by
  rw [← List.take_append_drop n (xs.drop d),List.all_append,h,List.drop_drop,suffix]
  rfl

abbrev vae (M T K : Nat) (A : List Nat) (L : List (Nat × Nat)) :=
  let q := 2^(vat M T (List.range NM)).length-1
  let guard := vj L.length
  let init := vz K L
  (((vbi M T L A).sublists.filter (va5 q guard init K)).map
    (fun ws => (⟨0,Nat.sub init (sumC ws),ws⟩ : St)))

abbrev vag (M bits guard K : Nat) (xs : List St) : List St :=
  xs.flatMap (vek M bits guard (K-1))

abbrev v2 (M T bits guard K : Nat) (s : St) : Bool :=
  !vdi M T (M^^^T) bits guard K s.ls s.pz s.ws

theorem vg6 (f:Nat → List W → Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vbm target s.ws) = true)
    (h2 : (L.flatMap (vek cell m60 guard (k + 2))).all
      (fun (s : St) => !vd8 f cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vd8 f cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (vgc cell target m60 guard (k + 2) (vd8 f cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !vgc cell target m60 guard (k+2) (vd8 f cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
  rw [ve3]
  have hng : vbm target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (vek cell m60 guard (k + 2) s).any (fun c => vd8 f cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (vek cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
abbrev vbs (f : Nat → List W → Bool) (M T bits guard K : Nat) (s : St) :=
  !vd8 f M T (M^^^T) bits guard K s.ls s.pz s.ws
def ve5 (f : ve8 → Nat) (entries : List ve8) : Nat :=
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

def vgMark31 (tree : vdh) : Nat → List W → Nat :=
  let a := vjx tree
  let col := fun i => ve5 (fun b => b.2.2.getD i 0) a
  stT (ve5 (fun _ => 1) a) fun rep =>
  stT (ve5 Prod.fst a) fun mask =>
  stT (col 0) fun p => stT (col 1) fun q => stT (col 2) fun r =>
  stT (col 3) fun s => stT (col 4) fun t =>
  stT (ve5 (fun e => e.2.1) a) (vgPacked31 rep mask p q r s t)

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

def vcl (top rep mask p q r s t lb kj : Nat) (ws : List W) : Nat :=
  stT (Nat.shiftLeft rep top) fun hi =>
    vgEarlyLoop top rep mask p q r s t hi ws hi (Nat.add lb (Nat.mul rep (Nat.sub 1024 kj)))

abbrev vaz := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def vck {α : Type} (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α)
    (d : vaz) : α :=
  match d with
  | (a,b,c,e,g,h,i,j) => f a b c e g h i j

def vgw (pitch i : Nat) (d : vaz) : ve8 :=
  vck (fun _ m a b c e g k =>
    let read := fun x => (Nat.shiftRight x (pitch*i)) &&& (Nat.shiftLeft 1 pitch - 1)
    (read m, read k, [read a, read b, read c, read e, read g].filter (· != 0))) d

def vb5 (pitch : Nat) (d : vaz) : Nat → Nat → Nat → vdh
  | 0, l, _ => .leaf (vgw pitch l d)
  | k+1, l, r =>
    if r ≤ l+1 then .leaf (vgw pitch l d)
    else
      let mid := (l+r)/2
      .branch (pitch*mid) (vb5 pitch d k l mid) (vb5 pitch d k mid r)

abbrev vda (pitch count height : Nat) (d : vaz) :=
  vb5 pitch d height 0 count

lemma vgStock {m t k : Nat} {a b : List Nat}
    (sub : avMA m a ⊆ avMA m b) (h : V m t b k) : V m t a k := by
  intro trace
  exact h (vbz trace sub)
lemma vb (code : Nat) {m t m' t' k : Nat} {a b : List Nat}
    (h : V m' t' b k) (p : vt code m m' t t' a b = true) : V m t a k :=
  vtr code p h
lemma vp {m t k : Nat} {a b : List Nat}
    (h : decide (avMA m a ⊆ avMA m b) = true) (p : V m t b k) : V m t a k :=
  vgStock (of_decide_eq_true h) p
lemma vgU0 : V ved 340263298 [22,1408,5767168,vcc,vgNa] 8 := va (Q:=340263298) (M:=ved) (A:=[22,1408,5767168,vcc,vgNa]) (K:=8) (target:=340263298) (ngoal:=34604052) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU1 : V 443025050 273154698 [26,1664,6815744,vcc,vcm] 7 := va (Q:=273154698) (M:=443025050) (A:=[26,1664,6815744,vcc,vcm]) (K:=7) (target:=273154698) (ngoal:=169870352) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU2 : V veo 339739400 [28,1792,7340032,vgNa,vcm] 7 := va (Q:=339739400) (M:=veo) (A:=[28,1792,7340032,vgNa,vcm]) (K:=7) (target:=339739400) (ngoal:=137364500) (m60:=vep) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU3 : V 369100182 335544706 [22,1408,33554562,67109124] 6 := va (Q:=335544706) (M:=369100182) (A:=[22,1408,33554562,67109124]) (K:=6) (target:=335544706) (ngoal:=33555476) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU4 : V 374865942 340262914 [22,5767168,34078722,68157444] 6 := va (Q:=340262914) (M:=374865942) (A:=[22,5767168,34078722,68157444]) (K:=6) (target:=340262914) (ngoal:=34603028) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU5 : V 511 371 vgA1 7 := va (Q:=371) (M:=511) (A:=vgA1) (K:=7) (target:=371) (ngoal:=140) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkc : V 511182750 340263818 [30,1920,7864320,vcc,vgNa,vcm] 10 := va (Q:=340263818) (M:=511182750) (A:=[30,1920,7864320,vcc,vgNa,vcm]) (K:=10) (target:=340263818) (ngoal:=170918932) (m60:=vcn) (guard:=9150170671482912) (binit:=10007998098188449) (lanes:=[(ved,9),(443025050,8),(veo,8),(369100182,7),(374865942,7),(374867328,8),(443023386,7),(443025024,7),(469763868,7)]) (by decide +kernel) (bc (vp rfl vgU0) (bc (vp rfl vgU1) (bc (vp rfl vgU2) (bc (vp rfl vgU3) (bc (vp rfl vgU4) (bc (vb 0x1d05a08b0d511415719b1c2201 vgU5 rfl) (bc (vb 0x480960c211a21429c59b10b vgU3 rfl) (bc (vb 85358432112672875931 vgU3 rfl) (bc (vb 1142728284 vgU3 rfl) vc))))))))) (by decide +kernel)
lemma vgU12 : V 5592405 4477185 [21,1344,86016,266305,1065220] 8 := va (Q:=4477185) (M:=5592405) (A:=[21,1344,86016,266305,1065220]) (K:=8) (target:=4477185) (ngoal:=1115220) (m60:=vep) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU13 : V 6657625 4493833 [25,1600,102400,266305,2130440] 7 := va (Q:=4493833) (M:=6657625) (A:=[25,1600,102400,266305,2130440]) (K:=7) (target:=4493833) (ngoal:=2163792) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgl : V 511 281 vgA1 7 := va (Q:=281) (M:=511) (A:=vgA1) (K:=7) (target:=281) (ngoal:=230) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj0 : V 7341852 4195080 [28,1792,vgNf,2097672] 7 := vb 0xa0570820c110314b1961d5205 vgl rfl
set_option maxRecDepth 10000 in
lemma vgU18 : V 7722845 4510473 [29,1856,118784,266305,1065220,2130440] 10 := va (Q:=4510473) (M:=7722845) (A:=[29,1856,118784,266305,1065220,2130440]) (K:=10) (target:=4510473) (ngoal:=3212372) (m60:=vcn) (guard:=545392672) (binit:=579479713) (lanes:=[(5592405,9),(6657625,8),(7341852,8),(7454748,8),(7722816,8)]) (by decide +kernel) (bc (vp rfl vgU12) (bc (vp rfl vgU13) (bc (vp rfl vj0) (bc (vb 0xa0570820c110314b1961d520f0d0151205 vgl rfl) (bc (vb 0x4f0c91151961d029c31441a49718b49d vgU1 rfl) vc))))) (by decide +kernel)
lemma vgU20 : V 392000960 357331328 [1472,vgN9,vc2,vb4,vcd,vee] 8 := va (Q:=357331328) (M:=392000960) (A:=[1472,vgN9,vc2,vb4,vcd,vee]) (K:=8) (target:=357331328) (ngoal:=34669632) (m60:=vg9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vcw : V vgf 273195008 [6815744,436207616,vc3,136347648] 7 := va (Q:=273195008) (M:=vgf) (A:=[6815744,436207616,vc3,136347648]) (K:=7) (target:=273195008) (ngoal:=169934848) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vit : V 7190208 5026432 [1728,vc4,266304,532608,2130432] 6 := va (Q:=5026432) (M:=7190208) (A:=[1728,vc4,266304,532608,2130432]) (K:=6) (target:=5026432) (ngoal:=2163776) (m60:=vey) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma viu : V 7188480 5025792 [vc4,266240,532480,2129920] 5 := va (Q:=5025792) (M:=7188480) (A:=[vc4,266240,532480,2129920]) (K:=5) (target:=5025792) (ngoal:=2162688) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkd : V 323825664 290205696 [4980736,318767104,veq,vc3] 5 := va (Q:=290205696) (M:=323825664) (A:=[4980736,318767104,veq,vc3]) (K:=5) (target:=290205696) (ngoal:=33619968) (m60:=16383) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vke : V 477216768 339787776 [7340032,ver,136347648,469762048] 7 := vb 238494745500173725 vcw rfl
lemma vkf : V 323826880 290205824 [1216,4980736,318767104,vb4,vcd] 6 := va (Q:=290205824) (M:=323826880) (A:=[1216,4980736,318767104,vb4,vcd]) (K:=6) (target:=290205824) (ngoal:=33621056) (m60:=vey) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkg : V 453095424 285257728 [vdt,16781312,33562624,134250496] 5 := va (Q:=285257728) (M:=453095424) (A:=[vdt,16781312,33562624,134250496]) (K:=5) (target:=285257728) (ngoal:=167837696) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma viv : V 6657600 4493824 [1600,6553600,266304,2130432] 5 := va (Q:=4493824) (M:=6657600) (A:=[1600,6553600,266304,2130432]) (K:=5) (target:=4493824) (ngoal:=2163776) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vip : V vfw 290238464 [vc4,vdt,veq,vc3,136347648] 8 := va (Q:=290238464) (M:=vfw) (A:=[vc4,vdt,veq,vc3,136347648]) (K:=8) (target:=290238464) (ngoal:=169934848) (m60:=vey) (guard:=32) (binit:=32) (lanes:=[(vgf,8)]) (by decide +kernel) (bc (vp rfl vcw) vc) (by decide +kernel)
def vhi : vaz := (0x1000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001,0x1a68068069a28001c70c0000192590130034c05d71d700054554071c01c01c70c7000150150130004c05d71d70155455400171d70170075c04d30d30170075c00c00c30001451400151550130034c05961960165865800140140165805805960160165860005961800030030c048001200014514059600001658000001a01a00058058024024901a00068058001600058058001c01c000249240600018000600600480012000500500,0x68009a0800007000000082080020020800000170001041000180180006086000000150000004c00000170000005400000170000005c00000130000005c00000030000001400000150000004c00000160000005800000140000005800000160000060000001800000000c0000012000000140082000000580000008008000100100000009002000080080002000080080004004000000240200008000200200080002000100100,0x268008020820000820800001900001300000001619600054000001c00000070000000100100100004005704100054000000410400200208005304100100104004004100004104000104100100104001600000208208000400400058000008200200058000008208000200208008000200010410010400000208000001a002000580080200208008000200100004000100100008008000208200600000000600000480000000500000,0x820020068000001c1040000190190130004c00170000005405402080080082082000050050030000c00d70c30150410400170410170010400d30c30030030c00c00000001400000051450030030c008208200410410000000000208008010400400208200010410000300000000000000014000058000000410000000000000000000024000001a00000058000000058000001c000000240000000000000000000000000000000000,0x1a00000000000000000000001904101300104008208200054104020801c0082087000150000130000001041040151451400170820170041004c0000004004100000000000000000015000013000000104104016000000000000004100100580000004104000580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1041040000000000000000000000000000000000000005c0000000000000000000000000000000000017000000000000000000000000000000000000596000016580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x60000001000000040000001400000050000001c00000050000001800000060000001400000050000001c00000060000001400000050000001800000070000001000000040000001800000060000001c00000070000000c00000070000001c00000050000001400000040000000c00000040000001000000040000000c00000030000001000000040000001000000040000001000000040000000c00000030000000c0000003)
def vgd : Nat → List W → Nat := vck (vcl 29) vhi
def ve6 : vdh := vda 30 45 6 vhi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK41 : vd7 vdu vdv ve6 = true := by decide +kernel
abbrev vgP41 : List (Nat × Nat) := [(392000960,9),(vgf,8),(7190208,7),(7188480,6),(323825664,6),(477216768,8),(6124992,7),(357913920,7),(486659904,7),(6123520,6),(7987200,6),(385970176,6),(486658048,6),(503439360,6),(5592384,6),(318846144,6),(357912576,6),(vfw,9)]
abbrev vjy := vae vdu vdv 11 [1984,vgNb,vc5,vb4,vcd,vee,136348160] vgP41
abbrev vh2 := vag vdu 0x7ffffffffffffffffffffff 0x820820820820820820820820820 11 vjy
abbrev vh5 := vbs (vc1 ve6 vgd) vdu vdv 0x7ffffffffffffffffffffff 0x820820820820820820820820820 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck41_0 : ((vh2.drop 0).take 8).all vh5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck41_1 : ((vh2.drop 8).take 6).all vh5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck41_2 : (vh2.drop 14).all vh5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved41 : vjy.all (vbs (vc1 ve6 vgd) vdu vdv 0x7ffffffffffffffffffffff 0x820820820820820820820820820 11) = true := vg6 (vc1 ve6 vgd) vdu vdv 170984512 0x7ffffffffffffffffffffff 0x820820820820820820820820820 8 vjy (by decide +kernel) (vh (xs:=vh2) (p:=vh5) (d:=0) vgCheck41_0 (vh (xs:=vh2) (p:=vh5) (d:=8) vgCheck41_1 vgCheck41_2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU41 : V vdu vdv [1984,vgNb,vc5,vb4,vcd,vee,136348160] 11 := vba (Q:=vdv) (M:=vdu) (A:=[1984,vgNb,vc5,vb4,vcd,vee,136348160]) (K:=11) (target:=vdv) (ngoal:=170984512) (m60:=0x7ffffffffffffffffffffff) (guard:=0x820820820820820820820820820) (binit:=0x8a59659659659649248e59648e2) (lanes:=[(392000960,9),(vgf,8),(7190208,7),(7188480,6),(323825664,6),(477216768,8),(6124992,7),(357913920,7),(486659904,7),(6123520,6),(7987200,6),(385970176,6),(486658048,6),(503439360,6),(5592384,6),(318846144,6),(357912576,6),(vfw,9)]) (vd5 vgd vgTreeOK41) (by decide +kernel) (bc (vp rfl vgU20) (bc (vp rfl vcw) (bc (vp rfl vit) (bc (vp rfl viu) (bc (vp rfl vkd) (bc (vp rfl vke) (bc (vb 8761443606 vit rfl) (bc (vb 0x1c934f4994db51a59d vkf rfl) (bc (vb 0x1c934f4994db55c59d vit rfl) (bc (vb 3736854 viu rfl) (bc (vb 0x30f34d4d951a55c59d vkg rfl) (bc (vb 0x35038e4994db55a59d viu rfl) (bc (vb 238490208957744541 viu rfl) (bc (vb 3208731 vkg rfl) (bc (vb 8761443606 viv rfl) (bc (vb 128973833202148765 viv rfl) (bc (vb 238490208957474205 vkd rfl) (bc (vp rfl vip) vc)))))))))))))))))) vgSolved41
lemma vgU43 : V 357913941 356798721 [21,86016,vgN8,352321536,vgNc,vco] 8 := va (Q:=356798721) (M:=357913941) (A:=[21,86016,vgN8,352321536,vgNc,vco]) (K:=8) (target:=356798721) (ngoal:=1115220) (m60:=vgg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU44 : V vfp 352375561 [29,118784,vcp,vc6,67125508,vfq] 8 := va (Q:=352375561) (M:=vfp) (A:=[29,118784,vcp,vc6,67125508,vfq]) (K:=8) (target:=352375561) (ngoal:=134284372) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj1 : V 5592405 4477185 [21,86016,vgN8,266305,1065220] 7 := va (Q:=4477185) (M:=5592405) (A:=[21,86016,vgN8,266305,1065220]) (K:=7) (target:=4477185) (ngoal:=1115220) (m60:=vep) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU46 : V 7722845 4510473 [29,118784,vcq,266305,1065220,2130440] 9 := va (Q:=4510473) (M:=7722845) (A:=[29,118784,vcq,266305,1065220,2130440]) (K:=9) (target:=4510473) (ngoal:=3212372) (m60:=vcn) (guard:=32) (binit:=33) (lanes:=[(5592405,8)]) (by decide +kernel) (bc (vp rfl vj1) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj2 : V 494262080 356832000 [118784,vcq,vcp,vb4,vee,136348160] 9 := va (Q:=356832000) (M:=494262080) (A:=[118784,vcq,vcp,vb4,vee,136348160]) (K:=9) (target:=356832000) (ngoal:=137430080) (m60:=vgNd) (guard:=32) (binit:=33) (lanes:=[(477103872,8)]) (by decide +kernel) (bc (vb 0x20e2502914db51a55c59d vcw rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj3 : V 477216796 339787784 [28,7340032,469762048,68173828,vfr] 8 := va (Q:=339787784) (M:=477216796) (A:=[28,7340032,469762048,68173828,vfr]) (K:=8) (target:=339787784) (ngoal:=137429012) (m60:=vep) (guard:=32) (binit:=32) (lanes:=[(477216768,8)]) (by decide +kernel) (bc (vp rfl vke) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkh : V veo 339739400 [28,7340032,vgNa,vcm,469762048] 8 := vb 8844018321 vj3 rfl
set_option maxRecDepth 10000 in
lemma vki : V 494143325 356778761 [29,vcq,vcp,vc7,vgNa,vcm] 9 := va (Q:=356778761) (M:=494143325) (A:=[29,vcq,vcp,vc7,vgNa,vcm]) (K:=9) (target:=356778761) (ngoal:=137364564) (m60:=vcn) (guard:=32) (binit:=32) (lanes:=[(veo,9)]) (by decide +kernel) (bc (vp rfl vkh) vc) (by decide +kernel)
def vhk : vdh := (.branch 682 (.branch 341 (.branch 155 (.branch 62 (.branch 31 (.leaf (6291480,3,[2097160,6291456])) (.leaf (419431001,5,[25,16777281,134218248,vez]))) (.branch 93 (.leaf (325,3,[5,260])) (.branch 124 (.leaf (419533376,5,[102400,16781376,134251008,vez])) (.leaf (150995520,3,[134218240,150994944]))))) (.branch 248 (.branch 186 (.leaf (6389760,3,[2129920,6291456])) (.branch 217 (.leaf (2359872,3,[2097664,2359296])) (.leaf (6553625,4,[262145,2097160,6553600])))) (.branch 279 (.leaf (1311040,3,[1048832,1310720])) (.branch 310 (.leaf (341,4,[21,260,325])) (.leaf (419533401,6,[25,102400,vc6,vfq,vez])))))) (.branch 496 (.branch 403 (.branch 372 (.leaf (83886405,4,[5,67109124,83886080])) (.leaf (419533376,5,[16781376,134251008,134320640,vez]))) (.branch 434 (.leaf (5505365,6,[21,262209,vgNf,vgN8])) (.branch 465 (.leaf (6656576,5,[266304,2130432,2200064,6553600])) (.leaf (6554201,5,[262209,2097672,2097689,6553600]))))) (.branch 589 (.branch 527 (.leaf (419431001,5,[16777281,134218248,134218265,vez])) (.branch 558 (.leaf (5591381,7,[21,266305,1065220,1134852,vgN8])) (.leaf (419533401,6,[25,vc6,vfq,134320648,vez])))) (.branch 620 (.leaf (357826901,7,[21,vgN8,vc7,vgNa,352321536])) (.branch 651 (.leaf (352407893,6,[21,86016,86357,vc6,67125508])) (.leaf (402751488,3,[134250496,402653184]))))))) (.branch 1023 (.branch 837 (.branch 744 (.branch 713 (.leaf (5505365,6,[21,262209,4456529,vgN8])) (.leaf (419533401,6,[102400,vc6,vfq,134251033,vez]))) (.branch 775 (.leaf (419431001,5,[25,601,16777281,134218248])) (.branch 806 (.leaf (419533376,5,[102400,102976,16781376,134251008])) (.leaf (419533401,6,[25,102400,103001,vc6,vfq]))))) (.branch 930 (.branch 868 (.leaf (419431001,5,[25,16777281,285212753,vez])) (.branch 899 (.leaf (419533376,5,[102400,16781376,285282368,vez])) (.leaf (5324800,3,[1064960,5242880])))) (.branch 961 (.leaf (469762844,6,[28,67109124,201327372,469762048])) (.branch 992 (.leaf (419533401,6,[25,102400,vc6,285282385,vez])) (.leaf (5591381,7,[21,266305,1065220,vgN8,5591040])))))) (.branch 1209 (.branch 1116 (.branch 1054 (.leaf (419431001,6,[25,134218248,402653720,vez])) (.branch 1085 (.leaf (419533376,6,[102400,134251008,402752000,vez])) (.leaf (5591040,4,[266240,1064960,vgN8])))) (.branch 1147 (.leaf (486540125,6,[29,601,16777281,134218248])) (.branch 1178 (.leaf (7340828,6,[vgNf,2097672,7340032,7340572])) (.leaf (201327372,4,[12,134218248,201326592]))))) (.branch 1302 (.branch 1240 (.leaf (357826901,6,[21,22282305,vgNa,357826560])) (.branch 1271 (.leaf (486658909,7,[29,103001,118784,vc6,vfq])) (.leaf (6554201,5,[25,262209,2097672,6553600])))) (.branch 1333 (.leaf (150995520,3,[16777280,150994944])) (.branch 1364 (.leaf (1311040,3,[262208,1310720])) (.leaf (5591381,7,[21,86016,1065220,1331525,vgN8]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK52 : vd7 ve0 vef vhk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU52 : V ve0 vef [29,118784,vcq,vcp,vgNc,vco,vfx] 11 := vba (Q:=vef) (M:=ve0) (A:=[29,118784,vcq,vcp,vgNc,vco,vfx]) (K:=11) (target:=vef) (ngoal:=137430100) (m60:=0xffffffffffffffffffffffff) (guard:=vg0) (binit:=36012693666) (lanes:=[(357913941,9),(vfp,9),(7722845,10),(494262080,10),(veo,9),(494143325,10)]) (vd5 (vgMark31 vhk) vgTreeOK52) (by decide +kernel) (bc (vp rfl vgU43) (bc (vp rfl vgU44) (bc (vp rfl vgU46) (bc (vp rfl vj2) (bc (vp rfl vkh) (bc (vp rfl vki) vc)))))) (by decide +kernel)
lemma vkj : V 6030807 4981123 [1472,vgN9,262209,524418,vgNf] 6 := va (Q:=4981123) (M:=6030807) (A:=[1472,vgN9,262209,524418,vgNf]) (K:=6) (target:=4981123) (ngoal:=1049684) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU55 : V 5506389 4456705 [1344,vgN8,262209,vgNf] 5 := va (Q:=4456705) (M:=5506389) (A:=[1344,vgN8,262209,vgNf]) (K:=5) (target:=4456705) (ngoal:=1049684) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkk : V 5768576 4718976 [1408,5767168,524416,1048832] 4 := va (Q:=4718976) (M:=5768576) (A:=[1408,5767168,524416,1048832]) (K:=4) (target:=4718976) (ngoal:=1049600) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkl : V 5244160 4194560 [1280,5242880,1048832] 3 := va (Q:=4194560) (M:=5244160) (A:=[1280,5242880,1048832]) (K:=3) (target:=4194560) (ngoal:=1049600) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vir : V 486541149 352322313 [29,vcp,16777281,67109124,134218248] 7 := va (Q:=352322313) (M:=486541149) (A:=[29,vcp,16777281,67109124,134218248]) (K:=7) (target:=352322313) (ngoal:=134218836) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU64 : V 5592384 4477184 [86016,vgN8,266304,1065216] 5 := va (Q:=4477184) (M:=5592384) (A:=[86016,vgN8,266304,1065216]) (K:=5) (target:=4477184) (ngoal:=1115200) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkm : V 119275520 84672512 [1835008,17039360,34078720,68157440] 4 := va (Q:=84672512) (M:=119275520) (A:=[1835008,17039360,34078720,68157440]) (K:=4) (target:=84672512) (ngoal:=34603008) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkn : V 6922240 4759552 [6815744,532480,2129920] 4 := va (Q:=4759552) (M:=6922240) (A:=[6815744,532480,2129920]) (K:=4) (target:=4759552) (ngoal:=2162688) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU75 : V 6389760 4227072 [6291456,2129920] 3 := va (Q:=4227072) (M:=6389760) (A:=[6291456,2129920]) (K:=3) (target:=4227072) (ngoal:=2162688) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vhj : vaz := (0x1000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001,0x5405455800161800001455800161960005865800161920004805800161960005865800161960005861800061960005861800001805005004800120920004801800001920004801800001960005865800161960005865960000160000061800001861800000c00030061801865800161861801805800161830000c04c00130d60005865960161830000c35960000061800065c00171d60005865800161860001861860000060000061c70000030c00c00070070051401404800120001401450150150000001450140140005805801400051565800001800001830000c3480012000140140014014000000145,0x1400000161800000050000160020000820000160100004000800020800005800000160020000820000060000005800800000000005000000120000004800800000820000800000001800005800000160000004820820000000000060000001820800000800020000001800000160000001800000160000000c00000130020000820000160000000c00160000041000040000170000005800000160000001801040000040000040820000000000c00000070000001400000120000001400000150000000410040040000005800000050020800000800000800000c0080002000000140000014000000104,0x400410800020800001040800020820005820800020920000000800160020000821000041040001040000061840001041000001004004004000100100004001800000020004801000001000005860800020800005801860000040000040800000860000000c0000004100104080002084100100000016182000080040001042000582016000001000041082000006000000040001044000104080002084000104180000006000000104000002080080002002004100100080002000100104004004000000140014000000080080100004104100000180000002000082480000000100100004004000000140,0x1001040800160800000001000041120004821800041000000001000041040001045000141160000001000041140005041800000000000004800120000000001800001120000000000000040001044800120820000825800000060000060000000000000000000000060000005800000060000000800020800000000c00030c40001040820020830000001040000000000000800020860001861000041060000000000000000000001c0000003000000004004005000000000000000000000000000000000000000000000100100140000016000000000000003000000000000000000000000000000000000,0x5400001000041000000005800160160000005800000000000005800000060005845800160160000060000000160000000000000000000000000000000000000000000000000000000000060001865800000160000000000000000000000000000000000000000000000000005800041000000001000041000000004c0000016000000104004100000000000000000000000100004116000000580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005800000000000000000000000000005c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x50000001400000030000001800000060000001400000030000001400000050000001800000060000001000000050000000c00000030000001400000030000000c00000030000000c00000060000001800000050000001400000050000000c00000030000000c00000040000001400000040000001400000030000001800000050000001c00000040000001000000030000001c00000060000001400000040000000c00000030000001000000040000001000000040000000c00000030000000c00000030000000c00000040000001000000040000000c00000040000000c00000030000000c0000003)
def vge : Nat → List W → Nat := vck (vcl 29) vhj
def ve7 : vdh := vda 30 63 6 vhj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK77 : vd7 vdj vdw ve7 = true := by decide +kernel
abbrev vgP77 : List (Nat × Nat) := [(6030807,7),(5506389,6),(5768576,5),(5244160,4),(ved,8),(385877463,8),(vgh,7),(391905303,7),(318768339,6),(369100182,6),(374865942,6),(455,5),(83886405,5),(306708498,5),(318767123,5),(340788480,5),(325,4),(301989906,4)]
abbrev vjz := vae vdj vdw 10 [1472,vgN9,vc2,vc7,vcc,vgNa] vgP77
abbrev vfk := vag vdj vgNd 0x820820820820820820820820820 10 vjz
abbrev vfo := vbs (vc1 ve7 vge) vdj vdw vgNd 0x820820820820820820820820820 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck77_0 : ((vfk.drop 0).take 9).all vfo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck77_1 : ((vfk.drop 9).take 5).all vfo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck77_2 : ((vfk.drop 14).take 6).all vfo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck77_3 : ((vfk.drop 20).take 3).all vfo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck77_4 : ((vfk.drop 23).take 11).all vfo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck77_5 : (vfk.drop 34).all vfo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved77 : vjz.all (vbs (vc1 ve7 vge) vdj vdw vgNd 0x820820820820820820820820820 10) = true := vg6 (vc1 ve7 vge) vdj vdw 34604116 vgNd 0x820820820820820820820820820 7 vjz (by decide +kernel) (vh (xs:=vfk) (p:=vfo) (d:=0) vgCheck77_0 (vh (xs:=vfk) (p:=vfo) (d:=9) vgCheck77_1 (vh (xs:=vfk) (p:=vfo) (d:=14) vgCheck77_2 (vh (xs:=vfk) (p:=vfo) (d:=20) vgCheck77_3 (vh (xs:=vfk) (p:=vfo) (d:=23) vgCheck77_4 vgCheck77_5)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vko : V vdj vdw [1472,vgN9,vc2,vc7,vcc,vgNa] 10 := vba (Q:=vdw) (M:=vdj) (A:=[1472,vgN9,vc2,vc7,vcc,vgNa]) (K:=10) (target:=vdw) (ngoal:=34604116) (m60:=vgNd) (guard:=0x820820820820820820820820820) (binit:=0x9a69659659649248e38a29a5923) (lanes:=[(6030807,7),(5506389,6),(5768576,5),(5244160,4),(ved,8),(385877463,8),(vgh,7),(391905303,7),(318768339,6),(369100182,6),(374865942,6),(455,5),(83886405,5),(306708498,5),(318767123,5),(340788480,5),(325,4),(301989906,4)]) (vd5 vge vgTreeOK77) (by decide +kernel) (bc (vp rfl vkj) (bc (vp rfl vgU55) (bc (vp rfl vkk) (bc (vp rfl vkl) (bc (vb 0x1705d0850d408b1951d92012420870db65c vir rfl) (bc (vb 0x904a0870c810b61b65c vir rfl) (bc (vb vh6 vkj rfl) (bc (vb 0x1705d08b1111951db3013424d9 vkf rfl) (bc (vb 0xd0501111ca49955a59d viv rfl) (bc (vb 0x4908710b1cf04d11149b51a59d vgU64 rfl) (bc (vb 0x5708b11119525b3023dd49455a viv rfl) (bc (vb 31153942486908219924 vkm rfl) (bc (vb 6483483268330713 vkk rfl) (bc (vb 24507097387226458 vkn rfl) (bc (vb 16163437843875997085 vkn rfl) (bc (vb 149790474499634717 vkm rfl) (bc (vb 386445717 vkl rfl) (bc (vb 5502143931805 vgU75 rfl) vc)))))))))))))))))) vgSolved77
lemma viw : V 4095 427 [7,56,448,585,1170] 7 := va (Q:=427) (M:=4095) (A:=[7,56,448,585,1170]) (K:=7) (target:=427) (ngoal:=3668) (m60:=vep) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj4 : V 4095 299 [7,56,448,585,1170] 7 := va (Q:=299) (M:=4095) (A:=[7,56,448,585,1170]) (K:=7) (target:=299) (ngoal:=3796) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj5 : V 65535 2711 [15,240,3840,4369,8738,17476] 9 := va (Q:=2711) (M:=65535) (A:=[15,240,3840,4369,8738,17476]) (K:=9) (target:=2711) (ngoal:=62824) (m60:=vcn) (guard:=2080) (binit:=2145) (lanes:=[(48059,8),(56797,8)]) (by decide +kernel) (bc (vb 0xac0c31041451961c620724829c2c930a34b3ae3cc4d54d73da4db3dd4ed3543f1 viw rfl) (bc (vb 0x5d0820c31041551851c620725b2882c930a36d38b3cc4d63974da39c4ec32e3943f138d vj4 rfl) vc)) (by decide +kernel)
lemma vgU85 : V 4095 795 [7,56,448,585,1170] 7 := va (Q:=795) (M:=4095) (A:=[7,56,448,585,1170]) (K:=7) (target:=795) (ngoal:=3300) (m60:=vep) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkp : V 511 99 vgA1 6 := va (Q:=99) (M:=511) (A:=vgA1) (K:=6) (target:=99) (ngoal:=412) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vix : V 65535 6773 [15,240,3840,4369,8738,17476] 9 := va (Q:=6773) (M:=65535) (A:=[15,240,3840,4369,8738,17476]) (K:=9) (target:=6773) (ngoal:=58762) (m60:=vh7) (guard:=8521760) (binit:=9054305) (lanes:=[(56797,8),(65520,8),(56589,7),(56784,7)]) (by decide +kernel) (bc (vb 0x6c0820c310415d1851c620725b2882c930a36d38b3cc66e31a3b13cd3cf vgU85 rfl) (bc (vb 0x2c06d0ae0da11314d1811c721524f2832c91573512453cb34a34414835b35c35d37114214e3c6 vj1 rfl) (bc (vb 0x5c0820c312e17118a1cb20419b1c52c630736d3883c965d32c3da3cc vkp rfl) (bc (vb 0x2e05c08a0cb1011711821c32041db2052c630736d3883c965d3ac31a30c38d3cf vkp rfl) vc)))) (by decide +kernel)
lemma vg3 : V 511 98 vgA1 7 := va (Q:=98) (M:=511) (A:=vgA1) (K:=7) (target:=98) (ngoal:=413) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj6 : V 511 165 vgA1 6 := va (Q:=165) (M:=511) (A:=vgA1) (K:=6) (target:=165) (ngoal:=346) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkq : V 4095 1193 [15,240,273,546,1092] 8 := va (Q:=1193) (M:=4095) (A:=[15,240,273,546,1092]) (K:=8) (target:=1193) (ngoal:=2902) (m60:=vgN7) (guard:=2080) (binit:=2145) (lanes:=[(3549,7),(3822,7)]) (by decide +kernel) (bc (vb 0x550820c310415b1851c620726d2882c92d62d72da2dc29d2ec2ae2f1 vj6 rfl) (bc (vb 0x1b0440850460950411821c322d2472882c929629729a29c25d2ac26e2b12ca2cb vj6 rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vev : V 511303680 340320256 [7864320,vc8,vc3,ver,272695296] 8 := va (Q:=340320256) (M:=511303680) (A:=[7864320,vc8,vc3,ver,272695296]) (K:=8) (target:=340320256) (ngoal:=170983424) (m60:=vgN7) (guard:=2080) (binit:=2145) (lanes:=[(vgf,7),(477216768,7)]) (by decide +kernel) (bc (vb 0x5009111c1d721429635b05d09a vgU3 rfl) (bc (vb 0x570951161d020f29c21b1dd41a vgU3 rfl) vc)) (by decide +kernel)
lemma vgU109 : V 255 229 [3,12,48,85] 5 := va (Q:=229) (M:=255) (A:=[3,12,48,85]) (K:=5) (target:=229) (ngoal:=26) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU111 : V 255 226 [7,56,9,82] 5 := va (Q:=226) (M:=255) (A:=[7,56,9,82]) (K:=5) (target:=226) (ngoal:=29) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vft : V 2047 1818 [7,56,448,73,658] 8 := va (Q:=1818) (M:=2047) (A:=[7,56,448,73,658]) (K:=8) (target:=1818) (ngoal:=229) (m60:=vgi) (guard:=2080) (binit:=2210) (lanes:=[(1974,6),(1991,6)]) (by decide +kernel) (bc (vb 0xa0410820c91031441951c51c72882ae571596 vgU109 rfl) (bc (vb 0xc910a14b1841c51861c752e571595596 vgU111 rfl) vc)) (by decide +kernel)
lemma viy : V vdj vdw [23,vgN9,vc2,vc7,vcc,vgNa] 8 := va (Q:=vdw) (M:=vdj) (A:=[23,vgN9,vc2,vc7,vcc,vgNa]) (K:=8) (target:=vdw) (ngoal:=34604116) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU117 : V 255652815 84734859 [15,960,61440,3932160,vgNc,ve1,vco] 9 := va (Q:=84734859) (M:=255652815) (A:=[15,960,61440,3932160,vgNc,ve1,vco]) (K:=9) (target:=84734859) (ngoal:=170917956) (m60:=0xfffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(255591375,9)]) (by decide +kernel) (bc (vb 0x140530950d711619a1d921b25d29c viy rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vih : V 419534425 285250057 [25,1600,102400,vc6,vfy] 8 := va (Q:=285250057) (M:=419534425) (A:=[25,1600,102400,vc6,vfy]) (K:=8) (target:=285250057) (ngoal:=134284368) (m60:=vgN7) (guard:=32) (binit:=32) (lanes:=[(419432025,8)]) (by decide +kernel) (bc (vb 0x140d711619a25d29c3593ca40b vcw rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU122 : V vfp 352375561 [29,1856,118784,vc6,67125508,vfy] 9 := va (Q:=352375561) (M:=vfp) (A:=[29,1856,118784,vc6,67125508,vfy]) (K:=9) (target:=352375561) (ngoal:=134284372) (m60:=vgNd) (guard:=32) (binit:=32) (lanes:=[(419534425,9)]) (by decide +kernel) (bc (vp rfl vih) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU123 : V 494260253 356831241 [29,vcq,vcp,17043457,68173828,vfr] 9 := va (Q:=356831241) (M:=494260253) (A:=[29,vcq,vcp,17043457,68173828,vfr]) (K:=9) (target:=356831241) (ngoal:=137429012) (m60:=vgNd) (guard:=32) (binit:=32) (lanes:=[(477216796,9)]) (by decide +kernel) (bc (vp rfl vj3) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU126 : V 477218588 339788552 [28,1792,114688,7340032,vco,vgNe] 9 := va (Q:=339788552) (M:=477218588) (A:=[28,1792,114688,7340032,vco,vgNe]) (K:=9) (target:=339788552) (ngoal:=137430036) (m60:=vhs) (guard:=32) (binit:=32) (lanes:=[(veo,9)]) (by decide +kernel) (bc (vb 0x950d711621b25d29c3893ca40b vj3 rfl) vc) (by decide +kernel)
abbrev vgP128 : List (Nat × Nat) := [(255652815,10),(460064475,10),(ves,10),(vfp,10),(494260253,10),(477218588,10),(511182750,10)]
abbrev vh8 := vae vcv vc9 12 [31,1984,126976,vgNb,vgNc,ve1,vco,vgNe] vgP128
abbrev vf5 := vag vcv 0xffffffffffffffffffffffffffffffffffff vdx 12 vh8
abbrev vgx := v2 vcv vc9 0xffffffffffffffffffffffffffffffffffff vdx 11
abbrev vhh := ((vf5.drop 0).take 1)
abbrev vea := vag vcv 0xffffffffffffffffffffffffffffffffffff vdx 11 vhh
abbrev vec := v2 vcv vc9 0xffffffffffffffffffffffffffffffffffff vdx 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested128_0_0 : ((vea.drop 0).take 2).all vec = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested128_0_1 : ((vea.drop 2).take 6).all vec = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested128_0_2 : (vea.drop 8).all vec = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck128_0 : ((vf5.drop 0).take 1).all vgx = true := vcf vcv vc9 170984532 0xffffffffffffffffffffffffffffffffffff vdx 8 vhh (by decide +kernel) (vh (xs:=vea) (p:=vec) (d:=0) vgNested128_0_0 (vh (xs:=vea) (p:=vec) (d:=2) vgNested128_0_1 vgNested128_0_2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck128_1 : ((vf5.drop 1).take 6).all vgx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck128_2 : (vf5.drop 7).all vgx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved128 : vh8.all (v2 vcv vc9 0xffffffffffffffffffffffffffffffffffff vdx 12) = true := vcf vcv vc9 170984532 0xffffffffffffffffffffffffffffffffffff vdx 9 vh8 (by decide +kernel) (vh (xs:=vf5) (p:=vgx) (d:=0) vgCheck128_0 (vh (xs:=vf5) (p:=vgx) (d:=1) vgCheck128_1 vgCheck128_2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU128 : V vcv vc9 [31,1984,126976,vgNb,vgNc,ve1,vco,vgNe] 12 := va (Q:=vc9) (M:=vcv) (A:=[31,1984,126976,vgNb,vgNc,ve1,vco,vgNe]) (K:=12) (target:=vc9) (ngoal:=170984532) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=vdx) (binit:=2373548910754) (lanes:=[(255652815,10),(460064475,10),(ves,10),(vfp,10),(494260253,10),(477218588,10),(511182750,10)]) (by decide +kernel) (bc (vp rfl vgU117) (bc (vb 0x1b0590dd11c1951d32022572963143883c440519a291250 vj2 rfl) (bc (vb 0x1951d320e25729631b2193883dd41c4cd19a291250 vj2 rfl) (bc (vp rfl vgU122) (bc (vb 0x130950d711631939b3dd41c vgU123 rfl) (bc (vp rfl vgU126) (bc (vb 0x140530950d711619a1d921b25d29c vki rfl) vc))))))) vgSolved128
lemma vgU131 : V 255652800 84734848 [960,3932160,251658240,vb4,vcd,vee] 8 := va (Q:=84734848) (M:=255652800) (A:=[960,3932160,251658240,vb4,vcd,vee]) (K:=8) (target:=84734848) (ngoal:=170917952) (m60:=vg9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vii : V 7190208 5026432 [1728,vc4,266304,532608,4260864] 7 := va (Q:=5026432) (M:=7190208) (A:=[1728,vc4,266304,532608,4260864]) (K:=7) (target:=5026432) (ngoal:=2163776) (m60:=vey) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma viz : V 357913920 356798720 [1344,86016,vgN8,vb4,vee] 7 := va (Q:=356798720) (M:=357913920) (A:=[1344,86016,vgN8,vb4,vee]) (K:=7) (target:=356798720) (ngoal:=1115200) (m60:=vey) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi0 : V 187478720 17609344 [704,2883584,vb4,vcd,184549376] 7 := vb 0x1951d320e25729c31b2193883dd4164cd19a viz rfl
lemma vi1 : V 385971648 352350592 [1472,94208,16781376,33562752,67125504] 7 := va (Q:=352350592) (M:=385971648) (A:=[1472,94208,16781376,33562752,67125504]) (K:=7) (target:=352350592) (ngoal:=33621056) (m60:=vey) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi2 : V vfw 290238464 [vc4,veq,vc3,272695296,vdt] 7 := vb 0x1961d021729c31b3593931dd41a4cd19120e vi1 rfl
set_option maxRecDepth 10000 in
lemma vgU142 : V 528347136 357363712 [vgNb,vc5,veq,vc3,ver,272695296] 9 := va (Q:=357363712) (M:=528347136) (A:=[vgNb,vc5,veq,vc3,ver,272695296]) (K:=9) (target:=357363712) (ngoal:=170983424) (m60:=vht) (guard:=32) (binit:=32) (lanes:=[(511303680,9)]) (by decide +kernel) (bc (vp rfl vev) vc) (by decide +kernel)
lemma vgU143 : V 443025050 273154698 [26,1664,436207616,vcc,vcm] 7 := va (Q:=273154698) (M:=443025050) (A:=[26,1664,436207616,vcc,vcm]) (K:=7) (target:=273154698) (ngoal:=169870352) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi3 : V ves vfz [1728,vc4,vdt,vb4,vcd,272696320] 9 := va (Q:=vfz) (M:=ves) (A:=[1728,vc4,vdt,vb4,vcd,272696320]) (K:=9) (target:=vfz) (ngoal:=169935936) (m60:=vgNd) (guard:=8521760) (binit:=8788065) (lanes:=[(7190208,8),(187478720,8),(426088000,8),(vfw,8)]) (by decide +kernel) (bc (vp rfl vii) (bc (vp rfl vi0) (bc (vb 0x530d011119a1d925d29c3140d7116 vgU143 rfl) (bc (vp rfl vi2) vc)))) (by decide +kernel)
abbrev vgP147 : List (Nat × Nat) := [(255652800,9),(7190208,8),(187478720,8),(221565760,8),(vfw,8),(486659904,8),(494260224,8),(6657600,7),(419534400,7),(511303680,9),(528347136,10),(ves,10),(494262080,10)]
abbrev vh9 := vae vdu vdv 11 [1984,vgNb,vc5,vb4,vcd,vee,272696320] vgP147
abbrev vfh := vag vdu 0x7ffffffffffffffffffffff 0x20820820820820820820 11 vh9
abbrev vfl := v2 vdu vdv 0x7ffffffffffffffffffffff 0x20820820820820820820 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck147_0 : ((vfh.drop 0).take 3).all vfl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck147_1 : ((vfh.drop 3).take 2).all vfl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck147_2 : ((vfh.drop 5).take 7).all vfl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck147_3 : (vfh.drop 12).all vfl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved147 : vh9.all (v2 vdu vdv 0x7ffffffffffffffffffffff 0x20820820820820820820 11) = true := vcf vdu vdv 170984512 0x7ffffffffffffffffffffff 0x20820820820820820820 8 vh9 (by decide +kernel) (vh (xs:=vfh) (p:=vfl) (d:=0) vgCheck147_0 (vh (xs:=vfh) (p:=vfl) (d:=3) vgCheck147_1 (vh (xs:=vfh) (p:=vfl) (d:=5) vgCheck147_2 vgCheck147_3)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU147 : V vdu vdv [1984,vgNb,vc5,vb4,vcd,vee,272696320] 11 := va (Q:=vdv) (M:=vdu) (A:=[1984,vgNb,vc5,vb4,vcd,vee,272696320]) (K:=11) (target:=vdv) (ngoal:=170984512) (m60:=0x7ffffffffffffffffffffff) (guard:=0x20820820820820820820) (binit:=0x218618a49238e38e38e2) (lanes:=[(255652800,9),(7190208,8),(187478720,8),(221565760,8),(vfw,8),(486659904,8),(494260224,8),(6657600,7),(419534400,7),(511303680,9),(528347136,10),(ves,10),(494262080,10)]) (by decide +kernel) (bc (vp rfl vgU131) (bc (vp rfl vii) (bc (vp rfl vi0) (bc (vb 0x19521325729631b3993dd41c viz rfl) (bc (vp rfl vi2) (bc (vb 0x1c934f4994db55c59d vii rfl) (bc (vb 0x1951d721329631b35039935d41a41c vi1 rfl) (bc (vb 0x4d08b11119525b0573dd49455a vgU4 rfl) (bc (vb 0x5008b11119525b31705d4d965c vgU4 rfl) (bc (vp rfl vev) (bc (vp rfl vgU142) (bc (vp rfl vi3) (bc (vb 0x1c934f4994db51a55c59d vi3 rfl) vc))))))))))))) vgSolved147
set_option maxRecDepth 10000 in
lemma vgU150 : V 7866270 4719498 [30,1920,524418,vgNf,2097672] 8 := va (Q:=4719498) (M:=7866270) (A:=[30,1920,524418,vgNf,2097672]) (K:=8) (target:=4719498) (ngoal:=3146772) (m60:=vgN7) (guard:=32) (binit:=32) (lanes:=[(7341852,8)]) (by decide +kernel) (bc (vp rfl vj0) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU151 : V veo 339739400 [28,1792,469762048,vgNa,vcm] 8 := va (Q:=339739400) (M:=veo) (A:=[28,1792,469762048,vgNa,vcm]) (K:=8) (target:=339739400) (ngoal:=137364500) (m60:=vep) (guard:=32) (binit:=32) (lanes:=[(7341852,8)]) (by decide +kernel) (bc (vp rfl vj0) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi4 : V ved 340263298 [22,1408,369098752,vcc,vgNa] 8 := va (Q:=340263298) (M:=ved) (A:=[22,1408,369098752,vcc,vgNa]) (K:=8) (target:=340263298) (ngoal:=34604052) (m60:=vgN7) (guard:=32) (binit:=32) (lanes:=[(374867328,8)]) (by decide +kernel) (bc (vb 0x1d05a08b0d511415719b1c12021070c8149144 vgU5 rfl) vc) (by decide +kernel)
lemma vhl : V 374865942 340262914 [22,369098752,34078722,68157444] 6 := va (Q:=340262914) (M:=374865942) (A:=[22,369098752,34078722,68157444]) (K:=6) (target:=340262914) (ngoal:=34603028) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi5 : V 511180830 340262922 [30,vc8,34078722,68157444,136314888] 8 := va (Q:=340262922) (M:=511180830) (A:=[30,vc8,34078722,68157444,136314888]) (K:=8) (target:=340262922) (ngoal:=170917908) (m60:=vep) (guard:=2080) (binit:=2145) (lanes:=[(374865942,7),(443023386,7)]) (by decide +kernel) (bc (vp rfl vhl) (bc (vb 0x5409c0c211a0d75165050dd684 vgU4 rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vij : V 511182750 340263818 [30,1920,vc8,vcc,vgNa,vcm] 10 := va (Q:=340263818) (M:=511182750) (A:=[30,1920,vc8,vcc,vgNa,vcm]) (K:=10) (target:=340263818) (ngoal:=170918932) (m60:=vcn) (guard:=8521760) (binit:=8788065) (lanes:=[(7866270,9),(veo,9),(ved,9),(511180830,9)]) (by decide +kernel) (bc (vp rfl vgU150) (bc (vp rfl vgU151) (bc (vp rfl vi4) (bc (vp rfl vi5) vc)))) (by decide +kernel)
lemma vew : V 7604061 4457225 [1856,vcq,262209,vgNf,2097672] 8 := va (Q:=4457225) (M:=7604061) (A:=[1856,vcq,262209,vgNf,2097672]) (K:=8) (target:=4457225) (ngoal:=3146836) (m60:=vep) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU174 : V 528347136 357363712 [126976,vgNb,veq,vc3,ver,272695296] 8 := va (Q:=357363712) (M:=528347136) (A:=[126976,vgNb,veq,vc3,ver,272695296]) (K:=8) (target:=357363712) (ngoal:=170983424) (m60:=vht) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU178 : V 5592405 4477185 [21,1344,86016,266305,4260880] 8 := va (Q:=4477185) (M:=5592405) (A:=[21,1344,86016,266305,4260880]) (K:=8) (target:=4477185) (ngoal:=1115220) (m60:=vep) (guard:=32) (binit:=32) (lanes:=[(5592384,8)]) (by decide +kernel) (bc (vb 0x19a21d29c3143533973cf416511 vcw rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU179 : V ve0 vef [29,1856,118784,vcp,vgNc,vfx,vgNe] 11 := va (Q:=vef) (M:=ve0) (A:=[29,1856,118784,vcp,vgNc,vfx,vgNe]) (K:=11) (target:=vef) (ngoal:=137430100) (m60:=0xffffffffffffffffffffffff) (guard:=545392672) (binit:=579479714) (lanes:=[(veo,9),(477216796,9),(221565773,9),(357913920,9),(5592405,9)]) (by decide +kernel) (bc (vb 31185476136913691805 vew rfl) (bc (vb 0x1b0c911519c0cf25029129649d vew rfl) (bc (vb 0xe09a0d419121d2573993d351c vgU174 rfl) (bc (vb 0x19621029c31434f41a49731b51149d613 vip rfl) (bc (vp rfl vgU178) vc))))) (by decide +kernel)
lemma vi6 : V vgh 356778241 [21,1344,vgN8,vc7,vgj] 8 := va (Q:=356778241) (M:=vgh) (A:=[21,1344,vgN8,vc7,vgj]) (K:=8) (target:=356778241) (ngoal:=1049684) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi7 : V 117440967 83886467 [7,448,16777281,33554562] 7 := vb 0xd51141571841c52061da19b21d607609 vgU5 rfl
set_option maxRecDepth 10000 in
lemma vi8 : V 385877463 352321923 [23,1472,16777281,33554562,268436496] 8 := va (Q:=352321923) (M:=385877463) (A:=[23,1472,16777281,33554562,268436496]) (K:=8) (target:=352321923) (ngoal:=33555540) (m60:=vgN7) (guard:=32) (binit:=32) (lanes:=[(117440967,8)]) (by decide +kernel) (bc (vp rfl vi7) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vik : V vgk vf0 [30,7864320,vc8,34086914,vfr,272695312] 10 := va (Q:=vf0) (M:=vgk) (A:=[30,7864320,vc8,34086914,vfr,272695312]) (K:=10) (target:=vf0) (ngoal:=170983444) (m60:=vcn) (guard:=8521760) (binit:=8788065) (lanes:=[(238608398,9),(374956054,9),(511303680,9),(477216796,9)]) (by decide +kernel) (bc (vb 0x140530950d711619a20f29c35921b3dd vi6 rfl) (bc (vb 0x851ce20f2911d421729569d vi4 rfl) (bc (vb 0x140570951161911d020f29c35921b1dd19a vi8 rfl) (bc (vb 0x500950db10339705d4054cf41641c4c4651 vi5 rfl) vc)))) (by decide +kernel)
lemma vgU191 : V 255651855 84733963 [61440,3932160,251658240,17043457,34086914,vfr] 8 := va (Q:=84733963) (M:=255651855) (A:=[61440,3932160,251658240,17043457,34086914,vfr]) (K:=8) (target:=84733963) (ngoal:=170917892) (m60:=vg9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhm : V 385971671 352350595 [1472,94208,vc2,vc6,33562754,vfy] 8 := va (Q:=352350595) (M:=385971671) (A:=[1472,94208,vc2,vc6,33562754,vfy]) (K:=8) (target:=352350595) (ngoal:=33621076) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU193 : V 128991 62347 [1984,126976,4161,8322,33288,66576] 7 := va (Q:=62347) (M:=128991) (A:=[1984,126976,4161,8322,33288,66576]) (K:=7) (target:=62347) (ngoal:=66644) (m60:=vht) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU194 : V 520220703 352382987 [126976,vc5,16781313,33562626,134250504,268501008] 7 := va (Q:=352382987) (M:=520220703) (A:=[126976,vc5,16781313,33562626,134250504,268501008]) (K:=7) (target:=352382987) (ngoal:=167837716) (m60:=vht) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU195 : V 7989150 4776842 [1920,122880,7864320,532610,2130440,4260880] 7 := va (Q:=4776842) (M:=7989150) (A:=[1920,122880,7864320,532610,2130440,4260880]) (K:=7) (target:=4776842) (ngoal:=3212308) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU196 : V 251720655 83948427 [960,61440,251658240,vc6,33562754,vfq] 7 := va (Q:=83948427) (M:=251720655) (A:=[960,61440,251658240,vc6,33562754,vfq]) (K:=7) (target:=83948427) (ngoal:=167772228) (m60:=vis) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU197 : V 503441310 335602570 [1920,122880,vc8,33562754,vfq,vfy] 7 := va (Q:=335602570) (M:=503441310) (A:=[1920,122880,vc8,33562754,vfq,vfy]) (K:=7) (target:=335602570) (ngoal:=167838740) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi9 : V vdj vdw [1472,vgN9,vc7,vcc,vgj,vc2] 8 := vb vh6 viy rfl
lemma vgU202 : V 391999511 357330947 [94208,vgN9,vc2,17043457,34086914,68173828] 8 := va (Q:=357330947) (M:=391999511) (A:=[94208,vgN9,vc2,17043457,34086914,68173828]) (K:=8) (target:=357330947) (ngoal:=34668564) (m60:=vg9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vja : V 391999511 357330947 [94208,vgN9,17043457,34086914,272695312,vc2] 8 := vb 0x8531335439741569d vgU202 rfl
lemma vgU205 : V 494141469 356777993 [vcq,vcp,17039361,68157444,136314888] 7 := va (Q:=356777993) (M:=494141469) (A:=[vcq,vcp,17039361,68157444,136314888]) (K:=7) (target:=356777993) (ngoal:=137363476) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vil : V 6030807 4981123 [23,vgN9,262209,524418,vgNf] 7 := va (Q:=4981123) (M:=6030807) (A:=[23,vgN9,262209,524418,vgNf]) (K:=7) (target:=4981123) (ngoal:=1049684) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU210 : V 221565773 84202249 [13,832,53248,3407872,vgNc,vco] 7 := va (Q:=84202249) (M:=221565773) (A:=[13,832,53248,3407872,vgNc,vco]) (K:=7) (target:=84202249) (ngoal:=137363524) (m60:=vht) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU212 : V 528222144 357303168 [1984,vc5,17039424,34078848,136315392,272630784] 7 := va (Q:=357303168) (M:=528222144) (A:=[1984,vc5,17039424,34078848,136315392,272630784]) (K:=7) (target:=357303168) (ngoal:=170918976) (m60:=vgg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU214 : V 3994575 848779 [15,960,61440,266305,532610,1065220] 7 := va (Q:=848779) (M:=3994575) (A:=[15,960,61440,266305,532610,1065220]) (K:=7) (target:=848779) (ngoal:=3145796) (m60:=vis) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU216 : V 357913941 356798721 [1344,86016,vgN8,352321536,vgNc,vgNe] 8 := va (Q:=356798721) (M:=357913941) (A:=[1344,86016,vgN8,352321536,vgNc,vgNe]) (K:=8) (target:=356798721) (ngoal:=1115220) (m60:=vgg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU217 : V 374957462 340287874 [1408,90112,5767168,369098752,ve1,vgNe] 8 := va (Q:=340287874) (M:=374957462) (A:=[1408,90112,5767168,369098752,ve1,vgNe]) (K:=8) (target:=340287874) (ngoal:=34669588) (m60:=vgg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU218 : V 6125015 5009795 [1472,94208,vgN9,266305,532610,4260880] 8 := va (Q:=5009795) (M:=6125015) (A:=[1472,94208,vgN9,266305,532610,4260880]) (K:=8) (target:=5009795) (ngoal:=1115220) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU219 : V vfs vf1 [1472,94208,vgN9,vc2,vgNc,ve1,vgNe] 10 := va (Q:=vf1) (M:=vfs) (A:=[1472,94208,vgN9,vc2,vgNc,ve1,vgNe]) (K:=10) (target:=vf1) (ngoal:=34669652) (m60:=0x7ffffffffffffffffffffff) (guard:=vg0) (binit:=35995916385) (lanes:=[(357913941,9),(374957462,9),(6125015,9),(385971671,9),(vdj,9),(391999511,9)]) (by decide +kernel) (bc (vp rfl vgU216) (bc (vp rfl vgU217) (bc (vp rfl vgU218) (bc (vp rfl vhm) (bc (vp rfl vi9) (bc (vp rfl vja) vc)))))) (by decide +kernel)
def vgv : vaz := (0x1000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001,0x1c70001858058000f3c000b3cf00f2de78001a61800060e38000a3cf0002da68001a01450000d34034938e00028d3400090150154575c001359600049658001200d00d2575c001301501544078079a71c00060f3c000b1c70070d658001238e00029658001259600049500054054001545d01d0007007000170170005805800120000125c00004d300001358000048059600001450001554055101501545d74001971c00060f3c000b48048001c7000181c70070d80180180180186180006186006000180006000050050061800000186000006006006180006071c0000480000486180000018000618000018,0x7000000005800003c000000f00000078000041000040208000208200008068000000050000000034000e00000034000000001500000001308200008058000000000d0005c000000001500020078801c00000038000a00000700000001200e00000058000001600000000050000001440800800020020000200200008008000000001200000048000001200000048008200001040000000054000001500070001801c00000038000a4004000006000000070000100100100100104100004104004000100004000000050020800000104000004004000180000001c0000400000400180000010000410000010,0x41000000800800020800020410010504000106000000082000082080002104000100104000003400000820000882000080010010405c000041000041040001000800820208000200100104028078a2080002003c000000700000058000008200008208000201600049000040040001041001000040040001001000040040001000001040000041000001040000040041000001400000050051001001040074000001c0006003c0000480000010400010007007018000000018000018000000600000018000000001001006000000018000000600000410000401040000480000002080000018000018000000,0x820000840040000820000808200f09248001260000060e0000003c100005248001200000000820020820800020d04000101001040104000158000001248001200900925040001000500504040041041000040208000204100104208000218600009040001041000041000054040001541d001000700000017001000580000000000000480000492000012480000480580000000000000540000014014408200008208000202080002000000018600018041001040000000000000000000000000000000000000000000000000000000000000000000600000002080000000000000000000000000000000000,0x1040001000000000f04000120f00821a68001a00000000e3800003cf00005a00000000000000924024938000000000000001500000208000258000049600000000d00001144001101500000078000070000000820000808200209040001038000001600000049200048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001040041001500001040001041000040820000800000001c000000082002080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1c00000000000000f3c00013c000001e00000000000000000000000000000000000000000000d00000000000000000000000000001040001000000000000000000000001700000000000000000000000000000f0400011c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x60000001000000060000001c00000070000001400000060000001800000060000000c00000070000001400000040000001800000070000001800000060000001800000070000001c00000050000001800000060000001c00000060000001800000050000001800000050000001400000040000001000000040000001000000030000001400000050000001400000040000000c00000070000001c00000070000001c00000060000000c00000060000001c00000030000000c00000030000000c00000030000000c00000030000000c00000030000001000000040000000c00000030000000c0000003)
def ve4 : Nat → List W → Nat := vck (vcl 29) vgv
def veg : vdh := vda 30 63 6 vgv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK220 : vd7 vcv vc9 veg = true := by decide +kernel
abbrev vgP220 : List (Nat × Nat) := [(255651855,9),(385971671,9),(128991,8),(520220703,8),(7989150,8),(251720655,8),(503441310,8),(7604061,9),(veo,9),(477216796,9),(vdj,9),(391999511,9),(vfp,9),(238551950,8),(vgh,8),(ved,8),(221565773,8),(520095711,8),(3994575,8),(vfs,11)]
abbrev via := vae vcv vc9 12 [1984,126976,vgNb,vc5,vgNc,ve1,vfx,vgNe] vgP220
abbrev vh0 := vag vcv 0xffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820 12 via
abbrev vh3 := vbs (vc1 veg ve4) vcv vc9 0xffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck220_0 : ((vh0.drop 0).take 10).all vh3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck220_1 : (vh0.drop 10).all vh3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved220 : via.all (vbs (vc1 veg ve4) vcv vc9 0xffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820 12) = true := vg6 (vc1 veg ve4) vcv vc9 170984532 0xffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820 9 via (by decide +kernel) (vh (xs:=vh0) (p:=vh3) (d:=0) vgCheck220_0 vgCheck220_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU220 : V vcv vc9 [1984,126976,vgNb,vc5,vgNc,ve1,vfx,vgNe] 12 := vba (Q:=vc9) (M:=vcv) (A:=[1984,126976,vgNb,vc5,vgNc,ve1,vfx,vgNe]) (K:=12) (target:=vc9) (ngoal:=170984532) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=0x820820820820820820820820820820) (binit:=0x8649249249238e38e38e49249248e3) (lanes:=[(255651855,9),(385971671,9),(128991,8),(520220703,8),(7989150,8),(251720655,8),(503441310,8),(7604061,9),(veo,9),(477216796,9),(vdj,9),(391999511,9),(vfp,9),(238551950,8),(vgh,8),(ved,8),(221565773,8),(520095711,8),(3994575,8),(vfs,11)]) (vd5 ve4 vgTreeOK220) (by decide +kernel) (bc (vp rfl vgU191) (bc (vp rfl vhm) (bc (vp rfl vgU193) (bc (vp rfl vgU194) (bc (vp rfl vgU195) (bc (vp rfl vgU196) (bc (vp rfl vgU197) (bc (vb 4649150099415708309 vew rfl) (bc (vb 0x1b0850d708b19c20125308725d5035550c9 vew rfl) (bc (vb 0xf0850d708b19121b25d09c3d35035550c9 vew rfl) (bc (vp rfl vi9) (bc (vp rfl vja) (bc (vb 4680611858012 vhm rfl) (bc (vb 0x905d0850d709a1d92534db5035550d455c vgU205 rfl) (bc (vb vh6 vil rfl) (bc (vb 0x1705d08b0c21951db2484d965c vir rfl) (bc (vb 28866962769864885526 vgU210 rfl) (bc (vb 0x140530950d711619a1d921b25d29c vgU212 rfl) (bc (vb 11551743359863305108 vgU214 rfl) (bc (vp rfl vgU219) vc)))))))))))))))))))) vgSolved220
lemma vgU222 : V 32767 2814 [7,56,448,3584,4681,9362] 8 := va (Q:=2814) (M:=32767) (A:=[7,56,448,3584,4681,9362]) (K:=8) (target:=2814) (ngoal:=29953) (m60:=vgg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU224 : V 32767 3930 [7,56,448,3584,4681,10532] 8 := va (Q:=3930) (M:=32767) (A:=[7,56,448,3584,4681,10532]) (K:=8) (target:=3930) (ngoal:=28837) (m60:=vhs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjb : V 32767 3419 [7,56,448,3584,4681,10532] 8 := va (Q:=3419) (M:=32767) (A:=[7,56,448,3584,4681,10532]) (K:=8) (target:=3419) (ngoal:=29348) (m60:=vhs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU228 : V 65535 2934 vgA4 8 := va (Q:=2934) (M:=65535) (A:=vgA4) (K:=8) (target:=2934) (ngoal:=62601) (m60:=vh7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vim : V vgN6 56182 [15,240,3840,61440,69905,139810,297096] 10 := va (Q:=56182) (M:=vgN6) (A:=[15,240,3840,61440,69905,139810,297096]) (K:=10) (target:=56182) (ngoal:=992393) (m60:=0x7ffffffffffffffffffffffff) (guard:=8521760) (binit:=8788065) (lanes:=[(751479,9),(908765,9),(978670,9),(987135,9)]) (by decide +kernel) (bc (vb 0xda1041451861d12072482892d730a34b38c3dd44e4af4cf52b4db62c4714d3514612 vgU222 rfl) (bc (vb 0x550820c310416f1851c62072542882c930a35a38b3cc40d46c48e40f3eb59d631491693590 vgU224 rfl) (bc (vb 0x140410820c312c1441851c62132472882c931934a38b3cc42b44d3ce52f59d471651695590657652 vjb rfl) (bc (vb 0x31935a39b3dd40d44e48f4d042b46c4af4f1 vgU228 rfl) vc)))) (by decide +kernel)
lemma vgU232 : V 32767 2842 [7,56,448,3584,5266,10532] 8 := va (Q:=2842) (M:=32767) (A:=[7,56,448,3584,5266,10532]) (K:=8) (target:=2842) (ngoal:=29925) (m60:=vgg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU234 : V 65535 6501 vgA2 8 := va (Q:=6501) (M:=65535) (A:=vgA2) (K:=8) (target:=6501) (ngoal:=59034) (m60:=vcn) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU236 : V 65535 7013 vgA2 8 := va (Q:=7013) (M:=65535) (A:=vgA2) (K:=8) (target:=7013) (ngoal:=58522) (m60:=vh7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU238 : V 65535 7062 vgA2 8 := va (Q:=7062) (M:=65535) (A:=vgA2) (K:=8) (target:=7062) (ngoal:=58473) (m60:=vh7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjc : V vgN6 112997 [15,240,3840,61440,69905,148548,297096] 10 := va (Q:=112997) (M:=vgN6) (A:=[15,240,3840,61440,69905,148548,297096]) (K:=10) (target:=112997) (ngoal:=935578) (m60:=0xfffffffffffffffffffffffff) (guard:=vg0) (binit:=37086435425) (lanes:=[(978670,9),(987135,9),(1044735,9),(1048560,9),(749687,8),(900016,8)]) (by decide +kernel) (bc (vb 0x1b0410820c31151441851c62132472882c931934a38b3cc42b44d3ce4cf3d73dd46e4ef6f14dc vgU232 rfl) (bc (vb 0x31935b39c3dd40d44e48f4d042b46e4af4f1 vgU234 rfl) (bc (vb 0x2132552962d730934a38b3cc40d44e40f4d045b41c4dd62b46e42f4f1611 vgU236 rfl) (bc (vb 0x1605b09c0d31011421831c42052462872c830934a38b3cc40d44e3cf4d051941741d52b46e4ef4315114d5 vgU238 rfl) (bc (vb 0x190470810da11c14a0441ec2131552962d731b3493833cc41d44536f4cb1424eb3f138d14838e44f4104d116e152 vir rfl) (bc (vb 0x1b04608a0dc11504919d1c30531c72962c13143483ae3c241746f3c530b3cc3194313ce0cfa91aeb0d20ec vil rfl) vc)))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU248 : V 65535 9707 vgA4 9 := va (Q:=9707) (M:=65535) (A:=vgA4) (K:=9) (target:=9707) (ngoal:=55828) (m60:=vcn) (guard:=8521760) (binit:=8788065) (lanes:=[(46967,8),(56797,8),(61166,8),(65295,8)]) (by decide +kernel) (bc (vb 0x590870c210315b1091eb10425c28a2c830535d3ae3cb31a30632c3f134c34d vir rfl) (bc (vb 0x5d0c210715b10910425a2862c530a36b38b3cc4d951c5ac4d53173ad4f13d434d3ae viw rfl) (bc (vb 0x1b0530870c111a1540880822192552892c332b3573853cb14424634a3dc3ac36e3f138e vil rfl) (bc (vb 0xd0530870c111c16c09d1ee20f2552892c30d13572853cb0ca04404c34861a61b62d3f1059a8214e vj1 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjd : V 511303680 340320256 [7864320,vc8,vc3,ver,136347648] 8 := va (Q:=340320256) (M:=511303680) (A:=[7864320,vc8,vc3,ver,136347648]) (K:=8) (target:=340320256) (ngoal:=170983424) (m60:=vgN7) (guard:=32) (binit:=32) (lanes:=[(vgf,8)]) (by decide +kernel) (bc (vp rfl vcw) vc) (by decide +kernel)
abbrev vgP264 : List (Nat × Nat) := [(323749075,9),(323826880,9),(ved,9),(374956054,9),(318846163,9),(369190294,9)]
abbrev vib := vae vfs vf1 11 [23,1472,94208,vgN9,vgNc,vco,vgNe] vgP264
abbrev vh1 := vag vfs 0x7ffffffffffffffffffffff vg0 11 vib
abbrev vh4 := v2 vfs vf1 0x7ffffffffffffffffffffff vg0 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck264_0 : ((vh1.drop 0).take 1).all vh4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck264_1 : (vh1.drop 1).all vh4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved264 : vib.all (v2 vfs vf1 0x7ffffffffffffffffffffff vg0 11) = true := vcf vfs vf1 34669652 0x7ffffffffffffffffffffff vg0 8 vib (by decide +kernel) (vh (xs:=vh1) (p:=vh4) (d:=0) vgCheck264_0 vgCheck264_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU264 : V vfs vf1 [23,1472,94208,vgN9,vgNc,vco,vgNe] 11 := va (Q:=vf1) (M:=vfs) (A:=[23,1472,94208,vgN9,vgNc,vco,vgNe]) (K:=11) (target:=vf1) (ngoal:=34669652) (m60:=0x7ffffffffffffffffffffff) (guard:=vg0) (binit:=37086701730) (lanes:=[(323749075,9),(323826880,9),(ved,9),(374956054,9),(318846163,9),(369190294,9)]) (by decide +kernel) (bc (vb 0x1404e11a1961d029c301405599 vip rfl) (bc (vb 0x1961d029c31441a599 vip rfl) (bc (vb 0x5009611c1ce21429a38940b59b vjd rfl) (bc (vb 92275961146757981595 vjd rfl) (bc (vb 4680611858012 vih rfl) (bc (vb 0x904a0870c810b30f35061b65c vih rfl) vc)))))) vgSolved264
lemma vje : V 7987230 4775946 [30,7864320,1064964,2129928,4259856] 7 := va (Q:=4775946) (M:=7987230) (A:=[30,7864320,1064964,2129928,4259856]) (K:=7) (target:=4775946) (ngoal:=3211284) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhn : V 255 229 [3,12,48,106] 5 := va (Q:=229) (M:=255) (A:=[3,12,48,106]) (K:=5) (target:=229) (ngoal:=26) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
abbrev vgP275 : List (Nat × Nat) := [(7987230,8),(374956032,8),(238608398,8),(369188886,7),(vgf,7),(7987200,6),(374956054,9)]
abbrev vic := vae vgk vf0 10 [30,7864320,vc8,68173828,vfr,272695312] vgP275
abbrev vgt := vag vgk vcn vdx 10 vic
abbrev vgy := v2 vgk vf0 vcn vdx 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck275_0 : ((vgt.drop 0).take 6).all vgy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck275_1 : ((vgt.drop 6).take 10).all vgy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck275_2 : (vgt.drop 16).all vgy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved275 : vic.all (v2 vgk vf0 vcn vdx 10) = true := vcf vgk vf0 170983444 vcn vdx 7 vic (by decide +kernel) (vh (xs:=vgt) (p:=vgy) (d:=0) vgCheck275_0 (vh (xs:=vgt) (p:=vgy) (d:=6) vgCheck275_1 vgCheck275_2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU275 : V vgk vf0 [30,7864320,vc8,68173828,vfr,272695312] 10 := va (Q:=vf0) (M:=vgk) (A:=[30,7864320,vc8,68173828,vfr,272695312]) (K:=10) (target:=vf0) (ngoal:=170983444) (m60:=vcn) (guard:=vdx) (binit:=2306993957026) (lanes:=[(7987230,8),(374956032,8),(238608398,8),(369188886,7),(vgf,7),(7987200,6),(374956054,9)]) (by decide +kernel) (bc (vp rfl vje) (bc (vb 0x1d05a08b0d511415719b1ce20f0911c91c7088106043041 vgU5 rfl) (bc (vb 92275961146757981595 vje rfl) (bc (vb 0x5b09510335d3974054ce054 vgU4 rfl) (bc (vb 0x4e09c11105d3db11a4d7516 vgU4 rfl) (bc (vb 0x1904909d0cb11a15b1951d70540d63483813c3405047346 vhn rfl) (bc (vb 0x1705d08b1951ce20f0911db4d9 vi8 rfl) vc))))))) vgSolved275
set_option maxRecDepth 10000 in
lemma vjf : V vdj vdw [23,1472,vgN9,vc7,vcc,vgj] 10 := va (Q:=vdw) (M:=vdj) (A:=[23,1472,vgN9,vc7,vcc,vgj]) (K:=10) (target:=vdw) (ngoal:=34604116) (m60:=vgNd) (guard:=8521760) (binit:=9054305) (lanes:=[(vgh,9),(ved,9),(117440967,8),(119275968,8)]) (by decide +kernel) (bc (vp rfl vi6) (bc (vb 37468341596149405 vgU0 rfl) (bc (vp rfl vi7) (bc (vb 0x1d05a08b0d51141571841c520609b4811c2183213607609 vgU5 rfl) vc)))) (by decide +kernel)
lemma vgU281 : V 8128479 4981643 [1984,vgNb,262209,vgNf,2097672,4195344] 8 := va (Q:=4981643) (M:=8128479) (A:=[1984,vgNb,262209,vgNf,2097672,4195344]) (K:=8) (target:=4981643) (ngoal:=3146836) (m60:=vgg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU283 : V 8128479 4981643 [31,vgNb,262209,524418,vgNf,4195344] 8 := va (Q:=4981643) (M:=8128479) (A:=[31,vgNb,262209,524418,vgNf,4195344]) (K:=8) (target:=4981643) (ngoal:=3146836) (m60:=vgg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU286 : V 323826880 290205824 [1216,77824,4980736,vb4,vcd] 7 := va (Q:=290205824) (M:=323826880) (A:=[1216,77824,4980736,vb4,vcd]) (K:=7) (target:=290205824) (ngoal:=33621056) (m60:=vey) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjg : V 3933135 787339 [15,3932160,262209,524418,vgNf] 7 := va (Q:=787339) (M:=3933135) (A:=[15,3932160,262209,524418,vgNf]) (K:=7) (target:=787339) (ngoal:=3145796) (m60:=vey) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjh : V 460062747 290193419 [vc4,17039361,136314888,272629776,vdt] 7 := vb 0x804a09a0c91070170d905d4824c451c543 vjg rfl
set_option maxRecDepth 10000 in
lemma vgU294 : V 460064475 290194059 [1728,vc4,vdt,vc7,vcm,vgj] 9 := va (Q:=290194059) (M:=460064475) (A:=[1728,vc4,vdt,vc7,vcm,vgj]) (K:=9) (target:=290194059) (ngoal:=169870416) (m60:=vgNd) (guard:=8521760) (binit:=9054305) (lanes:=[(323749075,8),(460062747,8),(318768339,7),(443023386,7)]) (by decide +kernel) (bc (vb 0x404a09a0191161831c91d705d2954824c8 vjg rfl) (bc (vp rfl vjh) (bc (vb vh6 vgU4 rfl) (bc (vb 0x5d09c0db11a4d7516 vgU4 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vji : V 528222175 357303179 [1984,vgNb,vc5,vc7,vgNa,vcm,vgj] 11 := va (Q:=357303179) (M:=528222175) (A:=[1984,vgNb,vc5,vc7,vgNa,vcm,vgj]) (K:=11) (target:=357303179) (ngoal:=170918996) (m60:=0xffffffffffffffffffffffff) (guard:=142971416741920) (binit:=147510174558370) (lanes:=[(8128479,9),(385877463,9),(528220191,9),(117440967,8),(391905303,8),(460062747,8),(ved,9),(460064475,10)]) (by decide +kernel) (bc (vp rfl vgU281) (bc (vb vh6 vgU0 rfl) (bc (vb 0x804a08b0c910711c01b0d905d09a4824c4505543581 vgU283 rfl) (bc (vb 0x70490880d511415700408604505901b09d041643 vgU5 rfl) (bc (vb 0x1705d08b1111951db3013424d9 vgU286 rfl) (bc (vp rfl vjh) (bc (vb 0x5009611c1ce21429a38940b59b vev rfl) (bc (vp rfl vgU294) vc)))))))) (by decide +kernel)
lemma vgU300 : V 4095 345 [7,56,448,658,1316] 6 := va (Q:=345) (M:=4095) (A:=[7,56,448,658,1316]) (K:=6) (target:=345) (ngoal:=3750) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vin : V 32767 3417 [7,56,448,3584,5266,10532] 9 := va (Q:=3417) (M:=32767) (A:=[7,56,448,3584,5266,10532]) (K:=9) (target:=3417) (ngoal:=29350) (m60:=vhs) (guard:=8521760) (binit:=9050209) (lanes:=[(32319,8),(32711,8),(32760,8),(29183,7)]) (by decide +kernel) (bc (vb 0x90470880c610405d09501b2432812c230a34b38c4da31456e59c32c3573563b132d36f vj4 rfl) (bc (vb 0x90480870ec11d1560860450042432822c130b34a38c4da51435559c35b35736e3313afb0d36d38e vj4 rfl) (bc (vb 0x1d06d0950c61041891c72432812c230a34b38c4da31459b32c37132f38d38e viw rfl) (bc (vb 0x25a29b2dd30a34b38c32d36f3b1 vgU300 rfl) vc)))) (by decide +kernel)
lemma vgU304 : V 255 105 [7,56,82,36] 6 := va (Q:=105) (M:=255) (A:=[7,56,82,36]) (K:=6) (target:=105) (ngoal:=150) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU306 : V 255 89 [7,56,82,36] 5 := va (Q:=89) (M:=255) (A:=[7,56,82,36]) (K:=5) (target:=89) (ngoal:=166) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma veh : V 2047 857 [7,56,448,658,292] 8 := va (Q:=857) (M:=2047) (A:=[7,56,448,658,292]) (K:=8) (target:=857) (ngoal:=1190) (m60:=vgi) (guard:=2080) (binit:=2209) (lanes:=[(1991,7),(1599,6)]) (by decide +kernel) (bc (vb 0xf110914b1841c51c62474ed51459558a vgU304 rfl) (bc (vb 0x1941d521724728826d2b1 vgU306 rfl) vc)) (by decide +kernel)
lemma vjj : V 4095 3955 [7,56,448,585,1316] 7 := va (Q:=3955) (M:=4095) (A:=[7,56,448,585,1316]) (K:=7) (target:=3955) (ngoal:=140) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vf6 : V 4095 3923 [7,56,448,585,1316] 7 := va (Q:=3923) (M:=4095) (A:=[7,56,448,585,1316]) (K:=7) (target:=3923) (ngoal:=172) (m60:=vey) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU320 : V 4095 4051 [15,240,273,580,1160] 6 := va (Q:=4051) (M:=4095) (A:=[15,240,273,580,1160]) (K:=6) (target:=4051) (ngoal:=44) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjk : V 65535 64867 vgA2 9 := va (Q:=64867) (M:=65535) (A:=vgA2) (K:=9) (target:=64867) (ngoal:=668) (m60:=vg9) (guard:=8521760) (binit:=9050209) (lanes:=[(46967,8),(56251,8),(61166,8),(65295,7)]) (by decide +kernel) (bc (vb 0xda1041451861ed2072482892dd30a34b3af3cc36b3f134d vjj rfl) (bc (vb 0x9a0c310414519d1c620724829b2c930a36d38b3cc32b3af3f1 vf6 rfl) (bc (vb 0x1d04508408605a0821811c321b2482872c932d34a38b3cc36b3ef3b134d3cf vf6 rfl) (bc (vb 0x11b15d1ab1ef2052462872c830934a38b3cc66d31a37138d38e3cf vgU320 rfl) vc)))) (by decide +kernel)
lemma vjl : V 3933135 787339 [960,3932160,262209,524418,vgNf] 7 := va (Q:=787339) (M:=3933135) (A:=[960,3932160,262209,524418,vgNf]) (K:=7) (target:=787339) (ngoal:=3145796) (m60:=vey) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU330 : V 503439390 335601674 [30,vc8,33562626,134250504,268501008] 7 := va (Q:=335601674) (M:=503439390) (A:=[30,vc8,33562626,134250504,268501008]) (K:=7) (target:=335601674) (ngoal:=167837716) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjm : V 357912576 356798464 [86016,vgN8,veq,ver] 5 := va (Q:=356798464) (M:=357912576) (A:=[86016,vgN8,veq,ver]) (K:=5) (target:=356798464) (ngoal:=1114112) (m60:=16383) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjn : V 357827904 356778240 [1344,vgN8,17039424,272630784] 5 := va (Q:=356778240) (M:=357827904) (A:=[1344,vgN8,17039424,272630784]) (K:=5) (target:=356778240) (ngoal:=1049664) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vio : V 340788480 339738880 [1280,5242880,68157696] 4 := va (Q:=339738880) (M:=340788480) (A:=[1280,5242880,68157696]) (K:=4) (target:=339738880) (ngoal:=1049600) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
abbrev vgP348 : List (Nat × Nat) := [(7190208,8),(187478720,8),(323826880,8),(426088000,8),(vfw,8),(6657600,7),(318846144,7),(419534400,7),(153391680,6),(453095424,6),(2929344,6),(184595136,6),(323825664,6),(426086400,6),(2396736,5),(6656000,5),(50344128,5)]
abbrev vid := vae ves vfz 10 [1728,vc4,vdt,vcd,136348160,272696320] vgP348
abbrev vd9 := vag ves vgNd 0x20820820820820820820820820 10 vid
abbrev veb := v2 ves vfz vgNd 0x20820820820820820820820820 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck348_0 : ((vd9.drop 0).take 10).all veb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck348_1 : ((vd9.drop 10).take 7).all veb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck348_2 : ((vd9.drop 17).take 3).all veb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck348_3 : ((vd9.drop 20).take 9).all veb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck348_4 : (vd9.drop 29).all veb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved348 : vid.all (v2 ves vfz vgNd 0x20820820820820820820820820 10) = true := vcf ves vfz 169935936 vgNd 0x20820820820820820820820820 7 vid (by decide +kernel) (vh (xs:=vd9) (p:=veb) (d:=0) vgCheck348_0 (vh (xs:=vd9) (p:=veb) (d:=10) vgCheck348_1 (vh (xs:=vd9) (p:=veb) (d:=17) vgCheck348_2 (vh (xs:=vd9) (p:=veb) (d:=20) vgCheck348_3 vgCheck348_4))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU348 : V ves vfz [1728,vc4,vdt,vcd,136348160,272696320] 10 := va (Q:=vfz) (M:=ves) (A:=[1728,vc4,vdt,vcd,136348160,272696320]) (K:=10) (target:=vfz) (ngoal:=169935936) (m60:=vgNd) (guard:=0x20820820820820820820820820) (binit:=0x259659249249248e38e28a28a2) (lanes:=[(7190208,8),(187478720,8),(323826880,8),(426088000,8),(vfw,8),(6657600,7),(318846144,7),(419534400,7),(153391680,6),(453095424,6),(2929344,6),(184595136,6),(323825664,6),(426086400,6),(2396736,5),(6656000,5),(50344128,5)]) (by decide +kernel) (bc (vb 0x1004e0910cd1961d4217253295 vjl rfl) (bc (vb 0xd05308f0d111715518820e24929c2d400c09008b0da156143119 vf6 rfl) (bc (vb 0x1905d09a0cd1831c91d724e2954164824c8 vjl rfl) (bc (vb 0x570870ca10b0910dd30f3533db55a610 vgU330 rfl) (bc (vb 0xd05308f0d111715519a1d921d24e29c2d400c2420900850c815614408714b vf6 rfl) (bc (vb 0x4a08b1073173d441549d55a31b vhl rfl) (bc (vb 0x4808b10731735441561d699 vhl rfl) (bc (vb 0x4a08b1073173d441561d65c699 vhl rfl) (bc (vb 0x1904909d0cb11a15b1851ca0501c60dc308047481542483 vhn rfl) (bc (vb 0x1904909d0cb11a15b1911d004e0dc30804130318504714d vhn rfl) (bc (vb 0x1911cd24f1dd3593db4974d3516 vjm rfl) (bc (vb 0x1951d320e25729c31b2193dd19a vjn rfl) (bc (vb 0x31d35738e4994d351a38d4db vjm rfl) (bc (vb 0x19621029c31b41549959359d vjn rfl) (bc (vb 0x18b20a31d3db497516 vio rfl) (bc (vb 0x21029131d21749b516 vio rfl) (bc (vb 0x18b1c931d35b51a599 vio rfl) vc))))))))))))))))) vgSolved348
lemma vgU350 : V 5592405 4477185 [21,86016,vgN8,1065220,4260880] 8 := va (Q:=4477185) (M:=5592405) (A:=[21,86016,vgN8,1065220,4260880]) (K:=8) (target:=4477185) (ngoal:=1115220) (m60:=vep) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU354 : V 7720989 4509705 [29,vcq,266241,1064964,2129928] 7 := va (Q:=4509705) (M:=7720989) (A:=[29,vcq,266241,1064964,2129928]) (K:=7) (target:=4509705) (ngoal:=3211284) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU356 : V 8253440 5042176 [vgNb,266240,532480,1064960,2129920] 6 := va (Q:=5042176) (M:=8253440) (A:=[vgNb,266240,532480,1064960,2129920]) (K:=6) (target:=5042176) (ngoal:=3211264) (m60:=2097151) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU358 : V 120669 54025 [1856,118784,4161,33288,66576] 6 := va (Q:=54025) (M:=120669) (A:=[1856,118784,4161,33288,66576]) (K:=6) (target:=54025) (ngoal:=66644) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjo : V 369190294 335569282 [1408,90112,369098752,33562754,vfy] 6 := va (Q:=335569282) (M:=369190294) (A:=[1408,90112,369098752,33562754,vfy]) (K:=6) (target:=335569282) (ngoal:=33621012) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU362 : V 391999488 357330944 [vgN9,vc2,veq,vc3,ver] 6 := va (Q:=357330944) (M:=391999488) (A:=[vgN9,vc2,veq,vc3,ver]) (K:=6) (target:=357330944) (ngoal:=34668544) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU366 : V 453097152 285258368 [1728,vdt,16781376,33562752,134251008] 6 := va (Q:=285258368) (M:=453097152) (A:=[1728,vdt,16781376,33562752,134251008]) (K:=6) (target:=285258368) (ngoal:=167838784) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
abbrev vgP369 : List (Nat × Nat) := [(5592405,9),(vfp,9),(3408717,8),(221512512,8),(vgh,8),(153391689,7),(120669,7),(6657625,7),(218157901,7),(357913920,7),(419534425,7),(425985625,7),(3461965,9)]
abbrev vie := vae ve0 vef 11 [29,118784,vcq,vcp,vco,vfx,vgNe] vgP369
abbrev vfi := vag ve0 0xffffffffffffffffffffffff 0x20820820820820820820 11 vie
abbrev vfm := v2 ve0 vef 0xffffffffffffffffffffffff 0x20820820820820820820 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck369_0 : ((vfi.drop 0).take 1).all vfm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck369_1 : ((vfi.drop 1).take 2).all vfm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck369_2 : ((vfi.drop 3).take 6).all vfm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck369_3 : (vfi.drop 9).all vfm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved369 : vie.all (v2 ve0 vef 0xffffffffffffffffffffffff 0x20820820820820820820 11) = true := vcf ve0 vef 137430100 0xffffffffffffffffffffffff 0x20820820820820820820 8 vie (by decide +kernel) (vh (xs:=vfi) (p:=vfm) (d:=0) vgCheck369_0 (vh (xs:=vfi) (p:=vfm) (d:=1) vgCheck369_1 (vh (xs:=vfi) (p:=vfm) (d:=3) vgCheck369_2 vgCheck369_3)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU369 : V ve0 vef [29,118784,vcq,vcp,vco,vfx,vgNe] 11 := va (Q:=vef) (M:=ve0) (A:=[29,118784,vcq,vcp,vco,vfx,vgNe]) (K:=11) (target:=vef) (ngoal:=137430100) (m60:=0xffffffffffffffffffffffff) (guard:=0x20820820820820820820) (binit:=0x229249249249238e38a2) (lanes:=[(5592405,9),(vfp,9),(3408717,8),(221512512,8),(vgh,8),(153391689,7),(120669,7),(6657625,7),(218157901,7),(357913920,7),(419534425,7),(425985625,7),(3461965,9)]) (by decide +kernel) (bc (vp rfl vgU350) (bc (vb 0x904a0870c810b30f35061b65c vhm rfl) (bc (vb 0x170960d419121024e49d51c09a vcw rfl) (bc (vb 0x19120e25049d4db51a55c599 vcw rfl) (bc (vb 0xf0950c91031910d728531901d3db490296 vgU354 rfl) (bc (vb 0xd0d319125700e3843d43d951c555 vgU356 rfl) (bc (vb 2542555309847311 vgU358 rfl) (bc (vb 0x904a0870c810b30f35049b55a59d vjo rfl) (bc (vb 0xf0950db19121725d3500133594c465c vgU362 rfl) (bc (vb 0x1911dd2172493593933cf4db516 vit rfl) (bc (vb 0x904a0870c810b30f35061b65c vjo rfl) (bc (vb 0xd0d91071111d725d3533c455a vgU366 rfl) (bc (vb 0xe09a0d419121d2573993d351c vip rfl) vc))))))))))))) vgSolved369
lemma vgU392 : V 4095 858 [519,1080,73,146,292] 7 := va (Q:=858) (M:=4095) (A:=[519,1080,73,146,292]) (K:=7) (target:=858) (ngoal:=3237) (m60:=vep) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU394 : V 4095 721 [259,524,1072,85,170] 7 := va (Q:=721) (M:=4095) (A:=[259,524,1072,85,170]) (K:=7) (target:=721) (ngoal:=3374) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU396 : V 4095 660 [259,524,1072,85,170] 7 := va (Q:=660) (M:=4095) (A:=[259,524,1072,85,170]) (K:=7) (target:=660) (ngoal:=3435) (m60:=vey) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU399 : V 65535 10961 [4103,8248,16832,585,1170,2340] 9 := va (Q:=10961) (M:=65535) (A:=[4103,8248,16832,585,1170,2340]) (K:=9) (target:=10961) (ngoal:=54574) (m60:=vcn) (guard:=8521760) (binit:=9050209) (lanes:=[(61432,8),(64365,8),(64950,8),(47661,7)]) (by decide +kernel) (bc (vb 0x1306708f0c11021431841c52062472882c932534a2cb3cc4173665115313d5 vgU392 rfl) (bc (vb 0x530820c31251441851cf2062472952c830934a2cb3cc40d4263d15b13673ce3d7 vgU394 rfl) (bc (vb 0x250410820d510314418d1c52062532872c828934a38b3cc40f3665b13e73d7 vgU396 rfl) (bc (vb 0x5708408213114518d1cf2112432952c63483673c93d648a29d3ec48c65c64b65391a94e96e3e5 vj6 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU418 : V 32767 31383 vgA5 9 := va (Q:=31383) (M:=32767) (A:=vgA5) (K:=9) (target:=31383) (ngoal:=1384) (m60:=vht) (guard:=8521760) (binit:=9312353) (lanes:=[(31675,8),(32221,8),(32494,8),(20718,6)]) (by decide +kernel) (bc (vb 0x50900c80060031960c924129c2c730b34a38c3554194da35b39158e39d5ab32d3b19cda17 vjj rfl) (bc (vb 0x200f0850c808115518420325b2862c930a34b3da4194d136f5904d74dd32b4f19cda14369 vf6 rfl) (bc (vb 0xe0850c80941431860c90d12412842c730b38c3da3193953af55c59031731d6ab3319cda1b3a8 vf6 rfl) (bc (vb 0xe0410c50d41421841c621125b29c2d73071e93883f120b31531d56f2d064965630c9cd39a3a8 vhn rfl) vc)))) (by decide +kernel)
lemma vgU429 : V 65535 1653 [4152,8640,19968,585,1170,2340] 8 := va (Q:=1653) (M:=65535) (A:=[4152,8640,19968,585,1170,2340]) (K:=8) (target:=1653) (ngoal:=63882) (m60:=vcn) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU432 : V 32767 1003 vgA5 7 := va (Q:=1003) (M:=32767) (A:=vgA5) (K:=7) (target:=1003) (ngoal:=31764) (m60:=vhs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU434 : V 32767 1339 vgA5 7 := va (Q:=1339) (M:=32767) (A:=vgA5) (K:=7) (target:=1339) (ngoal:=31428) (m60:=vhs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU436 : V 65535 3446 vgA4 7 := va (Q:=3446) (M:=65535) (A:=vgA4) (K:=7) (target:=3446) (ngoal:=62089) (m60:=vh7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU438 : V 65535 1149 [4152,8640,19968,585,1170,2340] 7 := va (Q:=1149) (M:=65535) (A:=[4152,8640,19968,585,1170,2340]) (K:=7) (target:=1149) (ngoal:=64386) (m60:=vcn) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU440 : V vgN6 21483 [65776,134912,323584,4369,8738,17476,34952] 10 := va (Q:=21483) (M:=vgN6) (A:=[65776,134912,323584,4369,8738,17476,34952]) (K:=10) (target:=21483) (ngoal:=1027092) (m60:=0xfffffffffffffffffffffffff) (guard:=vdx) (binit:=2373548910689) (lanes:=[(913663,9),(1039837,9),(880759,8),(724991,8),(982799,8),(1031099,8),(1044206,8)]) (by decide +kernel) (bc (vb 0xb0880c50ca14108421309715b2d630c3433893c640d46838e4cf51441d62c3ef6d041995ca31426429 vjb rfl) (bc (vb 0x530820c31041551851c62072542882c930a35a38b3cc40d44e3cf41041b55c626468429571611616 vgU429 rfl) (bc (vb 0x90460d41070441011ec11325929a2d63083453823dc40a46834b38c52d3b159d40d68f59b951a15 viw rfl) (bc (vb 0x31935a39b3dc40d44e4a94cf4264684f1 vgU432 rfl) (bc (vb 0x1151561991da2052462872c830934a38b3cc42644d48e4cf45b49c4e83e94714904d2 vgU434 rfl) (bc (vb 0xb0470990c310a05b1c20152c130c3483af3c440e44d48f4d045c55d4715539569d2a2ba28ae6ae9 vgU436 rfl) (bc (vb 0x150410820c31141441851c62132472882c931934a38b3cc40d44e3cf45045b55c426668469571652656 vgU438 rfl) vc))))))) (by decide +kernel)
lemma viq : V 65535 379 vgA0 6 := va (Q:=379) (M:=65535) (A:=vgA0) (K:=6) (target:=379) (ngoal:=65156) (m60:=vcn) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU451 : V 65535 245 vgA0 6 := va (Q:=245) (M:=65535) (A:=vgA0) (K:=6) (target:=245) (ngoal:=65290) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vf7 : V 4095 31 [67,140,304,533,1066] 4 := va (Q:=31) (M:=4095) (A:=[67,140,304,533,1066]) (K:=4) (target:=31) (ngoal:=4064) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vg1 : V 4095 39 [67,140,304,533,1066] 4 := va (Q:=39) (M:=4095) (A:=[67,140,304,533,1066]) (K:=4) (target:=39) (ngoal:=4056) (m60:=vey) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vfu : V 511 7 [19,44,69,138] 3 := va (Q:=7) (M:=511) (A:=[19,44,69,138]) (K:=3) (target:=7) (ngoal:=504) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
abbrev vgP476 : List (Nat × Nat) := [(1012223,7),(1031743,7),(1040327,7),(1044472,7),(779992,5),(908101,5),(912232,5),(946614,5),(965686,5),(974214,5),(978352,5),(995391,5),(1003975,5),(1027640,5),(1036224,5),(741571,4),(745688,4),(759299,4),(763416,4),(864301,4),(876904,4),(891397,4)]
abbrev vif := vae vgN6 2037 9 vgA3 vgP476
abbrev vfj := vag vgN6 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820 9 vif
abbrev vfn := v2 vgN6 2037 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck476_0 : ((vfj.drop 0).take 13).all vfn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck476_1 : ((vfj.drop 13).take 9).all vfn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck476_2 : ((vfj.drop 22).take 13).all vfn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck476_3 : (vfj.drop 35).all vfn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved476 : vif.all (v2 vgN6 2037 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820 9) = true := vcf vgN6 2037 1046538 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820 6 vif (by decide +kernel) (vh (xs:=vfj) (p:=vfn) (d:=0) vgCheck476_0 (vh (xs:=vfj) (p:=vfn) (d:=13) vgCheck476_1 (vh (xs:=vfj) (p:=vfn) (d:=22) vgCheck476_2 vgCheck476_3)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU476 : V vgN6 2037 vgA3 9 := va (Q:=2037) (M:=vgN6) (A:=vgA3) (K:=9) (target:=2037) (ngoal:=1046538) (m60:=0x7ffffffffffffffffffffffff) (guard:=0x820820820820820820820820820820820) (binit:=0x9659659659649249249249249248a28a2) (lanes:=[(1012223,7),(1031743,7),(1040327,7),(1044472,7),(779992,5),(908101,5),(912232,5),(946614,5),(965686,5),(974214,5),(978352,5),(995391,5),(1003975,5),(1027640,5),(1036224,5),(741571,4),(745688,4),(759299,4),(763416,4),(864301,4),(876904,4),(891397,4)]) (by decide +kernel) (bc (vb 0x20030c81091471450c626529b2dc30a34c38b3e640e44f48d4d05af6176594684294ec99a467414a91aaeb12ab1 viq rfl) (bc (vb 0x1ab1ee2312472882c930a34b3a73cc40d44e48f4d06256a66e96ad49b492 vgU451 rfl) (bc (vb 0x430d911d1651841c62052472892c830a36638b3cc40d44f48e4d05af41765c6a866945b4d34ec99a467454a9146eb12b2b viq rfl) (bc (vb 0x1d0540930c31011421861c42052492872c832634a38b3cc40f44d3ce4105ab61765c6a866941b46c99a42741946eb12b2f viq rfl) (bc (vb 0xf0530940c60eb1821c12102442832dc3273491c734840b44a36e40c61a6256ac43160d94e628626a194516ad692a1b vf7 rfl) (bc (vb 0x530820e512916b1831cf20424529b2c63073663c940a46d30b4cc61a61c32c6313d49a84193d132e vf7 rfl) (bc (vb 0x2805409510d1431821cf2012462992c52e53483473c940b46b48a34c4a641b65c42d67136948e99049a451aeead3 vg1 rfl) (bc (vb 0x2b0460850e508208118d1c420325429b2dc1893473883e642e44b48a48c61a61346c6313a93ce9a83993d146d vf7 rfl) (bc (vb 0x2804406610214118d1cf2102592862c518834736742b44b48a4cc51449b65c4ad67192950e52c46545a52e492513 vg1 rfl) (bc (vb 0x2804406610f16c18d1c22012592862c51883672c73c942b44b48a4cc51449b65c4ad67192950e51052551a46e492 vg1 rfl) (bc (vb 0x290530940e510114218d1c320425b2852c61a63473883c942d44a2cb38c61a61c46c6313eb9a83993d146e3d23cf vf7 rfl) (bc (vb 0x304504618d1cf2102592ac2dc18a34b1e722e4084494874cc52649b6544ad67192950e4159eb91a9d19e5492 vg1 rfl) (bc (vb 0x20060840a512902b1811c520324f29b2dc30b3663ed4074494884cc61a61332c4f144d9a89ae4673d2 vf7 rfl) (bc (vb 0x2805409510218d1cf2102432812c51a534b1e720a4084474894a661b65c62d67146948e42c4ab45a4914ae612 vg1 rfl) (bc (vb 0xd0530940e512916b1811c32052422842c61a736638a3cb40744838944c61a61c6ac63142842d3994516ae68f vf7 rfl) (bc (vb 0x304401506c10f14a1811c221015929b2dc3063672294074484ae4c941432893194e94d965426a9146bb12 vfu rfl) (bc (vb 0x2d05409510314a1821c121015929b2dc3253463852294084474ae4493ac36833194e98f967466a9146b vfu rfl) (bc (vb 0x304401506c11b14a18d1cf2101412822dc1863691e72054074484ae4c941462840b93194e459465a91b12 vfu rfl) (bc (vb 0x2d05409510314a18d1cf2101422812dc1a53461e72054084474ae34936c62868b47194e41b629626a9162b612 vfu rfl) (bc (vb 0x201408112d14318d1cf21025929b2dc1853461e722940846b48734952c26893194e41526545146e492 vfu rfl) (bc (vb 0x2d05409510d1431821cf20125929b2dc1253461c53e940846b48748936c26843194e99026726645126e492253 vfu rfl) (bc (vb 0x540820ec11514a18d1cf21014329b2c41853651e720640746e48841c62840c37194e4ad629626a91492 vfu rfl) vc)))))))))))))))))))))) vgSolved476
lemma vjp : V 8191 857 [519,1080,2496,4169,146,292] 8 := va (Q:=857) (M:=8191) (A:=[519,1080,2496,4169,146,292]) (K:=8) (target:=857) (ngoal:=7334) (m60:=4398046511103) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vg2 : V 4095 2522 [7,56,960,73,1170,2340] 8 := va (Q:=2522) (M:=4095) (A:=[7,56,960,73,1170,2340]) (K:=8) (target:=2522) (ngoal:=1573) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU482 : V vgN6 11227 vgA3 9 := va (Q:=11227) (M:=vgN6) (A:=vgA3) (K:=9) (target:=11227) (ngoal:=1037348) (m60:=0xfffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vf8 : V 1023 411 [67,140,304,21,554] 7 := va (Q:=411) (M:=1023) (A:=[67,140,304,21,554]) (K:=7) (target:=411) (ngoal:=612) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU487 : V 511 226 [71,184,9,18,36] 6 := va (Q:=226) (M:=511) (A:=[71,184,9,18,36]) (K:=6) (target:=226) (ngoal:=285) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU489 : V 511 210 [67,140,48,21,42] 6 := va (Q:=210) (M:=511) (A:=[67,140,48,21,42]) (K:=6) (target:=210) (ngoal:=301) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjq : V 4095 1890 [519,1080,448,73,146,292] 8 := va (Q:=1890) (M:=4095) (A:=[519,1080,448,73,146,292]) (K:=8) (target:=1890) (ngoal:=2205) (m60:=vep) (guard:=2080) (binit:=2145) (lanes:=[(3647,7),(3803,7)]) (by decide +kernel) (bc (vb 0x19b1dc21d2472882c92652a82f1 vgU487 rfl) (bc (vb 0x9b0c31041571851c621d2472882c951629c2652a82f1 vgU489 rfl) vc)) (by decide +kernel)
lemma vgU494 : V 32767 1086 [271,752,1041,2082,4164,8328] 7 := va (Q:=1086) (M:=32767) (A:=[271,752,1041,2082,4164,8328]) (K:=7) (target:=1086) (ngoal:=31681) (m60:=vgg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU496 : V 65535 4446 vgA0 7 := va (Q:=4446) (M:=65535) (A:=vgA0) (K:=7) (target:=4446) (ngoal:=61089) (m60:=vcn) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vho : V 4095 286 [71,184,265,530,1060] 6 := va (Q:=286) (M:=4095) (A:=[71,184,265,530,1060]) (K:=6) (target:=286) (ngoal:=3809) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU503 : V 65535 143 vgA0 6 := va (Q:=143) (M:=65535) (A:=vgA0) (K:=6) (target:=143) (ngoal:=65392) (m60:=vg9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU505 : V vgN6 34110 [4111,8432,20224,33041,66082,132164,264328] 9 := va (Q:=34110) (M:=vgN6) (A:=[4111,8432,20224,33041,66082,132164,264328]) (K:=9) (target:=34110) (ngoal:=1014465) (m60:=0xffffffffffffffffffffffff) (guard:=vdx) (binit:=2373548910689) (lanes:=[(1028351,8),(784247,8),(766071,7),(775943,7),(897211,7),(974093,7),(1015534,7)]) (by decide +kernel) (bc (vb 0x21925a29b2dc30934a3a93cb40c44d48e4cf4664a83eb42c46d4ae4f1 vgU494 rfl) (bc (vb 0xe61041451861d62072482892dc30a34b38c3cd40e44f4ae4d05194da51b4d352846942b52c46d431511 vgU496 rfl) (bc (vb 0xec1041451861d621925a29b2dc3073483a93c940a44b4ae4cc5263683eb41346d4f150d511514 vho rfl) (bc (vb 0x430ec11915b19a1d62042462852dc3073693883c940b44a4ae4cc5263a842b31346d4f150d38e410514 vho rfl) (bc (vb 0xac0c31041451961c621925a29b2dc3073483a93c940a46e48b4cc5263283eb41342d4f150d50e511512514 vho rfl) (bc (vb 0x6c0820c311915b19c1d620425a2852c63073693883c942e44a48b4cc5263a84ab4534ed33150d38e4504514d2 vho rfl) (bc (vb 0x1a0410820c31131441851c62192472882c930a34b38c3eb40d44e40f4d051b55c42645452856942c52d56e471512555 vgU503 rfl) vc))))))) (by decide +kernel)
lemma vjr : V 8191 1945 [519,56,448,1097,2194,292] 8 := va (Q:=1945) (M:=8191) (A:=[519,56,448,1097,2194,292]) (K:=8) (target:=1945) (ngoal:=6246) (m60:=4398046511103) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjs : V 16383 9563 [519,1080,2496,4169,8338,292] 8 := va (Q:=9563) (M:=16383) (A:=[519,1080,2496,4169,8338,292]) (K:=8) (target:=9563) (ngoal:=6820) (m60:=vis) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU514 : V 255 99 [19,44,69,138] 6 := va (Q:=99) (M:=255) (A:=[19,44,69,138]) (K:=6) (target:=99) (ngoal:=156) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjt : V 127 52 [19,12,5,42] 6 := va (Q:=52) (M:=127) (A:=[19,12,5,42]) (K:=6) (target:=52) (ngoal:=75) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU523 : V 1023 395 [7,56,73,146,292] 7 := va (Q:=395) (M:=1023) (A:=[7,56,73,146,292]) (K:=7) (target:=395) (ngoal:=628) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vju : V 1023 482 [71,184,265,530,36] 7 := va (Q:=482) (M:=1023) (A:=[71,184,265,530,36]) (K:=7) (target:=482) (ngoal:=541) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU531 : V 127 75 [19,12,5,42] 6 := va (Q:=75) (M:=127) (A:=[19,12,5,42]) (K:=6) (target:=75) (ngoal:=52) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjv : V 1023 555 [7,56,73,146,292] 7 := va (Q:=555) (M:=1023) (A:=[7,56,73,146,292]) (K:=7) (target:=555) (ngoal:=468) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vfv : V 1023 881 [3,76,176,21,298] 7 := va (Q:=881) (M:=1023) (A:=[3,76,176,21,298]) (K:=7) (target:=881) (ngoal:=142) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU545 : V 16777215 16766411 [32799,66528,162816,263201,526402,1052804,2105608,4211216] 8 := va (Q:=16766411) (M:=16777215) (A:=[32799,66528,162816,263201,526402,1052804,2105608,4211216]) (K:=8) (target:=16766411) (ngoal:=10804) (m60:=0xfffffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhp : V 65535 65165 vgA0 7 := va (Q:=65165) (M:=65535) (A:=vgA0) (K:=7) (target:=65165) (ngoal:=370) (m60:=vg9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vf9 : V vgN6 1047379 vgA3 7 := va (Q:=1047379) (M:=vgN6) (A:=vgA3) (K:=7) (target:=1047379) (ngoal:=1196) (m60:=0x7ffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjw : V vgN6 1046133 vgA3 7 := va (Q:=1046133) (M:=vgN6) (A:=vgA3) (K:=7) (target:=1046133) (ngoal:=2442) (m60:=0x7ffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhq : V 65535 65118 vgA0 6 := va (Q:=65118) (M:=65535) (A:=vgA0) (K:=6) (target:=65118) (ngoal:=417) (m60:=vis) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
abbrev vgP567 : List (Nat × Nat) := [(1069515775,9),(785856526,8),(896554677,8),(1014002588,8),(1021210652,8),(972875577,8),(989686618,8),(1002275707,8),(1005449056,8),(1035895741,8),(1039071136,8),(1052705758,8),(1055882176,8),(736472416,7),(762328493,7),(867795571,7),(920344598,7)]
abbrev vig := vae vgi vha 11 [1048607,2098144,4226048,9404416,16811041,33622082,67244164,134488328,268976656] vgP567
abbrev vgu := vag vgi 0xffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 11 vig
abbrev vgz := v2 vgi vha 0xffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck567_0 : ((vgu.drop 0).take 13).all vgz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck567_1 : ((vgu.drop 13).take 10).all vgz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck567_2 : (vgu.drop 23).all vgz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved567 : vig.all (v2 vgi vha 0xffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 11) = true := vcf vgi vha 340532 0xffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 8 vig (by decide +kernel) (vh (xs:=vgu) (p:=vgz) (d:=0) vgCheck567_0 (vh (xs:=vgu) (p:=vgz) (d:=13) vgCheck567_1 vgCheck567_2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU567 : V vgi vha [1048607,2098144,4226048,9404416,16811041,33622082,67244164,134488328,268976656] 11 := va (Q:=vha) (M:=vgi) (A:=[1048607,2098144,4226048,9404416,16811041,33622082,67244164,134488328,268976656]) (K:=11) (target:=vha) (ngoal:=340532) (m60:=0xffffffffffffffffffffffffffffffffffffffffffff) (guard:=0x20820820820820820820820820) (binit:=0x249249238e38e38e38e38e38e2) (lanes:=[(1069515775,9),(785856526,8),(896554677,8),(1014002588,8),(1021210652,8),(972875577,8),(989686618,8),(1002275707,8),(1005449056,8),(1035895741,8),(1039071136,8),(1052705758,8),(1055882176,8),(736472416,7),(762328493,7),(867795571,7),(920344598,7)]) (by decide +kernel) (bc (vb 0x2ab2ec32d36e3af3cb40c44d48e4cf5105515a85d26136546956d671775891b95ca31769 vgU545 rfl) (bc (vb 0x140410820c311515a19b1dc2252682932c43053463973d94074482892dd30a56638b5cc3eb34d40e44f5ef75046c56d42ea18771451552 vhp rfl) (bc (vb 0x405308501708608709b2252492812d43023553833d941a45c3282dd34b54c34a5e63cd42b38e46f54f75056c5ed76ea18431551a12756 vhp rfl) (bc (vb 0x1406508609a19b1c32012422932dc3093473883d942845729531d54a44c5e63eb3af34f44d44e75056c5ed42ea18771551a12 vhp rfl) (bc (vb 0x1405d0850c808215a19b0dc2252682932d73063493833d941544428740e5662cf5cd3eb5ef44c44a75042c56d46ea18771552 vhp rfl) (bc (vb 0x6f0990c21031441961d72052462872f13153483893ca41a45b48b4cc48e48f5d04914ac46d6d2713754a18aa972b6ee vf9 rfl) (bc (vb 0x310470990c910815a04a1170cc04b06f0c13153433823d640445b4864c530f4cd5ce5ec49146d6d3712754a18aa972e71c75d vf9 rfl) (bc (vb 0x470990ca1041430491d704c1062af07131535a3963c240845b48b4c531139332c5d24cd34f5ed6d070e754a18aa976b76e75c vf9 rfl) (bc (vb 0x3106f0990d611a14818215720524b2472c131534438a3c940345b4864cc32c3524915d35cf3cd36d6ce710754a18aa972b6ee vf9 rfl) (bc (vb 0xb06e0820c50c814c1950c320624901d27131635b3973ca41a4414844c74d23133af5d16105ec34d6ce4cf754a18aa96d975c vjw rfl) (bc (vb 0x1b06f0990d711514819614220524b2492f130334638c3c741a4414844ca4ed3d25d130f5ec3cd6ce710754a18aa976e75c75d vf9 rfl) (bc (vb 0x170490cc1061191c104a04429607131535a3af3db40844248b4c531331132c5d24ed34f3cd6d070e754a18aa96eb76e75c vf9 rfl) (bc (vb 0x1706e09a0f111615b18a1c120720429d2cb3023483853d540c4434894c63ec3913525d362f3504cd6cf6ce754a18aa96eb75975c vjw rfl) (bc (vb 0x1905a0a60d31141411821dc2032682842c53153463973c740845b2892dd32554a38b5cc34d3ce46d40f5ef75076b42c56ea18771 vhq rfl) (bc (vb 0x405a08600501408119c1c32022682872d33093483973d942645b2d535d2cb54a38c5e53cd3ed44f44e46f7505eb42c56ea18a31752769 vhq rfl) (bc (vb 0x50440a605300600801c21d24929a2d93153543973c240145b3e834330b54c3a55ca54e46d42f5cf7505eb56c76ea18a31551756769 vhq rfl) (bc (vb 0x190430490d31061151971dc05a26829d2c23083543853db4014470e634456f44e5cd42d2ca3cc5e57505eb46c76ea18a31451756769 vhq rfl) vc))))))))))))))))) vgSolved567
set_option maxRecDepth 10000 in
lemma sol495 : root 495 := vbn (Ms:=32441310) (Ks:=10) (by decide +kernel) (vb 0x18818918a18b41445549641749a41b5dc61d vkc rfl)
set_option maxRecDepth 10000 in
lemma sol503 : root 503 := vbn (Ms:=980925) (Ks:=10) (by decide +kernel) (vb 0x1471c91ca1cb1cd1cf3501d13534553564d7 vgU18 rfl)
set_option maxRecDepth 10000 in
lemma sol507 : root 507 := vbn (Ms:=33554400) (Ks:=11) (by decide +kernel) (vb 0x14714814914a14b14d2ce14f2d01512d31544552d61574592da15b5dc45d vgU41 rfl)
set_option maxRecDepth 10000 in
lemma sol509 : root 509 := vbn (Ms:=31389629) (Ks:=11) (by decide +kernel) (vb 0x1471c91ca1cb1cd1cf3501d13534553564d74594db5dc45d vgU52 rfl)
set_option maxRecDepth 10000 in
lemma sol510 : root 510 := vbn (Ms:=24871671) (Ks:=10) (by decide +kernel) (vb 0x14714814924b3d341445541745955a41b45d vko rfl)
abbrev vgExt511 : List Nat := [31,992,31744,1015808,32505856,34636833,69273666,138547332,277094664]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol511 : root 511 := vay 511 5 vgExt511 (fun w : Nat => if w = 1082401 then 34636833 else if w = 2164802 then 69273666 else if w = 4329604 then 138547332 else if w = 8659208 then 277094664 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vad (L:=[(1039074240,21561792,9),(1038091230,88080842,9),(940441628,134742024,7),(1039073280,289996800,8),(900530176,352911360,7),(969801728,424148992,7),(738198230,536871106,7),(761266880,624951488,7),(705352704,671650816,7),(973079485,704643465,8),(806224796,805831048,8)]) (by decide +kernel) (bc (vb 0x1705a09b0dc1141551811c22032442962dd32c36d3ae3f140544648740828948a5cb60c4135cd40e60f7509519989d9a1e9a6 vj5 rfl) (bc (vb 0x1c0410820c310415a1851c620724829b2dd32c36d3ae3f154958a5cb60c5965cd58e60f7509579989d9a1e9a6 vix rfl) (bc (vb 0x160550810c21031571ad1ee2314444854c66c770874999c9dda1e vg3 rfl) (bc (vb 0x140550960d711a15b19c1dd22c26d2ae2f14014424834044854065c76084095ca60b74c9519989d9a1e vkq rfl) (bc (vb 0x150410870db1021480ad16e2313463c341449641749a4095dc61d0ce6107519449d9a1e vcw rfl) (bc (vb 0x150410870db1021480ad16e2313463c340945649c4d01121135945da60e5c55d77519989d9a1e vcw rfl) (bc (vb 0x310410820ed10314b1841c522c2466876c874995b99ca1ea26a27 vgl rfl) (bc (vb 0x2d07108b0da11b15d1811c222c2435445856065876c874995799ca1ea26a27 vgU5 rfl) (bc (vb 0x2d07108b0da11b15d1ac1cf20d0822011c33c54444904c65125945086c774991599ca1ea25 vgU5 rfl) (bc (vb 0x1406d0950d711615a1ab1db21d25c2ae2f134938a3cc40b08210410314e1c61d17509059889c7a1e9e59e7 vev rfl) (bc (vb 0x2e0570810c21031711951c42052462964474884c929329470a74b9dda1ea28 vft rfl) vc))))))))))))
set_option maxRecDepth 10000 in
lemma sol751 : root 751 := vbn (Ms:=33554431) (Ks:=12) (by decide +kernel) (vb 0x14714814914a14b14d2ce14f2d01512d31544552d61574592da15b5dc45d vgU128 rfl)
set_option maxRecDepth 10000 in
lemma sol759 : root 759 := vbn (Ms:=16220655) (Ks:=10) (by decide +kernel) (vb 0x140530950d711615a1991db21d24629c3c24014433c54483c70c95cb3d2250244 vko rfl)
set_option maxRecDepth 10000 in
lemma sol763 : root 763 := vbn (Ms:=33554400) (Ks:=11) (by decide +kernel) (vb 0x14714814914a14b14d2ce14f2d01512d31544552d61574592da15b5dc45d vgU147 rfl)
set_option maxRecDepth 10000 in
lemma sol765 : root 765 := vbn (Ms:=31359933) (Ks:=10) (by decide +kernel) (vb 0x140530950d711615a1861db21d25c2993c24433c50044480095cb5ca441 vkc rfl)
set_option maxRecDepth 10000 in
lemma sol766 : root 766 := vbn (Ms:=31359933) (Ks:=10) (by decide +kernel) (vb 0x140530950d711615a1861db21d25c2993c24433c50044480095cb5ca441 vij rfl)
abbrev vgExt767 : List Nat := [31,992,31744,1015808,32505856,34636833,69273666,138547332,285753872]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol767 : root 767 := vay 767 5 vgExt767 (fun w : Nat => if w = 1082401 then 34636833 else if w = 2164802 then 69273666 else if w = 4329604 then 138547332 else if w = 17318416 then 285753872 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vad (L:=[(1003488189,22020489,9),(1004438432,56131968,9),(940441628,134742024,7),(973079485,268435849,8),(838887200,301999360,7),(939525020,402653576,7),(969801728,558366720,7),(718274573,676331529,7),(637895008,570523968,7),(1039073280,759758848,8),(835584028,826802184,8)]) (by decide +kernel) (bc (vb 0x505a0860c80070890150ca08c0cb0d909d32c36d3ae3f14d75545425c45c354d69c68e5cf7509169989dba1e9e7 vj5 rfl) (bc (vb 0x1c0530950d711614919a1ca14c1cb1d915d32c36d3ae3c14424444c34c54f14465c85c75cd6943ce44f75091b9989d2a1e9a5a27 vix rfl) (bc (vb 0x160550840860971ad1ee2314414834c24d24d36c770874999c9dda1e vg3 rfl) (bc (vb 0x5508210314519b1c620824729d2f121621a26c6ca74c91c9ae9eda1e9e7 vkq rfl) (bc (vb 0x150410870db1021560880ae21025c29433139a20640f28412d20b58a41720d4097519059c3a1e vcw rfl) (bc (vb 0x150410960d011c1481ad15420e25a2ae2060c340940404740259b2455b125775198b9caa1ea27a28 vcw rfl) (bc (vb 0x310570950ed11614b1ac1dd21b15c4424834c14921135c66042145c85c77499989d9a1e9a8 vgl rfl) (bc (vb 0x507108408601b09d1ac1ed21929c5025815c32156482875da74990b998a1e927 vgU5 rfl) (bc (vb 0x2d07108b0da11b1441851dd2062540963c140248325149020720820a74992c953a1e vgU5 rfl) (bc (vb 0x6d0820c310416b1851ee2062472882f134938a3cc41445549641749a41b5dc61d40e5cf61175094b9989d9a1e9e6 vev rfl) (bc (vb 0x2e0570870c91081710951160db25d29c4414834c24921134c45c660529874b9d9a1e vft rfl) vc))))))))))))
set_option maxRecDepth 10000 in
lemma sol879 : root 879 := vbn (Ms:=32441310) (Ks:=10) (by decide +kernel) (vb 0x4a09611c18819420221a28740945548329b48b5c561d413 vij rfl)
set_option maxRecDepth 10000 in
lemma sol887 : root 887 := vbn (Ms:=31389629) (Ks:=11) (by decide +kernel) (vb 0x1471c91ca1cb1cd1cf3501d13534553564d74594db5dc45d vgU179 rfl)
set_option maxRecDepth 10000 in
lemma sol891 : root 891 := vbn (Ms:=32471070) (Ks:=10) (by decide +kernel) (vb 0x2ce30f2d031131445549631749a31b5dc61d vik rfl)
set_option maxRecDepth 10000 in
lemma sol893 : root 893 := vbn (Ms:=31359933) (Ks:=10) (by decide +kernel) (vb 0x90530950db10314b1861d701d2451993ca45605c4c43c84504545da1825c7441 vij rfl)
set_option maxRecDepth 10000 in
lemma sol894 : root 894 := vbn (Ms:=33554431) (Ks:=12) (by decide +kernel) (vb 0x14714814914a14b14d2ce14f2d01512d31544552d61574592da15b5dc45d vgU220 rfl)
abbrev vgExt895 : List Nat := [31,992,31744,1015808,32505856,34636833,69273666,142876936,285753872]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol895 : root 895 := vay 895 5 vgExt895 (fun w : Nat => if w = 1082401 then 34636833 else if w = 2164802 then 69273666 else if w = 8659208 then 142876936 else if w = 17318416 then 285753872 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vad (L:=[(930864864,22650048,10),(1004438461,56131977,10),(787481071,72352203,9),(969802624,155713920,8),(838861493,268435585,7),(838882976,301995136,7),(839548949,537427969,7),(637534439,570425539,7),(619118606,608239626,8),(839570432,805868544,7)]) (by decide +kernel) (bc (vb 0x1b06b0af0d51191411821c321a2442852c63073573883c940a44b49d4cc40d54e54f4504514d27549169719eca1ea259e6a28 vim rfl) (bc (vb 0x550820c31041451af1c62072482962d731935b39c3c942b44a48b4cc44d49d4ce5cf4506514f15d275491a9989eea1e9e7 vjc rfl) (bc (vb 0x1191451861c720825a29b2dc32b36c3ae3f150954a58b5cc54d58e5cf750916957998a1e vgU248 rfl) (bc (vb 0x1d06e0af0cc10819b10121324729c0f14432154c94d25425845d660a61429710b7459989d9a1e vew rfl) (bc (vb 0x20150d61011451971c622e24428a1cb1ed1b164870774991a9dda1e928a25 vg3 rfl) (bc (vb 0x150410870db10215608809022e25c29430e30639a40a28412d30b5b13974097519059cfa1ea28 vcw rfl) (bc (vb 0x710ed10214b1ac1d32171553c44461d04c521464770874991a9dda1e vgl rfl) (bc (vb 0xda11b1441851c621d1c723174992c96da1e vgU5 rfl) (bc (vb 0x2e04508605c0b11951d621425729a4024434812111922495c729368a69874b95ba1ea26 vft rfl) (bc (vb 0x2d07108b0da11b15d1ac1d72130853063843c24154432104c14121d438840d4077499119cfa1e928 vgU5 rfl) vc)))))))))))
set_option maxRecDepth 10000 in
lemma sol943 : root 943 := vbn (Ms:=24895223) (Ks:=11) (by decide +kernel) (vb 0x14714814924b24d2ce24f2513d325445525745955a25b45d vgU264 rfl)
set_option maxRecDepth 10000 in
lemma sol951 : root 951 := vbn (Ms:=32441310) (Ks:=10) (by decide +kernel) (vb 0x5009611c18e1d420225a28728838938a40f45548329b4915c561d vik rfl)
set_option maxRecDepth 10000 in
lemma sol955 : root 955 := vbn (Ms:=32471070) (Ks:=10) (by decide +kernel) (vb 0x2ce30f2d031131445549631749a31b5dc61d vgU275 rfl)
set_option maxRecDepth 10000 in
lemma sol957 : root 957 := vbn (Ms:=24871671) (Ks:=10) (by decide +kernel) (vb 0x1705d08b15519b1c91c62433d34194474c11d455a402451 vjf rfl)
set_option maxRecDepth 10000 in
lemma sol958 : root 958 := vbn (Ms:=33522687) (Ks:=11) (by decide +kernel) (vb 0x14714814914a14b3d34144553d64174593da41b5dc45d vji rfl)
abbrev vgExt959 : List Nat := [31,992,31744,1015808,32505856,34636833,71438468,142876936,285753872]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol959 : root 959 := vay 959 5 vgExt959 (fun w : Nat => if w = 1082401 then 34636833 else if w = 4329604 then 71438468 else if w = 8659208 then 142876936 else if w = 17318416 then 285753872 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vad (L:=[(896205526,21561538,9),(604701398,67698882,8),(806027990,269025474,8),(645103840,542212288,8),(644874464,575668416,7),(896204800,625541120,7),(858783763,823132163,7),(930087671,927989955,9)]) (by decide +kernel) (bc (vb 0x170410820d510315b1841c521424629a2dd32d36f3b140744841254a40b60c41640d60e74f9519d9a1e vin rfl) (bc (vb 0x170410820d51031711841c52142462ad40744841268a74b95ba1ea26 veh rfl) (bc (vb 0x170410d51021711c91d42482ad40444624541225170a74b9dda1ea28 veh rfl) (bc (vb 0x1306d0820d912515518f1db22b2462a62f134918a3d440e45a00c3cb19755119d0d20d61dc750104743a1e101a2ea05 vev rfl) (bc (vb 0x2d07108b0da11b1441861c521d0ac501543582615219749916957a1ea26 vgU5 rfl) (bc (vb 0x2d07108b0da11b15d1ac1d72140954064442050925431c16022074087499519d9a1ea26a28 vgU5 rfl) (bc (vb 0x504608b0da00405d1ac1f121909b50254320120856d5077499169d5a1e vgU5 rfl) (bc (vb 0xd91041451861c721b24829a2dd32b36d3af3f150954a58b54c58d50e54f7509169579d5a1e9659e6 vjk rfl) vc)))))))))
set_option maxRecDepth 10000 in
lemma sol975 : root 975 := vbn (Ms:=16220655) (Ks:=10) (by decide +kernel) (vb 0x190530870c111615a09420224629c3dd41744b20509151b2150895c30d22505c4 vjf rfl)
set_option maxRecDepth 10000 in
lemma sol983 : root 983 := vbn (Ms:=33522687) (Ks:=11) (by decide +kernel) (vb 0x140530950d711615a1991db21d25c2863c24014433c54044483c74095cb3ca5d0451 vji rfl)
set_option maxRecDepth 10000 in
lemma sol987 : root 987 := vbn (Ms:=29224800) (Ks:=10) (by decide +kernel) (vb 0x14714820a20b20d2ce2d03912d33942d63975192da5dc51d vgU348 rfl)
set_option maxRecDepth 10000 in
lemma sol989 : root 989 := vbn (Ms:=31389629) (Ks:=11) (by decide +kernel) (vb 0x1471c91ca1cb1cd1cf3501d13534553564d74594db5dc45d vgU369 rfl)
set_option maxRecDepth 10000 in
lemma sol990 : root 990 := vbn (Ms:=31359933) (Ks:=10) (by decide +kernel) (vb 0xf04a0950db1031511861d721d04528835945649c4c404e4532945da5cb5c9458 vik rfl)
abbrev vgExt991 : List Nat := [31,992,31744,1015808,32505856,35719234,71438468,142876936,285753872]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol991 : root 991 := vay 991 5 vgExt991 (fun w : Nat => if w = 2164802 then 35719234 else if w = 4329604 then 71438468 else if w = 8659208 then 142876936 else if w = 17318416 then 285753872 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vad (L:=[(752255405,5276041,9),(618037261,72384521,8),(685146125,139493385,8),(645103840,542212288,8),(644874464,575668416,7),(738197933,603980169,7),(705003872,671187264,7),(787972576,777093568,9)]) (by decide +kernel) (bc (vb 0x70530880c911614a01b08b0cc15909c0dd32d36f3b13c14424434d75041104c55c65d265464d5ce51a74f955998a1e vin rfl) (bc (vb 0x70530880c91161710140990db26d29c3c14424433d75041105c650a29874b955a1e veh rfl) (bc (vb 0x405308600501c0b11941d721526d2963c14431992072901c95c85d228a74b998a1ea27 veh rfl) (bc (vb 0x6d0850ee0a51511971dd22b2462a62f134938a3ce39445a48c38b50f55519b61261619c188750084603a1ea13059 vev rfl) (bc (vb 0x2d07108b0da11b1431811c221d16c506544585615547588219749916957a1ea25a26 vgU5 rfl) (bc (vb 0x607108408509b00319d1c12022ac64b1c76c86ed74995a99ca1e vgU5 rfl) (bc (vb 0x2d07108b0da11b1431821dd20116c3c64054844d15504886c774991699ca1e927a25 vgU5 rfl) (bc (vb 0x140530950d911614a1891cb18c15b1dc19d32b36d3af3c24014433c44465875c83d264d3ce5cf59a750931957998a1e965a26 vjk rfl) vc)))))))))
abbrev vgExt1007 : List Nat := [33554463,67109856,134249472,269451264,1082401,2164802,4329604,8659208,17318416]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol1007 : root 1007 := vay 1007 5 vgExt1007 (fun w : Nat => if w = 31 then 33554463 else if w = 992 then 67109856 else if w = 31744 then 134249472 else if w = 1015808 then 269451264 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vad (L:=[(1031528160,22650048,10),(626000565,89129089,8),(1001220122,151595018,9),(725635092,188747776,7),(851836940,272629768,7),(860487700,323485696,7),(849674250,536936458,7),(585564174,574685194,8),(878903488,809566400,7),(640680035,605028419,7)]) (by decide +kernel) (bc (vb 0x1b06b0af0d511914818c15021a24428518935738140a44e49d4c240754b44f5434164536d175497199c9eca1ea27a26 vim rfl) (bc (vb 0x905d0860d51031081b101b2422ad4d90c75844c14ca74b957a1ea26 veh rfl) (bc (vb 0x1c0470960c310b15a05b1ed2142711112c532c3413893dd2c648238a0c85ae5c460c60f49734d3ce7509139989d9a1ea27a28 vix rfl) (bc (vb 0x150410960db11c1481ad16e23131434639a3c340d4040473c261d39042510e751745989a1ea27 vcw rfl) (bc (vb 0x160550850c209c1571ad1ee2314444815c364870774991a9dda1e vg3 rfl) (bc (vb 0x1504109c0db1161481ad16e2313463c340945a05210759d61705060e7519059d9a1e928 vcw rfl) (bc (vb 0x3104409604111c14b1ac1ed21415a4054822110865c35c72187087499139dda1ea25 vgl rfl) (bc (vb 0x2e0450880c20dc17119509621425729a4044474812110862495c328a29874b913a1e vft rfl) (bc (vb 0x2d07108b0da11b15d1821c522c0954014444d10925435865877499579d4a1ea28a26 vgU5 rfl) (bc (vb 0x508b0da01b1441811dd2310ac50654361560874991696da1e926 vgU5 rfl) vc)))))))))))
abbrev vgExt1015 : List Nat := [33554463,67109856,134249472,300941312,1082401,2164802,4329604,8659208,17318416]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol1015 : root 1015 := vay 1015 5 vgExt1015 (fun w : Nat => if w = 31 then 33554463 else if w = 992 then 67109856 else if w = 31744 then 134249472 else if w = 32505856 then 300941312 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vad (L:=[(1031528160,22650048,10),(638190228,34078848,7),(772462261,67671169,9),(705318932,34082816,7),(1036940160,155726208,9),(738772512,201884672,7),(866975770,285802506,8),(885391744,541065600,7),(604898204,604504456,8),(878903488,809566400,7)]) (by decide +kernel) (bc (vb 0x1b06b0af0d511914819014c21a24428514d14935738140f44b49d4c324654e54a4424136d16d275497199c9eca1ea26 vim rfl) (bc (vb 0x160550810f11041571ad1c222e24528a4434c61d21cb64768874991a95ba1ea26 vg3 rfl) (bc (vb 0x510820e51031441951c52272462872d73083663893ca31344b3314cc64d68e6cf75075aa1e vgU399 rfl) (bc (vb 0x160550810cf1041571ad1ee23130240d4434c64126476c874991a99ca1e vg3 rfl) (bc (vb 0x1c0710950d711615a19b1c720324b26e2dd3053413893ed42c4484844cc3923133065c260a31134d4ce7509549989d9a1e967a28a26 vix rfl) (bc (vb 0x150410870db1021560880ae23125c29430a34639a3d740f48329d12d34b3c440530e32775194d949a1ea13a26 vcw rfl) (bc (vb 0x1d04a0af0c910711b1dc0cc06e2880f14044834c151a5915d56135cb1141177459029d9a1e928 vew rfl) (bc (vb 0x3104a09c0ed11614b1ac1c420105b1554464831135855c25c75987087499579dda1e vgl rfl) (bc (vb 0x2e0570811071711151c22052482964434864c94d229325468a74b95ba1e vft rfl) (bc (vb 0x2d07108b0da11b15d1851c222c0954064434d15445811884c77499579d4a1ea28 vgU5 rfl) vc)))))))))))
abbrev vgExt1019 : List Nat := [33554463,67109856,135233536,300941312,1082401,2164802,4329604,8659208,17318416]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol1019 : root 1019 := vay 1019 5 vgExt1019 (fun w : Nat => if w = 31 then 33554463 else if w = 992 then 67109856 else if w = 1015808 then 135233536 else if w = 32505856 then 300941312 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vad (L:=[(971995136,21575680,9),(686241792,138491904,8),(820459520,272709632,8),(963336192,558438400,8),(961171456,692588544,7),(959006720,822675456,7),(971995136,961099776,9)]) (by decide +kernel) (bc (vb 0x170500960d511c15b1941ef23125a2912c430734138a05d28544848230b2d20863495c360c3935ed38e74f9989d9a1e vin rfl) (bc (vb 0x170500960d511c1711941ce20f26d29a2c43071c120d04c4054484822114920864895c329328a74b998a1ea27 veh rfl) (bc (vb 0x1705009c0d51161711941cf21b26d29a2c73043411cd04c4094464830511d21083455c22935ce29870a74b9dda1e veh rfl) (bc (vb 0x6d0820c312716b1851ee2062472a82ce30f2f13113cc31445531755a31b61d5446d661c750248299a1e28a vev rfl) (bc (vb 0x2d07108b0da11b15d1ac1d720f09130620320d4444c15121c56021d46c720874999c9d9a1ea28 vgU5 rfl) (bc (vb 0x2d07108b0da11b15d1ac1ce2170912c61cc3833854c254420f6012146c86c774999c9d9a1e9a8 vgU5 rfl) (bc (vb 0x290710900d11141551961d721a25b29c2c130234338435d38544648738848938a5cb60c3a85cd74f998759 vgU418 rfl) vc))))))))
abbrev vgExt1021 : List Nat := [33554463,67140608,135233536,300941312,1082401,2164802,4329604,8659208,17318416]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol1021 : root 1021 := vay 1021 5 vgExt1021 (fun w : Nat => if w = 31 then 33554463 else if w = 31744 then 67140608 else if w = 1015808 then 135233536 else if w = 32505856 then 300941312 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vad (L:=[(987136429,5276041,9),(705299092,34078848,7),(686227904,138478016,8),(820445632,272695744,8),(705200689,537427969,7),(844103845,575668353,7),(671777461,671645825,8),(942768224,806453312,7)]) (by decide +kernel) (bc (vb 0x5a0890c50d41441951cc08825729609d32c36d3ae3c344b48715c4824715c661248d6935cf3ce75091b9989d9a1ea28 vj5 rfl) (bc (vb 0x160550840b11011571ad1c622e24328a4454c24d24cb1d46476c874991a99ca1ea27 vg3 rfl) (bc (vb 0x1706d0960d511c1711841c720125429a4054484822510865c329374b998a1ea27 veh rfl) (bc (vb 0x1706d09c0d51161711c420125429a4094464832511d21082455c229329870a74b9dda1ea28 veh rfl) (bc (vb 0x50570ac0ed00218b1d323124318a3c41d04c16486c774991a99ca1e vgl rfl) (bc (vb 0x7108409a11b14319d1c622d2ac5025856151c774990b9d9a1ea28 vgU5 rfl) (bc (vb 0x405708702e1010b11c91d62432933c54482904c25126ca74b99ca1ea27 vft rfl) (bc (vb 0x2d07108b0da11b1431861dd2131ac3c24052104d15015446156c86c774999c9d9a1e9a8 vgU5 rfl) vc)))))))))
abbrev vgExt1022 : List Nat := [33555424,67140608,135233536,300941312,1082401,2164802,4329604,8659208,17318416]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol1022 : root 1022 := vay 1022 5 vgExt1022 (fun w : Nat => if w = 992 then 33555424 else if w = 31744 then 67140608 else if w = 1015808 then 135233536 else if w = 32505856 then 300941312 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vad (L:=[(989299183,5341643,10),(705463097,34111753,8),(952500236,138412040,7),(1004438461,291013001,10),(950337546,402718730,7),(859832980,557842560,7),(844103845,575668353,7),(835584028,826802184,8)]) (by decide +kernel) (bc (vb 0x1291451861c72082712952d631935a39b3c940a44b48c4e644d48e58f5d04684916d271375491c76599875d99e vgU440 rfl) (bc (vb 0x406e0af1031561861dc21325528c2b13ca2074c93c84d059465769d64b68274591a99ba1e9a5a27 vew rfl) (bc (vb 0x160550c611c0d71ad1ee2314414840520535c55c77087499989dda1e vg3 rfl) (bc (vb 0xe0550820c610a0cf1af1c320710b1162d731901b0dc42b4444884cc48d11d4c15c54896524f16535d175491a9989eea1e9a89a5 vjc rfl) (bc (vb 0x1504e0870d01021480ad16e2311060c341449640900549a59b5dc5845d77519989c1a1e vcw rfl) (bc (vb 0x3105d0860ed10310b1ac1c521b2421ca58460164821764774991a9d9a1e928a25 vgl rfl) (bc (vb 0x60710da11b00419d1c12195055822151c721774992c9eda1e vgU5 rfl) (bc (vb 0x2e0570c91061311951d60db25d29c4414874c44921d35c860529874b9d9a1ea28 vft rfl) vc)))))))))
abbrev vgExt1023 : List Nat := [33554463,67109856,134249472,269451264,569376768,1074824225,2149648450,4299296900,8598593800,17197187600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol1023 : root 1023 := vay 1023 11 vgExt1023 (fun w : Nat => if w = 31 then 33554463 else if w = 992 then 67109856 else if w = 31744 then 134249472 else if w = 1015808 then 269451264 else if w = 32505856 then 569376768 else if w = 1082401 then 1074824225 else if w = 2164802 then 2149648450 else if w = 4329604 then 4299296900 else if w = 8659208 then 8598593800 else if w = 17318416 then 17197187600 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vad (L:=[(49103779245,5256585,9),(2517304022,34144450,8),(2483670624,67734592,8),(55754476563,152669187,9),(2483487182,268501450,8),(8959328553,335577353,7),(34692005916,323485704,8),(1656061963,538017803,8),(51354501600,1079083456,9),(38129729888,1611759936,8),(40858813142,2202009794,8),(11923358059,2215641419,8),(3945810963,2299530243,8),(8060403936,3226468544,7),(11318329354,2684354570,6),(5928288277,4317544449,8),(13992198573,5368709513,7),(23914545152,6464012288,7),(15114633664,8594194880,8),(43231084544,8862564352,6),(43497357312,9126871040,6),(46182793216,10738565120,7),(7549747431,5368709315,7),(19596430944,17180494912,8),(23712498368,19348324544,7),(21576155796,21508915328,7),(55835263669,21475393665,8),(51827507200,34377105408,6),(64453870464,34380710272,7),(13187809308,4597481480,7),(60428255232,43239604224,7),(55901705888,51606721664,7),(51875709489,51607273473,7),(53754200691,51606716483,7),(52646925333,51573167105,7),(35002515621,34364981377,7),(52161413681,51624542209,7),(43530911754,43486609418,7),(68585227263,68574347723,11)]) (by decide +kernel) (bc (vb 0x650820c31291441991c52062672872dc30834939b3e642b46d4ae4f150a58b5cc59564d38e5cf7507918128538d45da757758a5fae1ae2ba4 vgU476 rfl) (bc (vb 0x170410820d51031661841c52142462a52e832c40744841264a68b70c7cd69aaa0 vjp rfl) (bc (vb 0x130540ac0cd10e1891d11972432842c72a812f3813c53902cf68c70b7ca95baa0 vg2 rfl) (bc (vb 0xa70e510316b1af1f12172592842c531a35d3863c740846c4a94c950a54b4e850c6ce6cf7507917d28938d451c8d589ea5f8e08eab63b64 vgU482 rfl) (bc (vb 0x1304708110e15104820526c2952ef2281494434464d629268b70c7ca95b95daa0aa6 vg2 rfl) (bc (vb 0x6e0a50c21131431961e62042683c53c619064768870984a85db22 vf8 rfl) (bc (vb 0x160550810c210315719b1dc21d2652a82f14444854c64c75c860964a60b8ccba4 vjq rfl) (bc (vb 0x80450ac0c20ce15119600d21726829c2ef0130d43c714415a5093c65195c33cb3d874c78a9107aaa1e vg2 rfl) (bc (vb 0x150560990da12e1411821c320427129b2dc3263683a93c54064474884ec40944a58b5cc4ad42b58d70e74f7907d18128538d4a5f8e1ba4 vgU505 rfl) (bc (vb 0x1d05909a0db11c14714816c2542962ed3313c44054862515012825c32955d05d32582a574a78b7cc8cd7a979ea5faa0ba4 vjr rfl) (bc (vb 0x1d0410820db10316c1841c521a2462a52ed33154758860960a5575597cb80c8cd7d6aa0aa1ba4 vjr rfl) (bc (vb 0x70440ac04111c14804515120225d2a72e932535a1595095465c355534d68e55826b78c7cb84a69695b7ed7aa860 vjs rfl) (bc (vb 0xac0eb1031511991da21d2652842c532736938650754850954a6cb74c78d7ce79c7dea5fa60 vjs rfl) (bc (vb 0x2806e0a50db1131431851c12162591a650420658225525774a7887c98077ec82a7aba1e81f820 vf8 rfl) (bc (vb 0x1c04109a0c21251691ac1ee5435c45457467c7848aa0b22 vgU514 rfl) (bc (vb 0x20140cd10115118e1d32172682ac2ef0db19d3c51554461d01c444860745974a78b80c769a5fa61 vg2 rfl) (bc (vb 0x406e0860021131961c52012661e81a564a78880984785a86a7ac85f861b22 vf8 rfl) (bc (vb 0x1d06e0a50d711315619a1e622825440444611b24251250340560119560a7c88098878ac7eb8198a1 vf8 rfl) (bc (vb 0x170650960d511c1661841c720125429a2e832c4054484822510865c329368d2587cb80c84a7ed85b82b820861 vjp rfl) (bc (vb 0x1505609b0dc12816e1b14414825835c47058468c7b22ba4 vjt rfl) (bc (vb 0x1505609b0dc12816e1b14034814d149a0445c27468458c786da1eba4 vjt rfl) (bc (vb 0x130540960d911a15c1ab1ec22e2713c14023c35043c55c67877c88498caa5fa60b22ba4 vgU523 rfl) (bc (vb 0x408602e1131811c52162661e822564a7887c780981a82a7ac81faa0 vf8 rfl) (bc (vb 0x130540ac0cd10e1411821d12172432842c52a82ef3863c739038970a7cb88c7ddaa0b63 vg2 rfl) (bc (vb 0x1b06e0a50e81131561841c221a2462a611d24358160520b58a7c88078895ac89782b8208a1 vf8 rfl) (bc (vb 0x160550810ed1041571a51c22282452ae4434c61d21cb64968a80788881a95b826ae1 vju rfl) (bc (vb 0x70550810dd10414809714221c2452a52f13c94434904c64d256869649b25380a88b8cc8ac82e8a1ba4 vjq rfl) (bc (vb 0x1405709a0dd12816f1b14014025436046058868c7b63b64 vgU531 rfl) (bc (vb 0x2f07108b0db11c15d1ad1c120224326e5845c56068078488898caae1ae28e3ae4 vjv rfl) (bc (vb 0x160550810c21031571a51e822d26e4444854c664770880984aae1ae2 vju rfl) (bc (vb 0x1b0590a60cb11515d19c1e922f2710d64424844c61125815c35941985898478888ca86d9d78ae9e4 vfv rfl) (bc (vb 0xd0590a60cb11114219d1c62292442412453832711cf6891af8088878ca81b82cb63b64 vfv rfl) (bc (vb 0x590a60cb10214319d1e922f2442713c54904c65946876888898ca59b9d7b63b64 vfv rfl) (bc (vb 0x450a60cb0431421861dd22f2442716891e97c88878ca89b7ebb63b64 vfv rfl) (bc (vb 0x60590820cb10401d1911e922f2713013831a638d6497888878ca91a8ae7aa924 vfv rfl) (bc (vb 0x20310850db09c14319d1c622e26f2ad50158461564858964b1997478ca91a957a1e929965 vjv rfl) (bc (vb 0x590a60cb10214319d1e922f2442715055066876957488898cab63b64 vfv rfl) (bc (vb 0x140450a60c60560dd19a1e922f27129c4014824835c41882987478498ca913b22b24 vfv rfl) (bc (vb 0x2ae2ef3253663a83cb40c44d48e4cf5105515925d36146556966e97177587997da81b85c89d8de8ab8ec7ad871a5f8a08e1a62 vgU567 rfl) vc))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgAll : vcx vd 12 := finish (bc sol495 (bc sol503 (bc sol507 (bc sol509 (bc sol510 (bc sol511 (bc sol751 (bc sol759 (bc sol763 (bc sol765 (bc sol766 (bc sol767 (bc sol879 (bc sol887 (bc sol891 (bc sol893 (bc sol894 (bc sol895 (bc sol943 (bc sol951 (bc sol955 (bc sol957 (bc sol958 (bc sol959 (bc sol975 (bc sol983 (bc sol987 (bc sol989 (bc sol990 (bc sol991 (bc sol1007 (bc sol1015 (bc sol1019 (bc sol1021 (bc sol1022 (bc sol1023 vc))))))))))))))))))))))))))))))))))))
def vg4 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[0,3]⟩,⟨.or,[1,8]⟩,⟨.or,[3,5]⟩,⟨.or,[4,7]⟩,⟨.or,[6,8]⟩,⟨.or,[10,14]⟩,⟨.and,[11,12]⟩,⟨.or,[12,13]⟩,⟨.and,[13,15]⟩,⟨.or,[14,17]⟩,⟨.or,[16,18]⟩,⟨.not,[20]⟩,⟨.and,[19,21]⟩],22⟩
end PEqualNP.Outside.V_meta_123973__k13_aux
theorem PEqualNP.Outside.V_meta_123973__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658507 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658507 (5 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_123973__k13_aux.vg4, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_123973__k13_aux.vg4], by decide,  by decide, by decide +kernel⟩, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_123973__k13_aux.lower PEqualNP.Outside.V_meta_123973__k13_aux.vgAll C hf rb hr
