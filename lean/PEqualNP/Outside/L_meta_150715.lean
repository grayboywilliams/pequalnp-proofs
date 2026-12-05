import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150715_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150715_aux

theorem PEqualNP.Outside.L_meta_150715 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14834106574642697557 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_150715_aux.C0, PEqualNP.Outside.L_meta_150715_aux.fan, by decide, by decide +kernel⟩
