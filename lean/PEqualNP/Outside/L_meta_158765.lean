import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158765_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [4]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158765_aux

theorem PEqualNP.Outside.L_meta_158765 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659393374645596979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158765_aux.C0, PEqualNP.Outside.L_meta_158765_aux.fan, by decide, by decide +kernel⟩
