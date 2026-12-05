import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164299_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164299_aux

theorem PEqualNP.Outside.L_meta_164299 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14106386687152095231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164299_aux.C0, PEqualNP.Outside.L_meta_164299_aux.fan, by decide, by decide +kernel⟩
