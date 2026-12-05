import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157006_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157006_aux

theorem PEqualNP.Outside.L_meta_157006 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481138383530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157006_aux.C0, PEqualNP.Outside.L_meta_157006_aux.fan, by decide, by decide +kernel⟩

