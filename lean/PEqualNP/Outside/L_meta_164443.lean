import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164443_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [11, 1]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164443_aux

theorem PEqualNP.Outside.L_meta_164443 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757382013288497348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164443_aux.C0, PEqualNP.Outside.L_meta_164443_aux.fan, by decide, by decide +kernel⟩
