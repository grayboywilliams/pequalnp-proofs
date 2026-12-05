import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171307_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171307_aux

theorem PEqualNP.Outside.L_meta_171307 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (24488696635981824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171307_aux.C0, PEqualNP.Outside.L_meta_171307_aux.fan, by decide, by decide +kernel⟩
