import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167142_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167142_aux

theorem PEqualNP.Outside.L_meta_167142 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (38113539828394 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_167142_aux.C0, PEqualNP.Outside.L_meta_167142_aux.fan, by decide, by decide +kernel⟩
