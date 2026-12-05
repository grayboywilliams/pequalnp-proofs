import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147767_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147767_aux

theorem PEqualNP.Outside.L_meta_147767 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603010899968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_147767_aux.C0, PEqualNP.Outside.L_meta_147767_aux.fan, by decide, by decide +kernel⟩
