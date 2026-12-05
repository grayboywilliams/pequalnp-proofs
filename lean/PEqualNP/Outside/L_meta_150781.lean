import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150781_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150781_aux

theorem PEqualNP.Outside.L_meta_150781 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072277895918 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_150781_aux.C0, PEqualNP.Outside.L_meta_150781_aux.fan, by decide, by decide +kernel⟩
