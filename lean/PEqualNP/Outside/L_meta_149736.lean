import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149736_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149736_aux

theorem PEqualNP.Outside.L_meta_149736 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446476673340656844 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_149736_aux.C0, PEqualNP.Outside.L_meta_149736_aux.fan, by decide, by decide +kernel⟩
