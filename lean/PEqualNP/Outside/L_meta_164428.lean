import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164428_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 7]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164428_aux

theorem PEqualNP.Outside.L_meta_164428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9862039126379659349 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164428_aux.C0, PEqualNP.Outside.L_meta_164428_aux.fan, by decide, by decide +kernel⟩
