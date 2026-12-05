import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164309_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.not, [2]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164309_aux

theorem PEqualNP.Outside.L_meta_164309 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (222101348862464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164309_aux.C0, PEqualNP.Outside.L_meta_164309_aux.fan, by decide, by decide +kernel⟩
