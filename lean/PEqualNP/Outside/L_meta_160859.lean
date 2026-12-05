import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160859_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 6]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160859_aux

theorem PEqualNP.Outside.L_meta_160859 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17293822573213122560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160859_aux.C0, PEqualNP.Outside.L_meta_160859_aux.fan, by decide, by decide +kernel⟩
