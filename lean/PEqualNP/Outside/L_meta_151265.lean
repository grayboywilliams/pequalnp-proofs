import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151265_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151265_aux

theorem PEqualNP.Outside.L_meta_151265 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462598766526464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_151265_aux.C0, PEqualNP.Outside.L_meta_151265_aux.fan, by decide, by decide +kernel⟩
