import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149737_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149737_aux

theorem PEqualNP.Outside.L_meta_149737 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57646075028226240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149737_aux.C0, PEqualNP.Outside.L_meta_149737_aux.fan, by decide, by decide +kernel⟩
