import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164286_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164286_aux

theorem PEqualNP.Outside.L_meta_164286 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948615536986086740 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164286_aux.C0, PEqualNP.Outside.L_meta_164286_aux.fan, by decide, by decide +kernel⟩
