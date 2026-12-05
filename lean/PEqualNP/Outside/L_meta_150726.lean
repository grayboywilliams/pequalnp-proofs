import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150726_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [11, 7]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150726_aux

theorem PEqualNP.Outside.L_meta_150726 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635843976396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_150726_aux.C0, PEqualNP.Outside.L_meta_150726_aux.fan, by decide, by decide +kernel⟩
