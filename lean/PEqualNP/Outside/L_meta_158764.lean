import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158764_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158764_aux

theorem PEqualNP.Outside.L_meta_158764 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361939509171847167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158764_aux.C0, PEqualNP.Outside.L_meta_158764_aux.fan, by decide, by decide +kernel⟩
