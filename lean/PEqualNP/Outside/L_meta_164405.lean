import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164405_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [0]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164405_aux

theorem PEqualNP.Outside.L_meta_164405 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398743063931746133 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164405_aux.C0, PEqualNP.Outside.L_meta_164405_aux.fan, by decide, by decide +kernel⟩
