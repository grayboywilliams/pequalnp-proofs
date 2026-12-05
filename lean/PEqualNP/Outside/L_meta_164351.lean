import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164351_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164351_aux

theorem PEqualNP.Outside.L_meta_164351 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069430313184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164351_aux.C0, PEqualNP.Outside.L_meta_164351_aux.fan, by decide, by decide +kernel⟩
