import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160845_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160845_aux

theorem PEqualNP.Outside.L_meta_160845 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073456907248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160845_aux.C0, PEqualNP.Outside.L_meta_160845_aux.fan, by decide, by decide +kernel⟩
