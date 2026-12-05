import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157014_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157014_aux

theorem PEqualNP.Outside.L_meta_157014 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (220394906882867200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157014_aux.C0, PEqualNP.Outside.L_meta_157014_aux.fan, by decide, by decide +kernel⟩
