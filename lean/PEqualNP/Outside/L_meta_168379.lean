import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168379_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 7]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168379_aux

theorem PEqualNP.Outside.L_meta_168379 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419987045930762240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_168379_aux.C0, PEqualNP.Outside.L_meta_168379_aux.fan, by decide, by decide +kernel⟩
