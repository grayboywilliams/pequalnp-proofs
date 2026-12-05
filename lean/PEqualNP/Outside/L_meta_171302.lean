import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171302_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171302_aux

theorem PEqualNP.Outside.L_meta_171302 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658034195048960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_171302_aux.C0, PEqualNP.Outside.L_meta_171302_aux.fan, by decide, by decide +kernel⟩
