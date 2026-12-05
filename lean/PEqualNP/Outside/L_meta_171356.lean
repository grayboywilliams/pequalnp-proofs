import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171356_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171356_aux

theorem PEqualNP.Outside.L_meta_171356 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149894301426157568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_171356_aux.C0, PEqualNP.Outside.L_meta_171356_aux.fan, by decide, by decide +kernel⟩
