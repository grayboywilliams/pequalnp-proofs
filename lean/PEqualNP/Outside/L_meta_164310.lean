import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164310_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164310_aux

theorem PEqualNP.Outside.L_meta_164310 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974433438387404799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164310_aux.C0, PEqualNP.Outside.L_meta_164310_aux.fan, by decide, by decide +kernel⟩
