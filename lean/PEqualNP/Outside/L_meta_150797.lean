import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150797_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150797_aux

theorem PEqualNP.Outside.L_meta_150797 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750700551471359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_150797_aux.C0, PEqualNP.Outside.L_meta_150797_aux.fan, by decide, by decide +kernel⟩
