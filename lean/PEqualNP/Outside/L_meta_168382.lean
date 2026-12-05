import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168382_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168382_aux

theorem PEqualNP.Outside.L_meta_168382 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170082422213836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_168382_aux.C0, PEqualNP.Outside.L_meta_168382_aux.fan, by decide, by decide +kernel⟩
