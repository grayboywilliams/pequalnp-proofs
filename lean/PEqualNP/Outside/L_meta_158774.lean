import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158774_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [3, 10]⟩, ⟨.not, [6]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158774_aux

theorem PEqualNP.Outside.L_meta_158774 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574984532514572032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158774_aux.C0, PEqualNP.Outside.L_meta_158774_aux.fan, by decide, by decide +kernel⟩
