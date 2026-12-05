import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164455_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164455_aux

theorem PEqualNP.Outside.L_meta_164455 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4294309365 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164455_aux.C0, PEqualNP.Outside.L_meta_164455_aux.fan, by decide, by decide +kernel⟩
