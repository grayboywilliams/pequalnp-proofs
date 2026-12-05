import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171139_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171139_aux

theorem PEqualNP.Outside.L_meta_171139 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442240403931048618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171139_aux.C0, PEqualNP.Outside.L_meta_171139_aux.fan, by decide, by decide +kernel⟩

