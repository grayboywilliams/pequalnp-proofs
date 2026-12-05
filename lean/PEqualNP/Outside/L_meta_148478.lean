import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148478_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148478_aux

theorem PEqualNP.Outside.L_meta_148478 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403899422976168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148478_aux.C0, PEqualNP.Outside.L_meta_148478_aux.fan, by decide, by decide +kernel⟩
