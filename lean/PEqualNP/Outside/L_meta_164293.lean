import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164293_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164293_aux

theorem PEqualNP.Outside.L_meta_164293 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779573140492 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164293_aux.C0, PEqualNP.Outside.L_meta_164293_aux.fan, by decide, by decide +kernel⟩
