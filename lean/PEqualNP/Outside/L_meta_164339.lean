import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164339_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164339_aux

theorem PEqualNP.Outside.L_meta_164339 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9572494260305920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164339_aux.C0, PEqualNP.Outside.L_meta_164339_aux.fan, by decide, by decide +kernel⟩
