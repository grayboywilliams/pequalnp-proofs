import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164292_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164292_aux

theorem PEqualNP.Outside.L_meta_164292 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909590168764870314 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164292_aux.C0, PEqualNP.Outside.L_meta_164292_aux.fan, by decide, by decide +kernel⟩
