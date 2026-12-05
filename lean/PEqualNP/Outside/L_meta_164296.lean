import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164296_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164296_aux

theorem PEqualNP.Outside.L_meta_164296 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (865817028563566592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164296_aux.C0, PEqualNP.Outside.L_meta_164296_aux.fan, by decide, by decide +kernel⟩
