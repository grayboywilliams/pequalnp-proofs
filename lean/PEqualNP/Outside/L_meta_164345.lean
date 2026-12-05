import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164345_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164345_aux

theorem PEqualNP.Outside.L_meta_164345 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361657766845939648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164345_aux.C0, PEqualNP.Outside.L_meta_164345_aux.fan, by decide, by decide +kernel⟩
