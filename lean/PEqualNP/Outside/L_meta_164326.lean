import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164326_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164326_aux

theorem PEqualNP.Outside.L_meta_164326 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462534022000352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_164326_aux.C0, PEqualNP.Outside.L_meta_164326_aux.fan, by decide, by decide +kernel⟩
