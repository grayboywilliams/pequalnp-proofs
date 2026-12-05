import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164441_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [12, 10]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164441_aux

theorem PEqualNP.Outside.L_meta_164441 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197839601742446591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_164441_aux.C0, PEqualNP.Outside.L_meta_164441_aux.fan, by decide, by decide +kernel⟩
