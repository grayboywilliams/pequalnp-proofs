import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164338_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164338_aux

theorem PEqualNP.Outside.L_meta_164338 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635880951600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_164338_aux.C0, PEqualNP.Outside.L_meta_164338_aux.fan, by decide, by decide +kernel⟩
