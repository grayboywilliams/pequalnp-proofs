import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164429_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164429_aux

theorem PEqualNP.Outside.L_meta_164429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446686900536558592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164429_aux.C0, PEqualNP.Outside.L_meta_164429_aux.fan, by decide, by decide +kernel⟩
