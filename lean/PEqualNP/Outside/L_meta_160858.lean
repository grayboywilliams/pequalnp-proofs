import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160858_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [12, 8]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160858_aux

theorem PEqualNP.Outside.L_meta_160858 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382302507136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_160858_aux.C0, PEqualNP.Outside.L_meta_160858_aux.fan, by decide, by decide +kernel⟩
