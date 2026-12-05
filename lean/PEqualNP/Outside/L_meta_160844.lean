import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160844_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [3]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [12, 6]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160844_aux

theorem PEqualNP.Outside.L_meta_160844 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086450236594585600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_160844_aux.C0, PEqualNP.Outside.L_meta_160844_aux.fan, by decide, by decide +kernel⟩
