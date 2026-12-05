import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171320_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171320_aux

theorem PEqualNP.Outside.L_meta_171320 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12259537197809704992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_171320_aux.C0, PEqualNP.Outside.L_meta_171320_aux.fan, by decide, by decide +kernel⟩
