import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171322_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [12, 9]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171322_aux

theorem PEqualNP.Outside.L_meta_171322 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2449995581540545280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_171322_aux.C0, PEqualNP.Outside.L_meta_171322_aux.fan, by decide, by decide +kernel⟩
