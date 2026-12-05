import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171313_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171313_aux

theorem PEqualNP.Outside.L_meta_171313 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (790956756278356650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171313_aux.C0, PEqualNP.Outside.L_meta_171313_aux.fan, by decide, by decide +kernel⟩
