import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171368_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171368_aux

theorem PEqualNP.Outside.L_meta_171368 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868152391261506560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_171368_aux.C0, PEqualNP.Outside.L_meta_171368_aux.fan, by decide, by decide +kernel⟩
