import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171317_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171317_aux

theorem PEqualNP.Outside.L_meta_171317 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641412418924784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171317_aux.C0, PEqualNP.Outside.L_meta_171317_aux.fan, by decide, by decide +kernel⟩
