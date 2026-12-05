import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164287_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164287_aux

theorem PEqualNP.Outside.L_meta_164287 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977907708275200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164287_aux.C0, PEqualNP.Outside.L_meta_164287_aux.fan, by decide, by decide +kernel⟩
