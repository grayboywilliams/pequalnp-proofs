import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158776_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158776_aux

theorem PEqualNP.Outside.L_meta_158776 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (224300372099072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158776_aux.C0, PEqualNP.Outside.L_meta_158776_aux.fan, by decide, by decide +kernel⟩
