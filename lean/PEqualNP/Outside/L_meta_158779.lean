import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158779_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 6]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158779_aux

theorem PEqualNP.Outside.L_meta_158779 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908837181238018048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158779_aux.C0, PEqualNP.Outside.L_meta_158779_aux.fan, by decide, by decide +kernel⟩
