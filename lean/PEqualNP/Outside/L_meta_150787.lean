import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150787_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150787_aux

theorem PEqualNP.Outside.L_meta_150787 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362220988443394048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_150787_aux.C0, PEqualNP.Outside.L_meta_150787_aux.fan, by decide, by decide +kernel⟩
