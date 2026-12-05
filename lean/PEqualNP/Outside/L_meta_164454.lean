import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164454_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 6]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164454_aux

theorem PEqualNP.Outside.L_meta_164454 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085086086759972876 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164454_aux.C0, PEqualNP.Outside.L_meta_164454_aux.fan, by decide, by decide +kernel⟩
