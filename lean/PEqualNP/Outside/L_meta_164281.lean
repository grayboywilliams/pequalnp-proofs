import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164281_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164281_aux

theorem PEqualNP.Outside.L_meta_164281 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355442856624144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164281_aux.C0, PEqualNP.Outside.L_meta_164281_aux.fan, by decide, by decide +kernel⟩
