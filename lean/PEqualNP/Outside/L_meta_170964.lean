import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170964_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170964_aux

theorem PEqualNP.Outside.L_meta_170964 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170083264462848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_170964_aux.C0, PEqualNP.Outside.L_meta_170964_aux.fan, by decide, by decide +kernel⟩
