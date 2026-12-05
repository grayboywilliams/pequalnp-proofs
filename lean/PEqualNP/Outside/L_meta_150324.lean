import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150324_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150324_aux

theorem PEqualNP.Outside.L_meta_150324 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1095230030028 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_150324_aux.C0, PEqualNP.Outside.L_meta_150324_aux.fan, by decide, by decide +kernel⟩
