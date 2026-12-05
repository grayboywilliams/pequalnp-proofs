import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171342_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [4, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171342_aux

theorem PEqualNP.Outside.L_meta_171342 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16140725142635380735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171342_aux.C0, PEqualNP.Outside.L_meta_171342_aux.fan, by decide, by decide +kernel⟩
