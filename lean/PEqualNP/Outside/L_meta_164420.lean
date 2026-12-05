import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164420_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164420_aux

theorem PEqualNP.Outside.L_meta_164420 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868068829236756480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164420_aux.C0, PEqualNP.Outside.L_meta_164420_aux.fan, by decide, by decide +kernel⟩
