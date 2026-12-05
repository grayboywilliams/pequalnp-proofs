import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164418_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 1]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164418_aux

theorem PEqualNP.Outside.L_meta_164418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919131463222086656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_164418_aux.C0, PEqualNP.Outside.L_meta_164418_aux.fan, by decide, by decide +kernel⟩
