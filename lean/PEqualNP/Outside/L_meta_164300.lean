import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164300_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164300_aux

theorem PEqualNP.Outside.L_meta_164300 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3688785856198423345 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_164300_aux.C0, PEqualNP.Outside.L_meta_164300_aux.fan, by decide, by decide +kernel⟩
