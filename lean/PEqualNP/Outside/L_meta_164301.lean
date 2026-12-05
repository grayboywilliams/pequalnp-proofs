import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164301_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164301_aux

theorem PEqualNP.Outside.L_meta_164301 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16357041960420109055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164301_aux.C0, PEqualNP.Outside.L_meta_164301_aux.fan, by decide, by decide +kernel⟩
