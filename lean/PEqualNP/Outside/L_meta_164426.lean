import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164426_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164426_aux

theorem PEqualNP.Outside.L_meta_164426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686483429720064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164426_aux.C0, PEqualNP.Outside.L_meta_164426_aux.fan, by decide, by decide +kernel⟩
