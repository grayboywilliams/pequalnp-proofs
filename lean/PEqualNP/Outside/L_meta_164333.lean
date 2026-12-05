import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164333_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164333_aux

theorem PEqualNP.Outside.L_meta_164333 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378919646683179690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164333_aux.C0, PEqualNP.Outside.L_meta_164333_aux.fan, by decide, by decide +kernel⟩
