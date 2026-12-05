import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164432_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.not, [1]⟩, ⟨.not, [4]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164432_aux

theorem PEqualNP.Outside.L_meta_164432 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675217671399459840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164432_aux.C0, PEqualNP.Outside.L_meta_164432_aux.fan, by decide, by decide +kernel⟩
