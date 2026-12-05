import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149748_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.not, [0]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149748_aux

theorem PEqualNP.Outside.L_meta_149748 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4923916899467984981 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149748_aux.C0, PEqualNP.Outside.L_meta_149748_aux.fan, by decide, by decide +kernel⟩
