import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151747_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151747_aux

theorem PEqualNP.Outside.L_meta_151747 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978483978103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_151747_aux.C0, PEqualNP.Outside.L_meta_151747_aux.fan, by decide, by decide +kernel⟩

