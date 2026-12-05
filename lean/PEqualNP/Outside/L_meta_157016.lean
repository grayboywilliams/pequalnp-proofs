import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157016_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [12, 10]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157016_aux

theorem PEqualNP.Outside.L_meta_157016 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987215725207486464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157016_aux.C0, PEqualNP.Outside.L_meta_157016_aux.fan, by decide, by decide +kernel⟩
