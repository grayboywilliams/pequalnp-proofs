import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158756_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158756_aux

theorem PEqualNP.Outside.L_meta_158756 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899584354709744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_158756_aux.C0, PEqualNP.Outside.L_meta_158756_aux.fan, by decide, by decide +kernel⟩
