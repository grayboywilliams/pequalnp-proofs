import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171346_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [12, 4]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171346_aux

theorem PEqualNP.Outside.L_meta_171346 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743708637313962 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_171346_aux.C0, PEqualNP.Outside.L_meta_171346_aux.fan, by decide, by decide +kernel⟩
