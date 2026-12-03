import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131165_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131165_aux

theorem PEqualNP.Outside.L_meta_131165 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838170558708269055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131165_aux.witness (by decide +kernel)

