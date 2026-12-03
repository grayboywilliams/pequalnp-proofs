import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135058_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135058_aux

theorem PEqualNP.Outside.L_meta_135058 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8640981525006959808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135058_aux.witness (by decide +kernel)
