import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131105_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131105_aux

theorem PEqualNP.Outside.L_meta_131105 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641735390825557 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131105_aux.witness (by decide +kernel)
