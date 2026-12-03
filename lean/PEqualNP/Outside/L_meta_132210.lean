import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132210_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132210_aux

theorem PEqualNP.Outside.L_meta_132210 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10344637296027863280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132210_aux.witness (by decide +kernel)

