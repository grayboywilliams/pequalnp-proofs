import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135304_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135304_aux

theorem PEqualNP.Outside.L_meta_135304 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419899453792170485 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135304_aux.witness (by decide +kernel)
