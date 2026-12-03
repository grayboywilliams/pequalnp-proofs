import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132212_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132212_aux

theorem PEqualNP.Outside.L_meta_132212 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12658509197017221674 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132212_aux.witness (by decide +kernel)

