import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132207_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132207_aux

theorem PEqualNP.Outside.L_meta_132207 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4933672496776323072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132207_aux.witness (by decide +kernel)

