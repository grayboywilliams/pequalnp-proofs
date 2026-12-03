import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135059_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [3, 14]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [10, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135059_aux

theorem PEqualNP.Outside.L_meta_135059 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1513444224822596992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135059_aux.witness (by decide +kernel)
