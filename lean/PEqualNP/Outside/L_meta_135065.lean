import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135065_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135065_aux

theorem PEqualNP.Outside.L_meta_135065 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12924485752399372368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135065_aux.witness (by decide +kernel)
