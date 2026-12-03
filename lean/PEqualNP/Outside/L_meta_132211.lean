import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132211_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [8, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132211_aux

theorem PEqualNP.Outside.L_meta_132211 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11579880213865037040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132211_aux.witness (by decide +kernel)
