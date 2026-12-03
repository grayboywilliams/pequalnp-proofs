import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133080_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133080_aux

theorem PEqualNP.Outside.L_meta_133080 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18141007058600775104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133080_aux.witness (by decide +kernel)

