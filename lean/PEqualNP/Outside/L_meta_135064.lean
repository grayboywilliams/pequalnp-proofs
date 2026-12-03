import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135064_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135064_aux

theorem PEqualNP.Outside.L_meta_135064 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72044347502820090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135064_aux.witness (by decide +kernel)
