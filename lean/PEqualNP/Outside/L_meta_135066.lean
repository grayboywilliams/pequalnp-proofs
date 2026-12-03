import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135066_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [9, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135066_aux

theorem PEqualNP.Outside.L_meta_135066 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (614768321942322380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135066_aux.witness (by decide +kernel)
