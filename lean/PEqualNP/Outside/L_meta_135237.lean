import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135237_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135237_aux

theorem PEqualNP.Outside.L_meta_135237 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (537903576792572450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135237_aux.witness (by decide +kernel)
