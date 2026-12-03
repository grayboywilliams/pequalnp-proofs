import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135214_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135214_aux

theorem PEqualNP.Outside.L_meta_135214 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12611766938998486838 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135214_aux.witness (by decide +kernel)
