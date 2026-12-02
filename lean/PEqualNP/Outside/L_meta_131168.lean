import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131168_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131168_aux

theorem PEqualNP.Outside.L_meta_131168 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295033360196379191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131168_aux.witness (by decide +kernel)
