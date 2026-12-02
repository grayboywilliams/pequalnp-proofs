import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131055_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [11, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131055_aux

theorem PEqualNP.Outside.L_meta_131055 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835214366965525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131055_aux.witness (by decide +kernel)
