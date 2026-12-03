import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135070_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135070_aux

theorem PEqualNP.Outside.L_meta_135070 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14939509036366154820 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135070_aux.witness (by decide +kernel)
