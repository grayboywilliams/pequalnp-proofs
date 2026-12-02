import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131125_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131125_aux

theorem PEqualNP.Outside.L_meta_131125 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17525700800004082693 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131125_aux.witness (by decide +kernel)
