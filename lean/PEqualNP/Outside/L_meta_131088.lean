import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131088_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131088_aux

theorem PEqualNP.Outside.L_meta_131088 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4034986598159936234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131088_aux.witness (by decide +kernel)
