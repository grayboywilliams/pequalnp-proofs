import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131114_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131114_aux

theorem PEqualNP.Outside.L_meta_131114 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14609758966306095359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131114_aux.witness (by decide +kernel)
