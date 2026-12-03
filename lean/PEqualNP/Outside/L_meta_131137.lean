import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131137_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131137_aux

theorem PEqualNP.Outside.L_meta_131137 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18438265606924992529 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131137_aux.witness (by decide +kernel)

