import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131155_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131155_aux

theorem PEqualNP.Outside.L_meta_131155 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3977582269610394624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131155_aux.witness (by decide +kernel)
