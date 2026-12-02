import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131172_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131172_aux

theorem PEqualNP.Outside.L_meta_131172 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835307278528081824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131172_aux.witness (by decide +kernel)
