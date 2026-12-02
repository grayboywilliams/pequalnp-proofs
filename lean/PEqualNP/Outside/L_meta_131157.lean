import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131157_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131157_aux

theorem PEqualNP.Outside.L_meta_131157 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5620578098919516672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131157_aux.witness (by decide +kernel)
