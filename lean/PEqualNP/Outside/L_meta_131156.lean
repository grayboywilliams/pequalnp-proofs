import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131156_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131156_aux

theorem PEqualNP.Outside.L_meta_131156 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4666006236272060608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131156_aux.witness (by decide +kernel)
