import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135060_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.and, [9, 16]⟩,
    ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135060_aux

theorem PEqualNP.Outside.L_meta_135060 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16493570297973440524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135060_aux.witness (by decide +kernel)
