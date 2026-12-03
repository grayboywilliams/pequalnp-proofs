import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135061_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135061_aux

theorem PEqualNP.Outside.L_meta_135061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18206307930335062783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135061_aux.witness (by decide +kernel)
