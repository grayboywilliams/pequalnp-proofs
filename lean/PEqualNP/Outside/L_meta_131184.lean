import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131184_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131184_aux

theorem PEqualNP.Outside.L_meta_131184 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16735623471882887372 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131184_aux.witness (by decide +kernel)
