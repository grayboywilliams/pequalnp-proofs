import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131128_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131128_aux

theorem PEqualNP.Outside.L_meta_131128 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17835243549981081600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131128_aux.witness (by decide +kernel)
