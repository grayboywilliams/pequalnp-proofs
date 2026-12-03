import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132569_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132569_aux

theorem PEqualNP.Outside.L_meta_132569 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15929754270278351667 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132569_aux.witness (by decide +kernel)

