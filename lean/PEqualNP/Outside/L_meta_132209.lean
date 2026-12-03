import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132209_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132209_aux

theorem PEqualNP.Outside.L_meta_132209 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294089725803787002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132209_aux.witness (by decide +kernel)

