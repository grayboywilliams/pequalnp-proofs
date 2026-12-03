import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132541_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132541_aux

theorem PEqualNP.Outside.L_meta_132541 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18393521401614222018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132541_aux.witness (by decide +kernel)

