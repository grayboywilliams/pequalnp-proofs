import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131059_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131059_aux

theorem PEqualNP.Outside.L_meta_131059 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18026266822420004863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131059_aux.witness (by decide +kernel)
