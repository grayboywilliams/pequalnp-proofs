import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131061_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131061_aux

theorem PEqualNP.Outside.L_meta_131061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082217421759132671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131061_aux.witness (by decide +kernel)
