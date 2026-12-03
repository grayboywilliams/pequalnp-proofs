import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131041_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131041_aux

theorem PEqualNP.Outside.L_meta_131041 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6142932985684437504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131041_aux.witness (by decide +kernel)

