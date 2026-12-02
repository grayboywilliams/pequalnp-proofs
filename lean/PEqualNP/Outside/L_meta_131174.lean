import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131174_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [7, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131174_aux

theorem PEqualNP.Outside.L_meta_131174 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14710726725665752068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131174_aux.witness (by decide +kernel)
