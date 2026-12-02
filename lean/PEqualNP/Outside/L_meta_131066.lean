import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131066_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131066_aux

theorem PEqualNP.Outside.L_meta_131066 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432295086463102863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131066_aux.witness (by decide +kernel)
