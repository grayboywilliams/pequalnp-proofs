import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132221_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132221_aux

theorem PEqualNP.Outside.L_meta_132221 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445746801446005248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132221_aux.witness (by decide +kernel)

