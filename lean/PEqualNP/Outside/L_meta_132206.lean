import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132206_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132206_aux

theorem PEqualNP.Outside.L_meta_132206 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12664017371064610978 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132206_aux.witness (by decide +kernel)

