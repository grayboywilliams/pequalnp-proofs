import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135253_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135253_aux

theorem PEqualNP.Outside.L_meta_135253 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11854881667339452467 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135253_aux.witness (by decide +kernel)
