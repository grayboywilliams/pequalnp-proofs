import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25787_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.or,[0,5]⟩, ⟨.and,[3,6]⟩, ⟨.or,[4,7]⟩, ⟨.and,[0,4]⟩,
    ⟨.and,[2,9]⟩, ⟨.not,[10]⟩, ⟨.or,[5,11]⟩, ⟨.and,[8,12]⟩,
    ⟨.or,[1,3]⟩, ⟨.not,[14]⟩, ⟨.and,[2,15]⟩, ⟨.or,[13,16]⟩],17⟩

end PEqualNP.Outside.L_lib_25787_aux

theorem PEqualNP.Outside.L_lib_25787 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743181958556208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  open L_lib_25787_aux PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds in
  refine ⟨circuit,?_,by decide,?_⟩
  · simp [FanInTwo,circuit]
  · decide +kernel
