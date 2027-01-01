import Ternary.AsphodelColumnCentre

/-! Equality on all source tests used to build the two fans. -/
namespace Ternary.AsphodelColumn
open Cycle Lift
set_option maxHeartbeats 15640000
set_option maxRecDepth 15646

open Lower Chart Plover
open AsphodelSquare
set_option synthInstance.maxSize 4096
open AsphodelOffset
def pages (u v i j : Fin 3) : Bool :=
  let o := if i=2 ∧ j=1 then 0 else 2
  let f := if i=1 ∧ j=0 then 0 else 2
  decide (hits u v i j 2 0=o ∧ hits u v i j 0 2=o ∧
    hits u v i 0 j 0=f ∧ hits u v i 0 0 j=f ∧ hits u v 0 i j 0=f ∧ hits u v 0 i 0 j=f)

theorem identical : ∀ i j : Fin 3, pages 2 1 i j=true ∧ pages 1 2 i j=true := by
  decide +kernel

end Ternary.AsphodelColumn
