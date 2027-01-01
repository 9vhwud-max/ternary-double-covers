import Ternary.AsphodelOffsetFirst

/-! The single heavy position switches the moving slice. -/
namespace Ternary.AsphodelOffset
open Cycle Lift
set_option maxHeartbeats 15630000
set_option maxRecDepth 15636

open Lower Chart Plover
open AsphodelSquare
set_option synthInstance.maxSize 4096
theorem second_grid : ∀ i j k l : Fin 3,
    hits 1 2 i j k l%2=0 ∧ (4≤hits 1 2 i j k l ↔ i=1 ∧ j=0 ∧ k=1 ∧ l=2) := by
  decide +kernel

theorem peaks : hits 2 1 1 2 2 1=4 ∧ hits 1 2 1 0 1 2=4 := by decide +kernel

end Ternary.AsphodelOffset
