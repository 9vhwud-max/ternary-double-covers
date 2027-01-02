import Ternary.HyacinthNeighbourReverse

/-! Removing the isolates preserves each listed degree. -/
namespace Ternary.HyacinthNeighbour
open Cycle Lift
set_option maxHeartbeats 18360000
set_option maxRecDepth 18366

open Lower Chart
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
variable {α : Type} {L U : List α} {G : α → α → Bool} {b c : α}
variable {m q : Nat}
open HyacinthRow
theorem unchanged (s : Simple G) (h : b∈L) :
    (vertices G L).filter (G b)=L.filter (G b) := by
  rw [vertices,List.filter_filter]
  apply congrArg (fun p => L.filter p)
  funext c
  by_cases e : G b c=true
  · rw [e,reverse s h e]
    rfl
  · simp [e]

end Ternary.HyacinthNeighbour
