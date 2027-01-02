import Ternary.PrimulaSolidLengths

/-! Read the walk's first side before the tail. -/
namespace Ternary.PrimulaSolid
open Cycle Lift
set_option maxHeartbeats 23630000
set_option maxRecDepth 23636

open Lower Chart
variable {α : Type} {d n k r : Nat} {L M U V : List (Box d)}
variable {s : Side} {a b : Bool} {R : Bool → Bool → Prop}
open NerineTransfer NerineExact PrimroseIndex
open PrimulaColour
open PrimulaSide
open PrimulaLists
open PrimulaCorners
open PrimulaWords
theorem walk_step (b w : Bool) (x : Point (d+1)) :
    tally (paths (d+1) b w) x =
      (stay b).hit x.1*tally (paths d b w) x.2+
      (turn b).hit x.1*tally (paths d (!b) (!w)) x.2 := by
  rw [paths_step,count_join,count_front,count_front]

end Ternary.PrimulaSolid
