import Ternary.SorrelSharpRestriction

/-! An integral gap at length two. -/
namespace Ternary.SorrelSharp
open Cycle Lift
set_option maxHeartbeats 14720000
set_option maxRecDepth 14726

variable {a b c d : Rat} {m n j k : Nat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter Code)
open SorrelTags (Allows Sep)
open SorrelSupply (bulk bulkPos)
open SorrelBlock (decay decayPos)
open SorrelSignals (blocks)
open SorrelTruncate (avoid)
variable {α ι : Type} {w : Code ι α} {I : List α} {L : List ι}
theorem two [DecidableEq ι] (h : Sep I w L) (d : L.Nodup) (r : I.length=2) :
    L.length ≤ 4 := by
  have a := SorrelLayout.crude h d
  rw [r] at a
  by_cases k : L.length≤4
  · exact k
  have s := Rat.natCast_le_natCast.mpr (show 5≤L.length by omega)
  have t : 2*bulk^2<((5:Nat):Rat) := by decide +kernel
  grind

end Ternary.SorrelSharp
