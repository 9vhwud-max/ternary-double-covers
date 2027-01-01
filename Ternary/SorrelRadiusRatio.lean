import Ternary.SorrelRadiusInduction

/-! A uniform eight-ninths bound. -/
namespace Ternary.SorrelRadius
open Cycle Lift
set_option maxHeartbeats 14730000
set_option maxRecDepth 14736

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
variable [DecidableEq ι]
theorem ratio (h : Sep I w L) (d : L.Nodup) (s : 2≤I.length) :
    (L.length:Rat)≤2*bulk^I.length*(8/9) := by
  have z := round h d s
  have a : (16:Rat)/9=2*(8/9) := by decide +kernel
  rw [a] at z
  grind

end Ternary.SorrelRadius
