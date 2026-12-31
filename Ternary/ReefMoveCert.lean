import Ternary.ReefExpandPass

/-! All heights admit certified common-origin recovery. -/
namespace Ternary.ReefMove
open Cycle Lift
set_option maxHeartbeats 9840000
set_option maxRecDepth 9846

open ForkBoard (Floor tensor)
open ForkSeat (Seat)
open GrovePath (Entry Sound Move)
open GroveStage (Short Aligned)
open GroveBulk (Portal)
open BraidLine (attach)
open BraidSites (Small combine)
open BraidPly (Family more expand)
open BraidHold (tree)
variable {k F A N h i j t d a b u v w : Nat} {X Y : Family}
open BraidDeep (Meter goes Rise Decoder Sync)
variable {S : Meter X} {T : Meter Y} {x y z : X.board.Key}
open BraidCover (Cert Limits)
open BraidSplit (Band Trace)
variable {a' b' d' : Nat} {l r : Y.board.Key}
open BraidLoop (Ready)
open BraidPlan (Via)
variable {l' r' : Y.board.Key}
open BraidSupply (connect)
open ReefSlots (Same)
theorem next (B : Portal k F A) (q : F≤k) (s : Cert k F B.board.keys.length h T) :
    ∃ S : Meter (expand (BraidPly.init B) Y k),
      Cert k F B.board.keys.length (h+1) S := by
  obtain ⟨S,p⟩ := ReefExpand.series B s k
  exact ⟨S,BraidLoop.done p s q⟩

theorem heights (B : Portal k F A) (q : F≤k) (h : Nat) :
    ∃ S : Meter (tree B h), Cert k F B.board.keys.length h S := by
  induction h with
  | zero => exact BraidCover.empty _ _ _
  | succ h ih =>
    obtain ⟨T,s⟩ := ih
    exact next B q s

end Ternary.ReefMove
