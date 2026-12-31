import Ternary.BraidLoopReady

/-! The initial meter and the unique auxiliary code. -/
namespace Ternary.BraidPlan
open Cycle Lift
set_option maxHeartbeats 9770000
set_option maxRecDepth 9776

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
def seed (B : Portal k F A) (c : B.board.Key → Nat) :
    Meter (BraidPly.init B) := ⟨B.signal,B.signal,fun _ => 0,c⟩

theorem start (B : Portal k F A) (T : Meter Y) :
    ∃ S : Meter (BraidPly.init B), Ready k F B.board.keys.length 0 S T := by
  obtain ⟨c,u⟩ := GroveMacro.code B.board
  refine ⟨seed B c,?_,?_,GroveBulk.fit B,B.align⟩
  · intro x y m
    obtain ⟨d,l,e,r⟩ := B.short x y m
    exact ⟨d,d,0,⟨m,e,e,rfl⟩,r,BraidSplit.first T k l⟩
  intro x y z _ _ _ _ e
  exact u x y e

end Ternary.BraidPlan
