import Ternary.ReefSlotsCommon

/-! Recovering the previous readout when the child origin is fixed. -/
namespace Ternary.ReefPulse
open Cycle Lift
set_option maxHeartbeats 9810000
set_option maxRecDepth 9816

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
theorem old (e : Same N (connect k F j S T) (x,l) (y,l)) :
    Same N S x y := by
  have m : S.f x+F*T.f l=S.f y+F*T.f l := e.first
  have n : S.b x+j*T.a l+T.b l=S.b y+j*T.a l+T.b l := e.index
  have q : (S.c x+T.c l)%N=(S.c y+T.c l)%N := e.code
  exact ⟨Nat.add_right_cancel m,Nat.add_right_cancel (Nat.add_right_cancel n),
    ReefSlots.cancel q⟩

theorem still (p : Ready k F N j S T)
    (e : Same N (connect k F j S T) (x,l) (y,l))
    (a : goes X x z) (b : goes X y z) : x=y :=
  ReefSlots.resolve p.read a b (old e)

end Ternary.ReefPulse
