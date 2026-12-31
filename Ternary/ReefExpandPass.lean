import Ternary.ReefExpandRead

/-! All partial invariants are preserved at once. -/
namespace Ternary.ReefExpand
open Cycle Lift
set_option maxHeartbeats 9830000
set_option maxRecDepth 9836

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
theorem pass (p : Ready k F N j S T) (s : Cert k F N h T) :
    Ready k F N (j+1) (connect k F j S T) T :=
  ⟨BraidFlow.flow p s,read p s,
    BraidSites.inherited p.small Y.rows T.f,BraidSites.aligned p.aligned F Y.rows T.f⟩

theorem series (B : Portal k F A) (s : Cert k F B.board.keys.length h T) (j : Nat) :
    ∃ S : Meter (expand (BraidPly.init B) Y j),
      Ready k F B.board.keys.length j S T := by
  induction j with
  | zero => exact BraidPlan.start B T
  | succ j ih =>
    obtain ⟨S,p⟩ := ih
    exact ⟨_,pass p s⟩

end Ternary.ReefExpand
