import Ternary.HemlockTrackAdd

/-! Moving past a disjoint sum. -/
namespace Ternary.HemlockEdge
open Cycle Lift
set_option maxHeartbeats 13070000
set_option maxRecDepth 13076

open IbisSettle (Win)
open IbisWindow (windows front push)
open TraceList (Linear Null Free Total reduceAt)
open TernShift (Paired Dark)
open SkylitInside (total)
variable {n : Nat}
open HemlockGraph (Letter Band Gate Gates pay send collect)
variable {g : Gate} {D : Gates n} {F G H K : Band n}
variable {P Q : Band (n+1)} {w : Win n} {a : Letter} {L : List (Box n)}
open HemlockTrack (row parts diff Closed)
theorem scalar (D : Gates n) (v : Bool) (F : Band n) (w : Win n) :
    diff D (fun x => v && F x) w=(v && diff D F w) := by
  cases v
  · simp [HemlockTrack.zero]
  simp

theorem swap (D : Gates n) (g : Gate) (P : Band (n+1)) (w : Win n) :
    diff D (parts g P) w = collect g (fun a => diff D (row P a) w) := by
  unfold parts collect pay
  simp only [HemlockTrack.add,scalar]

theorem cancel (D : Gates n) (g : Gate) (P : Band (n+1)) (w : Win n) :
    parts g (diff (n:=n+1) (g,D) P) w=diff D (parts g P) w := by
  change collect g (fun a => (send g a && parts g P w) ^^ diff D (row P a) w)=_
  rw [HemlockGraph.distribute,HemlockGraph.noReturn,swap]
  simp

end Ternary.HemlockEdge
