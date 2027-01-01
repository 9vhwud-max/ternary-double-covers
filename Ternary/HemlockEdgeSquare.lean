import Ternary.HemlockEdgeSwap

/-! The global differential squares to zero. -/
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
theorem twice (D : Gates n) (F : Band n) : Closed D (diff D F) := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    obtain ⟨g,D⟩ := D
    rintro ⟨a,w⟩
    rw [HemlockTrack.step,cancel]
    have p : row (diff (n:=n+1) (g,D) F) a =
        fun z => (send g a && parts g F z) ^^ diff D (row F a) z := rfl
    rw [p,HemlockTrack.add,scalar,ih D (row F a) w]
    simp

theorem mix (D : Gates n) (t : Bool) (h : Closed D H) (F : Band n) (w : Win n) :
    diff D (fun x => (t && F x) ^^ H x) w = (t && diff D F w) := by
  rw [HemlockTrack.add,scalar,h w]
  simp

end Ternary.HemlockEdge
