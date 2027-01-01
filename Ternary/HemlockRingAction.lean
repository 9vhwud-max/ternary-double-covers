import Ternary.HemlockRingFirst

/-! Two channels commute with the tail differential. -/
namespace Ternary.HemlockRing
open Cycle Lift
set_option maxHeartbeats 13090000
set_option maxRecDepth 13096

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
open HemlockSplit (form left right)
theorem carry (g : Gate) (D : Gates n) (P : Band (n+1)) :
    left g (diff (n:=n+1) (g,D) P) = diff D (left g P) ∧
    right g (diff (n:=n+1) (g,D) P) = diff D (right g P) := by
  have a : ∀ t x y z : Bool, ((t && (x ^^ y)) ^^ ((t && x) ^^ z)) =
      ((t && y) ^^ z) := by decide
  constructor
  · funext w
    unfold left
    rw [pull,HemlockTrack.add,HemlockEdge.scalar]
    exact a g.l _ _ (diff D (row P (some 1)) w)
  funext w
  unfold right
  rw [pull,HemlockTrack.add,HemlockEdge.scalar]
  exact a g.r _ _ (diff D (row P (some 2)) w)

end Ternary.HemlockRing
