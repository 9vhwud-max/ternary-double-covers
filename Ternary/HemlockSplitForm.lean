import Ternary.HemlockEdgeSquare

/-! Four independent window coordinates. -/
namespace Ternary.HemlockSplit
open Cycle Lift
set_option maxHeartbeats 13080000
set_option maxRecDepth 13086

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
def band (g : Gate) (F H K : Band n) : Fin 3 → Band n :=
  fun i => if i=0 then F else if i=1 then fun w => (g.l && F w) ^^ H w
    else fun w => (g.r && F w) ^^ K w

def form (g : Gate) (F H K R : Band n) : Band (n+1) := fun u =>
  match u.1 with
  | some i => band g F H K i u.2
  | none => pay g (band g F H K 0 u.2) (band g F H K 1 u.2)
      (band g F H K 2 u.2) ^^ R u.2

def left (g : Gate) (P : Band (n+1)) : Band n :=
  fun w => (g.l && row P (some 0) w) ^^ row P (some 1) w

def right (g : Gate) (P : Band (n+1)) : Band n :=
  fun w => (g.r && row P (some 0) w) ^^ row P (some 2) w

theorem out (g : Gate) (F H K R : Band n) : parts g (form g F H K R)=R := by
  funext w
  change (pay g (band g F H K 0 w) (band g F H K 1 w) (band g F H K 2 w) ^^
    (pay g (band g F H K 0 w) (band g F H K 1 w) (band g F H K 2 w) ^^ R w))=_
  exact (show ∀ a b : Bool, (a ^^ (a ^^ b))=b by decide) _ _

end Ternary.HemlockSplit
