import Ternary.HemlockTurnRaise

/-! Recovering a primitive from two shorter primitives. -/
namespace Ternary.HemlockLifted
open Cycle Lift
set_option maxHeartbeats 13120000
set_option maxRecDepth 13126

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
open HemlockPeak (vac)
variable {k : Nat}
open HemlockTurn (level Deep)
theorem lift (g : Gate) (D : Gates n)
    (p : Closed (n:=n+1) (g,D) P) (l : diff D H=left g P) (r : diff D K=right g P) :
    diff (n:=n+1) (g,D) (form g (vac n) H K (row P (some 0)))=P := by
  let Q := form g (vac n) H K (row P (some 0))
  have t := HemlockRing.projection g (vac n) H K (row P (some 0))
  have a : parts g Q=row P (some 0) := HemlockSplit.out _ _ _ _ _
  have b : row Q (some 0)=vac n := t.1
  have c : left g Q=H := t.2.1
  have e : right g Q=K := t.2.2
  apply HemlockSplit.separate g
  · rw [HemlockRing.pull g D Q,a,b]
    funext w
    rw [show diff D (vac n) w=false from HemlockTrack.zero D w]
    simp
  · exact (HemlockRing.carry g D Q).1.trans ((congrArg (diff D) c).trans l)
  · exact (HemlockRing.carry g D Q).2.trans ((congrArg (diff D) e).trans r)
  exact (funext (HemlockEdge.cancel D g Q)).trans
    ((congrArg (diff D) a).trans ((HemlockPeak.cycle g D P).mp p).1.symm)

end Ternary.HemlockLifted
