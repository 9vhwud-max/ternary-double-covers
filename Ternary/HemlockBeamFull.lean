import Ternary.HemlockBeamCount

/-! Complementary dimension at full observation. -/
namespace Ternary.HemlockBeam
open Cycle Lift
set_option maxHeartbeats 13290000
set_option maxRecDepth 13296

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
variable {A B C : List (Win n)}
open HemlockStart (pivots)
open HemlockColors (Matches)
open TernMeasure (count)
open HemlockFixed (restrict)
open TraceLine (Pt)
open IbisSettle (read)
open IbisBound (sig)
open HemlockProject (lit)
open HemlockTheta (extra Hidden)
open HemlockLoose (Lifted)
variable {U V : Band n → Prop} {J : Band n → Band n} {φ : Band n → Bool}
open HemlockCount (size)
open HemlockDegree (arena Act Active stop)
open HemlockLight (drop)
variable {z : Win n}
open HemlockFlow (scalar)
open HemlockWing (Inside Relations)
open HemlockClock (Live)
theorem full (u : Linear U) :
    size U+size (Relations U (windows n))=4^n := by
  have v : size (restrict U (windows n))=0 := by
    apply HemlockCount.zero (HemlockLeaf.restrictLinear u _)
    exact fun _ t w => t.2 w (IbisWindow.all _)
  rw [←count u (HemlockStart.once n),v,IbisWindow.length,Nat.zero_add]

theorem dual (u : Linear U) (a : A.Nodup) (s : Total U A) :
    size U+size (Relations U A)=A.length := by
  have v := HemlockCount.zero (U:=restrict U A) (HemlockLeaf.restrictLinear u A)
    (fun F t => s F t.1 t.2)
  rw [←count u a,v,Nat.zero_add]

end Ternary.HemlockBeam
