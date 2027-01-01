import Ternary.HemlockBridgeRestriction

/-! The exact boundary dimension. -/
namespace Ternary.HemlockBridge
open Cycle Lift
set_option maxHeartbeats 13310000
set_option maxRecDepth 13316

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
open HemlockSpan (Outputs Additive Blanked)
theorem rankNullity (p : Additive J) :
    size (fun F => ∀ w, J F w=false)+size (Outputs J) = 4^n := by
  have s : Blanked J (windows n)=(fun F => ∀ w, J F w=false) := by
    funext F
    exact propext ⟨fun h w => h w (IbisWindow.all _),fun h w _ => h w⟩
  have a := HemlockCount.zero (U:=restrict (Outputs J) (windows n)) (HemlockLeaf.restrictLinear (HemlockSpan.linear p) (windows n))
    (fun _ t w => t.2 w (IbisWindow.all _))
  rw [←s,compare p,a,Nat.add_zero]

theorem additive (D : Gates n) : Additive (diff D) :=
  fun F G => funext (HemlockTrack.add D F G)

theorem image (D : Gates n) : 2*size (Outputs (diff D))+2^n=4^n := by
  have p : size (Closed D)+size (Outputs (diff D))=4^n := rankNullity (additive D)
  have q := HemlockDegree.cycles D
  omega

end Ternary.HemlockBridge
