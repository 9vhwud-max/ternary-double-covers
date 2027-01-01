import Ternary.HemlockBridgeImage

/-! Orthogonality to all boundaries on a prescribed support. -/
namespace Ternary.HemlockVisual
open Cycle Lift
set_option maxHeartbeats 13320000
set_option maxRecDepth 13326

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
def Dual (D : Gates n) (A : List (Win n)) := Relations (Outputs (diff D)) A

theorem exact (D : Gates n) (h : Double L) (s : ∀ w∈lit L, w∈A) :
    restrict (Closed D) A=restrict (Outputs (diff D)) A := by
  funext F
  apply propext
  constructor
  · rintro ⟨p,q⟩
    have t : Null (lit L) F := fun w e => q w (s w e)
    obtain ⟨G,e,_⟩ := HemlockProject.exact (D:=D) (F:=F) h ⟨p,t⟩
    exact ⟨⟨G,e⟩,q⟩
  rintro ⟨⟨G,rfl⟩,q⟩
  exact ⟨HemlockEdge.twice _ _,q⟩

theorem pair : Dual D A F ↔ Inside A F ∧ ∀ G, scalar F (diff D G)=false := by
  constructor
  · intro p
    exact ⟨p.1,fun G => p.2 _ ⟨G,rfl⟩⟩
  rintro ⟨t,h⟩
  refine ⟨t,?_⟩
  rintro _ ⟨G,rfl⟩
  exact h G

end Ternary.HemlockVisual
