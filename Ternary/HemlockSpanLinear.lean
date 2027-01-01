import Ternary.HemlockBeamFull

/-! Outputs and input constraints for an arbitrary binary map. -/
namespace Ternary.HemlockSpan
open Cycle Lift
set_option maxHeartbeats 13300000
set_option maxRecDepth 13306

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
def Outputs (J : Band n → Band n) (F : Band n) := ∃ G, J G=F

def Additive (J : Band n → Band n) :=
  ∀ F G, J (fun w => F w ^^ G w)=fun w => J F w ^^ J G w

def Blanked (J : Band n → Band n) (A : List (Win n)) (F : Band n) :=
  Null A (J F)

theorem linear (p : Additive J) : Linear (Outputs J) := by
  rintro _ _ ⟨F,rfl⟩ ⟨G,rfl⟩
  exact ⟨_,p F G⟩

theorem blank (p : Additive J) (A : List (Win n)) : Linear (Blanked J A) := by
  intro F G f g w h
  rw [p]
  simp [f w h,g w h]

end Ternary.HemlockSpan
