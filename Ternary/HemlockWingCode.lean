import Ternary.HemlockFlowSites

/-! Relations among window tests. -/
namespace Ternary.HemlockWing
open Cycle Lift
set_option maxHeartbeats 13250000
set_option maxRecDepth 13256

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
def Inside (A : List (Win n)) (F : Band n) := ∀ w, F w=true → w∈A

def Relations (U : Band n → Prop) (A : List (Win n)) (F : Band n) :=
  Inside A F ∧ ∀ G, U G → scalar F G=false

theorem add (s : Inside A F) (t : Inside A G) :
    Inside A (fun w => F w ^^ G w) := by
  intro w h
  cases f : F w with
  | true => exact s w f
  | false =>
    cases g : G w with
    | true => exact t w g
    | false => simp [f,g] at h

theorem linear (U : Band n → Prop) (A : List (Win n)) : Linear (Relations U A) := by
  rintro F G ⟨s,h⟩ ⟨t,k⟩
  refine ⟨add s t,fun X e => ?_⟩
  rw [HemlockFlow.add,h X e,k X e]
  rfl

end Ternary.HemlockWing
