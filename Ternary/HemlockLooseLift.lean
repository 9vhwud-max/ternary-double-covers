import Ternary.HemlockLooseReserve

/-! Dark cycles are precisely admissible deep boundaries. -/
namespace Ternary.HemlockLoose
open Cycle Lift
set_option maxHeartbeats 13190000
set_option maxRecDepth 13196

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
def Lifted (D : Gates n) (L : List (Box n)) (B : List (Win n)) (F : Band n) :=
  (∀ w, F w=true → Dark L w) ∧ Null B F ∧
    ∃ G, Deep 2 G ∧ diff D G=F

theorem characterize (h : Double L) :
    Hidden D L B=Lifted D L B := by
  funext F
  apply propext
  constructor
  · intro p
    obtain ⟨G,s,k⟩ := HemlockProject.exact h (D:=D) (F:=F) ⟨p.1,p.2.1⟩
    exact ⟨fun _ t => HemlockTheta.supported p t,p.2.2,G,k,s⟩
  rintro ⟨a,t,G,_,rfl⟩
  refine ⟨HemlockEdge.twice _ _,?_,t⟩
  intro w e
  cases b : diff D G w with
  | false => rfl
  | true => exact False.elim (HemlockProject.member.mp e (a _ b))

end Ternary.HemlockLoose
