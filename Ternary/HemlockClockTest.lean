import Ternary.HemlockLeafSpan

/-! Adding a fresh coordinate observation. -/
namespace Ternary.HemlockClock
open Cycle Lift
set_option maxHeartbeats 13270000
set_option maxRecDepth 13276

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
theorem coord (w : Win n) : Act (n:=n) (fun F => F w) := fun _ _ => rfl

def Live (U : Band n → Prop) (A : List (Win n)) (w : Win n) :=
  Active (restrict U A) (fun F => F w)

theorem step (U : Band n → Prop) (w : Win n) (A : List (Win n)) :
    restrict U (w::A)=stop (restrict U A) (fun F => F w) := by
  funext F
  apply propext
  constructor
  · rintro ⟨h,t⟩
    exact ⟨⟨h,fun z e => t z (List.mem_cons_of_mem _ e)⟩,t w (by simp)⟩
  rintro ⟨⟨h,t⟩,k⟩
  refine ⟨h,?_⟩
  intro x e
  exact (List.mem_cons.mp e).elim (fun a => a.symm ▸ k) (t x)

theorem cost (u : Linear U) (a : Live U A w) :
    size (restrict U A) = size (restrict U (w::A))+1 := by
  rw [step]
  exact HemlockLight.drop (HemlockLeaf.restrictLinear u _) (coord w) a

end Ternary.HemlockClock
