import Ternary.HemlockSealNew

/-! The dimension formula for a subset of tests. -/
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
theorem nil (U : Band n → Prop) : size (Relations U [])=0 := by
  apply HemlockCount.zero (HemlockWing.linear U [])
  intro F p w
  exact HemlockWing.away p.1 (by simp)

theorem empty (U : Band n → Prop) : restrict U []=U := by
  funext F
  exact propext ⟨fun h => h.1,fun h => ⟨h,by intro _ e;cases e⟩⟩

theorem count (u : Linear U) (a : A.Nodup) :
    size (restrict U A)+A.length = size U+size (Relations U A) := by
  induction A with
  | nil => simp [empty,nil]
  | cons w A ih =>
    obtain ⟨e,h⟩ := List.nodup_cons.mp a
    have k := ih h
    rw [List.length_cons]
    by_cases t : Live U A w
    · rw [HemlockSeal.noNew t]
      have v := HemlockClock.cost u t
      omega
    rw [HemlockClock.silent t,HemlockSeal.newCheck u e t]
    omega

end Ternary.HemlockBeam
