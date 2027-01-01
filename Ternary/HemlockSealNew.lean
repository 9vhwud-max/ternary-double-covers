import Ternary.HemlockSealOld

/-! A redundant coordinate adds exactly one relation. -/
namespace Ternary.HemlockSeal
open Cycle Lift
set_option maxHeartbeats 13280000
set_option maxRecDepth 13286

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
theorem newCheck (u : Linear U) (a : w∉A) (t : ¬Live U A w) :
    size (Relations U (w::A))=size (Relations U A)+1 := by
  obtain ⟨H,s,q⟩ := HemlockClock.spans u t
  have p : Active (Relations U (w::A)) (fun F => F w) := by
    refine ⟨_,⟨HemlockWing.add (HemlockWing.shift s w) (HemlockWing.single A w),?_⟩,?_⟩
    · intro F h
      rw [HemlockFlow.add,HemlockFlow.point,q F h]
      simp
    change (H w ^^ HemlockFlow.unit w w)=true
    rw [HemlockWing.away s a,HemlockFlow.signal.mpr rfl]
    rfl
  have v := HemlockLight.drop (HemlockWing.linear U _) (HemlockClock.coord w) p
  rwa [stopAt _ a] at v

end Ternary.HemlockSeal
