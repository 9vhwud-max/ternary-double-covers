import Ternary.HemlockClockExisting

/-! A live observation adds no new relation. -/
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
theorem stopAt (U : Band n → Prop) (a : w∉A) :
    stop (Relations U (w::A)) (fun F => F w)=Relations U A := by
  funext F
  apply propext
  constructor
  · rintro ⟨⟨s,t⟩,e⟩
    change F w=false at e
    refine ⟨?_,t⟩
    intro x h
    rcases List.mem_cons.mp (s x h) with rfl|p
    · rw [e] at h; contradiction
    exact p
  rintro ⟨s,t⟩
  exact ⟨⟨HemlockWing.shift s w,t⟩,HemlockWing.away s a⟩

theorem noNew (t : Live U A w) : Relations U (w::A) = Relations U A := by
  obtain ⟨F,⟨h,f⟩,e⟩ := t
  change F w=true at e
  funext G
  apply propext
  constructor
  · rintro ⟨s,q⟩
    have b : G w=false := by
      cases r : G w with
      | false => rfl
      | true =>
        have a : Inside A (fun z => G z ^^ HemlockFlow.unit w z) := by
          intro z l
          change (G z ^^ HemlockFlow.unit w z)=true at l
          by_cases v : z=w
          · rw [v,r,HemlockFlow.signal.mpr rfl] at l; contradiction
          rw [HemlockFlow.off v,Bool.xor_false] at l
          exact (List.mem_cons.mp (s z l)).resolve_left v
        have z := HemlockWing.vanish a f
        rw [HemlockFlow.add,q F h,HemlockFlow.point,e] at z
        contradiction
    exact ⟨(fun x g => (List.mem_cons.mp (s x g)).resolve_left
      (fun k => by rw [k,b] at g; contradiction)),q⟩
  rintro ⟨s,q⟩
  exact ⟨HemlockWing.shift s w,q⟩

end Ternary.HemlockSeal
