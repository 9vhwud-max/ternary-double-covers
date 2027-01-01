import Ternary.HemlockFixedTrim

/-! Physical windows have exactly two marks. -/
namespace Ternary.HemlockProject
open Cycle Lift
set_option maxHeartbeats 13170000
set_option maxRecDepth 13176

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
theorem actual (t : level w=0) : ∃ x : Pt n, ∀ X, read X w=X x := by
  induction n with
  | zero => exact ⟨IbisWide.origin,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a with
    | none => change level w+1=0 at t; omega
    | some a =>
      obtain ⟨x,p⟩ := ih t
      exact ⟨TraceShell.grow a x,fun X => p (IbisLift.part X a)⟩

theorem trits (h : Double L) (t : level w=0) : count L w=2 := by
  obtain ⟨x,p⟩ := actual t
  rw [←h (TracePoint.point x)]
  clear h
  induction L with
  | nil => rfl
  | cons b L ih =>
    have e := TernWave.lifted b x
    change TernWave.wave b x%2=1*TernPhase.bit (sig b x) at e
    rw [TernWave.modTwo,Nat.one_mul] at e
    rw [TernMeasure.count,p,←e,ih]
    rfl

end Ternary.HemlockProject
