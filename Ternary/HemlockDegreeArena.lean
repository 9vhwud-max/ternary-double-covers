import Ternary.HemlockCountCompare

/-! Full window dimension. -/
namespace Ternary.HemlockDegree
open Cycle Lift
set_option maxHeartbeats 13220000
set_option maxRecDepth 13226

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
def arena (_F : Band n) := True

theorem linear (n : Nat) : Linear (arena (n:=n)) :=
  fun {_ _} _ _ => True.intro

theorem allFree (s : A.Nodup) : Free arena A := by
  classical
  induction A with
  | nil => exact True.intro
  | cons w A ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp s
    refine ⟨⟨(fun z => decide (z=w)),True.intro,by simp,?_⟩,ih b⟩
    intro z e
    have h : z≠w := fun r => a (r ▸ e)
    simp [h]

theorem ambient (n : Nat) : size (arena (n:=n))=4^n := by
  rw [←IbisWindow.length]
  exact Nat.le_antisymm
    (HemlockCount.lower (U:=arena) (linear n) (fun _ _ h w => h w (IbisWindow.all _)))
    (HemlockCount.upper (U:=arena) (linear n) (allFree (HemlockStart.once _)))

end Ternary.HemlockDegree
