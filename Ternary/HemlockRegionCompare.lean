import Ternary.HemlockVisualBalance

/-! The rank gap determines whether the bound fails. -/
namespace Ternary.HemlockRegion
open Cycle Lift
set_option maxHeartbeats 13330000
set_option maxRecDepth 13336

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
open HemlockVisual (Dual)
noncomputable def night (D : Gates n) (L : List (Box n)) :=
  size (restrict (Closed D) (lit L))

noncomputable def day (D : Gates n) (L : List (Box n)) :=
  size (Dual D (lit L))

theorem balance (D : Gates n) (h : Double L) :
    2*night D L+2^n*(L.length+1)=2^n*2^n+extra L+2*day D L := by
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_pow,show 2*2=4 by decide,←Nat.add_assoc]
  exact HemlockVisual.bright D h

theorem deficit (D : Gates n) (h : Double L) :
    L.length < 2^n ↔ extra L+2*day D L ≤ 2*night D L := by
  have q := balance D h
  constructor
  · intro p
    have r := Nat.mul_le_mul_left (2^n) (show L.length+1≤2^n from p)
    omega
  intro p
  have r : 2^n*(L.length+1) ≤ 2^n*2^n := by omega
  exact Nat.le_of_mul_le_mul_left r (Nat.pow_pos (by decide))

end Ternary.HemlockRegion
