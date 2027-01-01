import Ternary.HemlockNightTable

/-! A mark never exceeds the singleton profile. -/
namespace Ternary.HemlockNight
open Cycle Lift
set_option maxHeartbeats 13410000
set_option maxRecDepth 13416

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
open HemlockRegion (night day)
open HemlockFlow (product)
open TernShift (Visible)
open HemlockOrth (every uniform)
open HemlockSigned (Bright)
open TraceLine (Even)
open TraceShell (grid grow)
variable {X Y : IbisRegion.Set n} {b : Box n} {R : List (Pt n)}
open HemlockFare (fixed)
open HemlockWidth (single profile flag mask top)
variable {j : Nat} {s : Side}
theorem factor (s : Side) (b : Box n) (a : Letter) (w : Win n) :
    read (sig (n:=n+1) (s,b)) (a,w)=(reads s a && read (sig b) w) := by
  cases a with
  | some i => exact fixed _ _ _ _
  | none =>
    change (read (sig (n:=n+1) (s,b)) (some 0,w) ^^
      read (sig (n:=n+1) (s,b)) (some 1,w) ^^
      read (sig (n:=n+1) (s,b)) (some 2,w))=_
    rw [fixed,fixed,fixed]
    cases s with
    | one a => simpa [reads,HemlockWidth.single] using (table a (read (sig b) w)).1
    | omitOne a => exact (table a (read (sig b) w)).2

theorem upper (t : read (sig b) w=true) : mask w≤profile b := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨a,w⟩ := w
    rw [factor,Bool.and_eq_true] at t
    have u := ih t.2
    have v : flag a≤single s := by
      cases a with
      | some i => exact Nat.zero_le _
      | none =>
        have r : single s=1 := of_decide_eq_true t.1
        rw [r];exact Nat.le_refl _
    exact Nat.add_le_add v (Nat.mul_le_mul_left _ u)

end Ternary.HemlockNight
