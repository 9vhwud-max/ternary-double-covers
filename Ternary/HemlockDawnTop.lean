import Ternary.HemlockNightBound

/-! Each singleton profile attains its top mark. -/
namespace Ternary.HemlockDawn
open Cycle Lift
set_option maxHeartbeats 13420000
set_option maxRecDepth 13426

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
open HemlockSignal (Starred)
theorem head (s : Side) : HemlockNight.reads s (HemlockWidth.head s)=true := by
  cases s with
  | one a => rfl
  | omitOne a => exact (show ∀ i : Fin 3, HemlockNight.reads (.omitOne i)
      (HemlockWidth.head (.omitOne i))=true by decide) a

theorem peak (b : Box n) : read (sig b) (top b)=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨s,b⟩ := b
    change read (sig (n:=n+1) (s,b)) (HemlockWidth.head s,top b)=true
    rw [HemlockNight.factor,head,ih];rfl

end Ternary.HemlockDawn
