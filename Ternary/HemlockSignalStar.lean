import Ternary.HemlockFarePrice

/-! Line-even readings vanish on every positive-star window. -/
namespace Ternary.HemlockSignal
open Cycle Lift
set_option maxHeartbeats 13390000
set_option maxRecDepth 13396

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
theorem inactive (p : Even X) (e : 0<level w) : read X w=false := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ e)
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a with
    | none => rw [IbisSettle.star,TernTrace.first p,TernMeasure.blank]
    | some a => exact ih (TernTrace.part p a) e

def Starred (A : List (Win n)) := ∀ w∈A, 0<level w

theorem extend (h : Double L) (f : Free (Bright L) A) (s : Starred A)
    (p : Free Even R) : Free (Bright L) (R.map fixed ++ A) := by
  induction R with
  | nil => exact f
  | cons x R ih =>
    obtain ⟨⟨X,u,k,q⟩,t⟩ := p
    refine ⟨⟨_,HemlockConnect.field h u,(HemlockFare.hits X x).trans k,?_⟩,ih t⟩
    intro w e
    rcases List.mem_append.mp e with a|b
    · obtain ⟨y,m,rfl⟩ := List.mem_map.mp a
      exact (HemlockFare.hits X y).trans (q _ m)
    exact inactive u (s _ b)

end Ternary.HemlockSignal
