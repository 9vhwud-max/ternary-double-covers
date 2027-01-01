import Ternary.HemlockDenseIncrement

/-! Counting positive singleton patterns without multiplicity. -/
namespace Ternary.HemlockTeller
open Cycle Lift
set_option maxHeartbeats 13440000
set_option maxRecDepth 13446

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
open HemlockDawn (Layer)
def occurs (L : List (Box n)) (j : Nat) : Bool :=
  L.any (fun b => profile b == j)

theorem member : occurs L j=true ↔ ∃ b∈L, profile b=j := by
  simp [occurs]

def census (L : List (Box n)) : Nat → Nat
  | 0 => 0
  | j+1 => census L j + TernPhase.bit (occurs L (j+1))

theorem increment (L : List (Box n)) (j : Nat) :
    size (Layer L j)+TernPhase.bit (occurs L (j+1))≤size (Layer L (j+1)) := by
  cases e : occurs L (j+1) with
  | false =>
    exact HemlockDense.increment (B:=[]) True.intro (by intro _ t;cases t)
  | true =>
    obtain ⟨b,v,t⟩ := member.mp e
    have q := HemlockDawn.basic v
    rw [t] at q
    refine HemlockDense.increment (B:=[top b]) ⟨⟨_,q,HemlockDawn.peak b,?_⟩,True.intro⟩ ?_
    · intro _ h;cases h
    intro w h
    rw [List.mem_singleton.mp h,HemlockWidth.topMask,t]

end Ternary.HemlockTeller
