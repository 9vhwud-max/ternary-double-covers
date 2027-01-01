import Ternary.HemlockDenseCore

/-! Exact-profile pivots can be added layer by layer. -/
namespace Ternary.HemlockDense
open Cycle Lift
set_option maxHeartbeats 13430000
set_option maxRecDepth 13436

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
theorem append (p : Free (Layer L j) A) (q : Free (Layer L (j+1)) B)
    (s : ∀ w∈B, mask w=j+1) : Free (Layer L (j+1)) (A++B) := by
  induction A with
  | nil => exact q
  | cons x A ih =>
    obtain ⟨⟨F,⟨h,c⟩,e,t⟩,r⟩ := p
    refine ⟨⟨F,⟨h,fun w f => Nat.le_succ_of_le (c w f)⟩,e,?_⟩,ih r⟩
    intro w a
    rcases List.mem_append.mp a with m|m
    · exact t _ m
    cases v : F w with
    | false => rfl
    | true =>
      have b := c w v
      rw [s w m] at b
      omega

theorem increment (q : Free (Layer L (j+1)) B) (s : ∀ w∈B, mask w=j+1) :
    size (Layer L j)+B.length ≤ size (Layer L (j+1)) := by
  obtain ⟨A,p,_,e⟩ := HemlockCount.exactSize (Layer L j)
  rw [←e,←List.length_append]
  exact HemlockCount.upper (U:=Layer L (j+1)) (HemlockDawn.linear L _) (append p q s)

end Ternary.HemlockDense
