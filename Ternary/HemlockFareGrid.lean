import Ternary.HemlockConnectBright

/-! Reading trits via physical windows. -/
namespace Ternary.HemlockFare
open Cycle Lift
set_option maxHeartbeats 13380000
set_option maxRecDepth 13386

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
def fixed : {n : Nat} → Pt n → Win n
  | 0, _ => ()
  | _+1, x => (some (x 0),fixed (fun i => x i.succ))

theorem hits (X : IbisRegion.Set n) (x : Pt n) : read X (fixed x)=X x := by
  induction n with
  | zero =>
    have h : IbisWide.origin=x := by funext i; exact Fin.elim0 i
    exact congrArg X h
  | succ n ih =>
    change read (IbisLift.part X (x 0)) (fixed (fun i => x i.succ))=_
    rw [ih,IbisLift.part,TraceShell.parts]

theorem free {V : IbisRegion.Set n → Prop} (p : Free V R)
    (t : ∀ X, V X → Bright L (read X)) : Free (Bright L) (R.map fixed) := by
  induction R with
  | nil => exact True.intro
  | cons x R ih =>
    obtain ⟨⟨F,h,k,q⟩,s⟩ := p
    refine ⟨⟨_,t F h,(hits F x).trans k,?_⟩,ih s⟩
    intro w e
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp e
    exact (hits F y).trans (q _ m)

end Ternary.HemlockFare
