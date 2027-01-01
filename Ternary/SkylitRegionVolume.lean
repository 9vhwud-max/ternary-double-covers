import Ternary.SkylitCoreDimension

/-! Counting all windows contained in a ternary region, with their multiplicities. -/
namespace Ternary.SkylitRegion
open Cycle Lift
set_option maxHeartbeats 11670000
set_option maxRecDepth 11676

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point)
open IbisRegion (Set rank)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisLift (part)
open IbisSettle (Win read)
open IbisWindow (windows)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisTilt (Incl cap)
open IbisPrice (full)
open IbisPoint (price Selection Test)
open TernShift (Dark Paired Visible)
open TernPhase (bit)
variable {n r : Nat} {x : Pt n} {a b c : Fin 3}
variable {X Y Z : Set n} {P Q : Set (n+1)} {g : Box n}
variable {L M R : List (Box n)} {w : Win n}
open SkylitCore (core)
def mass : {n : Nat} → Set n → Nat
  | 0, X => bit (X IbisWide.origin)
  | _+1, P => mass (part P 0)+mass (part P 1)+mass (part P 2)+mass (core P)

theorem start (X : Set 0) : mass X=dim X := by
  have h : ∀ x : Pt 0, x=IbisWide.origin := by
    intro x
    funext i
    exact Fin.elim0 i
  rw [mass]
  cases v : X IbisWide.origin with
  | true =>
    have a : X=full 0 := by funext x; rw [h x]; exact v
    rw [a,IbisPoint.unconditioned]
    rfl
  | false =>
    have a : comp X=full 0 := by funext x; rw [h x,comp,v]; rfl
    rw [IbisFour.dim,a,IbisPrice.whole,Nat.sub_self]
    rfl

end Ternary.SkylitRegion
