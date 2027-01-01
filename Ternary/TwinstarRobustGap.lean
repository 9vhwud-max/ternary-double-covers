import Ternary.TwinstarRobustKeep

/-! A strict local rank test on every nonempty patch. -/
namespace Ternary.TwinstarRobust
open Cycle Lift
set_option maxHeartbeats 11960000
set_option maxRecDepth 11966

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
open TraceList (Null Free Total)
open IbisSum (meets keep)
open IbisCases (Picks)
open IbisCarry (rest send)
open SkylitDark (Demand Safe)
open SkylitBound (Cross)
variable {A B C : List (Pt n)} {U : List (Pt (n+1))}
open IbisCases (site scope)
open IbisRegion (Within points)
variable {W : Set n} {y : Pt n} {d : Nat}
open TwinstarMissing (less off Critical)
noncomputable def localRank (X Y : Set n) := dim X-dim (off X Y)

noncomputable def lost (L : List (Box n)) (X Y : Set n) :=
  price L X-price L (off X Y)

theorem outside (X Y : Set n) : comp (off X Y)=cup (comp X) Y := by
  funext x
  simp only [off,IbisTilt.cap,comp,cup]
  cases X x <;> cases Y x <;> rfl

theorem localBound (X Y : Set n) : localRank X Y≤rank Y := by
  have a := IbisFour.balance X
  have b := IbisFour.balance (off X Y)
  rw [outside] at b
  have c := IbisUnion.two (comp X) Y
  unfold localRank
  omega

theorem strict (h : Critical X L) (a : X x=true) (b : Y x=true) :
    lost L X Y<localRank X Y := by
  have u := h.1
  have v := h.2 _ ⟨TwinstarMissing.left X Y,x,a,by simp [off,IbisTilt.cap,comp,b]⟩
  have t := mono (TwinstarMissing.left X Y) L
  unfold lost localRank
  omega

end Ternary.TwinstarRobust
