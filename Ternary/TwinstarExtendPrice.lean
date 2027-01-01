import Ternary.TwinstarRegionUnion

/-! Contact submodularity and a single-occurrence step. -/
namespace Ternary.TwinstarExtend
open Cycle Lift
set_option maxHeartbeats 12040000
set_option maxRecDepth 12046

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
open TwinstarRobust (localRank lost)
open TwinstarGraph (Every Rooted)
open TraceList (Linear)
variable {V J : Set n → Prop} {F G : Set n}
open TwinstarCode (deg onSet)
theorem sub (L : List (Box n)) (X Y : Set n) :
    price L (cap X Y)+price L (cup X Y)≤price L X+price L Y := by
  have a : comp (cap X Y)=cup (comp X) (comp Y) := by
    funext x; simp [comp,IbisTilt.cap,cup]
  have b : comp (cup X Y)=cap (comp X) (comp Y) := by
    funext x; simp [comp,IbisTilt.cap,cup]
  unfold price
  rw [a,b,Nat.add_comm]
  exact IbisMasks.sub L _ _

theorem priceStep (L : List (Box n)) (g : Box n) (Y : Set n) :
    price (g::L) Y=(if meets Y g then 1 else 0)+price L Y := by
  rw [IbisSum.exactPrice,IbisSum.exactPrice]
  unfold keep
  rw [List.filter_cons]
  cases meets Y g <;> simp [Nat.add_comm]

end Ternary.TwinstarExtend
