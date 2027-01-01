import Ternary.TwinstarRankOnePredict

/-! Adding an admissible hole costs at most one contact on a predicted class. -/
namespace Ternary.TwinstarRankOne
open Cycle Lift
set_option maxHeartbeats 12190000
set_option maxRecDepth 12196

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
open TwinstarExtend (Fits Short)
variable {φ : Set n → Bool}
open TwinstarOracle (LinearCheck Active kernel)
open TwinstarKernel (Hole)
open TwinstarImage (project)
open TwinstarPairing (Price)
open TwinstarZone (Pays)
theorem protect (h : Critical X L) (p : Hole L X F)
    (t : Predicted X W A) : lost L X (cup W F)≤A.length :=
  Nat.le_trans ((TwinstarCriterion.free h).mp (TwinstarZone.necessary p) W) (charge t)

theorem one (h : Critical X L) (p : Hole L X F)
    (t : Predicted X W [x]) : lost L X (cup W F)≤1 :=
  protect h p t

theorem distinct (h : Critical X L) (e : X y=true) (a : W y=true)
    (t : Predicted X W [x]) : lost L X W=0 := by
  have k := TwinstarRobust.strict h e a
  have b : localRank X W≤1 := charge t
  omega

end Ternary.TwinstarRankOne
