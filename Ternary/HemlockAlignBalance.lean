import Ternary.HemlockWeightedCriterion

/-! The nullity attained by a common independent list. -/
namespace Ternary.HemlockAlign
open Cycle Lift
set_option maxHeartbeats 12930000
set_option maxRecDepth 12936

open TraceLine (Pt Even)
open TraceList (Null Free Linear Total reduceAt)
open IbisRegion (Set rank Within points)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisFour (dim Supported)
open IbisPrice (full)
open IbisTilt (Incl cap)
open IbisCases (site scope)
open TwinstarMissing (less off)
open TwinstarCode (deg onSet)
variable {n d i j : Nat} {x y : Pt n} {A B C : List (Pt n)}
variable {U V J : Set n → Prop} {X Y Z W F G : Set n}
open HemlockRate (rate)
open HemlockPoint (Reads)
open HemlockTight (Bound Tight Positive)
open HemlockCross (Good)
open HemlockBounds (Common)
open HemlockRead (dot)
open HemlockPair (silent)
theorem counts (u : Linear U) (_v : Linear V) (s : Common U V X A) :
    deg (silent U V A) X + A.length = deg U X := by
  rw [HemlockPair.equal u s.2]
  exact HemlockMeasure.exactCount u s.1

theorem ceiling (u : Linear U) (v : Linear V) (i : Incl Y X) (A : List (Pt n)) :
    deg U Y ≤ rate V Y + deg (silent U V A) X :=
  HemlockWeighted.necessity (A:=A) (X:=X) u v (Nat.le_refl _) Y i

end Ternary.HemlockAlign
