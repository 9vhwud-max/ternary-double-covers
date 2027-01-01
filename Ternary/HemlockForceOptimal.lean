import Ternary.HemlockKnotCap

/-! Equal optima for the actual incidence tests. -/
namespace Ternary.HemlockForce
open Cycle Lift
set_option maxHeartbeats 12990000
set_option maxRecDepth 12996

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
open TracePoint (point)
open IbisBound (sig)
open IbisSlice (add)
open IbisWhole (shade)
open IbisPoint (price)
open IbisSum (keep meets)
open TernShift (Paired)
variable {L M R : List (Box n)} {b g : Box n}
open HemlockKern (code load)
open HemlockScale (Check)
def Residual (L : List (Box n)) (A : List (Pt n)) (F : Set n) :=
  Even F ∧ Check L A F

theorem same (L : List (Box n)) (A : List (Pt n)) :
    Residual L A = silent Even (code L) A := by
  funext F
  exact propext HemlockScale.iffTest.symm

theorem matrix (L : List (Box n)) (X : Set n) :
    ∃ A Y, Common Even (code L) X A ∧ Incl Y X ∧
      dim X = A.length + deg (Residual L A) X ∧
      dim Y = load L Y + deg (Residual L A) X ∧
      (∀ B, Common Even (code L) X B → B.length ≤ A.length) ∧
      (∀ B, deg (Residual L A) X ≤ deg (Residual L B) X) := by
  simp only [same,load,←TwinstarCode.usual]
  exact HemlockAlign.minmax (U:=Even) (V:=code L) (TraceCode.linear n)
    (HemlockKern.closed L) X

end Ternary.HemlockForce
