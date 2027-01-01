import Ternary.HemlockForceCost

/-! Two triangular witnesses from a dimension gap. -/
namespace Ternary.HemlockShadow
open Cycle Lift
set_option maxHeartbeats 13000000
set_option maxRecDepth 13006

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
open HemlockForce (Residual)
theorem two (e : 2 ≤ deg U X) :
    ∃ F G x y, onSet U X F ∧ onSet U X G ∧ F x=true ∧ F y=false ∧ G y=true := by
  obtain ⟨B,p,_,q⟩ := TwinstarCode.exactSize U X
  rw [←q] at e
  cases B with
  | nil => simp at e
  | cons x B =>
    cases B with
    | nil => simp at e
    | cons y B =>
      obtain ⟨⟨F,f,a,b⟩,⟨G,g,c,_⟩,_⟩ := p
      exact ⟨F,G,x,y,f,g,a,b y (by simp),c⟩

theorem needed (h : Double L) (s : L.length < 2^n) (A : List (Pt n)) :
    2 ≤ deg (Residual L A) (full n) := by
  have q := HemlockForce.total h A
  omega

end Ternary.HemlockShadow
