import Ternary.HemlockForceOptimal

/-! A mask-independent lower bound on invisible dimension. -/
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
theorem required (h : Double L) (X : Set n) (A : List (Pt n)) :
    dim X ≤ price L X - 1 + deg (Residual L A) X := by
  rw [same,←TwinstarCode.usual]
  exact HemlockTrial.improve (U:=Even) (TraceCode.linear n) h _ _

theorem total (h : Double L) (A : List (Pt n)) :
    2^n + 1 ≤ L.length + deg (Residual L A) (full n) := by
  have h₁ := required h (full n) A
  rw [IbisPoint.unconditioned] at h₁
  have h₂ : price L (full n) ≤ L.length := IbisMasks.limited _ _
  have p : L ≠ [] := by
    intro z
    rw [z] at h
    have t := h (point (fun _ : Fin n => 0))
    change 0=2 at t
    contradiction
  have q := List.length_pos_iff.mpr p
  omega

end Ternary.HemlockForce
