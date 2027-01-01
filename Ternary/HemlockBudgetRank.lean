import Ternary.HemlockBudgetRead

/-! A rainbow consumes at least two dimensions. -/
namespace Ternary.HemlockBudget
open Cycle Lift
set_option maxHeartbeats 13030000
set_option maxRecDepth 13036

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
open TraceLine (set)
variable {t u : Fin n} {a b c : Fin 3}
open HemlockCode (red rainbow oddAt)
open HemlockPayment (Balanced)
theorem rich (u : Linear U) (p : onSet U X F) (q : onSet U X G)
    (h : rainbow F G x t=true) : 2 ≤ deg U X := by
  obtain ⟨a,b,v,w,s⟩ := hit h
  have k : Free (onSet U X) [set x t a,set x t b] := by
    refine ⟨⟨F,p,v,?_⟩,⟨G,q,s,?_⟩,True.intro⟩
    · intro z l; rw [List.mem_singleton.mp l]; exact w
    intro _ l; cases l
  exact TwinstarField.upper (V:=U) u k

theorem linear (L : List (Box n)) (A : List (Pt n)) : Linear (Residual L A) := by
  rw [HemlockForce.same]
  exact HemlockPair.linear (U:=Even) (TraceCode.linear n) _ _

end Ternary.HemlockBudget
