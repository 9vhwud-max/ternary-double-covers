import Ternary.HemlockBoundThreshold

/-! Universal masked rainbows and the local rank gap. -/
namespace Ternary.HemlockBound
open Cycle Lift
set_option maxHeartbeats 13040000
set_option maxRecDepth 13046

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
theorem allMasks (L : List (Box n)) (X : Set n) :
    (∀ A, Spectrum L X A) ↔ ∃ Y, Incl Y X ∧ load L Y + 2 ≤ dim Y := by
  constructor
  · intro h
    obtain ⟨A,Y,_,t,_,e,_,_⟩ := HemlockForce.matrix L X
    have r := exactly.mp (h A)
    exact ⟨Y,t,by omega⟩
  rintro ⟨Y,t,q⟩ A
  apply exactly.mpr
  have r := HemlockAlign.ceiling (U:=Even) (V:=code L)
    (TraceCode.linear n) (HemlockKern.closed L) t A
  rw [TwinstarCode.usual,←HemlockForce.same] at r
  unfold load at q
  omega

theorem sufficient (h : Double L) (a : ¬Spectrum L (full n) A) : 2^n ≤ L.length := by
  apply Nat.le_of_not_gt
  intro s
  exact a (exactly.mpr (HemlockShadow.needed h s A))

end Ternary.HemlockBound
