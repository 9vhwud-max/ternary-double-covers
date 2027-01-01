import Ternary.HemlockKnotAll

/-! The observation rank excludes at least one touching occurrence. -/
namespace Ternary.HemlockKnot
open Cycle Lift
set_option maxHeartbeats 12980000
set_option maxRecDepth 12986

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
theorem fewer (h : Double L) (p : Free (code L) A) (t : Within X A) :
    A.length ≤ price L X - 1 := by
  have s : Common anyWord (code L) X A :=
    ⟨independent (TraceLone.nodup p) t,p⟩
  have a := HemlockAlign.counts (U:=anyWord) (V:=code L) (linear n) (HemlockKern.closed L) s
  have b := HemlockTrial.improve (U:=anyWord) (linear n) h A X
  omega

theorem allowance (h : Double L) (X : Set n) : load L X ≤ price L X - 1 := by
  obtain ⟨A,t,p,_,a⟩ := HemlockPoint.basis (V:=code L) (HemlockKern.closed L) X
  unfold load
  rw [←a]
  exact fewer h p t

end Ternary.HemlockKnot
