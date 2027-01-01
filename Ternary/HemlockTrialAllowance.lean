import Ternary.HemlockTrialEqual

/-! A local price with one occurrence removed. -/
namespace Ternary.HemlockTrial
open Cycle Lift
set_option maxHeartbeats 12970000
set_option maxRecDepth 12976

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
theorem same (u : Linear U) (_v : Linear V) (e : onSet U X = onSet V X) :
    deg U X = deg V X := by
  obtain ⟨A,p,q,a⟩ := TwinstarCode.exactSize U X
  obtain ⟨B,r,t,b⟩ := TwinstarCode.exactSize V X
  rw [←a,←b]
  rw [←e] at r t
  exact TraceField.same (TwinstarCode.linear u X) p q r t

theorem improve (u : Linear U) (h : Double L) (A : List (Pt n)) (X : Set n) :
    deg U X ≤ price L X - 1 + deg (silent U (code L) A) X := by
  have e := same (U:=silent U (code (keep L X)) A) (V:=silent U (code L) A)
    (HemlockPair.linear u _ _) (HemlockPair.linear u _ _) (keepEq U L A X)
  have q := HemlockOracle.cover h X
  rw [IbisSum.exactPrice,←e]
  cases k : keep L X with
  | nil => simp [HemlockScale.unaffected]
  | cons b M =>
    rw [k] at q
    have z := same (U:=silent U (code M) A) (V:=silent U (code (b::M)) A)
      (HemlockPair.linear u _ _) (HemlockPair.linear u _ _) (dropEq U A q)
    rw [←z,List.length_cons,Nat.add_sub_cancel]
    exact HemlockOracle.budget u _ _ _

end Ternary.HemlockTrial
