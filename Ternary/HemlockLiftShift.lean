import Ternary.HemlockResidueCut

/-! The exact one-bit shift after contracting a reading. -/
namespace Ternary.HemlockLift
open Cycle Lift
set_option maxHeartbeats 12810000
set_option maxRecDepth 12816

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
theorem totalSize (v : Linear V) (x : Pt n) :
    deg (reduceAt V x) (full n) = deg V (comp (site x)) := by
  have a := HemlockResidue.size (V:=V) v x (IbisPrice.nil n)
  have b : comp (IbisPrice.nil n) = full n := by funext z; rfl
  have c : cup (IbisPrice.nil n) (site x) = site x := by funext z; rfl
  rwa [b,c] at a

theorem shift (v : Linear V) (a : ∃ F, V F ∧ F x=true) (Y : Set n) :
    rate (reduceAt V x) Y + 1 = rate V (cup Y (site x)) := by
  have h := HemlockRate.account (V:=reduceAt V x) (TraceList.reduced v x) Y
  rw [totalSize (V:=V) v,HemlockResidue.size (V:=V) v] at h
  have b := HemlockRate.account (V:=V) v (site x)
  rw [HemlockResidue.live v a] at b
  have c := HemlockRate.account (V:=V) v (cup Y (site x))
  omega

end Ternary.HemlockLift
