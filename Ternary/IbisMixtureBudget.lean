import Ternary.IbisContractCharge

/-! Integer support overhead of an omitted list. -/
namespace Ternary.IbisMixture
open Cycle Lift
set_option maxHeartbeats 11170000
set_option maxRecDepth 11176

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
open IbisSlice (comp)
open IbisPrice (full)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisWhole (shade)
variable {n d : Nat} {x y : Pt n} {A B : List (Pt n)}
variable {X Y Z W U : Set n} {g : Box n} {L M : List (Box n)}
open IbisTilt (Incl cap)
open IbisMasks (mask fee score)
open IbisCriterion (Gate Bad)
open IbisCases (site scope Picks)
open IbisPoint (price Test Selection)
open IbisSum (meets keep)
open IbisContract (weight)
theorem budget (h : Incl X (shade (L++M))) :
    dim X≤price L X+weight M/2^n := by
  have p := IbisContract.rate h
  have q : (dim X-price L X)*2^n≤weight M := by
    rw [Nat.sub_mul,Nat.mul_comm (dim X)]
    omega
  have a := (Nat.le_div_iff_mul_le (show 0<2^n from Nat.pow_pos (by decide))).mpr q
  omega

theorem residual (h : Incl X (shade (L++M))) :
    Gate (comp X) L (2^n-weight M/2^n) := by
  intro Z u
  have t := IbisPoint.flip u
  rw [IbisSlice.compComp] at t
  have p := budget (IbisTilt.trans t h)
  unfold dim price at p
  rw [IbisSlice.compComp] at p
  unfold score
  omega

end Ternary.IbisMixture
