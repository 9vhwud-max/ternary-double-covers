import Ternary.IbisTotalUniversal

/-! Full charge for all-pair occurrences on every positive-dimensional support. -/
namespace Ternary.IbisTotal
open Cycle Lift
set_option maxHeartbeats 11180000
set_option maxRecDepth 11186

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
open TracePoint (pair point)
variable {R Q D : List (Box n)}
theorem fullCost (v : Inevitable X R) (u : Incl Y X) (h : 0<dim Y) :
    price R Y=R.length := by
  rw [IbisSum.exactPrice,keep,List.filter_eq_self.mpr (v Y u h)]

theorem shared (x y : Pt n) (R : List (Box n)) :
    1<tally (pair x::pair y::R) (point (TraceCross.joint x y x)) := by
  let z := TraceCross.joint x y x
  have a : hit (pair x) (point z)=1 := TracePoint.iffHit.mp (TraceCross.left _ _ _)
  have b : hit (pair y) (point z)=1 := TracePoint.iffHit.mp (TraceCross.right _ _ _)
  change 1<hit (pair x) (point z)+(hit (pair y) (point z)+tally R (point z))
  omega

theorem positive (A : List (Pt n)) (t : 2≤A.length) :
    weight (A.map pair)/2^n<(A.map pair).length := by
  match A with
  | [] => contradiction
  | [_] => contradiction
  | x::y::B =>
    exact IbisMixture.saving _ _ (shared x y _)

end Ternary.IbisTotal
