import Ternary.IbisSupportTransversal

/-! Odd coverage and contact prices respect reordering and concatenation. -/
namespace Ternary.IbisContract
open Cycle Lift
set_option maxHeartbeats 11160000
set_option maxRecDepth 11166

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
theorem same {P : List (Box n)} (p : L.Perm P) : shade L=shade P := by
  funext x
  have e : tally L (TracePoint.point x)=tally P (TracePoint.point x) :=
    (p.map fun b => hit b (TracePoint.point x)).sum_nat
  simp [shade,e]

theorem append (L M : List (Box n)) :
    shade (L++M)=IbisSlice.add (shade L) (shade M) := by
  induction L with
  | nil => funext x; simp [IbisWhole.zero,IbisPrice.nil,IbisSlice.add]
  | cons b L ih =>
    rw [List.cons_append,IbisWhole.cons,ih,IbisWhole.cons]
    funext x
    exact (show ∀ a b c : Bool, (a ^^ (b ^^ c))=(a ^^ b ^^ c) by decide) _ _ _

theorem contact {P : List (Box n)} (p : L.Perm (M++P)) (X : Set n) :
    price L X=price M X+price P X := by
  simp only [IbisSum.exactPrice,keep]
  rw [(p.filter _).length_eq,List.filter_append,List.length_append]

end Ternary.IbisContract
