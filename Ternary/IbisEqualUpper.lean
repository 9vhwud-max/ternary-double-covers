import Ternary.IbisCasesChoices

/-! Any choice from distinct occurrences obeys every cut. -/
namespace Ternary.IbisEqual
open Cycle Lift
set_option maxHeartbeats 11110000
set_option maxRecDepth 11116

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
theorem pay (q : sig g x=true) (X W : Set n) :
    rank (cup (cup X (site x)) W)≤rank (cup X W)+mask g X := by
  have h : cup (cup X (site x)) W=cup (cup X W) (site x) := by
    rw [IbisOrder.assoc,IbisOrder.assoc,IbisOrder.swap (site x) W]
  rw [h]
  by_cases e : Incl (sig g) X
  · have p : Incl (site x) (cup X W) := by
      intro y u
      rw [IbisCases.atSite.mp u]
      exact IbisTilt.left X W x (e x q)
    rw [IbisOrder.swap,IbisTilt.absorb p,IbisMasks.waived e]
    exact Nat.le_refl _
  rw [IbisMasks.paid e]
  exact Nat.le_trans (IbisUnion.two _ _) (Nat.add_le_add_left (IbisCases.siteRank x) _)

theorem upper (p : Picks L A) (X : Set n) : rank (cup X (scope A))≤score L X := by
  unfold score
  induction p with
  | empty =>
    have h : cup X (scope [])=X := by funext z; simp [cup,scope,IbisPrice.nil]
    rw [h]
    exact Nat.le_add_right _ _
  | @pass g L A _ ih =>
    rw [IbisMasks.cons]; omega
  | @choose g L A x v _ ih =>
    have w := pay v X (scope A)
    rw [scope,←IbisOrder.assoc,IbisMasks.cons]
    omega

end Ternary.IbisEqual
