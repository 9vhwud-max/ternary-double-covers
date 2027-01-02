import Ternary.NerineCommonRestrict

/-! A test taking both values cuts a uniform projection in half. -/
namespace Ternary.NerineDimension
open Cycle Lift
set_option maxHeartbeats 21100000
set_option maxRecDepth 21106

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
open NerineSift
open NerineBalance
open NerineChild
open NerineSplit
open NerinePaths
open NerineUniform
open NerineSupport
open NerineFault
open NerineFirst
open NerineExtreme
open NerineParity
open NerineBias
open NerineRelation
open NerineCouple
open NerineForced
open NerineExtract
open NerineBasis
open NerineCells
open NerineRealize
open NerineStable
open NerineFibre
open NerineCommon
theorem two (h : EvenCells X (p::P))
    (a : x∈X) (b : y∈X) (c : p x=true) (d : p y=false) :
    X.length=2*(X.filter p).length := by
  have v := h [p] (.cons_cons p (List.nil_sublist _)) _ a _ b
  rw [head,head,c,d,select_true,select_false] at v
  change (X.filter p).length=(X.filter (fun z => !p z)).length at v
  have u := (List.filter_append_perm p X).length_eq
  rw [List.length_append] at u
  omega

end Ternary.NerineDimension
