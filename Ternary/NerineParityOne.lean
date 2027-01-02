import Ternary.NerineParityCode

/-! The extreme value for one test specifies its answer. -/
namespace Ternary.NerineParity
open Cycle Lift
set_option maxHeartbeats 20980000
set_option maxRecDepth 20986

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
theorem single {b : Bool} (h : Extreme X [p] b) (v : z∈X) :
    code [p] z=b := by
  rw [one]
  unfold Extreme at h
  rw [next,zero] at h
  cases b
  · have a : X.filter p=[] := List.eq_nil_of_length_eq_zero (by simp at h;omega)
    have e := List.filter_eq_nil_iff.mp a z v
    cases u : p z <;> simp_all
  · have a := (show (X.filter p).Sublist X from List.filter_sublist).eq_of_length
      (by simp at h;omega)
    exact List.filter_eq_self.mp a z v

end Ternary.NerineParity
