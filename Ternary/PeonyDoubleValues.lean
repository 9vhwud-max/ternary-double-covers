import Ternary.PeonyThreeSwaps

/-! Evaluate a two-price list exactly. -/
namespace Ternary.PeonyDouble
open Cycle Lift
set_option maxHeartbeats 22370000
set_option maxRecDepth 22376

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
open PeonyTransport
open PeonyRead
open PeonySafe
open PeonyGate
open PeonyRoot
open PeonyOrigin
open PeonyChoose
open PeonyRest
open PeonyFeed
open PeonyExtend
open PeonyMaximal NerineCells
variable {D E F : List (Entry α)} {d e f : Entry α}
open PeonySplit
open PeonyDecode
open PeonyData
open PeonyRecovery
open PeonyTop
open PeonyCap
open PeonyWings
open PeonyFlip
open PeonyTurn
open PeonyGatepost
open PeonyRight
open PeonyHeld
open PeonyCode
open PeonyLock
open PeonySale
open PeonyBills
open PeonyRate
open PeonyTwo
open PeonyThree
theorem prices {β : Type} (A : List β) (f : β → Bool) (a b : Nat) :
    total A (fun x => if f x then a else b)=
      (A.filter f).length*a+(A.filter (fun x => !f x)).length*b := by
  induction A with
  | nil => simp
  | cons c A ih =>
    cases u : f c <;> simp only [total_cons,ih,List.filter_cons,u,ite_true,
      Bool.false_eq_true,ite_false,Bool.not_false,Bool.not_true,List.length_cons,Nat.succ_mul] <;> omega

end Ternary.PeonyDouble
