import Ternary.PoppyShiftRecurrence

/-! Evaluate the empty-residual shift. -/
namespace Ternary.PoppyTwist
open Cycle Lift
set_option maxHeartbeats 22900000
set_option maxRecDepth 22906

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyRead PeonySafe PeonyOrigin PeonyExtend PeonyMaximal PeonySplit
open PeonyTop PeonyCap PeonyWings PeonyGatepost PeonyRight PeonyHeld
open PeonyCode PeonySale PeonyBills PeonyTwo PeonyOverall
variable {D E F : List (Entry α)} {a b c d e f : Entry α}
open PetuniaGlobal PetuniaAngle PetuniaSign PetuniaSides PetuniaMain
open SorrelSum (tot)
open SorrelProduct (prodQ)
open SorrelOrder (pAdd)
variable {z₀ z₁ z₂ u v w : Rat} {C : List (α → Bool)}
open PoppySign
open PoppyProduct
open PoppySample
open PoppyPart
open PoppyFork
open PoppyHalf
open PoppyTurn
open PoppyRule
open PoppyFair
open PoppyDrop
open PoppyIndex
open PoppyCharacter
open PoppyMix
open PoppyBill
open PoppyNext
open PoppyStep
open PoppyAverage
open PoppySolve
open PoppyPoint
open PoppyPivot
open PoppyValue
open PoppySplit
open PoppyShift
def priceQ (u : Rat) (k n : Nat) := u^n+u^(k-n)

theorem price (n : R.Nodup) (s : S.Sublist R) (u : Rat) :
    shift u R [] S=priceQ u (R.length+1) S.length := by
  have v := PoppyValue.length n s
  have e : R.length+1-S.length=(missing R S).length+1 := by omega
  rw [shift,value,value,priceQ,e,Rat.pow_succ,Rat.mul_comm u]

end Ternary.PoppyTwist
