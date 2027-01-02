import Ternary.PoppyBlankAll

/-! A pivot and exterior-only tests have an exact product formula. -/
namespace Ternary.PoppyBlank
open Cycle Lift
set_option maxHeartbeats 22910000
set_option maxRecDepth 22916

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
open PoppyTwist
theorem pure (h : Model X p R B D) (g : PetuniaLock.Blank D) (u : Rat) :
    volume u X (table p R B D)=
      (X.length : Rat)*((1+u^(R.length+1))*reduction u D) := by
  rw [formula h,PoppyShift.start,all (parts h).1 (List.nil_sublist _) _ g,
    priceQ,List.length_nil,Rat.pow_zero,Nat.sub_zero]

end Ternary.PoppyBlank
