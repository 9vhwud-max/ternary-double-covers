import Ternary.PoppyTwistPrice

/-! A blank arm contributes a factor depending only on its width. -/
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
theorem blank (n : R.Nodup) (s : S.Sublist R) (u : Rat) (a : Entry α)
    (h : a.arm=[]) (D : List (Entry α)) :
    shift u R (a::D) S=(1-u^width a)*shift u R D S := by
  rw [PoppyShift.next,h,empty_right n s]
  grind

end Ternary.PoppyTwist
