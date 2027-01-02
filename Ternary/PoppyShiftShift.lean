import Ternary.PoppySplitOpposite

/-! Mark a specified inner subset and its pivot complement. -/
namespace Ternary.PoppyShift
open Cycle Lift
set_option maxHeartbeats 22890000
set_option maxRecDepth 22896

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
noncomputable def shift (u : Rat) (R : List (α → Bool)) (D : List (Entry α))
    (S : List (α → Bool)) := value u R D S+u*value u R D (missing R S)

theorem start (u : Rat) (R : List (α → Bool)) (D : List (Entry α)) :
    evaluate u R D=shift u R D [] := by
  rw [evaluate,shift,PoppyValue.empty]

end Ternary.PoppyShift
