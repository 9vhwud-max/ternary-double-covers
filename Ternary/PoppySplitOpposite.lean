import Ternary.PoppySplitToggle

/-! Complementing and toggling commute. -/
namespace Ternary.PoppySplit
open Cycle Lift
set_option maxHeartbeats 22880000
set_option maxRecDepth 22886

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
theorem opposite (R S T : List (α → Bool)) :
    delta R (missing R S) T=missing R (delta R S T) := by
  apply List.filter_congr
  intro q t
  unfold xorMask
  rw [PoppyValue.member t,toggle t]
  cases has S q <;> cases has T q <;> rfl

theorem empty_right (n : R.Nodup) (s : S.Sublist R) : delta R S []=S := by
  have t : delta R S []=delta R [] S := by
    apply List.filter_congr
    intro q _
    unfold xorMask
    cases has S q <;> cases has [] q <;> rfl
  exact t.trans (empty_left n s)

end Ternary.PoppySplit
