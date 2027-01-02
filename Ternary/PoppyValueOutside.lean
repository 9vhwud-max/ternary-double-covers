import Ternary.PoppyValueInside

/-! The complementary list has the expected size. -/
namespace Ternary.PoppyValue
open Cycle Lift
set_option maxHeartbeats 22870000
set_option maxRecDepth 22876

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
theorem length (n : R.Nodup) (s : S.Sublist R) :
    (missing R S).length+S.length=R.length := by
  have w := (List.filter_append_perm (has S) R).length_eq
  rw [List.length_append,submask n s,Nat.add_comm] at w
  exact w

theorem subset (R S : List (α → Bool)) : (missing R S).Sublist R :=
  List.filter_sublist

end Ternary.PoppyValue
