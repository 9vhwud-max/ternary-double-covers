import Ternary.PoppyAverageInduction

/-! Specialize to no exterior marks. -/
namespace Ternary.PoppyAverage
open Cycle Lift
set_option maxHeartbeats 22830000
set_option maxRecDepth 22836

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
theorem empty_outer (h : Model X p R B D) (s : S.Sublist R) (u : Rat) :
    coupled u X R B D S []=(X.length : Rat)*value u R D S := by
  have i : Clear [] D := by simp [Clear,Apart]
  have t := induction_step h u S [] s (List.nil_sublist _) i
  unfold Solved at t
  rwa [List.length_nil,Rat.pow_zero,Rat.mul_one] at t

end Ternary.PoppyAverage
