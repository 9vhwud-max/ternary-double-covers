import Ternary.PoppyAverageEmpty

/-! Read the unmarked row product without its pivot. -/
namespace Ternary.PoppySolve
open Cycle Lift
set_option maxHeartbeats 22840000
set_option maxRecDepth 22846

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
theorem plain (h : Model X p R B D) (u : Rat) :
    volume u X (strip R B D)=(X.length : Rat)*value u R D [] := by
  rw [←empty_outer h (List.nil_sublist _) u]
  apply SorrelSum.same
  intro x _
  rw [term,PoppySign.start,Rat.one_mul,Rat.one_mul]

end Ternary.PoppySolve
