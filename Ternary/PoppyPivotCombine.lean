import Ternary.PoppyPointLinear

/-! A complete evaluation using only the arm data and widths. -/
namespace Ternary.PoppyPivot
open Cycle Lift
set_option maxHeartbeats 22860000
set_option maxRecDepth 22866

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
noncomputable def evaluate (u : Rat) (R : List (α → Bool)) (D : List (Entry α)) :=
  value u R D []+u*value u R D R

theorem formula (h : Model X p R B D) (u : Rat) :
    volume u X (table p R B D)=(X.length : Rat)*evaluate u R D := by
  rw [PoppyPoint.linear h,plain h,inner h,evaluate]
  grind

end Ternary.PoppyPivot
