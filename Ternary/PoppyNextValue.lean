import Ternary.PoppyBillSum

/-! Eliminate all exterior positions from the recursion. -/
namespace Ternary.PoppyNext
open Cycle Lift
set_option maxHeartbeats 22810000
set_option maxRecDepth 22816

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
noncomputable def value (u : Rat) (R : List (α → Bool)) :
    List (Entry α) → List (α → Bool) → Rat
  | [], S => u^S.length
  | a::D, S => value u R D S-u^width a*value u R D (delta R S a.arm)

theorem recur (u : Rat) (R S : List (α → Bool)) (a : Entry α) (D : List (Entry α)) :
    value u R (a::D) S=value u R D S-u^width a*value u R D (delta R S a.arm) := by
  rw [value]

end Ternary.PoppyNext
