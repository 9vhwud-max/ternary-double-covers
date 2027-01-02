import Ternary.PoppyTurnMark

/-! The empty joint moment is the sample mass. -/
namespace Ternary.PoppyRule
open Cycle Lift
set_option maxHeartbeats 22740000
set_option maxRecDepth 22746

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
theorem base (u : Rat) (X : List α) : Correct u X [] [] := by
  unfold Correct moment
  have g : (fun x : α => chi [] x*wt u [] x)=(fun _ => 1) := by
    funext x
    rw [PoppySign.start,PoppyProduct.nil,Rat.one_mul]
  rw [g,SorrelSum.constant,List.length_nil,Rat.pow_zero]

end Ternary.PoppyRule
