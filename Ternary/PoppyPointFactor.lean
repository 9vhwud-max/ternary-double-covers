import Ternary.PoppySolveInner

/-! Separate the pivot in the original product. -/
namespace Ternary.PoppyPoint
open Cycle Lift
set_option maxHeartbeats 22850000
set_option maxRecDepth 22856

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
theorem row (h : Model X p R B D) (t : x∈X) (u : Rat) :
    wt u (table p R B D) x=
      wt u (strip R B D) x+u*(chi R x*wt u (strip R B D) x) := by
  change (1+u*sgn (p x))*wt u (strip R B D) x=_
  rw [h.1.pivot x t]
  unfold chi
  grind

end Ternary.PoppyPoint
