import Ternary.PoppyMixTable

/-! Insert a residual test in front of the current residual list. -/
namespace Ternary.PoppyMix
open Cycle Lift
set_option maxHeartbeats 22790000
set_option maxRecDepth 22796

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
theorem enter (u : Rat) (R B : List (α → Bool)) (a : Entry α)
    (D : List (Entry α)) (x : α) :
    wt u (strip R B (a::D)) x=(1+u*sgn (a.out x))*wt u (strip R B D) x := by
  have w : (strip R B (a::D)).Perm (a.out::strip R B D) := List.perm_middle
  rw [order w,PoppyProduct.step]

end Ternary.PoppyMix
