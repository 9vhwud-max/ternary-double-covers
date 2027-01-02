import Ternary.PoppyPivotCombine

/-! The recursion evaluates the original test list with its original multiplicity. -/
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
theorem realized (h : Safe X P k) (a : Doubles X P) :
    ∃ p R B, ∃ D : List (Entry α), k≤R.length+1 ∧ Network X p R B D ∧
      (PetuniaCenter.Fan D ∨ PetuniaAlternatives.Exception D) ∧
      ∀ u, volume u X P=(X.length : Rat)*evaluate u R D := by
  obtain ⟨p,R,B,D,t,v,g,z⟩ := PetuniaAlternatives.actual h a
  exact ⟨_,_,_,_,v,g,z,fun u => (unchanged t u X).trans (formula g.model u)⟩

end Ternary.PoppyPivot
