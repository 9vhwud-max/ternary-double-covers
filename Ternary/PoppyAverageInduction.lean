import Ternary.PoppyStepRestore

/-! Remove the entire exterior block from every marked moment. -/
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
theorem induction_step (h : Model X p R B D) (u : Rat) :
    ∀ S G, S.Sublist R → G.Sublist B → Clear G D → Solved u X R B D S G := by
  induction D with
  | nil =>
    intro S G s g _
    unfold Solved
    rw [value]
    exact PoppyMix.base h.1.fair s g u
  | cons a D ih =>
    intro S G s g t
    obtain ⟨i,j⟩ := tails h s g t (ih (PoppyDrop.tail h))
    exact PoppyStep.restore h s g t i j

end Ternary.PoppyAverage
