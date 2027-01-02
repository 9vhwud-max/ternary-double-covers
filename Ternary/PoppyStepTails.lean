import Ternary.PoppyNextCost

/-! The original and toggled masks satisfy the same hypotheses. -/
namespace Ternary.PoppyStep
open Cycle Lift
set_option maxHeartbeats 22820000
set_option maxRecDepth 22826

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
def Solved (u : Rat) (X : List α) (R B : List (α → Bool)) (D : List (Entry α))
    (S G : List (α → Bool)) :=
  coupled u X R B D S G=(X.length : Rat)*u^G.length*value u R D S

theorem tails (h : Model X p R B (a::D)) (s : S.Sublist R) (g : G.Sublist B)
    (t : Clear G (a::D))
    (ih : ∀ S G, S.Sublist R → G.Sublist B → Clear G D → Solved u X R B D S G) :
    Solved u X R B D S G ∧
      Solved u X R B D (delta R S a.arm) (delta B G a.leg) :=
  ⟨ih _ _ s g (clear_tail t),ih _ _ (selected _ _ _) (selected _ _ _) (clear_change h t)⟩

end Ternary.PoppyStep
