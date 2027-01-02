import Ternary.PoppyCharacterNegative

/-! Toggle both masks in the tilted product. -/
namespace Ternary.PoppyCharacter
open Cycle Lift
set_option maxHeartbeats 22780000
set_option maxRecDepth 22786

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
theorem masks (h : Model X p R B (a::D)) (s : S.Sublist R) (g : G.Sublist B)
    (t : x∈X) :
    chi S x*chi G x*sgn (a.out x)=
      -(chi (delta R S a.arm) x*chi (delta B G a.leg) x) := by
  obtain ⟨i,j,_⟩ := h.2 a List.mem_cons_self
  rw [neg h t,xor_mul (parts h).1 s i,xor_mul (parts h).2.1 g j]
  grind

end Ternary.PoppyCharacter
