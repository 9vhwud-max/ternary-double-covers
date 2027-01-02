import Ternary.ProteaThreeExpansion

/-! The target value is nonnegative. -/
namespace Ternary.ProteaBlank
open Cycle Lift
set_option maxHeartbeats 23210000
set_option maxRecDepth 23216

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
open PetuniaThin PetuniaPair PetuniaContext PetuniaPairing PetuniaResidue
open PetuniaApart PetuniaCenter PetuniaLock PetuniaTriple PetuniaAlternatives
open PetuniaMirror PetuniaFree PetuniaCut PetuniaStar PetuniaGeneral
open PoppySign PoppyProduct PoppyDrop PoppyIndex PoppyNext PoppyPivot
open PoppyValue PoppySplit PoppyShift PoppyTwist PoppyBlank
open SorrelOrder (mulLe addLe powerLe oneP)
variable {j l t₀ : Nat}
open ProteaPowers
open ProteaCharges
open ProteaProduct
open ProteaExpand
open ProteaAlone
open ProteaAway
open ProteaSum
open ProteaInside
open ProteaDifference
open ProteaCover
open ProteaFormula
open ProteaFree
open ProteaSplit
open ProteaCenter
open ProteaRise
open ProteaLimit
open ProteaOne
open ProteaLate
open ProteaShift
open ProteaOriented
open ProteaStar
open ProteaCross
open ProteaMean
open ProteaSquare
open ProteaCompare
open ProteaPaired
open ProteaTriangle
open ProteaPair
open ProteaThree
theorem positive (w : Scale u) (j : Nat) : 0≤1+u^j := by
  have t := (unit w j).1
  grind

theorem single_nonneg (w : Scale u) (R : List (α → Bool)) (a : Entry α) :
    0≤ProteaCompare.single u R a := (ProteaSquare.range w _ _ _).1

end Ternary.ProteaBlank
