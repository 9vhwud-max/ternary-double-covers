import Ternary.ProteaSquareJoint

/-! Each crossing pair is absorbed by half the sum of the two single charges. -/
namespace Ternary.ProteaCompare
open Cycle Lift
set_option maxHeartbeats 23160000
set_option maxRecDepth 23166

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
theorem numbers (h : Scale u) {i : Nat} (x : k≤n+i+j)
    (y : j≤n+i) (a : l≤k) (b : m≤k) :
    2*(u^(n+i)*priceQ u k j)≤u^n*priceQ u k l+u^i*priceQ u k m := by
  apply mean _ _ _ (ProteaSquare.range h _ _ _).1 (ProteaSquare.range h _ _ _).1
    (ProteaSquare.range h _ _ _).1
  have z := ProteaSquare.joint h x y a b
  rw [show u^n*priceQ u k l*(u^i*priceQ u k m)=
      u^(n+i)*(priceQ u k l*priceQ u k m) by rw [pAdd];grind]
  exact z

end Ternary.ProteaCompare
