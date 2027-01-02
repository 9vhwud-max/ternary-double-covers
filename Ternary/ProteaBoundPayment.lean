import Ternary.ProteaBoundThree

/-! The three pair inequalities have no missing endpoint. -/
namespace Ternary.ProteaBound
open Cycle Lift
set_option maxHeartbeats 23240000
set_option maxRecDepth 23246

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
open ProteaBlank
open ProteaBand
open ProteaSimple
theorem payment (h : Model X p R B (a::b::c::D)) (z : Triangle a b c) (w : Scale u) :
    1+u^(R.length+1)-ProteaCompare.single u R a-ProteaCompare.single u R b-
      ProteaCompare.single u R c+double u R a b+double u R a c+double u R b c-
      u^(width a+width b+width c)*(1+u^(R.length+1))≤1+u^(R.length+1) := by
  obtain ⟨i,j,k,l,m,n⟩ := three h
  exact cycle _ _ _ _ _ _ _ _ (pay w i j l z.1) (pay w i k m z.2.1)
    (pay w j k n z.2.2.1)
    (Rat.mul_nonneg (unit w _).1 (ProteaBlank.positive w _))

end Ternary.ProteaBound
