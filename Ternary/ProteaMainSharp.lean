import Ternary.ProteaMainPower

/-! Exact attained product at a lone positive circuit. -/
namespace Ternary.ProteaMain
open Cycle Lift
set_option maxHeartbeats 23290000
set_option maxRecDepth 23296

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
open ProteaBound
open ProteaCouple
open ProteaTriple
open ProteaFinal
open ProteaAll
theorem equality (h : Fair X R) (g : ∀ x∈X, p x=code R x) (u : Rat) :
    volume u X (p::R)=(X.length : Rat)*(1+u^(R.length+1)) := by
  have v : volume u X (p::R)=volume u X R+u*PoppyFork.moment u X R R := by
    unfold volume PoppyFork.moment
    rw [←SorrelSum.scale,←SorrelSum.plus]
    apply SorrelSum.same
    intro x w
    rw [PoppyProduct.step,g x w]
    unfold chi
    grind
  rw [v,PoppyFair.fair_volume h,PoppyRule.law h (List.Sublist.refl _) u,Rat.pow_succ]
  grind

end Ternary.ProteaMain
