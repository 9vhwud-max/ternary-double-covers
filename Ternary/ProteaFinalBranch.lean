import Ternary.ProteaTripleReturn

/-! The unmarked product is a positive combination of two tails. -/
namespace Ternary.ProteaFinal
open Cycle Lift
set_option maxHeartbeats 23270000
set_option maxRecDepth 23276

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
theorem branch (u : Rat) (X : List α) (p : α → Bool) (P : List (α → Bool)) :
    volume u X (p::P)=(1-u)*volume u X P+u*(2*volume u (X.filter p) P) := by
  have t : ∀ (X : List α) P, PoppyFork.moment u X P []=volume u X P := by
    intro Y Q
    apply SorrelSum.same
    intro x _
    rw [PoppySign.start,Rat.one_mul]
  have e := PoppyFork.skipped u X p P []
  rw [t,t,t] at e
  have z : volume u X P=volume u (X.filter p) P+volume u (X.filter (fun x => !p x)) P :=
    PoppySample.split_sum _ _ _
  rw [e,z]
  grind

end Ternary.ProteaFinal
