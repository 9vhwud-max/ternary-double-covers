import Ternary.ProteaFreeIdentity

/-! Flip the centre in the full pivot set. -/
namespace Ternary.ProteaSplit
open Cycle Lift
set_option maxHeartbeats 23040000
set_option maxRecDepth 23046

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
theorem formula (h : Model X p R B (a::D)) (g : Center a D) (u : Rat) :
    evaluate u R (a::D)=
      (1-u^(R.length+1-a.arm.length+width a))*early u D+
      u^(a.arm.length-extent D)*((u^(R.length+1-a.arm.length)-u^width a)*late u D) := by
  obtain ⟨i,j,k,l⟩ := centered h g
  rw [remove i.1 j,ProteaCover.restore i,shifted i j k]
  exact identity _ _ _ _ l (Nat.le.step j.length_le) _ _ _

end Ternary.ProteaSplit
