import Ternary.ProteaCompareNumbers

/-! A common price assignment works for both supported relations. -/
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
def single (u : Rat) (R : List (α → Bool)) (a : Entry α) :=
  u^width a*priceQ u (R.length+1) a.arm.length

noncomputable def double (u : Rat) (R : List (α → Bool)) (a b : Entry α) :=
  u^(width a+width b)*priceQ u (R.length+1) (delta R a.arm b.arm).length

theorem pay (w : Scale u) (x : a.arm.Sublist R) (y : b.arm.Sublist R)
    (g : Compatible R a b) (t : Cross a b) :
    2*double u R a b≤single u R a+single u R b := by
  obtain ⟨v,z⟩ := cross_fee g t
  exact numbers w (by omega) z (Nat.le.step x.length_le) (Nat.le.step y.length_le)

end Ternary.ProteaCompare
