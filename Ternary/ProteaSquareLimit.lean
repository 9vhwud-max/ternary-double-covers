import Ternary.ProteaMeanCeiling

/-! The same weighted pair price is bounded by twice its width power. -/
namespace Ternary.ProteaSquare
open Cycle Lift
set_option maxHeartbeats 23150000
set_option maxRecDepth 23156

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
theorem range (h : Scale u) (k n j : Nat) :
    0≤u^n*priceQ u k j ∧ u^n*priceQ u k j≤2*u^n := by
  obtain ⟨p,q⟩ := price_bounds h k j
  have t := (unit h n).1
  have b := Rat.mul_le_mul_of_nonneg_left q t
  rw [Rat.mul_comm _ (2:Rat)] at b
  exact ⟨Rat.mul_nonneg t p,b⟩

theorem square (h : Scale u) (x : k≤n+j) (y : j≤n) :
    (u^n*priceQ u k j)^2≤u^n*(4*u^k) := by
  obtain ⟨p,q⟩ := range h k n j
  have z := (unit h n).1
  have b := mulLe q (ceiling h x y) p (by grind)
  rw [Rat.pow_succ,Rat.pow_one,show u^n*(4*u^k)=2*u^n*(2*u^k) by grind]
  exact b

end Ternary.ProteaSquare
