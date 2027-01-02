import Ternary.ProteaCrossPrice

/-! Every symmetric price has the same geometric lower benchmark. -/
namespace Ternary.ProteaCross
open Cycle Lift
set_option maxHeartbeats 23130000
set_option maxRecDepth 23136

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
theorem geometric (u : Rat) (s : j≤k) : 4*u^k≤(priceQ u k j)^2 := by
  have w := am (u^j) (u^(k-j))
  rw [←pAdd,Nat.add_sub_of_le s] at w
  exact w

theorem cross_lower (h : Scale u) (x : j≤k) (y : l≤k) :
    4*u^k≤priceQ u k j*priceQ u k l := by
  rcases Rat.le_total (a:=priceQ u k j) (b:=priceQ u k l) with v | v
  · have t := geometric u x
    rw [Rat.pow_succ,Rat.pow_one] at t
    exact Rat.le_trans t (Rat.mul_le_mul_of_nonneg_left v (price_bounds h _ _).1)
  have t := geometric u y
  rw [Rat.pow_succ,Rat.pow_one] at t
  exact Rat.le_trans t (Rat.mul_le_mul_of_nonneg_right v (price_bounds h _ _).1)

end Ternary.ProteaCross
