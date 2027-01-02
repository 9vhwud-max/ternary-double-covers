import Ternary.ProteaPowersUnit

/-! Increasing a nonnegative exponent decreases the power. -/
namespace Ternary.ProteaPowers
open Cycle Lift
set_option maxHeartbeats 22920000
set_option maxRecDepth 22926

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
theorem decrease (h : Scale u) (t : n≤m) : u^m≤u^n := by
  have z := Rat.mul_le_mul_of_nonneg_left (unit h (m-n)).2 (unit h n).1
  rwa [←pAdd,Nat.add_sub_of_le t,Rat.mul_one] at z

theorem save (h : Scale u) (n : Nat) : Scale (1-u^n) := by
  have z := unit h n
  unfold Scale
  grind

end Ternary.ProteaPowers
