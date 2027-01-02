import Ternary.PoppyBlankPure

/-! Powers of a parameter in the unit interval. -/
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
def Scale (u : Rat) := 0≤u ∧ u≤1

theorem unit (h : Scale u) (n : Nat) : 0≤u^n ∧ u^n≤1 := by
  have t := powerLe h.1 h.2 n
  rw [oneP] at t
  exact ⟨Rat.pow_nonneg h.1,t⟩

theorem product (h : Scale u) (g : Scale v) : Scale (u*v) := by
  have t := mulLe h.2 g.2 g.1 (show (0:Rat)≤1 by grind)
  rw [Rat.one_mul] at t
  exact ⟨Rat.mul_nonneg h.1 g.1,t⟩

end Ternary.ProteaPowers
