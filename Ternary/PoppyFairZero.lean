import Ternary.PoppyRuleInduct

/-! The ordinary product on a fair basis has average one. -/
namespace Ternary.PoppyFair
open Cycle Lift
set_option maxHeartbeats 22750000
set_option maxRecDepth 22756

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
open PoppySign
open PoppyProduct
open PoppySample
open PoppyPart
open PoppyFork
open PoppyHalf
open PoppyTurn
open PoppyRule
theorem fair_volume (h : Fair X P) (u : Rat) :
    volume u X P=(X.length : Rat) := by
  have t := law h (List.nil_sublist _) u
  have e : moment u X P []=volume u X P := by
    apply SorrelSum.same
    intro x _
    rw [PoppySign.start,Rat.one_mul]
  rwa [e,List.length_nil,Rat.pow_zero,Rat.mul_one] at t

end Ternary.PoppyFair
