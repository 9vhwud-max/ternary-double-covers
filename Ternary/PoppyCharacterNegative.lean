import Ternary.PoppyIndexCharge

/-! The product character of one record is negative. -/
namespace Ternary.PoppyCharacter
open Cycle Lift
set_option maxHeartbeats 22780000
set_option maxRecDepth 22786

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
open PoppyFair
open PoppyDrop
open PoppyIndex
theorem neg (h : Model X p R B (a::D)) (t : x∈X) :
    sgn (a.out x)=-(chi a.arm x*chi a.leg x) := by
  rw [read_one h List.mem_cons_self t,chi,chi,←times]
  cases (code a.arm x == code a.leg x) <;> simp [sgn]

end Ternary.PoppyCharacter
