import Ternary.PoppyTwistWidth

/-! Remove all blank arms as a common product. -/
namespace Ternary.PoppyBlank
open Cycle Lift
set_option maxHeartbeats 22910000
set_option maxRecDepth 22916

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
open PoppyCharacter
open PoppyMix
open PoppyBill
open PoppyNext
open PoppyStep
open PoppyAverage
open PoppySolve
open PoppyPoint
open PoppyPivot
open PoppyValue
open PoppySplit
open PoppyShift
open PoppyTwist
def reduction (u : Rat) (D : List (Entry α)) := prodQ D (fun a => 1-u^width a)

theorem all (n : R.Nodup) (s : S.Sublist R) (u : Rat)
    (h : PetuniaLock.Blank D) :
    shift u R D S=priceQ u (R.length+1) S.length*reduction u D := by
  induction D with
  | nil => rw [price n s,reduction,SorrelProduct.nil,Rat.mul_one]
  | cons a D ih =>
    rw [blank n s u a (h _ List.mem_cons_self),
      ih (fun _ v => h _ (List.mem_cons_of_mem _ v))]
    unfold reduction
    rw [SorrelProduct.cons]
    grind

end Ternary.PoppyBlank
