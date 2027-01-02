import Ternary.PoppyProductOrder

/-! Separate the two answers with their multiplicities. -/
namespace Ternary.PoppySample
open Cycle Lift
set_option maxHeartbeats 22690000
set_option maxRecDepth 22696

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
theorem split_sum (X : List α) (p : α → Bool) (f : α → Rat) :
    tot X f=tot (X.filter p) f+tot (X.filter (fun x => !p x)) f := by
  induction X with
  | nil => exact (Rat.zero_add _).symm
  | cons x X ih =>
    cases h : p x <;> simp only [SorrelSum.cons,List.filter_cons,h,Bool.not_true,
      Bool.not_false,Bool.false_eq_true,ite_false,ite_true,ih] <;> grind

end Ternary.PoppySample
