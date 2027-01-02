import Ternary.PoppySampleSplit

/-! Extract a multiplier constant on each half. -/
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
theorem pull (X : List α) (p : α → Bool) (g : Bool → Rat) (f : α → Rat) :
    tot X (fun x => g (p x)*f x)=g true*tot (X.filter p) f+
      g false*tot (X.filter (fun x => !p x)) f := by
  rw [split_sum X p,←SorrelSum.scale,←SorrelSum.scale]
  congr 1
  · apply SorrelSum.same
    intro x w
    rw [(List.mem_filter.mp w).2]
  apply SorrelSum.same
  intro x w
  have v := (List.mem_filter.mp w).2
  cases z : p x <;> simp_all only [Bool.not_true,Bool.false_eq_true]

end Ternary.PoppySample
