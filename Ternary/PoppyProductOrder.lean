import Ternary.PoppyProductProduct

/-! The row product is independent of test order. -/
namespace Ternary.PoppyProduct
open Cycle Lift
set_option maxHeartbeats 22680000
set_option maxRecDepth 22686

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
theorem order (w : P.Perm Q) (u : Rat) (x : α) : wt u P x=wt u Q x := by
  induction w with
  | nil => rfl
  | cons _ _ ih => rw [step,step,ih]
  | swap _ _ _ => simp only [step];grind
  | trans _ _ a b => exact a.trans b

theorem unchanged (w : P.Perm Q) (u : Rat) (X : List α) :
    volume u X P=volume u X Q := SorrelSum.same (fun x _ => order w u x)

end Ternary.PoppyProduct
