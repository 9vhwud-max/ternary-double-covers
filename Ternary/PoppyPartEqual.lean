import Ternary.PoppySamplePull

/-! The positive and negative section sizes agree exactly. -/
namespace Ternary.PoppyPart
open Cycle Lift
set_option maxHeartbeats 22700000
set_option maxRecDepth 22706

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
theorem halves (h : Fair X (p::P)) :
    Fair (X.filter p) P ∧ Fair (X.filter (fun x => !p x)) P ∧
    (X.filter p).length=(X.filter (fun x => !p x)).length ∧
    2*(X.filter p).length=X.length := by
  have a := NerineChild.half h
  have b := NerineChild.half (NerineBalance.flip h)
  exact ⟨NerineChild.remain h,NerineChild.remain (NerineBalance.flip h),by omega,a⟩

end Ternary.PoppyPart
