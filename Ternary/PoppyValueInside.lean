import Ternary.PoppyPivotRealized

/-! A complement is taken only in the inner basis. -/
namespace Ternary.PoppyValue
open Cycle Lift
set_option maxHeartbeats 22870000
set_option maxRecDepth 22876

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
noncomputable def missing (R S : List (α → Bool)) := R.filter (fun q => !has S q)

theorem member (t : q∈R) : has (missing R S) q=(!has S q) := by
  cases u : has S q
  · exact present.mpr (List.mem_filter.mpr ⟨t,by simp [u]⟩)
  apply absent.mpr
  intro e
  have w := (List.mem_filter.mp e).2
  rw [u] at w
  cases w

theorem empty (R : List (α → Bool)) : missing R []=R := by
  apply List.filter_eq_self.mpr
  intro q _
  simp [has]

end Ternary.PoppyValue
