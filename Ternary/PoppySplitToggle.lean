import Ternary.PoppyValueOutside

/-! A toggled membership bit is a Boolean difference. -/
namespace Ternary.PoppySplit
open Cycle Lift
set_option maxHeartbeats 22880000
set_option maxRecDepth 22886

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
theorem toggle (t : q∈R) :
    has (delta R S T) q=(has S q != has T q) := by
  cases w : (has S q != has T q)
  · apply absent.mpr
    intro e
    exact (PetuniaEdge.delta_mem e).2
      (Classical.byContradiction (fun u => by rw [bne_iff_ne.mpr u] at w;cases w))
  exact present.mpr (List.mem_filter.mpr ⟨t,w⟩)

theorem empty_left (n : R.Nodup) (t : T.Sublist R) : delta R [] T=T := by
  unfold delta
  have w : xorMask (has ([] : List (α → Bool))) (has T)=has T := by
    funext q
    have i : has ([] : List (α → Bool)) q=false := absent.mpr (by simp)
    unfold xorMask
    rw [i]
    cases has T q <;> rfl
  rw [w,submask n t]

end Ternary.PoppySplit
