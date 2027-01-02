import Ternary.PoppyFairParts

/-! Drop a residual output without changing the pivot. -/
namespace Ternary.PoppyDrop
open Cycle Lift
set_option maxHeartbeats 22760000
set_option maxRecDepth 22766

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
theorem tail (h : Model X p R B (a::D)) : Model X p R B D := by
  have l : (D.map Entry.out).Sublist ((a::D).map Entry.out) :=
    (List.Sublist.refl _).cons _
  exact ⟨⟨shorten h.1.safe ((l.append_left _).cons_cons _),h.1.fair,h.1.pivot⟩,
    fun d v => h.2 d (List.mem_cons_of_mem _ v)⟩

def Clear (G : List (α → Bool)) (D : List (Entry α)) :=
  ∀ d∈D, Apart G d.leg

theorem clear_tail (h : Clear G (a::D)) : Clear G D :=
  fun d w => h d (List.mem_cons_of_mem _ w)

end Ternary.PoppyDrop
