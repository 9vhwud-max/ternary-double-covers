import Ternary.PoppyDropTail

/-! An update of the exterior mark avoids every remaining leg. -/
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
theorem clear_change (h : Model X p R B (a::D)) (s : Clear G (a::D)) :
    Clear (delta B G a.leg) D := by
  have f := (List.pairwise_cons.mp (disjoint (all_legs h))).1
  intro d w q i j
  have u : q∉G := fun e => clear_tail s d w q e j
  have v : q∉a.leg := fun e => f d w q e j
  exact (PetuniaEdge.delta_mem i).2 ((absent.mpr u).trans (absent.mpr v).symm)

end Ternary.PoppyDrop
