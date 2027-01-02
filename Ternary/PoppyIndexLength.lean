import Ternary.PoppyDropLegs

/-! The exterior mask length increments exactly. -/
namespace Ternary.PoppyIndex
open Cycle Lift
set_option maxHeartbeats 22770000
set_option maxRecDepth 22776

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
theorem extension (h : Model X p R B (a::D)) (s : G.Sublist B) (t : Clear G (a::D)) :
    (delta B G a.leg).length=G.length+a.leg.length :=
  disjoint_delta (parts h).2.1 s (h.2 _ List.mem_cons_self).2.1 (t _ List.mem_cons_self)

theorem selected (R P Q : List (α → Bool)) : (delta R P Q).Sublist R :=
  List.filter_sublist

end Ternary.PoppyIndex
