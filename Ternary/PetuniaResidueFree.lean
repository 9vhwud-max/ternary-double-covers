import Ternary.PetuniaResidueSingle

/-! The first two intersecting arms leave a disjoint list. -/
namespace Ternary.PetuniaResidue
open Cycle Lift
set_option maxHeartbeats 22440000
set_option maxRecDepth 22446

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
open PetuniaThin
open PetuniaPair
open PetuniaContext
open PetuniaBase
open PetuniaPairing
theorem residue (h : Near a b D) : Free D := unique_rows (pressure h)

theorem first (h : Free (a::D)) (w : b∈D) : Apart a.arm b.arm :=
  (List.pairwise_cons.mp h).1 b w

theorem rest (h : Free (a::D)) : Free D := (List.pairwise_cons.mp h).2

end Ternary.PetuniaResidue
