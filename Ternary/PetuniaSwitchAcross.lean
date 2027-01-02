import Ternary.PetuniaCenterStar

/-! A third column agrees on opposite one-sided bits. -/
namespace Ternary.PetuniaSwitch
open Cycle Lift
set_option maxHeartbeats 22470000
set_option maxRecDepth 22476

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
open PetuniaResidue
open PetuniaApart
open PetuniaCenter
theorem across (h : Near a b D) (u : Left a b q) (v : Left b a r)
    (w : d∈D) : has d.arm q=has d.arm r := by
  apply bridge h.1 _ _ w
  · rw [present.mpr u.1,absent.mpr v.2];decide
  rw [absent.mpr u.2,present.mpr v.1];decide

end Ternary.PetuniaSwitch
