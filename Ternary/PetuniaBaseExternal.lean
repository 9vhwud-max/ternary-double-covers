import Ternary.PetuniaBaseBridge

/-! No later column can occur outside the union. -/
namespace Ternary.PetuniaBase
open Cycle Lift
set_option maxHeartbeats 22420000
set_option maxRecDepth 22426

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
theorem external (h : Near a b D) (u : q∉a.arm) (v : q∉b.arm)
    (w : d∈D) : has d.arm q=false := by
  obtain ⟨r,i,j⟩ := h.2
  have c : has a.arm q≠has a.arm r := by rw [absent.mpr u,present.mpr i];decide
  have e : has b.arm q≠has b.arm r := by rw [absent.mpr v,present.mpr j];decide
  exact (bridge h.1 c e w).trans (unused h i j w)

end Ternary.PetuniaBase
