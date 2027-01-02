import Ternary.PetuniaLockPattern

/-! After the third nonempty arm every arm is empty. -/
namespace Ternary.PetuniaLock
open Cycle Lift
set_option maxHeartbeats 22480000
set_option maxRecDepth 22486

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
open PetuniaSwitch
def Blank (D : List (Entry α)) := ∀ d∈D, d.arm=[]

theorem remaining (h : Near a b (c::D)) (u : Fills a b c) : Blank D := by
  intro d w
  apply Classical.byContradiction
  intro v
  obtain ⟨q,y⟩ := List.exists_mem_of_ne_nil _ v
  have l := first (residue h) w
  rcases either h (List.mem_cons_of_mem _ w) y with z | z
  · exact l _ (u.1 _ z) y
  exact l _ (u.2 _ z) y

end Ternary.PetuniaLock
