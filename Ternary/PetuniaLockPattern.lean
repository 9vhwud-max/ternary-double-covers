import Ternary.PetuniaSwitchBoth

/-! The third column is exactly the symmetric difference. -/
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
def Difference (a b c : Entry α) :=
  ∀ q, has c.arm q=(has a.arm q != has b.arm q)

theorem pattern (h : Near a b D) (w : c∈D) (u : Fills a b c) :
    Difference a b c := by
  intro q
  by_cases v : q∈a.arm
  · by_cases j : q∈b.arm
    · rw [unused h v j w,present.mpr v,present.mpr j];rfl
    rw [present.mpr (u.1 _ ⟨v,j⟩),present.mpr v,absent.mpr j];rfl
  by_cases j : q∈b.arm
  · rw [present.mpr (u.2 _ ⟨j,v⟩),absent.mpr v,present.mpr j];rfl
  rw [external h v j w,absent.mpr v,absent.mpr j];rfl

end Ternary.PetuniaLock
