import Ternary.PetuniaSwitchAcross

/-! A nonempty remaining arm must meet both one-sided regions. -/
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
def Fills (a b d : Entry α) :=
  (∀ q, Left a b q → q∈d.arm) ∧ (∀ q, Left b a q → q∈d.arm)

theorem both (h : Near a b D) (t : Cross a b) (w : d∈D) (v : d.arm≠[]) :
    Fills a b d := by
  obtain ⟨q,m⟩ := List.exists_mem_of_ne_nil _ v
  have l : ∃ r, Left a b r ∧ r∈d.arm := by
    rcases either h w m with k | k
    · exact ⟨q,k,m⟩
    obtain ⟨r,i,j⟩ := t.2.1
    exact ⟨r,⟨i,j⟩,present.mp ((across h ⟨i,j⟩ k w).trans (present.mpr m))⟩
  obtain ⟨r,u,i⟩ := l
  have z : ∀ s, Left b a s → s∈d.arm := fun s j =>
    present.mp ((across h u j w).symm.trans (present.mpr i))
  obtain ⟨s,j,k⟩ := t.2.2
  exact ⟨fun y e => present.mp ((across h e ⟨j,k⟩ w).trans
    (present.mpr (z s ⟨j,k⟩))),z⟩

end Ternary.PetuniaSwitch
