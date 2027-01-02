import Ternary.PetuniaStarLinear

/-! At most one unpaid position after the central flip. -/
namespace Ternary.PetuniaStar
open Cycle Lift
set_option maxHeartbeats 22650000
set_option maxRecDepth 22656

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
open PetuniaLock
open PetuniaTriple
open PetuniaAlternatives
open PetuniaGlobal
open PetuniaRecord
open PetuniaAngle
open PetuniaSign
open PetuniaCycle
open PetuniaBound
open PetuniaEdge
open PetuniaFlips
open PetuniaShared
open PetuniaSides
open PetuniaMirror
open PetuniaMain
open PetuniaFree
open PetuniaCut
theorem oriented (h : Model X p R B (a::D)) (w : Center a D) :
    Balanced D ∧ (ShiftPaid R a ∨ ∀ b∈D, Paid b) := by
  obtain ⟨i,j⟩ := List.pairwise_cons.mp (PetuniaMain.joint h)
  have s : ∀ b∈D, b.arm.Sublist R := fun b v =>
    (h.2 b (List.mem_cons_of_mem _ v)).1
  refine ⟨linear (parts h).1 s w.1 j,?_⟩
  by_cases v : ShiftPaid R a
  · exact Or.inl v
  exact Or.inr (fun b z => (center_fee (parts h).1
    (h.2 a List.mem_cons_self).1 (s b z) (i b z) (w.2 b z)).resolve_left v)

end Ternary.PetuniaStar
