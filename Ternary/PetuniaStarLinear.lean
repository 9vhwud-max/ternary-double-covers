import Ternary.PetuniaCutCenter

/-! At most one unpaid position in a disjoint family. -/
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
def Balanced (D : List (Entry α)) := D.Pairwise (fun a b => Paid a ∨ Paid b)

theorem linear (n : R.Nodup) (t : ∀ d∈D, d.arm.Sublist R)
    (w : Free D) (g : D.Pairwise (Compatible R)) : Balanced D := by
  induction D with
  | nil => exact .nil
  | cons a D ih =>
    obtain ⟨i,j⟩ := List.pairwise_cons.mp g
    refine .cons ?_ (ih (fun _ v => t _ (List.mem_cons_of_mem _ v)) (rest w) j)
    intro b v
    exact heavy n (t a List.mem_cons_self) (t b (List.mem_cons_of_mem _ v))
      (i b v) (first w v)

end Ternary.PetuniaStar
