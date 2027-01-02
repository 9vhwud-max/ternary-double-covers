import Ternary.PetuniaCutCost

/-! After complementing the centre one of each pair is paid. -/
namespace Ternary.PetuniaCut
open Cycle Lift
set_option maxHeartbeats 22640000
set_option maxRecDepth 22646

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
def ShiftPaid (R : List (α → Bool)) (a : Entry α) :=
  R.length+1-a.arm.length≤width a

theorem center_fee (n : R.Nodup) (l : a.arm.Sublist R) (r : b.arm.Sublist R)
    (c : Compatible R a b) (v : b.arm⊆a.arm) : ShiftPaid R a ∨ Paid b := by
  by_cases w : b.arm=[]
  · exact Or.inr (by simp [Paid,w])
  have t := nested_fee n l r c v w
  unfold ShiftPaid Paid
  omega

end Ternary.PetuniaCut
