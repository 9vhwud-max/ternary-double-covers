import Ternary.PetuniaAngleBinary

/-! Recover the common membership parity. -/
namespace Ternary.PetuniaAngle
open Cycle Lift
set_option maxHeartbeats 22530000
set_option maxRecDepth 22536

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
theorem complement (P : List (α → Bool)) (i : (α → Bool) → Bool) (x : α) :
    code (P.filter (fun q => !i q)) x=(code P x == code (P.filter i) x) := by
  have h := xor_code P (fun _ => true) i x
  have a : xorMask (fun _ => true) i=(fun q => !i q) := by
    funext q
    unfold xorMask
    cases i q <;> rfl
  rw [a,List.filter_eq_self.mpr (fun _ _ => rfl)] at h
  exact h

end Ternary.PetuniaAngle
