import Ternary.PetuniaRecordLower

/-! The parity of a filtered symmetric difference. -/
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
def xorMask {β : Type} (i j : β → Bool) : β → Bool := fun r => i r != j r

theorem xor_code (P : List (α → Bool)) (i j : (α → Bool) → Bool) (x : α) :
    code (P.filter (xorMask i j)) x=(code (P.filter i) x == code (P.filter j) x) := by
  induction P with
  | nil => rfl
  | cons q P ih =>
    cases u : i q <;> cases v : j q <;>
      simp only [List.filter_cons,xorMask,u,v,show (false != false)=false from rfl,
        show (true != true)=false from rfl,show (false != true)=true from rfl,
        show (true != false)=true from rfl,Bool.false_eq_true,ite_true,ite_false,more] <;>
      rw [ih] <;>
      cases q x <;> cases code (P.filter i) x <;> cases code (P.filter j) x <;> rfl

end Ternary.PetuniaAngle
