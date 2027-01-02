import Ternary.PetuniaAngleEqual

/-! Two sublists express a symmetric-difference parity. -/
namespace Ternary.PetuniaSign
open Cycle Lift
set_option maxHeartbeats 22540000
set_option maxRecDepth 22546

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
noncomputable def delta (P Q S : List (α → Bool)) :=
  P.filter (xorMask (has Q) (has S))

noncomputable def agreeSet (P Q S : List (α → Bool)) :=
  P.filter (fun q => !xorMask (has Q) (has S) q)

theorem delta_code (n : P.Nodup) (l : Q.Sublist P) (v : S.Sublist P) (x : α) :
    code (delta P Q S) x=(code Q x == code S x) := by
  rw [delta,xor_code,submask n l,submask n v]

theorem agree_code (P Q S : List (α → Bool)) (x : α) :
    code (agreeSet P Q S) x=(code P x == code (delta P Q S) x) :=
  complement _ _ _

end Ternary.PetuniaSign
