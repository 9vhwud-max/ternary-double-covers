import Ternary.PetuniaSidesDisjoint

/-! Containment turns a Hamming distance into a difference of sizes. -/
namespace Ternary.PetuniaMirror
open Cycle Lift
set_option maxHeartbeats 22610000
set_option maxRecDepth 22616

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
theorem contained (P : List (α → Bool)) (i j : (α → Bool) → Bool)
    (h : ∀ q∈P, j q=true → i q=true) :
    (P.filter (xorMask i j)).length+(P.filter j).length=(P.filter i).length := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    specialize ih (fun q w => h q (List.mem_cons_of_mem _ w))
    have z := h p List.mem_cons_self
    unfold xorMask at ih ⊢
    cases u : i p <;> cases v : j p <;>
      simp [u,v] at z ⊢ <;> omega

end Ternary.PetuniaMirror
