import Ternary.PetuniaSharedRelations

/-! The two inner regions partition the list. -/
namespace Ternary.PetuniaSides
open Cycle Lift
set_option maxHeartbeats 22600000
set_option maxRecDepth 22606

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
theorem partition (P Q S : List (α → Bool)) :
    (delta P Q S).length+(agreeSet P Q S).length=P.length := by
  have e := (List.filter_append_perm (xorMask (has Q) (has S)) P).length_eq
  rw [List.length_append] at e
  exact e

theorem bits (P : List (α → Bool)) (i j : (α → Bool) → Bool)
    (h : ∀ q∈P, i q=true → j q=false) :
    (P.filter (xorMask i j)).length=(P.filter i).length+(P.filter j).length := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    specialize ih (fun q w => h q (List.mem_cons_of_mem _ w))
    have z := h p List.mem_cons_self
    unfold xorMask at ih ⊢
    cases u : i p <;> cases v : j p <;>
      simp [u,v] at z ⊢ <;> omega

end Ternary.PetuniaSides
