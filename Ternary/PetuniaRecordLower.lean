import Ternary.PetuniaRecordShort

/-! A supported parity relation costs at least the full delay. -/
namespace Ternary.PetuniaRecord
open Cycle Lift
set_option maxHeartbeats 22520000
set_option maxRecDepth 22526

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
theorem supported (h : Safe X P k) (w : P≠[]) (t : ∀ y∈X, code P y=true)
    (a : x∈keep X P) : k≤P.length := by
  apply Nat.le_of_not_gt
  intro v
  have g := short_fair h a v
  obtain ⟨q,u⟩ := List.exists_mem_of_ne_nil _ w
  obtain ⟨y,b,e⟩ := realize g h.pos (test q)
  have z := PeonyFlip.flip_code (PeonyWings.unique g h.pos) e
  rw [t _ b,present.mpr u] at z
  cases z

end Ternary.PetuniaRecord
