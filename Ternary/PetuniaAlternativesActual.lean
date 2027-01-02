import Ternary.PetuniaAlternativesForms

/-! Classify the actual tests without removing repeated occurrences. -/
namespace Ternary.PetuniaAlternatives
open Cycle Lift
set_option maxHeartbeats 22500000
set_option maxRecDepth 22506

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
theorem actual (h : Safe X P k) (a : Doubles X P) :
    ∃ p R B, ∃ D : List (Entry α), P.Perm (table p R B D) ∧
      k≤R.length+1 ∧ Network X p R B D ∧ (Fan D ∨ Exception D) := by
  obtain ⟨p,R,B,D,v,w,t⟩ := network h a
  exact ⟨_,_,_,_,v,w,t,forms (slim t.model)⟩

end Ternary.PetuniaAlternatives
