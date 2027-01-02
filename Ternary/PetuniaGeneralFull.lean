import Ternary.PetuniaGeneralCross

/-! The classified incidence system obeys all pairwise circuit tests. -/
namespace Ternary.PetuniaGeneral
open Cycle Lift
set_option maxHeartbeats 22660000
set_option maxRecDepth 22666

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
open PetuniaStar
theorem priced (h : Safe X P k) (g : Doubles X P) :
    ∃ p R B, ∃ D : List (Entry α), P.Perm (table p R B D) ∧ k≤R.length+1 ∧
      Network X p R B D ∧ (Fan D ∨ Exception D) ∧
      D.Pairwise (Compatible R) ∧
      (Free D → Balanced D) ∧
      (∀ a E, D.Perm (a::E) → Center a E →
        Balanced E ∧ (ShiftPaid R a ∨ ∀ b∈E, Paid b)) := by
  obtain ⟨p,R,B,D,v,w,t,u⟩ := actual h g
  have z := PetuniaMain.joint t.model
  exact ⟨_,_,_,_,v,w,t,u,z,
    fun f => linear (parts t.model).1 (fun _ e => (t.model.2 _ e).1) f z,
    fun _ _ e f => oriented (relist t.model e) f⟩

end Ternary.PetuniaGeneral
