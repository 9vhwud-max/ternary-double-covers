import Ternary.PetuniaLockRemaining

/-! All three pairs cross in the three-column case. -/
namespace Ternary.PetuniaTriple
open Cycle Lift
set_option maxHeartbeats 22490000
set_option maxRecDepth 22496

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
theorem arcs (h : Near a b D) (t : Cross a b) (z : c∈D) (u : Fills a b c) :
    Cross a c ∧ Cross b c := by
  obtain ⟨⟨q,y,l⟩,⟨r,i,j⟩,⟨s,k,m⟩⟩ := t
  have f := absent.mp (unused h y l z)
  have g := u.1 r ⟨i,j⟩
  have e := u.2 s ⟨k,m⟩
  exact ⟨⟨⟨r,i,g⟩,⟨q,y,f⟩,s,e,m⟩,⟨s,k,e⟩,⟨q,l,f⟩,r,g,j⟩

end Ternary.PetuniaTriple
