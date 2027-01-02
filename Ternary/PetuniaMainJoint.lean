import Ternary.PetuniaMainTwo

/-! Charge every pair inside the same list. -/
namespace Ternary.PetuniaMain
open Cycle Lift
set_option maxHeartbeats 22620000
set_option maxRecDepth 22626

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
theorem joint (h : Model X p R B D) :
    D.Pairwise (Compatible R) := by
  apply PetuniaGlobal.pairwise
  exact fun a b E w => two (relist h w)

theorem cross_fee (c : Compatible R a b) (t : Cross a b) :
    R.length+1≤(delta R a.arm b.arm).length+width a+width b ∧
      (delta R a.arm b.arm).length≤width a+width b :=
  ⟨c.1 t.1,c.2 t.2.1 t.2.2⟩

end Ternary.PetuniaMain
