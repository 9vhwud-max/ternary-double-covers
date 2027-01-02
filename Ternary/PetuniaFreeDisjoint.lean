import Ternary.PetuniaMainJoint

/-! Two nonempty disjoint arms must pay for their combined size. -/
namespace Ternary.PetuniaFree
open Cycle Lift
set_option maxHeartbeats 22630000
set_option maxRecDepth 22636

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
theorem wings (u : Apart a.arm b.arm) (v : a.arm≠[]) (w : b.arm≠[]) :
    Wing a b ∧ Wing b a := by
  obtain ⟨q,i⟩ := List.exists_mem_of_ne_nil _ v
  obtain ⟨r,j⟩ := List.exists_mem_of_ne_nil _ w
  exact ⟨⟨q,i,u q i⟩,r,j,fun k => u r k j⟩

theorem disjoint_fee (n : R.Nodup) (l : a.arm.Sublist R) (r : b.arm.Sublist R)
    (c : Compatible R a b) (u : Apart a.arm b.arm) (v : a.arm≠[]) (w : b.arm≠[]) :
    a.arm.length+b.arm.length≤width a+width b := by
  obtain ⟨i,j⟩ := wings u v w
  have t := c.2 i j
  rwa [disjoint_delta n l r u] at t

end Ternary.PetuniaFree
